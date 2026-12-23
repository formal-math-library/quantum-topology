/-
The correction of the angle of a sheet off the good part of its tube.
-/
import Canon.KnotFloer.Proofs.Fibred.CoverSheet
import Canon.KnotFloer.Proofs.Fibred.GermCollar
import Canon.Lemmas.FloerApplications.FibredDetection.Rigidity
import Canon.Lemmas.FloerApplications.FibredDetection.SideGerm
import Canon.Lemmas.FundamentalGroup.CircleDisplacement
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSideTopology
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ScaffoldOver

/-!
# The bad part of a sheet

The components of the tube of a sheet that miss one part of the edge with their rims are cut out
by a map to the circle that turns once across each of them and is one on the germ of that part.
When cocycles on the cover of another sheet are rigid over the germs, these maps have lifts on the
side, and their sum corrects the angle of the sheet: it is an integer off these components, and
on them it keeps the corrected angle away from the integers.

## Main results

* `FarFloer.FibredDetection.hasLiftOn_side_of_rigid`
* `FarFloer.FibredDetection.exists_badPart_correction`
-/

noncomputable section

open Set Filter Topology Real Canon Canon.Sutured
open VanKampen (IsCocycleOn)
open scoped Manifold ContDiff

namespace FarFloer.FibredDetection

/-- An integer other than zero survives in a finite two-group. -/
private theorem exists_two_group_int (g : Multiplicative ℤ) (hg : g ≠ 1) :
    ∃ (P : Type) (_ : Group P) (_ : Finite P) (θ : Multiplicative ℤ →* P),
      IsPGroup 2 P ∧ θ g ≠ 1 := by
  set n : ℕ := g.toAdd.natAbs with hn
  refine ⟨Multiplicative (ZMod (2 ^ n)), inferInstance, inferInstance,
    (Int.castAddHom (ZMod (2 ^ n))).toMultiplicative,
    IsPGroup.of_card (n := n) (by simp), fun h0 => hg ?_⟩
  have h1 : ((g.toAdd : ℤ) : ZMod (2 ^ n)) = 0 := congrArg Multiplicative.toAdd h0
  have h2 := Int.natAbs_dvd_natAbs.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1)
  rw [Int.natAbs_natCast, ← hn] at h2
  rcases Nat.eq_zero_or_pos n with hz | hpos
  · exact congrArg Multiplicative.ofAdd (Int.natAbs_eq_zero.1 hz)
  · exact absurd (Nat.le_of_dvd hpos h2) (not_le.2 n.lt_two_pow_self)

/-- A map to the circle of a locally path connected space that turns along no loop has a lift. -/
private theorem exists_lift_of_displacement {A : Type*} [TopologicalSpace A]
    [LocallyPathConnectedSpace A] (l : C(A, Circle))
    (h0 : ∀ (x : A) (γ : Path x x), Circle.displacement l γ = 0) :
    ∃ θ : A → ℝ, Continuous θ ∧ ∀ x, Circle.exp (θ x) = l x := by
  classical
  let c : A → A := fun x => (⟦x⟧ : Quotient (pathSetoid A)).out
  have hc : ∀ x, Joined (c x) x := fun x =>
    Quotient.exact (Quotient.out_eq (⟦x⟧ : Quotient (pathSetoid A)))
  let θ : A → ℝ := fun x =>
    (l (c x) : ℂ).arg + 2 * π * Circle.displacement l (hc x).somePath
  have hθ : ∀ x, Circle.exp (θ x) = l x := fun x => by
    obtain ⟨L, hL⟩ := Circle.exists_angle l (hc x).somePath
    have he : θ x = (l (c x) : ℂ).arg + (L 1 - L 0) := by
      simp only [θ, Circle.displacement_eq l _ L hL]
      field_simp
    simp [he, Circle.exp_add, Circle.exp_sub, hL, Circle.exp_arg]
  have hd : ∀ {x y : A} (γ : Path x y), θ y - θ x = 2 * π * Circle.displacement l γ := by
    intro x y γ
    have hxy : c x = c y := congrArg Quotient.out (Quotient.sound ⟨γ⟩ : (⟦x⟧ :
      Quotient (pathSetoid A)) = ⟦y⟧)
    have h1 := h0 _ (((hc x).somePath.trans γ).trans ((hc y).somePath.symm.cast rfl hxy))
    rw [Circle.displacement_trans, Circle.displacement_trans] at h1
    obtain ⟨L, hL⟩ := Circle.exists_angle l (hc y).somePath.symm
    rw [Circle.displacement_eq l ((hc y).somePath.symm.cast rfl hxy) L (fun s => hL s),
      ← Circle.displacement_eq l (hc y).somePath.symm L hL, Circle.displacement_symm] at h1
    simp only [θ, hxy]
    linear_combination 2 * π * (-h1)
  refine ⟨θ, continuous_iff_continuousAt.2 fun x => ?_, hθ⟩
  have hcl : Continuous fun y => ((l y / l x : Circle) : ℂ) :=
    continuous_subtype_val.comp (l.continuous.div' continuous_const)
  have hmem : {y | ((l y / l x : Circle) : ℂ) ∈ Complex.slitPlane} ∈ 𝓝 x :=
    (Complex.isOpen_slitPlane.preimage hcl).mem_nhds (by simp)
  obtain ⟨V, ⟨hV, hVc⟩, hVs⟩ := (path_connected_basis x).mem_iff.1 hmem
  let L : A → ℝ := fun y => ((l y / l x : Circle) : ℂ).arg
  have hLe : ∀ y, Circle.exp (θ x + L y) = l y := fun y => by
    simp only [Circle.exp_add, hθ, L, Circle.exp_arg, mul_div_cancel]
  have hLc : ∀ y ∈ V, ContinuousAt L y := fun y hy =>
    ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (hVs hy)) hcl.continuousAt
  have heq : ∀ y ∈ V, θ x + L y = θ y := fun y hy => by
    have hj := hVc.joinedIn x (mem_of_mem_nhds hV) y hy
    have h1 := hd hj.somePath
    rw [Circle.displacement_eq l hj.somePath
      ⟨fun s => θ x + L (hj.somePath s), continuous_iff_continuousAt.2 fun s =>
        continuousAt_const.add ((hLc _ (hj.somePath_mem s)).comp
          hj.somePath.continuous.continuousAt)⟩ fun s => hLe _] at h1
    simp only [ContinuousMap.coe_mk, Path.target, Path.source] at h1
    have hLx : L x = 0 := by simp [L]
    rw [hLx] at h1
    field_simp at h1
    linarith
  exact (continuousAt_const.add (hLc x (mem_of_mem_nhds hV))).congr
    (eventually_of_mem hV heq)

/-- The displacement of a path differs by an integer from the difference of the arguments. -/
private theorem exists_int_displacement {A : Type*} [TopologicalSpace A] (l : C(A, Circle))
    {x y : A} (γ : Path x y) : ∃ k : ℤ,
      Circle.displacement l γ - ((l y : ℂ).arg / (2 * π) - (l x : ℂ).arg / (2 * π)) = k := by
  obtain ⟨L, hL⟩ := Circle.exists_angle l γ
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (show Circle.exp (L 1) = Circle.exp (l y : ℂ).arg by
    rw [hL, γ.target, Circle.exp_arg])
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (show Circle.exp (L 0) = Circle.exp (l x : ℂ).arg by
    rw [hL, γ.source, Circle.exp_arg])
  refine ⟨m - n, ?_⟩
  rw [Circle.displacement_eq l γ L hL, hm, hn]
  push_cast
  field_simp
  ring

variable {N : Type} [TopologicalSpace N] {h : N → ℝ} {φ ψ : N → ℂ}

/-- The map of the cover to the open side. -/
private def coverProj (h : N → ℝ) (φ : N → ℂ) : C(sideCover h φ, {x // 0 < h x}) :=
  ⟨fun q => ⟨q.1.1, q.2.1⟩, (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩

/-- **Turns vanish by rigidity.**  A map to the circle of the open side that is one on an open part
over which the cover of `φ` is rigid turns along no loop. -/
private theorem displacement_eq_zero_of_rigid (hφ : ContinuousOn φ {x | 0 < h x})
    (hn : ∀ x, 0 < h x → ‖φ x‖ = 1) {U : Set N}
    (hjoin : ∀ q ∈ sideCover h φ, ∃ q', q'.1 ∈ U ∧ JoinedIn (sideCover h φ) q q')
    (hrigid : ∀ Φ : ∀ a b : N × ℝ, Path a b → Multiplicative (ZMod 2),
      IsCocycleOn (sideCover h φ) Φ →
      (∀ c d (p : Path c d), (∀ u, p u ∈ sideCover h φ ∧ (p u).1 ∈ U) → Φ c d p = 1) →
      ∀ c d (p : Path c d), c.1 ∈ U → d.1 ∈ U → (∀ u, p u ∈ sideCover h φ) → Φ c d p = 1)
    (l : C({x // 0 < h x}, Circle)) (hl : ∀ x : {x // 0 < h x}, (x : N) ∈ U → l x = 1)
    {x : {x // 0 < h x}} (γ : Path x x) : Circle.displacement l γ = 0 := by
  classical
  set X := sideCover h φ
  set A := {q : N × ℝ | q ∈ X ∧ q.1 ∈ U}
  let π₀ := coverProj h φ
  let g : N × ℝ → ℝ := fun q =>
    if hq : 0 < h q.1 then (l ⟨q.1, hq⟩ : ℂ).arg / (2 * π) else 0
  let D : ∀ {a b : X}, Path a b → ℝ := fun p => Circle.displacement l (p.map π₀.continuous)
  let Φ : ∀ a b : N × ℝ, Path a b → Multiplicative ℤ := fun a b p =>
    if hp : ∀ t, p t ∈ X then Multiplicative.ofAdd (round (D (p.subtypeMk hp) - (g b - g a)))
    else 1
  have hΦ : ∀ {a b : N × ℝ} (p : Path a b) (hp : ∀ t, p t ∈ X),
      ((Φ _ _ p).toAdd : ℝ) = D (p.subtypeMk hp) - (g b - g a) := fun {a b} p hp => by
    have ha : a ∈ X := by simpa using hp 0
    have hb : b ∈ X := by simpa using hp 1
    obtain ⟨k, hk⟩ : ∃ k : ℤ, D (p.subtypeMk hp) - (g b - g a) = k := by
      obtain ⟨k, hk⟩ := exists_int_displacement l ((p.subtypeMk hp).map π₀.continuous)
      refine ⟨k, ?_⟩
      simp only [g, dif_pos ha.1, dif_pos hb.1]
      exact hk
    simp [Φ, hp, hk]
  have hcast : ∀ {u v : Multiplicative ℤ}, (u.toAdd : ℝ) = v.toAdd → u = v := fun h' =>
    Multiplicative.toAdd.injective (Int.cast_injective h')
  have hcocycle : IsCocycleOn X Φ := by
    refine ⟨fun p q hp hq => hcast ?_, fun p q hp hq hpq => hcast ?_⟩
    · rw [toAdd_mul, Int.cast_add, hΦ p hp, hΦ q hq, hΦ _ (Path.trans_mem hp hq)]
      simp only [D]
      rw [Path.subtypeMk_trans p q hp hq, Path.map_trans, Circle.displacement_trans]
      ring
    · rw [hΦ p hp, hΦ q hq]
      simp only [D]
      rw [Circle.displacement_homotopic l (hpq.map π₀)]
  have hone : IsCocycleOn X fun (_ _ : N × ℝ) _ => (1 : Multiplicative ℤ) :=
    ⟨fun _ _ _ _ => (mul_one 1).symm, fun _ _ _ _ _ => rfl⟩
  have hgA : ∀ q ∈ A, g q = 0 := fun q hq => by
    simp [g, dif_pos hq.1.1, hl ⟨q.1, hq.1.1⟩ hq.2]
  have hzero : ∀ {a b : X} (p : Path a b), a.1.1 ∈ U → b.1.1 ∈ U → D p = 0 := by
    intro a b p ha hb
    let p' := p.map continuous_subtype_val
    have hp : ∀ t, p' t ∈ X := fun t => (p t).2
    have h1 : Φ _ _ p' = 1 := by
      refine eq_of_eqOn_of_residually_two (A := A) (fun q hq => hq.1) (fun q hq => ?_)
        (fun d hd hdA c c' hc hc' r hr =>
          hrigid d hd (fun _ _ r hr => hdA r hr) _ _ r hc.2 hc'.2 hr)
        exists_two_group_int hcocycle hone (fun {c c'} r hr => hcast ?_) ⟨a.2, ha⟩ ⟨b.2, hb⟩ p' hp
      · obtain ⟨q', hq', hj⟩ := hjoin q hq
        exact ⟨q', ⟨hj.target_mem, hq'⟩, hj.somePath, hj.somePath_mem⟩
      · rw [hΦ r (fun t => (hr t).1), hgA c (by simpa using hr 0), hgA c' (by simpa using hr 1)]
        simp only [D]
        rw [Circle.displacement_eq l _ ⟨fun _ => 0, continuous_const⟩ fun t =>
          (Circle.exp_zero).trans (hl _ (hr t).2).symm]
        simp
    have h2 := hΦ p' hp
    rw [h1, hgA _ ⟨a.2, ha⟩, hgA _ ⟨b.2, hb⟩] at h2
    have h3 : p'.subtypeMk hp = p := Path.ext (funext fun t => rfl)
    simpa [h3] using h2.symm
  obtain ⟨t₀, ht₀⟩ := exists_mem_sideCover hn x.2
  let γ' : Path (x : N) x := γ.map continuous_subtype_val
  obtain ⟨q₁, w, hq₁, hw⟩ :=
    exists_sideCover_path hφ hn γ' (fun t => (γ t).2) ⟨_, ht₀⟩ rfl
  obtain ⟨k, hk⟩ := exists_int_of_sideCover ht₀ (show ((x : N), q₁.1.2) ∈ X by
    rw [← hq₁]; exact q₁.2)
  obtain ⟨q', hq', hj⟩ := hjoin _ ht₀
  let η : Path (⟨_, ht₀⟩ : X) ⟨q', hj.target_mem⟩ := hj.somePath.subtypeMk hj.somePath_mem
  let σk : C(X, X) := ⟨fun q => ⟨(q.1.1, q.1.2 + k), add_int_mem_sideCover q.2 k⟩, by fun_prop⟩
  have hσ : σk ⟨_, ht₀⟩ = q₁ := Subtype.ext (Prod.ext hq₁.symm hk.symm)
  let W : Path (⟨q', hj.target_mem⟩ : X) (σk ⟨q', hj.target_mem⟩) :=
    (η.symm.trans w).trans ((η.map σk.continuous).cast hσ.symm rfl)
  have hW : D W = 0 := hzero W hq' hq'
  simp only [D, W, Path.map_trans, Circle.displacement_trans, ← Path.map_symm,
    Circle.displacement_symm] at hW
  obtain ⟨L, hL⟩ := Circle.exists_angle l (η.map π₀.continuous)
  obtain ⟨M, hM⟩ := Circle.exists_angle l γ
  rw [Circle.displacement_eq l (η.map π₀.continuous) L hL,
    Circle.displacement_eq l (((η.map σk.continuous).cast hσ.symm rfl).map π₀.continuous) L
      (fun s => hL s),
    Circle.displacement_eq l (w.map π₀.continuous) M fun s => (hM s).trans
      (congrArg l (Subtype.ext (hw s).symm))] at hW
  rw [Circle.displacement_eq l γ M hM]
  linarith

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [CompactSpace N]

/-- **Lifts by rigidity.**  A map to the circle of the side of a piece that is one on an open part
over which the cover of `φ` is rigid has a lift on the side. -/
theorem hasLiftOn_side_of_rigid (P : Piece N) (hφ : ContinuousOn φ {x | 0 < P.height x})
    (hn : ∀ x, 0 < P.height x → ‖φ x‖ = 1) {U : Set N}
    (hjoin : ∀ q ∈ sideCover P.height φ, ∃ q', q'.1 ∈ U ∧ JoinedIn (sideCover P.height φ) q q')
    (hrigid : ∀ Φ : ∀ a b : N × ℝ, Path a b → Multiplicative (ZMod 2),
      IsCocycleOn (sideCover P.height φ) Φ →
      (∀ c d (p : Path c d), (∀ u, p u ∈ sideCover P.height φ ∧ (p u).1 ∈ U) → Φ c d p = 1) →
      ∀ c d (p : Path c d), c.1 ∈ U → d.1 ∈ U → (∀ u, p u ∈ sideCover P.height φ) → Φ c d p = 1)
    {χ : N → Circle} (hχ : ContinuousOn χ P.side)
    (hχU : ∀ x ∈ U, 0 < P.height x → χ x = 1) : HasLiftOn χ P.side := by
  classical
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have hO := P.isCompactSide.isOpen_pos
  have : LocallyPathConnectedSpace {x // 0 < P.height x} := hO.locallyPathConnectedSpace
  let l : C({x // 0 < P.height x}, Circle) :=
    ⟨fun x => χ x, hχ.comp_continuous continuous_subtype_val fun x => le_of_lt x.2⟩
  obtain ⟨θ, hθ, hθl⟩ := exists_lift_of_displacement l fun x γ =>
    displacement_eq_zero_of_rigid hφ hn hjoin hrigid l (fun y hy => hχU y hy y.2) γ
  -- push the side into the open side
  obtain ⟨Ψ, hΨ, hΨ0, hΨs, -, hΨ1, -⟩ := exists_push_side P zero_lt_one
  let H : ℝ × N → N := fun p => Ψ (projIcc 0 1 zero_le_one p.1, p.2)
  have hHc : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ P.side) :=
    hΨ.comp ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun p hp => ⟨mem_univ _, hp.2⟩
  obtain ⟨θd, hθd, hθde⟩ := hasLiftOn_div_of_homotopy (S := P.side) hχ hHc
    (fun p hp => hΨs _ p.2 hp.2) fun x hx => by simpa [H] using hΨ0 x hx
  have h1 : ∀ x ∈ P.side, 0 < P.height (H (1, x)) := fun x hx => by simpa [H] using hΨ1 x hx
  refine ⟨fun x => (if hx : 0 < P.height (H (1, x)) then θ ⟨_, hx⟩ else 0) - θd x,
    ContinuousOn.sub ?_ hθd, fun x hx => ?_⟩
  · have hc1 : ContinuousOn (fun x => H (1, x)) P.side :=
      hHc.comp (g := H) (f := fun x => ((1 : ℝ), x)) (by fun_prop) fun x hx =>
        ⟨right_mem_Icc.2 zero_le_one, hx⟩
    rw [continuousOn_iff_continuous_domRestrict] at hc1 ⊢
    refine (hθ.comp (hc1.subtype_mk fun x => h1 x x.2)).congr fun x => ?_
    simp only [Set.domRestrict_apply, Function.comp_apply, dif_pos (h1 x x.2)]
  · beta_reduce
    rw [dif_pos (h1 x hx), Circle.exp_sub, hθl, hθde x hx]
    simp [l]

/-- The clamped angle in turns gives a map to the circle with value one outside the band. -/
private theorem exp_clamp_eq_one {a τ : ℝ} (ha : 0 < a) (hτ : a ≤ |τ|) :
    Circle.exp (π * (1 + max (-1) (min 1 (τ / a)))) = 1 := by
  rcases le_abs.1 hτ with h' | h'
  · rw [min_eq_left ((one_le_div ha).2 h'), max_eq_right (by norm_num),
      show π * (1 + 1) = 2 * π by ring]
    exact Circle.exp_two_pi
  · have h1 : τ / a ≤ -1 := by rw [div_le_iff₀ ha]; linarith
    rw [min_eq_right (h1.trans (by norm_num)), max_eq_left h1]
    simp

variable {P : Piece N}

omit [T2Space N] [CompactSpace N] in
/-- The component of a point of the tube is a neighbourhood of it in the side. -/
private theorem connectedComponentIn_mem_nhdsWithin (hψ : P.IsSheet ψ) {e : ℝ} (he : 0 < e)
    (he' : e < 1 / 4) {x : N} (hx : x ∈ sheetTube P.height ψ e) :
    connectedComponentIn (sheetTube P.height ψ e) x ∈ 𝓝[P.side] x := by
  have := P.isCompactSide.locallyPathConnectedSpace
  have hψc := hψ.contMDiff.continuous
  have hT : sheetTube P.height ψ e ∈ 𝓝[P.side] x := by
    have hx' := (mem_sheetTube_iff (hψ.norm_eq_one x hx.1) he he').1 hx
    filter_upwards [nhdsWithin_le_nhds (((isOpen_lt continuous_const
        (Complex.continuous_re.comp hψc)).inter (isOpen_lt
          (Complex.continuous_im.comp hψc).abs continuous_const)).mem_nhds hx'.2),
      self_mem_nhdsWithin] with y hy hys
    exact (mem_sheetTube_iff (hψ.norm_eq_one y hys) he he').2 ⟨hys, hy⟩
  let x' : {y | 0 ≤ P.height y} := ⟨x, hx.1⟩
  obtain ⟨V, ⟨hV, hVc⟩, hVT⟩ := (path_connected_basis x').mem_iff.1
    ((mem_nhds_subtype _ x' _).2 (by
      rw [mem_nhdsWithin_iff_eventually] at hT
      exact ⟨_, hT, fun y hy => hy y.2⟩))
  refine mem_of_superset ?_ ((hVc.image continuous_subtype_val).isConnected.isPreconnected
    |>.subset_connectedComponentIn (mem_image_of_mem Subtype.val (mem_of_mem_nhds hV))
      (image_subset_iff.2 hVT))
  rw [show P.side = {y | 0 ≤ P.height y} from rfl,
    ← map_nhds_subtype_val x']
  exact image_mem_map hV

variable {B : Set N} {σ : N → ℝ} {e : ℝ}

/-- Some components of the tube without rim points in one part of the edge are cut out by a map to
the circle, which has a lift on the side when the cover is rigid over the germs of that part. -/
private theorem exists_lift_cut (hφ : P.IsSheet φ) (hψ : P.IsSheet ψ)
    (he : 0 < e) (he' : e < 1 / 4) (hσ : Continuous σ) (hB : B ⊆ sheetTube P.height ψ e)
    (hsat : ∀ x ∈ B, connectedComponentIn (sheetTube P.height ψ e) x ⊆ B)
    (hrim : ∀ y ∈ B, y ∈ P.rim ψ → 0 < σ y)
    (hrigid : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      (∀ q ∈ sideCover P.height φ, ∃ q', q'.1 ∈ sideGerm P.height σ η ∧
        JoinedIn (sideCover P.height φ) q q') ∧
      ∀ Φ : ∀ a b : N × ℝ, Path a b → Multiplicative (ZMod 2),
        IsCocycleOn (sideCover P.height φ) Φ →
        (∀ c d (p : Path c d),
          (∀ u, p u ∈ sideCover P.height φ ∧ (p u).1 ∈ sideGerm P.height σ η) → Φ c d p = 1) →
        ∀ c d (p : Path c d), c.1 ∈ sideGerm P.height σ η → d.1 ∈ sideGerm P.height σ η →
          (∀ u, p u ∈ sideCover P.height φ) → Φ c d p = 1) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ θ : N → ℝ, ContinuousOn θ P.side ∧
      (∀ x ∈ P.side, (x ∉ B ∨ x ∉ sheetTube P.height ψ a) →
        ∃ k : ℤ, θ x / (2 * π) = k) ∧
      ∀ x ∈ B, x ∈ sheetTube P.height ψ a →
        ∃ k : ℤ, θ x / (2 * π) = k + (1 + (ψ x).arg / (2 * π) / a) / 2 := by
  classical
  set T := sheetTube P.height ψ e
  have hhc := P.isCompactSide.contMDiff.continuous
  have hψc := hψ.contMDiff.continuous
  -- near the rim in the other part the side is in the tube and off the components
  let W := interior {x | x ∈ P.side → x ∈ T \ B}
  have hKW : ∀ x, P.height x = 0 → ψ x = 1 → σ x ≤ 0 → x ∈ W := fun x h0 h1 hσx => by
    have hxT : x ∈ T := ⟨h0.ge, by simp [h1]; positivity⟩
    have hxB : x ∉ B := fun hxB => (hrim x hxB ⟨h0, h1⟩).not_ge hσx
    refine mem_interior_iff_mem_nhds.2 (mem_nhdsWithin_iff_eventually.1 ?_)
    filter_upwards [connectedComponentIn_mem_nhdsWithin hψ he he' hxT] with y hy
    exact ⟨connectedComponentIn_subset _ _ hy, fun hyB => hxB (hsat y hyB (by
      rw [← connectedComponentIn_eq hy]; exact mem_connectedComponentIn hxT))⟩
  let f : N → ℝ := fun x => max (max (P.height x) (σ x)) (max |(ψ x).im| (-(ψ x).re))
  obtain ⟨m, hm, hmin⟩ : ∃ m > (0 : ℝ), ∀ x ∈ P.side \ W, m ≤ f x := by
    rcases (P.side \ W).eq_empty_or_nonempty with hE | hne
    · exact ⟨1, one_pos, fun x hx => absurd (hE ▸ hx) (notMem_empty x)⟩
    obtain ⟨z, hz, hle⟩ := (IsCompact.diff P.isCompactSide.isCompact
      (isOpen_interior (s := {x | x ∈ P.side → x ∈ T \ B}))).exists_isMinOn hne
      (f := f) (by fun_prop)
    refine ⟨f z, ?_, fun x hx => hle hx⟩
    by_contra hf
    simp only [f, not_lt, max_le_iff, abs_nonpos_iff] at hf
    have h0 : P.height z = 0 := le_antisymm hf.1.1 hz.1
    refine hz.2 (hKW z h0 ?_ hf.1.2)
    have hnorm := hψ.norm_eq_one z hz.1
    rw [Complex.norm_eq_sqrt_sq_add_sq, hf.2.1] at hnorm
    simp [Real.sqrt_sq_eq_abs] at hnorm
    exact Complex.ext (by rw [Complex.one_re, ← hnorm, abs_of_nonneg (by linarith [hf.2.2])])
      (by simp [hf.2.1])
  obtain ⟨η, hη, hηm⟩ := (hrigid.and (Ioo_mem_nhdsGT hm)).exists
  filter_upwards [Ioo_mem_nhdsGT he, Ioo_mem_nhdsGT (div_pos hm two_pi_pos)] with a ha ham
  have ha' : a < 1 / 4 := ha.2.trans he'
  let τ : N → ℝ := fun x => (ψ x).arg / (2 * π)
  let χ : N → Circle := fun x =>
    if x ∈ B then Circle.exp (π * (1 + max (-1) (min 1 (τ x / a)))) else 1
  have hχone : ∀ x ∈ P.side, (x ∉ B ∨ x ∉ sheetTube P.height ψ a) → χ x = 1 := by
    intro x hxs hx
    simp only [χ]
    split_ifs with hxB
    · refine exp_clamp_eq_one ha.1 ?_
      have hx' := not_lt.1 fun hlt => (hx.resolve_left (not_not_intro hxB)) ⟨hxs, hlt⟩
      simp only [τ, abs_div, abs_of_pos two_pi_pos, le_div_iff₀ two_pi_pos]
      linarith
    · rfl
  have hχc : ContinuousOn χ {x | 0 ≤ P.height x} := by
    intro x hx
    by_cases hxT : x ∈ T
    · have hcomp := connectedComponentIn_mem_nhdsWithin hψ he he' hxT
      by_cases hxB : x ∈ B
      · have hre := ((mem_sheetTube_iff (hψ.norm_eq_one x hx) he he').1 hxT).2.1
        have hτc : ContinuousAt τ x :=
          (ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (Or.inl hre))
            hψc.continuousAt).div_const _
        have hec : ContinuousAt
            (fun y => Circle.exp (π * (1 + max (-1) (min 1 (τ y / a))))) x := by fun_prop
        refine hec.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [hcomp] with y hy
          simp [χ, hsat x hxB hy]
        · simp [χ, hxB]
      · refine (continuousWithinAt_const (b := (1 : Circle))).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [hcomp] with y hy
          simp only [χ]
          rw [if_neg fun hyB => hxB (hsat y hyB (by
            rw [← connectedComponentIn_eq hy]; exact mem_connectedComponentIn hxT))]
        · simp [χ, hxB]
    · refine (continuousWithinAt_const (b := (1 : Circle))).congr_of_eventuallyEq ?_
        (hχone x hx (Or.inl fun h' => hxT (hB h')))
      have hsin : Real.sin (2 * π * a) < Real.sin (2 * π * e) :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by nlinarith [ha.1, pi_pos]) (by nlinarith [pi_pos])
          (by nlinarith [ha.2, pi_pos])
      have hopen : IsOpen {y : N | (ψ y).re < 0 ∨ Real.sin (2 * π * a) < |(ψ y).im|} :=
        (isOpen_lt (Complex.continuous_re.comp hψc) continuous_const).union
          (isOpen_lt continuous_const (Complex.continuous_im.comp hψc).abs)
      have hxo : (ψ x).re < 0 ∨ Real.sin (2 * π * a) < |(ψ x).im| := by
        by_contra hno
        push Not at hno
        refine hxT ((mem_sheetTube_iff (hψ.norm_eq_one x hx) he he').2 ⟨hx, ?_, by linarith⟩)
        refine hno.1.lt_of_ne fun h0 => ?_
        have hnorm := hψ.norm_eq_one x hx
        rw [Complex.norm_eq_sqrt_sq_add_sq, ← h0] at hnorm
        simp [Real.sqrt_sq_eq_abs] at hnorm
        linarith [Real.sin_le_one (2 * π * e)]
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hxo), self_mem_nhdsWithin] with y hy hys
      refine hχone y hys (Or.inr fun hya => ?_)
      obtain ⟨-, h1, h2⟩ := (mem_sheetTube_iff (hψ.norm_eq_one y hys) ha.1 ha').1 hya
      rcases hy with hy | hy <;> linarith
  have hχU : ∀ x ∈ sideGerm P.height σ η, 0 < P.height x → χ x = 1 := by
    intro x hx h0
    refine hχone x h0.le (or_iff_not_imp_left.2 fun hxB hxa => ?_)
    rw [not_not] at hxB
    have hxW : x ∉ W := fun hxW => (interior_subset hxW h0.le).2 hxB
    obtain ⟨-, h1, h2⟩ := (mem_sheetTube_iff (hψ.norm_eq_one x h0.le) ha.1 ha').1 hxa
    have h3 : Real.sin (2 * π * a) ≤ 2 * π * a := Real.sin_le (by nlinarith [ha.1, pi_pos])
    have h4 : 2 * π * a < m := by
      have := (lt_div_iff₀ two_pi_pos).1 ham.2
      linarith
    have := hmin x ⟨h0.le, hxW⟩
    simp only [f, le_max_iff] at this
    rcases this with (h' | h') | h' | h' <;> linarith [hx.2.1, hx.2.2, hηm.2]
  obtain ⟨θ, hθ, hθe⟩ := hasLiftOn_side_of_rigid P
    hφ.contMDiff.continuous.continuousOn (fun x hx => hφ.norm_eq_one x hx.le) hη.1 hη.2 hχc hχU
  refine ⟨θ, hθ, fun x hxs hx => ?_, fun x hxB hxa => ?_⟩
  · obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 ((hθe x hxs).trans (hχone x hxs hx))
    exact ⟨k, by rw [hk]; field_simp⟩
  · have hτ : |τ x / a| ≤ 1 := by
      rw [abs_div, abs_of_pos ha.1, div_le_one ha.1]
      simp only [τ, abs_div, abs_of_pos two_pi_pos]
      rw [div_le_iff₀ two_pi_pos]
      linarith [hxa.2]
    have h1 := hθe x hxa.1
    simp only [χ, if_pos hxB, min_eq_right (abs_le.1 hτ).2, max_eq_right (abs_le.1 hτ).1] at h1
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h1
    refine ⟨k, ?_⟩
    rw [hk]
    simp only [τ]
    field_simp
    ring

/-- **The bad part of a sheet.**  When the cover of the sheet `φ` is rigid over the small germs of
both parts of the edge, a continuous function of the side is an integer off the narrow tube of
the sheet `ψ` and on its good part, and elsewhere in the tube keeps the angle of `ψ` diminished
by it away from the integers. -/
theorem exists_badPart_correction (hφ : P.IsSheet φ) (hψ : P.IsSheet ψ)
    (hrigid : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ s ∈ ({P.sign, -P.sign} : Set (N → ℝ)),
      (∀ q ∈ sideCover P.height φ, ∃ q', q'.1 ∈ sideGerm P.height s η ∧
        JoinedIn (sideCover P.height φ) q q') ∧
      ∀ Φ : ∀ a b : N × ℝ, Path a b → Multiplicative (ZMod 2),
        IsCocycleOn (sideCover P.height φ) Φ →
        (∀ c d (p : Path c d),
          (∀ u, p u ∈ sideCover P.height φ ∧ (p u).1 ∈ sideGerm P.height s η) → Φ c d p = 1) →
        ∀ c d (p : Path c d), c.1 ∈ sideGerm P.height s η → d.1 ∈ sideGerm P.height s η →
          (∀ u, p u ∈ sideCover P.height φ) → Φ c d p = 1)
    {e : ℝ} (he : 0 < e) (he' : e < 1 / 4) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ β : N → ℝ, ContinuousOn β P.side ∧
      (∀ x ∈ P.side, (x ∉ sheetTube P.height ψ a ∨ x ∈ goodTube P ψ e) → ∃ k : ℤ, β x = k) ∧
      ∀ x ∈ sheetTube P.height ψ a, x ∉ goodTube P ψ e → ∃ k : ℤ,
        (k : ℝ) + a < (ψ x).arg / (2 * π) - β x ∧
        (ψ x).arg / (2 * π) - β x < k + 1 - a := by
  classical
  set T := sheetTube P.height ψ e
  set B₁ := {x ∈ T | ∀ y ∈ P.rim ψ, y ∈ connectedComponentIn T x → P.sign y < 0}
  set B₂ := {x ∈ T | x ∉ B₁ ∧ ∀ y ∈ P.rim ψ, y ∈ connectedComponentIn T x → 0 < P.sign y}
  have hs := P.contMDiff_sign.continuous
  have hcomp : ∀ {x y}, y ∈ connectedComponentIn T x →
      connectedComponentIn T y = connectedComponentIn T x := fun hy =>
    (connectedComponentIn_eq hy).symm
  have hsat₁ : ∀ x ∈ B₁, connectedComponentIn T x ⊆ B₁ := fun x hx y hy =>
    ⟨connectedComponentIn_subset _ _ hy, by rw [hcomp hy]; exact hx.2⟩
  have hsat₂ : ∀ x ∈ B₂, connectedComponentIn T x ⊆ B₂ := fun x hx y hy =>
    ⟨connectedComponentIn_subset _ _ hy, fun h1 => hx.2.1
      ⟨hx.1, by rw [← hcomp hy]; exact h1.2⟩, by rw [hcomp hy]; exact hx.2.2⟩
  filter_upwards [Ioo_mem_nhdsGT he,
    exists_lift_cut (σ := -P.sign) hφ hψ he he' hs.neg (fun x hx => hx.1) hsat₁
      (fun y hy hyr => neg_pos.2 (hy.2 y hyr (mem_connectedComponentIn hy.1)))
      (hrigid.mono fun η hη => hη _ (Or.inr rfl)),
    exists_lift_cut (σ := P.sign) hφ hψ he he' hs (fun x hx => hx.1) hsat₂
      (fun y hy hyr => hy.2.2 y hyr (mem_connectedComponentIn hy.1))
      (hrigid.mono fun η hη => hη _ (Or.inl rfl))] with a ha ⟨θ₁, hθ₁, hint₁, hbad₁⟩
    ⟨θ₂, hθ₂, hint₂, hbad₂⟩
  refine ⟨fun x => θ₁ x / (2 * π) + θ₂ x / (2 * π), (hθ₁.div_const _).add (hθ₂.div_const _),
    fun x hxs hx => ?_, fun x hxa hxg => ?_⟩
  · have hoff : (x ∉ B₁ ∨ x ∉ sheetTube P.height ψ a) ∧
        (x ∉ B₂ ∨ x ∉ sheetTube P.height ψ a) := by
      rcases hx with hx | ⟨-, ⟨y, hy, hy0, hyc⟩, z, hz, hz0, hzc⟩
      · exact ⟨Or.inr hx, Or.inr hx⟩
      · exact ⟨Or.inl fun h' => (h'.2 y hy hyc).not_ge hy0,
          Or.inl fun h' => (h'.2.2 z hz hzc).not_ge hz0⟩
    obtain ⟨k, hk⟩ := hint₁ x hxs hoff.1
    obtain ⟨k', hk'⟩ := hint₂ x hxs hoff.2
    exact ⟨k + k', by simp [hk, hk']⟩
  · have hxT : x ∈ T := sheetTube_mono ha.2.le hxa
    set t := (ψ x).arg / (2 * π) with ht
    obtain ⟨j, hj⟩ : ∃ j : ℤ,
        θ₁ x / (2 * π) + θ₂ x / (2 * π) = j + (1 + t / a) / 2 := by
      by_cases h1 : x ∈ B₁
      · obtain ⟨k, hk⟩ := hbad₁ x h1 hxa
        obtain ⟨k', hk'⟩ := hint₂ x hxa.1 (Or.inl fun h' => h'.2.1 h1)
        exact ⟨k + k', by rw [hk, hk']; push_cast; ring⟩
      · have h2 : x ∈ B₂ := by
          refine ⟨hxT, h1, fun z hz hzc => not_le.1 fun hz0 => hxg ⟨hxT, ?_, z, hz, hz0, hzc⟩⟩
          by_contra hno
          exact h1 ⟨hxT, fun y hy hyc => not_le.1 fun hy0 => hno ⟨y, hy, hy0, hyc⟩⟩
        obtain ⟨k, hk⟩ := hint₁ x hxa.1 (Or.inl h1)
        obtain ⟨k', hk'⟩ := hbad₂ x h2 hxa
        exact ⟨k + k', by rw [hk, hk']; push_cast; ring⟩
    have hlt : |t| < a := by
      rw [ht, abs_div, abs_of_pos two_pi_pos, div_lt_iff₀ two_pi_pos]
      linarith [hxa.2]
    obtain ⟨hlo, hhi⟩ := abs_lt.1 hlt
    have hr : t / a * a = t := div_mul_cancel₀ t ha.1.ne'
    have hr1 : t / a < 1 := (div_lt_one ha.1).2 hhi
    have hr2 : -1 < t / a := by rw [lt_div_iff₀ ha.1]; linarith
    refine ⟨-j - 1, ?_⟩
    beta_reduce
    rw [hj]
    push_cast
    constructor <;>
      nlinarith [mul_pos (show (0 : ℝ) < 1 / 2 - a by linarith [ha.2]) (sub_pos.2 hr1),
        mul_pos (show (0 : ℝ) < 1 / 2 - a by linarith [ha.2]) (neg_lt_iff_pos_add.1 hr2)]

end FarFloer.FibredDetection
