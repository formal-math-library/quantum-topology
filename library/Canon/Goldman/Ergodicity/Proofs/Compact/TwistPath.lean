/-
The twist of an annulus is joined to the identity on representations.
-/
import Canon.Lemmas.Covering.TwistInvariance
import Canon.Lemmas.Covering.UniversalCoverPaths
import Canon.Lemmas.FundamentalGroup.HomeomorphAut
import Canon.Lemmas.Surface.AnnulusTwist
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Twists of annuli and paths of representations

Let a homeomorphism `f` be the twist of an embedded annulus and the identity elsewhere, and let
`ρ` be a representation of the fundamental group in a topological group in which every value is
the end of a curve from `1` that commutes with it.  Read `ρ` as a cocycle on paths.  Multiplying
it by such a curve across the core of the annulus gives, by gluing, a cocycle with values in the
curves of the group: a path of representations from a conjugate of `ρ` to a conjugate of its
composite with the action of `f`.

## Main results

* `Goldman.CompactErgodicity.exists_path_of_twist`: the path of representations.
-/

open Set Function Topology VanKampen
open Surface (AnnulusTwist.twist AnnulusTwist.profile)
open scoped unitInterval

noncomputable section

namespace Goldman.CompactErgodicity

/-- A cocycle on all paths gives a homomorphism of the fundamental group. -/
private theorem exists_hom_of_isCocycleOn {X : Type*} [TopologicalSpace X] {x : X} {K : Type*}
    [Group K] {Φ : ∀ a b : X, Path a b → K} (hΦ : IsCocycleOn univ Φ) :
    ∃ φ : FundamentalGroup.Concat X x →* K,
      ∀ p : Path x x, φ (FundamentalGroup.Concat.mk p) = Φ _ _ p := by
  have hsur : ∀ y : FundamentalGroup.Concat X x, ∃ p, FundamentalGroup.Concat.mk p = y :=
      fun y => by
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath y.unop)
    exact ⟨p, by rw [FundamentalGroup.Concat.mk, hp]; rfl⟩
  choose rep hrep using hsur
  have hwd : ∀ p : Path x x, Φ _ _ (rep (FundamentalGroup.Concat.mk p)) = Φ _ _ p := fun p => by
    have h : (rep (FundamentalGroup.Concat.mk p)).Homotopic p := by
      refine Path.Homotopic.Quotient.eq.1 ?_
      exact congrArg (fun y => FundamentalGroup.toPath (MulOpposite.unop y)) (hrep _)
    refine hΦ.2 _ _ (fun t => mem_univ _) (fun t => mem_univ _) ?_
    let ι : C(X, (univ : Set X)) := ⟨fun y => ⟨y, mem_univ y⟩, by fun_prop⟩
    exact Path.Homotopic.of_forall_eq (p' := (rep _).map ι.continuous) (q' := p.map ι.continuous)
      (fun t => rfl) (fun t => rfl) (h.map ι)
  refine ⟨MonoidHom.mk' (fun y => Φ _ _ (rep y)) fun y z => ?_, hwd⟩
  conv_lhs => rw [← hrep y, ← hrep z, FundamentalGroup.Concat.mk_mul_mk, hwd]
  exact hΦ.1 _ _ (fun _ => mem_univ _) fun _ => mem_univ _

/-- Translation of the strip by whole turns. -/
private def shift (k : ℤ) (y : ℝ × Icc (0 : ℝ) 1) : ℝ × Icc (0 : ℝ) 1 :=
  (y.1 + k * (2 * Real.pi), y.2)

/-- The strip over an annulus, as a map to the space. -/
private def stripMap {X : Type*} [TopologicalSpace X] {e : Circle × Icc (0 : ℝ) 1 → X}
    (he : Continuous e) : C(ℝ × Icc (0 : ℝ) 1, X) :=
  ⟨fun y => e (Circle.exp y.1, y.2), he.comp (by fun_prop)⟩

/-- The pull-back of a cocycle to the strip over an annulus has a potential that a whole turn
multiplies by one element. -/
private theorem exists_potential {X : Type*} [TopologicalSpace X] {K : Type*} [Group K]
    {P : ∀ a b : X, Path a b → K} (hP : IsCocycleOn univ P) {e : Circle × Icc (0 : ℝ) 1 → X}
    (he : Continuous e) :
    ∃ (F : ℝ × Icc (0 : ℝ) 1 → K) (l₀ : K),
      (∀ {y z} (p : Path y z), P _ _ (p.map (stripMap he).continuous) = (F y)⁻¹ * F z) ∧
      ∀ (k : ℤ) y, F (shift k y) = l₀ ^ k * F y := by
  set q := stripMap he
  have : ContractibleSpace (Icc (0 : ℝ) 1) := (convex_Icc 0 1).contractibleSpace ⟨0, by simp⟩
  let o : ℝ × Icc (0 : ℝ) 1 := (0, ⟨0, by simp⟩)
  let F : ℝ × Icc (0 : ℝ) 1 → K := fun y =>
    P _ _ ((PathConnectedSpace.somePath o y).map q.continuous)
  have hF : ∀ {y z} (p : Path y z), P _ _ (p.map q.continuous) = (F y)⁻¹ * F z := fun {y z} p => by
    rw [eq_inv_mul_iff_mul_eq, ← hP.map_trans q (fun _ => mem_univ _)]
    exact hP.map_eq q (fun _ => mem_univ _) _ _
  have hFo : F o = 1 :=
    (hP.map_eq q (fun _ => mem_univ _) (PathConnectedSpace.somePath o o) (Path.refl o)).trans
      (hP.of_forall_eq_const (mem_univ (q o)) _ fun _ => rfl)
  set l₀ := F (shift 1 o)
  have h1 : ∀ y, F (shift 1 y) = l₀ * F y := fun y => by
    let τ : C(ℝ × Icc (0 : ℝ) 1, ℝ × Icc (0 : ℝ) 1) :=
      ⟨shift 1, by unfold shift; fun_prop⟩
    let p := PathConnectedSpace.somePath o y
    have h : P _ _ ((p.map τ.continuous).map q.continuous) = P _ _ (p.map q.continuous) :=
      congr_of_forall_eq P _ _ fun t => by
        change q (shift 1 (p t)) = q (p t)
        simp [q, stripMap, shift, Circle.exp_add]
    rw [hF, hF, hFo, inv_one, one_mul, inv_mul_eq_iff_eq_mul] at h
    exact h
  refine ⟨F, l₀, hF, fun k => ?_⟩
  induction k using Int.induction_on with
  | zero => intro y; simp [shift]
  | succ n ih =>
    intro y
    rw [show shift ((n : ℤ) + 1) y = shift 1 (shift n y) by
      simp [shift]; ring, h1, ih, ← mul_assoc, add_comm, zpow_add, zpow_one]
  | pred n ih =>
    intro y
    have h := h1 (shift (-(n : ℤ) - 1) y)
    rw [show shift 1 (shift (-(n : ℤ) - 1) y) = shift (-(n : ℤ)) y by
      simp [shift]; ring, ih, ← inv_mul_eq_iff_eq_mul] at h
    rw [← h, ← mul_assoc, zpow_sub_one, ← (Commute.self_zpow l₀ (-(n : ℤ))).inv_left.eq]

/-- A path inside an embedded annulus lifts to the strip. -/
private theorem exists_lift {X : Type*} [TopologicalSpace X] {e : Circle × Icc (0 : ℝ) 1 → X}
    (he : IsEmbedding e) {c d : X} (p : Path c d) (hp : ∀ t, p t ∈ range e) :
    ∃ (c' d' : ℝ × Icc (0 : ℝ) 1) (p' : Path c' d'),
      (∀ t, stripMap he.continuous (p' t) = p t) ∧
        c = stripMap he.continuous c' ∧ d = stripMap he.continuous d' := by
  let v : C(I, Circle × Icc (0 : ℝ) 1) := ⟨fun t => he.toHomeomorph.symm ⟨p t, hp t⟩,
    he.toHomeomorph.symm.continuous.comp (p.continuous.subtype_mk hp)⟩
  have hv : ∀ t, e (v t) = p t := fun t =>
    congrArg Subtype.val (he.toHomeomorph.apply_symm_apply ⟨p t, hp t⟩)
  let v₁ : C(I, Circle) := ⟨fun t => (v t).1, by fun_prop⟩
  have h0 : v₁ 0 = Circle.exp (Complex.arg ((v 0).1 : ℂ)) := (Circle.exp_arg _).symm
  set L := Circle.isCoveringMap_exp.liftPath v₁ _ h0
  have hL : ∀ t, Circle.exp (L t) = (v t).1 :=
    congr_fun (Circle.isCoveringMap_exp.liftPath_lifts v₁ _ h0)
  let p' : Path ((L 0, (v 0).2) : ℝ × Icc (0 : ℝ) 1) (L 1, (v 1).2) :=
    ⟨⟨fun t => (L t, (v t).2), by fun_prop⟩, rfl, rfl⟩
  have hp' : ∀ t, stripMap he.continuous (p' t) = p t := fun t => by
    change e (Circle.exp (L t), (v t).2) = p t
    rw [hL, Prod.mk.eta, hv]
  exact ⟨_, _, p', hp', by simpa using (hp' 0).symm, by simpa using (hp' 1).symm⟩

/-- A function on the strip that whole turns keep descends to the space, with value `1` outside
the annulus. -/
private theorem exists_descend {X : Type*} [TopologicalSpace X] {K : Type*} [One K]
    {e : Circle × Icc (0 : ℝ) 1 → X} (he : IsEmbedding e) {φ : ℝ × Icc (0 : ℝ) 1 → K}
    (hφ : ∀ (k : ℤ) y, φ (shift k y) = φ y) :
    ∃ W : X → K, (∀ y, W (stripMap he.continuous y) = φ y) ∧ ∀ y, y ∉ range e → W y = 1 := by
  refine ⟨Function.extend e (fun v => φ (Complex.arg (v.1 : ℂ), v.2)) (1 : X → K), fun y => ?_,
    fun y hy => Function.extend_apply' _ _ _ fun h => hy h⟩
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp y.1))
  have h : (Complex.arg (Circle.exp y.1 : ℂ), y.2) = shift k y := Prod.ext hk rfl
  change Function.extend e _ (1 : X → K) (e (Circle.exp y.1, y.2)) = φ y
  rw [he.injective.extend_apply, h, hφ]

/-- Outside the middle third of the annulus the twist is the identity. -/
private theorem eq_self_of_outer {X : Type*} {e : Circle × Icc (0 : ℝ) 1 → X} {f : X → X}
    (hfe : ∀ p, f (e p) = e (AnnulusTwist.twist 1 p)) (hfo : ∀ y, y ∉ range e → f y = y) {y : X}
    (hy : ∀ v, e v = y → (v.2 : ℝ) < 1 / 3 ∨ 2 / 3 ≤ (v.2 : ℝ)) : f y = y := by
  by_cases hye : y ∈ range e
  · obtain ⟨v, hv⟩ := hye
    rw [← hv, hfe]
    congr 1
    rcases hy v hv with h | h
    · simp [Surface.AnnulusTwist.twist_apply, Surface.AnnulusTwist.profile_of_le h.le]
    · simp [Surface.AnnulusTwist.twist_apply, Surface.AnnulusTwist.profile_of_ge h]
  · exact hfo _ hye

/-- Gauging a cocycle inside the open annulus by a function that is locally constant off the core
glues with the cocycle outside the core. -/
private theorem exists_glued_cocycle {X : Type*} [TopologicalSpace X] [T2Space X] {K : Type*}
    [Group K] {P : ∀ a b : X, Path a b → K} (hP : IsCocycleOn univ P)
    {e : Circle × Icc (0 : ℝ) 1 → X} (he : IsEmbedding e)
    (hopen : IsOpen (e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1})) (W : X → K)
    (hW : ∀ {c' d'} (p' : Path c' d'), ((c'.2 : ℝ) < 1 / 2 ↔ (d'.2 : ℝ) < 1 / 2) →
      (W (stripMap he.continuous c'))⁻¹ * P _ _ (p'.map (stripMap he.continuous).continuous) *
        W (stripMap he.continuous d') = P _ _ (p'.map (stripMap he.continuous).continuous)) :
    ∃ Θ : ∀ a b : X, Path a b → K, IsCocycleOn univ Θ ∧
      (∀ {c d} (p : Path c d), (∀ t, p t ∈ e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}) →
        Θ _ _ p = (W c)⁻¹ * P _ _ p * W d) ∧
      ∀ {c d} (p : Path c d), (∀ t, p t ∉ e '' {p | (p.2 : ℝ) = 1 / 2}) → Θ _ _ p = P _ _ p := by
  set q := stripMap he.continuous
  let L₀ : Set X := e '' {p | (p.2 : ℝ) = 1 / 2}
  let V : Set X := e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}
  have hVr : V ⊆ range e := image_subset_range _ _
  have hL₀ : IsClosed L₀ :=
    ((isClosed_eq (by fun_prop) continuous_const).isCompact.image he.continuous).isClosed
  obtain ⟨Θ, hΘ, hΘV, hΘU⟩ := exists_isCocycleOn_union_of_eq hopen hL₀.isOpen_compl
    ((hP.mono (subset_univ V)).gauge W) (hP.mono (subset_univ L₀ᶜ)) fun {c d} p hpV hpL => by
      obtain ⟨c', d', p', hp', rfl, rfl⟩ := exists_lift he p fun t => hVr (hpV t)
      have hside : (c'.2 : ℝ) < 1 / 2 ↔ (d'.2 : ℝ) < 1 / 2 := by
        have hne : ∀ t, ((p' t).2 : ℝ) ≠ 1 / 2 := fun t ht =>
          hpL t (hp' t ▸ ⟨_, ht, rfl⟩)
        have h := Separation.neg_iff_neg_of_path
          (c := fun y : ℝ × Icc (0 : ℝ) 1 => (y.2 : ℝ) - 1 / 2)
          (N := univ) (L := {y | (y.2 : ℝ) = 1 / 2}) (by fun_prop)
          (fun y _ => by simp [sub_eq_zero]) p' (fun _ => mem_univ _) hne
        simpa [sub_neg] using h
      rw [congr_of_forall_eq P p (p'.map q.continuous) fun t => (hp' t).symm]
      exact hW p' hside
  have huniv : V ∪ L₀ᶜ = univ := eq_univ_of_forall fun y => by
    by_cases hy : y ∈ L₀
    · obtain ⟨p, hp, rfl⟩ := hy
      exact Or.inl ⟨p, ⟨by linarith [show (p.2 : ℝ) = 1 / 2 from hp],
        by linarith [show (p.2 : ℝ) = 1 / 2 from hp]⟩, rfl⟩
    · exact Or.inr hy
  rw [show e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} = V from rfl, huniv] at hΘ
  exact ⟨Θ, hΘ, fun p hp => hΘV p hp, fun p hp => hΘU p hp⟩

variable {X : Type*} [TopologicalSpace X] [T2Space X] [PathConnectedSpace X] {x : X}
  {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

omit [T2Space X] in
/-- A cocycle with values in curves of the group that starts at the cocycle of `ρ` and ends, up to
a gauge, at its pull-back under `f` gives a path of representations. -/
private theorem exists_path_of_cocycle (f : X ≃ₜ X) (ρ : FundamentalGroup.Concat X x →* H)
    {Θ : ∀ a b : X, Path a b → C(ℝ, H)} (hΘ : IsCocycleOn univ Θ)
    (hΘ0 : ∀ {c d : X} (p : Path c d),
      Θ _ _ p 0 = ρ ((UniversalCover.pathTransport x).toFun p))
    (u : X → H) (hΘ1 : ∀ {c d : X} (p : Path c d),
      ρ ((UniversalCover.pathTransport x).toFun (p.map f.continuous)) =
        (u c)⁻¹ * Θ _ _ p 1 * u d) :
    ∃ (γ : Path (f x) x) (Φ : ℝ → (FundamentalGroup.Concat X x →* H)) (a b : H),
      (∀ y, Continuous fun t => Φ t y) ∧ Φ 0 = (MulAut.conj a).toMonoidHom.comp ρ ∧
      Φ 1 = (MulAut.conj b).toMonoidHom.comp (ρ.comp (f.mulAutFundamentalGroup γ).toMonoidHom) := by
  obtain ⟨Ψ, hΨ⟩ := exists_hom_of_isCocycleOn (x := x) hΘ
  let ev : ℝ → C(ℝ, H) →* H := fun t =>
    { toFun := fun h => h t, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let α := PathConnectedSpace.somePath x x
  refine ⟨(PathConnectedSpace.somePath x (f x)).symm, fun t => (ev t).comp Ψ,
    ρ (FundamentalGroup.Concat.mk α), u x, fun y => (Ψ y).continuous, ?_, ?_⟩
  all_goals
    refine MonoidHom.ext fun y => ?_
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath y.unop)
    obtain rfl : FundamentalGroup.Concat.mk p = y := by
      rw [FundamentalGroup.Concat.mk, hp]; rfl
    change Ψ (FundamentalGroup.Concat.mk p) _ = _
    rw [hΨ]
  · rw [hΘ0]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← map_inv,
      ← map_mul, FundamentalGroup.Concat.inv_mk, FundamentalGroup.Concat.mk_mul_mk]
    refine congrArg ρ ?_
    rw [UniversalCover.pathTransport_apply, FundamentalGroup.Concat.mk]
    simp [UniversalCover.anchor, Path.Homotopic.Quotient.trans_assoc, α]
  · have h := hΘ1 p
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      Homeomorph.mulAutFundamentalGroup_concatMk]
    rw [eq_mul_inv_iff_mul_eq, ← eq_inv_mul_iff_mul_eq.1 (h.trans (mul_assoc _ _ _))]
    refine congrArg (u x * ·) (congrArg ρ ?_)
    rw [UniversalCover.pathTransport_apply, FundamentalGroup.Concat.mk]
    simp [UniversalCover.anchor]

omit [PathConnectedSpace X] [T2Space X] in
/-- The gauges of the twist: `W` jumps across the core along a curve commuting with the value of
the core, and `g` measures the twist; they cancel at time one outside the middle third. -/
private theorem exists_gauges (f : X ≃ₜ X) {e : Circle × Icc (0 : ℝ) 1 → X} (he : IsEmbedding e)
    (hfe : ∀ p, f (e p) = e (AnnulusTwist.twist 1 p))
    (hroot : ∀ l : H, ∃ γ : C(ℝ, H), γ 0 = 1 ∧ γ 1 = l ∧ ∀ t, Commute l (γ t))
    {P : ∀ a b : X, Path a b → H} (hP : IsCocycleOn univ P) :
    ∃ (W : X → C(ℝ, H)) (g : X → H), (∀ y, W y 0 = 1) ∧
      (∀ {c' d'} (p' : Path c' d'), ((c'.2 : ℝ) < 1 / 2 ↔ (d'.2 : ℝ) < 1 / 2) →
        let r := p'.map (stripMap he.continuous).continuous
        (W (stripMap he.continuous c'))⁻¹ * ContinuousMap.const ℝ (P _ _ r) *
          W (stripMap he.continuous d') = ContinuousMap.const ℝ (P _ _ r)) ∧
      (∀ y, (∀ v, e v = y → (v.2 : ℝ) < 1 / 3 ∨ 2 / 3 ≤ (v.2 : ℝ)) → W y 1 = g y) ∧
      ∀ {c' d'} (p' : Path c' d'),
        let r := p'.map (stripMap he.continuous).continuous
        P _ _ (r.map f.continuous) =
          (g (stripMap he.continuous c'))⁻¹ * P _ _ r * g (stripMap he.continuous d') := by
  obtain ⟨F, l₀, hF, hFshift⟩ := exists_potential hP he.continuous
  set q := stripMap he.continuous
  have hqe : ∀ y : ℝ × Icc (0 : ℝ) 1, q y = e (Circle.exp y.1, y.2) := fun y => rfl
  obtain ⟨γ, hγ0, hγ1, hγc⟩ := hroot l₀
  -- the jump across the core
  let J : Icc (0 : ℝ) 1 → C(ℝ, H) := fun s => if (s : ℝ) < 1 / 2 then 1 else γ
  have hJc : ∀ (k : ℤ) s t, Commute (l₀ ^ k) (J s t) := fun k s t => by
    simp only [J]
    split_ifs
    · exact Commute.one_right _
    · exact (hγc t).zpow_left k
  have hJ0 : ∀ s, J s 0 = 1 := fun s => by simp only [J]; split_ifs <;> simp [hγ0]
  obtain ⟨W, hW, hWo⟩ := exists_descend he
    (φ := fun y => (ContinuousMap.const ℝ (F y))⁻¹ * J y.2 * ContinuousMap.const ℝ (F y))
    fun k y => ContinuousMap.ext fun t => by
      simp only [ContinuousMap.mul_apply, ContinuousMap.inv_apply, ContinuousMap.const_apply,
        hFshift, mul_inv_rev, mul_assoc]
      rw [show (shift k y).2 = y.2 from rfl, ← mul_assoc (J y.2 t), ← (hJc k y.2 t).eq]
      simp [mul_assoc]
  let T : ℝ × Icc (0 : ℝ) 1 → ℝ × Icc (0 : ℝ) 1 := fun y =>
    (y.1 + 2 * Real.pi * AnnulusTwist.profile y.2, y.2)
  have hfq : ∀ y, f (q y) = q (T y) := fun y => by
    simp [hqe, T, hfe, Surface.AnnulusTwist.twist_apply, Circle.exp_add]
  obtain ⟨g, hg, hgo⟩ := exists_descend he (φ := fun y => (F y)⁻¹ * F (T y)) fun k y => by
    have hT : T (shift k y) = shift k (T y) := by simp [T, shift]; ring
    simp [hT, hFshift, mul_assoc]
  refine ⟨W, g, fun y => ?_, fun {c' d'} p' hside => ?_, fun y hy => ?_, fun {c' d'} p' => ?_⟩
  · by_cases hye : y ∈ range e
    · obtain ⟨v, rfl⟩ := hye
      rw [show e v = q (Complex.arg (v.1 : ℂ), v.2) by simp [hqe], hW]
      simp [hJ0]
    · simp [hWo y hye]
  · have hJ : J c'.2 = J d'.2 := by simp only [J, hside]
    refine ContinuousMap.ext fun t => ?_
    simp [hW, hJ, mul_assoc, q, hF p']
  · by_cases hye : y ∈ range e
    · obtain ⟨v, rfl⟩ := hye
      have hv : e v = q (Complex.arg (v.1 : ℂ), v.2) := by simp [hqe]
      rcases hy v rfl with h | h
      · rw [hv, hW, hg]
        simp [J, T, Surface.AnnulusTwist.profile_of_le h.le, show (v.2 : ℝ) < 2⁻¹ by linarith]
      · have hTs : T (Complex.arg (v.1 : ℂ), v.2) = shift 1 (Complex.arg (v.1 : ℂ), v.2) := by
          simp [T, shift, Surface.AnnulusTwist.profile_of_ge h]
        rw [hv, hW, hg, hTs, hFshift, zpow_one]
        simp [J, show ¬(v.2 : ℝ) < 2⁻¹ by linarith, hγ1, mul_assoc]
    · simp [hWo y hye, hgo y hye]
  · let Tc : C(ℝ × Icc (0 : ℝ) 1, ℝ × Icc (0 : ℝ) 1) := ⟨T, by
      have := Surface.AnnulusTwist.contDiff_profile.continuous
      fun_prop⟩
    intro r
    rw [congr_of_forall_eq P (r.map f.continuous)
      ((p'.map Tc.continuous).map q.continuous) fun t => by simp [r, hfq, Tc, q], hF]
    simp [r, hg, q, hF p', mul_assoc, Tc]

/-- **The twist of an annulus is joined to the identity.**  A homeomorphism that is the twist of
an embedded annulus and the identity elsewhere moves every representation along a path of
representations, up to conjugation, when every value of the group is the end of a curve from `1`
commuting with it. -/
theorem exists_path_of_twist (f : X ≃ₜ X) {e : Circle × Icc (0 : ℝ) 1 → X} (he : IsEmbedding e)
    (hopen : IsOpen (e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (hfe : ∀ p, f (e p) = e (AnnulusTwist.twist 1 p)) (hfo : ∀ y, y ∉ range e → f y = y)
    (hroot : ∀ l : H, ∃ γ : C(ℝ, H), γ 0 = 1 ∧ γ 1 = l ∧ ∀ t, Commute l (γ t))
    (ρ : FundamentalGroup.Concat X x →* H) :
    ∃ (γ : Path (f x) x) (Φ : ℝ → (FundamentalGroup.Concat X x →* H)) (a b : H),
      (∀ y, Continuous fun t => Φ t y) ∧ Φ 0 = (MulAut.conj a).toMonoidHom.comp ρ ∧
      Φ 1 = (MulAut.conj b).toMonoidHom.comp (ρ.comp (f.mulAutFundamentalGroup γ).toMonoidHom) := by
  classical
  -- the cocycle of `ρ` and its potential on the strip
  let P : ∀ a b : X, Path a b → H := fun a b p => ρ ((UniversalCover.pathTransport x).toFun p)
  have hP : IsCocycleOn univ P := by
    refine ⟨fun p q _ _ => ?_, fun p q hp hq hpq => ?_⟩
    · simp only [P, PathTransport.map_trans, map_mul]
    · refine congrArg ρ ((UniversalCover.pathTransport x).map_homotopic ?_)
      exact Path.Homotopic.of_forall_eq (fun t => rfl) (fun t => rfl)
        (hpq.map ⟨Subtype.val, continuous_subtype_val⟩)
  have hcP : IsCocycleOn univ fun a b p => ContinuousMap.const ℝ (P a b p) :=
    ⟨fun p q hp hq => ContinuousMap.ext fun _ => hP.1 p q hp hq,
      fun p q hp hq h => congrArg (ContinuousMap.const ℝ) (hP.2 p q hp hq h)⟩
  obtain ⟨W, g, hW0, hWside, hWg, hgT⟩ := exists_gauges f he hfe hroot hP
  -- gluing
  let L₀ : Set X := e '' {p | (p.2 : ℝ) = 1 / 2}
  let V : Set X := e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}
  let Mid : Set X := e '' {p | 1 / 3 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 / 3}
  have hsnd : Continuous fun p : Circle × Icc (0 : ℝ) 1 => (p.2 : ℝ) := by fun_prop
  have hMid : IsClosed Mid := (((isClosed_le continuous_const hsnd).inter
    (isClosed_le hsnd continuous_const)).isCompact.image he.continuous).isClosed
  have hL₀ : IsClosed L₀ :=
    ((isClosed_eq hsnd continuous_const).isCompact.image he.continuous).isClosed
  obtain ⟨Θ, hΘ, hΘV, hΘU⟩ := exists_glued_cocycle hcP he hopen W fun p' hside => hWside p' hside
  have huniv : V ∪ L₀ᶜ = univ := eq_univ_of_forall fun y => by
    by_cases hy : y ∈ L₀
    · obtain ⟨p, hp, rfl⟩ := hy
      exact Or.inl ⟨p, ⟨by linarith [show (p.2 : ℝ) = 1 / 2 from hp],
        by linarith [show (p.2 : ℝ) = 1 / 2 from hp]⟩, rfl⟩
    · exact Or.inr hy
  have heval : ∀ t : ℝ, IsCocycleOn univ fun c d p => Θ c d p t := fun t =>
    ⟨fun p r hp hr => congrArg (· t) (hΘ.1 p r hp hr),
      fun p r hp hr h => congrArg (· t) (hΘ.2 p r hp hr h)⟩
  -- at time zero
  have hΘ0 : ∀ {c d : X} (p : Path c d), Θ _ _ p 0 = P _ _ p := fun p => by
    refine (heval 0).eq_of_forall_eq hopen hL₀.isOpen_compl (by rw [← huniv]) hP
      (fun {c d} r _ hr => ?_) p fun _ => mem_univ _
    rcases hr with hr | hr
    · rw [hΘV r hr]
      simp [hW0]
    · rw [hΘU r hr]; rfl
  -- at time one
  let u : X → H := fun y => (W y 1)⁻¹ * g y
  have hout : ∀ y ∈ Midᶜ, ∀ v, e v = y → (v.2 : ℝ) < 1 / 3 ∨ 2 / 3 ≤ (v.2 : ℝ) :=
    fun y hy v hv => (lt_or_ge (v.2 : ℝ) (1 / 3)).imp id fun h =>
      le_of_lt (not_le.1 fun h2 => hy ⟨v, ⟨h, h2⟩, hv⟩)
  have hu : ∀ y ∈ Midᶜ, u y = 1 := fun y hy => by simp [u, hWg y (hout y hy)]
  refine exists_path_of_cocycle f ρ hΘ hΘ0 u fun {c d} p => ?_
  have hpull : IsCocycleOn univ fun c d p => P (f c) (f d) (p.map f.continuous) := by
    simpa using hP.comap f.continuous
  refine hpull.eq_of_forall_eq hopen hMid.isOpen_compl (fun y _ => ?_) ((heval 1).gauge u)
    (fun {c d} r _ hr => ?_) p fun _ => mem_univ _
  · by_cases hy : y ∈ Mid
    · obtain ⟨v, ⟨h1, h2⟩, rfl⟩ := hy
      exact Or.inl ⟨v, ⟨by linarith, by linarith⟩, rfl⟩
    · exact Or.inr hy
  rcases hr with hr | hr
  · rw [hΘV r hr]
    obtain ⟨c', d', r', hr', rfl, rfl⟩ := exists_lift he r fun t => image_subset_range _ _ (hr t)
    rw [congr_of_forall_eq P (r.map f.continuous)
        ((r'.map (stripMap he.continuous).continuous).map f.continuous) fun t => by simp [← hr'],
      hgT r', congr_of_forall_eq P r (r'.map (stripMap he.continuous).continuous)
        fun t => (hr' t).symm]
    simp [u, mul_assoc]
  · have hrL : ∀ t, r t ∈ L₀ᶜ := fun t ⟨v, hv, hvt⟩ => hr t
      ⟨v, ⟨by linarith [show (v.2 : ℝ) = 1 / 2 from hv],
        by linarith [show (v.2 : ℝ) = 1 / 2 from hv]⟩, hvt⟩
    rw [congr_of_forall_eq P (r.map f.continuous) r fun t =>
        eq_self_of_outer hfe hfo (hout _ (hr t)), hΘU r hrL,
      hu _ (r.source ▸ hr 0), hu _ (r.target ▸ hr 1)]
    simp

end Goldman.CompactErgodicity
