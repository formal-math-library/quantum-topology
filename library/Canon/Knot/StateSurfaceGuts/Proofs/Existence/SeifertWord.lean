/-
The words of the loops of a Seifert piece against a disc system.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.BundleRegion
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.FreeCommuting
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Subpath

/-!
# Seifert pieces against a disc system

A fibre of a Seifert fibred space is central up to sign in the fundamental group, and a free group
has cyclic centralizers.  So, for a map of the space to a manifold with a disc system, once the
word of one fibre is non-trivial the words of all loops are powers of one element and the word of
no fibre is trivial.

The proof follows the fibre along a path: in a fibred solid torus the orbit loops of two points
are conjugate by the word of a path between them, and each is a non-zero power of the loop once
round its fibre.

## Main results

* `SkeinStructure.Guts.DiscSystem.exists_word_eq_zpow_of_circle`: the words of the loops in a
  circle.
* `SkeinStructure.Guts.DiscSystem.exists_word_mem_zpowers_of_seifertFibration`: the words of
  the loops and of the fibres of a Seifert fibred space.
-/

open Set Topology Metric Manifold3 Filter
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

/-- The action of the circle on the solid torus whose orbits are the fibres of type `(p, q)`. -/
def orbitPoint (p q : ℤ) (θ : Circle) (x : closedBall (0 : ℂ) 1 × Circle) :
    closedBall (0 : ℂ) 1 × Circle :=
  (⟨(θ ^ p : Circle) * (x.1 : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact mem_closedBall_zero_iff.1 x.1.2⟩, θ ^ q * x.2)

/-- The unit moves no point. -/
theorem orbitPoint_one (p q : ℤ) (x : closedBall (0 : ℂ) 1 × Circle) :
    orbitPoint p q 1 x = x := by
  simp [orbitPoint]

namespace DiscSystem

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- **The words of the loops in a circle.**  They are the powers of one element, and a loop with
exponent `0` winds `0` times round the circle under every map. -/
theorem exists_word_eq_zpow_of_circle {Y : Type*} [TopologicalSpace Y] (j : C(Y, X)) {O : Set Y}
    (ρ : Circle ≃ₜ O) {y : Y} (hy : y ∈ O) :
    ∃ c : FreeGroup (Fin m), ∀ (δ : Path y y) (hδ : ∀ t, δ t ∈ O),
      ∃ d : ℤ, D.word (δ.map j.continuous) = c ^ d ∧
        ∀ (f : C(O, Circle)) (q : ℤ),
          (∀ t : I, f ⟨δ t, hδ t⟩ = Circle.exp (q * (2 * π * t)) * f ⟨y, hy⟩) → d = 0 → q = 0 := by
  set z := ρ.symm ⟨y, hy⟩ with hz
  let r : C(ℝ, O) := ⟨fun s => ρ (Circle.exp s * z), by fun_prop⟩
  let jr : C(ℝ, X) := (j.comp ⟨Subtype.val, continuous_subtype_val⟩).comp r
  have hr : ∀ (a : ℤ) (s : ℝ), r ((a : ℝ) * (2 * π) + s) = r s := fun a s => by
    simp [r, Circle.exp_add]
  let F : ℤ → FreeGroup (Fin m) := fun a =>
    D.word ((Path.segment (0 : ℝ) ((a : ℝ) * (2 * π))).map jr.continuous)
  have hF : ∀ a b, F (a + b) = F a * F b := by
    intro a b
    have h := D.word_eq_of_homotopic ((SimplyConnectedSpace.paths_homotopic
      (Path.segment (0 : ℝ) (((a + b : ℤ) : ℝ) * (2 * π)))
      ((Path.segment (0 : ℝ) ((a : ℝ) * (2 * π))).trans
        (Path.segment ((a : ℝ) * (2 * π)) (((a + b : ℤ) : ℝ) * (2 * π))))).map jr)
    rw [Path.map_trans, word_trans] at h
    refine h.trans (congrArg (F a * ·) (word_congr fun t => ?_))
    show jr _ = jr _
    simp only [jr, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    congr 2
    rw [← hr a (Path.segment (0 : ℝ) ((b : ℝ) * (2 * π)) t)]
    simp [Path.segment_apply, AffineMap.lineMap_apply_module]
    ring_nf
  let φ : Multiplicative ℤ →* FreeGroup (Fin m) :=
    MonoidHom.mk' (fun a => F a.toAdd) fun a b => hF a.toAdd b.toAdd
  have hpow : ∀ d, F d = F 1 ^ d := fun d => by
    have h : Multiplicative.ofAdd d = Multiplicative.ofAdd (1 : ℤ) ^ d := by
      rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
    exact (congrArg φ h).trans (map_zpow φ _ d)
  refine ⟨F 1, fun δ hδ => ?_⟩
  let γ : C(I, Circle) := ⟨fun t => ρ.symm ⟨δ t, hδ t⟩ * z⁻¹, by fun_prop⟩
  have hγ0 : γ 0 = Circle.exp 0 := by simp [γ, hz, δ.source, mul_inv_cancel]
  let ψ := Circle.isCoveringMap_exp.liftPath γ 0 hγ0
  have hψ : ∀ t, r (ψ t) = ⟨δ t, hδ t⟩ := fun t => by
    have h := congrFun (Circle.isCoveringMap_exp.liftPath_lifts γ 0 hγ0) t
    simp only [Function.comp_apply] at h
    simp [r, ψ, h, γ]
  obtain ⟨d, hd⟩ := Circle.exp_eq_one.1 (show Circle.exp (ψ 1) = 1 by
    have h := congrFun (Circle.isCoveringMap_exp.liftPath_lifts γ 0 hγ0) 1
    simp only [Function.comp_apply] at h
    refine h.trans ?_
    show ρ.symm ⟨δ 1, hδ 1⟩ * z⁻¹ = 1
    simp [hz])
  let Ψ : Path (0 : ℝ) ((d : ℝ) * (2 * π)) :=
    ⟨ψ, Circle.isCoveringMap_exp.liftPath_zero γ 0 hγ0, hd⟩
  refine ⟨d, ?_, fun f q hf hd0 => ?_⟩
  · rw [← hpow]
    exact (word_congr fun t => congrArg (fun o : O => j o.1) (hψ t).symm).trans
      (D.word_eq_of_homotopic ((SimplyConnectedSpace.paths_homotopic Ψ
        (Path.segment (0 : ℝ) ((d : ℝ) * (2 * π)))).map jr))
  · let u : C(ℝ, Circle) := ⟨fun s => f (r s) * (f ⟨y, hy⟩)⁻¹, by fun_prop⟩
    have hnull : Path.Homotopic (Ψ.cast rfl (by simp [hd0])) (Path.refl (0 : ℝ)) :=
      SimplyConnectedSpace.paths_homotopic _ _
    have hu : ∀ t : I, u (ψ t) = Circle.exp (q * (2 * π * t)) := fun t => by
      simp [u, hψ, hf]
    have hu0 : u 0 = Circle.exp 0 := by
      have h := hu 0
      rw [Circle.isCoveringMap_exp.liftPath_zero γ 0 hγ0] at h
      simpa using h
    have hlift : Circle.isCoveringMap_exp.liftPath (u.comp ψ) 0
        (by simp [hu]) 1 = Circle.isCoveringMap_exp.liftPath (u.comp (ContinuousMap.const I 0)) 0
          (by simp [hu0]) 1 :=
      Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel
        (ContinuousMap.HomotopicRel.comp_continuousMap hnull u) 0 _ _
    have h1 : (fun t : I => (q : ℝ) * (2 * π * t)) =
        Circle.isCoveringMap_exp.liftPath (u.comp ψ) 0 (by simp [hu]) :=
      (Circle.isCoveringMap_exp.eq_liftPath_iff (γ_0 := by simp [hu])).2
        ⟨by fun_prop, funext fun t => (hu t).symm, by simp⟩
    have h2 : (fun _ : I => (0 : ℝ)) =
        Circle.isCoveringMap_exp.liftPath (u.comp (ContinuousMap.const I 0)) 0 (by simp [hu0]) :=
      (Circle.isCoveringMap_exp.eq_liftPath_iff (γ_0 := by simp [hu0])).2
        ⟨continuous_const, funext fun t => by simp [hu0], rfl⟩
    rw [← congrFun h1 1, ← congrFun h2 1] at hlift
    simp [Real.pi_ne_zero] at hlift
    exact hlift

/-- **Seifert fibred spaces have cyclic word image.**  Let `j` map a Seifert fibred space to a
manifold with a disc system.  If some loop in the fibre of `x₁` has a non-trivial word, then the
words of the loops at `x₁` are powers of one element, and every fibre joined to that of `x₁` has a
loop with a non-trivial word. -/
theorem exists_word_mem_zpowers_of_seifertFibration {Y : Type*} [TopologicalSpace Y]
    (S : SeifertFibration Y) (j : C(Y, X)) {x₁ : Y} (δ₀ : Path x₁ x₁)
    (hδ₀ : ∀ t, S.fibres.r x₁ (δ₀ t)) (hh1 : D.word (δ₀.map j.continuous) ≠ 1) :
    (∃ g : FreeGroup (Fin m), ∀ γ : Path x₁ x₁,
      D.word (γ.map j.continuous) ∈ Subgroup.zpowers g) ∧
    ∀ y, Joined x₁ y → ∃ δ : Path y y, (∀ t, S.fibres.r y (δ t)) ∧
      D.word (δ.map j.continuous) ≠ 1 := by
  obtain ⟨h, hδ₀w⟩ : ∃ h, D.word (δ₀.map j.continuous) = h := ⟨_, rfl⟩
  rw [hδ₀w] at hh1
  have hclass : ∀ y, {b | S.fibres.r y b} ∈ S.fibres.classes := fun y => by
    convert S.fibres.mem_classes y using 1
    ext b
    exact ⟨S.fibres.symm', S.fibres.symm'⟩
  -- loops in one fibre
  have hcirc : ∀ y : Y, ∃ c : FreeGroup (Fin m), ∀ (δ : Path y y)
      (hδ : ∀ t, S.fibres.r y (δ t)), ∃ d : ℤ, D.word (δ.map j.continuous) = c ^ d ∧
        ∀ (f : C({b | S.fibres.r y b}, Circle)) (q : ℤ),
          (∀ t : I, f ⟨δ t, hδ t⟩ =
            Circle.exp (q * (2 * π * t)) * f ⟨y, S.fibres.refl' y⟩) → d = 0 → q = 0 := fun y =>
    exists_word_eq_zpow_of_circle j (S.isCircle _ (hclass y)).some.symm (S.fibres.refl' y)
  choose c hc using hcirc
  -- the invariant along a path
  let Good : Y → FreeGroup (Fin m) → Prop := fun y g =>
    (∀ δ : Path y y, (∀ t, S.fibres.r y (δ t)) →
      Commute (g * D.word (δ.map j.continuous) * g⁻¹) h) ∧
    ∃ δ : Path y y, (∀ t, S.fibres.r y (δ t)) ∧ D.word (δ.map j.continuous) ≠ 1
  have hgood : Good x₁ 1 := by
    refine ⟨fun δ hδ => ?_, δ₀, hδ₀, hδ₀w ▸ hh1⟩
    obtain ⟨d, hd, -⟩ := hc x₁ δ hδ
    obtain ⟨d₀, hd₀, -⟩ := hc x₁ δ₀ hδ₀
    rw [one_mul, inv_one, mul_one, hd, ← hδ₀w, hd₀]
    exact Commute.zpow_zpow_self _ _ _
  have hloc : ∀ {y y' : Y} (γ : Path y y') (s : I), ∀ᶠ t in 𝓝 s,
      (Good (γ t) (D.word ((γ.subpath 0 t).map j.continuous)) ↔
        Good (γ s) (D.word ((γ.subpath 0 s).map j.continuous))) := by
    intro y y' γ s
    obtain ⟨N, p, q, e, hN, hsat, -, hq, hcomap⟩ :=
      S.exists_fibredSolidTorus _ (hclass (γ s))
    have hNs : N ∈ 𝓝 (γ s) :=
      nhds_le_nhdsSet (show γ s ∈ {b | S.fibres.r (γ s) b} from S.fibres.refl' _) hN
    have hfib : ∀ (a : N) (b : Y), S.fibres.r a b → b ∈ N := fun a b hab =>
      hsat _ (hclass a) ⟨a, S.fibres.refl' _, a.2⟩ hab
    let orbit : C(I × N, Y) := ⟨fun u => (e.symm (orbitPoint p q
      (Circle.exp (2 * π * u.1)) (e u.2))).1, by
        have h : Continuous fun u : I × N => orbitPoint p q (Circle.exp (2 * π * u.1)) (e u.2) := by
          have he : Continuous fun u : I × N => Circle.exp (2 * π * u.1) := by fun_prop
          exact Continuous.prodMk (Continuous.subtype_mk ((continuous_subtype_val.comp
            (he.zpow p)).mul (by fun_prop)) _) ((he.zpow q).mul (by fun_prop))
        fun_prop⟩
    have horbit : ∀ t (a : N), S.fibres.r a (orbit (t, a)) := fun t a => by
      have h : (Setoid.comap e (fibredSolidTorus p q)).r a
          (e.symm (orbitPoint p q (Circle.exp (2 * π * t)) (e a))) :=
        ⟨Circle.exp (2 * π * t), by simp [orbitPoint], by simp [orbitPoint]⟩
      rw [← hcomap] at h
      exact h
    have hend : ∀ a : N, orbit (0, a) = a ∧ orbit (1, a) = a := fun a => by
      simp [orbit, orbitPoint_one]
    let loop : ∀ a : N, Path (a : Y) a := fun a =>
      ⟨⟨fun t => orbit (t, a), by fun_prop⟩, (hend a).1, (hend a).2⟩
    -- the condition read on the orbit loop
    have hiff : ∀ (a : N) (g : FreeGroup (Fin m)), Good a g ↔
        D.word ((loop a).map j.continuous) ≠ 1 ∧
          Commute (g * D.word ((loop a).map j.continuous) * g⁻¹) h := by
      intro a g
      obtain ⟨d, hd, hwind⟩ := hc a (loop a) fun t => horbit t a
      have hd0 : d ≠ 0 := fun hd0 => hq (hwind
        ⟨fun b => (e ⟨b.1, hfib a b.1 b.2⟩).2, by fun_prop⟩ q (fun t => by
          show (e ⟨orbit (t, a), _⟩).2 = _
          simp [orbit, orbitPoint, ← Circle.exp_intCast_mul]) hd0)
      refine ⟨fun ⟨h1, δ, hδ, hδ1⟩ => ⟨?_, h1 _ fun t => horbit t a⟩,
        fun ⟨h1, h2⟩ => ⟨fun δ hδ => ?_, loop a, fun t => horbit t a, h1⟩⟩
      · obtain ⟨d', hd', -⟩ := hc a δ hδ
        intro h0
        have hc1 : c a = 1 :=
          zpow_left_injective hd0 (show c a ^ d = 1 ^ d by rw [← hd, h0, one_zpow])
        exact hδ1 (by rw [hd', hc1, one_zpow])
      · obtain ⟨d', hd', -⟩ := hc a δ hδ
        refine commute_trans_of_ne_one (fun e => h1 (conj_eq_one_iff.1 e)) ?_ h2
        rw [Commute.conj_iff, hd, hd']
        exact Commute.zpow_zpow_self _ _ _
    obtain ⟨ε, hε, hball⟩ :=
      Metric.mem_nhds_iff.1 (γ.continuous.continuousAt.preimage_mem_nhds hNs)
    filter_upwards [Metric.ball_mem_nhds s hε] with t ht
    have hseg : ∀ u, γ.subpath s t u ∈ N := by
      intro u
      obtain ⟨v, hv, e'⟩ : γ.subpath s t u ∈ γ '' uIcc s t := by
        rw [← Path.range_subpath]
        exact mem_range_self u
      rw [← e']
      refine hball ?_
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at ht ⊢
      have hv' : (v : ℝ) ∈ uIcc (s : ℝ) t := by
        simp only [mem_uIcc, Subtype.coe_le_coe] at hv ⊢
        exact hv
      exact (abs_sub_left_of_mem_uIcc hv').trans_lt ht
    have hsN : γ s ∈ N := mem_of_mem_nhds hNs
    have htN : γ t ∈ N := hball ht
    let a : N := ⟨γ s, hsN⟩
    let b : N := ⟨γ t, htN⟩
    have hsq : D.word ((loop a).map j.continuous) * D.word ((γ.subpath s t).map j.continuous) =
        D.word ((γ.subpath s t).map j.continuous) * D.word ((loop b).map j.continuous) :=
      word_square ⟨fun u : I × I => j (orbit (u.1, ⟨γ.subpath s t u.2, hseg _⟩)), by fun_prop⟩
        _ _ _ _ (fun u => by simp [loop, a]) (fun u => by simp [loop, b])
        (fun u => congrArg j (hend ⟨γ.subpath s t u, hseg u⟩).1.symm)
        (fun u => congrArg j (hend ⟨γ.subpath s t u, hseg u⟩).2.symm)
    have hsplit : D.word ((γ.subpath 0 t).map j.continuous) =
        D.word ((γ.subpath 0 s).map j.continuous) *
          D.word ((γ.subpath s t).map j.continuous) := by
      rw [← word_trans, ← Path.map_trans]
      exact D.word_eq_of_homotopic
        ((Path.Homotopic.symm ⟨Path.Homotopy.subpathTransSubpath γ 0 s t⟩).map j)
    have hb := hiff b (D.word ((γ.subpath 0 t).map j.continuous))
    have ha := hiff a (D.word ((γ.subpath 0 s).map j.continuous))
    refine hb.trans (Iff.trans ?_ ha.symm)
    rw [hsplit]
    set gs := D.word ((γ.subpath 0 s).map j.continuous)
    set w := D.word ((γ.subpath s t).map j.continuous)
    set La := D.word ((loop a).map j.continuous)
    have e1 : D.word ((loop b).map j.continuous) = w⁻¹ * La * w := by
      rw [mul_assoc, hsq, inv_mul_cancel_left]
    rw [e1, show gs * w * (w⁻¹ * La * w) * (gs * w)⁻¹ = gs * La * gs⁻¹ by group,
      ne_eq, show w⁻¹ * La * w = 1 ↔ La = 1 by
        simpa using conj_eq_one_iff (a := w⁻¹) (b := La)]
  have htransport : ∀ {y : Y} (γ : Path x₁ y), Good y (D.word (γ.map j.continuous)) := by
    intro y γ
    have hlc : IsLocallyConstant fun s : I =>
        Good (γ s) (D.word ((γ.subpath 0 s).map j.continuous)) :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun s => (hloc γ s).mono fun t ht => propext ht
    have h01 := hlc.apply_eq_of_preconnectedSpace 0 1
    simp only [γ.source, γ.target] at h01
    have e0 : D.word ((γ.subpath 0 0).map j.continuous) = 1 :=
      (word_congr (γ' := Path.refl (j (γ 0))) fun t => by simp).trans (D.crossings.hol_refl _)
    have e1 : D.word ((γ.subpath 0 1).map j.continuous) = D.word (γ.map j.continuous) :=
      word_congr fun t => by simp
    rw [e0, e1] at h01
    exact h01.mp hgood
  refine ⟨?_, fun y ⟨γ⟩ => (htransport γ).2⟩
  have hconst : ∀ γ : Path x₁ x₁, Commute (D.word (γ.map j.continuous) ^ 2) h := fun γ =>
    sq_commute_of_commute_conj hh1 (hδ₀w ▸ (htransport γ).1 δ₀ hδ₀)
  let H : Subgroup (FreeGroup (Fin m)) :=
    { carrier := {g | ∃ γ : Path x₁ x₁, D.word (γ.map j.continuous) = g}
      one_mem' := ⟨Path.refl x₁, (word_congr (γ' := Path.refl (j x₁)) fun _ => rfl).trans
        (D.crossings.hol_refl _)⟩
      mul_mem' := by
        rintro _ _ ⟨γ, rfl⟩ ⟨γ', rfl⟩
        exact ⟨γ.trans γ', by rw [Path.map_trans, word_trans]⟩
      inv_mem' := by
        rintro _ ⟨γ, rfl⟩
        exact ⟨γ.symm, (word_congr (γ' := (γ.map j.continuous).symm) fun t => rfl).trans
          (D.word_symm _)⟩ }
  obtain ⟨g, hg⟩ := exists_le_zpowers_of_sq_commute H (⟨δ₀, hδ₀w⟩ : h ∈ H) hh1
    (by rintro _ ⟨γ, rfl⟩; exact hconst γ)
  exact ⟨g, fun γ => hg ⟨γ, rfl⟩⟩

end DiscSystem

end SkeinStructure.Guts

end
