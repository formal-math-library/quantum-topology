/-
A bundle over the circle cut along a fibre.
-/
import Canon.Lemmas.TopManifold.Closed
import Canon.Lemmas.Topology.BundleOverLine
import Canon.Lemmas.Topology.CircleBundle
import Canon.Manifold3.CutAlongSurface
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Cutting a circle bundle along a fibre

Pulled back along `t ↦ exp (2 π t)` a bundle over the circle is trivial over `[0, 1]`, so when a
fibre is a compact surface `K` the total space cut along it is the product `K × [0, 1]`, with the
two ends over the fibre.

## Main results

* `SkeinStructure.Guts.exists_isCutAlongSurface_of_fibration`
-/

open Set Metric Topology
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

variable {M : Type*} [TopologicalSpace M] (p : C(M, Circle))

/-- The pullback of a bundle over the circle along `t ↦ exp (2 π t)` is locally trivial. -/
theorem exists_trivialization_pullback {F : Type*} [TopologicalSpace F] [Nonempty F] (t₀ : ℝ)
    (e : Bundle.Trivialization F p) (he : Circle.exp (2 * π * t₀) ∈ e.baseSet) :
    ∃ e' : Bundle.Trivialization F
      (fun z : {z : ℝ × M // Circle.exp (2 * π * z.1) = p z.2} => z.1.1), t₀ ∈ e'.baseSet := by
  classical
  let Z := {z : ℝ × M // Circle.exp (2 * π * z.1) = p z.2}
  let B : Set ℝ := (fun t => Circle.exp (2 * π * t)) ⁻¹' e.baseSet
  have hB : IsOpen B := e.open_baseSet.preimage (by fun_prop)
  let d : Z := ⟨(t₀, e.toOpenPartialHomeomorph.symm
      (Circle.exp (2 * π * t₀), Classical.arbitrary F)),
    (e.proj_symm_apply (x := (Circle.exp (2 * π * t₀), Classical.arbitrary F))
      (e.mem_target.2 he)).symm⟩
  let inv : ℝ × F → Z := fun q =>
    if h : Circle.exp (2 * π * q.1) ∈ e.baseSet then
      ⟨(q.1, e.toOpenPartialHomeomorph.symm (Circle.exp (2 * π * q.1), q.2)),
        (e.proj_symm_apply (x := (Circle.exp (2 * π * q.1), q.2)) (e.mem_target.2 h)).symm⟩
    else d
  have hsrc : ∀ z : Z, z.1.1 ∈ B → z.1.2 ∈ e.source := fun z hz =>
    e.mem_source.2 (by rw [← z.2]; exact hz)
  refine ⟨{ toFun := fun z => (z.1.1, (e z.1.2).2)
            invFun := inv
            source := (fun z : Z => z.1.1) ⁻¹' B
            target := B ×ˢ univ
            map_source' := fun z hz => ⟨hz, mem_univ _⟩
            map_target' := fun q hq => by
              simp only [inv, dif_pos (show Circle.exp (2 * π * q.1) ∈ e.baseSet from hq.1)]
              exact hq.1
            left_inv' := fun z hz => by
              simp only [inv, dif_pos (show Circle.exp (2 * π * z.1.1) ∈ e.baseSet from hz)]
              refine Subtype.ext (Prod.ext rfl ?_)
              show e.toOpenPartialHomeomorph.symm (Circle.exp (2 * π * z.1.1), (e z.1.2).2) = z.1.2
              rw [z.2]
              exact e.symm_apply_mk_proj (hsrc z hz)
            right_inv' := fun q hq => by
              simp only [inv, dif_pos (show Circle.exp (2 * π * q.1) ∈ e.baseSet from hq.1)]
              have h := e.apply_symm_apply (x := (Circle.exp (2 * π * q.1), q.2))
                (e.mem_target.2 hq.1)
              exact Prod.ext rfl (by rw [h])
            open_source := hB.preimage (by fun_prop)
            open_target := hB.prod isOpen_univ
            continuousOn_toFun := by
              refine (continuous_fst.comp continuous_subtype_val).continuousOn.prodMk ?_
              exact continuous_snd.comp_continuousOn (e.toOpenPartialHomeomorph.continuousOn.comp
                (continuous_snd.comp continuous_subtype_val).continuousOn
                (fun z hz => hsrc z hz))
            continuousOn_invFun := by
              rw [continuousOn_iff_continuous_domRestrict]
              refine Continuous.congr ?_ fun q => (dif_pos q.2.1).symm
              refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) ?_) _
              exact e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous (by fun_prop) fun q =>
                e.mem_target.2 q.2.1
            baseSet := B
            open_baseSet := hB
            source_eq := rfl
            target_eq := rfl
            proj_toFun := fun _ _ => rfl }, he⟩

/-- **A circle bundle cut along a fibre is a product.** -/
theorem exists_isCutAlongSurface_of_fibration {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [Nonempty K] (hK : TopManifold.IsTopologicalManifold 2 K)
    (h : ∀ z, ∃ e : Bundle.Trivialization (p ⁻¹' {z}) p, z ∈ e.baseSet)
    (φ : K ≃ₜ ↥(p ⁻¹' {1})) :
    ∃ g : K × I → M, Manifold3.IsCutAlongSurface (p ⁻¹' {1}) g ∧
      ∀ q, g q ∈ p ⁻¹' {1} ↔ q.2 = 0 ∨ q.2 = 1 := by
  have hne : Nonempty ↥(p ⁻¹' {1}) := ⟨φ (Classical.arbitrary K)⟩
  have hloc : ∀ t : ℝ, ∃ e : Bundle.Trivialization ↥(p ⁻¹' {1})
      (fun z : {z : ℝ × M // Circle.exp (2 * π * z.1) = p z.2} => z.1.1), t ∈ e.baseSet := by
    intro t
    obtain ⟨e, he⟩ := h (Circle.exp (2 * π * t))
    obtain ⟨ψ⟩ := Bundle.Trivialization.nonempty_homeomorph_fiber h (Circle.exp (2 * π * t)) 1
    exact exists_trivialization_pullback p t (e.transFiberHomeomorph ψ) he
  obtain ⟨e, he⟩ := Bundle.Trivialization.exists_Icc_subset_baseSet hloc (0 : ℝ) 1
  have hmem : ∀ q : K × I, ((q.2 : ℝ), φ q.1) ∈ e.target := fun q =>
    e.mem_target.2 (he q.2.2)
  let Z := fun q : K × I =>
    e.toOpenPartialHomeomorph.symm ((q.2 : ℝ), φ q.1)
  have hZ1 : ∀ q, (Z q).1.1 = (q.2 : ℝ) := fun q => e.proj_symm_apply (hmem q)
  have hp : ∀ q, p (Z q).1.2 = Circle.exp (2 * π * (q.2 : ℝ)) := fun q => by
    rw [← (Z q).2, hZ1]
  let g : K × I → M := fun q => (Z q).1.2
  have hends : ∀ q, g q ∈ p ⁻¹' {1} ↔ q.2 = 0 ∨ q.2 = 1 := by
    intro q
    show p (Z q).1.2 = 1 ↔ _
    rw [hp]
    constructor
    · intro h1
      obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h1
      have hm' : (q.2 : ℝ) = m := by nlinarith [Real.pi_pos]
      have a1 : (0 : ℤ) ≤ m := by exact_mod_cast hm' ▸ q.2.2.1
      have a2 : m ≤ (1 : ℤ) := by exact_mod_cast hm' ▸ q.2.2.2
      rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
      · exact Or.inl (Subtype.ext (by simpa using hm'))
      · exact Or.inr (Subtype.ext (by simpa using hm'))
    · rintro (h | h) <;> simp [h]
  have hinj : ∀ q q', g q = g q' → |(q.2 : ℝ) - q'.2| < 1 → q = q' := by
    intro q q' hgq hlt
    have hexp : Circle.exp (2 * π * (q.2 : ℝ)) = Circle.exp (2 * π * (q'.2 : ℝ)) := by
      rw [← hp, ← hp]
      exact congrArg p hgq
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hexp
    have hm' : (q.2 : ℝ) - q'.2 = m := by nlinarith [Real.pi_pos]
    obtain rfl : m = 0 := by
      rw [hm'] at hlt
      exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    have hq2 : q.2 = q'.2 := Subtype.ext (by simpa [sub_eq_zero] using hm')
    have hZ : Z q = Z q' := Subtype.ext (Prod.ext (by rw [hZ1, hZ1, hq2]) hgq)
    have h' := congrArg (fun z => (e z).2) hZ
    simp only [Z, e.apply_symm_apply (hmem q), e.apply_symm_apply (hmem q')] at h'
    exact Prod.ext (φ.injective h') hq2
  have hgc : Continuous g :=
    (continuous_snd.comp continuous_subtype_val).comp
      (e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
        (show Continuous fun q : K × I => ((q.2 : ℝ), φ q.1) by fun_prop) hmem)
  have hsurj : Function.Surjective g := by
    intro x
    let a := Complex.arg (p x) / (2 * π)
    have hexp : Circle.exp (2 * π * Int.fract a) = p x := by
      rw [show 2 * π * Int.fract a = Complex.arg (p x) - (⌊a⌋ : ℤ) * (2 * π) by
        rw [Int.fract]; simp only [a]; field_simp, Circle.exp_sub]
      simp [Circle.exp_arg]
    let z : {z : ℝ × M // Circle.exp (2 * π * z.1) = p z.2} := ⟨(Int.fract a, x), hexp⟩
    have hz : z ∈ e.source :=
      e.mem_source.2 (he ⟨Int.fract_nonneg a, (Int.fract_lt_one a).le⟩)
    refine ⟨(φ.symm (e z).2, ⟨Int.fract a, Int.fract_nonneg a, (Int.fract_lt_one a).le⟩), ?_⟩
    show (e.toOpenPartialHomeomorph.symm (Int.fract a, φ (φ.symm (e z).2))).1.2 = x
    rw [φ.apply_symm_apply, show e.toOpenPartialHomeomorph.symm (Int.fract a, (e z).2) = z from
      e.symm_apply_mk_proj hz]
  refine ⟨g, ⟨inferInstance, hK.prod_one
    TopManifold.isTopologicalManifold_unitInterval, hgc, hsurj, ?_, ?_, ?_, ?_⟩, hends⟩
  · intro q hq q' hq' hgq
    rw [mem_compl_iff, mem_preimage, hends, not_or] at hq hq'
    refine hinj q q' hgq (abs_lt.2 ⟨?_, ?_⟩) <;>
      linarith [(unitInterval.coe_pos.2 (unitInterval.pos_iff_ne_zero.2 hq.1)),
        (unitInterval.coe_lt_one.2 (unitInterval.lt_one_iff_ne_one.2 hq.2)),
        (unitInterval.coe_pos.2 (unitInterval.pos_iff_ne_zero.2 hq'.1)),
        (unitInterval.coe_lt_one.2 (unitInterval.lt_one_iff_ne_one.2 hq'.2))]
  · rw [hK.boundary_prod_unitInterval]
    exact fun q hq => Or.inr ((hends q).1 hq)
  · intro y hy
    have hy' : ∀ (s : I) (hs : s = 0 ∨ s = 1), ∃! v, g (v, s) = y := by
      intro s hs
      have hexp : Circle.exp (2 * π * (s : ℝ)) = p y := by
        rw [show p y = 1 from hy]; rcases hs with rfl | rfl <;> simp
      let z : {z : ℝ × M // Circle.exp (2 * π * z.1) = p z.2} := ⟨((s : ℝ), y), hexp⟩
      refine ⟨φ.symm (e z).2, ?_, fun v hv => ?_⟩
      · show (e.toOpenPartialHomeomorph.symm ((s : ℝ), φ (φ.symm (e z).2))).1.2 = y
        rw [φ.apply_symm_apply, show e.toOpenPartialHomeomorph.symm ((s : ℝ), (e z).2) = z from
          e.symm_apply_mk_proj (x := z) (e.mem_source.2 (he s.2))]
      · have : Z (v, s) = z := Subtype.ext (Prod.ext (hZ1 _) hv)
        rw [← this]
        show v = φ.symm (e (e.toOpenPartialHomeomorph.symm ((s : ℝ), φ v))).2
        rw [e.apply_symm_apply (hmem (v, s)), φ.symm_apply_apply]
    obtain ⟨a, ha, ha'⟩ := hy' 0 (Or.inl rfl)
    obtain ⟨b, hb, hb'⟩ := hy' 1 (Or.inr rfl)
    refine Set.ncard_eq_two.2 ⟨(a, 0), (b, 1), fun hab => zero_ne_one (congrArg Prod.snd hab),
      Set.ext fun q => ⟨fun (hq : g q = y) => ?_, ?_⟩⟩
    · obtain ⟨v, s⟩ := q
      rcases (hends (v, s)).1 (hq ▸ hy) with rfl | rfl
      · exact Or.inl (Prod.ext (ha' v hq) rfl)
      · exact Or.inr (Prod.ext (hb' v hq) rfl)
    · rintro (rfl | rfl)
      exacts [ha, hb]
  · intro q
    refine ⟨{r | |(r.2 : ℝ) - q.2| < 1 / 2}, (isOpen_lt (by fun_prop)
      continuous_const).mem_nhds (by simp), fun r hr r' hr' hg => hinj r r' hg ?_⟩
    have h1 := abs_lt.1 (show |(r.2 : ℝ) - q.2| < 1 / 2 from hr)
    have h2 := abs_lt.1 (show |(r'.2 : ℝ) - q.2| < 1 / 2 from hr')
    exact abs_lt.2 ⟨by linarith, by linarith⟩

end SkeinStructure.Guts

end
