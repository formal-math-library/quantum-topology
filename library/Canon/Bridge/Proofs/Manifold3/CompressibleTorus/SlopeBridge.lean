/-
A manifold obtained from a core of a cusped hyperbolic manifold by Dehn filling along any simple
closed curves is the model of filling data.
-/
import Canon.Bridge.Proofs.Manifold3.CompressibleTorus.TorusExtension
import Canon.Lemmas.Hyperbolic.PinchedFilling.ModelFilling

/-!
# From slope curves to filling data

Filling data fix the slopes as straight lines in the coordinates of the cusps.  A solid torus
glued along any curve is one glued along the straight line of its class: the coordinates of the
cusp are changed by the integer matrix of the gluing map, and what is left of the gluing map
keeps the class of the meridian, so extends over the solid torus.

## Main results

* `Manifold3.CompressibleTorus.exists_reparametrised_chart`
* `Manifold3.CompressibleTorus.exists_monomial_extension`
* `Manifold3.CompressibleTorus.exists_isDehnFillingGluing_model`
* `Manifold3.CompressibleTorus.exists_fillingData_model_homeomorph`
-/

noncomputable section

open Set Metric Topology Function
open Hyperbolic (CompleteStructure UpperHalfSpace)

namespace Manifold3.CompressibleTorus

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- A cusp chart in the coordinates changed by an invertible integer matrix. -/
theorem exists_reparametrised_chart (C : S.CuspChart) (U : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) :
    ∃ C' : S.CuspChart, range C'.E = range C.E ∧
      (∀ I : Set ℝ, C'.E '' {q | (q.2.2 : ℝ) ∈ I} = C.E '' {q | (q.2.2 : ℝ) ∈ I}) ∧
      ∀ p t, C'.E (p.1, p.2, t) =
        C.E ((Torus.monomialHomeo U p).1, (Torus.monomialHomeo U p).2, t) := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := U
  let μ : Circle × Circle ≃ₜ Circle × Circle := Torus.monomialHomeo U
  let h : Circle × Circle × Ici (1 : ℝ) ≃ₜ Circle × Circle × Ici (1 : ℝ) :=
    ((Homeomorph.prodAssoc _ _ _).symm.trans (μ.prodCongr (Homeomorph.refl _))).trans
      (Homeomorph.prodAssoc _ _ _)
  have hlev : ∀ I : Set ℝ, (C.E ∘ h) '' {q | (q.2.2 : ℝ) ∈ I} = C.E '' {q | (q.2.2 : ℝ) ∈ I} :=
    fun I => by
      rw [image_comp]
      congr 1
      ext q
      constructor
      · rintro ⟨q', hq', rfl⟩
        exact hq'
      · exact fun hq => ⟨h.symm q, hq, h.apply_symm_apply q⟩
  refine ⟨{ g := C.g
            w := A 0 0 * C.w + A 1 0 * C.v
            v := A 0 1 * C.w + A 1 1 * C.v
            E := C.E ∘ h
            linearIndependent := ?_
            isClosedEmbedding := C.isClosedEmbedding.comp h.isClosedEmbedding
            apply_exp := fun x y t => ?_ }, h.surjective.range_comp C.E, hlev, fun p t => rfl⟩
  · refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have hsum : ((A 0 0 : ℝ) * a + A 0 1 * b) • C.w + ((A 1 0 : ℝ) * a + A 1 1 * b) • C.v = 0 := by
      simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_intCast] at hab ⊢
      linear_combination hab
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 C.linearIndependent _ _ hsum
    obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin 2) (Fin 2) ℤ, B * A = 1 := ⟨_, U.inv_mul⟩
    have e : ∀ i j, (B i 0 : ℝ) * A 0 j +
        B i 1 * A 1 j = if i = j then 1 else 0 := fun i j => by
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M i j) hB
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at this
      split_ifs at this ⊢ <;> exact_mod_cast this
    have e00 := e 0 0
    have e01 := e 0 1
    have e10 := e 1 0
    have e11 := e 1 1
    norm_num at e00 e01 e10 e11
    constructor
    · linear_combination (B 0 0 : ℝ) * h1 +
        (B 0 1 : ℝ) * h2 - a * e00 - b * e01
    · linear_combination (B 1 0 : ℝ) * h1 +
        (B 1 1 : ℝ) * h2 - a * e10 - b * e11
  · have hexp : ∀ m n : ℤ, Circle.exp (2 * Real.pi * x) ^ m * Circle.exp (2 * Real.pi * y) ^ n =
        Circle.exp (2 * Real.pi * (m * x + n * y)) := fun m n => by
      rw [← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, ← Circle.exp_add]
      congr 1
      ring
    show C.E ((Torus.monomialMap A (Circle.exp (2 * Real.pi * x), Circle.exp (2 * Real.pi * y))).1,
      (Torus.monomialMap A (Circle.exp (2 * Real.pi * x), Circle.exp (2 * Real.pi * y))).2, t) = _
    rw [Torus.monomialMap_apply, hexp, hexp, C.apply_exp]
    congr 2
    refine UpperHalfSpace.ext ?_ rfl
    simp only [UpperHalfSpace.mk_z]
    push_cast
    ring

/-- A gluing map of a solid torus is an integer matrix up to a homeomorphism of the solid
torus. -/
theorem exists_monomial_extension (φ : Circle × Circle ≃ₜ Circle × Circle) :
    ∃ (U : (Matrix (Fin 2) (Fin 2) ℤ)ˣ)
      (τ : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle),
      ∀ p, τ (Manifold3.torusToSolidTorus p) =
        Manifold3.torusToSolidTorus ((Torus.monomialHomeo U).symm (φ p)) := by
  obtain ⟨A, hA, -⟩ := Torus.exists_homotopic_monomialMap
    (φ : C(Circle × Circle, Circle × Circle))
  obtain ⟨B, hB, -⟩ := Torus.exists_homotopic_monomialMap
    (φ.symm : C(Circle × Circle, Circle × Circle))
  have hAB : A * B = 1 := Torus.monomialMap_homotopic_iff.1 (by
    rw [Torus.monomialMap_mul, Torus.monomialMap_one]
    have h := hA.comp hB
    rw [show (φ : C(Circle × Circle, Circle × Circle)).comp
      (φ.symm : C(Circle × Circle, Circle × Circle)) = ContinuousMap.id _ from
        ContinuousMap.ext φ.apply_symm_apply] at h
    exact h.symm)
  let U : (Matrix (Fin 2) (Fin 2) ℤ)ˣ := ⟨A, B, hAB, mul_eq_one_comm.1 hAB⟩
  have hhom : ((φ.trans (Torus.monomialHomeo U).symm : Circle × Circle ≃ₜ Circle × Circle) :
      C(Circle × Circle, Circle × Circle)).Homotopic (ContinuousMap.id _) := by
    have h := (ContinuousMap.Homotopic.refl (Torus.monomialMap B)).comp hA
    rw [← Torus.monomialMap_mul, mul_eq_one_comm.1 hAB, Torus.monomialMap_one] at h
    exact h
  obtain ⟨τ, hτ⟩ := exists_homeomorph_extension_of_degree_eq_zero
    (φ.trans (Torus.monomialHomeo U).symm) (by
      rw [Circle.degree_eq_of_homotopic
        ((ContinuousMap.Homotopic.refl _).comp (hhom.comp (.refl _))),
        show ContinuousMap.snd.comp ((ContinuousMap.id (Circle × Circle)).comp Torus.loopFst) =
          ContinuousMap.const Circle 1 from rfl, Circle.degree_const])
  exact ⟨U, τ, fun p => hτ p.1 p.2⟩

variable {ι : Type} [TopologicalSpace ι] [DiscreteTopology ι] [Finite ι]

/-- The model is the filling of the core at height two along the circles `u ↦ (u, 1)`. -/
theorem exists_isDehnFillingGluing_model (D : S.FillingData ι) {N : Set X} (hN : N = D.core 2)
    (T : ι → Set N) (hT : ∀ i, T i = Subtype.val ⁻¹' ((D.chart i).E '' {q | (q.2.2 : ℝ) = 2}))
    (c : ι → Circle → N)
    (hc : ∀ i u, (c i u : X) = (D.chart i).E (u, 1, Hyperbolic.rayTwo)) :
    ∃ (j : N → D.Model) (g : ι → closedBall (0 : ℂ) 1 × Circle → D.Model),
      Manifold3.IsDehnFillingGluing j g T c := by
  subst hN
  have ha := D.isClosedEmbedding_seamCore
  have hb := CompleteStructure.FillingData.isClosedEmbedding_seamTorus (ι := ι)
  let j : D.core 2 → D.Model := GluedSpace.inl D.seamCore CompleteStructure.FillingData.seamTorus
  let g : ι → closedBall (0 : ℂ) 1 × Circle → D.Model := fun i x =>
    GluedSpace.inr D.seamCore CompleteStructure.FillingData.seamTorus (i, x)
  have hseam : ∀ i p, j (D.seamCore (i, p)) = g i (Manifold3.torusToSolidTorus p) :=
    fun i p => GluedSpace.inl_seam (i, p)
  have hmem : ∀ i (y : D.core 2), y ∈ T i ↔ ∃ p, D.seamCore (i, p) = y := fun i y => by
    rw [hT]
    constructor
    · rintro ⟨⟨u, v, t⟩, ht, hq⟩
      obtain rfl : t = Hyperbolic.rayTwo := Subtype.ext ht
      exact ⟨(u, v), Subtype.ext hq⟩
    · rintro ⟨p, rfl⟩
      exact ⟨(p.1, p.2, Hyperbolic.rayTwo), rfl, rfl⟩
  have hmk : ∀ i : ι, IsClosedEmbedding fun x : closedBall (0 : ℂ) 1 × Circle => (i, x) := fun i =>
    Continuous.isClosedEmbedding (f := fun x : closedBall (0 : ℂ) 1 × Circle => (i, x))
      (by fun_prop) fun _ _ h => (Prod.ext_iff.1 h).2
  refine ⟨j, g, GluedSpace.isClosedEmbedding_inl ha hb,
    fun i => (GluedSpace.isClosedEmbedding_inr ha hb).comp (hmk i), fun i k hik => ?_, ?_,
    fun i => ?_, fun i => ?_, fun i u => ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨x', hx'⟩
    exact hik (Prod.ext_iff.1 (GluedSpace.inr_injective ha.injective hb.injective hx')).1.symm
  · refine eq_univ_of_forall fun m => ?_
    rcases GluedSpace.exists_inl_or_inr m with ⟨y, rfl⟩ | ⟨⟨i, y⟩, rfl⟩
    · exact Or.inl ⟨y, rfl⟩
    · exact Or.inr (mem_iUnion.2 ⟨i, y, rfl⟩)
  · ext m
    constructor
    · rintro ⟨⟨y, rfl⟩, x, hx⟩
      obtain ⟨⟨k, p⟩, hy, hp⟩ := (GluedSpace.inl_eq_inr_iff ha.injective hb.injective).1 hx.symm
      obtain rfl : i = k := (Prod.ext_iff.1 hp).1
      exact ⟨y, (hmem i y).2 ⟨p, hy.symm⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨p, rfl⟩ := (hmem i y).1 hy
      exact ⟨⟨_, rfl⟩, _, (hseam i p).symm⟩
  · ext m
    rw [← Manifold3.range_torusToSolidTorus, ← range_comp]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, (hmem i _).2 ⟨p, rfl⟩, hseam i p⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨p, rfl⟩ := (hmem i y).1 hy
      exact ⟨p, (hseam i p).symm⟩
  · rw [show c i u = D.seamCore (i, (u, 1)) from Subtype.ext (hc i u)]
    exact (hseam i (u, 1)).symm

/-- **Slope bridge.** A space obtained from the core at height two of filling data by attaching
solid tori along its tori with any meridian curves is the model of filling data with the same
core, whose slopes are the classes of these curves. -/
theorem exists_fillingData_model_homeomorph (D : S.FillingData ι) {N : Set X}
    (hN : N = D.core 2) (T : ι → Set N)
    (hT : ∀ i, T i = Subtype.val ⁻¹' ((D.chart i).E '' {q | (q.2.2 : ℝ) = 2}))
    {M : Type*} [TopologicalSpace M] {j : N → M} {c : ι → Circle → N}
    (h : Manifold3.IsDehnFillingVia j T c) :
    ∃ D' : S.FillingData ι, D'.core 2 = D.core 2 ∧ Nonempty (M ≃ₜ D'.Model) := by
  obtain ⟨g, hj, hg, hdisj, hcov, hint, hbd, -⟩ := h
  let P : ι → Circle × Circle → N := fun i p =>
    ⟨(D.chart i).E (p.1, p.2, Hyperbolic.rayTwo), by
      rw [hN]
      exact D.apply_mem_core_iff.2 le_rfl⟩
  have hP : ∀ i, IsEmbedding (P i) := fun i =>
    IsEmbedding.codRestrict ((D.chart i).isClosedEmbedding.isEmbedding.comp
      ((Homeomorph.prodAssoc _ _ _).isEmbedding.comp
        (isEmbedding_prodMkLeft Hyperbolic.rayTwo))) _ _
  have hPr : ∀ i, range (j ∘ P i) = j '' T i := fun i => by
    rw [range_comp, hT]
    congr 1
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, rfl, rfl⟩
    · rintro ⟨⟨u, v, t⟩, ht, hq⟩
      obtain rfl : t = Hyperbolic.rayTwo := Subtype.ext ht
      exact ⟨(u, v), Subtype.ext hq⟩
  -- the gluing maps in the coordinates of the cusps
  have hφ : ∀ i, ∃ φ : Circle × Circle ≃ₜ Circle × Circle,
      ∀ p, j (P i (φ p)) = g i (Manifold3.torusToSolidTorus p) := fun i => by
    obtain ⟨a, ha⟩ := Manifold3.exists_homeomorph_of_range_eq_image
      ((hg i).isEmbedding.comp Manifold3.isEmbedding_torusToSolidTorus)
      (hj.isEmbedding.comp (hP i)) (T := univ) (by
        rw [range_comp, Manifold3.range_torusToSolidTorus, hbd i, ← hPr i, image_univ])
    exact ⟨a.trans (Homeomorph.Set.univ _), fun p => ha p⟩
  choose φ hφ using hφ
  choose U τ hτ using fun i => exists_monomial_extension (φ i)
  choose C' hC'r hC'lev hC'E using fun i => exists_reparametrised_chart (D.chart i) (U i)
  have hdisj' : Pairwise (Function.onFun Disjoint fun i => range (C' i).E) := fun i k hik => by
    show Disjoint (range (C' i).E) (range (C' k).E)
    rw [hC'r, hC'r]
    exact D.disjoint hik
  let D' : S.FillingData ι := ⟨C', hdisj'⟩
  have hcore : D'.core 2 = D.core 2 := by
    ext x
    exact forall_congr' fun i => not_congr (iff_of_eq (congrArg (x ∈ ·) (hC'lev i (Ioi 2))))
  refine ⟨D', hcore, ?_⟩
  let c' : ι → Circle → N := fun i u => P i (Torus.monomialHomeo (U i) (u, 1))
  obtain ⟨j', g', hg'⟩ := exists_isDehnFillingGluing_model D' (hN.trans hcore.symm) T
    (fun i => by rw [hT]; exact congrArg _ (hC'lev i {2}).symm) c'
    (fun i u => (hC'E i (u, 1) Hyperbolic.rayTwo).symm)
  have hτs : ∀ i p, j (P i (Torus.monomialHomeo (U i) p)) =
      g i ((τ i).symm (Manifold3.torusToSolidTorus p)) := fun i p => by
    obtain ⟨q, rfl⟩ := ((φ i).trans (Torus.monomialHomeo (U i)).symm).surjective p
    rw [Homeomorph.trans_apply, Homeomorph.apply_symm_apply, hφ, ← hτ, Homeomorph.symm_apply_apply]
  have hfill : Manifold3.IsDehnFillingGluing j (fun i => g i ∘ (τ i).symm) T c' := by
    have hr : ∀ i, range (g i ∘ (τ i).symm) = range (g i) := fun i =>
      (τ i).symm.surjective.range_comp (g i)
    refine ⟨hj, fun i => (hg i).comp (τ i).symm.isClosedEmbedding,
      fun i k hik => by rw [hr, hr]; exact hdisj i k hik, by simpa only [hr] using hcov,
      fun i => by rw [hr]; exact hint i, fun i => ?_, fun i u => (hτs i (u, 1)).symm⟩
    rw [← Manifold3.range_torusToSolidTorus, ← range_comp, ← hPr i,
      ← (Torus.monomialHomeo (U i)).surjective.range_comp (j ∘ P i)]
    exact congrArg range (funext fun p => (hτs i p).symm)
  obtain ⟨e, -⟩ := hfill.exists_homeomorph hg'
  exact ⟨e⟩

end Manifold3.CompressibleTorus
