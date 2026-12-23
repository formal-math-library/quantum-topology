/-
The canonical correspondence of Euler structures on closed connected manifolds.
-/
import Canon.Lemmas.EulerStructure.CanonicalField
import Canon.Lemmas.EulerStructure.EnclosingBall
import Canon.Lemmas.Manifold.TangentExtension
import Canon.Lemmas.SingularHomology.PointChains

/-!
# The canonical correspondence on a closed connected manifold

On a closed connected manifold a combinatorial and a smooth Euler structure correspond if and only
if the Euler chain lies in an open ball and the smooth structure is the class of a field which
outside the ball equals the singular field of the triangulation.

* `AlgebraicTopology.exists_isCompact_exists_map_eq`: singular chains have compact carriers.
* `SmoothEulerStructure.isCanonical_iff_exists_ball`: the correspondence through an open ball.
-/

open Set Metric Topology
open scoped Manifold

noncomputable section

universe u

namespace AlgebraicTopology

/-- A singular chain of a subset `U` is carried by a compact subset `K` of `U`: its image is the
image of a chain of every set containing `K`. -/
theorem exists_isCompact_exists_map_eq {X : Type u} [TopologicalSpace X] {U : Set X} {n : ℕ}
    (ζ : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of ↥U)).X n) :
    ∃ K ⊆ U, IsCompact K ∧ ∀ V : Set X, K ⊆ V →
      ∃ ζ' : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of ↥V)).X n,
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
            (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, X)))).f n).hom ζ' =
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
            (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X)))).f n).hom ζ := by
  induction (simplexChainBasis (↥U) n).mem_span ζ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨σ, rfl⟩ := hx
    rw [simplexChainBasis_apply]
    refine ⟨range fun w => (σ w : X), ?_, isCompact_range (by fun_prop), fun V hV => ?_⟩
    · rintro _ ⟨w, rfl⟩
      exact (σ w).2
    · refine ⟨simplexChain (⟨fun w => ⟨σ w, hV ⟨w, rfl⟩⟩, by fun_prop⟩ :
        C(stdSimplex ℝ (Fin (n + 1)), V)), ?_⟩
      rw [map_simplexChain, map_simplexChain]
      rfl
  | zero => exact ⟨∅, empty_subset _, isCompact_empty, fun V _ => ⟨0, by simp⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨K, hK, hKc, h⟩ := hx
    obtain ⟨K', hK', hKc', h'⟩ := hy
    refine ⟨K ∪ K', union_subset hK hK', hKc.union hKc', fun V hV => ?_⟩
    obtain ⟨a, ha⟩ := h V (subset_union_left.trans hV)
    obtain ⟨b, hb⟩ := h' V (subset_union_right.trans hV)
    exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
  | smul c x _ hx =>
    obtain ⟨K, hK, hKc, h⟩ := hx
    refine ⟨K, hK, hKc, fun V hV => ?_⟩
    obtain ⟨a, ha⟩ := h V hV
    refine ⟨c • a, ?_⟩
    rw [map_zsmul, ha, ← map_zsmul]
    exact congrArg _ (int_smul_eq_zsmul _ c x).symm

end AlgebraicTopology

/-- Two vectors are nowhere opposite, and not zero, exactly when the segment between them misses
the origin. -/
theorem not_sameRay_neg_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {a b : V} :
    ¬ SameRay ℝ a (-b) ↔ ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • a + t • b ≠ 0 := by
  rw [← not_iff_not]
  push Not
  constructor
  · rintro (rfl | hb | ⟨p, q, hp, hq, h⟩)
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨1, by simp, by simpa using hb⟩
    · refine ⟨q / (p + q), ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩, ?_⟩
      have h1 : 1 - q / (p + q) = (p + q)⁻¹ * p := by field_simp; ring
      rw [h1, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, h, smul_neg, neg_add_cancel,
        smul_zero]
  · rintro ⟨t, ⟨h0, h1⟩, h⟩
    rcases h0.eq_or_lt with rfl | h0
    · simp at h
      exact Or.inl h
    rcases h1.eq_or_lt with rfl | h1
    · simp at h
      exact Or.inr (Or.inl (by simp [h]))
    · exact Or.inr (Or.inr ⟨1 - t, t, by linarith, h0, by
        rw [smul_neg]
        exact eq_neg_of_add_eq_zero_left h⟩)

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The points where two continuous fields have no zeros and are not opposite form an open
set. -/
theorem isOpen_setOf_not_sameRay_neg {u w : ∀ x : M, TangentSpace I x}
    (hu : Continuous fun x => (⟨x, u x⟩ : TangentBundle I M))
    (hw : Continuous fun x => (⟨x, w x⟩ : TangentBundle I M)) :
    IsOpen {x | ¬ SameRay ℝ (u x) (-w x)} := by
  simp only [not_sameRay_neg_iff]
  refine isOpen_iff_eventually.2 fun x hx => ?_
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
  have h : IsOpen {z : M × ℝ | (1 - z.2) • u z.1 + z.2 • w z.1 ≠ 0} :=
    isOpen_setOf_tangent_ne_zero (p := Prod.fst) (continuous_tangent_smul_add_smul
      (p := Prod.fst) (hu.comp continuous_fst) (hw.comp continuous_fst)
      (by fun_prop) continuous_snd)
  exact h.mem_nhds (hx t ht)

end Manifold

namespace SmoothEulerStructure

open Topology.CWComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **The correspondence through an open ball.**  On a closed connected manifold the combinatorial
Euler structure `e'` and the smooth Euler structure `e` correspond if and only if `e'` is the class
of an Euler chain with the barycentres as points which lies in the image of the open unit ball
under an open embedding `φ` of the model vector space, and `e` is the class of a field which
outside this ball equals the singular field of the triangulation. -/
theorem isCanonical_iff_exists_ball [BoundarylessManifold I M] [ConnectedSpace M]
    {T : TriangulationB M} [cw : CWComplex (univ : Set M)]
    [fin : CWComplex.Finite (univ : Set M)] {e' : EulerStructure M}
    {e : SmoothEulerStructure I M} :
    IsCanonical I T e' e ↔ T.IsOfClass I 1 ∧
      (∀ n (i : cell (univ : Set M) n), ∃ s ∈ T.complex.faces,
        s.card = n.succ ∧ closedCell n i = T.simplex s) ∧
      (∀ s ∈ T.complex.faces, ∃ (n : ℕ) (i : cell (univ : Set M) n),
        s.card = n.succ ∧ closedCell n i = T.simplex s) ∧
      ∃ ξ : EulerChain M, EulerStructure.mk ξ = e' ∧
        (∀ (c : Σ n, cell (univ : Set M) n) (s : Finset (Fin T.numVertices)),
          s ∈ T.complex.faces → closedCell c.1 c.2 = T.simplex s →
            T.IsBarycentre s (ξ.point c)) ∧
        ∃ φ : E → M, IsOpenEmbedding φ ∧
          (∃ ζ : (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of ↥(φ '' ball (0 : E) 1))).X 1,
            ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
                (⟨Subtype.val, continuous_subtype_val⟩ :
                  C(↥(φ '' ball (0 : E) 1), M)))).f 1).hom ζ = ξ.chain) ∧
          ∃ (u : ∀ x : M, TangentSpace I x) (hu : IsRelativeVectorField I u),
            SmoothEulerStructure.mk u hu = e ∧
              T.IsCanonicalFieldOn I u (φ '' ball (0 : E) 1)ᶜ := by
  have : CompactSpace T.complex.stdRealization := inferInstance
  have : CompactSpace M := T.toHomeomorph.compactSpace
  have : T2Space M := T.toHomeomorph.t2Space
  have : FiniteDimensional ℝ E := FiniteDimensional.of_locallyCompact_manifold M I
  have huniv : ∀ x : M, connectedComponent x = univ := PreconnectedSpace.connectedComponent_eq_univ
  refine and_congr_right fun hT => and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun ξ => and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨B, hB, ⟨ζ, hζ⟩, u, v, hu, hue, hv, hne⟩
    obtain ⟨φ, hφ, hBφ⟩ := hB (Classical.arbitrary M)
    rw [huniv, inter_univ, Manifold.interior_range_closedBall I hφ] at hBφ
    -- the open ball as the image of the model vector space
    obtain ⟨ψ, hψ, hψr⟩ := Manifold.exists_isOpenEmbedding_range_eq_image_ball I hφ
    rw [← hBφ] at hψr
    -- a compact subset of the ball outside which nothing has to be changed
    obtain ⟨w, hw, hwT⟩ := hT.exists_continuous_isCanonicalFieldOn
    obtain ⟨K, hKB, hK, hKζ⟩ := AlgebraicTopology.exists_isCompact_exists_map_eq ζ
    have hvw : ∀ x ∉ B, v x = w x := fun x hx =>
      hT.apply_eq_of_isCanonicalFieldOn hv (fun s hs g hg y hy _ => hwT s hs g hg y hy trivial) hx
    have hZ : IsClosed {x | SameRay ℝ (u x) (-w x)} := by
      rw [← isOpen_compl_iff]
      exact Manifold.isOpen_setOf_not_sameRay_neg hu.1 hw
    have hZB : {x | SameRay ℝ (u x) (-w x)} ⊆ B := fun x hx => by
      by_contra hxB
      exact hne x hxB (by rwa [hvw x hxB])
    obtain ⟨R, hR, hRK⟩ : ∃ R > 0, ψ ⁻¹' (K ∪ {x | SameRay ℝ (u x) (-w x)}) ⊆ ball 0 R := by
      have hc : IsCompact (ψ ⁻¹' (K ∪ {x | SameRay ℝ (u x) (-w x)})) :=
        hψ.isInducing.isCompact_preimage_iff (hψr ▸ union_subset hKB hZB) |>.2
          (hK.union hZ.isCompact)
      obtain ⟨R, hR⟩ := hc.isBounded.subset_ball 0
      exact ⟨max R 1, by positivity, hR.trans (ball_subset_ball (le_max_left _ _))⟩
    have hφ' : IsOpenEmbedding fun x => ψ (R • x) :=
      hψ.comp (Homeomorph.smulOfNeZero R hR.ne').isOpenEmbedding
    have hsub : K ∪ {x | SameRay ℝ (u x) (-w x)} ⊆ (fun x => ψ (R • x)) '' ball 0 1 := by
      intro x hx
      obtain ⟨z, rfl⟩ : x ∈ range ψ := hψr ▸ union_subset hKB hZB hx
      refine ⟨R⁻¹ • z, ?_, by simp [smul_smul, hR.ne']⟩
      have hz := mem_ball_zero_iff.1 (hRK hx)
      rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le,
        inv_mul_lt_iff₀ hR, mul_one]
      exact hz
    obtain ⟨ζ', hζ'⟩ := hKζ _ (subset_union_left.trans hsub)
    refine ⟨_, hφ', ⟨ζ', hζ'.trans hζ⟩, ?_⟩
    -- outside the smaller ball the field is moved to the singular field
    obtain ⟨ρ, hρ, hρI, hρ1, hρ0⟩ := Manifold.exists_cutoff_tangent_ne_zero (I := I) (p := id)
      (A := ((fun x => ψ (R • x)) '' ball 0 1)ᶜ)
      (Q := fun r σ y => (1 - r * σ) • u y + (r * σ) • w y)
      (hφ'.isOpenMap _ isOpen_ball).isClosed_compl
      (Manifold.continuous_tangent_smul_add_smul (p := fun z : ℝ × ℝ × M => z.2.2)
        (hu.1.comp (by fun_prop)) (hw.comp (by fun_prop)) (by fun_prop) (by fun_prop))
      (fun σ _ y => by simpa using hu.2.1 y)
      fun r hr σ hσ y hy => not_sameRay_neg_iff.1 (fun h => hy (hsub (Or.inr h))) (r * σ)
        ⟨mul_nonneg hr.1 hσ.1, mul_le_one₀ hr.2 hσ.1 hσ.2⟩
    have hbd : ∀ x : M, x ∉ I.boundary M := fun x => by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
      exact notMem_empty x
    have hu' : IsRelativeVectorField I fun y => (1 - ρ y * 1) • u y + (ρ y * 1) • w y :=
      ⟨Manifold.continuous_tangent_smul_add_smul hu.1 hw (by fun_prop) (by fun_prop),
        hρ0 1 ⟨zero_le_one, le_rfl⟩, fun x hx => (hbd x hx).elim⟩
    refine ⟨_, hu', ?_, fun s hs g hg y hy hA L hL => ?_⟩
    · rw [← hue]
      refine Quotient.sound (Homologous.symm fun x => ⟨fun σ y =>
        (1 - ρ y * σ) • u y + (ρ y * σ) • w y, ?_, fun σ hσ y _ => ⟨hρ0 σ hσ y, fun hy =>
          (hbd y hy).elim⟩, fun y _ => ⟨by simp, rfl⟩⟩)
      exact (Manifold.continuous_tangent_smul_add_smul (p := fun z : ℝ × M => z.2)
        (hu.1.comp continuous_snd) (hw.comp continuous_snd) (by fun_prop)
        (by fun_prop)).continuousOn
    · have h := hwT s hs g hg y hy trivial L hL
      simpa [hρ1 _ hA] using h
  · rintro ⟨φ, hφ, hζ, u, hu, hue, hfield⟩
    refine ⟨φ '' ball 0 1, fun x => ⟨φ ∘ Subtype.val, hφ.isEmbedding.comp .subtypeVal, ?_⟩, hζ,
      u, u, hu, hue, hfield, fun x _ h => ?_⟩
    · rw [huniv, inter_univ, Manifold.interior_range_closedBall I
        (hφ.isEmbedding.comp .subtypeVal)]
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, ball_subset_closedBall hz⟩, by simpa using hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, by simpa using hz, rfl⟩
    · exact hu.2.1 x (eq_zero_of_sameRay_self_neg h)

end SmoothEulerStructure
