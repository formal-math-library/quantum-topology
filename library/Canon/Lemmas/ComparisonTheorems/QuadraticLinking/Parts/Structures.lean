/-
Complex spin structures on the two parts of a disconnected 4-manifold.
-/
import Canon.Lemmas.EulerStructure.SmoothSum
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.NegativeDefiniteFilling.Domain.Pushforward

/-!
# Complex spin structures on the parts of a 4-manifold

Let a 3-manifold have two open and closed parts, which are the boundaries of two 4-manifolds.
Complex spin structures of these 4-manifolds which restrict to the parts of a complex spin structure
of the 3-manifold make a complex spin structure of the disjoint union which restricts to it.

## Main definitions

* `ComparisonTheorems.QuadraticLinking.sumPair S₁ S₂`: the disjoint union of two almost complex pairs.

## Main results

* `ComparisonTheorems.QuadraticLinking.isSummand_subtypeVal`: open and closed subsets are summands.
* `ComparisonTheorems.QuadraticLinking.exists_restrictsTo_of_parts`: the structure on the disjoint union.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace FloerAnalysis SmoothEulerStructure

noncomputable section

namespace ComparisonTheorems.QuadraticLinking

section Summands

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- An open and closed subset is a summand. -/
theorem isSummand_subtypeVal {U : Opens M} (hU : IsClosed (U : Set M)) :
    IsSummand I (Subtype.val : U → M) where
  isOpenEmbedding := U.isOpenEmbedding'
  isClosed_range := by simpa using hU
  extChartAt_self x := rfl
  contMDiff := contMDiff_subtype_val
  hasMFDerivAt x := by
    have h := ((contMDiff_subtype_val (I := I) (n := 1) (U := U)).mdifferentiableAt
      one_ne_zero (x := x)).hasMFDerivAt
    rwa [Manifold.mfderiv_opens_subtype_val] at h
  exists_retraction x := by
    classical
    let r : M → U := fun y => if h : y ∈ U then ⟨y, h⟩ else x
    have hr : r ∘ Subtype.val = id := funext fun y => dif_pos y.2
    refine ⟨r, fun y => ?_, hr⟩
    by_cases hy : y ∈ U
    · exact (contMDiffAt_subtype_iff (x := (⟨y, hy⟩ : U))).1
        (contMDiffAt_id.congr_of_eventuallyEq (.of_forall (congrFun hr)))
    · refine (contMDiffAt_const (c := x)).congr_of_eventuallyEq ?_
      filter_upwards [hU.isOpen_compl.mem_nhds hy] with z hz using dif_neg hz

variable [IsManifold I 1 M]

/-- A field is a relative vector field when its restrictions to two summands which cover the
manifold are. -/
theorem isRelativeVectorField_of_isSummand {X Y : Type*} [TopologicalSpace X] [ChartedSpace H X]
    [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I 1 X] [IsManifold I 1 Y] {i : X → M}
    {j : Y → M} (hi : IsSummand I i) (hj : IsSummand I j) (hij : range i ∪ range j = univ)
    {u : ∀ x : M, TangentSpace I x} (hu : IsRelativeVectorField I fun x => u (i x))
    (hv : IsRelativeVectorField I fun y => u (j y)) : IsRelativeVectorField I u := by
  refine ⟨continuous_iff_continuousAt.2 fun x => ?_, fun x => ?_, fun x hx => ?_⟩ <;>
    rcases hij.ge (mem_univ x) with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact hi.isOpenEmbedding.continuousAt_iff.1
      (continuousOn_univ.1 (hi.continuousOn_tangent_iff.2 hu.1.continuousOn)).continuousAt
  · exact hj.isOpenEmbedding.continuousAt_iff.1
      (continuousOn_univ.1 (hj.continuousOn_tangent_iff.2 hv.1.continuousOn)).continuousAt
  · exact hu.2.1 x
  · exact hv.2.1 x
  · exact hi.isOutward_iff.2 (hu.2.2 x (hi.mem_boundary_iff.1 hx))
  · exact hj.isOutward_iff.2 (hv.2.2 x (hj.mem_boundary_iff.1 hx))

end Summands

variable {W₁ W₂ : Type} [TopologicalSpace W₁] [T2Space W₁] [CompactSpace W₁]
  [ChartedSpace (EuclideanHalfSpace 4) W₁] [IsManifold (𝓡∂ 4) ∞ W₁]
  [TopologicalSpace W₂] [T2Space W₂] [CompactSpace W₂] [ChartedSpace (EuclideanHalfSpace 4) W₂]
  [IsManifold (𝓡∂ 4) ∞ W₂] {w₁ : Manifold.Orientation (𝓡∂ 4) W₁}
  {w₂ : Manifold.Orientation (𝓡∂ 4) W₂}

/-- The disjoint union of two almost complex pairs. -/
def sumPair (S₁ : AlmostComplexPair w₁) (S₂ : AlmostComplexPair w₂) :
    AlmostComplexPair (w₁.sum w₂) where
  punctures := S₁.punctures.disjSum S₂.punctures
  isInterior := by
    rintro (p | p) hp
    · exact (𝓡∂ 4).interiorPoint_inl p (S₁.isInterior p (Finset.inl_mem_disjSum.1 hp))
    · exact (𝓡∂ 4).interiorPoint_inr p (S₂.isInterior p (Finset.inr_mem_disjSum.1 hp))
  J := Sum.rec S₁.J S₂.J
  eq_zero := by
    rintro (p | p) hp
    · exact S₁.eq_zero p (Finset.inl_mem_disjSum.1 hp)
    · exact S₂.eq_zero p (Finset.inr_mem_disjSum.1 hp)
  isAlmostComplex := by
    refine isAlmostComplexFamilyOn_of_pieces (Manifold.Orientation.preserves_inl w₁ w₂)
      ContMDiff.inl Sum.inl_injective (Manifold.Orientation.preserves_inr w₁ w₂) ContMDiff.inr
      Sum.inr_injective range_inl_union_range_inr (J₁ := S₁.J) (J₂ := S₂.J) ?_ ?_ ?_ ?_
    · convert S₁.isAlmostComplex using 1
      ext p
      simp
    · convert S₂.isAlmostComplex using 1
      ext p
      simp
    · intro z _ v
      rw [((IsSummand.inl (I := 𝓡∂ 4)).hasMFDerivAt z).mfderiv]
      rfl
    · intro z _ v
      rw [((IsSummand.inr (I := 𝓡∂ 4)).hasMFDerivAt z).mfderiv]
      rfl

variable {M₁ M₂ M : Type} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [IsManifold (𝓡 3) ∞ M₁] [TopologicalSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  [IsManifold (𝓡 3) ∞ M₂] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- A field of a summand of the boundary which is a positive normal there is one in the whole
manifold. -/
private theorem isPositiveNormal_of_isSummand {X X' : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X] [TopologicalSpace X']
    [ChartedSpace (EuclideanHalfSpace 4) X'] [IsManifold (𝓡∂ 4) ∞ X']
    {o' : Manifold.Orientation (𝓡 3) M₁} {i : M₁ → M} (hi : IsSummand (𝓡 3) i)
    (ho : ∀ x, o.toFun (i x) = o'.toFun x) {k : X' → X} (hk : IsSummand (𝓡∂ 4) k) {j : M → X}
    {j' : M₁ → X'} (hij : ∀ x, j (i x) = k (j' x)) (hj : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j)
    (hj' : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j')
    {J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    {J' : ∀ x : X', TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    (hJ : ∀ x v, J (k x) v = J' x v) {v : ∀ y : M, TangentSpace (𝓡 3) y}
    {v' : ∀ y : M₁, TangentSpace (𝓡 3) y} (hv : ∀ x, v (i x) = v' x)
    (h : IsPositiveNormal o' j' J' v') (x : M₁) :
    (∀ w, J (j (i x)) (mfderiv (𝓡 3) (𝓡∂ 4) j (i x) (v (i x))) ≠ mfderiv (𝓡 3) (𝓡∂ 4) j (i x) w) ∧
    ∀ b : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (i x)), b 0 = v (i x) →
      J (j (i x)) (mfderiv (𝓡 3) (𝓡∂ 4) j (i x) (b 1)) = mfderiv (𝓡 3) (𝓡∂ 4) j (i x) (b 2) →
        (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun (i x) := by
  have hd : ∀ w : EuclideanSpace ℝ (Fin 3), (mfderiv (𝓡 3) (𝓡∂ 4) j (i x) w :
      EuclideanSpace ℝ (Fin 4)) = mfderiv (𝓡 3) (𝓡∂ 4) j' x w := fun w => by
    have e := (hj.mdifferentiableAt (by simp)).hasMFDerivAt.comp x (hi.hasMFDerivAt x)
    rw [show j ∘ i = k ∘ j' from funext hij] at e
    exact DFunLike.congr_fun (hasMFDerivAt_unique e
      ((hk.hasMFDerivAt (j' x)).comp x (hj'.mdifferentiableAt (by simp)).hasMFDerivAt)) w
  have hJ' : ∀ w : EuclideanSpace ℝ (Fin 4), (J (j (i x)) w : EuclideanSpace ℝ (Fin 4)) =
      J' (j' x) w := fun w => by
    have key : ∀ p, p = k (j' x) → (J p w : EuclideanSpace ℝ (Fin 4)) = J' (j' x) w := by
      rintro _ rfl
      exact hJ _ w
    exact key _ (hij x)
  have hJd : ∀ w : EuclideanSpace ℝ (Fin 3), (J (j (i x)) (mfderiv (𝓡 3) (𝓡∂ 4) j (i x) w) :
      EuclideanSpace ℝ (Fin 4)) = J' (j' x) (mfderiv (𝓡 3) (𝓡∂ 4) j' x w) := fun w =>
    (hJ' _).trans (congrArg (J' (j' x)) (hd w))
  refine ⟨fun w hw => (h x).1 w ?_, fun b hb hb' =>
    ((h x).2 b (hb.trans (hv x)) ((hJd _).symm.trans (hb'.trans (hd _)))).trans (ho x).symm⟩
  rw [← hv x]
  exact (hJd _).symm.trans (hw.trans (hd w))

/-- **Structures on the parts make a structure.** -/
theorem exists_restrictsTo_of_parts {o₁ : Manifold.Orientation (𝓡 3) M₁}
    {o₂ : Manifold.Orientation (𝓡 3) M₂} {i₁ : M₁ → M} {i₂ : M₂ → M} (hi₁ : IsSummand (𝓡 3) i₁)
    (hi₂ : IsSummand (𝓡 3) i₂) (hi : range i₁ ∪ range i₂ = univ)
    (ho₁ : ∀ x, o.toFun (i₁ x) = o₁.toFun x) (ho₂ : ∀ x, o.toFun (i₂ x) = o₂.toFun x)
    {j₁ : M₁ → W₁} {j₂ : M₂ → W₂} {j : M → W₁ ⊕ W₂} (hj : IsBoundaryPiece j)
    (hj₁ : ∀ x, j (i₁ x) = .inl (j₁ x)) (hj₂ : ∀ x, j (i₂ x) = .inr (j₂ x))
    {v : ∀ x : M, TangentSpace (𝓡 3) x} (hv : IsRelativeVectorField (𝓡 3) v)
    {s₁ : SpinCStructure w₁} {s₂ : SpinCStructure w₂}
    (h₁ : RestrictsTo o₁ j₁ s₁ (mk _ (hv.comp hi₁)))
    (h₂ : RestrictsTo o₂ j₂ s₂ (mk _ (hv.comp hi₂))) :
    ∃ S : AlmostComplexPair (w₁.sum w₂), RestrictsTo o j S.spinC (mk v hv) := by
  obtain ⟨hb₁, S₁, -, v₁, hv₁, hn₁, hc₁⟩ := h₁
  obtain ⟨hb₂, S₂, -, v₂, hv₂, hn₂, hc₂⟩ := h₂
  let u₁ : M₁ → EuclideanSpace ℝ (Fin 3) := v₁
  let u₂ : M₂ → EuclideanSpace ℝ (Fin 3) := v₂
  let u : M → EuclideanSpace ℝ (Fin 3) := extend i₁ u₁ (extend i₂ u₂ 0)
  have hu₁ : ∀ x, u (i₁ x) = u₁ x := fun x => hi₁.isOpenEmbedding.injective.extend_apply _ _ x
  have hu₂ : ∀ x, u (i₂ x) = u₂ x := fun x => by
    refine (extend_apply' _ _ _ ?_).trans (hi₂.isOpenEmbedding.injective.extend_apply _ _ x)
    rintro ⟨y, hy⟩
    exact Sum.inl_ne_inr ((hj₁ y).symm.trans ((congrArg j hy).trans (hj₂ x)))
  have hu : IsRelativeVectorField (𝓡 3) (M := M) u := isRelativeVectorField_of_isSummand hi₁ hi₂ hi
    (by simpa only [hu₁] using hv₁) (by simpa only [hu₂] using hv₂)
  refine ⟨sumPair S₁ S₂, hj, _, rfl, u, hu, fun y => ?_, Quotient.sound fun x => ?_⟩
  · rcases hi.ge (mem_univ y) with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact isPositiveNormal_of_isSummand hi₁ ho₁ .inl hj₁ hj.1 hb₁.1 (fun _ _ => rfl) hu₁ hn₁ x
    · exact isPositiveNormal_of_isSummand hi₂ ho₂ .inr hj₂ hj.1 hb₂.1 (fun _ _ => rfl) hu₂ hn₂ x
  · rcases hi.ge (mem_univ x) with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · refine Homologous.exists_homotopy hi₁ ?_ x
      simp only [hu₁]
      exact Quotient.exact hc₁
    · refine Homologous.exists_homotopy hi₂ ?_ x
      simp only [hu₂]
      exact Quotient.exact hc₂

end ComparisonTheorems.QuadraticLinking

end
