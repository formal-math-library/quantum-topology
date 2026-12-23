import Canon.AlgebraicGeometry.RationalMap.Basic
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.RingTheory.Polynomial.Basic

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry

section HilbertSchemeOfPoints

variable {X B : Scheme.{u}} (p : X ⟶ B)

/-- Every subobject of `S ×_B ∅` (the empty subscheme) is a family of finite subschemes: the
summand `Sym⁰` is present. -/
theorem isFiniteSubschemeFamily_of_isEmpty [IsEmpty X] {S : Scheme.{u}} (s : S ⟶ B)
    (Z : Subobject (pullback s p)) : IsFiniteSubschemeFamily p s Z := by
  have : IsEmpty ↥(pullback s p) := ⟨fun x => isEmptyElim (pullback.snd s p x)⟩
  have : IsEmpty ↥(Subobject.underlying.obj Z) := ⟨fun z => isEmptyElim (Z.arrow z)⟩
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- The scheme of finite subschemes of the empty scheme is the base: `B` with the (empty) top
family is a `HilbertSchemeOfPoints`. -/
theorem exists_hilbertSchemeOfPoints_isIso_toBase_of_isEmpty [IsEmpty X] :
    ∃ H : HilbertSchemeOfPoints p, IsIso H.toBase := by
  refine ⟨{
    carrier := B
    toBase := 𝟙 B
    family := (⊤ : Subobject (pullback (𝟙 B) p))
    isFiniteSubschemeFamily_family := isFiniteSubschemeFamily_of_isEmpty p _ _
    existsUnique_classifying := ?_ }, inferInstance⟩
  intro S _ s Z _
  have : IsEmpty ↥(pullback s p) := ⟨fun x => isEmptyElim (pullback.snd s p x)⟩
  refine ⟨⟨s, by simp⟩, ?_, ?_⟩
  · simp only [Subobject.pullback_top]
    exact (Subobject.eq_top_of_isIso_arrow Z).symm
  · intro f _
    exact Subtype.ext (by simpa using f.2)

/-- For `X = ∅`, two points `S ⟶ Σ` of a Hilbert scheme of points over the same point of `B`
coincide: `Σ(∅) ⟶ B` is injective on affine points. -/
theorem HilbertSchemeOfPoints.eq_of_isEmpty [IsEmpty X] (H : HilbertSchemeOfPoints p)
    (S : Scheme.{u}) [IsAffine S] (f g : S ⟶ H.carrier) (hfg : f ≫ H.toBase = g ≫ H.toBase) :
    f = g := by
  have : IsEmpty ↥(pullback (g ≫ H.toBase) p) := ⟨fun x => isEmptyElim (pullback.snd _ p x)⟩
  obtain ⟨_, _, h⟩ := H.existsUnique_classifying S (g ≫ H.toBase) ⊤
    (isFiniteSubschemeFamily_of_isEmpty p _ _)
  have hf := h ⟨f, hfg⟩ (Subobject.eq_top_of_isIso_arrow _)
  have hg := h ⟨g, rfl⟩ (Subobject.eq_top_of_isIso_arrow _)
  exact congrArg Subtype.val (hf.trans hg.symm)

/-- Non-instance: for `X = ∅` over a nonempty affine `B`, the scheme of finite subschemes is not
empty (the empty subscheme over `B` must be classified). -/
theorem HilbertSchemeOfPoints.nonempty_carrier_of_isEmpty [IsEmpty X] [IsAffine B] [Nonempty B]
    (H : HilbertSchemeOfPoints p) : Nonempty H.carrier := by
  have : IsEmpty ↥(pullback (𝟙 B) p) := ⟨fun x => isEmptyElim (pullback.snd _ p x)⟩
  obtain ⟨⟨f, _⟩, _, _⟩ := H.existsUnique_classifying B (𝟙 B) ⊤
    (isFiniteSubschemeFamily_of_isEmpty p _ _)
  exact ⟨f (Classical.arbitrary B)⟩

/-- For `X = B` (`p = 𝟙 B`), the whole of `S ×_B B = S` is a family of finite subschemes over
any `s : S ⟶ B`: the degree-one summand `Sym¹` of a point. -/
theorem isFiniteSubschemeFamily_id_top {S : Scheme.{u}} (s : S ⟶ B) :
    IsFiniteSubschemeFamily (𝟙 B) s ⊤ :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Non-instance: the affine line `𝔸¹_K` over a field `K`, as a subscheme of itself over
`Spec K`, is not a family of finite subschemes, since `𝔸¹_K ⟶ Spec K` is not finite. -/
theorem not_isFiniteSubschemeFamily_affineLine_top (K : Type u) [Field K] :
    ¬ IsFiniteSubschemeFamily (Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))))
      (𝟙 (Spec (.of K))) ⊤ := by
  rintro ⟨-, h, -, -⟩
  set p := Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K)))
  set i := (⊤ : Subobject (pullback (𝟙 (Spec (.of K))) p)).arrow ≫ pullback.snd _ p
  have hp : IsFinite p := by
    have e : (⊤ : Subobject (pullback (𝟙 (Spec (.of K))) p)).arrow ≫
        pullback.fst (𝟙 (Spec (.of K))) p = i ≫ p := by
      rw [Category.assoc, ← pullback.condition, Category.comp_id]
    rw [e] at h
    simpa using (inferInstance : IsFinite (inv i ≫ i ≫ p))
  rw [IsFinite.SpecMap_iff] at hp
  exact Polynomial.not_finite (R := K) (RingHom.finite_algebraMap.mp hp)

end HilbertSchemeOfPoints

namespace Scheme.Opens

variable {Y : Scheme.{u}}

/-- The complement of the whole scheme is empty, whatever scheme structure is chosen. -/
theorem ComplementSubscheme.isEmpty_of_top (V : (⊤ : Y.Opens).ComplementSubscheme) :
    IsEmpty V.carrier :=
  ⟨fun v => by
    have hv : V.ι v ∈ Set.range V.ι := ⟨v, rfl⟩
    rw [V.range_eq] at hv
    simp at hv⟩

/-- The complement of the empty open covers the whole scheme: `V ⟶ Y` is surjective. -/
theorem ComplementSubscheme.surjective_of_bot (V : (⊥ : Y.Opens).ComplementSubscheme) :
    Function.Surjective V.ι := by
  intro y
  have hy : y ∈ Set.range V.ι := by rw [V.range_eq]; simp
  exact hy

/-- Every open has a complement structure: the reduced induced one, the subscheme cut out by the
vanishing ideal of `Uᶜ`. -/
theorem ComplementSubscheme.nonempty (U : Y.Opens) : Nonempty U.ComplementSubscheme := by
  let Z : TopologicalSpace.Closeds Y := ⟨(U : Set Y)ᶜ, U.isOpen.isClosed_compl⟩
  exact ⟨{ carrier := (Scheme.IdealSheafData.vanishingIdeal Z).subscheme
           ι := (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι
           isClosedImmersion := inferInstance
           range_eq := by
             rw [Scheme.IdealSheafData.range_subschemeι,
               Scheme.IdealSheafData.coe_support_vanishingIdeal]
             rfl }⟩

end Scheme.Opens

end AlgebraicGeometry
