import Canon.AlgebraicGeometry.IndCoh.SupportAdjunction
import Canon.InfinityCat.Adjunction.Sanity
import Canon.Lemmas.ComplementaryLemmas.IndCoh.LaxLinearity
import Canon.Lemmas.ComplementaryLemmas.IndCoh.SheavesOnPoint
import Canon.Lemmas.ComplementaryLemmas.IndCoh.SheavesWithSupport
import Canon.Lemmas.InfinityCat.Presentable.FullInclusionAdjoint

namespace ComplementaryLemmas.SupportColocalization

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.SheafCategories.SingularSupport
open InfinityCat InfinityCat.TwoCells SheavesWithSupport

universe w' u' v u

variable {C : Type u} [Category.{v} C] {V : SSet.{u'}} {μ : V.MonoidalData}
  {S : SheafCategories.{w'} C V μ} {ss : S.SingularSupport} {X : Cᵒᵖ}
  {Y₁ Y₂ : Set (ss.sing X)} {h : Y₁ ⊆ Y₂} {A : ss.SupportAction X}

/-- The inclusions of the subcategories with support commute with the action of `QCoh(Z)`. -/
theorem act_inclusion : (S.qc X).carrier ◁ ss.supportInclusion h ≫ A.actWithSupport Y₂ =
    A.actWithSupport Y₁ ≫ ss.supportInclusion h := rfl

/-- The inclusion of a subcategory with support in the next is fully faithful. -/
theorem fullyFaithful_inclusion (q₁ : (ss.indCohWithSupport Y₁ : SSet.{u'}).Quasicategory)
    (q₂ : (ss.indCohWithSupport Y₂ : SSet.{u'}).Quasicategory) :
    Nonempty (HoCat.functor (ObjectProperty.homMk (ss.supportInclusion h) :
      (⟨_, q₁⟩ : SSet.QCat) ⟶ ⟨_, q₂⟩)).FullyFaithful := by
  have key : ∀ (Y : Set (ss.sing X)) (q : (ss.indCohWithSupport Y : SSet.{u'}).Quasicategory),
      Nonempty (HoCat.functor (ObjectProperty.homMk (ss.indCohWithSupport Y).ι :
        (⟨_, q⟩ : SSet.QCat) ⟶ ⟨_, (S.indCoh X).isStable.1⟩)).FullyFaithful := fun Y q =>
    fullyFaithful_functor_fullQCatι (C := ⟨(S.indCoh X).carrier, (S.indCoh X).isStable.1⟩)
      (P := {F | ss.singSupp F ⊆ Y})
  obtain ⟨i₁⟩ := key Y₁ q₁
  obtain ⟨i₂⟩ := key Y₂ q₂
  have := i₂.faithful
  exact ⟨Functor.FullyFaithful.ofCompFaithful (G := HoCat.functor (ObjectProperty.homMk
    (ss.indCohWithSupport Y₂).ι : (⟨_, q₂⟩ : SSet.QCat) ⟶ ⟨_, (S.indCoh X).isStable.1⟩))
    (i₁.ofIso (eqToIso (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp (ss.supportInclusion h)
      (ss.indCohWithSupport Y₂).ι))))⟩

/-- **Colocalization.** The unit `F → Ψ(Ξ(F))` is invertible. -/
theorem isInvertibleTransformation_unit (D : ss.SupportColocalization h A) :
    IsInvertibleTransformation D.adj.unit :=
  D.adj.isInvertibleTransformation_unit_iff_fullyFaithful.2
    (fullyFaithful_inclusion D.quasicategory₁ D.quasicategory₂)

/-- Every continuous right adjoint of the inclusion carries the maps `E ⊗ Ψ(F) → Ψ(E ⊗ F)`. -/
theorem exists_adj_eq (q₁ : (ss.indCohWithSupport Y₁ : SSet.{u'}).Quasicategory)
    (q₂ : (ss.indCohWithSupport Y₂ : SSet.{u'}).Quasicategory)
    (psi : (ss.indCohWithSupport Y₂ : SSet.{u'}) ⟶ ss.indCohWithSupport Y₁)
    (hpsi : SSet.IsContinuousExact.{w'} psi)
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (ss.supportInclusion h) :
      (⟨_, q₁⟩ : SSet.QCat) ⟶ ⟨_, q₂⟩) (ObjectProperty.homMk psi)) :
    ∃ l, ∃ hl, (SheafCategories.SingularSupport.SupportColocalization.mk (A := A) q₁ q₂ psi hpsi
      adj l hl).adj = adj := by
  obtain ⟨d, d₀, d₁, hd, -⟩ := InfinityCat.Adjunction.exists_isExchangeMap
    (timesAdjunction ⟨(S.qc X).carrier, (S.qc X).isStable.1⟩ adj) adj
    (ObjectProperty.homMk (A.actWithSupport Y₁)) (ObjectProperty.homMk (A.actWithSupport Y₂))
    (fst _ _ ≫ A.actWithSupport Y₁ ≫ ss.supportInclusion h) rfl rfl
  exact ⟨⟨d, d₀, d₁, by ext _ ⟨⟨_, hy⟩, _⟩ : 4; exact hy.elim⟩, hd, rfl⟩

/-- The map `E ⊗ Ψ(F) → Ψ(E ⊗ F)` is invertible for `F` with support in `Y₁`, where `Ψ` is the
identity. -/
theorem isIso_psiLax (D : ss.SupportColocalization h A) (E : (S.qc X).carrier _⦋0⦌)
    (F : (ss.indCohWithSupport Y₁ : SSet.{u'}) _⦋0⦌) :
    IsIso (HoCat.component (C := timesQCat ⟨_, (S.qc X).isStable.1⟩ ⟨_, D.quasicategory₂⟩)
      (D := ⟨_, D.quasicategory₁⟩)
      (f := ObjectProperty.homMk ((S.qc X).carrier ◁ D.psi ≫ A.actWithSupport Y₁))
      (g := ObjectProperty.homMk (A.actWithSupport Y₂ ≫ D.psi)) D.psiLax.h D.psiLax.h₀ D.psiLax.h₁
      (E, (ss.supportInclusion h).app _ F)) :=
  isIso_component_of_isExchangeMap (fullyFaithful_inclusion D.quasicategory₁ D.quasicategory₂) rfl
    D.isExchangeMap_psiLax E F

/-! ### Examples -/

section Examples

variable (A) (Y : Set (ss.sing X))

/-- The identity is the right adjoint of the inclusion for equal supports. -/
theorem exists_psi_eq_id : ∃ D : ss.SupportColocalization (le_refl Y) A, D.psi = 𝟙 _ := by
  have q := SheavesWithSupport.quasicategory Y
  let a : InfinityCat.Adjunction (ObjectProperty.homMk (ss.supportInclusion (le_refl Y)) :
    (⟨_, q⟩ : SSet.QCat) ⟶ ⟨_, q⟩) (ObjectProperty.homMk (𝟙 _)) := AdjunctionSanity.refl _
  have h : SSet.IsContinuousExact.{w'} (𝟙 (ss.indCohWithSupport Y : SSet.{u'})) :=
    isContinuousExact_of_adjunctions a a
  obtain ⟨l, hl, -⟩ := exists_adj_eq (A := A) q q (𝟙 _) h a
  exact ⟨⟨q, q, 𝟙 _, h, a, l, hl⟩, rfl⟩

/-- Zero is the right adjoint of the inclusion of the sheaves with empty support. -/
theorem nonempty_of_empty : Nonempty (ss.SupportColocalization (Set.empty_subset Y) A) := by
  have q := SheavesWithSupport.quasicategory (ss := ss) (X := X) ∅
  have q' := SheavesWithSupport.quasicategory Y
  obtain ⟨-, ⟨z, hz⟩, -⟩ := (S.indCoh X).isStable
  let psi : (ss.indCohWithSupport Y : SSet.{u'}) ⟶ ss.indCohWithSupport ∅ :=
    SSet.const ⟨z, fun f => by
      rw [Subsingleton.elim f (𝟙 _), op_id, CategoryTheory.Functor.map_id]
      exact ((ss.singSupp_eq_empty_iff z).2 hz).subset⟩
  let F : (⟨_, q⟩ : SSet.QCat) ⟶ ⟨_, q'⟩ :=
    ObjectProperty.homMk (ss.supportInclusion (Set.empty_subset Y))
  let G : (⟨_, q'⟩ : SSet.QCat) ⟶ ⟨_, q⟩ := ObjectProperty.homMk psi
  have h (x) : SSet.IsZeroVertex _ (F.hom.app _ x) :=
    isZeroVertex_iff.2 ((isZeroVertex_iff (F := x)).1 (isZeroVertex_of_empty x))
  obtain ⟨a⟩ := nonempty_adjunction_of_isZeroVertex F G isZeroVertex_of_empty h
  obtain ⟨b⟩ := nonempty_adjunction_of_isZeroVertex' F G isZeroVertex_of_empty h
  have hG := isContinuousExact_of_adjunctions a b
  obtain ⟨l, hl, -⟩ := exists_adj_eq (A := A) q q' psi hG a
  exact ⟨⟨q, q', psi, hG, a, l, hl⟩⟩

end Examples

section Point

universe v₀

variable (k : Type v₀) [Field k] [Algebra ℚ k] [SheavesOnPoint.IsCoherentTensor k]
  (X : (Discrete PUnit.{1})ᵒᵖ)

/-- The tensor product of complexes, as an action on the sheaves on a point. -/
noncomputable def pointAction : (SheavesOnPoint.support k).SupportAction X :=
  have hC := SheavesOnPoint.isStableCategory_complexes k
  have h := preservesColimitsInEachVariable_moduleTensor (DerivedGeometry.groundSemifree k)
  have h' := And.intro (fun b => isContinuousExact_of_preservesSmallColimits hC hC (h.1 b))
    fun a => isContinuousExact_of_preservesSmallColimits hC hC (h.2 a)
  { toMonoidalData := moduleMonoidalData _
    action := (moduleMonoidalData _).regularAction
    continuous_tensor := h'
    continuous_act := h'
    range_le := SheavesOnPoint.range_tensor_le k }

/-- **The colocalizations on a point**: there is one for every pair of supports. -/
theorem nonempty_point {Y₁ Y₂ : Set ((SheavesOnPoint.support k).sing X)} (h : Y₁ ⊆ Y₂) :
    Nonempty ((SheavesOnPoint.support k).SupportColocalization h (pointAction k X)) := by
  obtain rfl | ⟨p, hp⟩ := Y₁.eq_empty_or_nonempty
  · exact nonempty_of_empty _ _
  · obtain rfl : Y₁ = Y₂ := h.antisymm fun q _ => Subsingleton.elim p q ▸ hp
    exact ⟨(exists_psi_eq_id _ _).choose⟩

/-- On a point `Ψ` is not an equivalence: for empty `Y₁` it takes the complex `k` to zero. -/
theorem exists_isZeroVertex_psi (D : (SheavesOnPoint.support k).SupportColocalization
    (Set.empty_subset (Set.univ : Set ((SheavesOnPoint.support k).sing X))) (pointAction k X)) :
    ∃ F, ¬ SSet.IsZeroVertex _ F ∧ SSet.IsZeroVertex _ (D.psi.app _ F) := by
  refine ⟨⟨DerivedGeometry.unitObject _, fun _ => Set.subset_univ _⟩, fun h => ?_,
    isZeroVertex_of_empty _⟩
  exact SheavesOnPoint.not_isZeroVertex_unitObject k
    (((SheavesOnPoint.support k).singSupp_eq_empty_iff (X := X) _).1 (isZeroVertex_iff.1 h))

end Point

end ComplementaryLemmas.SupportColocalization
