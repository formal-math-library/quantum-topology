import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.Cocycle

/-!
# The unit laws of the comparisons of the pullback functors

Let `q : C ⟶ X` be an inner fibration.  The comparisons `f^* ⟶ f^* id^*` and `f^* ⟶ id^* f^*` of the
degenerate 2-simplices on an edge `f` are given by those of the identity edges.

## Main results

* `ComplementaryLemmas.IsPullbackComparison.comp_unit_left`,
  `ComplementaryLemmas.IsPullbackComparison.comp_unit_right`: the unit laws.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory SSet

namespace ComplementaryLemmas

open InfinityCat.TwoCells

/-- The 2-morphisms of the homotopy 2-category of quasicategories. -/
local instance homCategoryQCatCoherence (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {C X : SSet.{u}} {q : C ⟶ X} [InnerFibration q]

/-- Dropping an identity at the end does not change the homotopy that represents a 2-morphism. -/
theorem isHomotopyClass_comp_rightUnitor {A B : QCat.{u}} {p a : A ⟶ B} {φ : p ⟶ a ≫ 𝟙 B}
    {w : A.obj ⊗ Δ[1] ⟶ B.obj} (hw : IsHomotopyClass w φ.base) :
    IsHomotopyClass w (φ ≫ (Bicategory.rightUnitor a).hom).base := by
  obtain ⟨h₀, h₁, rfl⟩ := (isHomotopyClass_iff _ _).1 hw
  refine (isHomotopyClass_iff _ _).2 ⟨h₀, h₁.trans (congrArg _ (Category.comp_id a)), ?_⟩
  exact ((congrArg (_ ≫ ·) (congrArg Iso.hom (Bicategory.Strict.rightUnitor_eqToIso a))).trans
    (twoCell_comp_eqToHom _ _ _ (Category.comp_id a) _)).symm

/-- Dropping an identity at the start does not change the homotopy that represents a 2-morphism. -/
theorem isHomotopyClass_comp_leftUnitor {A B : QCat.{u}} {p a : A ⟶ B} {φ : p ⟶ 𝟙 A ≫ a}
    {w : A.obj ⊗ Δ[1] ⟶ B.obj} (hw : IsHomotopyClass w φ.base) :
    IsHomotopyClass w (φ ≫ (Bicategory.leftUnitor a).hom).base := by
  obtain ⟨h₀, h₁, rfl⟩ := (isHomotopyClass_iff _ _).1 hw
  refine (isHomotopyClass_iff _ _).2 ⟨h₀, h₁.trans (congrArg _ (Category.id_comp a)), ?_⟩
  exact ((congrArg (_ ≫ ·) (congrArg Iso.hom (Bicategory.Strict.leftUnitor_eqToIso a))).trans
    (twoCell_comp_eqToHom _ _ _ (Category.id_comp a) _)).symm

/-- A 2-morphism that transports the homotopy that defines `f^*` to itself is the identity. -/
theorem eq_id_of_comp_pullHomotopy {x y : X _⦋0⦌} {f : Edge x y} (F : FiberAdjunction q f)
    {ψ : F.pull ⟶ F.pull} {m : fiber q y ⊗ Δ[1] ⟶ fiber q x} (hm : IsHomotopyClass m ψ.base)
    (h : IsCompositeOver q (X.σ 0 f.edge) (m ≫ pullback.fst _ _) F.pullHomotopy F.pullHomotopy) :
    ψ = 𝟙 _ := by
  refine eq_id_of_isCompositeOver hm ?_
  have h₂ := isCompositeOver_const_left F.pullHomotopy_over
  have := isCompositeOver_of_comp_eq f.src_eq F.pullHomotopy_cartesian h h₂ h₂
  rwa [ι₀_pullHomotopy] at this

/-- **Unit law.** The comparison of the degenerate 2-simplex that repeats the source of `f`,
followed by the one of the identity edge, is the identity. -/
theorem IsPullbackComparison.comp_unit_right {x y : X _⦋0⦌} {f : Edge x y} {F : FiberAdjunction q f}
    {I : FiberAdjunction q (.id x)} {φ : F.pull ⟶ F.pull ≫ I.pull} {υ : I.pull ⟶ 𝟙 _}
    (k : IsPullbackComparison (.idComp f) I F F φ) (hυ : IsPullbackUnit I υ) :
    φ ≫ Bicategory.whiskerLeft F.pull υ ≫ (Bicategory.rightUnitor _).hom = 𝟙 _ := by
  obtain ⟨w, e, hw, he, hc⟩ := k
  obtain ⟨v, hv, hv'⟩ := hυ
  obtain ⟨m, hm⟩ := exists_isHomotopyClass_of_hom
    (φ ≫ Bicategory.whiskerLeft F.pull υ ≫ (Bicategory.rightUnitor _).hom)
  refine eq_id_of_comp_pullHomotopy F hm ?_
  have hc' := (comp_eq_iff_isCompositeOver hw (isHomotopyClass_comp_rightUnitor
      (isHomotopyClass_whiskerLeft hv' F.pull)) hm).1 rfl
  refine (IsCompositeOver.assoc_edge f.src_eq hc' ?_).2 hc
  rw [Category.assoc, hv]
  exact he

/-- **Unit law.** The comparison of the degenerate 2-simplex that repeats the target of `f`,
followed by the one of the identity edge, is the identity. -/
theorem IsPullbackComparison.comp_unit_left {x y : X _⦋0⦌} {f : Edge x y} {F : FiberAdjunction q f}
    {J : FiberAdjunction q (.id y)} {φ : F.pull ⟶ J.pull ≫ F.pull} {υ : J.pull ⟶ 𝟙 _}
    (k : IsPullbackComparison (.compId f) F J F φ) (hυ : IsPullbackUnit J υ) :
    φ ≫ Bicategory.whiskerRight υ F.pull ≫ (Bicategory.leftUnitor _).hom = 𝟙 _ := by
  obtain ⟨w, e, hw, he, hc⟩ := k
  obtain ⟨v, hv, hv'⟩ := hυ
  obtain ⟨m, hm⟩ := exists_isHomotopyClass_of_hom
    (φ ≫ Bicategory.whiskerRight υ F.pull ≫ (Bicategory.leftUnitor _).hom)
  refine eq_id_of_comp_pullHomotopy F hm ?_
  have hc' := (comp_eq_iff_isCompositeOver hw (isHomotopyClass_comp_leftUnitor
      (isHomotopyClass_whiskerRight hv' F.pull)) hm).1 rfl
  obtain ⟨j₀, j₁, -⟩ := (isHomotopyClass_iff _ _).1 hv'
  obtain ⟨hl, hl'⟩ := isCompositeOver_exchange F.pullHomotopy_over v
  rw [ι₀_pullHomotopy, j₁] at hl
  rw [ι₁_pullHomotopy, j₀, hv] at hl'
  have h₁ : X.δ 1 (X.σ 1 f.edge) = f.edge := δ_one_σ_one _
  obtain ⟨u, hu, hu'⟩ := exists_isCompositeOver_of_comp (q := q) (t := X.σ 1 f.edge) he
    (by rwa [h₁])
  have := (IsCompositeOver.assoc₀ (q := q) (X.σ 1 f.edge) hu hl').1 hu'
  rw [h₁] at this
  exact (IsCompositeOver.assoc_edge f.src_eq hc' hl).2 this

end ComplementaryLemmas
