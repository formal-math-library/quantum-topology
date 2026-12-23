import Canon.CobordismProgram.SerreAutomorphism
import Canon.CobordismProgram.HalfDualizable.Sanity
import Canon.Lemmas.CobordismProgram.HalfDualizable.Endomorphism
import Canon.Lemmas.CobordismProgram.HalfDualizable.IsoInvariance

/-!
# Tests for the Serre automorphism

* In every symmetric monoidal category the condition `coev ≫ S ⊗ 1 = r` determines `S` as the
  composite that makes a pair by `r`, exchanges the two copies of the object and evaluates: so a
  Serre automorphism is that composite for a right adjoint `r` of the evaluation.
* An object is half dualizable exactly when it has an invertible Serre automorphism.
* It is the same in every symmetric monoidal structure that the `Γ`-object induces on the homotopy
  category: the choice in the definition is harmless.
* In ordered targets the Serre automorphism does not depend on the dual, the pairing or the
  adjoint.
* The odd line has exactly one Serre automorphism and it is not the identity.
* In the target with two objects and 2-morphisms going upwards the identity is the Serre
  automorphism of `Z`; with 2-morphisms going downwards `Z` has none, although it is dualizable.
* The three-point space of the max-plus target has no invertible Serre automorphism.
* An integer has the identity as its Serre automorphism and the natural number `1` has none.
-/

namespace CobordismProgram.SerreAutomorphismSanity

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherCat.monotoneSquareHo
open HigherCat.NUpleSimplicialSpace (truncation)

section Duality

universe v u
variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D] {x y : D}

/-- The endomorphism that belongs to `coev ≫ S ▷ y` is `S`: it makes a pair, exchanges the two
copies of the object and evaluates. -/
theorem composite_coevaluation (p : ExactPairing x y) (S : x ⟶ x) :
    (ρ_ x).inv ≫ x ◁ (p.coevaluation' ≫ S ▷ y) ≫ (α_ x x y).inv ≫ (β_ x x).hom ▷ y ≫
      (α_ x x y).hom ≫ x ◁ ((β_ x y).hom ≫ p.evaluation') ≫ (ρ_ x).hom = S := by
  have h := coevaluation_comp_whiskerRight_mate p (p.coevaluation' ≫ S ▷ y)
  have inj : ∀ {g g' : x ⟶ x}, p.coevaluation' ≫ g ▷ y = p.coevaluation' ≫ g' ▷ y → g = g' :=
    fun {g g'} h => by
      rw [← coevaluation_comp_whiskerRight p, ← coevaluation_comp_whiskerRight p] at h
      exact (cancel_epi (λ_ x).hom).1 ((tensorRightHomEquiv (𝟙_ D) x y x).injective h)
  refine Eq.trans ?_ (inj h)
  simp [tensorRightHomEquiv, ExactPairing.evaluation]
  have hb : (α_ x x y).inv ≫ (β_ x x).hom ▷ y ≫ (α_ x x y).hom ≫ x ◁ (β_ x y).hom =
      (β_ x (x ⊗ y)).hom ≫ (α_ x y x).hom := by
    rw [BraidedCategory.braiding_tensor_right_hom]
    simp
  rw [reassoc_of% hb, BraidedCategory.braiding_naturality_right_assoc (X := x) (f := S ▷ y),
    BraidedCategory.braiding_naturality_right_assoc (X := x) (f := p.coevaluation')]
  simp

omit [SymmetricCategory D] in
/-- Two duals of one object are isomorphic compatibly with evaluation and coevaluation. -/
theorem exists_dual_iso {y' : D} (p : ExactPairing x y) (p' : ExactPairing x y') :
    ∃ i : y ≅ y', i.hom ▷ x ≫ p'.evaluation' = p.evaluation' ∧
      p'.coevaluation' ≫ x ◁ i.inv = p.coevaluation' := by
  refine ⟨rightDualIso p p', ?_, ?_⟩
  · exact (@rightAdjointMate_comp_evaluation D _ _ x x ⟨y'⟩ ⟨y⟩ (𝟙 x)).trans (by
      rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]; rfl)
  · exact (@coevaluation_comp_rightAdjointMate D _ _ x x ⟨y⟩ ⟨y'⟩ (𝟙 x)).trans (by
      rw [id_whiskerRight, Category.comp_id]; rfl)

end Duality

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- A Serre automorphism is the composite formed with a right adjoint `r` of the evaluation. -/
theorem isSerreAutomorphism_iff_composite (hC : IsSymmetricMonoidalComplete C)
    (x : (C.obj (1 : ℕ)).Obj) :
    letI := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).1
    letI := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).2
    let x' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)) := hoCat.mk (toTruncObj (C.obj (1 : ℕ)) x)
    ∀ S : x' ⟶ x', IsSerreAutomorphism hC x S ↔
      ∃ (y : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) (p : ExactPairing x' y)
        (r : 𝟙_ _ ⟶ x' ⊗ y),
        IsRightAdjointHom (C.obj (1 : ℕ)) ((β_ x' y).hom ≫ p.evaluation') r ∧
        S = (ρ_ x').inv ≫ x' ◁ r ≫ (α_ x' x' y).inv ≫ (β_ x' x').hom ▷ y ≫
          (α_ x' x' y).hom ≫ x' ◁ ((β_ x' y).hom ≫ p.evaluation') ≫ (ρ_ x').hom := by
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).1
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).2
  intro x' S
  constructor
  · rintro ⟨y, p, h⟩
    exact ⟨y, p, _, h, (composite_coevaluation p S).symm⟩
  · rintro ⟨y, p, r, h, rfl⟩
    refine ⟨y, p, ?_⟩
    have hr := coevaluation_comp_whiskerRight_mate p r
    have hS := composite_coevaluation p ((λ_ x').inv ≫ (tensorRightHomEquiv (𝟙_ _) x' y x').symm r)
    rw [hr] at hS
    rw [hS, hr]
    exact h

/-- An object is half dualizable exactly when it has an invertible Serre automorphism. -/
theorem isHalfDualizable_iff_exists_isIso (hC : IsSymmetricMonoidalComplete C)
    (x : (C.obj (1 : ℕ)).Obj) :
    IsHalfDualizable hC x ↔ ∃ S, IsSerreAutomorphism hC x S ∧ IsIso S := by
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).1
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).2
  constructor
  · rintro ⟨y, p, S, h⟩
    exact ⟨S.hom, ⟨y, p, h⟩, inferInstance⟩
  · rintro ⟨S, ⟨y, p, h⟩, hS⟩
    exact ⟨y, p, asIso S, h⟩

/-- **The choice is harmless.** In every symmetric monoidal complete 2-fold Segal space the Serre
automorphisms of an object are those read in any symmetric monoidal structure that the `Γ`-object
induces on the homotopy category. -/
theorem isSerreAutomorphism_iff_induced (hC : IsSymmetricMonoidalComplete C)
    [MonoidalCategory (hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))]
    [SymmetricCategory (hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))]
    (h : Nonempty (InducedComparisons (C ⋙ truncation 1 1))) (x : (C.obj (1 : ℕ)).Obj) :
    let x' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)) := hoCat.mk (toTruncObj (C.obj (1 : ℕ)) x)
    ∀ S : x' ⟶ x', IsSerreAutomorphism hC x S ↔
      ∃ (y : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) (p : ExactPairing x' y),
        IsRightAdjointHom (C.obj (1 : ℕ)) ((β_ x' y).hom ≫ p.evaluation')
          (p.coevaluation' ≫ S ▷ y) :=
  CobordismProgram.isSerreAutomorphism_iff_induced hC h x

section Ordered

variable {G : SegalGamma ⥤ HalfDualizableTarget.OrderedCat}

/-- In an ordered target there is at most one Serre automorphism, whatever the dual, the pairing
and the adjoint. -/
theorem isSerreAutomorphism_unique
    (hC : IsSymmetricMonoidalComplete (G ⋙ HalfDualizableTarget.orderedNerve))
    (x : ((G ⋙ HalfDualizableTarget.orderedNerve).obj (1 : ℕ)).Obj) :
    ∀ S S', IsSerreAutomorphism hC x S → IsSerreAutomorphism hC x S' → S = S' := by
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).1
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).2
  rintro S S' ⟨y, p, h⟩ ⟨y', p', h'⟩
  obtain ⟨i, he, hc⟩ := exists_dual_iso p p'
  let x' : hoCat (((G ⋙ HalfDualizableTarget.orderedNerve) ⋙ truncation 1 1).obj (1 : ℕ)) :=
    hoCat.mk (toTruncObj _ x)
  let J : x' ⊗ y ≅ x' ⊗ y' := whiskerLeftIso x' i
  have key := HalfDualizableTarget.isRightAdjointHom_comp_iso (G.obj (1 : ℕ)) J h'
  have e₁ : J.hom ≫ (β_ x' y').hom ≫ p'.evaluation' = (β_ x' y).hom ≫ p.evaluation' := by
    simp only [J, whiskerLeftIso_hom]
    rw [BraidedCategory.braiding_naturality_right_assoc, he]
  have e₂ : (p'.coevaluation' ≫ S' ▷ y') ≫ J.inv = p.coevaluation' ≫ S' ▷ y := by
    simp only [J, whiskerLeftIso_inv, Category.assoc]
    rw [← whisker_exchange]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hc)
  replace key := e₁ ▸ e₂ ▸ key
  have heq := HalfDualizableSanity.isRightAdjointHom_unique (G.obj (1 : ℕ)) h key
  rw [← coevaluation_comp_whiskerRight p, ← coevaluation_comp_whiskerRight p] at heq
  exact (cancel_epi (λ_ _).hom).1 ((tensorRightHomEquiv _ _ _ _).injective heq)

end Ordered

/-- **Example.** The odd line has exactly one Serre automorphism, an invertible one that is not
the identity: the Koszul sign. -/
theorem existsUnique_oddLine :
    ∃! S, IsSerreAutomorphism HalfDualizableTarget.isSymmetricMonoidalComplete_lineTupleGamma
        HalfDualizableTarget.oddLine S ∧ IsIso S ∧ S ≠ 𝟙 _ := by
  let hC := HalfDualizableTarget.isSymmetricMonoidalComplete_lineTupleGamma
  obtain ⟨h, hne⟩ := HalfDualizableSanity.oddLine_isHalfDualizable_and_no_compatible_pairing
  obtain ⟨S, hS, hI⟩ := (isHalfDualizable_iff_exists_isIso hC _).1 h
  refine ⟨S, ⟨hS, hI, fun e => ?_⟩, fun S' hS' => isSerreAutomorphism_unique hC _ _ _ hS'.1 hS⟩
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).1
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).2
  subst e
  obtain ⟨y, p, hp⟩ := hS
  rw [id_whiskerRight, Category.comp_id] at hp
  exact hne y p hp

/-- The identity is no Serre automorphism of the odd line. -/
theorem not_isSerreAutomorphism_id_oddLine :
    ¬ IsSerreAutomorphism HalfDualizableTarget.isSymmetricMonoidalComplete_lineTupleGamma
      HalfDualizableTarget.oddLine (𝟙 _) := fun h => by
  obtain ⟨S, ⟨hS, -, hne⟩, -⟩ := existsUnique_oddLine
  exact hne (isSerreAutomorphism_unique
    HalfDualizableTarget.isSymmetricMonoidalComplete_lineTupleGamma _ _ _ hS h)

/-- **Example.** With the 2-morphisms going upwards the identity is the Serre automorphism of
`Z`. -/
theorem isSerreAutomorphism_id_Z :
    IsSerreAutomorphism (isSymmetricMonoidalComplete_monotoneSquareGamma true)
      (object true false) (𝟙 _) := by
  obtain ⟨S, hS, -⟩ := (isHalfDualizable_iff_exists_isIso _ _).1
    HalfDualizableSanity.isHalfDualizable_object_Z
  rwa [show (𝟙 _) = S from hom_unique (Or.inl (HalfDualizableSanity.truth_toTruncObj false)) _ _]

/-- **Non-example.** With the 2-morphisms going downwards no endomorphism of `Z` is a Serre
automorphism: the evaluation has only a left adjoint. -/
theorem not_isSerreAutomorphism_Z :
    ∀ S, ¬ IsSerreAutomorphism (isSymmetricMonoidalComplete_monotoneSquareGamma false)
      (object false false) S := by
  let hA := isSymmetricMonoidal_truncationOne (isSymmetricMonoidal_monotoneSquareGamma false)
  let _ := (hoSymmMonoidal hA).1
  let _ := (hoSymmMonoidal hA).2
  have h := hoSymmMonoidal_nonempty_comparisons hA
  rintro S ⟨y, -, l, r, -, -, hlr⟩
  refine HalfDualizableSanity.not_isRightAdjointArrow ?_ (truth_unit h) l r hlr
  rw [truth_tensor h]
  exact (congrArg (· && _) (HalfDualizableSanity.truth_toTruncObj false)).trans (Bool.false_and _)

/-- **Non-example.** The three-point space of the max-plus target has no invertible Serre
automorphism. -/
theorem not_isIso_of_threePoints :
    ∀ S, IsSerreAutomorphism HalfDualizableTarget.isSymmetricMonoidalComplete_maxPlusGamma
      HalfDualizableTarget.threePoints S → ¬ IsIso S := fun S hS hI =>
  HalfDualizableSanity.not_isHalfDualizable_threePoints
    ((isHalfDualizable_iff_exists_isIso _ _).2 ⟨S, hS, hI⟩)

/-- In the discrete 2-category of the integers the identity is the Serre automorphism of every
object; in that of the natural numbers `1` has none. -/
theorem isSerreAutomorphism_int_and_not_nat :
    (∀ a : ℤ, IsSerreAutomorphism (isSymmetricMonoidalComplete_gammaConst 2 ℤ) (fun _ => a)
        (𝟙 _)) ∧
      ∀ S, ¬ IsSerreAutomorphism (isSymmetricMonoidalComplete_gammaConst 2 ℕ)
        (fun _ => (1 : ℕ)) S := by
  refine ⟨fun a => ?_, fun S hS => ?_⟩
  · obtain ⟨S, hS, -⟩ := (isHalfDualizable_iff_exists_isIso _ _).1
      ((HalfDualizableSanity.isHalfDualizable_gammaConst_iff ℤ a).2 (AddGroup.isAddUnit a))
    rwa [show (𝟙 _) = S from (hoCat.subsingleton_hom_of_discrete (Fin 1 → ℤ) _ _).elim _ _]
  · refine HalfDualizableSanity.isHalfDualizable_one_int_and_not_nat.2
      ((isHalfDualizable_iff_exists_isIso _ _).2 ⟨S, hS, ?_⟩)
    rw [show S = 𝟙 _ from (hoCat.subsingleton_hom_of_discrete (Fin 1 → ℕ) _ _).elim _ _]
    infer_instance

end CobordismProgram.SerreAutomorphismSanity
