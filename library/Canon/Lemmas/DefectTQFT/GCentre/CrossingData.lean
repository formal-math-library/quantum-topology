import Canon.Lemmas.TensorCat.GCentre.Hom
import Canon.TensorCat.GCentre.Construction

/-!
# The splittings behind a constructed structure

A constructed structure on the centre of a graded category amounts to splittings of all the
idempotents by the values of its crossing itself, from which all its constraints are computed.

* `DefectTQFT.GCentre.CrossingData`: such splittings.
* `DefectTQFT.GCentre.CrossingData.isGCentreConstruction`: they make the structure the constructed
  one.
* `DefectTQFT.GCentre.nonempty_crossingData_of_isGCentreConstruction`: a constructed structure
  has them.
-/

universe w w' v u

noncomputable section

namespace DefectTQFT.GCentre

open CategoryTheory MonoidalCategory TensorCat TensorCat.Grading
open Functor.LaxMonoidal

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [Preadditive C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C] {γ : Grading G C}

/-- Splittings, by the values of the crossing of `S`, of all the idempotents, from which the
constraints of `S` are computed. -/
structure CrossingData (γ : Grading G C) (S : BraidedGCrossed k G γ.GCentre) where
  /-- The projection to the value of the crossing. -/
  proj (g : G) (V : C) (hV : γ.component g V) (hd : IsIso (PivotalCategoryB.dim V))
    (A : γ.GCentre) : (Vᘁ : C) ⊗ (A.1 ⊗ V) ⟶ ((S.action.F g⁻¹).obj A).1
  /-- The inclusion of the value of the crossing. -/
  incl (g : G) (V : C) (hV : γ.component g V) (hd : IsIso (PivotalCategoryB.dim V))
    (A : γ.GCentre) : ((S.action.F g⁻¹).obj A).1 ⟶ (Vᘁ : C) ⊗ (A.1 ⊗ V)
  /-- The value of the crossing is a retract. -/
  incl_proj (g : G) (V : C) (hV : γ.component g V) (hd : IsIso (PivotalCategoryB.dim V))
    (A : γ.GCentre) : incl g V hV hd A ≫ proj g V hV hd A = 𝟙 _
  /-- It is the image of the idempotent of `V`. -/
  proj_incl (g : G) (V : C) (hV : γ.component g V) (hd : IsIso (PivotalCategoryB.dim V))
    (A : γ.GCentre) : proj g V hV hd A ≫ incl g V hV hd A = transition hV hV hd A
  /-- The splittings at two objects of one degree agree under the transition. -/
  incl_transition_proj (g : G) (U V : C) (hU : γ.component g U) (hV : γ.component g V)
    (hdU : IsIso (PivotalCategoryB.dim U)) (hdV : IsIso (PivotalCategoryB.dim V))
    (A : γ.GCentre) :
    incl g V hV hdV A ≫ transition hU hV hdV A ≫ proj g U hU hdU A = 𝟙 _
  /-- The functor on morphisms. -/
  map_eq (g : G) (V : C) (hV : γ.component g V) (hd : IsIso (PivotalCategoryB.dim V))
    (A B : γ.GCentre) (f : A ⟶ B) :
    ((S.action.F g⁻¹).map f).f = incl g V hV hd A ≫ (Vᘁ : C) ◁ f.f ▷ V ≫ proj g V hV hd B
  /-- The half-braidings of the values. -/
  halfBraiding_eq (g : G) (V : C) (hV : γ.component g V) (hd : IsIso (PivotalCategoryB.dim V))
    (A : γ.GCentre) (X : C) (hX : γ.component 1 X) :
    (((S.action.F g⁻¹).obj A).2.β X hX).hom =
      incl g V hV hd A ▷ X ≫ conjugateHalfBraiding hV hd hX A ≫ X ◁ proj g V hV hd A
  /-- The monoidal constraint. -/
  μ_eq (g : G) (V : C) (hV : γ.component g V) (hd : IsIso (PivotalCategoryB.dim V))
    (A B : γ.GCentre) :
    (μ (S.action.F g⁻¹) A B).f = (incl g V hV hd A ⊗ₘ incl g V hV hd B) ≫
      tensorContraction V A.1 B.1 ≫ proj g V hV hd (A ⊗ B)
  /-- The unit constraint. -/
  ε_eq (g : G) (V : C) (hV : γ.component g V) (hd : IsIso (PivotalCategoryB.dim V)) :
    (ε (S.action.F g⁻¹)).f =
      rcoev V ≫ (Vᘁ : C) ◁ (λ_ V).inv ≫ proj g V hV hd (𝟙_ γ.GCentre)
  /-- The isomorphisms `φ_g φ_h ≅ φ_{hg}`. -/
  comp_eq (g h : G) (U V W : C) (hU : γ.component g U) (hV : γ.component h V)
    (hW : γ.component (h * g) W) (hdU : IsIso (PivotalCategoryB.dim U))
    (hdV : IsIso (PivotalCategoryB.dim V)) (hdW : IsIso (PivotalCategoryB.dim W))
    (A : γ.GCentre) :
    ((S.action.γ g⁻¹ h⁻¹).hom.app A ≫
        eqToHom (congrArg (fun m => (S.action.F m).obj A) (mul_inv_rev h g).symm)).f =
      incl g U hU hdU ((S.action.F h⁻¹).obj A) ≫ (Uᘁ : C) ◁ (incl h V hV hdV A ▷ U) ≫
        composition hU hV hW hdU hdV A ≫ proj (h * g) W hW hdW A
  /-- The isomorphism `id ≅ φ_1`. -/
  unit_eq (U : C) (hU : γ.component 1 U) (hd : IsIso (PivotalCategoryB.dim U))
    (A : γ.GCentre) :
    (S.action.unitIso.inv.app A ≫
        eqToHom (congrArg (fun m => (S.action.F m).obj A) (inv_one (G := G)).symm)).f =
      unitMap hU A ≫ proj 1 U hU hd A
  /-- The enhanced braiding at an object of the centre is inverse to the crossed braiding. -/
  braiding_eq (g : G) (B : γ.GCentre) (hB : S.grading.component g B)
    (hB' : γ.component g B.1) (V : C) (hV : γ.component g V)
    (hd : IsIso (PivotalCategoryB.dim V)) (A : γ.GCentre) :
    preBraiding hV hB' A ≫ B.1 ◁ proj g V hV hd A ≫
        (S.braiding g B hB ((S.action.F g⁻¹).obj A)).hom.f ≫
          ((S.action.invCompIso g).hom.app A).f ▷ B.1 =
      𝟙 (A.1 ⊗ B.1)

omit [Linear k C] [MonoidalLinear k C] in
/-- The underlying morphism of a composite in the centre. -/
theorem comp_hom_f {A B D : γ.GCentre} (f : A ⟶ B) (f' : B ⟶ D) : (f ≫ f').f = f.f ≫ f'.f :=
  rfl

omit [Linear k C] [MonoidalLinear k C] in
/-- The half-braiding with `X ⊗ Uᘁ` is natural in the object of the centre. -/
theorem preBraiding_naturality {g : G} {U X : C} (hU : γ.component g U) (hX : γ.component g X)
    {A B : γ.GCentre} (f : A ⟶ B) :
    f.f ▷ X ≫ preBraiding hU hX B = preBraiding hU hX A ≫ X ◁ (Uᘁ : C) ◁ f.f ▷ U := by
  set Y := X ⊗ (Uᘁ : C)
  set hY := tensor_dual_mem hU hX
  set η := (ρ_ X).inv ≫ X ◁ rcoev U ≫ (α_ X (Uᘁ : C) U).inv
  calc
    _ = 𝟙 _ ⊗≫ (f.f ▷ X ≫ B.1 ◁ η) ⊗≫ (B.2.β Y hY).hom ▷ U ⊗≫ 𝟙 _ := by
      simp only [preBraiding]; monoidal
    _ = 𝟙 _ ⊗≫ A.1 ◁ η ⊗≫ (f.f ▷ Y ≫ (B.2.β Y hY).hom) ▷ U ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [f.comm Y hY]
      simp only [preBraiding, Y, η]
      monoidal

omit [Linear k C] [MonoidalLinear k C] in
/-- The transition is natural in the object of the centre. -/
theorem transition_naturality {g : G} {U V : C} (hU : γ.component g U) (hV : γ.component g V)
    (hd : IsIso (PivotalCategoryB.dim V)) {A B : γ.GCentre} (f : A ⟶ B) :
    (Vᘁ : C) ◁ f.f ▷ V ≫ transition hU hV hd B =
      transition hU hV hd A ≫ (Uᘁ : C) ◁ f.f ▷ U := by
  have h : (Vᘁ : C) ◁ f.f ▷ V ≫ closeLeft V (preBraiding hU hV B) =
      closeLeft V (preBraiding hU hV A) ≫ (Uᘁ : C) ◁ f.f ▷ U := by
    simp only [closeLeft]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, preBraiding_naturality]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
  simp only [transition, divDim, Category.assoc]
  rw [reassoc_of% h, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    leftUnitor_naturality]

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C]
  [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C] in
/-- A natural morphism between two images of idempotents, followed by the second inclusion. -/
theorem splice {X P Q P' Q' R T Z Z' : C} {a : X ⟶ P} {q : P ⟶ Q} {p : Q ⟶ P} {w : Q ⟶ Q'}
    {p' : Q' ⟶ P'} {q' : P' ⟶ Q'} {tr : Q ⟶ Q} {tr' : Q' ⟶ Q'} {v : Q' ⟶ R} {c : R ⟶ T}
    {pw : T ⟶ Z} {jj : Z ⟶ Z'} {wv : Q ⟶ R} (h₁ : p' ≫ q' = tr') (h₂ : w ≫ tr' = tr ≫ w)
    (h₃ : p ≫ q = tr) (h₄ : q ≫ p = 𝟙 P) (h₅ : wv = w ≫ v) :
    ((a ≫ q ≫ w ≫ p') ≫ q' ≫ v ≫ c ≫ pw) ≫ jj = (a ≫ q) ≫ wv ≫ c ≫ pw ≫ jj := by
  subst h₁ h₃ h₅
  simp only [Category.assoc]
  rw [reassoc_of% h₂, reassoc_of% h₄]

namespace CrossingData

variable {S : BraidedGCrossed k G γ.GCentre} (L : CrossingData γ S)

/-- The endofunctor at an object, equal to the crossing of its degree. -/
def crossingFunctor {g : G} (V : DimensionedObject γ g) : CrossingFunctor γ V where
  functor := S.action.F g⁻¹
  monoidal := S.action.monoidal g⁻¹
  proj := L.proj g V.1 V.2.1 V.2.2
  incl := L.incl g V.1 V.2.1 V.2.2
  incl_proj := L.incl_proj g V.1 V.2.1 V.2.2
  proj_incl := L.proj_incl g V.1 V.2.1 V.2.2
  halfBraiding_eq := L.halfBraiding_eq g V.1 V.2.1 V.2.2
  map_eq := L.map_eq g V.1 V.2.1 V.2.2
  μ_eq := L.μ_eq g V.1 V.2.1 V.2.2
  ε_eq := L.ε_eq g V.1 V.2.1 V.2.2

theorem connecting_eq {g : G} (U V : DimensionedObject γ g) (A : γ.GCentre) :
    (L.crossingFunctor U).connecting (L.crossingFunctor V) A = 𝟙 _ :=
  L.incl_transition_proj g U.1 V.1 U.2.1 V.2.1 U.2.2 V.2.2 A

/-- The crossing of one degree is the limit, with identities as its cone. -/
def crossingLimit (g : G) (hg : Nonempty (DimensionedObject γ g)) :
    CrossingLimit γ g (S.action.F g⁻¹) where
  system := L.crossingFunctor
  cone _ := Iso.refl _
  cone_isMonoidal _ := inferInstanceAs (NatTrans.IsMonoidal (𝟙 (S.action.F g⁻¹)))
  cone_connecting U V A := by
    rw [connecting_eq]
    exact Category.comp_id _
  isLimit ψ _ c hc hδ := by
    obtain ⟨V₀⟩ := hg
    refine ⟨c V₀, ⟨hc V₀, fun V => ?_⟩, fun u hu => ?_⟩
    · refine (Category.comp_id _).trans (NatTrans.ext (funext fun A => GCentre.hom_ext ?_))
      have h := hδ V V₀ A
      rw [connecting_eq] at h
      exact (Category.comp_id _).symm.trans h
    · exact (Category.comp_id _).symm.trans (hu.2 V₀)

include L in
/-- The structure is the constructed one. -/
theorem isGCentreConstruction (hne : ∀ g, Nonempty (DimensionedObject γ g))
    (hS : ∀ g (A : γ.GCentre), S.grading.component g A ↔ γ.component g A.1) :
    IsGCentreConstruction γ S := by
  refine ⟨hne, hS, fun g => L.crossingLimit g (hne g), fun g h U V W A => ?_, fun U A => ?_,
    fun g B hB hB' V A => ?_⟩
  · refine (Category.comp_id _).trans ((L.comp_eq g h U.1 V.1 W.1 U.2.1 V.2.1 W.2.1 U.2.2 V.2.2
      W.2.2 A).trans ?_)
    refine Eq.symm (Eq.trans (congrArg (· ≫ _) ?_) (Category.id_comp _))
    exact (Category.id_comp _).trans
      (congrArg (fun m => m.f) ((S.action.F g⁻¹).map_id ((S.action.F h⁻¹).obj A)))
  · exact (Category.comp_id _).trans (L.unit_eq U.1 U.2.1 U.2.2 A)
  · refine Eq.trans ?_ (L.braiding_eq g B hB hB' V.1 V.2.1 V.2.2 A)
    exact congrArg (_ ≫ _ ≫ ·)
      ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.id_comp _))

end CrossingData

/-- A constructed structure has splittings by the values of its crossing: those of the system
carried along the universal cone. -/
theorem nonempty_crossingData_of_isGCentreConstruction {S : BraidedGCrossed k G γ.GCentre}
    (h : IsGCentreConstruction γ S) : Nonempty (CrossingData γ S) := by
  obtain ⟨-, -, L, hcomp, hunit, hbraid⟩ := h
  let D : ∀ g (V : C), γ.component g V → IsIso (PivotalCategoryB.dim V) → DimensionedObject γ g :=
    fun g V hV hd => ⟨V, hV, hd⟩
  let i : ∀ g (V : DimensionedObject γ g) (A : γ.GCentre),
      ((S.action.F g⁻¹).obj A).1 ⟶ (((L g).system V).functor.obj A).1 :=
    fun g V A => (((L g).cone V).hom.app A).f
  let j : ∀ g (V : DimensionedObject γ g) (A : γ.GCentre),
      (((L g).system V).functor.obj A).1 ⟶ ((S.action.F g⁻¹).obj A).1 :=
    fun g V A => (((L g).cone V).inv.app A).f
  have hij : ∀ g V A, i g V A ≫ j g V A = 𝟙 _ := fun g V A =>
    congrArg (fun m => m.f) (((L g).cone V).hom_inv_id_app A)
  have hji : ∀ g V A, j g V A ≫ i g V A = 𝟙 _ := fun g V A =>
    congrArg (fun m => m.f) (((L g).cone V).inv_hom_id_app A)
  have hji' : ∀ g V A {Z : C} (f : (((L g).system V).functor.obj A).1 ⟶ Z),
      j g V A ≫ i g V A ≫ f = f := fun g V A Z f => by rw [← Category.assoc, hji, Category.id_comp]
  refine ⟨{
    proj := fun g V hV hd A => ((L g).system (D g V hV hd)).proj A ≫ j g (D g V hV hd) A
    incl := fun g V hV hd A => i g (D g V hV hd) A ≫ ((L g).system (D g V hV hd)).incl A
    incl_proj := fun g V hV hd A => ?_
    proj_incl := fun g V hV hd A => ?_
    incl_transition_proj := fun g U V hU hV hdU hdV A => ?_
    map_eq := fun g V hV hd A B f => ?_
    halfBraiding_eq := fun g V hV hd A X hX => ?_
    μ_eq := fun g V hV hd A B => ?_
    ε_eq := fun g V hV hd => ?_
    comp_eq := fun g h U V W hU hV hW hdU hdV hdW A => ?_
    unit_eq := fun U hU hd A => ?_
    braiding_eq := fun g B hB hB' V hV hd A => ?_ }⟩
  · rw [Category.assoc, ← Category.assoc (((L g).system _).incl A),
      ((L g).system _).incl_proj, Category.id_comp, hij]
  · rw [Category.assoc, hji']
    exact ((L g).system (D g V hV hd)).proj_incl A
  · have h := (L g).cone_connecting (D g U hU hdU) (D g V hV hdV) A
    simp only [CrossingFunctor.connecting] at h
    change i g _ A ≫ _ = i g _ A at h
    calc
      _ = (i g (D g V hV hdV) A ≫ ((L g).system (D g V hV hdV)).incl A ≫
          transition hU hV hdV A ≫ ((L g).system (D g U hU hdU)).proj A) ≫
            j g (D g U hU hdU) A := by simp only [Category.assoc]
      _ = _ := by rw [h, hij]
  · have n : ((S.action.F g⁻¹).map f).f ≫ i g (D g V hV hd) B =
        i g (D g V hV hd) A ≫ (((L g).system (D g V hV hd)).functor.map f).f :=
      congrArg (fun m => m.f) (((L g).cone (D g V hV hd)).hom.naturality f)
    rw [((L g).system (D g V hV hd)).map_eq] at n
    rw [← Category.comp_id ((S.action.F g⁻¹).map f).f, ← hij g (D g V hV hd) B, reassoc_of% n]
    simp only [Category.assoc]
    rfl
  · have n := (((L g).cone (D g V hV hd)).hom.app A).comm X hX
    change i g (D g V hV hd) A ▷ X ≫ _ = _ ≫ X ◁ i g (D g V hV hd) A at n
    rw [((L g).system (D g V hV hd)).halfBraiding_eq A X hX] at n
    rw [← Category.comp_id (((S.action.F g⁻¹).obj A).2.β X hX).hom,
      ← MonoidalCategory.whiskerLeft_id, ← hij g (D g V hV hd) A,
      MonoidalCategory.whiskerLeft_comp, ← reassoc_of% n]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  · let _ := ((L g).system (D g V hV hd)).monoidal
    have := (L g).cone_isMonoidal (D g V hV hd)
    have n : (μ (S.action.F g⁻¹) A B).f ≫ i g (D g V hV hd) (A ⊗ B) =
        (i g (D g V hV hd) A ⊗ₘ i g (D g V hV hd) B) ≫
          (μ ((L g).system (D g V hV hd)).functor A B).f :=
      congrArg (fun m => m.f)
        (NatTrans.IsMonoidal.tensor (τ := ((L g).cone (D g V hV hd)).hom) A B)
    rw [((L g).system (D g V hV hd)).μ_eq A B] at n
    rw [← Category.comp_id (μ (S.action.F g⁻¹) A B).f, ← hij g (D g V hV hd) (A ⊗ B),
      reassoc_of% n, ← MonoidalCategory.tensorHom_comp_tensorHom]
    simp only [Category.assoc, D]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))
  · let _ := ((L g).system (D g V hV hd)).monoidal
    have := (L g).cone_isMonoidal (D g V hV hd)
    have n : (ε (S.action.F g⁻¹)).f ≫ i g (D g V hV hd) (𝟙_ γ.GCentre) =
        (ε ((L g).system (D g V hV hd)).functor).f :=
      congrArg (fun m => m.f) (NatTrans.IsMonoidal.unit (τ := ((L g).cone (D g V hV hd)).hom))
    rw [((L g).system (D g V hV hd)).ε_eq] at n
    rw [← Category.comp_id (ε (S.action.F g⁻¹)).f, ← hij g (D g V hV hd) (𝟙_ γ.GCentre),
      reassoc_of% n]
    simp only [Category.assoc, D]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))
  · have e := hcomp g h (D g U hU hdU) (D h V hV hdV) (D (h * g) W hW hdW) A
    have n := ((L g).system (D g U hU hdU)).map_eq _ _
      (((L h).cone (D h V hV hdV)).hom.app A)
    rw [n] at e
    refine ((Category.comp_id _).symm.trans
      (congrArg (_ ≫ ·) (hij (h * g) (D (h * g) W hW hdW) A).symm)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans ?_)
    exact splice (((L g).system (D g U hU hdU)).proj_incl _)
      (transition_naturality hU hU hdU (((L h).cone (D h V hV hdV)).hom.app A))
      (((L g).system (D g U hU hdU)).proj_incl _) (((L g).system (D g U hU hdU)).incl_proj _)
      (by simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]; rfl)
  · have e := hunit (D 1 U hU hd) A
    refine ((Category.comp_id _).symm.trans
      (congrArg (_ ≫ ·) (hij 1 (D 1 U hU hd) A).symm)).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans (Category.assoc _ _ _))
  · refine Eq.trans ?_ (hbraid g B hB hB' (D g V hV hd) A)
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rfl

end DefectTQFT.GCentre
