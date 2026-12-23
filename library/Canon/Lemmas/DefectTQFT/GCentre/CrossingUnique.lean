import Canon.Lemmas.DefectTQFT.GCentre.CrossingLimit

/-!
# Two constructed structures on the centre of a graded category agree

* `DefectTQFT.GCentre.CrossingData.compare`: the isomorphism between the values of two crossings
  that split the same idempotents.
* `DefectTQFT.GCentre.CrossingData.actionIso`: two constructed structures have isomorphic
  crossings, compatibly with all their constraints and with their braidings.
* `DefectTQFT.GCentre.CrossingData.isGCentreStructure_of_isGCentreStructure`: with one
  constructed structure every other has the enhanced braiding that extends the half-braidings.
-/

universe w w' v u

noncomputable section

namespace DefectTQFT.GCentre

open CategoryTheory MonoidalCategory TensorCat TensorCat.Grading
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] {γ : Grading G C}

omit [MonoidalCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- Replacing the last morphism of a composite of three. -/
theorem comp₃_comp {X Y Z T T' : C} (a : X ⟶ Y) (b : Y ⟶ Z) (p : Z ⟶ T) (c : T ⟶ T')
    (p' : Z ⟶ T') (h : p ≫ c = p') : (a ≫ b ≫ p) ≫ c = a ≫ b ≫ p' := by
  simp [h]

namespace CrossingData

variable {S S' : BraidedGCrossed k G γ.GCentre} (L : CrossingData γ S) (L' : CrossingData γ S')
  {g : G} {V : C} (hV : γ.component g V) (hd : IsIso (PivotalCategoryB.dim V))

/-- The projection absorbs the idempotent. -/
@[reassoc]
theorem transition_proj (A : γ.GCentre) :
    transition hV hV hd A ≫ L.proj g V hV hd A = L.proj g V hV hd A := by
  rw [← L.proj_incl g V hV hd A, Category.assoc, L.incl_proj, Category.comp_id]

/-- The inclusion absorbs the idempotent. -/
@[reassoc]
theorem incl_transition (A : γ.GCentre) :
    L.incl g V hV hd A ≫ transition hV hV hd A = L.incl g V hV hd A := by
  rw [← L.proj_incl g V hV hd A, ← Category.assoc, L.incl_proj, Category.id_comp]

/-- Two splittings of one idempotent agree on it. -/
@[reassoc]
theorem proj_incl' (A : γ.GCentre) :
    L.proj g V hV hd A ≫ L.incl g V hV hd A = transition hV hV hd A :=
  L.proj_incl g V hV hd A

/-- The morphism between the values of two crossings at `V`. -/
def compareHom (A : γ.GCentre) :
    ((S.action.F g⁻¹).obj A).1 ⟶ ((S'.action.F g⁻¹).obj A).1 :=
  L.incl g V hV hd A ≫ L'.proj g V hV hd A

/-- The morphism between the values, followed by the inclusion of the second. -/
@[reassoc]
theorem compareHom_incl (A : γ.GCentre) :
    compareHom L L' hV hd A ≫ L'.incl g V hV hd A = L.incl g V hV hd A := by
  rw [compareHom, Category.assoc, L'.proj_incl, incl_transition]

/-- The projection of the first, followed by the morphism between the values. -/
@[reassoc]
theorem proj_compareHom (A : γ.GCentre) :
    L.proj g V hV hd A ≫ compareHom L L' hV hd A = L'.proj g V hV hd A := by
  rw [compareHom, proj_incl'_assoc, transition_proj]

/-- Comparing there and back is the identity. -/
theorem compareHom_compareHom (A : γ.GCentre) :
    compareHom L L' hV hd A ≫ compareHom L' L hV hd A = 𝟙 _ := by
  rw [compareHom, Category.assoc, proj_compareHom, L.incl_proj]

/-- The isomorphism between the values of two crossings. -/
def compare (A : γ.GCentre) : (S.action.F g⁻¹).obj A ≅ (S'.action.F g⁻¹).obj A :=
  RelativeCenter.isoMk
    { hom := compareHom L L' hV hd A
      inv := compareHom L' L hV hd A
      hom_inv_id := compareHom_compareHom L L' hV hd A
      inv_hom_id := compareHom_compareHom L' L hV hd A }
    fun X hX => by
      rw [L.halfBraiding_eq g V hV hd A X hX, L'.halfBraiding_eq g V hV hd A X hX,
        ← comp_whiskerRight_assoc, compareHom_incl, Category.assoc, Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp, proj_compareHom]

/-- The underlying morphism of the comparison. -/
theorem compare_hom_f (A : γ.GCentre) : (compare L L' hV hd A).hom.f = compareHom L L' hV hd A :=
  rfl

/-- The isomorphism between two crossings. -/
def compareIso : S.action.F g⁻¹ ≅ S'.action.F g⁻¹ :=
  NatIso.ofComponents (compare L L' hV hd) fun {A B} f => GCentre.hom_ext (by
    rw [GCentre.comp_f, GCentre.comp_f, compare_hom_f, compare_hom_f,
      L.map_eq g V hV hd A B f, L'.map_eq g V hV hd A B f, Category.assoc, Category.assoc,
      proj_compareHom, compareHom_incl_assoc])

/-- The comparison respects the monoidal constraint. -/
theorem compareHom_μ (A B : γ.GCentre) :
    (μ (S.action.F g⁻¹) A B).f ≫ compareHom L L' hV hd (A ⊗ B) =
      (compareHom L L' hV hd A ⊗ₘ compareHom L L' hV hd B) ≫ (μ (S'.action.F g⁻¹) A B).f := by
  rw [L.μ_eq g V hV hd A B, L'.μ_eq g V hV hd A B]
  refine (comp₃_comp _ _ _ _ _ (proj_compareHom L L' hV hd (A ⊗ B))).trans ?_
  refine (congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _)
  exact ((MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans
    (by rw [compareHom_incl, compareHom_incl])).symm

/-- The comparison respects the unit constraint. -/
theorem ε_compareHom :
    (ε (S.action.F g⁻¹)).f ≫ compareHom L L' hV hd (𝟙_ γ.GCentre) =
      (ε (S'.action.F g⁻¹)).f := by
  rw [L.ε_eq g V hV hd, L'.ε_eq g V hV hd]
  exact comp₃_comp _ _ _ _ _ (proj_compareHom L L' hV hd _)

/-- The comparison respects the composition isomorphisms. -/
theorem compareHom_comp {h : G} {U : C} (hU : γ.component h U)
    (hdU : IsIso (PivotalCategoryB.dim U)) {W : C} (hW : γ.component (h * g) W)
    (hdW : IsIso (PivotalCategoryB.dim W)) (A : γ.GCentre) :
    ((S.action.γ g⁻¹ h⁻¹).hom.app A ≫
        eqToHom (congrArg (fun m => (S.action.F m).obj A) (mul_inv_rev h g).symm)).f ≫
      compareHom L L' hW hdW A =
    compareHom L L' hV hd ((S.action.F h⁻¹).obj A) ≫
      ((S'.action.F g⁻¹).map (compare L L' hU hdU A).hom).f ≫
        ((S'.action.γ g⁻¹ h⁻¹).hom.app A ≫
          eqToHom (congrArg (fun m => (S'.action.F m).obj A) (mul_inv_rev h g).symm)).f := by
  rw [L.comp_eq g h V U W hV hU hW hd hdU hdW A, L'.comp_eq g h V U W hV hU hW hd hdU hdW A,
    L'.map_eq g V hV hd, compare_hom_f]
  simp only [Category.assoc]
  rw [proj_compareHom, compareHom_incl_assoc, proj_incl'_assoc]
  have n := transition_naturality hV hV hd (compare L L' hU hdU A).hom
  rw [compare_hom_f] at n
  rw [reassoc_of% n, incl_transition_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← comp_whiskerRight, compareHom_incl]

/-- The comparison respects the unit isomorphisms. -/
theorem compareHom_unit {U : C} (hU : γ.component 1 U) (hdU : IsIso (PivotalCategoryB.dim U))
    (A : γ.GCentre) :
    (S.action.unitIso.inv.app A ≫
        eqToHom (congrArg (fun m => (S.action.F m).obj A) (inv_one (G := G)).symm)).f ≫
      compareHom L L' hU hdU A =
    (S'.action.unitIso.inv.app A ≫
        eqToHom (congrArg (fun m => (S'.action.F m).obj A) (inv_one (G := G)).symm)).f := by
  rw [L.unit_eq U hU hdU A, L'.unit_eq U hU hdU A, Category.assoc, proj_compareHom]

/-- The comparison carries one braiding to the other. -/
theorem compareHom_braiding (B : γ.GCentre) (hB : S.grading.component g B)
    (hB' : S'.grading.component g B) (hB₁ : γ.component g B.1) (A : γ.GCentre) :
    B.1 ◁ compareHom L L' hV hd A ≫
        (S'.braiding g B hB' ((S'.action.F g⁻¹).obj A)).hom.f ≫
          ((S'.action.invCompIso g).hom.app A).f ▷ B.1 =
      (S.braiding g B hB ((S.action.F g⁻¹).obj A)).hom.f ≫
        ((S.action.invCompIso g).hom.app A).f ▷ B.1 := by
  have h := L.braiding_eq g B hB hB₁ V hV hd A
  have h' := L'.braiding_eq g B hB' hB₁ V hV hd A
  let R := (Grading.GCentre.forget γ).mapIso (S.braiding g B hB ((S.action.F g⁻¹).obj A)) ≪≫
    whiskerRightIso ((Grading.GCentre.forget γ).mapIso ((S.action.invCompIso g).app A)) B.1
  have hR : preBraiding hV hB₁ A ≫ B.1 ◁ L.proj g V hV hd A = R.inv := by
    refine (cancel_mono R.hom).1 ?_
    exact ((Category.assoc _ _ _).trans h).trans R.inv_hom_id.symm
  have : IsIso (preBraiding hV hB₁ A ≫ B.1 ◁ L.proj g V hV hd A) :=
    ⟨⟨R.hom, (congrArg (· ≫ R.hom) hR).trans R.inv_hom_id,
      (congrArg (R.hom ≫ ·) hR).trans R.hom_inv_id⟩⟩
  refine (cancel_epi (preBraiding hV hB₁ A ≫ B.1 ◁ L.proj g V hV hd A)).1 ?_
  refine Eq.trans ?_ (((Category.assoc _ _ _).trans h).symm)
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) h')
  exact (MonoidalCategory.whiskerLeft_comp_assoc _ _ _ _).symm.trans
    (by rw [proj_compareHom])

section Transfer

variable (Z : G → C) (hZ : ∀ g, γ.component g (Z g))
  (hZd : ∀ g, IsIso (PivotalCategoryB.dim (Z g)))

/-- The comparison of the functors by which `g` acts. -/
def actionIso (g : G) : S.action.F g ≅ S'.action.F g :=
  eqToIso (congrArg S.action.F (inv_inv g).symm) ≪≫ compareIso L L' (hZ g⁻¹) (hZd g⁻¹) ≪≫
    eqToIso (congrArg S'.action.F (inv_inv g))

/-- At an inverse the comparison is the one of the splittings. -/
theorem actionIso_inv (g : G) (A : γ.GCentre) :
    (actionIso L L' Z hZ hZd g⁻¹).hom.app A = (compare L L' (hZ g) (hZd g) A).hom := by
  have : ∀ g' (h : g' = g),
      eqToHom (congrArg (fun m => (S.action.F m⁻¹).obj A) h.symm) ≫
        (compare L L' (hZ g') (hZd g') A).hom ≫
          eqToHom (congrArg (fun m => (S'.action.F m⁻¹).obj A) h) =
        (compare L L' (hZ g) (hZd g) A).hom := by
    rintro g' rfl
    simp
  refine Eq.trans ?_ (this g⁻¹⁻¹ (inv_inv g))
  simp [actionIso, compareIso]

/-- The comparisons at equal elements agree. -/
theorem actionIso_congr {g g' : G} (h : g = g') (A : γ.GCentre) :
    eqToHom (congrArg (fun m => (S.action.F m).obj A) h) ≫
        (actionIso L L' Z hZ hZd g').hom.app A =
      (actionIso L L' Z hZ hZd g).hom.app A ≫
        eqToHom (congrArg (fun m => (S'.action.F m).obj A) h) := by
  subst h
  simp

/-- The comparisons respect the composition isomorphisms. -/
theorem actionIso_γ (a b : G) (A : γ.GCentre) :
    (S.action.γ a b).hom.app A ≫ (actionIso L L' Z hZ hZd (a * b)).hom.app A =
      (actionIso L L' Z hZ hZd a).hom.app ((S.action.F b).obj A) ≫
        (S'.action.F a).map ((actionIso L L' Z hZ hZd b).hom.app A) ≫
          (S'.action.γ a b).hom.app A := by
  obtain ⟨g, rfl⟩ : ∃ g, a = g⁻¹ := ⟨a⁻¹, (inv_inv a).symm⟩
  obtain ⟨h, rfl⟩ : ∃ h, b = h⁻¹ := ⟨b⁻¹, (inv_inv b).symm⟩
  rw [← cancel_mono (eqToHom (congrArg (fun m => (S'.action.F m).obj A) (mul_inv_rev h g).symm))]
  simp only [Category.assoc]
  rw [← actionIso_congr L L' Z hZ hZd (mul_inv_rev h g).symm A, actionIso_inv, actionIso_inv,
    actionIso_inv]
  exact GCentre.hom_ext ((congrArg (· ≫ _) (rfl : _ = ((S.action.γ g⁻¹ h⁻¹).hom.app A).f)).trans
    ((Category.assoc _ _ _).symm.trans
      (compareHom_comp L L' (hZ g) (hZd g) (hZ h) (hZd h) (hZ (h * g)) (hZd (h * g)) A)))

/-- The comparisons respect the unit isomorphisms. -/
theorem actionIso_unit (A : γ.GCentre) :
    (actionIso L L' Z hZ hZd 1).hom.app A ≫ S'.action.unitIso.hom.app A =
      S.action.unitIso.hom.app A := by
  have h : S.action.unitIso.inv.app A ≫ (actionIso L L' Z hZ hZd 1).hom.app A =
      S'.action.unitIso.inv.app A := by
    rw [← cancel_mono (eqToHom (congrArg (fun m => (S'.action.F m).obj A) (inv_one (G := G)).symm)),
      Category.assoc, ← actionIso_congr L L' Z hZ hZd (inv_one (G := G)).symm A, actionIso_inv]
    exact GCentre.hom_ext ((Category.assoc _ _ _).symm.trans
      (compareHom_unit L L' (hZ 1) (hZd 1) A))
  rw [← cancel_epi (S.action.unitIso.inv.app A), reassoc_of% h, Iso.inv_hom_id_app,
    Iso.inv_hom_id_app]

/-- The comparisons respect the isomorphisms to the identity. -/
theorem actionIso_invCompIso (g : G) (A : γ.GCentre) :
    (actionIso L L' Z hZ hZd g).hom.app ((S.action.F g⁻¹).obj A) ≫
        (S'.action.F g).map ((actionIso L L' Z hZ hZd g⁻¹).hom.app A) ≫
          (S'.action.invCompIso g).hom.app A =
      (S.action.invCompIso g).hom.app A := by
  simp only [GroupAction.invCompIso, Iso.trans_hom, NatTrans.comp_app,
    GroupAction.congrIso_hom_app]
  rw [← reassoc_of% actionIso_γ L L' Z hZ hZd g g⁻¹ A,
    ← reassoc_of% actionIso_congr L L' Z hZ hZd (mul_inv_cancel g) A, actionIso_unit]

/-- The comparisons respect the monoidal constraints. -/
theorem actionIso_δ (a : G) (A B : γ.GCentre) :
    (actionIso L L' Z hZ hZd a).hom.app (A ⊗ B) ≫ δ (S'.action.F a) A B =
      δ (S.action.F a) A B ≫ ((actionIso L L' Z hZ hZd a).hom.app A ⊗ₘ
        (actionIso L L' Z hZ hZd a).hom.app B) := by
  obtain ⟨g, rfl⟩ : ∃ g, a = g⁻¹ := ⟨a⁻¹, (inv_inv a).symm⟩
  have h : μ (S.action.F g⁻¹) A B ≫ (compare L L' (hZ g) (hZd g) (A ⊗ B)).hom =
      ((compare L L' (hZ g) (hZd g) A).hom ⊗ₘ (compare L L' (hZ g) (hZd g) B).hom) ≫
        μ (S'.action.F g⁻¹) A B :=
    GCentre.hom_ext (compareHom_μ L L' (hZ g) (hZd g) A B)
  rw [actionIso_inv, actionIso_inv, actionIso_inv, ← cancel_epi (μ (S.action.F g⁻¹) A B),
    reassoc_of% h, Functor.Monoidal.μ_δ, Functor.Monoidal.μ_δ_assoc, Category.comp_id]

/-- The comparisons carry one braiding to the other. -/
theorem actionIso_braiding (g : G) (B : γ.GCentre) (hB : S.grading.component g B)
    (hB' : S'.grading.component g B) (hB₁ : γ.component g B.1) (X : γ.GCentre) :
    (S.braiding g B hB X).hom ≫ (actionIso L L' Z hZ hZd g).hom.app X ▷ B =
      (S'.braiding g B hB' X).hom := by
  have key : ∀ A : γ.GCentre, (S.braiding g B hB ((S.action.F g⁻¹).obj A)).hom ≫
      (actionIso L L' Z hZ hZd g).hom.app ((S.action.F g⁻¹).obj A) ▷ B =
        (S'.braiding g B hB' ((S.action.F g⁻¹).obj A)).hom := fun A => by
    have h : B ◁ (compare L L' (hZ g) (hZd g) A).hom ≫
        (S'.braiding g B hB' ((S'.action.F g⁻¹).obj A)).hom ≫
          (S'.action.invCompIso g).hom.app A ▷ B =
        (S.braiding g B hB ((S.action.F g⁻¹).obj A)).hom ≫
          (S.action.invCompIso g).hom.app A ▷ B :=
      GCentre.hom_ext (compareHom_braiding L L' (hZ g) (hZd g) B hB hB' hB₁ A)
    rw [← actionIso_inv L L' Z hZ hZd g A, reassoc_of% S'.braiding_naturality_right g B hB',
      ← comp_whiskerRight, ← actionIso_invCompIso L L' Z hZ hZd g A] at h
    simp only [comp_whiskerRight] at h
    rw [← cancel_mono ((S'.action.F g).map ((actionIso L L' Z hZ hZd g⁻¹).hom.app A) ▷ B ≫
      (S'.action.invCompIso g).hom.app A ▷ B)]
    simp only [Category.assoc]
    exact h.symm
  let i := (S.action.compInvIso g).app X
  have hi := key ((S.action.F g).obj X)
  rw [← cancel_epi (B ◁ i.hom)]
  erw [S'.braiding_naturality_right g B hB' i.hom,
    reassoc_of% S.braiding_naturality_right g B hB i.hom, ← hi]
  rw [Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight]
  exact congrArg (_ ≫ · ▷ B) ((actionIso L L' Z hZ hZd g).hom.naturality i.hom)

include L L' Z hZ hZd in
/-- A constructed structure has the characterisation by an enhanced braiding that another
constructed structure has. -/
theorem isGCentreStructure_of_isGCentreStructure
    (hS' : ∀ g (A : γ.GCentre), S'.grading.component g A ↔ γ.component g A.1)
    (hS : γ.IsGCentreStructure S) : γ.IsGCentreStructure S' := by
  obtain ⟨hg, e, h1, h2, h3, h4, h5, h6⟩ := hS
  let w := actionIso L L' Z hZ hZd
  let wf : ∀ g A, ((S.action.F g).obj A).1 ≅ ((S'.action.F g).obj A).1 := fun g A =>
    (Grading.GCentre.forget γ).mapIso ((w g).app A)
  refine ⟨hS', fun g V hV A => e g V hV A ≪≫ whiskerRightIso (wf g A) V,
    fun g V V' hV hV' f A => ?_, fun g V hV A B f => ?_, fun g B hB hB' A => ?_,
    fun V hV A => ?_, fun g V hV A B => ?_, fun g h V W hV hW A => ?_⟩
  · simp only [Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
    rw [reassoc_of% h1 g V V' hV hV' f A, whisker_exchange]
  · simp only [Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
    have n : ((S.action.F g).map f).f ≫ (wf g B).hom = (wf g A).hom ≫ ((S'.action.F g).map f).f :=
      congrArg (fun m => m.f) ((w g).hom.naturality f)
    rw [reassoc_of% h2 g V hV A B f, ← comp_whiskerRight, ← comp_whiskerRight]
    exact congrArg (_ ≫ · ▷ V) n
  · have hB₀ := (hg g B).2 hB'
    have h := congrArg (fun m : (B ⊗ A ⟶ (S'.action.F g).obj A ⊗ B) => m.f)
      (actionIso_braiding L L' Z hZ hZd g B hB₀ hB hB' A)
    refine h.symm.trans ?_
    exact congrArg (· ≫ _) (h3 g B hB₀ hB' A)
  · simp only [Iso.trans_hom, whiskerRightIso_hom, Category.assoc, ← comp_whiskerRight]
    rw [← h4 V hV A]
    exact congrArg (_ ≫ · ▷ V) (congrArg (fun m => m.f) (actionIso_unit L L' Z hZ hZd A))
  · have n : (wf g (A ⊗ B)).hom ≫ (δ (S'.action.F g) A B).f =
        (δ (S.action.F g) A B).f ≫ ((wf g A).hom ⊗ₘ (wf g B).hom) :=
      congrArg (fun m => m.f) (actionIso_δ L L' Z hZ hZd g A B)
    simp only [Iso.trans_hom, whiskerRightIso_hom]
    have n' : (wf g (A ⊗ B)).hom ▷ V ≫ (δ (S'.action.F g) A B).f ▷ V =
        ((δ (S.action.F g) A B).f ≫ ((wf g A).hom ⊗ₘ (wf g B).hom)) ▷ V :=
      (comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ V) n)
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) n'))))).trans ?_
    calc
      _ = ((α_ V A.1 B.1).hom ≫ (e g V hV (A ⊗ B)).hom ≫ (δ (S.action.F g) A B).f ▷ V ≫
          (α_ ((S.action.F g).obj A).1 ((S.action.F g).obj B).1 V).hom) ≫
            (wf g A).hom ▷ (((S.action.F g).obj B).1 ⊗ V) ≫
              ((S'.action.F g).obj A).1 ◁ (wf g B).hom ▷ V := by
        rw [MonoidalCategory.tensorHom_def]; monoidal
      _ = _ := by
        rw [h5 g V hV A B]
        calc
          _ = (e g V hV A).hom ▷ B.1 ≫ (α_ ((S.action.F g).obj A).1 V B.1).hom ≫
              (((S.action.F g).obj A).1 ◁ (e g V hV B).hom ≫
                (wf g A).hom ▷ (((S.action.F g).obj B).1 ⊗ V)) ≫
                  ((S'.action.F g).obj A).1 ◁ (wf g B).hom ▷ V := by
            simp only [Category.assoc]
          _ = _ := by rw [whisker_exchange]; monoidal
  · have n : (wf (g * h) A).hom ≫ ((S'.action.γ g h).inv.app A).f =
        ((S.action.γ g h).inv.app A).f ≫ (wf g ((S.action.F h).obj A)).hom ≫
          ((S'.action.F g).map ((w h).hom.app A)).f :=
      congrArg (fun m => m.f) (show (w (g * h)).hom.app A ≫ (S'.action.γ g h).inv.app A =
          (S.action.γ g h).inv.app A ≫ (w g).hom.app ((S.action.F h).obj A) ≫
            (S'.action.F g).map ((w h).hom.app A) by
        rw [← cancel_epi ((S.action.γ g h).hom.app A), Iso.hom_inv_id_app_assoc,
          reassoc_of% actionIso_γ L L' Z hZ hZd g h A, Iso.hom_inv_id_app]
        exact congrArg (_ ≫ ·) (Category.comp_id _))
    have n2 : (wf g ((S.action.F h).obj A)).hom ≫ ((S'.action.F g).map ((w h).hom.app A)).f =
        ((S.action.F g).map ((w h).hom.app A)).f ≫ (wf g ((S'.action.F h).obj A)).hom :=
      congrArg (fun m => m.f) ((w g).hom.naturality ((w h).hom.app A)).symm
    have n3 : V ◁ (wf h A).hom ≫ (e g V hV ((S'.action.F h).obj A)).hom =
        (e g V hV ((S.action.F h).obj A)).hom ≫ ((S.action.F g).map ((w h).hom.app A)).f ▷ V :=
      h2 g V hV _ _ ((w h).hom.app A)
    rw [n2] at n
    simp only [Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
    calc
      _ = ((α_ V W A.1).inv ≫ (e (g * h) (V ⊗ W) (γ.tensor_mem hV hW) A).hom ≫
          ((S.action.γ g h).inv.app A).f ▷ (V ⊗ W) ≫
            (α_ ((S.action.F g).obj ((S.action.F h).obj A)).1 V W).inv) ≫
              (((S.action.F g).map ((w h).hom.app A)).f ≫
                (wf g ((S'.action.F h).obj A)).hom) ▷ V ▷ W := by
        rw [← comp_whiskerRight_assoc, n]; monoidal
      _ = _ := by
        rw [h6 g h V W hV hW A]
        calc
          _ = V ◁ (e h W hW A).hom ≫ (α_ V ((S.action.F h).obj A).1 W).inv ≫
              ((e g V hV ((S.action.F h).obj A)).hom ≫
                ((S.action.F g).map ((w h).hom.app A)).f ▷ V) ▷ W ≫
                  (wf g ((S'.action.F h).obj A)).hom ▷ V ▷ W := by monoidal
          _ = _ := by rw [← n3]; monoidal

end Transfer

end CrossingData

end DefectTQFT.GCentre
