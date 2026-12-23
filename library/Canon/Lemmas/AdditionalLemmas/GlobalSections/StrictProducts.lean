import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.EquivalenceFactors
import Canon.Lemmas.InfinityCat.PrLTensor.MappingObjects
import Canon.Lemmas.FurtherNotions.ObjectFamilies.Tupled

/-!
# Products in simplicial categories

If the maps to an object of a simplicial category are the tuples of maps to given objects, for all
simplices of maps, the object is their product.  When all tuples have one, the product is right
adjoint to the diagonal, also as a functor of coherent nerves.

## Main results

* `AdditionalLemmas.exists_adjunction_diagonal`
* `AdditionalLemmas.exists_rightAdjoint_of_copies`
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet
open CoherentNerve
open FurtherNotions (ObjectTuple)

noncomputable section

namespace AdditionalLemmas

variable {m : ℕ} {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]

variable (m C) in
/-- The tuples of copies of an object. -/
def diagonal : EnrichedFunctor SSet.{u} C (ObjectTuple m C) where
  obj X := ⟨fun _ => X⟩
  map _ _ :=
    { app := fun _ => ↾fun f _ => f
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ _ := rfl

variable {P : ObjectTuple m C → C} {π : ∀ X i, P X ⟶ X.mem i}
  (hP : ∀ X Z d, Function.Bijective fun (f : (sHom Z (P X)).obj d) i =>
    sComp f (constSimplex (π X i) d))

/-- The map to the product with given components. -/
def pairing {X : ObjectTuple m C} {Z : C} {d : SimplexCategoryᵒᵖ}
    (g : ∀ i, (sHom Z (X.mem i)).obj d) : (sHom Z (P X)).obj d :=
  Function.surjInv (hP X Z d).2 g

/-- The components of a pairing. -/
theorem pairing_comp {X : ObjectTuple m C} {Z : C} {d : SimplexCategoryᵒᵖ}
    (g : ∀ i, (sHom Z (X.mem i)).obj d) (i : Fin m) :
    sComp (pairing hP g) (constSimplex (π X i) d) = g i :=
  congrFun (Function.surjInv_eq (hP X Z d).2 g) i

include hP in
/-- Maps to a product are equal if their components are. -/
theorem eq_of_comp {X : ObjectTuple m C} {Z : C} {d : SimplexCategoryᵒᵖ}
    {f g : (sHom Z (P X)).obj d}
    (h : ∀ i, sComp f (constSimplex (π X i) d) = sComp g (constSimplex (π X i) d)) : f = g :=
  (hP X Z d).1 (funext h)

/-- Pairing is simplicial. -/
theorem map_pairing {X : ObjectTuple m C} {Z : C} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (g : ∀ i, (sHom Z (X.mem i)).obj d) :
    (sHom Z (P X)).map θ (pairing hP g) = pairing hP fun i => (sHom Z (X.mem i)).map θ (g i) :=
  eq_of_comp hP fun i => by
    rw [pairing_comp, ← map_constSimplex (π X i) θ, ← sComp_map, pairing_comp]

/-- Pairing is natural. -/
theorem comp_pairing {X : ObjectTuple m C} {W Z : C} {d : SimplexCategoryᵒᵖ}
    (f : (sHom W Z).obj d) (g : ∀ i, (sHom Z (X.mem i)).obj d) :
    sComp f (pairing hP g) = pairing hP fun i => sComp f (g i) :=
  eq_of_comp hP fun i => by rw [sComp_assoc, pairing_comp, pairing_comp]

/-- Products, as a functor of tuples. -/
def productFunctor : EnrichedFunctor SSet.{u} (ObjectTuple m C) C where
  obj := P
  map X Y :=
    { app := fun d => ↾fun f : (ObjectTuple.homSpace X Y).obj d =>
        pairing hP fun i => sComp (constSimplex (π X i) d) (f i)
      naturality := fun d d' θ => ConcreteCategory.hom_ext _ _ fun f =>
        Eq.symm ((map_pairing hP θ _).trans (congrArg (pairing hP) (funext fun i =>
          (sComp_map θ _ _).trans (congrArg (fun x => sComp x _) (map_constSimplex _ θ))))) }
  map_id X := by
    ext d ⟨⟩
    exact eq_of_comp hP fun i => (pairing_comp hP _ i).trans ((sComp_id _).trans (sId_comp _).symm)
  map_comp X Y Z := by
    ext d ⟨f, g⟩
    refine Eq.symm ((comp_pairing hP _ _).trans (congrArg (pairing hP) (funext fun i => ?_)))
    refine (sComp_assoc _ _ _).symm.trans ((congrArg (fun x => sComp x _)
      (pairing_comp hP _ i)).trans (sComp_assoc _ _ _))

instance [∀ X Y : C, KanComplex (sHom X Y)] (X Y : ObjectTuple m C) : KanComplex (sHom X Y) :=
  InfinityCat.kanComplex_piSSet fun i => sHom (X.mem i) (Y.mem i)

/-- The members of a constant simplex. -/
theorem constSimplex_tuple {X Y : ObjectTuple m C} (f : X ⟶ Y) (d : SimplexCategoryᵒᵖ)
    (i : Fin m) : (show (ObjectTuple.homSpace X Y).obj d from constSimplex f d) i =
      constSimplex ((homEquiv' (X.mem i) (Y.mem i)).symm (f i)) d := by
  have h : homEquiv' X Y f = f := (SSet.unitHomEquiv (ObjectTuple.homSpace X Y)).apply_symm_apply f
  unfold constSimplex
  rw [h, Equiv.apply_symm_apply]
  rfl

/-- Maps are equal if they are as vertices. -/
theorem eq_of_constSimplex {D : Type*} [Category.{u} D] [SimplicialCategory D] {X Y : D}
    {f g : X ⟶ Y} (h : constSimplex f (op ⦋0⦌) = constSimplex g (op ⦋0⦌)) : f = g :=
  (homEquiv' X Y).injective (by rwa [constSimplex_zero, constSimplex_zero] at h)

include hP in
/-- **Products are right adjoint to the diagonal.** -/
theorem exists_adjunction_diagonal [∀ X Y : C, KanComplex (sHom X Y)] :
    ∃ G, Nonempty (InfinityCat.Adjunction (C := qcat C) (D := qcat (ObjectTuple m C))
      (ObjectProperty.homMk (mapOfEnriched (diagonal m C))) G) := by
  let η (X : C) : X ⟶ P ⟨fun _ => X⟩ :=
    (homEquiv' _ _).symm (pairing hP (X := ⟨fun _ => X⟩) fun _ => sId X (op ⦋0⦌))
  have hη (X : C) (i) : η X ≫ π ⟨fun _ => X⟩ i = 𝟙 X := (homEquiv' X X).injective (by
    rw [← sComp_homEquiv'_constSimplex, Equiv.apply_symm_apply, pairing_comp, ← constSimplex_id,
      constSimplex_zero])
  have hη' (X : C) (d) (i) : sComp (constSimplex (η X) d) (constSimplex (π ⟨fun _ => X⟩ i) d) =
      sId X d := by
    rw [sComp_constSimplex, hη, constSimplex_id]
  let ε (Y : ObjectTuple m C) : (diagonal m C).obj (P Y) ⟶ Y := fun i =>
    homEquiv' _ _ (π Y i)
  have hε (Y : ObjectTuple m C) (d) (i) : (show (ObjectTuple.homSpace _ Y).obj d from
      constSimplex (ε Y) d) i = constSimplex (π Y i) d :=
    (constSimplex_tuple _ _ _).trans (congrArg (constSimplex · d) (Equiv.symm_apply_apply _ _))
  refine ⟨_, exists_adjunction (diagonal m C) (productFunctor hP) η (fun X Y d x => ?_) ε
    (fun X Y d x => ?_) (fun X => eq_of_constSimplex (funext fun i => ?_)) fun Y =>
      eq_of_constSimplex (eq_of_comp hP fun i => ?_)⟩
  · refine eq_of_comp hP fun i => ?_
    refine (sComp_assoc _ _ _).trans ((congrArg (sComp _) (pairing_comp hP _ i)).trans
      ((sComp_assoc _ _ _).symm.trans ((congrArg (fun y => sComp y _) (hη' X d i)).trans
        ((sId_comp _).trans ?_))))
    exact ((sComp_assoc _ _ _).trans ((congrArg (sComp _) (hη' Y d i)).trans (sComp_id _))).symm
  · refine funext fun i => ?_
    refine (congrArg (fun y => sComp y _) (hε X d i)).trans (.trans ?_
      (congrArg (sComp _) (hε Y d i)).symm)
    exact (pairing_comp hP (fun i => sComp (constSimplex (π X i) d)
      ((show (ObjectTuple.homSpace X Y).obj d from x) i)) i).symm
  · refine (congrArg (fun y : (ObjectTuple.homSpace _ _).obj _ => y i)
      (sComp_constSimplex _ _ _).symm).trans ((congrArg₂ sComp (congrArg
        (fun y : (ObjectTuple.homSpace _ _).obj _ => y i) (map_app_constSimplex _ (η X) _).symm)
          (hε _ _ i)).trans ((hη' X _ i).trans ?_))
    let T : ObjectTuple m C := ⟨fun _ => X⟩
    exact (congrArg (fun y : (ObjectTuple.homSpace T T).obj (op ⦋0⦌) => y i)
      (constSimplex_id T (op ⦋0⦌))).symm
  · refine (congrArg (fun y => sComp y _) ((sComp_constSimplex _ _ _).symm.trans
      (congrArg (sComp _) (map_app_constSimplex _ (ε Y) _).symm))).trans ((sComp_assoc _ _ _).trans
        ((congrArg (sComp _) (pairing_comp hP _ i)).trans ((sComp_assoc _ _ _).symm.trans
          ((congrArg (fun y => sComp y _) (hη' (P Y) _ i)).trans ((sId_comp _).trans
            ((hε Y _ i).trans ?_))))))
    exact (sId_comp _).symm.trans (congrArg (fun y => sComp y _) (constSimplex_id _ _).symm)

/-- The functor to a member of a tuple. -/
def member (i : Fin m) : EnrichedFunctor SSet.{u} (ObjectTuple m C) C where
  obj X := X.mem i
  map X Y :=
    { app := fun d => ↾fun f : (ObjectTuple.homSpace X Y).obj d => f i
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The coherent nerve of tuples is the product of coherent nerves. -/
instance isIso_piLift_member :
    IsIso (Limits.Pi.lift fun i : Fin m => mapOfEnriched (member (C := C) i)) := by
  have hmap (X Y : ObjectTuple m C) (d) (f g : (sHom X Y).obj d)
      (h : ∀ i, ((member i).map X Y).app d f = ((member i).map X Y).app d g) : f = g := funext h
  exact InfinityCat.isIso_pi_lift_of_bijective _ _
    (fun d x y h => comp_jointly_injective (G := member (m := m) (C := C))
      (fun ⟨X⟩ ⟨Y⟩ h => congrArg ObjectTuple.mk (funext h)) hmap h)
    fun d z => exists_comp_eq_family (G := member (m := m) (C := C)) (fun Z => ⟨⟨Z⟩, fun _ => rfl⟩)
      hmap (fun X Y d w => ⟨w, fun _ => rfl⟩) z

include hP in
/-- **The diagonal of a quasicategory with products has a right adjoint.** -/
theorem exists_rightAdjoint_of_copies [∀ X Y : C, KanComplex (sHom X Y)] {M N : QCat.{u + 1}}
    {F : M ⟶ N} {p : Fin m → (N.obj ⟶ M.obj)} (hp : IsIso (Limits.Pi.lift p))
    (hF : ∀ i, F.hom ≫ p i = 𝟙 _) {E : M.obj ⟶ SimplicialNerve C}
    (hE : InfinityCat.IsEquivalence E) : ∃ G, Nonempty (InfinityCat.Adjunction F G) := by
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_diagonal hP
  let T := Limits.Pi.lift fun i : Fin m => mapOfEnriched (member (C := C) i)
  have := M.property
  have := N.property
  have hT := InfinityCat.isEquivalence_piMap (fun _ : Fin m => E) fun _ => hE
  have := hT.1
  have := hT.2.1
  have : Quasicategory (SimplicialNerve (ObjectTuple m C)) := quasicategory_simplicialNerve
  have e : F.hom ≫ Limits.Pi.lift p ≫ Limits.Pi.map (fun _ => E) ≫ inv T =
      E ≫ mapOfEnriched (diagonal m C) := by
    refine (cancel_mono T).1 (Limits.Pi.hom_ext _ _ fun i => ?_)
    have h : mapOfEnriched (diagonal m C) ≫ mapOfEnriched (member i) = 𝟙 _ :=
      (mapOfEnriched_comp _ _).symm.trans mapOfEnriched_id
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [Limits.Pi.lift_π, h, Limits.Pi.map_π, Limits.Pi.lift_π_assoc, reassoc_of% hF,
      Category.comp_id]
  exact InfinityCat.exists_rightAdjoint_of_equivalence F adj (ΦC := ObjectProperty.homMk E)
    (ΦD := ObjectProperty.homMk (Limits.Pi.lift p ≫ Limits.Pi.map (fun _ => E) ≫ inv T)) hE
    ((InfinityCat.isEquivalence_of_isIso _).comp (hT.comp (InfinityCat.isEquivalence_of_isIso _)))
    (e ▸ InfinityCat.areNaturallyEquivalent_refl _)

end AdditionalLemmas
