import Canon.AlgebraicTopology.SimplicialSet.Smooth
import Canon.Geometry.Manifold.StructuredManifold.Site
import Canon.HigherCat.EquivariantWeakEquivalence
import Canon.HigherCat.HomotopyColimit
import Canon.HigherCat.WeakEquivalence.Sanity
import Canon.Lemmas.HigherCat.BorelDerived
import Canon.Lemmas.HigherCat.EmptySource
import Canon.Lemmas.HigherCat.Equivariant
import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.Lemmas.HigherCat.OrbitPresheaf
import Canon.Lemmas.HigherCat.SieveElements

/-!
# Tests of the Borel homotopy colimit

The homotopy colimit maps to every cocone, in particular to the colimit; on a constant diagram it
is the product of the value with the nerve of the index category, and over a nontrivial group it
differs from the colimit. At a terminal object of the index category it is the value, and it
inverts weak equivalences at every object. The Borel homotopy colimit carries a free action and
projects to the homotopy colimit by an equivariant weak equivalence; it is the total derived
functor of the colimit. Over cartesian spaces it is the value on a constant presheaf, it is the
colimit on the cells, it is a point on the representable presheaves and on the sieves of two
subobjects, and for the presheaf of functions with values in the circle it is not the colimit.
-/

namespace HigherCat.BorelHomotopyColimitSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open homotopyColimit
open borelHomotopyColimit

variable {J : Type u} [SmallCategory J]

/-! ### Constant diagrams -/

/-- The comparison from the homotopy colimit of a diagram to its colimit: the map induced by
the colimit cocone. A chain with a simplex of the value at its first object goes to the image
of that simplex in the colimit. -/
noncomputable def toColimit (F : J ⥤ SSet.{u}) : (homotopyColimit J).obj F ⟶ colimit F :=
  (homotopyColimit J).map (colimit.cocone F).ι ≫ toConst (colimit F)

/-- The comparison to the colimit restricts on the value at `j` to the inclusion of the value
into the colimit. -/
theorem ι_toColimit (F : J ⥤ SSet.{u}) (j : J) : ι F j ≫ toColimit F = colimit.ι F j :=
  ι_map_toConst (colimit.cocone F).ι j

/-- The comparison from the homotopy colimit to the colimit is natural in the diagram. -/
theorem map_toColimit {F F' : J ⥤ SSet.{u}} (φ : F ⟶ F') :
    (homotopyColimit J).map φ ≫ toColimit F' = toColimit F ≫ colimMap φ := by
  ext k c
  exact (congrArg (fun f => f.app k ((c : ComposableArrows _ _).obj 0).2)
    (ι_colimMap φ ((c : ComposableArrows _ _).obj 0).1)).symm

/-- The chain of the index category under a simplex of the homotopy colimit. -/
def chain (F : J ⥤ SSet.{u}) : (homotopyColimit J).obj F ⟶ nerve J where
  app k := ↾fun c => (c : ComposableArrows _ _) ⋙ CategoryOfElements.π (F.flip.obj k)
  naturality k k' θ := by
    ext c
    rfl

/-- The chain of elements of a constant functor over a chain of `J`, with a given element. -/
def constChain (S : Type u) {n : ℕ} (d : Fin (n + 1) ⥤ J) (x : S) :
    Fin (n + 1) ⥤ ((Functor.const J).obj S).Elements where
  obj i := ⟨d.obj i, x⟩
  map f := ⟨d.map f, rfl⟩
  map_id i := Subtype.ext (d.map_id i)
  map_comp f g := Subtype.ext (d.map_comp f g)

/-- A chain of elements of a constant functor is determined by its first element and by the
chain of `J` under it. -/
theorem elements_const_ext {S : Type u} {n : ℕ}
    (c c' : Fin (n + 1) ⥤ ((Functor.const J).obj S).Elements)
    (h0 : (c.obj 0).2 = (c'.obj 0).2)
    (hπ : c ⋙ CategoryOfElements.π _ = c' ⋙ CategoryOfElements.π _) : c = c' := by
  have hobj : ∀ i, c.obj i = c'.obj i := fun i => by
    have e₁ : (c.obj 0).2 = (c.obj i).2 := (c.map (homOfLE (Fin.zero_le i))).2
    have e₂ : (c'.obj 0).2 = (c'.obj i).2 := (c'.map (homOfLE (Fin.zero_le i))).2
    exact Sigma.ext (Functor.congr_obj hπ i) (heq_of_eq (e₁.symm.trans (h0.trans e₂)))
  refine CategoryTheory.Functor.ext hobj fun i i' f => ?_
  apply (CategoryOfElements.π ((Functor.const J).obj S)).map_injective
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom hπ f

/-- The comparison of the homotopy colimit of a constant diagram with the product of its value
and the nerve of the index category. -/
def constComparison (K : SSet.{u}) :
    (homotopyColimit J).obj ((Functor.const J).obj K) ⟶ K ⊗ nerve J :=
  lift (toConst K) (chain _)

/-- The homotopy colimit of a constant diagram is the product of its value with the nerve of the
index category. -/
theorem isIso_constComparison (K : SSet.{u}) : IsIso (constComparison (J := J) K) := by
  have : ∀ k, IsIso ((constComparison (J := J) K).app k) := fun k => by
    rw [isIso_iff_bijective]
    constructor
    · intro c c' h
      exact elements_const_ext (S := K.obj k) (n := k.unop.len) c c' (congrArg Prod.fst h)
        (congrArg Prod.snd h)
    · rintro ⟨x, d⟩
      exact ⟨constChain (K.obj k) d x, rfl⟩
  exact NatIso.isIso_of_isIso_app _

/-- When the nerve of the index category is weakly contractible, the homotopy colimit of a
constant diagram is weakly equivalent to its value. -/
theorem isWeakEquivalence_toConst (hJ : IsWeakEquivalence (toUnit (nerve J))) (K : SSet.{u}) :
    IsWeakEquivalence (toConst (J := J) K) := by
  have e : toConst (J := J) K =
      constComparison K ≫ K ◁ toUnit (nerve J) ≫ (ρ_ K).hom := by
    rw [← Category.assoc]
    refine (cancel_mono (ρ_ K).inv).1 ?_
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    ext : 1
    · simp [constComparison]
    · exact toUnit_unique _ _
  rw [e]
  have := isIso_constComparison (J := J) K
  exact (isWeakEquivalence_of_isIso _).comp
    ((isWeakEquivalence_whiskerLeft K hJ).comp (isWeakEquivalence_of_isIso _))

/-! ### Index categories with a terminal or an initial object -/

/-- The constant chain at an object, as a map from the point to the nerve. -/
def nervePoint {C : Type u} [SmallCategory C] (X : C) : 𝟙_ SSet.{u} ⟶ nerve C where
  app k := ↾fun _ => (Functor.const _).obj X
  naturality k k' θ := by
    ext x
    rfl

/-- The nerve of a category with an initial object is weakly contractible. -/
theorem isWeakEquivalence_toUnit_nerve_of_isInitial {C : Type u} [SmallCategory C] {X : C}
    (hX : IsInitial X) : IsWeakEquivalence (toUnit (nerve C)) := by
  refine isWeakEquivalence_of_homotopyInverse _ (nervePoint X) ?_
    (congrArg HomotopyClass.mk (toUnit_unique _ _))
  have e : toUnit (nerve C) ≫ nervePoint X = nerveMap ((Functor.const C).obj X) := by
    ext k c
    rfl
  rw [e, ← nerveMap_id]
  exact homotopyClass_nerveMap_eq
    ({ app := fun c => hX.to c, naturality := fun _ _ _ => hX.hom_ext _ _ } :
      (Functor.const C).obj X ⟶ 𝟭 C)

/-- The nerve of a category with a terminal object is weakly contractible. -/
theorem isWeakEquivalence_toUnit_nerve_of_isTerminal {C : Type u} [SmallCategory C] {X : C}
    (hX : IsTerminal X) : IsWeakEquivalence (toUnit (nerve C)) := by
  refine isWeakEquivalence_of_homotopyInverse _ (nervePoint X) ?_
    (congrArg HomotopyClass.mk (toUnit_unique _ _))
  have e : toUnit (nerve C) ≫ nervePoint X = nerveMap ((Functor.const C).obj X) := by
    ext k c
    rfl
  rw [e, ← nerveMap_id]
  exact (homotopyClass_nerveMap_eq
    ({ app := fun c => hX.from c, naturality := fun _ _ _ => hX.hom_ext _ _ } :
      𝟭 C ⟶ (Functor.const C).obj X)).symm

/-- The map from the simplicial set without simplices to the point. -/
def emptyToPoint : (Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{1} ⟶ 𝟙_ SSet.{0} where
  app _ := ↾fun x => x.elim
  naturality _ _ _ := by
    ext x
    exact x.elim

/-- The value at an initial object is not the homotopy colimit: for the diagram `∅ ⟶ pt` on
the ordered set `{0 < 1}`, the value at the initial object `0` has no vertex, the homotopy
colimit has one, and the inclusion of the value at `0` is no weak homotopy equivalence, while
that of the value at the terminal object `1` is one. -/
theorem not_isWeakEquivalence_ι_initial :
    ¬ IsWeakEquivalence (ι (ComposableArrows.mk₁ emptyToPoint) (0 : Fin 2)) ∧
      IsWeakEquivalence (ι (ComposableArrows.mk₁ emptyToPoint) (1 : Fin 2)) := by
  refine ⟨?_, isWeakEquivalence_ι_of_isTerminal
    (IsTerminal.ofUniqueHom (fun i => homOfLE (Fin.le_last i)) fun _ _ => Subsingleton.elim _ _)⟩
  have : IsEmpty (((ComposableArrows.mk₁ emptyToPoint).obj (0 : Fin 2)) _⦋0⦌) :=
    inferInstanceAs (IsEmpty PEmpty.{1})
  exact not_isWeakEquivalence_of_isEmpty _
    ((ι (ComposableArrows.mk₁ emptyToPoint) (1 : Fin 2)).app (op ⦋0⦌) PUnit.unit)

/-! ### Diagrams of sets -/

/-- The simplicial operators act trivially on the simplices of a diagram of constant simplicial
sets. -/
theorem flip_map_const (P : J ⥤ Type u) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') :
    (P ⋙ Functor.const SimplexCategoryᵒᵖ).flip.map θ = 𝟙 P :=
  rfl

/-- The homotopy colimit of a diagram of sets, regarded as constant simplicial sets, maps to the
nerve of the category of elements of the diagram, by the identity on chains. -/
def toNerveElements (P : J ⥤ Type u) :
    (homotopyColimit J).obj (P ⋙ Functor.const SimplexCategoryᵒᵖ) ⟶ nerve P.Elements where
  app k := ↾fun c => (c : ComposableArrows P.Elements k.unop.len)
  naturality k k' θ := by
    ext c
    rfl

/-- The nerve of the category of elements of a diagram of sets maps to the homotopy colimit of
the diagram of constant simplicial sets, by the identity on chains. -/
def ofNerveElements (P : J ⥤ Type u) :
    nerve P.Elements ⟶ (homotopyColimit J).obj (P ⋙ Functor.const SimplexCategoryᵒᵖ) where
  app k := ↾fun c => (c : ComposableArrows P.Elements k.unop.len)
  naturality k k' θ := by
    ext c
    rfl

/-- The homotopy colimit of a diagram of sets, regarded as constant simplicial sets, is the
nerve of its category of elements. -/
theorem toNerveElements_ofNerveElements (P : J ⥤ Type u) :
    toNerveElements P ≫ ofNerveElements P = 𝟙 _ ∧ ofNerveElements P ≫ toNerveElements P = 𝟙 _ :=
  ⟨rfl, rfl⟩

/-- The homotopy colimit of a representable presheaf of sets is weakly contractible. -/
theorem isWeakEquivalence_toUnit_homotopyColimit_yoneda {C : Type u} [SmallCategory C] (X : C) :
    IsWeakEquivalence (toUnit ((homotopyColimit Cᵒᵖ).obj
      (yoneda.obj X ⋙ Functor.const SimplexCategoryᵒᵖ))) := by
  have e : toUnit ((homotopyColimit Cᵒᵖ).obj (yoneda.obj X ⋙ Functor.const SimplexCategoryᵒᵖ)) =
      toNerveElements (yoneda.obj X) ≫ toUnit (nerve (yoneda.obj X).Elements) :=
    toUnit_unique _ _
  rw [e]
  have : IsIso (toNerveElements (yoneda.obj X)) :=
    ⟨⟨ofNerveElements _, toNerveElements_ofNerveElements _⟩⟩
  exact (isWeakEquivalence_of_isIso _).comp
    (isWeakEquivalence_toUnit_nerve_of_isInitial (Functor.Elements.isInitial X))

/-! ### The homotopy colimit is not the colimit -/

/-- Over a nontrivial group, regarded as a category with one object, the homotopy colimit of the
constant diagram at the point is not weakly contractible: it is the nerve of the group. The
colimit of this diagram is the point. -/
theorem not_isWeakEquivalence_toUnit_homotopyColimit_singleObj (H : Type) [Group H]
    [Nontrivial H] :
    ¬ IsWeakEquivalence (toUnit ((homotopyColimit (SingleObj H)).obj
      ((Functor.const (SingleObj H)).obj (𝟙_ SSet.{0})))) := by
  intro h
  have h₁ : IsWeakEquivalence (toUnit (nerve (SingleObj H))) := by
    have := isIso_constComparison (J := SingleObj H) (𝟙_ SSet.{0})
    have e : toUnit ((homotopyColimit (SingleObj H)).obj
        ((Functor.const (SingleObj H)).obj (𝟙_ SSet.{0}))) =
        constComparison (𝟙_ SSet.{0}) ≫ (λ_ (nerve (SingleObj H))).hom ≫
          toUnit (nerve (SingleObj H)) := toUnit_unique _ _
    rw [e] at h
    exact (isWeakEquivalence_of_isIso (λ_ (nerve (SingleObj H))).hom).of_comp_left
      ((isWeakEquivalence_of_isIso (constComparison (𝟙_ SSet.{0}))).of_comp_left h)
  have h₂ : IsWeakEquivalence (toUnit (nerve (SingleObj PUnit.{1}))) :=
    isWeakEquivalence_toUnit_nerve_of_isTerminal
      (X := SingleObj.star PUnit.{1})
      (IsTerminal.ofUniqueHom (fun _ => (PUnit.unit : PUnit.{1}))
        (fun _ _ => Subsingleton.elim (α := PUnit.{1}) _ _))
  have e : toUnit (nerve (SingleObj H)) =
      nerveMap (SingleObj.mapHom H PUnit.{1} 1) ≫ toUnit (nerve (SingleObj PUnit.{1})) :=
    toUnit_unique _ _
  rw [e] at h₁
  have h₃ := (isWeakEquivalence_nerveMap_mapHom_iff (1 : H →* PUnit.{1})).1
    (h₂.of_comp_right h₁)
  obtain ⟨a, b, hab⟩ := exists_pair_ne H
  exact hab (h₃.1 rfl)

/-! ### Morphisms of the index category give edges -/

/-- A morphism `f : j ⟶ j'` of the index category and a vertex `s` of the value at `j` give an
edge of the homotopy colimit from the vertex `s` at `j` to its image under `f` at `j'`. -/
theorem exists_edge_homotopyColimit {J : Type} [SmallCategory J] (F : J ⥤ SSet.{0}) {j j' : J}
    (f : j ⟶ j') (s : (F.obj j) _⦋0⦌) :
    ∃ e : ((homotopyColimit J).obj F) _⦋1⦌,
      (((homotopyColimit J).obj F).δ 1 e :
          ComposableArrows (F.flip.obj (op ⦋0⦌)).Elements 0).obj 0 = ⟨j, s⟩ ∧
        (((homotopyColimit J).obj F).δ 0 e :
          ComposableArrows (F.flip.obj (op ⦋0⦌)).Elements 0).obj 0 =
            ⟨j', (F.map f).app (op ⦋0⦌) s⟩ := by
  refine ⟨ComposableArrows.mk₁ (X₀ := (⟨j, (F.obj j).σ 0 s⟩ : (F.flip.obj (op ⦋1⦌)).Elements))
    (X₁ := ⟨j', (F.obj j').σ 0 ((F.map f).app (op ⦋0⦌) s)⟩) ⟨f, ?_⟩, ?_, ?_⟩
  · exact NatTrans.naturality_apply (F.map f) (SimplexCategory.σ 0).op s
  · refine Sigma.ext rfl (heq_of_eq ?_)
    change (F.obj j).δ 1 ((F.obj j).σ 0 s) = s
    exact ConcreteCategory.congr_hom
      (SimplicialObject.δ_comp_σ_succ (F.obj j) (n := 0) (i := 0)) s
  · refine Sigma.ext rfl (heq_of_eq ?_)
    change (F.obj j').δ 0 ((F.obj j').σ 0 ((F.map f).app (op ⦋0⦌) s)) = (F.map f).app (op ⦋0⦌) s
    exact ConcreteCategory.congr_hom
      (SimplicialObject.δ_comp_σ_self (F.obj j') (n := 0) (i := 0)) _

/-! ### Homotopies of diagrams -/

/-! ### The action on the Borel homotopy colimit -/

section Borel

variable (G : SSet.{u}) [GrpObj G]

/-- The action on the Borel homotopy colimit is free: a simplex of the group that fixes a
simplex is the unit simplex. -/
theorem borelHomotopyColimit_free (F : J ⥤ Mod SSet.{u} G) {k : SimplexCategoryᵒᵖ}
    (g : G.obj k) (x : ((borelHomotopyColimit J G).obj F).X.obj k)
    (h : smulApp G ((borelHomotopyColimit J G).obj F).X g x = x) : g = oneApp G k :=
  universalSpace_free G g
    (x : ((homotopyColimit J).obj (F ⋙ Mod.forget G)).obj k ×
      (homotopyFixedPoints.universalSpace G).obj k).2 (congrArg Prod.snd h)

/-- The map from the Borel homotopy colimit of a constant diagram to its value. -/
def borelToConst (K : Mod SSet.{u} G) :
    ((borelHomotopyColimit J G).obj ((Functor.const J).obj K)).X ⟶ K.X :=
  fst _ _ ≫ toConst (J := J) K.X

/-- The map from the Borel homotopy colimit of a constant diagram to its value commutes with
the actions. -/
theorem isModHom_borelToConst (K : Mod SSet.{u} G) : IsModHom G (borelToConst (J := J) G K) :=
  (isModHom_iff_smulApp G _ _ _).2 fun _ _ _ => rfl

/-- When the nerve of the index category is weakly contractible, the Borel homotopy colimit of a
constant diagram is weakly equivalent to its value. -/
theorem isWeakEquivalence_borelToConst (hJ : IsWeakEquivalence (toUnit (nerve J)))
    (K : Mod SSet.{u} G) : IsWeakEquivalence (borelToConst (J := J) G K) := by
  have e : fst ((homotopyColimit J).obj ((Functor.const J).obj K ⋙ Mod.forget G))
      (homotopyFixedPoints.universalSpace G) =
      _ ◁ toUnit (homotopyFixedPoints.universalSpace G) ≫ (ρ_ _).hom := by
    refine (cancel_mono (ρ_ _).inv).1 ?_
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    ext : 1
    · simp
    · exact toUnit_unique _ _
  unfold borelToConst
  rw [e]
  exact ((isWeakEquivalence_whiskerLeft _ (isWeakEquivalence_toUnit_universalSpace G)).comp
    (isWeakEquivalence_of_isIso _)).comp (isWeakEquivalence_toConst hJ K.X)

/-- The homotopy colimit of a diagram of simplicial sets with an action of `G`, as a simplicial
set with an action: a simplex of `G` acts on the simplices of the values of the diagram and
leaves the chains of the index category unchanged. -/
def homotopyColimitMod (F : J ⥤ Mod SSet.{u} G) : Mod SSet.{u} G :=
  { X := (homotopyColimit J).obj (F ⋙ Mod.forget G)
    mod := homotopyColimit.modObj G F }

/-- The projection from the Borel homotopy colimit of a diagram to its homotopy colimit, which
forgets the simplices of the universal space, as a map of simplicial sets with an action. -/
def borelToHomotopyColimit (F : J ⥤ Mod SSet.{u} G) :
    (borelHomotopyColimit J G).obj F ⟶ homotopyColimitMod G F :=
  Mod.Hom.mk' (M := (borelHomotopyColimit J G).obj F) (N := homotopyColimitMod G F) (fst _ _)
    ((isModHom_iff_smulApp G _ _ _).2 fun _ _ _ => rfl).smul_hom

/-- The factor of the universal space does not change the homotopy type: the equivariant
projection from the Borel homotopy colimit to the homotopy colimit is a weak equivalence. -/
theorem isWeakEquivalence_borelToHomotopyColimit (F : J ⥤ Mod SSet.{u} G) :
    IsWeakEquivalence (borelToHomotopyColimit G F).hom :=
  isWeakEquivalence_fst_universalSpace G _

/-- The projection from the Borel homotopy colimit to the homotopy colimit is natural in the
diagram. -/
theorem map_borelToHomotopyColimit {F F' : J ⥤ Mod SSet.{u} G} (φ : F ⟶ F') :
    ((borelHomotopyColimit J G).map φ).hom ≫ (borelToHomotopyColimit G F').hom =
      (borelToHomotopyColimit G F).hom ≫
        (homotopyColimit J).map (Functor.whiskerRight φ (Mod.forget G)) :=
  rfl

/-- The Borel homotopy colimit takes a map of diagrams of simplicial sets with an action that is
a weak homotopy equivalence at every object to a weak homotopy equivalence. -/
theorem isWeakEquivalence_borel_map_of_objectwise {F F' : J ⥤ Mod SSet.{u} G} (φ : F ⟶ F')
    (h : ∀ j, IsWeakEquivalence (φ.app j).hom) :
    IsWeakEquivalence ((borelHomotopyColimit J G).map φ).hom := by
  refine (isWeakEquivalence_borelToHomotopyColimit G F').of_comp_right ?_
  rw [map_borelToHomotopyColimit]
  exact (isWeakEquivalence_borelToHomotopyColimit G F).comp
    (isWeakEquivalence_homotopyColimit_map _ h)

/-- The map from the Borel homotopy colimit of a constant diagram to its value is natural. -/
theorem map_const_borelToConst {K K' : Mod SSet.{u} G} (f : K ⟶ K') :
    ((borelHomotopyColimit J G).map ((Functor.const J).map f)).hom ≫ borelToConst G K' =
      borelToConst (J := J) G K ≫ f.hom :=
  rfl

/-- The Borel homotopy colimit takes a weak equivalence between constant diagrams to a weak
equivalence, when the nerve of the index category is weakly contractible. -/
theorem isWeakEquivalence_map_const (hJ : IsWeakEquivalence (toUnit (nerve J)))
    {K K' : Mod SSet.{u} G} (f : K ⟶ K') (hf : IsWeakEquivalence f.hom) :
    IsWeakEquivalence ((borelHomotopyColimit J G).map ((Functor.const J).map f)).hom := by
  refine (isWeakEquivalence_borelToConst G hJ K').of_comp_right ?_
  rw [map_const_borelToConst]
  exact (isWeakEquivalence_borelToConst G hJ K).comp hf

/-- A simplicial set with the trivial action of `G`. -/
def trivialMod (X : SSet.{u}) : Mod SSet.{u} G :=
  { X := X
    mod :=
      { smul := snd G X
        one_smul := by
          ext k x
          rfl
        mul_smul := by
          ext k x
          rfl } }

/-- The functor that gives a simplicial set the trivial action of `G`. -/
def trivialModFunctor : SSet.{u} ⥤ Mod SSet.{u} G where
  obj X := trivialMod G X
  map f := Mod.Hom.mk' (M := trivialMod G _) (N := trivialMod G _) f (by
    ext k x
    rfl)

/-- The Borel homotopy colimit of a representable presheaf of sets, with the trivial action, is
weakly contractible. -/
theorem isWeakEquivalence_toUnit_borelHomotopyColimit_yoneda {C : Type u} [SmallCategory C]
    (X : C) :
    IsWeakEquivalence (toUnit ((borelHomotopyColimit Cᵒᵖ G).obj
      (yoneda.obj X ⋙ Functor.const SimplexCategoryᵒᵖ ⋙ trivialModFunctor G)).X) := by
  have e : toUnit ((borelHomotopyColimit Cᵒᵖ G).obj
      (yoneda.obj X ⋙ Functor.const SimplexCategoryᵒᵖ ⋙ trivialModFunctor G)).X =
      fst ((homotopyColimit Cᵒᵖ).obj (yoneda.obj X ⋙ Functor.const SimplexCategoryᵒᵖ))
        (homotopyFixedPoints.universalSpace G) ≫ toUnit _ := toUnit_unique _ _
  rw [e]
  exact (isWeakEquivalence_fst_universalSpace G _).comp
    (isWeakEquivalence_toUnit_homotopyColimit_yoneda X)

end Borel

/-! ### The Borel homotopy colimit on cartesian spaces -/

section Cart

open CartesianSpace

/-- The simplicial group of `GL(d, ℝ)`. -/
abbrev singGL (d : ℕ) : SSet.{0} :=
  ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin d) ℝ)

/-- The cartesian space `ℝ⁰` is a terminal object of the category of cartesian spaces. -/
noncomputable def isTerminalPoint : IsTerminal (ExtendedSimplex.cartesianSpace 0) :=
  IsTerminal.ofUniqueHom (fun _ => ⟨fun _ => ⟨0, trivial⟩, contMDiff_const⟩)
    (fun _ _ => ContMDiffMap.ext fun _ => Subtype.ext (Subsingleton.elim _ _))

/-- The nerve of the opposite of the category of cartesian spaces is weakly contractible. -/
theorem isWeakEquivalence_toUnit_nerve_cartesianSpace_op :
    IsWeakEquivalence (toUnit (nerve CartesianSpaceᵒᵖ)) :=
  isWeakEquivalence_toUnit_nerve_of_isInitial (initialOpOfTerminal isTerminalPoint)

/-- The action of the general linear group on the Borel homotopy colimit of a presheaf is free: a
simplex of the group that fixes a simplex of the shape is the unit simplex. -/
theorem borel_free (d : ℕ)
    (F : CartesianSpaceᵒᵖ ⥤ Mod SSet.{0}
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin d) ℝ)))
    {k : SimplexCategoryᵒᵖ}
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.GeneralLinearGroup (Fin d) ℝ)).obj k)
    (x : ((borelHomotopyColimit CartesianSpaceᵒᵖ (singGL d)).obj F).X.obj k)
    (h : smulApp (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.GeneralLinearGroup (Fin d) ℝ)) ((borelHomotopyColimit CartesianSpaceᵒᵖ
          (singGL d)).obj F).X g x = x) :
    g = oneApp (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.GeneralLinearGroup (Fin d) ℝ)) k :=
  borelHomotopyColimit_free (singGL d) F g x h

/-- The group acts on the Borel homotopy colimit of a constant presheaf through its action on the
value: a simplex `g` of the group moves a chain of cartesian spaces with a simplex `s` of the
value to the same chain with the simplex `g • s`. -/
theorem borel_const_smul (d : ℕ)
    (K : Mod SSet.{0}
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin d) ℝ)))
    {k : SimplexCategoryᵒᵖ}
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.GeneralLinearGroup (Fin d) ℝ)).obj k)
    (c : ((homotopyColimit CartesianSpaceᵒᵖ).obj
      ((Functor.const CartesianSpaceᵒᵖ).obj K ⋙ Mod.forget _)).obj k)
    (e : (homotopyFixedPoints.universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.GeneralLinearGroup (Fin d) ℝ))).obj k) :
    (((smulApp (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.GeneralLinearGroup (Fin d) ℝ))
        ((borelHomotopyColimit CartesianSpaceᵒᵖ
            (singGL d)).obj ((Functor.const CartesianSpaceᵒᵖ).obj K)).X g (c, e) :
          ((homotopyColimit CartesianSpaceᵒᵖ).obj
            ((Functor.const CartesianSpaceᵒᵖ).obj K ⋙ Mod.forget _)).obj k ×
          (homotopyFixedPoints.universalSpace _).obj k).1 :
        ComposableArrows _ _).obj 0).2 =
      smulApp (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.GeneralLinearGroup (Fin d) ℝ)) K.X g ((c : ComposableArrows _ _).obj 0).2 :=
  rfl

/-- The point with the trivial action of the general linear group, the shape of the constant
presheaf at the point, does not carry a free action when `d = 1`: the matrix `-1` fixes the
point. The action on the Borel homotopy colimit is free, so the Borel homotopy colimit of this
presheaf is not its shape. -/
theorem exists_ne_oneApp_smulApp_trivialMod :
    ∃ g : (singGL 1).obj (op ⦋0⦌), g ≠ oneApp (singGL 1) (op ⦋0⦌) ∧
      ∀ x : (trivialMod (singGL 1) (𝟙_ SSet.{0})).X.obj (op ⦋0⦌),
        smulApp (singGL 1) (trivialMod (singGL 1) (𝟙_ SSet.{0})).X g x = x := by
  refine ⟨ContinuousMap.const _ (-1), fun h => ?_, fun x => rfl⟩
  have h₁ : (-1 : Matrix.GeneralLinearGroup (Fin 1) ℝ) = 1 :=
    DFunLike.congr_fun (F := C(HigherBord.ExtSimplex 0, Matrix.GeneralLinearGroup (Fin 1) ℝ)) h
      (HigherBord.ExtSimplex.vertex 0)
  have h₂ := congrArg
    (fun u : Matrix.GeneralLinearGroup (Fin 1) ℝ => (u : Matrix (Fin 1) (Fin 1) ℝ) 0 0) h₁
  norm_num at h₂

/-- The Borel homotopy colimit of a constant presheaf is its value: the map to the value commutes
with the actions of the general linear group and is a weak equivalence. -/
theorem borel_const (d : ℕ) (K : Mod SSet.{0} (singGL d)) :
    IsModHom (singGL d) (borelToConst (J := CartesianSpaceᵒᵖ) (singGL d) K) ∧
      IsWeakEquivalence (borelToConst (J := CartesianSpaceᵒᵖ) (singGL d) K) :=
  ⟨isModHom_borelToConst (singGL d) K,
    isWeakEquivalence_borelToConst (singGL d) isWeakEquivalence_toUnit_nerve_cartesianSpace_op K⟩

/-- The Borel homotopy colimit of the constant presheaf at the general linear group, acting on
itself by left multiplication, is weakly equivalent to the group. -/
theorem borel_const_regular (d : ℕ) :
    IsWeakEquivalence (borelToConst (J := CartesianSpaceᵒᵖ) (singGL d) (Mod.regular (singGL d))) :=
  (borel_const d _).2

/-- The Borel homotopy colimit takes weak equivalences between constant presheaves to weak
equivalences. -/
theorem borel_map_const (d : ℕ) {K K' : Mod SSet.{0} (singGL d)} (f : K ⟶ K')
    (hf : IsWeakEquivalence f.hom) :
    IsWeakEquivalence ((borelHomotopyColimit CartesianSpaceᵒᵖ
        (singGL d)).map ((Functor.const CartesianSpaceᵒᵖ).map f)).hom :=
  isWeakEquivalence_map_const (singGL d) isWeakEquivalence_toUnit_nerve_cartesianSpace_op f hf

/-- The Borel homotopy colimit of a cartesian space, the presheaf of smooth maps to it with the
trivial action, is weakly contractible. -/
theorem borel_yoneda (d : ℕ) (U : CartesianSpace) :
    IsWeakEquivalence (toUnit ((borelHomotopyColimit CartesianSpaceᵒᵖ (singGL d)).obj
      (yoneda.obj U ⋙ Functor.const SimplexCategoryᵒᵖ ⋙ trivialModFunctor (singGL d))).X) :=
  isWeakEquivalence_toUnit_borelHomotopyColimit_yoneda (singGL d) U

/-- The projection from the Borel homotopy colimit of a presheaf to the homotopy colimit of the
presheaf over the opposite of the category of cartesian spaces, with the action of the general
linear group on the values: a chain of cartesian spaces with a simplex of the value and a family
of simplices of the group goes to the chain with the simplex of the value. It is a map of
simplicial sets with an action. -/
noncomputable def toHomotopyColimit (d : ℕ) (F : CartesianSpaceᵒᵖ ⥤ Mod SSet.{0} (singGL d)) :
    (borelHomotopyColimit CartesianSpaceᵒᵖ (singGL d)).obj F ⟶ homotopyColimitMod (singGL d) F :=
  borelToHomotopyColimit (singGL d) F

/-- The universal space in the Borel homotopy colimit is harmless: the Borel homotopy colimit of a
presheaf is weakly equivalent, by an equivariant map, to the homotopy colimit of the presheaf
with its action. -/
theorem isWeakEquivalence_toHomotopyColimit (d : ℕ)
    (F : CartesianSpaceᵒᵖ ⥤ Mod SSet.{0} (singGL d)) :
    IsWeakEquivalence (toHomotopyColimit d F).hom :=
  isWeakEquivalence_borelToHomotopyColimit (singGL d) F

/-- The projection from the Borel homotopy colimit to the homotopy colimit is natural in the
presheaf. -/
theorem map_toHomotopyColimit (d : ℕ) {F F' : CartesianSpaceᵒᵖ ⥤ Mod SSet.{0} (singGL d)}
    (φ : F ⟶ F') :
    ((borelHomotopyColimit CartesianSpaceᵒᵖ (singGL d)).map φ).hom ≫ (toHomotopyColimit d F').hom =
      (toHomotopyColimit d F).hom ≫
        (homotopyColimit CartesianSpaceᵒᵖ).map (Functor.whiskerRight φ (Mod.forget _)) :=
  rfl

/-- The Borel homotopy colimit is the shape of a resolution: it is weakly equivalent to the
    colimit of
the bar resolution of the presheaf, which is weakly equivalent to the presheaf at every cartesian
space by the augmentation. -/
theorem exists_isWeakEquivalence_borel_colimit_resolution (d : ℕ)
    (F : CartesianSpaceᵒᵖ ⥤ Mod SSet.{0} (singGL d)) :
    ∃ f : ((borelHomotopyColimit CartesianSpaceᵒᵖ (singGL d)).obj F).X ⟶
        colimit (resolution (F ⋙ Mod.forget (singGL d))),
      IsWeakEquivalence f ∧
        ∀ U, IsWeakEquivalence (augmentation (F ⋙ Mod.forget (singGL d)) U) :=
  ⟨fst _ _ ≫ ((isColimitResolution (F ⋙ Mod.forget (singGL d))).coconePointUniqueUpToIso
      (colimit.isColimit _)).hom,
    (isWeakEquivalence_fst_universalSpace (singGL d) _).comp
      (@isWeakEquivalence_of_isIso _ _ _ (Iso.isIso_hom _)),
    isWeakEquivalence_augmentation _⟩

/-- The comparison from the Borel homotopy colimit of a presheaf to its shape, the colimit over the
opposite of the category of cartesian spaces of the underlying presheaf of simplicial sets: the
natural map from the derived functor to the functor. -/
noncomputable def toShape (d : ℕ) (F : CartesianSpaceᵒᵖ ⥤ Mod SSet.{0} (singGL d)) :
    ((borelHomotopyColimit CartesianSpaceᵒᵖ (singGL d)).obj F).X ⟶ colimit (F ⋙ Mod.forget
        (singGL d)) :=
  fst _ _ ≫ toColimit (F ⋙ Mod.forget (singGL d))

/-- The comparison from the Borel homotopy colimit to the shape is natural in the presheaf. -/
theorem map_toShape (d : ℕ) {F F' : CartesianSpaceᵒᵖ ⥤ Mod SSet.{0} (singGL d)} (φ : F ⟶ F') :
    ((borelHomotopyColimit CartesianSpaceᵒᵖ (singGL d)).map φ).hom ≫ toShape d F' =
      toShape d F ≫ colimMap (Functor.whiskerRight φ (Mod.forget (singGL d))) := by
  change (_ ▷ _) ≫ fst _ _ ≫ toColimit (F' ⋙ Mod.forget (singGL d)) = _
  rw [whiskerRight_fst_assoc, map_toColimit]
  rfl

/-- A smooth map `f : V → U` of cartesian spaces and a vertex `s` of the value of a presheaf
`F` at `U` give an edge of the Borel homotopy colimit of `F` that starts over the vertex `s` at `U`
and ends over its pullback along `f` at `V`: the Borel homotopy colimit glues the values of the
presheaf along the smooth maps. -/
theorem exists_edge_borel (d : ℕ)
    (F : CartesianSpaceᵒᵖ ⥤ Mod SSet.{0}
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin d) ℝ)))
    {U V : CartesianSpace} (f : V ⟶ U) (s : (F.obj (op U)).X _⦋0⦌) :
    ∃ e : ((borelHomotopyColimit CartesianSpaceᵒᵖ (singGL d)).obj F).X _⦋1⦌,
      (((((borelHomotopyColimit CartesianSpaceᵒᵖ (singGL d)).obj F).X.δ 1 e :
            ((homotopyColimit CartesianSpaceᵒᵖ).obj (F ⋙ Mod.forget _)) _⦋0⦌ ×
              (homotopyFixedPoints.universalSpace _) _⦋0⦌).1 :
          ComposableArrows ((F ⋙ Mod.forget _).flip.obj (op ⦋0⦌)).Elements 0).obj 0 =
            ⟨op U, s⟩) ∧
        (((((borelHomotopyColimit CartesianSpaceᵒᵖ (singGL d)).obj F).X.δ 0 e :
            ((homotopyColimit CartesianSpaceᵒᵖ).obj (F ⋙ Mod.forget _)) _⦋0⦌ ×
              (homotopyFixedPoints.universalSpace _) _⦋0⦌).1 :
          ComposableArrows ((F ⋙ Mod.forget _).flip.obj (op ⦋0⦌)).Elements 0).obj 0 =
            ⟨op V, (F.map f.op).hom.app (op ⦋0⦌) s⟩) := by
  obtain ⟨e, h₁, h₂⟩ := exists_edge_homotopyColimit (F ⋙ Mod.forget _) f.op s
  exact ⟨(e, fun _ => oneApp _ _), h₁, h₂⟩

/-- The map from the Borel homotopy colimit of a constant presheaf to its value, as a map of
simplicial sets with an action of the general linear group: a chain of cartesian spaces with a
simplex of the value and a family of simplices of the group goes to the simplex of the value. -/
noncomputable def shapeToConst (d : ℕ) (K : Mod SSet.{0} (singGL d)) :
    (borelHomotopyColimit CartesianSpaceᵒᵖ
        (singGL d)).obj ((Functor.const CartesianSpaceᵒᵖ).obj K) ⟶ K :=
  Mod.Hom.mk' (borelToConst (J := CartesianSpaceᵒᵖ) (singGL d) K)
    (isModHom_borelToConst (singGL d) K).smul_hom

/-- The Borel homotopy colimit of a constant presheaf is its value: the equivariant map to the
value is a weak equivalence. -/
theorem isWeakEquivalence_shapeToConst (d : ℕ) (K : Mod SSet.{0} (singGL d)) :
    IsWeakEquivalence (shapeToConst d K).hom :=
  (borel_const d K).2

/-- The map from the Borel homotopy colimit of a constant presheaf to its value is natural in the
value. -/
theorem map_const_shapeToConst (d : ℕ) {K K' : Mod SSet.{0} (singGL d)} (f : K ⟶ K') :
    (borelHomotopyColimit CartesianSpaceᵒᵖ
        (singGL d)).map ((Functor.const CartesianSpaceᵒᵖ).map f) ≫ shapeToConst d K' =
      shapeToConst d K ≫ f :=
  Mod.hom_ext _ _ rfl

/-- The Borel homotopy colimit of a constant presheaf is weakly equivalent to its value, by a map
that commutes with the actions of the general linear group. -/
theorem exists_isWeakEquivalence_borel_const (d : ℕ)
    (K : Mod SSet.{0}
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin d) ℝ))) :
    ∃ f : (borelHomotopyColimit CartesianSpaceᵒᵖ
        (singGL d)).obj ((Functor.const CartesianSpaceᵒᵖ).obj K) ⟶ K,
      IsWeakEquivalence f.hom :=
  ⟨shapeToConst d K, isWeakEquivalence_shapeToConst d K⟩

/-- The Borel homotopy colimit is not the shape: the shape of the constant presheaf at the point is
the point with the trivial action of `GL(1, ℝ)`, and the Borel homotopy colimit of this presheaf
is not isomorphic to it as a simplicial set with an action, since the matrix `-1` fixes the
point and moves every vertex of the Borel homotopy colimit. -/
theorem isEmpty_iso_borel_const_point :
    IsEmpty ((borelHomotopyColimit CartesianSpaceᵒᵖ (singGL 1)).obj
        ((Functor.const CartesianSpaceᵒᵖ).obj (trivialMod (singGL 1) (𝟙_ SSet.{0}))) ≅
      trivialMod (singGL 1) (𝟙_ SSet.{0})) := by
  refine ⟨fun i => ?_⟩
  obtain ⟨g, hg, -⟩ := exists_ne_oneApp_smulApp_trivialMod
  let x := i.inv.hom.app (op ⦋0⦌) PUnit.unit
  refine hg (borel_free 1 _ g x ?_)
  have h₁ : ∀ y, i.inv.hom.app (op ⦋0⦌) (i.hom.hom.app (op ⦋0⦌) y) = y := fun y =>
    congrArg (fun φ : (borelHomotopyColimit CartesianSpaceᵒᵖ (singGL 1)).obj
        ((Functor.const CartesianSpaceᵒᵖ).obj (trivialMod (singGL 1) (𝟙_ SSet.{0}))) ⟶ _ =>
      φ.hom.app (op ⦋0⦌) y) i.hom_inv_id
  rw [← h₁ (smulApp _ _ g x), ← h₁ x]
  exact congrArg (i.inv.hom.app (op ⦋0⦌))
    ((isModHom_iff_smulApp (singGL 1) _ _ i.hom.hom).1 inferInstance (op ⦋0⦌) g x)

/-! ### Sieves generated by two subobjects -/

/-- The Borel homotopy colimit of a presheaf of sets with the trivial action is weakly contractible
when the nerve of the category of elements of the presheaf is. -/
theorem isWeakEquivalence_toUnit_borel_of_nerve_elements (d : ℕ)
    (P : CartesianSpaceᵒᵖ ⥤ Type) (hP : IsWeakEquivalence (toUnit (nerve P.Elements))) :
    IsWeakEquivalence (toUnit ((borelHomotopyColimit CartesianSpaceᵒᵖ (singGL d)).obj
      (P ⋙ Functor.const SimplexCategoryᵒᵖ ⋙ trivialModFunctor (singGL d))).X) := by
  have e : toUnit ((borelHomotopyColimit CartesianSpaceᵒᵖ (singGL d)).obj
      (P ⋙ Functor.const SimplexCategoryᵒᵖ ⋙ trivialModFunctor (singGL d))).X =
      fst ((homotopyColimit CartesianSpaceᵒᵖ).obj (P ⋙ Functor.const SimplexCategoryᵒᵖ))
        (homotopyFixedPoints.universalSpace (singGL d)) ≫ toNerveElements P ≫ toUnit _ :=
    toUnit_unique _ _
  rw [e]
  have : IsIso (toNerveElements P) := ⟨⟨ofNerveElements _, toNerveElements_ofNerveElements _⟩⟩
  exact (isWeakEquivalence_fst_universalSpace (singGL d) _).comp
    ((isWeakEquivalence_of_isIso (toNerveElements P)).comp hP)

/-- The Borel homotopy colimit inverts the inclusion of the sieve generated by two
subobjects of a cartesian space whose intersection is a cartesian space. Let `i₀ : U₀ ⟶ X` and
`i₁ : U₁ ⟶ X` be monomorphisms of cartesian spaces with a pullback `U₀₁` among the cartesian
spaces. The inclusion of the sieve generated by `i₀` and `i₁` into the presheaf represented by
`X`, with the trivial actions, is a bijection at a cartesian space `V` only when every smooth
map from `V` to `X` factors through `U₀` or through `U₁`; its Borel homotopy colimit is a weak
equivalence. Two members of a good open cover that cover `X` are such subobjects, and the sieve
is then a covering sieve. -/
theorem borel_map_sieve (d : ℕ) {X U₀ U₁ U₀₁ : CartesianSpace} {i₀ : U₀ ⟶ X}
    {i₁ : U₁ ⟶ X} {j₀ : U₀₁ ⟶ U₀} {j₁ : U₀₁ ⟶ U₁} [Mono i₀] [Mono i₁]
    (h : IsPullback j₀ j₁ i₀ i₁) :
    IsWeakEquivalence ((borelHomotopyColimit CartesianSpaceᵒᵖ (singGL d)).map (Functor.whiskerRight
      (Sieve.generate (Presieve.singleton i₀ ⊔ Presieve.singleton i₁)).functorInclusion
      (Functor.const SimplexCategoryᵒᵖ ⋙ trivialModFunctor (singGL d)))).hom := by
  refine (borel_yoneda d X).of_comp_right ?_
  rw [toUnit_unique (_ ≫ toUnit _) (toUnit _)]
  refine isWeakEquivalence_toUnit_borel_of_nerve_elements d _
    (isWeakEquivalence_toUnit_nerve_elements_sieve h _ fun V f => ⟨?_, ?_⟩)
  · rintro ⟨Y, g, k, hk | hk, rfl⟩
    · cases hk
      exact Or.inl ⟨g, rfl⟩
    · cases hk
      exact Or.inr ⟨g, rfl⟩
  · rintro (⟨g, rfl⟩ | ⟨g, rfl⟩)
    · exact ⟨_, g, i₀, Or.inl Presieve.singleton.mk, rfl⟩
    · exact ⟨_, g, i₁, Or.inr Presieve.singleton.mk, rfl⟩

/-! ### The shape of the circle -/

section Circle

open scoped Manifold ContDiff

/-- The translation of the real line `ℝ¹` by an integer, a smooth map of cartesian spaces. -/
noncomputable def translation (n : ℤ) :
    ExtendedSimplex.cartesianSpace 1 ⟶ ExtendedSimplex.cartesianSpace 1 :=
  ⟨fun x => ⟨x.1 + EuclideanSpace.single 0 (n : ℝ), trivial⟩, by
    have h : ContDiff ℝ ∞
        (fun s : EuclideanSpace ℝ (Fin 1) => s + EuclideanSpace.single 0 (n : ℝ)) :=
      contDiff_id.add contDiff_const
    have hmk : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun x => ⟨x, trivial⟩ :
        EuclideanSpace ℝ (Fin 1) → (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)))) :=
      fun x => (ContMDiffAt.subtypeVal_comp_iff (I := 𝓡 1) (I' := 𝓡 1) ⊤ _ x).1 contMDiffAt_id
    exact hmk.comp (h.contMDiff.comp contMDiff_subtype_val)⟩

/-- The translation by `n` adds `n` to the coordinate of a point of the real line. -/
theorem translation_apply (n : ℤ) (x : (ExtendedSimplex.cartesianSpace 1).carrier) :
    (translation n x).1 = x.1 + EuclideanSpace.single 0 (n : ℝ) :=
  rfl

/-- The translation by `0` is the identity. -/
theorem translation_zero : translation 0 = 𝟙 _ :=
  ContMDiffMap.ext fun x => Subtype.ext (by
    rw [translation_apply]
    ext i
    simp
    rfl)

/-- The translation by a sum is the composite of the translations. -/
theorem translation_add (m n : ℤ) : translation (m + n) = translation m ≫ translation n :=
  ContMDiffMap.ext fun x => Subtype.ext (by
    change (translation (m + n) x).1 = (translation n (translation m x)).1
    rw [translation_apply, translation_apply, translation_apply]
    ext i
    simp only [PiLp.add_apply, PiLp.single_apply, Int.cast_add, add_assoc]
    split <;> simp)

/-- The integers act freely on the smooth maps from a cartesian space to the real line: a
translation that fixes a map is the translation by `0`. -/
theorem translation_free {U : CartesianSpace} (f : U ⟶ ExtendedSimplex.cartesianSpace 1) (n : ℤ)
    (h : f ≫ translation n = f) : n = 0 := by
  obtain ⟨e⟩ := U.diffeomorphic
  have h₁ := congrArg (fun g : U ⟶ ExtendedSimplex.cartesianSpace 1 => (g (e.symm 0)).1 0) h
  change (translation n (f (e.symm 0))).1 0 = (f (e.symm 0)).1 0 at h₁
  rw [translation_apply] at h₁
  simpa using h₁

/-- Two smooth maps from a cartesian space to the real line are identified when they differ by
the translation by an integer. -/
noncomputable def translationSetoid (U : CartesianSpace) :
    Setoid (U ⟶ ExtendedSimplex.cartesianSpace 1) where
  r f g := ∃ n : ℤ, g = f ≫ translation n
  iseqv :=
    ⟨fun f => ⟨0, by rw [translation_zero, Category.comp_id]⟩,
      fun ⟨n, h⟩ => ⟨-n, by
        rw [h, Category.assoc, ← translation_add, add_neg_cancel, translation_zero,
          Category.comp_id]⟩,
      fun ⟨m, h⟩ ⟨n, h'⟩ => ⟨m + n, by rw [h', h, Category.assoc, ← translation_add]⟩⟩

/-- The presheaf of smooth functions with values in the circle `ℝ / ℤ` on the cartesian spaces:
its value at `U` is the set of the smooth maps from `U` to the real line, two of them being
identified when they differ by an integer constant, and a smooth map `V ⟶ U` acts by
composition. -/
noncomputable def circle : CartesianSpaceᵒᵖ ⥤ Type where
  obj U := Quotient (translationSetoid U.unop)
  map φ := ↾Quotient.map' (s₁ := translationSetoid _) (s₂ := translationSetoid _)
    (fun f => φ.unop ≫ f) (by
      rintro f g ⟨n, rfl⟩
      exact ⟨n, (Category.assoc _ _ _).symm⟩)
  map_id U := by
    ext a
    induction a using Quotient.inductionOn'
    rfl
  map_comp φ ψ := by
    ext a
    induction a using Quotient.inductionOn'
    rfl

/-- The quotient map from the presheaf represented by the real line to the presheaf of smooth
functions with values in the circle. -/
noncomputable def toCircle : yoneda.obj (ExtendedSimplex.cartesianSpace 1) ⟶ circle where
  app U := ↾fun f => Quotient.mk'' f
  naturality U V φ := by
    ext f
    rfl

/-- The Borel homotopy colimit of the circle is not the shape of the circle, even up to weak
equivalence. For the presheaf of smooth functions with values in the circle `ℝ / ℤ`, with the
trivial action of the general linear group, the Borel homotopy colimit is not weakly contractible,
while the shape, the colimit over the opposite of the category of cartesian spaces, is the
point. -/
theorem borel_circle (d : ℕ) :
    ¬ IsWeakEquivalence (toUnit ((borelHomotopyColimit CartesianSpaceᵒᵖ (singGL d)).obj
        (circle ⋙ Functor.const SimplexCategoryᵒᵖ ⋙ trivialModFunctor (singGL d))).X) ∧
      IsWeakEquivalence (toUnit (colimit
        ((circle ⋙ Functor.const SimplexCategoryᵒᵖ ⋙ trivialModFunctor (singGL d)) ⋙
          Mod.forget (singGL d)))) := by
  have hq : ∀ U, Function.Surjective (toCircle.app U) := fun U a =>
    Quotient.inductionOn' a fun f => ⟨f, rfl⟩
  refine ⟨fun h => ?_, isWeakEquivalence_toUnit_colimit_of_surjective toCircle hq⟩
  have e : toUnit ((borelHomotopyColimit CartesianSpaceᵒᵖ (singGL d)).obj
      (circle ⋙ Functor.const SimplexCategoryᵒᵖ ⋙ trivialModFunctor (singGL d))).X =
      fst ((homotopyColimit CartesianSpaceᵒᵖ).obj (circle ⋙ Functor.const SimplexCategoryᵒᵖ))
        (homotopyFixedPoints.universalSpace (singGL d)) ≫ toNerveElements circle ≫ toUnit _ :=
    toUnit_unique _ _
  rw [e] at h
  have : IsIso (toNerveElements circle) :=
    ⟨⟨ofNerveElements _, toNerveElements_ofNerveElements _⟩⟩
  refine not_isWeakEquivalence_toUnit_nerve_elements_of_free toCircle translation hq
    translation_zero translation_add (fun U f g => ?_) (fun U f n => translation_free f n)
    ((isWeakEquivalence_of_isIso (toNerveElements circle)).of_comp_left
      ((isWeakEquivalence_fst_universalSpace (singGL d) _).of_comp_left h))
  exact Quotient.eq''

/-- The comparison from the Borel homotopy colimit to the shape is not a weak equivalence for the
presheaf of smooth functions with values in the circle. -/
theorem not_isWeakEquivalence_toShape_circle (d : ℕ) :
    ¬ IsWeakEquivalence (toShape d
      (circle ⋙ Functor.const SimplexCategoryᵒᵖ ⋙ trivialModFunctor (singGL d))) := fun h =>
  (borel_circle d).1
    ((toUnit_unique _ _ : toShape d _ ≫ toUnit _ = toUnit _) ▸ h.comp (borel_circle d).2)

end Circle

end Cart

/-! ### Products with a simplicial set, and the cells -/

section Cells

/-- The homotopy colimit of the product of a diagram with a simplicial set compares with the
product of the homotopy colimit with this simplicial set. -/
def prodComparison (F : J ⥤ SSet.{u}) (K : SSet.{u}) :
    (homotopyColimit J).obj (F ⋙ tensorRight K) ⟶ (homotopyColimit J).obj F ⊗ K :=
  lift ((homotopyColimit J).map { app := fun j => fst (F.obj j) K })
    ((homotopyColimit J).map (X := F ⋙ tensorRight K) (Y := (Functor.const J).obj K)
      { app := fun j => snd (F.obj j) K } ≫ toConst K)

/-- The homotopy colimit commutes with the product with a simplicial set. -/
theorem isIso_prodComparison (F : J ⥤ SSet.{u}) (K : SSet.{u}) :
    IsIso (prodComparison F K) := by
  have : ∀ k, IsIso ((prodComparison F K).app k) := fun k => by
    rw [isIso_iff_bijective]
    constructor
    · intro c c' h
      let c₁ : Fin (k.unop.len + 1) ⥤ ((F ⋙ tensorRight K).flip.obj k).Elements := c
      let c₂ : Fin (k.unop.len + 1) ⥤ ((F ⋙ tensorRight K).flip.obj k).Elements := c'
      let p : ((F ⋙ tensorRight K).flip.obj k).Elements ⥤ (F.flip.obj k).Elements :=
        NatTrans.mapElements { app := fun j => ↾fun x => x.1 }
      have h₁ : c₁ ⋙ p = c₂ ⋙ p := congrArg Prod.fst h
      have h₂ : (c₁.obj 0).2.2 = (c₂.obj 0).2.2 := congrArg Prod.snd h
      have hobj : ∀ i, c₁.obj i = c₂.obj i := fun i => by
        have e₁ : (c₁.obj 0).2.2 = (c₁.obj i).2.2 :=
          congrArg Prod.snd (c₁.map (homOfLE (Fin.zero_le i))).2
        have e₂ : (c₂.obj 0).2.2 = (c₂.obj i).2.2 :=
          congrArg Prod.snd (c₂.map (homOfLE (Fin.zero_le i))).2
        have hi := Functor.congr_obj h₁ i
        rcases hc₁ : c₁.obj i with ⟨j, x⟩
        rcases hc₂ : c₂.obj i with ⟨j', x'⟩
        simp only [Functor.comp_obj, hc₁, hc₂] at hi
        obtain ⟨rfl, hx⟩ := Sigma.mk.inj_iff.1 hi
        rw [hc₁] at e₁
        rw [hc₂] at e₂
        exact Sigma.ext rfl (heq_of_eq (Prod.ext (eq_of_heq hx)
          (e₁.symm.trans (h₂.trans e₂))))
      have e : c₁ = c₂ := CategoryTheory.Functor.ext hobj fun i i' f => by
        apply (CategoryOfElements.π _).map_injective
        rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
        exact Functor.congr_hom (congrArg (· ⋙ CategoryOfElements.π _) h₁) f
      exact e
    · rintro ⟨d, x⟩
      let d₁ : Fin (k.unop.len + 1) ⥤ (F.flip.obj k).Elements := d
      exact ⟨({ obj := fun i => ⟨(d₁.obj i).1, (d₁.obj i).2, x⟩
                map := fun f => ⟨(d₁.map f).1, Prod.ext (d₁.map f).2 rfl⟩
                map_id := fun i => Subtype.ext (congrArg Subtype.val (d₁.map_id i) :)
                map_comp := fun f g => Subtype.ext (congrArg Subtype.val (d₁.map_comp f g) :) } :
        Fin (k.unop.len + 1) ⥤ ((F ⋙ tensorRight K).flip.obj k).Elements), rfl⟩
  exact NatIso.isIso_of_isIso_app _

/-- The projection from the product of a simplicial set with the homotopy colimit of a
representable presheaf to the simplicial set is a weak equivalence. -/
theorem isWeakEquivalence_whiskerRight_yoneda {C : Type u} [SmallCategory C] (U : C)
    (K : SSet.{u}) :
    IsWeakEquivalence (toUnit ((homotopyColimit Cᵒᵖ).obj
      (yoneda.obj U ⋙ Functor.const SimplexCategoryᵒᵖ)) ▷ K) := by
  rw [← tensorHom_id]
  exact isWeakEquivalence_tensorHom (isWeakEquivalence_toUnit_homotopyColimit_yoneda U)
    (isWeakEquivalence_of_isIso _)

variable (G : SSet.{u}) [GrpObj G]

/-- The cell at an object `U` with a simplicial set `K` with an action: the product of the
presheaf represented by `U` with the constant presheaf at `K`, the group acting on `K`. These
presheaves, with `K` free, build the cofibrant presheaves. -/
def cell {C : Type u} [SmallCategory C] (U : C) (K : Mod SSet.{u} G) : Cᵒᵖ ⥤ Mod SSet.{u} G where
  obj V :=
    { X := (trivialMod G ((Functor.const SimplexCategoryᵒᵖ).obj (V.unop ⟶ U))).X ⊗ K.X
      mod := tensorModObj G _ _ }
  map {V W} f :=
    letI : ModObj G ((trivialMod G ((Functor.const SimplexCategoryᵒᵖ).obj (V.unop ⟶ U))).X ⊗
        K.X) := tensorModObj G _ _
    letI : ModObj G ((trivialMod G ((Functor.const SimplexCategoryᵒᵖ).obj (W.unop ⟶ U))).X ⊗
        K.X) := tensorModObj G _ _
    Mod.Hom.mk' (((yoneda.obj U ⋙ Functor.const SimplexCategoryᵒᵖ).map f) ▷ K.X)
      (((isModHom_iff_smulApp G _ _ _).2 fun _ _ _ => rfl).smul_hom)
  map_id V := Mod.hom_ext _ _ (by
    change (yoneda.obj U ⋙ Functor.const SimplexCategoryᵒᵖ).map (𝟙 V) ▷ K.X = 𝟙 _
    rw [CategoryTheory.Functor.map_id, id_whiskerRight])
  map_comp f g := Mod.hom_ext _ _ (by
    change (yoneda.obj U ⋙ Functor.const SimplexCategoryᵒᵖ).map (f ≫ g) ▷ K.X =
      ((yoneda.obj U ⋙ Functor.const SimplexCategoryᵒᵖ).map f ▷ K.X) ≫
        ((yoneda.obj U ⋙ Functor.const SimplexCategoryᵒᵖ).map g ▷ K.X)
    rw [CategoryTheory.Functor.map_comp, comp_whiskerRight])

/-- The map from the Borel homotopy colimit of a cell to its simplicial set, the map to the
colimit of the cell. -/
def cellToValue {C : Type u} [SmallCategory C] (U : C) (K : Mod SSet.{u} G) :
    ((borelHomotopyColimit Cᵒᵖ G).obj (cell G U K)).X ⟶ K.X :=
  fst _ _ ≫ (homotopyColimit Cᵒᵖ).map
    (X := cell G U K ⋙ Mod.forget G) (Y := (Functor.const Cᵒᵖ).obj K.X)
    { app := fun _ => snd _ _ } ≫ toConst K.X

/-- On a cell the Borel homotopy colimit is the colimit: the equivariant map to the simplicial
set of the cell is a weak equivalence. -/
theorem cellToValue_spec {C : Type u} [SmallCategory C] (U : C) (K : Mod SSet.{u} G) :
    IsModHom G (cellToValue G U K) ∧ IsWeakEquivalence (cellToValue G U K) := by
  refine ⟨(isModHom_iff_smulApp G _ _ _).2 fun _ _ _ => rfl, ?_⟩
  let P : Cᵒᵖ ⥤ SSet.{u} := yoneda.obj U ⋙ Functor.const SimplexCategoryᵒᵖ
  have e : cellToValue G U K =
      fst _ _ ≫ prodComparison P K.X ≫ toUnit _ ▷ K.X ≫ (λ_ K.X).hom := by
    refine congrArg (fst _ _ ≫ ·) ?_
    ext k c
    rfl
  rw [e]
  have := isIso_prodComparison P K.X
  exact (isWeakEquivalence_fst_universalSpace G _).comp ((isWeakEquivalence_of_isIso _).comp
    ((isWeakEquivalence_whiskerRight_yoneda U K.X).comp
      (isWeakEquivalence_of_isIso _)))

/-- The map of cells induced by a map of simplicial sets with an action. -/
def cellMap {C : Type u} [SmallCategory C] (U : C) {K K' : Mod SSet.{u} G} (f : K ⟶ K') :
    cell G U K ⟶ cell G U K' where
  app V :=
    letI : ModObj G ((trivialMod G ((Functor.const SimplexCategoryᵒᵖ).obj (V.unop ⟶ U))).X ⊗
        K.X) := tensorModObj G _ _
    letI : ModObj G ((trivialMod G ((Functor.const SimplexCategoryᵒᵖ).obj (V.unop ⟶ U))).X ⊗
        K'.X) := tensorModObj G _ _
    Mod.Hom.mk' (_ ◁ f.hom) (((isModHom_iff_smulApp G _ _ _).2 (by
      intro k g p
      refine Prod.ext ?_ ?_
      · rfl
      · exact (isModHom_iff_smulApp G _ _ f.hom).1 inferInstance k g
          (p : (trivialMod G ((Functor.const SimplexCategoryᵒᵖ).obj (V.unop ⟶ U))).X.obj k ×
            K.X.obj k).2)).smul_hom)
  naturality V W g := Mod.hom_ext _ _ (whisker_exchange _ _).symm

/-- The Borel homotopy colimit takes the map of cells induced by a weak equivalence to a weak
equivalence. -/
theorem isWeakEquivalence_map_cellMap {C : Type u} [SmallCategory C] (U : C)
    {K K' : Mod SSet.{u} G} (f : K ⟶ K') (hf : IsWeakEquivalence f.hom) :
    IsWeakEquivalence ((borelHomotopyColimit Cᵒᵖ G).map (cellMap G U f)).hom := by
  refine (cellToValue_spec G U K').2.of_comp_right ?_
  have e : ((borelHomotopyColimit Cᵒᵖ G).map (cellMap G U f)).hom ≫ cellToValue G U K' =
      cellToValue G U K ≫ f.hom := by
    ext k c
    rfl
  rw [e]
  exact (cellToValue_spec G U K).2.comp hf

/-- The simplicial set of a cell is the colimit of the cell, by the projection. -/
theorem isIso_cellDesc {C : Type u} [SmallCategory C] (U : C) (K : Mod SSet.{u} G) :
    IsIso (colimit.desc (cell G U K ⋙ Mod.forget G)
      { pt := K.X, ι := { app := fun _ => snd _ _ } }) := by
  let s : K.X ⟶ (cell G U K ⋙ Mod.forget G).obj (op U) :=
    lift { app := fun k => ↾fun _ => 𝟙 U } (𝟙 K.X)
  refine ⟨⟨s ≫ colimit.ι (cell G U K ⋙ Mod.forget G) (op U), ?_, ?_⟩⟩
  · refine colimit.hom_ext fun V => ?_
    ext k ⟨g, x⟩
    have w := congrArg (fun α => α.app k ((𝟙 U, x) :
      ((Functor.const SimplexCategoryᵒᵖ).obj (U ⟶ U)).obj k × K.X.obj k))
        (colimit.w (cell G U K ⋙ Mod.forget G) (Quiver.Hom.op (g : V.unop ⟶ U)))
    have e : ((cell G U K ⋙ Mod.forget G).map (Quiver.Hom.op (g : V.unop ⟶ U))).app k
        ((𝟙 U, x) : ((Functor.const SimplexCategoryᵒᵖ).obj (U ⟶ U)).obj k × K.X.obj k) =
          ((g, x) : ((Functor.const SimplexCategoryᵒᵖ).obj (V.unop ⟶ U)).obj k × K.X.obj k) :=
      Prod.ext (Category.comp_id _) rfl
    have e₁ : colimit.ι (cell G U K ⋙ Mod.forget G) V ≫
        colimit.desc (cell G U K ⋙ Mod.forget G) { pt := K.X, ι := { app := fun _ => snd _ _ } } =
          snd _ _ := colimit.ι_desc _ _
    rw [← Category.assoc, e₁, Category.comp_id]
    exact w.symm.trans (congrArg ((colimit.ι (cell G U K ⋙ Mod.forget G) V).app k) e)
  · rw [Category.assoc, colimit.ι_desc]
    rfl

/-- On a cell the comparison from the Borel homotopy colimit to the colimit is a weak
equivalence. -/
theorem isWeakEquivalence_toColimit_cell {C : Type u} [SmallCategory C] (U : C)
    (K : Mod SSet.{u} G) :
    IsWeakEquivalence (fst ((homotopyColimit Cᵒᵖ).obj (cell G U K ⋙ Mod.forget G))
      (homotopyFixedPoints.universalSpace G) ≫ toColimit (cell G U K ⋙ Mod.forget G)) := by
  have := isIso_cellDesc G U K
  have e : (fst ((homotopyColimit Cᵒᵖ).obj (cell G U K ⋙ Mod.forget G))
      (homotopyFixedPoints.universalSpace G) ≫ toColimit (cell G U K ⋙ Mod.forget G)) ≫
        colimit.desc (cell G U K ⋙ Mod.forget G)
          { pt := K.X, ι := { app := fun _ => snd _ _ } } = cellToValue G U K := by
    ext k c
    let c₁ : Fin (k.unop.len + 1) ⥤ ((cell G U K ⋙ Mod.forget G).flip.obj k).Elements := c.1
    let s : Cocone (cell G U K ⋙ Mod.forget G) := { pt := K.X, ι := { app := fun _ => snd _ _ } }
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (colimit.ι_desc s (c₁.obj 0).1) k) (c₁.obj 0).2
  refine IsWeakEquivalence.of_comp_right (@isWeakEquivalence_of_isIso _ _ _ this) ?_
  rw [e]
  exact (cellToValue_spec G U K).2

/-- The Borel homotopy colimit takes the map of cells induced by a weak equivalence to a weak
equivalence. -/
theorem borel_map_cellMap (d : ℕ) (U : CartesianSpace) {K K' : Mod SSet.{0} (singGL d)}
    (f : K ⟶ K') (hf : IsWeakEquivalence f.hom) :
    IsWeakEquivalence
      ((borelHomotopyColimit CartesianSpaceᵒᵖ (singGL d)).map (cellMap (singGL d) U f)).hom :=
  isWeakEquivalence_map_cellMap (singGL d) U f hf

/-- The Borel homotopy colimit takes every map of presheaves that is a weak equivalence at every
cartesian space to a weak equivalence, so it descends to the homotopy categories. -/
theorem borel_map_of_objectwise (d : ℕ)
    {F F' : CartesianSpaceᵒᵖ ⥤ Mod SSet.{0} (singGL d)} (φ : F ⟶ F')
    (h : ∀ U, IsWeakEquivalence (φ.app U).hom) :
    IsWeakEquivalence ((borelHomotopyColimit CartesianSpaceᵒᵖ (singGL d)).map φ).hom :=
  isWeakEquivalence_borel_map_of_objectwise (singGL d) φ h

/-- On a cell the Borel homotopy colimit is the shape: for a cartesian space `U` and a simplicial
    set
`K` with an action of the general linear group, the comparison from the Borel homotopy colimit of
    the
product of the presheaf of smooth maps to `U` with `K` to its shape is a weak equivalence. -/
theorem borel_toShape_cell (d : ℕ) (U : CartesianSpace) (K : Mod SSet.{0} (singGL d)) :
    IsWeakEquivalence (toShape d (cell (singGL d) U K)) :=
  isWeakEquivalence_toColimit_cell (singGL d) U K

/-- The Borel homotopy colimit of a cell is the simplicial set of the cell, by an equivariant weak
equivalence. -/
theorem borel_cell (d : ℕ) (U : CartesianSpace) (K : Mod SSet.{0} (singGL d)) :
    ∃ p : ((borelHomotopyColimit CartesianSpaceᵒᵖ (singGL d)).obj (cell (singGL d) U K)).X ⟶ K.X,
      IsModHom (singGL d) p ∧ IsWeakEquivalence p :=
  ⟨cellToValue (singGL d) U K, cellToValue_spec (singGL d) U K⟩

end Cells

/-! ### The derived functor of the colimit -/

/-- The Borel homotopy colimit is the total left derived functor of the colimit at the maps that
are weak equivalences at every object. -/
theorem exists_isLeftDerivedFunctor_objectwise (G : SSet.{u}) [GrpObj G] :
    (Functor.const J : Mod SSet.{u} G ⥤ _).IsRightAdjoint ∧
    ∀ {B : (J ⥤ Mod SSet.{u} G) ⥤ Mod SSet.{u} G}, (B ⊣ Functor.const J) →
    let W : MorphismProperty (J ⥤ Mod SSet.{u} G) :=
      fun _ _ φ => ∀ j, IsEquivariantWeakEquivalence (φ.app j)
    let V : MorphismProperty (Mod SSet.{u} G) := fun _ _ f => IsEquivariantWeakEquivalence f
    ∃ (LB : W.Localization ⥤ V.Localization)
      (e : W.Q ⋙ LB ≅ borelHomotopyColimit J G ⋙ V.Q) (τ : borelHomotopyColimit J G ⟶ B),
        LB.IsLeftDerivedFunctor
          (e.hom ≫ Functor.whiskerRight τ V.Q : W.Q ⋙ LB ⟶ B ⋙ V.Q) W :=
  ⟨isRightAdjoint_const G, fun adj => borelHomotopyColimit.exists_isLeftDerivedFunctor G
    (fun _ _ _ h => h) (fun _ _ φ h => isWeakEquivalence_borel_map_of_objectwise G φ h) adj⟩

end HigherCat.BorelHomotopyColimitSanity
