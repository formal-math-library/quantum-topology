import Canon.Lemmas.ComplementaryLemmas.Quasicategory.MorphismClasses
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.SpacesProduct
import Canon.Lemmas.ComplementaryLemmas.Spectral.KoszulSign
import Canon.Lemmas.ComplementaryLemmas.StrictDiagrams.Corepresented

/-!
# More maps of spectra than of modules over the integers

The discrete group `ℤ` and the space `K(ℤ/2, 2)` are abelian group objects of the ∞-category of
spaces, that is, connective `ℤ`-modules. Up to homotopy there is one map of `ℤ`-modules from `ℤ` to
`K(ℤ/2, 2)`, because `ℤ` is free. There is a second map of the underlying spectra (the second
Steenrod square), given by the Koszul sign rule. So the forgetful functor is not full.

## Main definitions

* `ComplementaryLemmas.KoszulSign.shiftedTwo`: the abelian group object `K(ℤ/2, 2)`.

## Main results

* `ComplementaryLemmas.KoszulSign.preservesFiniteProducts_shiftedTwo`: it is an abelian group object.
* `ComplementaryLemmas.KoszulSign.not_isFullAt_forgetful`: the forgetful functor is not full.
-/

universe u

open CategoryTheory Limits MonoidalClosed MonoidalCategory Simplicial Opposite SSet InfinityCat
open ComplementaryLemmas.StrictDiagrams ComplementaryLemmas.MorphismClasses ComplementaryLemmas.LatticeFunctors
open DerivedGeometry (discreteKanComplex)

noncomputable section

namespace ComplementaryLemmas.KoszulSign

/-- The abelian group object `K(ℤ/2, 2)`: its value at a lattice `L` is `K(Hom(L, ℤ/2), 2)`. -/
abbrev shiftedTwo : AbLattice.{u}ᵒᵖ ⥤ InfinityCat.Kan.{u} :=
  modTwoDual ⋙ twoCocycleGroup ⋙ kanOfGroup

/-- The functor to spaces of a functor to Kan complexes. -/
abbrev toSpaces {J : Type (u + 1)} [Category.{u} J] (F : J ⥤ InfinityCat.Kan.{u}) :
    nerve J ⟶ infinityCategoryOfSpaces.{u} :=
  nerveMap F ≫ CoherentNerve.ofNerve InfinityCat.Kan.{u}

/-- `K(ℤ/2, 2)` is an abelian group object of spaces. -/
theorem preservesFiniteProducts_shiftedTwo :
    SSet.PreservesFiniteProducts (toSpaces shiftedTwo.{u}) := by
  have : Limits.PreservesFiniteProducts (shiftedTwo.{u} ⋙ ObjectProperty.ι _) := by
    refine ⟨fun n => preservesLimitsOfShape_of_evaluation _ _ fun k => ?_⟩
    let A : AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} := twoCocycleGroup ⋙ (evaluation _ _).obj k
    have : A.Additive := ⟨rfl⟩
    exact (inferInstance : PreservesLimitsOfShape (Discrete (Fin n))
      (modTwoDual ⋙ A ⋙ forget AddCommGrpCat.{u}))
  exact preservesFiniteProducts_nerveMap_kanToSpaces shiftedTwo

/-- The space `K(A, 2)` has one vertex. -/
theorem subsingleton_shiftedTwo (L : AbLattice.{u}ᵒᵖ) :
    Subsingleton ((shiftedTwo.{u}.obj L).obj.obj (op ⦋0⦌)) :=
  ⟨fun ω ω' => Subtype.ext (funext fun ρ =>
    (ω.2.1 ρ (.inl (Subsingleton.elim (α := Fin 1) _ _))).trans
      (ω'.2.1 ρ (.inl (Subsingleton.elim (α := Fin 1) _ _))).symm)⟩

/-- The free groups of finite rank, a small category. -/
abbrev SmallLattice : Type u :=
  InducedCategory AbLattice.{u}ᵒᵖ fun n : ULift.{u} ℕ => power.{u} n.down

/-- The small category among all lattices. -/
abbrev smallLattices : SmallLattice.{u} ⥤ AbLattice.{u}ᵒᵖ :=
  inducedFunctor _

/-- Finite pointed sets, in the small category of lattices. -/
def toSmallLattices : AsSmall.{u} FinBasedSet.Skel ⥤ SmallLattice.{u} where
  obj a := ⟨(ULift.down a : ℕ)⟩
  map f := InducedCategory.homMk (pointedLattice.map f)

/-- Finite pointed sets in one universe and in the next. -/
def indexShift : index (AsSmall.{u} FinBasedSet.Skel) ⟶
    (nerve (AsSmall.{u + 1} FinBasedSet.Skel) : SSet.{u + 1}) where
  app d := ↾fun x => (x.down : ComposableArrows (AsSmall.{u} FinBasedSet.Skel) d.unop.len) ⋙
    AsSmall.down ⋙ AsSmall.up
  naturality _ _ _ := rfl

/-- The change of universe is an isomorphism. -/
theorem isIso_indexShift : IsIso indexShift.{u} := by
  refine ⟨⟨{
    app d := ↾fun x => ⟨(x : ComposableArrows (AsSmall.{u + 1} FinBasedSet.Skel) d.unop.len) ⋙
      AsSmall.down ⋙ AsSmall.up⟩
    naturality _ _ _ := rfl }, ?_, ?_⟩⟩
  · ext d x
    exact congrArg ULift.up (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl)
  · ext d x
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- Restriction along an isomorphism is an isomorphism. -/
theorem isIso_pre_app {A B : SSet.{u}} (f : A ⟶ B) [IsIso f] (C : SSet.{u}) :
    IsIso ((pre f).app C) := by
  refine ⟨(pre (inv f)).app C, ?_, ?_⟩
  · rw [← NatTrans.comp_app, ← pre_map, IsIso.inv_hom_id, pre_id]
    rfl
  · rw [← NatTrans.comp_app, ← pre_map, IsIso.hom_inv_id, pre_id]
    rfl

variable {P : AbLattice.{u}ᵒᵖ ⥤ Type u} (i : P ≅ integers)

include i

/-- The Koszul sign is a class of maps of commutative monoids from the integers to `K(ℤ/2, 2)` that
is not zero. -/
theorem not_subsingleton_hom :
    ¬ Subsingleton (hoObj (vertex (pointedLattice ⋙ P ⋙ discreteKanComplex.{u})) ⟶
      hoObj (vertex (pointedLattice ⋙ shiftedTwo))) := by
  intro h
  let c : TwistedCocycle (pointedLattice.{u} ⋙ modTwoDual) (pointedLattice ⋙ P) :=
    koszulCocycle.comap (Functor.whiskerLeft pointedLattice (i.hom ≫ reduction))
  obtain ⟨b, hb⟩ := exists_cochain_of_areHomotopic
    ((subsingleton_hom_iff (discreteDiagram (pointedLattice ⋙ P))
      (twoCocycleDiagram (pointedLattice ⋙ modTwoDual))).1 h c.toMap
        (0 : TwistedCocycle (pointedLattice.{u} ⋙ modTwoDual) (pointedLattice ⋙ P)).toMap)
  refine not_exists_cochain (fun x f => b (i.inv.app _ x) f) fun {j k l} x f g => ?_
  have e₁ : i.hom.app (pointedLattice.obj j) (i.inv.app _ x) = x :=
    i.inv_hom_id_app_apply _ x
  have e₂ : P.map (pointedLattice.map f) (i.inv.app _ x) =
      i.inv.app _ (integers.map (pointedLattice.map f) x) :=
    (NatTrans.naturality_apply i.inv _ x).symm
  refine (zero_add _).symm.trans ((hb (i.inv.app _ x) f g).trans ?_)
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg (fun y => koszulCocycle.val (reduction.app _ y) f g) e₁)
      (congrArg (fun y => b y g) e₂)) rfl

/-- There is only one class of maps of abelian groups from the integers to `K(ℤ/2, 2)`. -/
theorem subsingleton_hom_smallLattices :
    Subsingleton (hoObj (vertex (smallLattices ⋙ P ⋙ discreteKanComplex.{u})) ⟶
      hoObj (vertex (smallLattices ⋙ shiftedTwo))) := by
  let a : SmallLattice.{u} := ⟨1⟩
  let y : (smallLattices ⋙ P).obj a := i.inv.app _ (𝟙 (power.{u} 1).unop)
  have : Subsingleton (((smallLattices ⋙ shiftedTwo).obj a).obj.obj (op ⦋0⦌)) :=
    subsingleton_shiftedTwo.{u} (power 1)
  have e {b : SmallLattice.{u}} (f : a ⟶ b) :
      i.hom.app _ ((smallLattices ⋙ P).map f y) = f.hom.unop :=
    (NatTrans.naturality_apply i.hom f.hom y).trans
      ((congrArg (integers.map f.hom) (i.inv_hom_id_app_apply _ _)).trans
        (Category.comp_id f.hom.unop))
  refine (subsingleton_hom_iff _ _).2 (areHomotopic_of_bijective (P := smallLattices ⋙ P)
    (F := smallLattices ⋙ shiftedTwo) (y := y) fun b => ⟨fun f f' h => ?_, fun g => ?_⟩)
  · exact InducedCategory.hom_ext (Quiver.Hom.unop_inj ((e f).symm.trans
      ((congrArg (i.hom.app _) h).trans (e f'))))
  · exact ⟨InducedCategory.homMk (Quiver.Hom.op (i.hom.app _ g)),
      (i.app _).toEquiv.injective (e _)⟩

/-- **The forgetful functor from `ℤ`-modules to spectra is not full.** There is a class of maps of
commutative monoids from the integers to `K(ℤ/2, 2)` that is no class of maps of abelian groups. -/
theorem not_isFullAt_forgetful :
    ¬ IsFullAt (AbelianGroupObject.forgetful infinityCategoryOfSpaces.{u})
      (diagramVertex (toSpaces (P ⋙ discreteKanComplex)))
      (diagramVertex (toSpaces shiftedTwo)) := by
  intro h
  have := quasicategory_infinityCategoryOfSpaces.{u}
  have := isIso_indexShift.{u}
  have := isIso_pre_app indexShift infinityCategoryOfSpaces.{u}
  have h' := h.comp (isFullAt_of_isIso ((pre indexShift).app infinityCategoryOfSpaces.{u}) _ _)
  let p : index (AsSmall.{u} FinBasedSet.Skel) ⟶ index SmallLattice.{u} :=
    SSet.uliftFunctor.map (nerveMap toSmallLattices)
  have e : AbelianGroupObject.forgetful infinityCategoryOfSpaces.{u} ≫
      (pre indexShift).app infinityCategoryOfSpaces.{u} =
      (pre (indexMap smallLattices)).app infinityCategoryOfSpaces.{u} ≫
        (pre p).app infinityCategoryOfSpaces.{u} := by
    rw [AbelianGroupObject.forgetful, ← NatTrans.comp_app, ← NatTrans.comp_app, ← pre_map,
      ← pre_map]
    rfl
  rw [e] at h'
  have hs (F : AbLattice.{u}ᵒᵖ ⥤ InfinityCat.Kan.{u}) :
      ((pre (indexMap smallLattices)).app infinityCategoryOfSpaces.{u}).app _
        (diagramVertex (toSpaces F)) = vertex (smallLattices ⋙ F) :=
    pre_indexMap_app smallLattices F
  have hp (F : AbLattice.{u}ᵒᵖ ⥤ InfinityCat.Kan.{u}) :
      ((pre p).app infinityCategoryOfSpaces.{u}).app _ (vertex (smallLattices ⋙ F)) =
        vertex (pointedLattice ⋙ F) := by
    rw [vertex_eq, pre_app_diagramVertex, vertex_eq]
    rfl
  have h₁ := subsingleton_hom_smallLattices i
  rw [← hs, ← hs] at h₁
  have h₂ := Function.Surjective.subsingleton h'.of_comp
  rw [hs, hs, hp, hp] at h₂
  exact not_subsingleton_hom i h₂

end ComplementaryLemmas.KoszulSign
