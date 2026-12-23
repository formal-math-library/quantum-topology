/-
Descent along a sieve and descent data on the cube of fibre products.
-/
import Canon.Lemmas.ComplementaryLemmas.StackDescent.Cartesian
import Canon.Lemmas.ComplementaryLemmas.StackDescent.Transition

/-!
# Descent along a sieve

Let `p : 𝒳 ⥤ 𝒮` be a functor and `f i : U i ⟶ D` a family with chosen double and triple fibre
products.  A cartesian functor to `p` from a sieve which contains the family gives a descent datum
on the cube of fibre products, and one from all arrows to `D` gives a cartesian cube.

## Main definitions

* `ComplementaryLemmas.StackDescent.toDescentData`: the descent datum of a cartesian functor from a sieve.
* `ComplementaryLemmas.StackDescent.toCube`: the cube of a cartesian functor from all arrows to `D`.

## Main results

* `ComplementaryLemmas.StackDescent.toCube_comp_forget`: forgetting the apex of a cube is restriction to
  the sieve.
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory Limits Functor

namespace ComplementaryLemmas.StackDescent

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳] {p : 𝒳 ⥤ 𝒮}
  {ι : Type w} {D : 𝒮} {U : ι → 𝒮} {f : ∀ i, U i ⟶ D}
  (sq : ∀ i j, ChosenPullback (f i) (f j))
  (sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k)) {R : Sieve D}

/-- An arrow of the sieve, as an object of its category. -/
def arrow {Y : 𝒮} (g : Y ⟶ D) (hg : R g) : (sieveBasedCategory R).obj :=
  ⟨Over.mk g, hg⟩

/-- An arrow over `D` between arrows of the sieve. -/
def arrowMap {Y Z : 𝒮} {g : Y ⟶ D} {hg : R g} {g' : Z ⟶ D} {hg' : R g'} (l : Y ⟶ Z)
    (h : l ≫ g' = g) : arrow g hg ⟶ arrow g' hg' :=
  ObjectProperty.homMk (Over.homMk l h)

/-- The arrow to `D` which an object of the sieve is. -/
def hom (Y : (sieveBasedCategory R).obj) : (sieveBasedCategory R).p.obj Y ⟶ D :=
  Comma.hom (ObjectProperty.FullSubcategory.obj Y)

/-- The arrows of the sieve category lie over `D`. -/
theorem map_comp_hom {Y Z : (sieveBasedCategory R).obj} (φ : Y ⟶ Z) :
    (sieveBasedCategory R).p.map φ ≫ hom Z = hom Y :=
  Over.w (InducedCategory.Hom.hom φ)

/-- A cartesian functor keeps commutative squares of arrows of the sieve. -/
theorem map_comp_map_eq (σ : (cartesianFunctors (sieveBasedCategory R) p).FullSubcategory)
    {A B B' C : (sieveBasedCategory R).obj} {a : A ⟶ B} {b : B ⟶ C} {a' : A ⟶ B'} {b' : B' ⟶ C}
    (h : (sieveBasedCategory R).p.map a ≫ (sieveBasedCategory R).p.map b =
      (sieveBasedCategory R).p.map a' ≫ (sieveBasedCategory R).p.map b') :
    (functor σ).map a ≫ (functor σ).map b = (functor σ).map a' ≫ (functor σ).map b' := by
  rw [← (functor σ).map_comp, ← (functor σ).map_comp]
  refine congrArg _ (ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_))
  exact h

/-- The values of a cartesian functor on the members of a family in the sieve and on their fibre
products. -/
abbrev descentData (hf : ∀ i, R (f i))
    (σ : (cartesianFunctors (sieveBasedCategory R) p).FullSubcategory) : DescentData p sq sq₃ where
  obj₁ i := (functor σ).obj (arrow (f i) (hf i))
  obj₂ i j := (functor σ).obj (arrow (sq i j).p ((sq i j).hp₁ ▸ R.downward_closed (hf i) _))
  obj₃ i j k := (functor σ).obj (arrow (sq₃ i j k).p ((sq₃ i j k).w₁ ▸ R.downward_closed (hf i) _))
  fst i j := (functor σ).map (arrowMap (sq i j).p₁ (sq i j).hp₁)
  snd i j := (functor σ).map (arrowMap (sq i j).p₂ (sq i j).hp₂)
  p₁₂ i j k := (functor σ).map (arrowMap (sq₃ i j k).p₁₂ (sq₃ i j k).p₁₂_p)
  p₁₃ i j k := (functor σ).map (arrowMap (sq₃ i j k).p₁₃ (sq₃ i j k).p₁₃_p)
  p₂₃ i j k := (functor σ).map (arrowMap (sq₃ i j k).p₂₃ (sq₃ i j k).p₂₃_p)
  isCartesian_fst i j := isStronglyCartesian_map σ (arrowMap (sq i j).p₁ (sq i j).hp₁)
  isCartesian_snd i j := isStronglyCartesian_map σ (arrowMap (sq i j).p₂ (sq i j).hp₂)
  isCartesian_p₁₂ i j k := isStronglyCartesian_map σ (arrowMap (sq₃ i j k).p₁₂ (sq₃ i j k).p₁₂_p)
  isCartesian_p₁₃ i j k := isStronglyCartesian_map σ (arrowMap (sq₃ i j k).p₁₃ (sq₃ i j k).p₁₃_p)
  isCartesian_p₂₃ i j k := isStronglyCartesian_map σ (arrowMap (sq₃ i j k).p₂₃ (sq₃ i j k).p₂₃_p)
  comm₁ i j k := map_comp_map_eq σ ((sq₃ i j k).p₁₂_p₁.trans (sq₃ i j k).p₁₃_p₁.symm)
  comm₂ i j k := map_comp_map_eq σ ((sq₃ i j k).p₁₂_p₂.trans (sq₃ i j k).p₂₃_p₂.symm)
  comm₃ i j k := map_comp_map_eq σ ((sq₃ i j k).p₁₃_p₃.trans (sq₃ i j k).p₂₃_p₃.symm)

/-- The descent datum of a cartesian functor from a sieve which contains a family. -/
def toDescentData (hf : ∀ i, R (f i)) :
    (cartesianFunctors (sieveBasedCategory R) p).FullSubcategory ⥤ DescentData p sq sq₃ where
  obj := descentData sq sq₃ hf
  map α :=
    { hom₁ _ := (natTrans α).app _
      hom₂ _ _ := (natTrans α).app _
      hom₃ _ _ _ := (natTrans α).app _
      isHomLift₁ i := isHomLift_natTrans α (arrow (f i) (hf i))
      fst _ _ := ((natTrans α).naturality _).symm
      snd _ _ := ((natTrans α).naturality _).symm
      p₁₂ _ _ _ := ((natTrans α).naturality _).symm
      p₁₃ _ _ _ := ((natTrans α).naturality _).symm
      p₂₃ _ _ _ := ((natTrans α).naturality _).symm }

/-- The identity of `D`, as an object of the category of arrows to `D`. -/
def apex (D : 𝒮) : (BasedCategory.ofFunctor (Over.forget D)).obj :=
  Over.mk (𝟙 D)

/-- The arrow from an object over `D` to the identity of `D`. -/
def toApex (Y : (BasedCategory.ofFunctor (Over.forget D)).obj) : Y ⟶ apex D :=
  Over.homMk (Comma.hom Y) (Category.comp_id _)

/-- There is only one arrow from an object over `D` to the identity of `D`. -/
theorem comp_toApex {Y Z : (BasedCategory.ofFunctor (Over.forget D)).obj} (φ : Y ⟶ Z) :
    φ ≫ toApex Z = toApex Y :=
  Over.OverMorphism.ext (Over.w φ)

/-- A cartesian functor keeps the arrows to the identity of `D`. -/
theorem map_comp_map_toApex
    (σ : (cartesianFunctors (BasedCategory.ofFunctor (Over.forget D)) p).FullSubcategory)
    {Y Z : (BasedCategory.ofFunctor (Over.forget D)).obj} (φ : Y ⟶ Z) :
    (functor σ).map φ ≫ (functor σ).map (toApex Z) = (functor σ).map (toApex Y) := by
  rw [← (functor σ).map_comp, comp_toApex]

/-- The cartesian cube of a cartesian functor from all arrows to `D`. -/
def toCube (hf : ∀ i, R (f i)) :
    (cartesianFunctors (BasedCategory.ofFunctor (Over.forget D)) p).FullSubcategory ⥤
      CartesianCube p sq sq₃ where
  obj σ :=
    { toDescentData := descentData sq sq₃ hf ((restrictToSieve p R).obj σ)
      apex := (functor σ).obj (apex D)
      leg i := (functor σ).map (toApex (Over.mk (f i)))
      apex_over := obj_functor σ (apex D)
      isCartesian_leg i := isStronglyCartesian_map σ (toApex (Over.mk (f i)))
      comm₀ i j := (map_comp_map_toApex σ _).trans (map_comp_map_toApex σ _).symm }
  map α :=
    { toHom := (toDescentData sq sq₃ hf).map ((restrictToSieve p R).map α)
      apex := (natTrans α).app (apex D)
      isHomLift_apex := isHomLift_natTrans α (apex D)
      leg _ := ((natTrans α).naturality _).symm }

/-- Forgetting the apex of the cube of a cartesian functor is restriction to the sieve. -/
theorem toCube_comp_forget (hf : ∀ i, R (f i)) :
    toCube (p := p) sq sq₃ hf ⋙ CartesianCube.forget =
      restrictToSieve p R ⋙ toDescentData sq sq₃ hf :=
  rfl

end ComplementaryLemmas.StackDescent
