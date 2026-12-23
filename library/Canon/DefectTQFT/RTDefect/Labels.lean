/-
The labels of Reshetikhin–Turaev theories with surface defects.
-/
import Canon.DefectTQFT.AlgebraBicategory
import Canon.DefectTQFT.Bord.Spheres
import Canon.DefectTQFT.RTDefect.Multimodule
import Canon.Lemmas.FurtherTheory.RTDefect.RegionDuals
import Canon.Lemmas.FurtherTheory.RTDefect.WallAlgebra
import Canon.Lemmas.FurtherTheory.RTDefect.WallExtension
import Canon.Lemmas.RefinedNotions.RTDefect.FoldedTensor
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Labels of theories with surface defects

A family of ribbon categories labels the regions, Δ-separable symmetric Frobenius algebras in
their folded products the surfaces between them and cyclic multimodules over these algebras the
lines.  The labels of the points are given.

## Main definitions

* `DefectTQFT.RTDefect.WallLabel P`: a pair of regions and a surface label between them.
* `DefectTQFT.RTDefect.LineLabel P E`: cyclic multimodules over lists of walls.
* `DefectTQFT.RTDefect.rtAdjacency P E`: the spheres of regions, walls and lines.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe v

namespace DefectTQFT.RTDefect

open FurtherTheory.RTDefect RefinedNotions

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  (P : ∀ i j, FoldedProduct k (θ i) (θ j))
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

/-- A label of a surface between two regions: the regions in the order given by the orientation,
the first on the side that the normal leaves, and an algebra in their folded product.  The regions
are semisimple braided categories with duals and a twist, as their products demand.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.12
See more: fsv-bicategories-boundary-conditions p.23
See more: cmrss-reshetikhin-turaev-tqfts p.16
Convention: sources differ (one category, or Lagrangian algebras); as the result states, any Δ-separable symmetric Frobenius algebra in source ⊠ target^rev, the regions being members of a family, modular or not; the normal completes the frame of the surface to a positive one and points from source into target. -/
structure WallLabel where
  /-- The region on the first side. -/
  source : ι
  /-- The region on the second side. -/
  target : ι
  /-- The algebra. -/
  surface : SurfaceLabel (P source target)

section Product

/-- The functor of the factor `a` of a product of regions, for the region `i` that it is. -/
def factorFunctor {n : ℕ} (f : Fin n → ι) (a : Fin n) : ∀ {i : ι}, f a = i → (C i ⥤ (E f).carrier)
  | _, rfl => (E f).slot a

instance factorFunctorBraided {n : ℕ} (f : Fin n → ι) (a : Fin n) :
    ∀ {i : ι} (h : f a = i), (factorFunctor @E f a h).Braided
  | _, rfl => (E f).slotBraided a

/-- It carries the twist of the region to that of the product. -/
theorem twist_factorFunctor {n : ℕ} (f : Fin n → ι) (a : Fin n) {i : ι} (h : f a = i) (X : C i) :
    (E f).twist.hom.app ((factorFunctor @E f a h).obj X) =
      (factorFunctor @E f a h).map ((θ i).hom.app X) := by
  subst h
  exact (E f).twist_slot a X

variable (S : Finset ι) {i j : ι} (hi : i ∈ S) (hj : j ∈ S)

/-- The product of the regions in `S`. -/
abbrev regionProduct : RegionProduct k fun a => θ (S.toList.get a) :=
  E S.toList.get

open Classical in
/-- The functor of the region `i` to this product. -/
abbrev regionFunctor : C i ⥤ (regionProduct E S).carrier :=
  factorFunctor E S.toList.get ⟨S.toList.idxOf i, List.idxOf_lt_length_of_mem (S.mem_toList.2 hi)⟩
    (List.idxOf_get _)

/-- By the universal property of the folded product of the regions `i` and `j` there is a linear
monoidal functor that carries `X ⊠ Y` to `X ⊗ Y` in the product of the regions in `S`, by the
inverse of the braiding.  It is unique up to one isomorphism: an isomorphism with another linear
functor at the objects `X ⊠ Y` extends in exactly one way. -/
theorem exists_wallFunctor :
    ∃ (F : (P i j).carrier ⥤ (regionProduct E S).carrier) (_ : F.Monoidal)
      (e : (P i j).pairing ⋙ F ≅
        (regionFunctor E S hi).prod (regionFunctor E S hj) ⋙ foldedTensor _),
      NatTrans.IsMonoidal e.hom ∧ F.Additive ∧ F.Linear k ∧
        ∀ (G : (P i j).carrier ⥤ (regionProduct E S).carrier) [G.Additive] [G.Linear k],
          Function.Bijective fun φ : G ≅ F => Functor.isoWhiskerLeft (P i j).pairing φ := by
  have key (a b : Fin S.toList.length) {i j : ι} (hi : S.toList.get a = i)
      (hj : S.toList.get b = j) :
      ∃ (F : (P i j).carrier ⥤ (regionProduct E S).carrier) (_ : F.Monoidal)
        (e : (P i j).pairing ⋙ F ≅ (factorFunctor E S.toList.get a hi).prod
          (factorFunctor E S.toList.get b hj) ⋙ foldedTensor _),
        NatTrans.IsMonoidal e.hom ∧ F.Additive ∧ F.Linear k := by
    subst hi hj
    exact exists_extension_sides (regionProduct E S) (P _ _)
  classical
  obtain ⟨F, hF, e, he, h₁, h₂⟩ := key _ _
    (List.idxOf_get (List.idxOf_lt_length_of_mem (S.mem_toList.2 hi)))
    (List.idxOf_get (List.idxOf_lt_length_of_mem (S.mem_toList.2 hj)))
  exact ⟨F, hF, e, he, h₁, h₂, fun G _ _ => bijective_isoWhiskerLeft (P i j).isDeligneProduct G F⟩

/-- This functor.  It carries the labels of a surface between the two regions to the product. -/
def wallFunctor : (P i j).carrier ⥤ (regionProduct E S).carrier :=
  (exists_wallFunctor P @E S hi hj).choose

instance : (wallFunctor P E S hi hj).Monoidal :=
  (exists_wallFunctor P @E S hi hj).choose_spec.choose

/-- It carries `X ⊠ Y` to `X ⊗ Y`. -/
def wallFunctorIso : (P i j).pairing ⋙ wallFunctor P E S hi hj ≅
    (regionFunctor E S hi).prod (regionFunctor E S hj) ⋙ foldedTensor _ :=
  (exists_wallFunctor P @E S hi hj).choose_spec.choose_spec.choose

theorem isMonoidal_wallFunctorIso : NatTrans.IsMonoidal (wallFunctorIso P E S hi hj).hom :=
  (exists_wallFunctor P @E S hi hj).choose_spec.choose_spec.choose_spec.1

instance : (wallFunctor P E S hi hj).Additive :=
  (exists_wallFunctor P @E S hi hj).choose_spec.choose_spec.choose_spec.2.1

instance : (wallFunctor P E S hi hj).Linear k :=
  (exists_wallFunctor P @E S hi hj).choose_spec.choose_spec.choose_spec.2.2.1

/-- The product of the regions in `S` as a ribbon category. -/
abbrev regionRibbon (h : IsRibbon (regionProduct E S).twist) : LinearRibbonCat k where
  Obj := (regionProduct E S).carrier
  twist := (regionProduct E S).twist
  isRibbon := h

/-- Its pivotal structure. -/
@[instance_reducible]
def regionPivotal : PivotalCategoryB (regionProduct E S).carrier :=
  twistPivotal (regionProduct E S).twist (regionProduct E S).isTwist

attribute [local instance] regionPivotal

/-- The walls between the regions in `S`. -/
abbrev WallAmong : Type (v + 1) :=
  {w : WallLabel P // w.source ∈ S ∧ w.target ∈ S}

variable {P S} in
/-- The Δ-separable symmetric Frobenius algebra of a wall in the product of the regions. -/
def WallAmong.algebra (h : IsRibbon (regionProduct E S).twist) (w : WallAmong P S) :
    SymmetricFrobeniusAlgebra (regionProduct E S).carrier where
  obj := (wallFunctor P E S w.2.1 w.2.2).obj w.1.surface.obj
  frobenius := FrobeniusObj.map (wallFunctor P E S w.2.1 w.2.2) w.1.surface.obj
  isDeltaSeparableSymmetric :=
    have := isMonoidal_wallFunctorIso P E S w.2.1 w.2.2
    isDeltaSeparableSymmetric_obj (P _ _) h (twist_factorFunctor E _ _ _)
      (twist_factorFunctor E _ _ _) (wallFunctor P E S w.2.1 w.2.2)
      (wallFunctorIso P E S w.2.1 w.2.2) _ w.1.surface.isDeltaSeparableSymmetric

end Product

attribute [local instance] regionPivotal

open Classical in
/-- The different regions that a loop runs through. -/
abbrev loopRegions {n : ℕ} (region : Fin (n + 1) → ι) : Finset ι :=
  Finset.univ.image region

theorem mem_loopRegions {n : ℕ} (region : Fin (n + 1) → ι) (a : Fin (n + 1)) :
    region a ∈ loopRegions region := by
  classical
  exact Finset.mem_image_of_mem region (Finset.mem_univ a)

/-- A label of a line at which `size` walls meet: the walls, numbered along the positive loop around
the line, their signs and a cyclic multimodule over their algebras.

The loop runs through the regions `region 0`, …, `region size`, of which the last is the first
again, and crosses the wall `i` between `region i` and `region (i + 1)`.  The wall is positive if
the loop crosses it along its normal.  It is a label of a surface, and with that a Δ-separable
symmetric Frobenius algebra in the product of the different regions, in which the multimodule lies.
For a single region with finite direct sums this product is equivalent to its category `C`.  There
the label of a surface acts as its image under the functor `C ⊠ C^rev → Z(C) → C` through the
Drinfeld centre, `X ⊠ Y ↦ X ⊗ Y`, in which the two factors cross by the inverse of the braiding.

See more: cmrss-reshetikhin-turaev-tqfts p.15
See more: crs-orbifolds-reshetikhin-turaev p.13
See more: cmrss-reshetikhin-turaev-tqfts p.16
Convention: sources differ: as CRS no framing, no walls: trivial twist only (CMRSS frame, any object); −: opposite algebra; walls in C⊠D^rev, as the result says, act in the product of different regions (one: as CRS's algebras in C); first wall chosen, unmarked in bordisms; cyclic: rotation, full turn the twist. -/
structure LineLabel where
  /-- The number of walls. -/
  size : ℕ
  /-- The regions that the loop runs through. -/
  region : Fin (size + 1) → ι
  region_last : region (Fin.last size) = region 0
  /-- The walls. -/
  wall : Fin size → WallAmong P (loopRegions region)
  /-- Their signs. -/
  sign : Fin size → ℤˣ
  source_wall : ∀ i, (wall i).1.source = region (if sign i = 1 then i.castSucc else i.succ)
  target_wall : ∀ i, (wall i).1.target = region (if sign i = 1 then i.succ else i.castSucc)
  isRibbon : IsRibbon (regionProduct E (loopRegions region)).twist
  /-- The multimodule. -/
  multimodule : CyclicMultimodule (regionRibbon E _ isRibbon)
    (fun w => ⟨(w.algebra E isRibbon).obj⟩) fun i => (wall i, sign i)

namespace LineLabel

variable {P E}

/-- The object of a line. -/
abbrev obj (x : LineLabel P E) :=
  x.multimodule.obj

/-- The action of the wall in the place `i` of a line. -/
def act (x : LineLabel P E) (i : Fin x.size) :
    (wallFunctor P E _ (x.wall i).2.1 (x.wall i).2.2).obj (x.wall i).1.surface.obj ⊗ x.obj ⟶
      x.obj :=
  eqToHom (by simp only [signedAlgebra]; split <;> rfl) ≫ (x.multimodule.act i rfl).smul

end LineLabel

/-- The labels of a theory with surface defects, with a set `Q` of point labels. -/
def rtLabels (Q : Type (v + 1)) : Fin 4 → Type (v + 1)
  | 0 => Q
  | 1 => LineLabel P E
  | 2 => WallLabel P
  | 3 => ι

/-- The spheres of the labels: a surface has a negative point in its first region and a positive
one in the second, a line the circle of its walls, and the negative sign reverses all
orientations; the spheres of the points are given.  A stratum is oriented by its sphere followed
by the outward direction and the stratum, so the sphere of a line runs against the positive loop
in whose direction its walls are numbered. -/
def rtAdjacency {Q : Type (v + 1)}
    (f : Q → ℤˣ → StratifiedComplex.Class (rtLabels P E Q) 1) :
    ∀ i : Fin 3, rtLabels P E Q i.castSucc → ℤˣ →
      StratifiedComplex.Class (rtLabels P E Q) (i + 1)
  | 0, x, ε => f x ε
  | 1, (x : LineLabel P @E), ε =>
    let S : StratifiedComplex (rtLabels P E Q) 2 :=
      circleSphere (fun i => ((x.wall i).1, x.sign i)) fun j => x.region (Fin.ofNat _ (j + 1))
    if ε = 1 then .mk S.reverse else .mk S
  | 2, x, ε =>
    let S : StratifiedComplex (rtLabels P E Q) 3 := twoPointSphere x.source x.target
    if ε = 1 then .mk S else .mk S.reverse

end DefectTQFT.RTDefect

end
