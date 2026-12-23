/-
The cobordism category of smoothings and its quotient by the local relations.
-/
import Canon.BarNatan.Cobordism
import Canon.BarNatan.FormalComplex
import Canon.Lemmas.BarNatan.CompAssoc
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.CategoryTheory.Quotient.Preadditive

/-!
# The categories `Cob³(B)` and `Cob³/l(B)`

For a set `B` of `k` points on the boundary circle of a disk, `BarNatan.Cob3 k` is the category
whose objects are the smoothings with boundary `B` and whose morphisms are the cobordisms between
them, composed by placing one atop the other.  `BarNatan.Cob3l k` is the quotient of its
`ℤ`-linear envelope by the local relations `S`, `T` and `4Tu`.  The cobordisms are the un-embedded
ones of Section 11.3 of the source, whose insides are abstract surfaces.

## Main definitions

* `BarNatan.Cob3 k`, with objects `Cob3.of O` and morphisms `Cob3.homMk C`; the smoothing of an
  object `X` is `Cob3.smoothing X` and the cobordism of a morphism `f` is `Cob3.cob f`.
* `BarNatan.localGen`: the formal combinations of cobordisms that the relations `S`, `T` and
  `4Tu` set to zero.
* `BarNatan.Cob3l k`, a preadditive category, with objects `Cob3l.of O` and morphisms
  `Cob3l.homMk C`.
* `BarNatan.toKob k`: the functor that regards a formal complex of cobordisms within `Kob`, that
  is, takes every entry of its differentials modulo the local relations.

## Implementation notes

The category laws of `Cob3 k` are the unit laws and the associativity of `Cobordism.comp`, proved
in `Canon.Lemmas.BarNatan.CompId` and `Canon.Lemmas.BarNatan.CompAssoc`.
-/

open CategoryTheory

namespace BarNatan

variable {k : ℕ}

/-- The category structure on the smoothings with `k` boundary points: the morphisms from `O`
to `O'` are the cobordisms from `O` to `O'`, the identity of `O` is its product cobordism, and
the composite of two cobordisms is the second placed atop the first. -/
@[instance_reducible]
def Cob3.category (k : ℕ) : Category.{0} (Smoothing k) where
  Hom O O' := Cobordism O O'
  id O := Cobordism.id O
  comp C C' := Cobordism.comp C C'
  id_comp := Cobordism.id_comp
  comp_id := Cobordism.comp_id
  assoc := Cobordism.comp_assoc

/-- The category `Cob³(B)` for a set `B` of `k` boundary points, with un-embedded cobordisms as
morphisms: its objects are the smoothings with `k` boundary points, its morphisms are the
cobordisms between them whose boundaries are embedded in the cylinder and whose insides are
abstract surfaces, composition places one cobordism atop the other, and the identity of a
smoothing is its product cobordism.

Convention: the morphisms are the un-embedded cobordisms of Section 11.3 (p.51), the alternative choice of morphisms that footnote 4 of Definition 3.1 points to and for which the source says that all of its results continue to hold; they are not the cobordisms embedded in the cylinder up to isotopy.

See more: bar-natan-tangles-cobordisms p.51 -/
def Cob3 (k : ℕ) : Cat.{0, 1} := @Cat.of (Smoothing k) (Cob3.category k)

/-- A smoothing as an object of `Cob3 k`. -/
def Cob3.of (O : Smoothing k) : Cob3 k := O

/-- The smoothing that an object of `Cob3 k` stands for. -/
def Cob3.smoothing (X : Cob3 k) : Smoothing k := X

/-- A cobordism as a morphism of `Cob3 k`. -/
def Cob3.homMk {O O' : Smoothing k} (C : Cobordism O O') : Cob3.of O ⟶ Cob3.of O' := C

/-- The cobordism that a morphism of `Cob3 k` stands for. -/
def Cob3.cob {X Y : Cob3 k} (f : X ⟶ Y) : Cobordism (Cob3.smoothing X) (Cob3.smoothing Y) := f

theorem Cob3.of_smoothing (X : Cob3 k) : Cob3.of (Cob3.smoothing X) = X := rfl

theorem Cob3.smoothing_of (O : Smoothing k) : Cob3.smoothing (Cob3.of O) = O := rfl

theorem Cob3.homMk_cob {X Y : Cob3 k} (f : X ⟶ Y) : Cob3.homMk (Cob3.cob f) = f := rfl

theorem Cob3.cob_homMk {O O' : Smoothing k} (C : Cobordism O O') :
    Cob3.cob (Cob3.homMk C) = C := rfl

theorem Cob3.homMk_id (O : Smoothing k) : Cob3.homMk (Cobordism.id O) = 𝟙 (Cob3.of O) := rfl

theorem Cob3.homMk_comp {O O' O'' : Smoothing k} (C : Cobordism O O') (C' : Cobordism O' O'') :
    Cob3.homMk C ≫ Cob3.homMk C' = Cob3.homMk (C.comp C') := rfl

/-- The smoothing `O` together with `n` further loops. -/
def Smoothing.addLoops (O : Smoothing k) (n : ℕ) : Smoothing k :=
  ⟨O.pair, O.pair_pair, O.pair_ne, O.noncrossing, O.Loop ⊕ Fin n⟩

/-- The cobordism `C` together with one more closed component, of genus `g`. -/
def Cobordism.addClosed {O O' : Smoothing k} (C : Cobordism O O') (g : ℕ) : Cobordism O O' :=
  { C with closed := g ::ₘ C.closed }

/-- The genus-`0` cobordism without closed components in which two ports lie on the same
component exactly when they carry the same label. -/
def Cobordism.ofLabel {O O' : Smoothing k} {L : Type} [DecidableEq L] (f : Port O O' → L)
    (h : ∀ i, f (Sum.inl i) = f (Sum.inl (O.pair i)))
    (h' : ∀ i, f (Sum.inl i) = f (Sum.inl (O'.pair i))) : Cobordism O O' where
  rel := Setoid.ker f
  decRel := fun x y => inferInstanceAs (Decidable (f x = f y))
  rel_pair := h
  rel_pair' := h'
  genus := fun _ => 0
  genus_congr := fun _ _ _ => rfl
  closed := 0

/-- The component of `Cobordism.tube O a b` through a port: as in the product cobordism for the
ports of `O`; the new loop `b` lies on the component of the new loop `a`. -/
def tubeLabel (O : Smoothing k) (a b : Fin 4) : Port O (O.addLoops 4) → Fin k ⊕ O.Loop ⊕ Fin 4
  | Sum.inl i => Sum.inl (min i (O.pair i))
  | Sum.inr (Sum.inl l) => Sum.inr (Sum.inl l)
  | Sum.inr (Sum.inr (Sum.inl l)) => Sum.inr (Sum.inl l)
  | Sum.inr (Sum.inr (Sum.inr j)) => Sum.inr (Sum.inr (if j = b then a else j))

/-- The cobordism from `O` to `O` with four further loops made of the product `O × I`, of a tube
bounded by the new loops `a` and `b`, and of a disk bounded by each of the other two new loops. -/
def Cobordism.tube (O : Smoothing k) (a b : Fin 4) : Cobordism O (O.addLoops 4) :=
  Cobordism.ofLabel (tubeLabel O a b)
    (fun i => congrArg Sum.inl ((congrArg (min (O.pair i)) (O.pair_pair i)).trans
      (min_comm _ _)).symm)
    (fun i => congrArg Sum.inl ((congrArg (min (O.pair i)) (O.pair_pair i)).trans
      (min_comm _ _)).symm)

/-- A smoothing as an object of the `ℤ`-linear envelope of `Cob3 k`. -/
noncomputable def Cob3.freeOf (O : Smoothing k) : Free ℤ (Cob3 k) :=
  (Free.embedding ℤ (Cob3 k)).obj (Cob3.of O)

/-- A cobordism as a morphism of the `ℤ`-linear envelope of `Cob3 k`. -/
noncomputable def Cob3.freeMk {O O' : Smoothing k} (C : Cobordism O O') :
    Cob3.freeOf O ⟶ Cob3.freeOf O' :=
  (Free.embedding ℤ (Cob3 k)).map (Cob3.homMk C)

/-- The four terms of the `4Tu` relation: the tubes joining two of the four disks, each with its
sign.  The tubes `0, 1` and `2, 3` stand on one side of the relation, the tubes `0, 2` and `1, 3`
on the other. -/
def fourTuTerms : List (ℤ × Fin 4 × Fin 4) :=
  [(1, 0, 1), (1, 2, 3), (-1, 0, 2), (-1, 1, 3)]

/-- The formal combinations of cobordisms from `O` to `O'` that the local relations set to zero.

* `S`: a cobordism with a closed component of genus `0`.
* `T`: a cobordism with one more closed component of genus `1`, minus twice the cobordism.
* `4Tu`: for a cobordism `D` with four further loops in its bottom boundary, the loops bounding
  the four disks removed from a cobordism, the combination `C₀₁ + C₂₃ - C₀₂ - C₁₃`, where `Cᵢⱼ`
  caps `D` with a tube joining the loops `i` and `j` and with two disks. -/
def localGen (O O' : Smoothing k) : Set (Cob3.freeOf O ⟶ Cob3.freeOf O') :=
  {x | (∃ C : Cobordism O O', 0 ∈ C.closed ∧ x = Cob3.freeMk C) ∨
    (∃ C : Cobordism O O',
      x = Cob3.freeMk (C.addClosed 1) - (Cob3.freeMk C + Cob3.freeMk C)) ∨
    ∃ D : Cobordism (O.addLoops 4) O',
      x = (fourTuTerms.map fun t =>
        t.1 • Cob3.freeMk ((Cobordism.tube O t.2.1 t.2.2).comp D)).sum}

/-- Two formal combinations of cobordisms are related by the local relations when their
difference is a sum of composites `a ≫ x ≫ b`, or their negatives, with `x` in `localGen`. -/
def localRel (k : ℕ) : HomRel (Free ℤ (Cob3 k)) := fun X Y f g =>
  f - g ∈ AddSubgroup.closure {y : X ⟶ Y | ∃ (O O' : Smoothing k) (a : X ⟶ Cob3.freeOf O)
    (x : Cob3.freeOf O ⟶ Cob3.freeOf O') (b : Cob3.freeOf O' ⟶ Y),
    x ∈ localGen O O' ∧ y = a ≫ x ≫ b}

instance localRel.instCongruence : Congruence (localRel k) where
  equivalence :=
    { refl := fun f => by
        simp only [localRel, sub_self]
        exact zero_mem _
      symm := fun {f g} h => by
        have := neg_mem h
        rwa [neg_sub] at this
      trans := fun {f g h} h₁ h₂ => by
        have := add_mem h₁ h₂
        rwa [sub_add_sub_cancel] at this }
  comp_left := fun {X Y Z} f g g' h => by
    simp only [localRel] at h ⊢
    rw [← Preadditive.comp_sub]
    refine AddSubgroup.closure_induction (p := fun y _ => f ≫ y ∈ AddSubgroup.closure _)
      ?_ ?_ ?_ ?_ h
    · rintro y ⟨O, O', a, x, b, hx, rfl⟩
      exact AddSubgroup.subset_closure ⟨O, O', f ≫ a, x, b, hx, by rw [Category.assoc]⟩
    · rw [Limits.comp_zero]
      exact zero_mem _
    · intro y z _ _ hy hz
      rw [Preadditive.comp_add]
      exact add_mem hy hz
    · intro y _ hy
      rw [Preadditive.comp_neg]
      exact neg_mem hy
  comp_right := fun {X Y Z} f f' g h => by
    simp only [localRel] at h ⊢
    rw [← Preadditive.sub_comp]
    refine AddSubgroup.closure_induction (p := fun y _ => y ≫ g ∈ AddSubgroup.closure _)
      ?_ ?_ ?_ ?_ h
    · rintro y ⟨O, O', a, x, b, hx, rfl⟩
      exact AddSubgroup.subset_closure ⟨O, O', a, x, b ≫ g, hx, by simp only [Category.assoc]⟩
    · rw [Limits.zero_comp]
      exact zero_mem _
    · intro y z _ _ hy hz
      rw [Preadditive.add_comp]
      exact add_mem hy hz
    · intro y _ hy
      rw [Preadditive.neg_comp]
      exact neg_mem hy

theorem localRel_add ⦃X Y : Free ℤ (Cob3 k)⦄ (f₁ f₂ g₁ g₂ : X ⟶ Y)
    (hf : localRel k f₁ f₂) (hg : localRel k g₁ g₂) : localRel k (f₁ + g₁) (f₂ + g₂) := by
  have := add_mem hf hg
  rwa [sub_add_sub_comm] at this

noncomputable instance localRel.instPreadditive :
    Preadditive (CategoryTheory.Quotient (localRel k)) :=
  Quotient.preadditive (localRel k) localRel_add

noncomputable section

/-- The category `Cob³/l(B)` for a set `B` of `k` boundary points: the quotient of the category
of formal `ℤ`-linear combinations of un-embedded cobordisms between smoothings with `k` boundary
points by the local relations `S`, `T` and `4Tu`.

Convention: the cobordisms are the un-embedded cobordisms of Section 11.3 of the source (p.51), whose insides are abstract surfaces, so that the four disks of the relation `4Tu` are any four disjoint disks in a cobordism, with no ball that meets the cobordism in them.

See more: bar-natan-tangles-cobordisms p.13
See more: bar-natan-tangles-cobordisms p.51 -/
def Cob3l (k : ℕ) : Type 1 := CategoryTheory.Quotient (localRel k)
deriving Category, Preadditive

end

/-- A smoothing as an object of `Cob3l k`. -/
noncomputable def Cob3l.of (O : Smoothing k) : Cob3l k :=
  (CategoryTheory.Quotient.functor (localRel k)).obj (Cob3.freeOf O)

/-- A cobordism as a morphism of `Cob3l k`. -/
noncomputable def Cob3l.homMk {O O' : Smoothing k} (C : Cobordism O O') :
    Cob3l.of O ⟶ Cob3l.of O' :=
  (CategoryTheory.Quotient.functor (localRel k)).map (Cob3.freeMk C)

/-- The smoothing that an object of `Cob3l k` stands for. -/
def Cob3l.smoothing (X : Cob3l k) : Smoothing k := Cob3.smoothing X.as

theorem Cob3l.of_smoothing (X : Cob3l k) : Cob3l.of X.smoothing = X := rfl

theorem Cob3l.smoothing_of (O : Smoothing k) : (Cob3l.of O).smoothing = O := rfl

theorem Cob3l.homMk_id (O : Smoothing k) : Cob3l.homMk (Cobordism.id O) = 𝟙 (Cob3l.of O) :=
  (congrArg (fun f => (CategoryTheory.Quotient.functor (localRel k)).map
      ((Free.embedding ℤ (Cob3 k)).map f)) (Cob3.homMk_id O)).trans
    ((congrArg (CategoryTheory.Quotient.functor (localRel k)).map
      ((Free.embedding ℤ (Cob3 k)).map_id _)).trans
      ((CategoryTheory.Quotient.functor (localRel k)).map_id _))

theorem Cob3l.homMk_comp {O O' O'' : Smoothing k} (C : Cobordism O O') (C' : Cobordism O' O'') :
    Cob3l.homMk C ≫ Cob3l.homMk C' = Cob3l.homMk (C.comp C') :=
  (((CategoryTheory.Quotient.functor (localRel k)).map_comp _ _).symm.trans
    (congrArg (CategoryTheory.Quotient.functor (localRel k)).map
      ((Free.embedding ℤ (Cob3 k)).map_comp _ _).symm)).trans
    (congrArg (fun f => (CategoryTheory.Quotient.functor (localRel k)).map
      ((Free.embedding ℤ (Cob3 k)).map f)) (Cob3.homMk_comp C C'))

/-- The quotient functor from the category of formal `ℤ`-linear combinations of cobordisms
between smoothings with `k` boundary points to `Cob3l k`: the identity on smoothings, sending a
formal combination of cobordisms to its class modulo the local relations. -/
noncomputable def Cob3l.quotient (k : ℕ) : Free ℤ (Cob3 k) ⥤ Cob3l k :=
  CategoryTheory.Quotient.functor (localRel k)

/-- The quotient functor onto `Cob3l k` is additive. -/
instance Cob3l.quotient_additive (k : ℕ) : (Cob3l.quotient k).Additive :=
  CategoryTheory.Quotient.functor_additive (localRel k) localRel_add

/-- The functor that the quotient functor onto `Cob3l k` induces on matrices is additive. -/
instance Cob3l.mapMat_quotient_additive (k : ℕ) : (Cob3l.quotient k).mapMat_.Additive where
  map_add {_ _ f g} := by
    ext i j
    exact (Cob3l.quotient k).map_add

/-- The functor that regards a formal complex of cobordisms **within `Kob`**: from the formal
complexes over the additive closure of `Cob3 k`, made preadditive by formal `ℤ`-linear
combinations, to the formal complexes over the additive closure of `Cob3l k`.  It keeps the
formal direct sums of smoothings in every degree, and replaces every entry of every
differential, and of every chain map, by its class modulo the local relations `S`, `T` and
`4Tu`.

Convention: the source speaks of a formal complex regarded within `Kob`; this is read as the value of the functor that applies the quotient functor from formal combinations of cobordisms onto `Cob3l k` to every entry of every differential and chain map.

See more: bar-natan-tangles-cobordisms p.12
See more: bar-natan-tangles-cobordisms p.14 -/
noncomputable def toKob (k : ℕ) : Kom (Mat_ (Free ℤ (Cob3 k))) ⥤ Kom (Mat_ (Cob3l k)) :=
  (finiteLength (Mat_ (Cob3l k))).lift
    ((finiteLength (Mat_ (Free ℤ (Cob3 k)))).ι ⋙
      (Cob3l.quotient k).mapMat_.mapHomologicalComplex (ComplexShape.up ℤ))
    fun K => K.property.imp fun _ => Exists.imp fun _ h i hi =>
      ((Cob3l.quotient k).mapMat_).map_isZero (h i hi)

end BarNatan
