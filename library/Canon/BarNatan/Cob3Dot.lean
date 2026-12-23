/-
The category of dotted cobordisms and its quotient by the local relations.
-/
import Canon.BarNatan.DottedCobordism
import Canon.Lemmas.BarNatan.DottedComp
import Mathlib.CategoryTheory.Quotient.Linear

/-!
# The categories `Cob³•(B)` and `Cob³•/l(B)`

For a set `B` of `k` points on the boundary circle of a disk, `BarNatan.Cob3Dot k` is the
category whose objects are the smoothings with boundary `B` and whose morphisms are the dotted
cobordisms between them, composed by placing one atop the other.  For a commutative ring `R`,
`BarNatan.Cob3Dotl R k` is the quotient of its `R`-linear envelope by the four local relations
of Section 11.2 of Bar-Natan's paper: a sphere without dots is zero, a sphere with one dot may
be removed, a component with two dots is zero, and a tube is the sum of its two cuttings, each
with a dot on one of the two new disks.

## Main definitions

* `BarNatan.Cob3Dot k`, with objects `Cob3Dot.of O` and morphisms `Cob3Dot.homMk C`.
* `BarNatan.dottedGen R O O'`: the formal `R`-linear combinations of dotted cobordisms that the
  local relations set to zero.
* `BarNatan.Cob3Dotl R k`, an `R`-linear category, with objects `Cob3Dotl.of R O` and morphisms
  `Cob3Dotl.homMk R C`, and the quotient functor `Cob3Dotl.quotient R k`.

## Implementation notes

The category laws of `Cob3Dot k` are the unit laws and the associativity of
`DottedCobordism.comp`, proved in `Canon.Lemmas.BarNatan.DottedComp`.  The definitions follow
those of `BarNatan.Cob3` and `BarNatan.Cob3l` in `Canon.BarNatan.Cob3`.
-/

open CategoryTheory

namespace BarNatan

variable {k : ℕ}

/-- The category structure on the smoothings with `k` boundary points: the morphisms from `O`
to `O'` are the dotted cobordisms from `O` to `O'`, the identity of `O` is its product
cobordism without dots, and the composite of two dotted cobordisms is the second placed atop
the first, with the dots of both. -/
@[instance_reducible]
def Cob3Dot.category (k : ℕ) : Category.{0} (Smoothing k) where
  Hom O O' := DottedCobordism O O'
  id O := DottedCobordism.id O
  comp C C' := DottedCobordism.comp C C'
  id_comp := DottedCobordism.id_comp
  comp_id := DottedCobordism.comp_id
  assoc := DottedCobordism.comp_assoc

/-- The category `Cob³•(B)` for a set `B` of `k` boundary points: its objects are the smoothings
with `k` boundary points, its morphisms are the dotted cobordisms between them, composition
places one dotted cobordism atop the other, and the identity of a smoothing is its product
cobordism without dots. -/
def Cob3Dot (k : ℕ) : Cat.{0, 1} := @Cat.of (Smoothing k) (Cob3Dot.category k)

/-- A smoothing as an object of `Cob3Dot k`. -/
def Cob3Dot.of (O : Smoothing k) : Cob3Dot k := O

/-- The smoothing that an object of `Cob3Dot k` stands for. -/
def Cob3Dot.smoothing (X : Cob3Dot k) : Smoothing k := X

/-- A dotted cobordism as a morphism of `Cob3Dot k`. -/
def Cob3Dot.homMk {O O' : Smoothing k} (C : DottedCobordism O O') :
    Cob3Dot.of O ⟶ Cob3Dot.of O' := C

theorem Cob3Dot.homMk_id (O : Smoothing k) :
    Cob3Dot.homMk (DottedCobordism.id O) = 𝟙 (Cob3Dot.of O) := rfl

theorem Cob3Dot.homMk_comp {O O' O'' : Smoothing k} (C : DottedCobordism O O')
    (C' : DottedCobordism O' O'') :
    Cob3Dot.homMk C ≫ Cob3Dot.homMk C' = Cob3Dot.homMk (C.comp C') := rfl

variable (R : Type) [CommRing R]

/-- A smoothing as an object of the `R`-linear envelope of `Cob3Dot k`. -/
noncomputable def Cob3Dot.freeOf (O : Smoothing k) : Free R (Cob3Dot k) :=
  (Free.embedding R (Cob3Dot k)).obj (Cob3Dot.of O)

/-- A dotted cobordism as a morphism of the `R`-linear envelope of `Cob3Dot k`. -/
noncomputable def Cob3Dot.freeMk {O O' : Smoothing k} (C : DottedCobordism O O') :
    Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O' :=
  (Free.embedding R (Cob3Dot k)).map (Cob3Dot.homMk C)

/-- The formal combinations of dotted cobordisms from `O` to `O'` that the local relations set
to zero.

* Sphere: a dotted cobordism with a closed component of genus `0` without dots.
* Dotted sphere: a dotted cobordism with one more closed component of genus `0` with one dot,
  minus the dotted cobordism.
* Two dots: a dotted cobordism with a component, closed or not, that carries more than one
  dot.
* Neck cutting: for a dotted cobordism `D` with two further loops in its bottom boundary, the
  loops bounding the two disks left when a tube is cut out of a cobordism, `D` capped by a tube
  joining the two loops, minus `D` capped by two disks of which the first carries a dot, minus
  `D` capped by two disks of which the second carries a dot. -/
def dottedGen (O O' : Smoothing k) : Set (Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O') :=
  {x | (∃ C : DottedCobordism O O', (0, 0) ∈ C.closed ∧ x = Cob3Dot.freeMk R C) ∨
    (∃ C : DottedCobordism O O',
      x = Cob3Dot.freeMk R (C.addClosed 0 1) - Cob3Dot.freeMk R C) ∨
    (∃ C : DottedCobordism O O', ((∃ p, 1 < C.dots p) ∨ ∃ c ∈ C.closed, 1 < c.2) ∧
      x = Cob3Dot.freeMk R C) ∨
    ∃ D : DottedCobordism (O.addLoops 2) O',
      x = Cob3Dot.freeMk R ((DottedCobordism.neck O).comp D) -
        Cob3Dot.freeMk R ((DottedCobordism.caps O ![1, 0]).comp D) -
        Cob3Dot.freeMk R ((DottedCobordism.caps O ![0, 1]).comp D)}

/-- Two formal combinations of dotted cobordisms are related by the local relations when their
difference is a sum of composites `a ≫ x ≫ b`, or their negatives, with `x` in `dottedGen`. -/
def dottedRel (k : ℕ) : HomRel (Free R (Cob3Dot k)) := fun X Y f g =>
  f - g ∈ AddSubgroup.closure {y : X ⟶ Y | ∃ (O O' : Smoothing k) (a : X ⟶ Cob3Dot.freeOf R O)
    (x : Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O') (b : Cob3Dot.freeOf R O' ⟶ Y),
    x ∈ dottedGen R O O' ∧ y = a ≫ x ≫ b}

instance dottedRel.instCongruence : Congruence (dottedRel R k) where
  equivalence :=
    { refl := fun f => by
        simp only [dottedRel, sub_self]
        exact zero_mem _
      symm := fun {f g} h => by
        have := neg_mem h
        rwa [neg_sub] at this
      trans := fun {f g h} h₁ h₂ => by
        have := add_mem h₁ h₂
        rwa [sub_add_sub_cancel] at this }
  comp_left := fun {X Y Z} f g g' h => by
    simp only [dottedRel] at h ⊢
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
    simp only [dottedRel] at h ⊢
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

theorem dottedRel_add ⦃X Y : Free R (Cob3Dot k)⦄ (f₁ f₂ g₁ g₂ : X ⟶ Y)
    (hf : dottedRel R k f₁ f₂) (hg : dottedRel R k g₁ g₂) :
    dottedRel R k (f₁ + g₁) (f₂ + g₂) := by
  have := add_mem hf hg
  rwa [sub_add_sub_comm] at this

theorem dottedRel_smul (a : R) ⦃X Y : Free R (Cob3Dot k)⦄ (f₁ f₂ : X ⟶ Y)
    (h : dottedRel R k f₁ f₂) : dottedRel R k (a • f₁) (a • f₂) := by
  simp only [dottedRel] at h ⊢
  rw [← smul_sub]
  refine AddSubgroup.closure_induction (p := fun y _ => a • y ∈ AddSubgroup.closure _)
    ?_ ?_ ?_ ?_ h
  · rintro y ⟨O, O', c, x, b, hx, rfl⟩
    exact AddSubgroup.subset_closure ⟨O, O', a • c, x, b, hx, by rw [Linear.smul_comp]⟩
  · rw [smul_zero]
    exact zero_mem _
  · intro y z _ _ hy hz
    rw [smul_add]
    exact add_mem hy hz
  · intro y _ hy
    rw [smul_neg]
    exact neg_mem hy

noncomputable instance dottedRel.instPreadditive :
    Preadditive (CategoryTheory.Quotient (dottedRel R k)) :=
  Quotient.preadditive (dottedRel R k) (dottedRel_add R)

instance dottedRel.functor_additive :
    (CategoryTheory.Quotient.functor (dottedRel R k)).Additive :=
  CategoryTheory.Quotient.functor_additive (dottedRel R k) (dottedRel_add R)

noncomputable instance dottedRel.instLinear :
    Linear R (CategoryTheory.Quotient (dottedRel R k)) :=
  Quotient.linear R (dottedRel R k) (dottedRel_smul R)

noncomputable section

/-- The category `Cob³•/l(B)` for a set `B` of `k` boundary points, with coefficients in the
commutative ring `R`: the quotient of the category of formal `R`-linear combinations of dotted
cobordisms between smoothings with `k` boundary points by the smallest equivalence compatible
with sums and composition under which

* a dotted cobordism with a closed sphere that carries no dot is zero;
* a closed sphere that carries exactly one dot may be removed from a dotted cobordism;
* a dotted cobordism with a component that carries two dots or more is zero;
* a dotted cobordism in which a tube joins two circles is the sum of the two dotted cobordisms
  in which the tube is cut and each circle is capped by a disk, one of the two new disks
  carrying one more dot: the first disk in one term, the second in the other.

Its objects are the smoothings with `k` boundary points, and its morphisms are the classes of the
formal combinations of dotted cobordisms.

Convention: coefficients lie in any commutative ring `R`, the integers giving the formal sums of the source; the cobordisms are un-embedded (Section 11.3, p.51), so a tube is any annulus in a dotted cobordism, cut out along its two boundary circles, and a component with more than two dots is zero as well.

See more: standard textbooks
See more: bar-natan-tangles-cobordisms p.51 -/
def Cob3Dotl (k : ℕ) : Type 1 := CategoryTheory.Quotient (dottedRel R k)
deriving Category, Preadditive

instance Cob3Dotl.instLinear : Linear R (Cob3Dotl R k) := dottedRel.instLinear R

end

/-- A smoothing as an object of `Cob3Dotl R k`: the category `Cob³•/l(B)` has the objects of the
category of dotted cobordisms, the smoothings.

See more: standard textbooks -/
noncomputable def Cob3Dotl.of (O : Smoothing k) : Cob3Dotl R k :=
  (CategoryTheory.Quotient.functor (dottedRel R k)).obj (Cob3Dot.freeOf R O)

/-- A dotted cobordism as a morphism of `Cob3Dotl R k`: the class of the dotted cobordism `C`
modulo the local relations, a morphism from the smoothing at its bottom to the smoothing at its
top.

See more: standard textbooks -/
noncomputable def Cob3Dotl.homMk {O O' : Smoothing k} (C : DottedCobordism O O') :
    Cob3Dotl.of R O ⟶ Cob3Dotl.of R O' :=
  (CategoryTheory.Quotient.functor (dottedRel R k)).map (Cob3Dot.freeMk R C)

/-- The smoothing that an object of `Cob3Dotl R k` stands for. -/
def Cob3Dotl.smoothing (X : Cob3Dotl R k) : Smoothing k := Cob3Dot.smoothing X.as

theorem Cob3Dotl.of_smoothing (X : Cob3Dotl R k) : Cob3Dotl.of R (Cob3Dotl.smoothing R X) = X :=
  rfl

theorem Cob3Dotl.homMk_id (O : Smoothing k) :
    Cob3Dotl.homMk R (DottedCobordism.id O) = 𝟙 (Cob3Dotl.of R O) :=
  (congrArg (fun f => (CategoryTheory.Quotient.functor (dottedRel R k)).map
      ((Free.embedding R (Cob3Dot k)).map f)) (Cob3Dot.homMk_id O)).trans
    ((congrArg (CategoryTheory.Quotient.functor (dottedRel R k)).map
      ((Free.embedding R (Cob3Dot k)).map_id _)).trans
      ((CategoryTheory.Quotient.functor (dottedRel R k)).map_id _))

theorem Cob3Dotl.homMk_comp {O O' O'' : Smoothing k} (C : DottedCobordism O O')
    (C' : DottedCobordism O' O'') :
    Cob3Dotl.homMk R C ≫ Cob3Dotl.homMk R C' = Cob3Dotl.homMk R (C.comp C') :=
  (((CategoryTheory.Quotient.functor (dottedRel R k)).map_comp _ _).symm.trans
    (congrArg (CategoryTheory.Quotient.functor (dottedRel R k)).map
      ((Free.embedding R (Cob3Dot k)).map_comp _ _).symm)).trans
    (congrArg (fun f => (CategoryTheory.Quotient.functor (dottedRel R k)).map
      ((Free.embedding R (Cob3Dot k)).map f)) (Cob3Dot.homMk_comp C C'))

/-- The quotient functor from the category of formal `R`-linear combinations of dotted
cobordisms between smoothings with `k` boundary points to `Cob3Dotl R k`: the identity on
smoothings, sending a formal combination of dotted cobordisms to its class modulo the local
relations. -/
noncomputable def Cob3Dotl.quotient (k : ℕ) : Free R (Cob3Dot k) ⥤ Cob3Dotl R k :=
  CategoryTheory.Quotient.functor (dottedRel R k)

/-- The quotient functor onto `Cob3Dotl R k` is additive. -/
instance Cob3Dotl.quotient_additive (k : ℕ) : (Cob3Dotl.quotient R k).Additive :=
  CategoryTheory.Quotient.functor_additive (dottedRel R k) (dottedRel_add R)

end BarNatan
