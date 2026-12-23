/-
Dotted cobordisms embedded in a cylinder, modulo the local relations.
-/
import Canon.Khovanov.Mutation.Embedded
import Canon.Lemmas.RibbonGraph.Surface.RelatorQuotient

/-!
# Embedded dotted cobordisms

Let `P` be a finite set of points of the unit circle and `R` a commutative ring.  This file defines
the category of dotted cobordisms over `R` as Bar-Natan does, with cobordisms that are embedded in
the cylinder over the disc: its objects are the curves in the disc with boundary `P`, and its
morphisms are the combinations of isotopy classes of surfaces with dots, modulo local relations.

## Main definitions

* `BarNatan.EmbeddedCob3Dotl R P`: the category, which is linear over `R`.
* `BarNatan.EmbeddedCob3Dotl.homMk`: a surface with dots as a morphism.

## Main results

* `EmbeddedCob3Dotl.homMk_eq_zero`, `EmbeddedCob3Dotl.homMk_eq_of_sphere`,
  `EmbeddedCob3Dotl.homMk_eq_zero_of_two_dots`, `EmbeddedCob3Dotl.homMk_eq_add`: the relations.
* `BarNatan.EmbeddedCob3Dotl.mem_span_homMk`: the surfaces span the morphisms.

## See more

* D. Bar-Natan, *Khovanov's homology for tangles and cobordisms*, Sections 4 and 11.2
-/

open CategoryTheory Set ComparisonTheorems.WehrliEmbedded FurtherNotions.AnnularCobordism RibbonGraphB

noncomputable section

namespace BarNatan

variable (R : Type) [CommRing R] {P : Set ℂ}

/-- The isotopy class of a surface with dots, as a formal combination with coefficients in `R`. -/
def embeddedMk {O O' : Curve P} (X : DecoratedCobordism P O.1 O'.1) : Free.of R O ⟶ Free.of R O' :=
  (Free.embedding R (Curve P)).map (Quotient.mk _ X : IsotopyClass O O')

/-- The formal combinations of surfaces with dots from `O` to `O'` that the local relations set to
zero.  Each relation changes a surface in a ball inside the cylinder. -/
def embeddedGen (O O' : Curve P) : Set (Free.of R O ⟶ Free.of R O') :=
  {x | ∃ e, IsBall e ∧
    ((∃ X, X.LooksLike e sphere ∅ ∧ x = embeddedMk R X) ∨
      (∃ X Y p, X.LooksLike e sphere {p} ∧ Y.LooksLike e ∅ ∅ ∧ X.AgreeOff Y e ∧
        x = embeddedMk R X - embeddedMk R Y) ∨
      (∃ X p q, p ≠ q ∧ X.LooksLike e {q | q.2 = 0} {p, q} ∧ x = embeddedMk R X) ∨
      ∃ X Y Z p q, 0 < p.2 ∧ q.2 < 0 ∧ X.LooksLike e neck ∅ ∧ Y.LooksLike e caps {p} ∧
        Z.LooksLike e caps {q} ∧ X.AgreeOff Y e ∧ X.AgreeOff Z e ∧
        x = embeddedMk R X - (embeddedMk R Y + embeddedMk R Z))}

/-- The local relations between surfaces with dots, for all pairs of curves. -/
def embeddedRelators (P : Set ℂ) : Set (Σ O O' : Curve P, (Free.of R O ⟶ Free.of R O')) :=
  {x | x.2.2 ∈ embeddedGen R x.1 x.2.1}

/-- Two formal combinations are related when their difference is a combination of local relations
with surfaces below and above them. -/
def embeddedRel (P : Set ℂ) : HomRel (Free R (Curve P)) :=
  relatorRel R (Free.of R) (embeddedRelators R P)

instance embeddedRel.instCongruence : Congruence (embeddedRel R P) :=
  relatorRel_congruence R _ _

instance embeddedRel.instPreadditive : Preadditive (CategoryTheory.Quotient (embeddedRel R P)) :=
  Quotient.preadditive _ fun _ _ f₁ f₂ g₁ g₂ h h' => relatorRel_add R _ _ f₁ f₂ g₁ g₂ h h'

instance embeddedRel.functor_additive :
    (CategoryTheory.Quotient.functor (embeddedRel R P)).Additive :=
  Quotient.functor_additive _ fun _ _ f₁ f₂ g₁ g₂ h h' => relatorRel_add R _ _ f₁ f₂ g₁ g₂ h h'

instance embeddedRel.instLinear : Linear R (CategoryTheory.Quotient (embeddedRel R P)) :=
  Quotient.linear R (embeddedRel R P) fun a _ _ f g h => relatorRel_smul R _ _ a f g h

/-- The category of **embedded dotted cobordisms** with boundary points `P`, a finite set of points
of the unit circle, over the commutative ring `R`.  Its objects are the compact curves in the closed
unit disc that are properly embedded with boundary `P`.  Its morphisms are the formal combinations
over `R` of surfaces with finitely many dots, embedded in the cylinder over the disc and regarded up
to isotopies that fix the boundary of the cylinder, modulo the four local relations:

* a surface with a sphere without dots is zero;
* a sphere with one dot may be left out;
* a surface with two dots on one sheet is zero;
* a neck may be cut: a surface with a tube is the sum of the two surfaces in which the tube is
  replaced by two discs, one of the two discs carrying a dot.

Each relation holds in every ball inside the cylinder.  Cobordisms are read upwards, while Bar-Natan
reads them downwards: the composite of two cobordisms is the second one placed atop the first. -/
def EmbeddedCob3Dotl (P : Set ℂ) : Type := CategoryTheory.Quotient (embeddedRel R P)
deriving Category, Preadditive

instance EmbeddedCob3Dotl.instLinear : Linear R (EmbeddedCob3Dotl R P) := embeddedRel.instLinear R

namespace EmbeddedCob3Dotl

/-- The curve that an object is. -/
def curve {R : Type} [CommRing R] (O : EmbeddedCob3Dotl R P) : Curve P := O.as

variable {R} {O O' O₁ O₂ O₃ : EmbeddedCob3Dotl R P}

/-- A surface with dots as a morphism. -/
def homMk (X : DecoratedCobordism P O.curve.1 O'.curve.1) : O ⟶ O' :=
  (CategoryTheory.Quotient.functor (embeddedRel R P)).map (embeddedMk R X)

/-- Isotopic surfaces are the same morphism. -/
theorem homMk_eq_of_isotopic {X Y : DecoratedCobordism P O.curve.1 O'.curve.1} (h : X.Isotopic Y) :
    homMk (R := R) X = homMk Y :=
  congrArg (fun c : IsotopyClass O.curve O'.curve =>
    (CategoryTheory.Quotient.functor (embeddedRel R P)).map ((Free.embedding R (Curve P)).map c))
    (Quotient.sound h)

/-- The identity is the curtain over the curve. -/
theorem homMk_id (O : EmbeddedCob3Dotl R P) : homMk (.id O.curve.2) = 𝟙 O :=
  (Free.embedding R (Curve P) ⋙ CategoryTheory.Quotient.functor (embeddedRel R P)).map_id O.as

/-- Morphisms are composed by placing one surface atop the other. -/
theorem homMk_comp (X : DecoratedCobordism P O₁.curve.1 O₂.curve.1)
    (Y : DecoratedCobordism P O₂.curve.1 O₃.curve.1) :
    homMk (R := R) X ≫ homMk Y = homMk (X.comp Y) :=
  ((Free.embedding R (Curve P) ⋙ CategoryTheory.Quotient.functor (embeddedRel R P)).map_comp
    (X := O₁.as) (Y := O₂.as) (Z := O₃.as) (Quotient.mk _ X) (Quotient.mk _ Y)).symm

/-- The combinations of the local relations are zero. -/
theorem map_eq_zero {O O' : Curve P} {x : Free.of R O ⟶ Free.of R O'}
    (hx : x ∈ embeddedGen R O O') :
    (CategoryTheory.Quotient.functor (embeddedRel R P)).map x = 0 := by
  have h : embeddedRel R P x 0 := by
    have := mem_relatorIdeal R (Free.of R) (embeddedRelators R P) (r := ⟨_, _, x⟩) hx
    rwa [← sub_zero x] at this
  exact (CategoryTheory.Quotient.sound _ h).trans (Functor.map_zero _ _ _)

variable {e : ℂ × ℝ → ℂ × ℝ} {X Y Z : DecoratedCobordism P O.curve.1 O'.curve.1} {p q : ℂ × ℝ}

/-- A surface with a sphere without dots is zero. -/
theorem homMk_eq_zero (he : IsBall e) (hX : X.LooksLike e sphere ∅) : homMk (R := R) X = 0 :=
  map_eq_zero ⟨e, he, .inl ⟨X, hX, rfl⟩⟩

/-- A sphere with one dot may be left out. -/
theorem homMk_eq_of_sphere (he : IsBall e) (hX : X.LooksLike e sphere {p})
    (hY : Y.LooksLike e ∅ ∅) (h : X.AgreeOff Y e) : homMk (R := R) X = homMk Y := by
  have h0 := map_eq_zero (R := R) ⟨e, he, .inr (.inl ⟨X, Y, p, hX, hY, h, rfl⟩)⟩
  rw [Functor.map_sub, sub_eq_zero] at h0
  exact h0

/-- A surface with two dots on one sheet is zero. -/
theorem homMk_eq_zero_of_two_dots (he : IsBall e) (hpq : p ≠ q)
    (hX : X.LooksLike e {q | q.2 = 0} {p, q}) : homMk (R := R) X = 0 :=
  map_eq_zero ⟨e, he, .inr (.inr (.inl ⟨X, p, q, hpq, hX, rfl⟩))⟩

/-- A neck may be cut. -/
theorem homMk_eq_add (he : IsBall e) (hp : 0 < p.2) (hq : q.2 < 0) (hX : X.LooksLike e neck ∅)
    (hY : Y.LooksLike e caps {p}) (hZ : Z.LooksLike e caps {q}) (hXY : X.AgreeOff Y e)
    (hXZ : X.AgreeOff Z e) : homMk (R := R) X = homMk Y + homMk Z := by
  have h0 := map_eq_zero (R := R)
    ⟨e, he, .inr (.inr (.inr ⟨X, Y, Z, p, q, hp, hq, hX, hY, hZ, hXY, hXZ, rfl⟩))⟩
  rw [Functor.map_sub, Functor.map_add, sub_eq_zero] at h0
  exact h0

/-- Every morphism is a combination of surfaces with dots. -/
theorem mem_span_homMk (f : O ⟶ O') : f ∈ Submodule.span R (range (homMk (R := R) (O := O))) := by
  let F := CategoryTheory.Quotient.functor (embeddedRel R P)
  obtain ⟨g, rfl⟩ := F.map_surjective f
  induction g using Finsupp.induction_linear with
  | zero => exact (F.map_zero O.as O'.as).symm ▸ zero_mem _
  | add g h hg hh => exact (F.map_add (f := g) (g := h)).symm ▸ add_mem hg hh
  | single c r =>
    obtain ⟨X, rfl⟩ := Quotient.exists_rep c
    have h : r • embeddedMk R X = Finsupp.single (Quotient.mk _ X) r := Finsupp.smul_single_one _ r
    exact h ▸ Submodule.smul_mem _ r (Submodule.subset_span (mem_range_self X))

end EmbeddedCob3Dotl

end BarNatan
