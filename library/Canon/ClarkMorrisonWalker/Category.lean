/-
The category of dotted disoriented cobordisms and its linear quotient by the local relations.
-/
import Canon.ClarkMorrisonWalker.Composition
import Canon.ClarkMorrisonWalker.Insertion
import Canon.ClarkMorrisonWalker.LocalPicture
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Quotient.Linear
import Mathlib.CategoryTheory.Quotient.Preadditive
import Mathlib.Data.Finsupp.SMul
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# The category of disoriented cobordisms modulo the local relations

Disoriented smoothings and surfaces up to homeomorphism relative to the boundary form a category.
Linear combinations of surfaces are taken modulo the relations of Bar-Natan away from the seams and
the seam relations with a parameter `ω`; the case of interest is `ω = i` over the Gaussian
integers.

## Main definitions

* `ClarkMorrisonWalker.DisorientedCobordism`: the morphisms, with their category.
* `ClarkMorrisonWalker.localRelations`: the relations in a ball.
* `ClarkMorrisonWalker.DisCob`: the linear category modulo the relations.
* `ClarkMorrisonWalker.DisCob.ofDegree`: the morphisms of one degree.
* `ClarkMorrisonWalker.gaussianI`: the unit `i` of the Gaussian integers.
-/

namespace ClarkMorrisonWalker

open CategoryTheory Sum

variable {S T U : DisorientedSmoothing}

/-- Homeomorphism relative to the boundary, as an equivalence of disoriented surfaces. -/
instance surfaceSetoid (S T : DisorientedSmoothing) : Setoid (DisorientedSurface S T) :=
  ⟨DisorientedSurface.IsHomeomorphic, DisorientedSurface.IsHomeomorphic.rfl',
    fun h => h.symm, fun h h' => h.trans h'⟩

/-- Gluing equivalent surfaces gives equivalent surfaces. -/
theorem surface_comp_congr {Y Y' : DisorientedSurface S T} (hY : Y ≈ Y')
    {Z Z' : DisorientedSurface T U} (hZ : Z ≈ Z') : Y.comp Z ≈ Y'.comp Z' :=
  DisorientedSurface.IsHomeomorphic.comp hY hZ

/-- The product glued below a surface leaves it unchanged up to equivalence. -/
theorem surface_product_comp (Y : DisorientedSurface S T) :
    (DisorientedSurface.product S).comp Y ≈ Y :=
  DisorientedSurface.isHomeomorphic_product_comp Y

/-- The product glued on a surface leaves it unchanged up to equivalence. -/
theorem surface_comp_product (Y : DisorientedSurface S T) :
    Y.comp (DisorientedSurface.product T) ≈ Y :=
  DisorientedSurface.isHomeomorphic_comp_product Y

/-- Gluing is associative up to equivalence. -/
theorem surface_comp_assoc {V : DisorientedSmoothing} (X : DisorientedSurface S T)
    (Y : DisorientedSurface T U) (Z : DisorientedSurface U V) :
    (X.comp Y).comp Z ≈ X.comp (Y.comp Z) :=
  DisorientedSurface.isHomeomorphic_comp_assoc X Y Z

/-- Equivalent surfaces have the same degree. -/
theorem surface_degree_congr {Y Y' : DisorientedSurface S T} (h : Y ≈ Y') :
    Y.degree = Y'.degree :=
  h.degree_eq

/-- A **disoriented cobordism**: a dotted disoriented surface up to homeomorphism relative to the
boundary.  The cobordisms from `S` to `T` are in bijection with the compact smooth surfaces bounded
by the two ends, with seams, fringes and dots, up to homeomorphism relative to the boundary, and
the composite is the class of the surface glued along the common end:
`ClarkMorrisonWalker.DisorientedCobordism.exists_equiv_smoothCobordism`.

See more: clark-morrison-walker-functoriality p.11 ; entries p.10269 ; bar-natan-tangles-cobordisms p.51
See more: clark-morrison-walker-functoriality p.61
See more: clark-morrison-walker-functoriality p.8
Convention: abstract (p.11), not embedded as in entries p.10269; closed smoothings (DisAb_0, p.61); piecewise oriented, opposite across seams (p.8); the whole may be unorientable, so Klein bottles occur, Lemma 2.1(4), as we formalise it, failing in Lean for p.8; dots (Bar-Natan §11.2), ℤ[i] lacking p.12's ½ to make them handles. -/
def DisorientedCobordism (S T : DisorientedSmoothing) : Type 1 :=
  Quotient (surfaceSetoid S T)

namespace DisorientedCobordism

/-- The cobordism of a surface. -/
def mk (Y : DisorientedSurface S T) : DisorientedCobordism S T :=
  Quotient.mk _ Y

/-- The composite: the second surface glued on top of the first. -/
noncomputable def comp (f : DisorientedCobordism S T) (g : DisorientedCobordism T U) :
    DisorientedCobordism S U :=
  Quotient.map₂ DisorientedSurface.comp
    (fun _ _ hf _ _ hg => surface_comp_congr hf hg) f g

/-- The category of disoriented cobordisms, before linearisation: objects are disoriented
smoothings, a morphism is one cobordism up to homeomorphism relative to the boundary, the product
is the identity and composition glues the second cobordism on top of the first. It is the category
of the compact smooth dotted disoriented surfaces up to such homeomorphisms, glued along common
ends: `ClarkMorrisonWalker.DisorientedCobordism.exists_equiv_hom`. Every disoriented smoothing is
that of a curve in the disc, so the category with such curves as objects is equivalent to it
(`ClarkMorrisonWalker.DiscCurve.isEquivalence_type`).

See more: clark-morrison-walker-functoriality p.11 ; clark-morrison-walker-functoriality p.61 ; entries p.10269
Convention: objects closed smoothings (DisAb_0, p.61), a morphism one dotted abstract surface (p.11) before linear combinations, the second glued on top; abstract surfaces forget how circles lie in the disc, so a disorientation number (Lemma 4.4) is read in either orientation of its circle. -/
noncomputable instance category : Category.{1} DisorientedSmoothing where
  Hom := DisorientedCobordism
  id S := mk (DisorientedSurface.product S)
  comp := comp
  id_comp f := Quotient.inductionOn f fun Y =>
    Quotient.sound (surface_product_comp Y)
  comp_id f := Quotient.inductionOn f fun Y =>
    Quotient.sound (surface_comp_product Y)
  assoc f g h := Quotient.inductionOn₃ f g h fun X Y Z =>
    Quotient.sound (surface_comp_assoc X Y Z)

/-- The Euler characteristic less twice the number of dots. -/
noncomputable def degree : DisorientedCobordism S T → ℤ :=
  Quotient.lift DisorientedSurface.degree fun _ _ => surface_degree_congr

end DisorientedCobordism

/-- A combination of pictures in a ball, each from the same curves to nothing. -/
abbrev LocalCombination (R : Type) [CommRing R] : Type 1 :=
  Σ M : DisorientedSmoothing, DisorientedSurface M DisorientedSmoothing.empty →₀ R

open LocalPicture in
/-- The **local relations** of dotted disoriented cobordisms with parameter `ω`, each set to zero.
With two invertible they span what the source's relations without dots span, a dot being half a
handle and genus three zero: `ClarkMorrisonWalker.HalvedHandles.relationSpan_eq`.

* Away from the seams, as in Bar-Natan's dotted theory: a sphere is `0`, a sphere with one dot is
  `1`, two dots in one region are `0`, and a tube is the sum of the two ways of putting one dot on
  its two compressed halves.  A closed surface of genus three, whose value Clark, Morrison and
  Walker leave to the reader, is thereby `0`, as in the original theory.
* A small closed seam around a disc is `ω` if its fringe points into the disc, `ω⁻¹` if out of it.
* Two seams with fringes facing each other are `ω⁻¹` times their reconnection.
* A dot crossing a seam from the side of the fringe costs `ω⁻²`.

Without the relation of two dots they span what the source's undotted relations span, where two is
invertible and a dot is half a handle
(`FurtherTheory.UnevaluatedGenusThree.relationSpan_eq_halved`).

See more: clark-morrison-walker-functoriality p.9 ; bar-natan-tangles-cobordisms p.51 ; entries p.10269
Convention: the entry's, closed pictures, any ring, unit ω for i: two dots 0, so genus three 0 (original theory, CMW p.14; not Lemma 2.1(1) past one handle, nor (2) past tori, both true without it); dotted sphere seamless; a dot crosses a seam from its fringe side at ω⁻², -1 at ω = i, as half a handle does. -/
noncomputable def localRelations (R : Type) [CommRing R] (ω : Rˣ) : Set (LocalCombination R) :=
  {⟨DisorientedSmoothing.empty, Finsupp.single sphere 1⟩,
    ⟨DisorientedSmoothing.empty, Finsupp.single (sphere.withDots fun _ => 1) 1 -
      Finsupp.single (DisorientedSurface.product _) 1⟩,
    ⟨DisorientedSmoothing.ofCircles Unit, Finsupp.single (disc.withDots fun _ => 2) 1⟩,
    ⟨DisorientedSmoothing.ofCircles Bool, Finsupp.single tube 1 -
      Finsupp.single (discPair.withDots fun r : Bool => if r then 1 else 0) 1 -
      Finsupp.single (discPair.withDots fun r : Bool => if r then 0 else 1) 1⟩,
    ⟨DisorientedSmoothing.ofCircles Unit,
      Finsupp.single (seamDisc true) 1 - Finsupp.single disc (ω : R)⟩,
    ⟨DisorientedSmoothing.ofCircles Unit,
      Finsupp.single (seamDisc false) 1 - Finsupp.single disc ((ω⁻¹ : Rˣ) : R)⟩,
    ⟨fourMarks, Finsupp.single facingSeams 1 - Finsupp.single turnedSeams ((ω⁻¹ : Rˣ) : R)⟩,
    ⟨DisorientedSmoothing.ofCircles Unit,
      Finsupp.single ((seamDisc true).withDots fun r : Bool => if r then 1 else 0) 1 -
        Finsupp.single ((seamDisc true).withDots fun r : Bool => if r then 0 else 1)
          (((ω⁻¹ : Rˣ) : R) ^ 2)⟩,
    ⟨DisorientedSmoothing.ofCircles Unit,
      Finsupp.single ((seamDisc false).withDots fun r : Bool => if r then 0 else 1) 1 -
        Finsupp.single ((seamDisc false).withDots fun r : Bool => if r then 1 else 0)
          (((ω⁻¹ : Rˣ) : R) ^ 2)⟩}

section linear

variable {R : Type} [CommRing R]

/-- A combination of pictures set beside the product on the rest of the curves. -/
noncomputable def glueRelation (T : DisorientedSmoothing) (r : LocalCombination R) :
    Free.of R (T.disjointUnion r.1) ⟶ Free.of R T :=
  r.2.mapDomain fun P => DisorientedCobordism.mk (P.insertPicture T)

variable (rels : Set (LocalCombination R))

/-- What vanishes modulo the relations: the span of the relations put anywhere into cobordisms. -/
noncomputable def relationSpan (X Y : Free R DisorientedSmoothing) : Submodule R (X ⟶ Y) :=
  Submodule.span R {z | ∃ r ∈ rels, ∃ (T : DisorientedSmoothing)
    (f : X ⟶ Free.of R (T.disjointUnion r.1)) (g : Free.of R T ⟶ Y),
      z = f ≫ glueRelation T r ≫ g}

variable {rels} {X Y Z : Free R DisorientedSmoothing}

/-- A vanishing combination after any combination vanishes. -/
theorem comp_mem_relationSpan (f : X ⟶ Y) {z : Y ⟶ Z} (hz : z ∈ relationSpan rels Y Z) :
    f ≫ z ∈ relationSpan rels X Z := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨r, hr, T, a, b, rfl⟩ := hz
    exact Submodule.subset_span ⟨r, hr, T, f ≫ a, b, by simp⟩
  | zero => simp
  | add a b _ _ ha hb => rw [Preadditive.comp_add]; exact add_mem ha hb
  | smul c a _ ha => rw [Linear.comp_smul]; exact Submodule.smul_mem _ c ha

/-- A vanishing combination before any combination vanishes. -/
theorem mem_relationSpan_comp {z : X ⟶ Y} (hz : z ∈ relationSpan rels X Y) (g : Y ⟶ Z) :
    z ≫ g ∈ relationSpan rels X Z := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨r, hr, T, a, b, rfl⟩ := hz
    exact Submodule.subset_span ⟨r, hr, T, a, b ≫ g, by simp⟩
  | zero => simp
  | add a b _ _ ha hb => rw [Preadditive.add_comp]; exact add_mem ha hb
  | smul c a _ ha => rw [Linear.smul_comp]; exact Submodule.smul_mem _ c ha

variable (ω : Rˣ)

/-- Two combinations of cobordisms are equal modulo the relations. With two invertible the relations
are those of the source without dots, a dot being half a handle on a disc:
`ClarkMorrisonWalker.HalvedHandles.relationRel_iff`.

See more: clark-morrison-walker-functoriality p.9 ; entries p.10269 ; bar-natan-tangles-cobordisms p.51
Convention: sources differ: taken are the dotted relations of entries p.10269 (Bar-Natan §11.2) with Figure 4's seam relations, over any ring and unit ω; with 2 invertible a dot is half a handle, (2.1) of CMW p.12 holds, genus three is zero (the original theory, p.14); a relation acts beside further curves. -/
def relationRel : HomRel (Free R DisorientedSmoothing) := fun X Y f g =>
  f - g ∈ relationSpan (localRelations R ω) X Y

instance congruence_relationRel : Congruence (relationRel ω) where
  equivalence :=
    { refl := fun f => by simp [relationRel]
      symm := fun h => by simpa [relationRel] using neg_mem h
      trans := fun h h' => by simpa [relationRel] using add_mem h h' }
  comp_left f g g' h := by
    show f ≫ g - f ≫ g' ∈ _
    rw [← Preadditive.comp_sub]; exact comp_mem_relationSpan f h
  comp_right g h := by
    show _ ≫ g - _ ≫ g ∈ _
    rw [← Preadditive.sub_comp]; exact mem_relationSpan_comp h g

/-- Equality modulo the relations respects sums. -/
theorem relationRel_add ⦃X Y : Free R DisorientedSmoothing⦄ (f₁ f₂ g₁ g₂ : X ⟶ Y)
    (h : relationRel ω f₁ f₂) (h' : relationRel ω g₁ g₂) :
    relationRel ω (f₁ + g₁) (f₂ + g₂) := by
  simpa [relationRel, add_sub_add_comm] using add_mem h h'

/-- Equality modulo the relations respects scalars. -/
theorem relationRel_smul (a : R) ⦃X Y : Free R DisorientedSmoothing⦄ (f₁ f₂ : X ⟶ Y)
    (h : relationRel ω f₁ f₂) : relationRel ω (a • f₁) (a • f₂) := by
  simpa [relationRel, smul_sub] using Submodule.smul_mem _ a h

end linear

/-- The **disoriented cobordism category** of links over `R` with parameter `ω`: the objects are
disoriented smoothings, which have no end points, the morphisms formal linear combinations of dotted
disoriented cobordisms modulo the local relations put into any ball, and composition glues surfaces,
extended bilinearly.  With end points on the boundary of the disc the same relations give the
categories `FurtherTheory.TangleCob`; without end points these are equivalent to this one
(`FurtherTheory.TangleCob.isEquivalence_closed`).

The surfaces that respect the directions of the disc, as all in the disc times an interval do, make
the category `DiscCob` of smoothings in the disc, in which, over the Gaussian integers with `ω = i`,
two disoriented circles are isomorphic exactly if their disorientation numbers agree
(`FurtherTheory.DiscCob.nonempty_iso_iff`).  Between smoothings of link diagrams these surfaces span
all morphisms (`FurtherTheory.DiscCob.map_forget_bijective`).

See more: clark-morrison-walker-functoriality p.61 ; clark-morrison-walker-functoriality p.11 ; entries p.10269 ; bar-natan-tangles-cobordisms p.51
Convention: the setting of links, DisAb_0 (p.61, no boundary points), dotted (entries p.10269, Bar-Natan §11.2), as ℤ[i] lacks ½: any ring, unit ω; with ½ it is p.12's (2.1) and genus three zero (original theory, p.14, not unevaluated). Abstract surfaces (p.11) forget the disc; shifts sit beside objects. -/
def DisCob (R : Type) [CommRing R] (ω : Rˣ) : Type 1 :=
  CategoryTheory.Quotient (relationRel ω)

namespace DisCob

variable {R : Type} [CommRing R] {ω : Rˣ}

noncomputable instance : Category (DisCob R ω) :=
  CategoryTheory.Quotient.category _

noncomputable instance : Preadditive (DisCob R ω) :=
  CategoryTheory.Quotient.preadditive _ (relationRel_add _)

/-- The class of formal combinations. -/
noncomputable def classFunctor (R : Type) [CommRing R] (ω : Rˣ) :
    Free R DisorientedSmoothing ⥤ DisCob R ω :=
  CategoryTheory.Quotient.functor _

instance : (classFunctor R ω).Additive :=
  CategoryTheory.Quotient.functor_additive _ (relationRel_add _)

noncomputable instance : Linear R (DisCob R ω) :=
  letI : Preadditive (CategoryTheory.Quotient (relationRel ω)) :=
    CategoryTheory.Quotient.preadditive _ (relationRel_add ω)
  haveI := CategoryTheory.Quotient.functor_additive (relationRel ω)
    (relationRel_add ω)
  CategoryTheory.Quotient.linear R (relationRel ω)
    (relationRel_smul ω)

/-- A smoothing as an object. -/
noncomputable def of (S : DisorientedSmoothing) : DisCob R ω :=
  (classFunctor R ω).obj (Free.of R S)

/-- The smoothing of an object. -/
def smoothing (X : DisCob R ω) : DisorientedSmoothing :=
  CategoryTheory.Quotient.as (C := Free R DisorientedSmoothing) X

/-- The class of a cobordism. -/
noncomputable def ofCobordism (f : DisorientedCobordism S T) :
    (of S : DisCob R ω) ⟶ of T :=
  (classFunctor R ω).map (Finsupp.single f 1 : Free.of R S ⟶ Free.of R T)

/-- The class of a surface. -/
noncomputable def ofSurface (Y : DisorientedSurface S T) : (of S : DisCob R ω) ⟶ of T :=
  ofCobordism (DisorientedCobordism.mk Y)

/-- Classes compose as surfaces are glued. -/
theorem ofCobordism_comp (f : DisorientedCobordism S T) (g : DisorientedCobordism T U) :
    (ofCobordism f : (of S : DisCob R ω) ⟶ of T) ≫ ofCobordism g = ofCobordism (f.comp g) := by
  refine ((classFunctor R ω).map_comp _ _).symm.trans (congrArg _ ?_)
  refine (Free.single_comp_single R DisorientedSmoothing f g 1 1).trans ?_
  rw [one_mul]
  rfl

/-- The class of the product is the identity. -/
theorem ofSurface_product :
    (ofSurface (DisorientedSurface.product S) : (of S : DisCob R ω) ⟶ of S) = 𝟙 _ :=
  (classFunctor R ω).map_id (Free.of R S)

variable (R ω) in
/-- The morphisms of degree `n`: combinations of cobordisms whose Euler characteristic less twice
their dots is `n`. Every morphism is in exactly one way a sum of such ones
(`ClarkMorrisonWalker.DisCob.isInternal_ofDegree`). If two is invertible, they are the combinations
of the smooth surfaces without dots whose Euler characteristic is `n`, the source's grading
(`ClarkMorrisonWalker.DisCob.ofDegree_eq_span_eulerCharacteristic`).

See more: clark-morrison-walker-functoriality p.14 ; clark-morrison-walker-functoriality p.61 ; bar-natan-tangles-cobordisms p.51
Convention: p.14's grading for links (p.61: k = 0), a dot of degree -2 (Bar-Natan §11.2). Shifts only translate it: the part of degree d from q^{m₁}S to q^{m₂}T is `ofDegree` of d + m₁ - m₂, which is how `IsHomogeneous` uses it. -/
noncomputable def ofDegree (n : ℤ) (S T : DisorientedSmoothing) :
    Submodule R ((of S : DisCob R ω) ⟶ of T) :=
  Submodule.span R {z | ∃ f : DisorientedCobordism S T, f.degree = n ∧ z = ofCobordism f}

end DisCob

/-- The unit `i` of the Gaussian integers. Its square is `-1`
(`ClarkMorrisonWalker.CyclicClosure.gaussianI_sq`), as the source asks of a primitive fourth root of
unity `ω`. Every such root of unity `ω` in a commutative ring is the image of `i` under a
homomorphism from the Gaussian integers (`Export.exists_ringHom_gaussianI`), so that this is the
general case.

See more: clark-morrison-walker-functoriality p.9 -/
def gaussianI : GaussianIntˣ :=
  ⟨⟨0, 1⟩, ⟨0, -1⟩, by decide, by decide⟩

end ClarkMorrisonWalker
