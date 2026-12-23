import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
import Mathlib.RingTheory.FinitePresentation

universe u

open CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace AlgebraicGeometry

/-- A pointed `Spec R`-scheme `e : Spec R → E` is an elliptic curve over `R` when `E → Spec R` is
proper, smooth of relative dimension one, and has geometrically connected fibres, and `E` admits a
group law (a group object over `Spec R`) with unit `e`.
See more: Lurie, Elliptic Cohomology II: Orientations, §7, unnumbered, prose (p. 275).
Catalogue: ht-con-moduli-of-elliptic-curves. -/
def IsEllipticCurve (R : CommRingCat.{u}) : ObjectProperty (Under (𝟙_ (Over (Spec R)))) :=
  fun E => IsProper E.right.hom ∧ SmoothOfRelativeDimension 1 E.right.hom ∧
    GeometricallyConnected E.right.hom ∧ ∃ g : GrpObj E.right, g.one = E.hom

/-- `Ell(R)`: the category of elliptic curves over the commutative ring `R`. Its morphisms are
maps of `R`-schemes that carry the zero section to the zero section.
See more: Lurie, Elliptic Cohomology II: Orientations, §7, unnumbered, prose (p. 275).
Catalogue: ht-con-moduli-of-elliptic-curves. -/
abbrev EllipticCurve (R : CommRingCat.{u}) : Type (u + 1) := (IsEllipticCurve R).FullSubcategory

/-- `Ell(R)^≅`: the underlying groupoid of `Ell(R)`, with the same curves and only the isomorphisms
between them.
See more: Lurie, Elliptic Cohomology II: Orientations, §7, unnumbered, prose (p. 275).
Catalogue: ht-con-moduli-of-elliptic-curves. -/
abbrev EllipticCurveGroupoid (R : CommRingCat.{u}) : Type (u + 1) := Core (EllipticCurve R)

namespace EllipticCurve

variable {R : CommRingCat.{u}}

/-- The group law of an elliptic curve, with unit the zero section. It is chosen from the
existence clause, and it is unique by rigidity.
See more: Lurie, Elliptic Cohomology II: Orientations, §7, unnumbered, prose (p. 275).
Catalogue: ht-con-moduli-of-elliptic-curves. -/
@[instance_reducible]
noncomputable def grpObj (E : EllipticCurve R) : GrpObj E.obj.right :=
  Classical.choose E.property.2.2.2

open scoped MonObj in
/-- The `T`-points of the formal group `Ê`: those `x : T → E` over `Spec R` that equal the
identity at every field-valued point `Spec K → T`. This is the subgroup of `E(T)` of points
mapping `|T|` into the zero section.
See more: Lurie, Elliptic Cohomology II: Orientations, §7, unnumbered, prose (p. 276).
Catalogue: ht-con-formal-group-of-an-elliptic-curve-2. -/
noncomputable def formalPoints (E : EllipticCurve R) (T : Over (Spec R)) :
    letI := E.grpObj; Subgroup (T ⟶ E.obj.right) :=
  letI := E.grpObj
  { carrier := {x | ∀ (K : Type u) [Field K] (s : Spec (.of K) ⟶ Spec R) (k : Over.mk s ⟶ T),
      k ≫ x = 1}
    one_mem' := fun K _ s k => MonObj.comp_one k
    mul_mem' := fun {x y} hx hy K _ s k => by rw [MonObj.comp_mul, hx K s k, hy K s k, mul_one]
    inv_mem' := fun {x} hx K _ s k => by rw [GrpObj.comp_inv, hx K s k, inv_one] }

open scoped MonObj in
/-- `Ê`: the formal group of `E`, the completion of `E` at its zero section. It is the functor
`T ↦ Ê(T)` on `R`-schemes, with values in groups.
See more: Lurie, Elliptic Cohomology II: Orientations, §7, unnumbered, prose (p. 276).
Catalogue: ht-con-formal-group-of-an-elliptic-curve-2. -/
noncomputable def formalGroup (E : EllipticCurve R) : (Over (Spec R))ᵒᵖ ⥤ GrpCat.{u} :=
  letI := E.grpObj
  { obj T := GrpCat.of (E.formalPoints T.unop)
    map {T T'} f := GrpCat.ofHom
      { toFun x := ⟨f.unop ≫ x.1, fun K _ s k => by
          rw [← Category.assoc]; exact x.2 K s (k ≫ f.unop)⟩
        map_one' := Subtype.ext (MonObj.comp_one _)
        map_mul' x y := Subtype.ext (MonObj.comp_mul _ _ _) }
    map_id _ := GrpCat.ext fun x => Subtype.ext (Category.id_comp x.1)
    map_comp f g := GrpCat.ext fun x => Subtype.ext (Category.assoc g.unop f.unop x.1) }

/-- An elliptic curve over some commutative ring: an object `(R, E)` of the total category of
`R ↦ Ell(R)`.
See more: Lurie, Elliptic Cohomology II: Orientations, §7, unnumbered, prose (p. 276).
Catalogue: ht-con-site-presenting-the-tale-topos-of-the-moduli-stack-of-ellipt. -/
structure Total where
  /-- The base ring. -/
  R : CommRingCat.{u}
  /-- The elliptic curve over `R`. -/
  E : EllipticCurve R

/-- A morphism `(R, E) → (R', E')`: a ring map `R' → R` and a map `σ : E → E'` over
`Spec R → Spec R'` whose square is a pullback (`E ≅ Spec R ×_{Spec R'} E'`) and which carries the
zero section into the zero section.
See more: Lurie, Elliptic Cohomology II: Orientations, §7, unnumbered, prose (p. 276).
Catalogue: ht-con-site-presenting-the-tale-topos-of-the-moduli-stack-of-ellipt. -/
@[ext]
structure Total.Hom (X Y : Total.{u}) where
  /-- The ring map `R' → R`. -/
  ring : Y.R ⟶ X.R
  /-- The map of curves `σ : E → E'`. -/
  map : X.E.obj.right.left ⟶ Y.E.obj.right.left
  isPullback : IsPullback map X.E.obj.right.hom Y.E.obj.right.hom (Spec.map ring)
  zero_comp : X.E.obj.hom.left ≫ map = Spec.map ring ≫ Y.E.obj.hom.left

/-- The category of elliptic curves over varying rings, with cartesian zero-preserving morphisms.
See more: Lurie, Elliptic Cohomology II: Orientations, §7, unnumbered, prose (p. 276).
Catalogue: ht-con-site-presenting-the-tale-topos-of-the-moduli-stack-of-ellipt. -/
instance : Category Total.{u} where
  Hom := Total.Hom
  id X := ⟨𝟙 _, 𝟙 _, by rw [Spec.map_id]; exact IsPullback.id_horiz _, by
    simp only [Over.tensorUnit_left, Category.comp_id, Spec.map_id, Category.id_comp]⟩
  comp f g := ⟨g.ring ≫ f.ring, f.map ≫ g.map,
    by rw [Spec.map_comp]; exact f.isPullback.paste_horiz g.isPullback,
    by simp only [Spec.map_comp, Category.assoc]; rw [reassoc_of% f.zero_comp, g.zero_comp]⟩
  id_comp _ := by ext <;> simp only [Category.comp_id, Category.id_comp]
  comp_id _ := by ext <;> simp only [Category.comp_id, Category.id_comp]
  assoc _ _ _ := by
    ext <;> simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, Category.assoc]

/-- The map from `Spec R` to the moduli stack `M_Ell` given by the curve `E` is étale: `R` is
finitely presented over `ℤ`, and for every square-zero thickening `q : (B, E_B) → (A, E_A)`
(ring map `A → B` surjective with square-zero kernel) and every `g : (B, E_B) → (R, E)`, there is
a unique `h : (A, E_A) → (R, E)` with `q ≫ h = g`.
See more: Lurie, Elliptic Cohomology II: Orientations, §7, unnumbered, prose (p. 276).
Catalogue: ht-con-site-presenting-the-tale-topos-of-the-moduli-stack-of-ellipt. -/
def IsEtaleClassified : ObjectProperty Total.{u} := fun X =>
  Algebra.FinitePresentation ℤ X.R ∧
    ∀ ⦃A B : Total.{u}⦄ (q : B ⟶ A), Function.Surjective q.ring.hom →
      RingHom.ker q.ring.hom ^ 2 = ⊥ → ∀ g : B ⟶ X, ∃! h : A ⟶ X, q ≫ h = g

/-- The category `U`: pairs `(R, E)` with `E` classified by an étale map `Spec R → M_Ell`, and
morphisms the zero-section-preserving pullback diagrams.
See more: Lurie, Elliptic Cohomology II: Orientations, §7, unnumbered, prose (p. 276).
Catalogue: ht-con-site-presenting-the-tale-topos-of-the-moduli-stack-of-ellipt. -/
abbrev EtaleSite : Type (u + 1) := IsEtaleClassified.{u}.FullSubcategory

/-- The étale covering families on `U`: `{(R_α, E_α) → (R, E)}` covers when
`⊔ Spec R_α → Spec R` is surjective.
See more: Lurie, Elliptic Cohomology II: Orientations, §7, unnumbered, prose (p. 276).
Catalogue: ht-con-site-presenting-the-tale-topos-of-the-moduli-stack-of-ellipt. -/
def etalePrecoverage : Precoverage EtaleSite.{u} where
  coverings X := {P | ∀ p : Spec X.obj.R, ∃ (Y : EtaleSite.{u}) (f : Y ⟶ X),
    P f ∧ p ∈ Set.range (Spec.map f.hom.ring)}

/-- The Grothendieck topology on `U` generated by the étale covering families. `Shv_Set(U)`
presents the étale topos of `M_Ell`.
See more: Lurie, Elliptic Cohomology II: Orientations, §7, unnumbered, prose (p. 276).
Catalogue: ht-con-site-presenting-the-tale-topos-of-the-moduli-stack-of-ellipt. -/
abbrev etaleTopology : GrothendieckTopology EtaleSite.{u} :=
  etalePrecoverage.toGrothendieck

/-- The structure sheaf `O_{M_Ell}` on `U`, given by `O(R, E) = R`; a morphism acts by its ring
map.
See more: Lurie, Elliptic Cohomology II: Orientations, §7, unnumbered, prose (p. 276).
Catalogue: ht-def-structure-sheaf-of-the-moduli-stack-of-elliptic-curves. -/
def structurePresheaf : EtaleSite.{u}ᵒᵖ ⥤ CommRingCat.{u} where
  obj X := X.unop.obj.R
  map f := f.unop.hom.ring
  map_id _ := rfl
  map_comp _ _ := rfl

end EllipticCurve

end AlgebraicGeometry

end
