import Canon.AlgebraicGeometry.Prestack.Basic
import Canon.AlgebraicGeometry.Prestack.Morphism
import Canon.AlgebraicGeometry.Prestack.AffineScheme
import Mathlib.Algebra.Category.Grp.Basic

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.ConnectiveCommAlgebraModel

variable {k : Type u} [Field k] (M : ConnectiveCommAlgebraModel k)

/-- `pt := Spec(k)`, the prestack `A ↦ Hom(k, A)` (a single point over every `A`).
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §1.5.3.
Catalogue: rt-not-notation-categories-schemes-prestacks. -/
abbrev pt : M.Alg ⥤ Type u := coyoneda.obj (M.spec M.one)

/-- `Sch^aff`, classical affine schemes: the `0`-coconnective affine DG schemes.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §1.5.3.
Catalogue: rt-not-notation-categories-schemes-prestacks. -/
abbrev SchAff : Type (u + 1) := ObjectProperty.FullSubcategory (M.IsCoconnective 0)

/-- `cl Z`: the restriction of `Z` to classical affine schemes, an object of `cl PreStk`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §1.5.3, p.16, unnumbered.
Catalogue: rt-not-underlying-classical-scheme-stack-notation-cl-z. -/
abbrev classicalRestriction (Z : M.Alg ⥤ Type u) : M.CoconnectivePrestack 0 :=
  (M.restrictCoconnective 0).obj Z

/-- `Γ(X, O_X) := Hom(X, 𝔾_a)`, `𝔾_a(A) = H^0(A)`: families `f_x ∈ H^0(A)`, `x ∈ X(A)`,
compatible with every `A → B`, with pointwise operations.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §0.3.1,
(0.3.2).
Catalogue: rt-def-ring-regular-functions. -/
def regularFunctions (X : M.Alg ⥤ Type u) :
    Subring (∀ A : M.Alg, X.obj A → (M.H0.obj A).right) where
  carrier := {s | ∀ ⦃A B : M.Alg⦄ (g : A ⟶ B) (x : X.obj A),
    s B (X.map g x) = (M.H0.map g).right.hom (s A x)}
  zero_mem' _ _ g _ := (map_zero (M.H0.map g).right.hom).symm
  one_mem' _ _ g _ := (map_one (M.H0.map g).right.hom).symm
  add_mem' ha hb _ _ g x := (congrArg₂ (· + ·) (ha g x) (hb g x)).trans (map_add _ _ _).symm
  mul_mem' ha hb _ _ g x := (congrArg₂ (· * ·) (ha g x) (hb g x)).trans (map_mul _ _ _).symm
  neg_mem' ha _ _ g x := (congrArg Neg.neg (ha g x)).trans (map_neg _ _).symm

/-- The structure map `Z → pt = Spec k`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §2.1.1.
Catalogue: rt-def-smooth-morphism-schemes. -/
def toPt (Z : M.Alg ⥤ Type u) : Z ⟶ M.pt where
  app A := TypeCat.ofHom fun _ => M.isInitial_one.to A
  naturality _ _ _ := by ext; exact M.isInitial_one.hom_ext _ _

/-- An action of a group prestack `G` (e.g. an algebraic group `K`) on a prestack `Y`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§0.10, unnumbered, prose.
Catalogue: rt-not-notation-fiber-products-versus-associated-bundles. -/
structure PrestackAction (G : M.Alg ⥤ GrpCat.{u}) (Y : M.Alg ⥤ Type u) where
  /-- `g • y` for `g ∈ G(A)`, `y ∈ Y(A)`. -/
  smul (A : M.Alg) : G.obj A → Y.obj A → Y.obj A
  one_smul (A : M.Alg) (y : Y.obj A) : smul A 1 y = y
  mul_smul (A : M.Alg) (g h : G.obj A) (y : Y.obj A) : smul A (g * h) y = smul A g (smul A h y)
  map_smul {A B : M.Alg} (φ : A ⟶ B) (g : G.obj A) (y : Y.obj A) :
    Y.map φ (smul A g y) = smul B ((G.map φ).hom g) (Y.map φ y)

/-- A principal `G`-bundle `F_K` over `S`: `π : F → S` with a `G`-action on `F` preserving the
fibres of `π`, simply transitive on each fibre, and `π` fppf-locally surjective (every point of
`S` lifts to `F` on an fppf cover). The lifts of a point of `S` to `F` satisfy fppf descent: those
on the members of a cover that agree on the overlaps come from one lift.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§0.10, unnumbered, prose.
Catalogue: rt-not-notation-fiber-products-versus-associated-bundles. -/
structure PrincipalBundle (G : M.Alg ⥤ GrpCat.{u}) (S : M.Alg ⥤ Type u) where
  /-- The total space `F_K`. -/
  F : M.Alg ⥤ Type u
  /-- The projection `π : F_K → S`. -/
  π : F ⟶ S
  /-- The action of `G` on `F_K`. -/
  action : M.PrestackAction G F
  π_smul (A : M.Alg) (g : G.obj A) (f : F.obj A) : π.app A (action.smul A g f) = π.app A f
  existsUnique_smul (A : M.Alg) (f f' : F.obj A) :
    π.app A f = π.app A f' → ∃! g, action.smul A g f = f'
  isLocallySurjective (A : M.Alg) (s : S.obj A) : ∃ (ι : Type u) (Si : ι → M.AffineScheme)
    (c : ∀ i, Si i ⟶ M.spec A), M.IsCovering M.ppf c ∧
      ∀ i, ∃ f : F.obj (Si i).unop, π.app _ f = S.map (c i).unop s
  existsUnique_glue (A : M.Alg) (s : S.obj A) {ι : Type u} {Si : ι → M.AffineScheme}
    (c : ∀ i, Si i ⟶ M.spec A) (f : ∀ i, F.obj (Si i).unop) : M.IsCovering M.ppf c →
    (∀ i, π.app _ (f i) = S.map (c i).unop s) →
    Presieve.Arrows.Compatible (unopUnop M.Alg ⋙ F) c f →
    ∃! f' : F.obj A, π.app A f' = s ∧ ∀ i, F.map (c i).unop f' = f i

variable {M} {G : M.Alg ⥤ GrpCat.{u}}

/-- The orbit prestack `A ↦ Y(A)/G(A)`, before sheafification.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§0.10, unnumbered, prose.
Catalogue: rt-not-notation-fiber-products-versus-associated-bundles. -/
def PrestackAction.orbits {Y : M.Alg ⥤ Type u} (a : M.PrestackAction G Y) : M.Alg ⥤ Type u where
  obj A := Quot fun y y' : Y.obj A => ∃ g, y' = a.smul A g y
  map φ := TypeCat.ofHom <| Quot.lift (fun y => Quot.mk _ (Y.map φ y)) fun y _ ⟨g, h⟩ =>
    Quot.sound ⟨(G.map φ).hom g, by rw [h, a.map_smul]⟩
  map_id A := by
    ext x
    induction x using Quot.ind
    simp only [TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk,
      CategoryTheory.Functor.map_id, id_apply]
  map_comp _ _ := by
    ext x
    induction x using Quot.ind
    simp only [TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk, Functor.map_comp,
      comp_apply]

/-- The orbit projection `Y → Y/G`, `y ↦ [y]`, before sheafification.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§0.10, unnumbered, prose.
Catalogue: rt-not-notation-stack-theoretic-quotient-versus-git-quotient. -/
def PrestackAction.toOrbits {Y : M.Alg ⥤ Type u} (a : M.PrestackAction G Y) : Y ⟶ a.orbits where
  app A := TypeCat.ofHom (Quot.mk _)

/-- The diagonal action of `G` on `F × Y : A ↦ F(A) × Y(A)`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§0.10, unnumbered, prose.
Catalogue: rt-not-notation-fiber-products-versus-associated-bundles. -/
def PrestackAction.prod {F Y : M.Alg ⥤ Type u} (aF : M.PrestackAction G F)
    (aY : M.PrestackAction G Y) :
    M.PrestackAction G (Functor.prod' F Y ⋙ MonoidalCategory.tensor (Type u)) where
  smul A g p := (aF.smul A g p.1, aY.smul A g p.2)
  one_smul A p := Prod.ext (aF.one_smul A p.1) (aY.one_smul A p.2)
  mul_smul A g h p := Prod.ext (aF.mul_smul A g h p.1) (aY.mul_smul A g h p.2)
  map_smul φ g p := Prod.ext (aF.map_smul φ g p.1) (aY.map_smul φ g p.2)

/-- `Y ×^K F_K = Y_{F_K}`, the bundle associated to a principal `K`-bundle `F_K → S` and a
`K`-prestack `Y`: the fppf sheafification of `(F_K × Y)/K` (the fibre product `X ×_Z Y` is
Mathlib's `pullback`).
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§0.10, unnumbered, prose.
Catalogue: rt-not-notation-fiber-products-versus-associated-bundles. -/
noncomputable def associatedBundle [Reflective (ObjectProperty.ι (M.IsStackFor M.ppf))]
    {S Y : M.Alg ⥤ Type u} (P : M.PrincipalBundle G S) (aY : M.PrestackAction G Y) :
    M.Alg ⥤ Type u :=
  M.fppfSheafify.obj (P.action.prod aY).orbits

/-- `(F_K × Y)/K → S`, `[(f, y)] ↦ π(f)`, before sheafification.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§0.10, unnumbered, prose.
Catalogue: rt-not-notation-fiber-products-versus-associated-bundles. -/
def PrincipalBundle.orbitsProj {S Y : M.Alg ⥤ Type u} (P : M.PrincipalBundle G S)
    (aY : M.PrestackAction G Y) : (P.action.prod aY).orbits ⟶ S where
  app A := TypeCat.ofHom <| Quot.lift (fun p => P.π.app A p.1) fun p _ ⟨g, h⟩ => by
    subst h
    simp only [PrestackAction.prod, P.π_smul]
  naturality _ _ φ := by
    ext x
    induction x using Quot.ind
    exact ConcreteCategory.congr_hom (P.π.naturality φ) _

/-- The projection `Y ×^K F_K → S` of the associated bundle over an fppf stack `S`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§0.10, unnumbered, prose.
Catalogue: rt-not-notation-fiber-products-versus-associated-bundles. -/
noncomputable def associatedBundle.proj [Reflective (ObjectProperty.ι (M.IsStackFor M.ppf))]
    {S Y : M.Alg ⥤ Type u} (P : M.PrincipalBundle G S) (aY : M.PrestackAction G Y)
    (hS : M.IsStackFor M.ppf S) : associatedBundle P aY ⟶ S :=
  (ObjectProperty.ι (M.IsStackFor M.ppf)).map
    (((reflectorAdjunction (ObjectProperty.ι (M.IsStackFor M.ppf))).homEquiv _ ⟨S, hS⟩).symm
      (P.orbitsProj aY))

/-- `O(X)^G`, the `G`-invariant regular functions (`f(g • x) = f(x)`), the ring of `X//G`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§0.10, unnumbered, prose.
Catalogue: rt-not-notation-stack-theoretic-quotient-versus-git-quotient. -/
def invariantFunctions {X : M.Alg ⥤ Type u} (a : M.PrestackAction G X) :
    Subring (∀ A : M.Alg, X.obj A → (M.H0.obj A).right) where
  carrier := {s | s ∈ M.regularFunctions X ∧ ∀ A g x, s A (a.smul A g x) = s A x}
  zero_mem' := ⟨zero_mem _, fun _ _ _ => rfl⟩
  one_mem' := ⟨one_mem _, fun _ _ _ => rfl⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun A g x => congrArg₂ (· + ·) (ha.2 A g x) (hb.2 A g x)⟩
  mul_mem' ha hb := ⟨mul_mem ha.1 hb.1, fun A g x => congrArg₂ (· * ·) (ha.2 A g x) (hb.2 A g x)⟩
  neg_mem' ha := ⟨neg_mem ha.1, fun A g x => congrArg Neg.neg (ha.2 A g x)⟩

/-- The GIT quotient `X//G := Spec O(X)^G` (the source takes `X` affine), a classical Mathlib
scheme.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§0.10, unnumbered, prose.
Catalogue: rt-not-notation-stack-theoretic-quotient-versus-git-quotient. -/
noncomputable abbrev gitQuotient {X : M.Alg ⥤ Type u} (a : M.PrestackAction G X) : Scheme :=
  Spec (CommRingCat.of (invariantFunctions a))

/-- The natural map `X → X/G → X//G` on `A`-points: `x ↦ (f ↦ f(x))`, an `A`-point
`O(X)^G → H^0(A)` of `X//G`; it is constant on `G(A)`-orbits and natural in `A`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§0.10, unnumbered, prose.
Catalogue: rt-not-notation-stack-theoretic-quotient-versus-git-quotient. -/
def toGitQuotient {X : M.Alg ⥤ Type u} (a : M.PrestackAction G X) (A : M.Alg) (x : X.obj A) :
    invariantFunctions a →+* (M.H0.obj A).right where
  toFun s := s.1 A x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `O(X)^G ⊂ H⁰(A) = O(X)` for affine `X = Spec A`: the `r` with `H⁰(g • x)(r) = H⁰(x)(r)` for
every `x : A → B` and `g ∈ G(B)`; a `u`-small model of `invariantFunctions`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§0.10, unnumbered, prose.
Catalogue: rt-not-notation-stack-theoretic-quotient-versus-git-quotient. -/
def affineInvariants {A : M.Alg} (a : M.PrestackAction G (coyoneda.obj (M.spec A))) :
    Subring (M.H0.obj A).right where
  carrier := {r | ∀ (B : M.Alg) (g : G.obj B) (x : A ⟶ B),
    (M.H0.map (a.smul B g x)).right.hom r = (M.H0.map x).right.hom r}
  zero_mem' _ _ _ := by simp only [map_zero]
  one_mem' _ _ _ := by simp only [map_one]
  add_mem' ha hb B g x := by simp only [map_add, ha B g x, hb B g x]
  mul_mem' ha hb B g x := by simp only [map_mul, ha B g x, hb B g x]
  neg_mem' ha B g x := by simp only [map_neg, ha B g x]

/-- `O(X)^G` as a classical commutative `k`-algebra, with `k → O(X)^G` through `k → H⁰(A)`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§0.10, unnumbered, prose.
Catalogue: rt-not-notation-stack-theoretic-quotient-versus-git-quotient. -/
def affineInvariantsAlg {A : M.Alg} (a : M.PrestackAction G (coyoneda.obj (M.spec A))) :
    Under (CommRingCat.of k) :=
  Under.mk (CommRingCat.ofHom ((M.H0.obj A).hom.hom.codRestrict (affineInvariants a)
    fun c B g x => by
      rw [← CommRingCat.comp_apply, Under.w, ← CommRingCat.comp_apply, Under.w]))

/-- The inclusion `O(X)^G → H⁰(A)` of classical `k`-algebras.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§0.10, unnumbered, prose.
Catalogue: rt-not-notation-stack-theoretic-quotient-versus-git-quotient. -/
def affineInvariantsι {A : M.Alg} (a : M.PrestackAction G (coyoneda.obj (M.spec A))) :
    affineInvariantsAlg a ⟶ M.H0.obj A :=
  Under.homMk (CommRingCat.ofHom (affineInvariants a).subtype) rfl

/-- The ring of `X//G`, `X = Spec A`: the classical (`0`-coconnective) algebra with `H⁰ = O(X)^G`,
through the inverse of `H⁰ : ComAlg(Vect_k^{≥0,≤0}) ≃ classical k-algebras`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§0.10, unnumbered, prose.
Catalogue: rt-not-notation-stack-theoretic-quotient-versus-git-quotient. -/
noncomputable def gitQuotientAlg {A : M.Alg} (a : M.PrestackAction G (coyoneda.obj (M.spec A))) :
    M.Coconn 0 :=
  letI := M.isEquivalence_H0_coconn_zero
  (M.ι 0 ⋙ M.H0).inv.obj (affineInvariantsAlg a)

/-- The GIT quotient `X//G = Spec O(X)^G` of an affine `X = Spec A`, a classical affine scheme of
the model.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§0.10, unnumbered, prose.
Catalogue: rt-not-notation-stack-theoretic-quotient-versus-git-quotient. -/
noncomputable abbrev gitQuotientAffine {A : M.Alg}
    (a : M.PrestackAction G (coyoneda.obj (M.spec A))) : M.Alg ⥤ Type u :=
  coyoneda.obj (M.spec ((M.ι 0).obj (gitQuotientAlg a)))

/-- `O(X)^G → O(X)` for classical `A = ι A₀`, as a map of algebras of the model: the preimage under
the equivalence `H⁰ ∘ ι` of the inclusion `H⁰(gitQuotientAlg) ≅ O(X)^G ⊂ H⁰(A)`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§0.10, unnumbered, prose.
Catalogue: rt-not-notation-stack-theoretic-quotient-versus-git-quotient. -/
noncomputable def gitQuotientIncl {A₀ : M.Coconn 0}
    (a : M.PrestackAction G (coyoneda.obj (M.spec ((M.ι 0).obj A₀)))) :
    (M.ι 0).obj (gitQuotientAlg a) ⟶ (M.ι 0).obj A₀ :=
  letI := M.isEquivalence_H0_coconn_zero
  (M.ι 0).map ((M.ι 0 ⋙ M.H0).preimage
    (((M.ι 0 ⋙ M.H0).asEquivalence.counitIso.app (affineInvariantsAlg a)).hom ≫
      affineInvariantsι a))

/-- The natural map `X → X//G` of prestacks, `X = Spec A₀` classical: `Spec` of `O(X)^G → O(X)`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§0.10, unnumbered, prose.
Catalogue: rt-not-notation-stack-theoretic-quotient-versus-git-quotient. -/
noncomputable def toGitQuotientAffine {A₀ : M.Coconn 0}
    (a : M.PrestackAction G (coyoneda.obj (M.spec ((M.ι 0).obj A₀)))) :
    coyoneda.obj (M.spec ((M.ι 0).obj A₀)) ⟶ gitQuotientAffine a :=
  coyoneda.map (gitQuotientIncl a).op

/-- `X/G → X//G` before sheafification, `[x] ↦ (O(X)^G → A → B)`, for actions under which
`O(X)^G → A` is constant on orbits (`hinv`; automatic where a map out of a classical algebra is
determined by `H⁰`).
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§0.10, unnumbered, prose.
Catalogue: rt-not-notation-stack-theoretic-quotient-versus-git-quotient. -/
noncomputable def orbitsToGitQuotientAffine {A₀ : M.Coconn 0}
    (a : M.PrestackAction G (coyoneda.obj (M.spec ((M.ι 0).obj A₀))))
    (hinv : ∀ B g x, gitQuotientIncl a ≫ a.smul B g x = gitQuotientIncl a ≫ x) :
    a.orbits ⟶ gitQuotientAffine a where
  app B := TypeCat.ofHom <| Quot.lift (fun x => gitQuotientIncl a ≫ x) fun x _ ⟨g, h⟩ => by
    subst h
    exact (hinv B g x).symm
  naturality _ _ φ := by
    ext q
    induction q using Quot.ind
    exact (Category.assoc _ _ _).symm

end AlgebraicGeometry.ConnectiveCommAlgebraModel
