import Canon.InfinityCat.AdjointableSquare.Sanity
import Canon.InfinityCat.LeftBaseChange.Sanity
import Canon.InfinityCat.LeftProjectionMap.Sanity
import Canon.InfinityCat.LinearLeftAdjoint
import Canon.Lemmas.InfinityCat.AdjointableBaseChange
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.Exchange
import Canon.Lemmas.InfinityCat.InvolutiveSets
import Canon.Lemmas.InfinityCat.LeftAdjointableSquare
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.Operators.LeftProjectionFormula
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Mathlib.Algebra.Category.ModuleCat.Adjunctions

/-!
# Tests of linear left adjoints and of their restriction and base change

* A functor has a linear left adjoint as soon as one of its left adjoints satisfies the projection
  formula.  Equivalences have one, and so the identity, and composites of functors with linear left
  adjoints; if the source has duals every left adjoint is linear.
* For join-semilattices the diagonal `{0 < 1} → {0 < 1}²` has a linear left adjoint, the join, the
  first projection a left adjoint that is not linear and the inclusion of the first factor none.
* The left adjoint of the greatest element of `{0 < 1}` carries everything to the point, so the
  whole of `{0 < 1}` into the whole point and not into nothing, and nothing into nothing.
* Into a full subcategory closed under equivalence it does not matter which left adjoint is taken,
  and if the functor carries the second subcategory into the first, the adjunction restricts.  So
  the free vector space over `ℤ/2` is an adjunction between finite sets and finite vector spaces; it
  does not carry all sets to finite vector spaces.
* The left adjoints of a square commute exactly if the square satisfies base change for them, and it
  does not matter which left adjoints are taken.  If the other two functors have right adjoints, it
  says that the transposed square is right adjointable.  For monotone maps it says that the square
  of the lower adjoints commutes too.  For families of sets it says that the square of maps, along
  two sides of which families are pushed and along the other two pulled back, is cartesian.
* The left adjoint of the greatest element commutes with any map to the point and not with the
  identity square at that element.
* The filling of the square is the identity.  For the underlying sets of sets with an involution,
  taken twice, the left adjoints do not commute, although another filling would make them.
-/

namespace InfinityCat.LinearLeftAdjointSanity

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SymmetricMonoidalInfinityCategory JoinFam ProjectionMapSanity LeftProjectionMapSanity
open InfinityCat.AdjunctionSanity (ofAdjunction)
open LanglandsSpectral (satisfiesLeftBaseChange_iff_isIso)

attribute [local instance] TwoCells.homCategoryQCat

universe w v u

/-- Left adjoints of one functor are naturally equivalent. -/
theorem areNaturallyEquivalent_of_adjunctions {C D : SSet.QCat.{u}} {F F' : C ⟶ D} {G : D ⟶ C}
    (adj : Adjunction F G) (adj' : Adjunction F' G) : AreNaturallyEquivalent F.hom F'.hom := by
  have : Quasicategory C.obj := C.property
  have : Quasicategory D.obj := D.property
  obtain ⟨a⟩ := (Adjunction.nonempty_iff_bicategory _ _).1 ⟨adj⟩
  obtain ⟨b⟩ := (Adjunction.nonempty_iff_bicategory _ _).1 ⟨adj'⟩
  let j := (Bicategory.conjugateIsoEquiv b a).symm (Iso.refl G)
  exact @areNaturallyEquivalent_of_isIso _ _ _ _ j.hom ⟨j.inv, j.hom_inv_id, j.inv_hom_id⟩

/-! ### Linear left adjoints in general -/

section General

variable {C D E : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
  {g : D.total ⟶ E.total}

/-- **One left adjoint is enough**: a symmetric monoidal functor has a linear left adjoint as soon
as one of its left adjoints satisfies the projection formula. -/
theorem hasLinearLeftAdjoint_iff (hf : IsSymmetricMonoidalFunctor C D f)
    {l : underlyingQCat D ⟶ underlyingQCat C} (adj : Adjunction l (underlyingFunctor hf)) :
    HasLinearLeftAdjoint C.proj D.proj f ↔ SatisfiesLeftProjectionFormula hf adj :=
  ⟨fun ⟨_, _, _, _, h⟩ => h l adj, fun h => ⟨_, _, hf, ⟨l, ⟨adj⟩⟩, fun _ adj' =>
    (Operators.satisfiesLeftProjectionFormula_congr hf adj adj').1 h⟩⟩

/-- **Equivalences** have linear left adjoints. -/
theorem hasLinearLeftAdjoint_of_isEquivalence (hf : IsSymmetricMonoidalFunctor C D f)
    (h : InfinityCat.IsEquivalence (underlyingMap f hf.1)) :
    HasLinearLeftAdjoint C.proj D.proj f := by
  obtain ⟨Ψ, -, ⟨a⟩, -, -⟩ := exists_adjoints_of_isEquivalence (Φ := underlyingFunctor hf) h
  obtain ⟨adj⟩ := (Adjunction.nonempty_iff_bicategory Ψ (underlyingFunctor hf)).2 ⟨a⟩
  exact (hasLinearLeftAdjoint_iff hf adj).2
    (Operators.satisfiesLeftProjectionFormula_of_isEquivalence hf h adj)

/-- **The identity** has a linear left adjoint. -/
theorem hasLinearLeftAdjoint_id : HasLinearLeftAdjoint C.proj C.proj (𝟙 C.total) := by
  refine hasLinearLeftAdjoint_of_isEquivalence (isSymmetricMonoidalFunctor_id C) ?_
  have h : underlyingMap (𝟙 C.total) (isSymmetricMonoidalFunctor_id C).1 = 𝟙 _ :=
    (cancel_mono (underlying C.proj).ι).1 (by simp [underlyingMap])
  rw [h]
  exact isEquivalence_of_isIso _

/-- **Composites** of functors with linear left adjoints have linear left adjoints. -/
theorem hasLinearLeftAdjoint_comp (h : HasLinearLeftAdjoint C.proj D.proj f)
    (h' : HasLinearLeftAdjoint D.proj E.proj g) : HasLinearLeftAdjoint C.proj E.proj (f ≫ g) := by
  obtain ⟨_, _, hf, ⟨l, ⟨adj⟩⟩, h⟩ := h
  obtain ⟨_, _, hg, ⟨l', ⟨adj'⟩⟩, h'⟩ := h'
  have hfg : IsSymmetricMonoidalFunctor C E (f ≫ g) :=
    ⟨by rw [Category.assoc, hg.1, hf.1], fun e he => hg.2 _ (hf.2 _ he)⟩
  obtain ⟨a⟩ := Adjunction.nonempty_comp adj' adj
  rw [show underlyingFunctor hf ≫ underlyingFunctor hg = underlyingFunctor hfg from
    ObjectProperty.hom_ext _ (Operators.underlyingFunctor_comp hf hg hfg rfl)] at a
  exact (hasLinearLeftAdjoint_iff hfg a).2
    (Operators.satisfiesLeftProjectionFormula_comp hf hg hfg a (h l adj) (h' l' adj'))

/-- **Duals**: if all objects of the source have duals, every left adjoint is linear. -/
theorem hasLinearLeftAdjoint_of_isDualisable (hf : IsSymmetricMonoidalFunctor C D f)
    (hC : ∀ x : (underlying C.proj : SSet.{u}) _⦋0⦌, IsDualisable C.proj x)
    {l : underlyingQCat D ⟶ underlyingQCat C} (adj : Adjunction l (underlyingFunctor hf)) :
    HasLinearLeftAdjoint C.proj D.proj f :=
  (hasLinearLeftAdjoint_iff hf adj).2
    (Operators.satisfiesLeftProjectionFormula_of_isDualisable hf hC adj)

end General

/-! ### Join-semilattices -/

variable {L L' : Type w} [SemilatticeSup L] [OrderBot L] [SemilatticeSup L'] [OrderBot L']

/-- The only left adjoint of the functor of a map with a lower adjoint is that of the lower
adjoint. -/
theorem eq_upperMap {φ : L →o L'} {lam : L' →o L} (gc : GaloisConnection lam φ) (h0 : φ ⊥ = ⊥)
    (h2 : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y)
    {l : underlyingQCat (joinCat L') ⟶ underlyingQCat (joinCat L)}
    (adj : Adjunction l (underlyingFunctor (isSymmetricMonoidalFunctor_mapMonotone φ h0 h2))) :
    l = upperMap lam := by
  obtain ⟨adj'⟩ := nonempty_lowerAdjunction gc h0 h2
  have h := (areNaturallyEquivalent_of_adjunctions adj adj').comp_right
    (fibreIso (L := L) 1).inv
  refine ObjectProperty.hom_ext _ ((cancel_mono (fibreIso (L := L) 1).inv).1 ?_)
  refine eq_of_areNaturallyEquivalent_nerve (fun x y e => ?_) h
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  exact congrArg Fibre.mk (funext fun i => le_antisymm (e.hom.down i) (e.inv.down i))

/-- The functor of the diagonal of truth values has a linear left adjoint. -/
theorem hasLinearLeftAdjoint_diag :
    HasLinearLeftAdjoint (proj Bool) (proj (Bool × Bool)) (nerveMap (mapMonotone diagHom)) := by
  refine ⟨isSymmetricMonoidal_proj _, isSymmetricMonoidal_proj _,
    isSymmetricMonoidalFunctor_mapMonotone diagHom rfl diagHom_sup,
    ⟨_, nonempty_lowerAdjunction galoisConnection_orHom rfl diagHom_sup⟩, fun l adj => ?_⟩
  obtain rfl := eq_upperMap galoisConnection_orHom rfl diagHom_sup adj
  exact (satisfiesLeftProjectionFormula_iff galoisConnection_orHom rfl diagHom_sup adj).2
    (by decide)

/-- The left adjoint of the first projection of truth values exists and is not linear. -/
theorem not_hasLinearLeftAdjoint_fst :
    ¬ HasLinearLeftAdjoint (proj (Bool × Bool)) (proj Bool) (nerveMap (mapMonotone fstBool)) :=
  fun ⟨_, _, _, _, h⟩ =>
    have ⟨adj⟩ := nonempty_adjunction_fst
    not_satisfiesLeftProjectionFormula_fst adj (h _ adj)

/-- The inclusion of the first factor has no left adjoint: no `c` has
`(false, true) ≤ (c, false)`. -/
theorem not_hasLinearLeftAdjoint_inl :
    ¬ HasLinearLeftAdjoint (proj Bool) (proj (Bool × Bool)) (nerveMap (mapMonotone inlBool)) := by
  rintro ⟨_, _, hf, ⟨l, ⟨adj⟩⟩, -⟩
  obtain ⟨c, hc⟩ := exists_eq_pt (l.hom.app _ (pt ((false, true) : Bool × Bool)))
  have e := TwoCells.componentEdge (f := 𝟙 _) (g := l ≫ underlyingFunctor hf) adj.unit
    adj.ι₀_unit adj.ι₁_unit (pt ((false, true) : Bool × Bool))
  have hc' : (l ≫ underlyingFunctor hf).hom.app _ (pt ((false, true) : Bool × Bool)) =
      pt (inlBool c) :=
    (congrArg ((underlyingFunctor hf).hom.app _) hc).trans
      (Subtype.ext (nerveMap_app_mk₀ (mapMonotone inlBool) (point c)))
  obtain ⟨h, -⟩ := exists_map_ι_eq (Edge.mk e.edge e.src_eq (e.tgt_eq.trans hc') :
    Edge (pt ((false, true) : Bool × Bool)) (pt (inlBool c)))
  exact absurd (show (true : Bool) ≤ false from h.2) (by decide)

/-! ### The greatest element of `{0 < 1}` -/

/-- The projection of `{false < true}` to the point is left adjoint to the greatest element. -/
def topAdjunction : (Functor.const Bool).obj PUnit.unit.{1} ⊣ (Functor.const PUnit.{1}).obj true :=
  CategoryTheory.Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        { toFun := fun _ => homOfLE (Bool.le_true _)
          invFun := fun _ => 𝟙 _
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ } }

/-- The greatest element as a map from the point. -/
def top : nerve PUnit.{1} ⟶ nerve Bool :=
  nerveMap ((Functor.const PUnit.{1}).obj true)

/-- All maps into the nerve of a point are equal. -/
theorem hom_punit_eq {K : SSet.{0}} (f g : K ⟶ nerve PUnit.{1}) : f = g :=
  nerve_hom_ext_of_isThin fun _ => nerveEquiv.injective rfl

/-- The left adjoint of the greatest element carries everything to the point. -/
theorem leftAdjointRestricts_top : LeftAdjointRestricts top ⊤ ⊤ :=
  ⟨inferInstance, inferInstance, ⟨_, ⟨ofAdjunction topAdjunction⟩⟩, fun _ _ _ _ _ => trivial⟩

/-- It does not carry anything into the empty subcomplex. -/
theorem not_leftAdjointRestricts_top : ¬ LeftAdjointRestricts top ⊤ ⊥ := by
  rintro ⟨_, _, ⟨l, ⟨adj⟩⟩, h⟩
  let x : ((⊤ : (nerve Bool).Subcomplex) : SSet.{0}) _⦋0⦌ := ⟨ComposableArrows.mk₀ false, trivial⟩
  exact h l adj (op ⦋0⦌) ⟨x, rfl⟩

/-- Only the given subcomplex need be carried: the empty one goes into the empty one. -/
theorem leftAdjointRestricts_top_bot : LeftAdjointRestricts top ⊥ ⊥ := by
  refine ⟨inferInstance, inferInstance, ⟨_, ⟨ofAdjunction topAdjunction⟩⟩, fun l _ => ?_⟩
  rintro d _ ⟨⟨x, hx⟩, rfl⟩
  exact hx.elim

/-- The least element has no left adjoint, so nothing is carried anywhere. -/
theorem not_leftAdjointRestricts_bottom :
    ¬ LeftAdjointRestricts (nerveMap ((Functor.const PUnit.{1}).obj false)) ⊤ ⊤ := by
  rintro ⟨_, _, ⟨l, ⟨adj⟩⟩, -⟩
  let x : (nerve Bool) _⦋0⦌ := nerveEquiv.symm true
  obtain ⟨f, -⟩ := nerve.edgeMk_surjective (x := (true : Bool)) (y := false)
    (Edge.mk (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ adj.unit))
      ((δ_one_component adj.unit x).trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app adj.ι₀_unit _) x))
      ((δ_zero_component adj.unit x).trans ((ConcreteCategory.congr_hom
        (NatTrans.congr_app adj.ι₁_unit _) x).trans (nerveEquiv.injective rfl))))
  exact absurd (leOfHom f) (by decide)

/-! ### Full subcategories closed under equivalence -/

section Restriction

variable {C D E : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} {P : Set (C.obj _⦋0⦌)}
  {Q : Set (D.obj _⦋0⦌)}

/-- Into a full subcategory closed under equivalence it does not matter which left adjoint is
taken. -/
theorem leftAdjointRestricts_iff (adj : Adjunction F G) (A : C.obj.Subcomplex)
    (hQ : ∀ x y (e : Edge x y), IsInvertibleEdge e → x ∈ Q → y ∈ Q) :
    LeftAdjointRestricts G.hom A (fullSubcomplex D.obj Q) ↔
      ∀ x ∈ A.obj (op ⦋0⦌), F.hom.app _ x ∈ Q := by
  refine ⟨fun ⟨_, _, _, h⟩ x hx => (vertex_mem_fullSubcomplex_iff _).1 (h F adj _ ⟨⟨x, hx⟩, rfl⟩),
    fun h => ⟨C.property, D.property, ⟨F, ⟨adj⟩⟩, fun F' adj' => ?_⟩⟩
  refine range_le_fullSubcomplex _ fun x => ?_
  obtain ⟨e, he⟩ := (areNaturallyEquivalent_of_adjunctions adj adj').exists_edge x.1
  exact hQ _ _ e he (h _ x.2)

/-- **The adjunction restricts** to full subcategories if the functor carries the second into the
first. -/
theorem exists_restricted_adjunction
    (h : LeftAdjointRestricts G.hom (fullSubcomplex C.obj P) (fullSubcomplex D.obj Q))
    (hG : ∀ y ∈ Q, G.hom.app _ y ∈ P) :
    ∃ (F : C ⟶ D) (hF : ∀ x ∈ P, F.hom.app _ x ∈ Q),
      Nonempty (Adjunction F G) ∧ Nonempty (Adjunction (fullQCatMap F hF) (fullQCatMap G hG)) := by
  obtain ⟨_, _, ⟨F, ⟨adj⟩⟩, h⟩ := h
  exact ⟨F, fun x hx => (vertex_mem_fullSubcomplex_iff _).1
    (h F adj _ ⟨⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩, rfl⟩), ⟨adj⟩, ⟨adj.restrict _ hG⟩⟩

/-- Two left adjoints that restrict in turn do so together. -/
theorem leftAdjointRestricts_comp {G' : E ⟶ D} {R : Set (E.obj _⦋0⦌)} {A : C.obj.Subcomplex}
    (hR : ∀ x y (e : Edge x y), IsInvertibleEdge e → x ∈ R → y ∈ R)
    (h : LeftAdjointRestricts G.hom A (fullSubcomplex D.obj Q))
    (h' : LeftAdjointRestricts G'.hom (fullSubcomplex D.obj Q) (fullSubcomplex E.obj R)) :
    LeftAdjointRestricts (G' ≫ G).hom A (fullSubcomplex E.obj R) := by
  obtain ⟨_, _, ⟨F, ⟨adj⟩⟩, h⟩ := h
  obtain ⟨_, _, ⟨F', ⟨adj'⟩⟩, h'⟩ := h'
  obtain ⟨a⟩ := Adjunction.nonempty_comp adj adj'
  exact (leftAdjointRestricts_iff a A hR).2 fun x hx => (vertex_mem_fullSubcomplex_iff _).1
    (h' F' adj' _ ⟨⟨_, h F adj _ ⟨⟨x, hx⟩, rfl⟩⟩, rfl⟩)

end Restriction

/-! ### Free vector spaces on finite sets -/

/-- The finite sets, as objects of the infinity-category of sets. -/
def finiteSets : Set ((nerve Type) _⦋0⦌) := {x | Finite (x.obj 0)}

/-- The finite vector spaces over the field with two elements. -/
def finiteSpaces : Set ((nerve (ModuleCat.{0} (ZMod 2))) _⦋0⦌) := {x | Finite (x.obj 0)}

/-- Objects equivalent to a finite vector space are finite. -/
theorem finiteSpaces_closed (x y : (nerve (ModuleCat.{0} (ZMod 2))) _⦋0⦌) (e : Edge x y)
    (he : IsInvertibleEdge e) (hx : x ∈ finiteSpaces) : y ∈ finiteSpaces := by
  have := (isInvertibleEdge_iff_isIso_homEquiv e).1 he
  exact @Finite.of_equiv _ _ hx (asIso (nerve.homEquiv e)).toLinearEquiv.toEquiv

/-- **Finite sets have finite free vector spaces** over the field with two elements. -/
theorem leftAdjointRestricts_free :
    LeftAdjointRestricts (nerveMap (forget (ModuleCat.{0} (ZMod 2)))) (fullSubcomplex _ finiteSets)
      (fullSubcomplex _ finiteSpaces) := by
  refine (leftAdjointRestricts_iff (ofAdjunction (ModuleCat.adj (ZMod 2))) _
    finiteSpaces_closed).2 fun x hx => ?_
  have : Finite (x.obj 0) := (vertex_mem_fullSubcomplex_iff _).1 hx
  exact Finite.of_equiv (x.obj 0 → ZMod 2) Finsupp.equivFunOnFinite.symm

/-- Infinite sets have infinite ones. -/
theorem not_leftAdjointRestricts_free :
    ¬ LeftAdjointRestricts (nerveMap (forget (ModuleCat.{0} (ZMod 2)))) ⊤
      (fullSubcomplex _ finiteSpaces) := fun h => by
  have h := (leftAdjointRestricts_iff (ofAdjunction (ModuleCat.adj (ZMod 2))) _
    finiteSpaces_closed).1 h (ComposableArrows.mk₀ ℕ) trivial
  have : Finite (ℕ →₀ ZMod 2) := h
  exact not_finite (ℕ →₀ ZMod 2)

/-- The free vector spaces on finite sets are left adjoint to the underlying sets of finite vector
spaces. -/
theorem exists_adjunction_finiteSpaces :
    ∃ l, Nonempty (Adjunction l (fullQCatMap (P := finiteSpaces) (Q := finiteSets)
      (nerveQCatMap (forget (ModuleCat.{0} (ZMod 2)))) fun _ h => h)) := by
  obtain ⟨F, hF, -, h⟩ := exists_restricted_adjunction (C := nerveQCat Type)
    (D := nerveQCat (ModuleCat.{0} (ZMod 2))) (G := nerveQCatMap (forget (ModuleCat.{0} (ZMod 2))))
    leftAdjointRestricts_free fun _ h => h
  exact ⟨_, h⟩

/-! ### Squares -/

section Base

open TwoCells

variable {C D C' D' : SSet.QCat.{u}} {F F₁ : C ⟶ D} {G : D ⟶ C} {F' F₁' : C' ⟶ D'} {G' : D' ⟶ C'}
  {a : C ⟶ C'} {b : D ⟶ D'} {β : D.obj ⊗ Δ[1] ⟶ C'.obj}

/-- Base change does not depend on the choice of the left adjoints. -/
theorem satisfiesLeftBaseChange_iff_of_adjunctions (adj : Adjunction F G) (adj₁ : Adjunction F₁ G)
    (adj' : Adjunction F' G') (adj₁' : Adjunction F₁' G') (β₀ : ι₀ ≫ β = (G ≫ a).hom)
    (β₁ : ι₁ ≫ β = (b ≫ G').hom) :
    SatisfiesLeftBaseChange adj adj' a b β ↔ SatisfiesLeftBaseChange adj₁ adj₁' a b β := by
  rw [satisfiesLeftBaseChange_iff_isIso adj adj' β₀ β₁,
    satisfiesLeftBaseChange_iff_isIso adj₁ adj₁' β₀ β₁]
  exact ⟨fun _ => Bicategory.isIso_mate_of_isIso adj.twoCellAdjunction _ adj'.twoCellAdjunction _ _,
    fun _ => Bicategory.isIso_mate_of_isIso adj₁.twoCellAdjunction _ adj₁'.twoCellAdjunction _ _⟩

/-- **Base change**: whatever left adjoints are taken, they commute exactly if the square satisfies
base change for them, with the constant transformation as its filling. -/
theorem leftAdjointsCommute_iff (adj : Adjunction F G) (adj' : Adjunction F' G') :
    LeftAdjointsCommute G.hom G'.hom a.hom b.hom ↔
      SatisfiesLeftBaseChange adj adj' a b (fst _ _ ≫ G.hom ≫ a.hom) := by
  refine ⟨fun ⟨_, _, _, _, h, H⟩ => (Adjunction.isLeftAdjointable_eqToIso_iff adj adj'
    (ObjectProperty.hom_ext _ h)).1 H, fun H => ?_⟩
  obtain ⟨δ, -, -, -, h₁, -⟩ := H.1
  have h : G ≫ a = b ≫ G' := ObjectProperty.hom_ext _ ((ι₁_fst_assoc D.obj _).symm.trans h₁)
  exact ⟨C.property, D.property, C'.property, D'.property, congrArg (fun v => v.hom) h,
    (Adjunction.isLeftAdjointable_eqToIso_iff adj adj' h).2 H⟩

/-- **The transposed square**: if `a` and `b` have right adjoints, the left adjoints of `G` and `G'`
commute with `a` and `b` exactly if the square with the roles of its sides exchanged is right
adjointable. -/
theorem leftAdjointsCommute_iff_transpose {r : C' ⟶ C} {s : D' ⟶ D} (adj : Adjunction F G)
    (adj' : Adjunction F' G') (adj₂ : Adjunction a r) (adj₂' : Adjunction b s)
    (h : b ≫ G' = G ≫ a) :
    LeftAdjointsCommute G.hom G'.hom a.hom b.hom ↔ IsRightAdjointable (eqToIso h) := by
  obtain ⟨l⟩ := (Adjunction.nonempty_iff_bicategory _ _).1 ⟨adj⟩
  obtain ⟨l'⟩ := (Adjunction.nonempty_iff_bicategory _ _).1 ⟨adj'⟩
  obtain ⟨m⟩ := (Adjunction.nonempty_iff_bicategory _ _).1 ⟨adj₂⟩
  obtain ⟨m'⟩ := (Adjunction.nonempty_iff_bicategory _ _).1 ⟨adj₂'⟩
  have key := Bicategory.iterated_mateEquiv_conjugateEquiv l l' m m'
    ((Bicategory.mateEquiv l l').symm (eqToHom h.symm))
  rw [Equiv.apply_symm_apply] at key
  constructor
  · rintro ⟨_, _, _, _, _, _, _, l₁, l₁', H⟩
    have : IsIso ((Bicategory.mateEquiv l l').symm (eqToHom h.symm)) :=
      @Bicategory.isIso_mate_of_isIso _ _ _ _ _ _ _ _ _ _ _ _ _ _ l₁ l l₁' l' _ H
    exact ⟨s, r, m', m, key ▸ inferInstance⟩
  · rintro ⟨_, _, m₁', m₁, H⟩
    have := @Bicategory.isIso_mateRight_of_isIso _ _ _ _ _ _ _ _ _ _ _ _ _ _ m₁' m' m₁ m _ H
    exact ⟨C.property, D.property, C'.property, D'.property, congrArg (fun v => v.hom) h.symm,
      F, F', l, l',
      @Bicategory.conjugateEquiv_of_iso _ _ _ _ _ _ _ _ (l.comp m') (m.comp l') _ (key ▸ this)⟩

end Base

section Monotone

open MonotoneNerve

variable {P Q P' Q' : Type u} [PartialOrder P] [PartialOrder Q] [PartialOrder P'] [PartialOrder Q']

/-- **Ordered sets**: the lower adjoints `F` and `F'` of monotone maps `G` and `G'` commute with `V`
and `U` exactly if the square of `G` and `G'` commutes and that of `F` and `F'` does. -/
theorem leftAdjointsCommute_monotone_iff {G : P →o Q} {G' : P' →o Q'} {V : Q →o Q'} {U : P →o P'}
    {F : Q →o P} {F' : Q' →o P'} (gc : GaloisConnection F G) (gc' : GaloisConnection F' G') :
    LeftAdjointsCommute (monotoneMap G).hom (monotoneMap G').hom (monotoneMap V).hom
        (monotoneMap U).hom ↔
      (∀ x, V (G x) = G' (U x)) ∧ ∀ y, F' (V y) = U (F y) := by
  constructor
  · rintro ⟨_, _, _, _, h, hα⟩
    refine ⟨fun x => ?_, (AdjointableSquareSanity.isLeftAdjointable_iff _ gc gc').1 hα⟩
    exact nerveEquiv.symm.injective (ConcreteCategory.congr_hom
      (NatTrans.congr_app h (op ⦋0⦌)) (nerveEquiv.symm x))
  · rintro ⟨h, hF⟩
    refine ⟨(nerveQCat Q).property, (nerveQCat P).property, (nerveQCat Q').property,
      (nerveQCat P').property, ?_, (AdjointableSquareSanity.isLeftAdjointable_iff _ gc gc').2 hF⟩
    exact nerve_hom_ext_of_isThin fun x => nerveEquiv.injective (h _)

end Monotone

/-- Equal functors: the transformation that identifies them is the constant one. -/
theorem nerveHomotopy_eqToHom {J K : Type u} [Category.{w} J] [Category.{w} K] {P Q : J ⥤ K}
    (e : P = Q) : nerveHomotopy (eqToHom e) = fst _ _ ≫ nerveMap P := by
  subst e
  exact nerveHomotopy_id P

/-- The morphism of types given by an equality takes each element to itself. -/
theorem cast_apply {A B : Type u} (e : A = B) (a : A) : eqToHom e a = cast e a := by
  subst e
  rfl

open TypeFamily in
/-- **Push-forward of families of sets.**  Pullback of families along `f` and `f'` has the sums over
the fibres as left adjoints; these commute with pullback along `g'` and `g` exactly if the square of
the four maps is cartesian. -/
theorem leftAdjointsCommute_families_iff {X Y X' Y' : Type u} (f : X → Y) (g : Y' → Y)
    (f' : X' → Y') (g' : X' → X) :
    LeftAdjointsCommute (nerveMap (pullback f)) (nerveMap (pullback f')) (nerveMap (pullback g'))
        (nerveMap (pullback g)) ↔
      IsPullback (↾g') (↾f') (↾f) (↾g) := by
  have main : ∀ h : ∀ x, f (g' x) = g (f' x),
      LeftAdjointsCommute (nerveMap (pullback f)) (nerveMap (pullback f')) (nerveMap (pullback g'))
        (nerveMap (pullback g)) ↔ IsPullback (↾g') (↾f') (↾f) (↾g) := by
    intro h
    refine Iff.trans ?_ (LeftBaseChangeSanity.satisfiesLeftBaseChange_families_iff h)
    have e : pullback f ⋙ pullback g' = pullback g ⋙ pullback f' :=
      congrArg (pullback (X := X') (Y := Y)) (funext h)
    have hβ : squareHom h = eqToHom e := by
      ext N x n
      rw [eqToHom_app, Functor.eqToHom_proj]
      exact (cast_apply _ n).symm
    rw [hβ, nerveHomotopy_eqToHom]
    exact leftAdjointsCommute_iff (ofAdjunction (sumAdjunction f)) (ofAdjunction (sumAdjunction f'))
  constructor
  · intro H
    have ⟨_, _, _, _, hH, _⟩ := H
    refine (main fun x => ?_).1 H
    have e := congrFun (congrArg (fun z : ComposableArrows (X' → Type u) 0 => z.obj 0)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hH (op ⦋0⦌))
        (ComposableArrows.mk₀ fun y => ULift.{u} (PLift (f (g' x) = y))))) x
    exact (cast e ⟨⟨rfl⟩⟩ : ULift.{u} (PLift (f (g' x) = g (f' x)))).down.down
  · exact fun H => (main fun x => ConcreteCategory.congr_hom H.w x).2 H

/-- The left adjoint of the greatest element commutes with the maps to the point. -/
theorem leftAdjointsCommute_point :
    LeftAdjointsCommute top (𝟙 (nerve PUnit.{1})) (nerveMap ((Functor.const Bool).obj PUnit.unit))
      (𝟙 (nerve PUnit.{1})) := by
  refine (leftAdjointsCommute_iff (a := nerveQCatMap ((Functor.const Bool).obj PUnit.unit))
    (b := 𝟙 _) (ofAdjunction topAdjunction) (Adjunction.ofIso (𝟙 _) (𝟙 _) (Category.id_comp _)
      (Category.id_comp _))).2 ⟨⟨fst _ _ ≫ nerveMap ((Functor.const Bool).obj PUnit.unit),
        hom_punit_eq _ _, hom_punit_eq _ _, hom_punit_eq _ _, hom_punit_eq _ _, fst _ _, fst _ _,
        hom_punit_eq _ _, hom_punit_eq _ _, hom_punit_eq _ _, hom_punit_eq _ _, rfl⟩,
          fun δ _ x => ?_⟩
  exact isInvertibleEdge_of_edge_eq (f := Edge.id (nerveEquiv.symm PUnit.unit))
    (SSet.yonedaEquiv.symm.injective (hom_punit_eq _ _)) (isInvertibleEdge_id _)

/-- The identity square at the greatest element does not commute with left adjoints: at `false`
the mate would be an inverse of `false < true`. -/
theorem not_leftAdjointsCommute_top :
    ¬ LeftAdjointsCommute top (𝟙 (nerve Bool)) (𝟙 (nerve Bool)) top := by
  intro H
  have hβ : fst (nerve PUnit.{1}) Δ[1] ≫ top ≫ 𝟙 (nerve Bool) =
      nerveHomotopy (𝟙 ((Functor.const PUnit.{1}).obj true ⋙ 𝟭 Bool)) := by
    refine nerve_hom_ext_of_isThin fun x => ?_
    obtain ⟨a, t⟩ := x
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    refine ComposableArrows.ext₀ ?_
    fin_cases i <;> rfl
  exact LeftBaseChangeSanity.not_satisfiesLeftBaseChange_top (ofAdjunction topAdjunction)
    (ofAdjunction (CategoryTheory.Adjunction.id (C := Bool)))
    (hβ ▸ (leftAdjointsCommute_iff (ofAdjunction topAdjunction)
      (ofAdjunction CategoryTheory.Adjunction.id)).1 H)

/-- **The filling is the identity**: the square of the underlying sets of sets with an involution,
taken twice, commutes on the nose and its left adjoints do not commute, although the square is left
adjointable for another filling, by the involution on the second copy. -/
theorem not_leftAdjointsCommute_involutive :
    ¬ LeftAdjointsCommute (nerveMap LanglandsSpectral.InvolutiveSet.forget)
      (nerveMap LanglandsSpectral.InvolutiveSet.twice)
      (nerveMap LanglandsSpectral.InvolutiveSet.twice)
      (nerveMap LanglandsSpectral.InvolutiveSet.forget) :=
  fun ⟨_, _, _, _, _, H⟩ => LanglandsSpectral.InvolutiveSet.not_isLeftAdjointable H

/-- With a side that has no left adjoint nothing commutes. -/
theorem not_leftAdjointsCommute_bottom :
    ¬ LeftAdjointsCommute (nerveMap ((Functor.const PUnit.{1}).obj false))
      (nerveMap ((Functor.const PUnit.{1}).obj false)) (𝟙 (nerve Bool)) (𝟙 (nerve PUnit.{1})) :=
  fun ⟨hC, hD, _, _, _, l, _, adj, _⟩ => not_leftAdjointRestricts_bottom
    ⟨hC, hD, ⟨l, (Adjunction.nonempty_iff_bicategory _ _).2 ⟨adj⟩⟩, fun _ _ _ _ _ => trivial⟩

end InfinityCat.LinearLeftAdjointSanity
