import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Canon.CategoryTheory.Monoidal.Cartesian.GrpKernel
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Topology.LocallyConstant.Algebra

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
open scoped MonObj

namespace AlgebraicGeometry

open Scheme

variable {S : Scheme.{u}}

/-- A finite flat group scheme of order `r` over `S`: a commutative group scheme `G ⟶ S` which is
finite, flat and locally of finite presentation (so `f_* O_G` is a locally free `O_S`-module) of
constant rank `r > 0` at every point of `S`. Over the empty scheme every `r > 0` is an order.
See more: brinon-conrad-cmi, Definition 7.1.6.
Catalogue: nt-def-finite-flat-group-scheme. -/
structure GroupScheme.IsFiniteFlatOfOrder (G : Over S) [GrpObj G] (r : ℕ) : Prop where
  isCommMonObj : IsCommMonObj G
  isFinite : IsFinite G.hom
  flat : Flat G.hom
  locallyOfFinitePresentation : LocallyOfFinitePresentation G.hom
  pos : 0 < r
  finrank_eq (s : S) : Scheme.Hom.finrank G.hom s = r

/-- A finite flat group scheme over `S`: a group scheme that is finite flat of some order `r`.
See more: brinon-conrad-cmi, Definition 7.1.6.
Catalogue: nt-def-finite-flat-group-scheme. -/
def GroupScheme.IsFiniteFlat (G : Over S) [GrpObj G] : Prop :=
  ∃ r, GroupScheme.IsFiniteFlatOfOrder G r

/-- The group scheme `μ_n` of `n`-th roots of unity over `S`: `Spec O_S[ℤ/n]`, i.e.
`Spec Γ(S, O_S)[T]/(T^n - 1)` (group-algebra Hopf structure, `T` grouplike) base changed along
`S ⟶ Spec Γ(S, O_S)`, as a commutative group object of `Over S`. For `n = 0` this is
`𝔾_m = ker (t ↦ t^0)`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, Example 7.1.7(2).
Catalogue: nt-def-group-scheme-of-nth-roots-of-unity. -/
noncomputable def GroupScheme.mu (S : Scheme.{u}) (n : ℕ) : CommGrp (Over S) :=
  (Over.pullback S.toSpecΓ).mapCommGrp.obj
    ⟨(Spec (.of (MonoidAlgebra Γ(S, ⊤) (Multiplicative (ZMod n))))).asOver (Spec Γ(S, ⊤))⟩

/-- The index map `∐_{a ∈ A} S → A`, a locally constant function on the coproduct scheme.
See more: brinon-conrad-cmi, Example 7.1.7(1).
Catalogue: nt-def-constant-group-scheme. -/
noncomputable def GroupScheme.sigmaIndex (S : Scheme.{u}) (A : Type u) :
    LocallyConstant (∐ fun _ : A => S : Scheme.{u}) A :=
  ⟨fun y => ((sigmaMk fun _ : A => S).symm y).1,
    (IsLocallyConstant.iff_isOpen_fiber).2 fun a =>
      (isOpen_sigma_fst_preimage {a}).preimage (sigmaMk fun _ : A => S).symm.continuous⟩

/-- The functor of points of `A_S`: an `S`-scheme `T` goes to the group of locally constant maps
`T → A` under pointwise multiplication.
See more: brinon-conrad-cmi, Example 7.1.7(1).
Catalogue: nt-def-constant-group-scheme. -/
noncomputable def GroupScheme.constantFunctor (S : Scheme.{u}) (A : Type u) [CommGroup A] :
    (Over S)ᵒᵖ ⥤ CommGrpCat.{u} where
  obj T := CommGrpCat.of (LocallyConstant T.unop.left A)
  map φ := CommGrpCat.ofHom
    (LocallyConstant.comapMonoidHom ⟨φ.unop.left, φ.unop.left.continuous⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The open (and closed) fibre `φ⁻¹(a)` of a locally constant map `φ : X → A`.
See more: brinon-conrad-cmi, Example 7.1.7(1).
Catalogue: nt-def-constant-group-scheme. -/
noncomputable def GroupScheme.fiberOpens {X : Scheme.{u}} {A : Type u}
    (φ : LocallyConstant X A) (a : A) : X.Opens :=
  ⟨{x | φ x = a}, φ.isLocallyConstant.isOpen_fiber a⟩

/-- A scheme is the disjoint union of the fibres of a locally constant map `φ : X → A`.
See more: brinon-conrad-cmi, Example 7.1.7(1).
Catalogue: nt-def-constant-group-scheme. -/
noncomputable def GroupScheme.isColimitFiberOpens {X : Scheme.{u}} {A : Type u}
    (φ : LocallyConstant X A) : IsColimit (Cofan.mk X fun a => (fiberOpens φ a).ι) :=
  (nonempty_isColimit_cofanMk_of (fun a => (fiberOpens φ a).ι) (by
    rw [eq_top_iff]
    rintro x -
    simp only [Scheme.Opens.opensRange_ι]
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨φ x, rfl⟩) (fun a b hab => by
    simp only [Function.onFun, Scheme.Opens.opensRange_ι]
    rw [disjoint_iff, eq_bot_iff]
    rintro x ⟨ha, hb⟩
    exact hab ((show φ x = a from ha).symm.trans hb))).some

/-- The `S`-morphism `T ⟶ ∐_A S` of a locally constant map `φ : T → A`: on `φ⁻¹(a)` it is the
structure map followed by the `a`-th inclusion.
See more: brinon-conrad-cmi, Example 7.1.7(1).
Catalogue: nt-def-constant-group-scheme. -/
noncomputable def GroupScheme.sigmaLift {A : Type u} {T : Over S}
    (φ : LocallyConstant T.left A) :
    T ⟶ Over.mk (Sigma.desc fun _ : A => 𝟙 S) :=
  Over.homMk (Cofan.IsColimit.desc (isColimitFiberOpens φ)
    fun a => (fiberOpens φ a).ι ≫ T.hom ≫ Sigma.ι (fun _ : A => S) a) (by
      refine Cofan.IsColimit.hom_ext (isColimitFiberOpens φ) _ _ fun a => ?_
      simp only [Over.mk_left, Over.mk_hom]
      rw [← Category.assoc, Cofan.IsColimit.fac]
      simp only [Category.assoc, colimit.ι_desc, Cofan.mk_pt, Cofan.mk_ι_app, Category.comp_id,
        cofan_mk_inj])

/-- `∐_{a ∈ A} S` represents `T ↦ LocallyConstant T A` (finite coproducts of schemes are disjoint
and cover: `nonempty_isColimit_cofanMk_of`).
See more: brinon-conrad-cmi, Example 7.1.7(1).
Catalogue: nt-def-constant-group-scheme. -/
noncomputable def GroupScheme.constantRepresentableBy (S : Scheme.{u}) (A : Type u)
    [CommGroup A] :
    (constantFunctor S A ⋙ forget _).RepresentableBy
      (Over.mk (Sigma.desc fun _ : A => 𝟙 S)) where
  homEquiv {T} :=
    { toFun g := (sigmaIndex S A).comap ⟨g.left, g.left.continuous⟩
      invFun (φ : LocallyConstant T.left A) := sigmaLift φ
      left_inv g := by
        apply Over.OverMorphism.ext
        let φ : LocallyConstant T.left A := (sigmaIndex S A).comap ⟨g.left, g.left.continuous⟩
        refine Cofan.IsColimit.hom_ext (isColimitFiberOpens φ) _ _ fun a => ?_
        have H : Set.range ((fiberOpens φ a).ι ≫ g.left) ⊆
            Set.range (Sigma.ι (fun _ : A => S) a) := by
          rintro _ ⟨y, rfl⟩
          have hy : ((sigmaMk _).symm (g.left ((fiberOpens φ a).ι y))).1 = a := y.2
          set z := (sigmaMk fun _ : A => S).symm (g.left ((fiberOpens φ a).ι y)) with hz
          have e : (⟨a, z.2⟩ : Σ _ : A, S) = z := Sigma.ext hy.symm HEq.rfl
          refine ⟨z.2, ?_⟩
          rw [← sigmaMk_mk, Scheme.Hom.comp_apply, e, hz, Homeomorph.apply_symm_apply]
        have hfac := IsOpenImmersion.lift_fac _ _ H
        have hl : IsOpenImmersion.lift _ _ H = (fiberOpens φ a).ι ≫ T.hom := by
          have := congrArg (· ≫ Sigma.desc fun _ : A => 𝟙 S) hfac
          simp only [Category.assoc, Sigma.ι_desc, Category.comp_id] at this
          rw [this]
          exact congrArg _ (Over.w g)
        simp only [sigmaLift, Over.homMk_left, cofan_mk_inj]
        rw [← hfac, hl, Category.assoc]
        exact Cofan.IsColimit.fac (isColimitFiberOpens φ) _ a
      right_inv φ := by
        change LocallyConstant T.left A at φ
        refine LocallyConstant.ext fun x => ?_
        have key : (Cofan.IsColimit.desc (isColimitFiberOpens φ)
            fun a => (fiberOpens φ a).ι ≫ T.hom ≫ Sigma.ι (fun _ : A => S) a) x =
            Sigma.ι (fun _ : A => S) (φ x) (T.hom x) := by
          have h := congrArg (fun (f : (fiberOpens φ (φ x)).toScheme ⟶ ∐ fun _ : A => S) =>
            f ⟨x, rfl⟩) (Cofan.IsColimit.fac (isColimitFiberOpens φ)
              (fun a => (fiberOpens φ a).ι ≫ T.hom ≫ Sigma.ι (fun _ : A => S) a) (φ x))
          exact h
        change ((sigmaMk _).symm ((sigmaLift φ).left x)).1 = φ x
        simp only [sigmaLift, Over.homMk_left]
        rw [key, ← sigmaMk_mk, Homeomorph.symm_apply_apply] }
  homEquiv_comp φ g := rfl

/-- The constant group scheme `A_S = ∐_{a ∈ A} S ⟶ S` of a finite abelian group `A`, with the group
law of its functor of points `T ↦ LocallyConstant T A` (`CommGrpObj.ofRepresentableBy`).
See more: brinon-conrad-cmi, Example 7.1.7(1).
Catalogue: nt-def-constant-group-scheme. -/
noncomputable def GroupScheme.constant (S : Scheme.{u}) (A : Type u) [CommGroup A]
    [Finite A] :
    CommGrp (Over S) :=
  letI := CommGrpObj.ofRepresentableBy _ (constantFunctor S A) (constantRepresentableBy S A)
  ⟨Over.mk (Sigma.desc fun _ : A => 𝟙 S)⟩

/-- A constant-group-scheme structure on `G` for a finite abelian group `A`: an identification,
natural in the `S`-scheme `T`, of the group `G(T)` with the group of locally constant maps
`T → A` under pointwise multiplication. Such `G` is the constant group `A_S = ∐_{a ∈ A} S`.
See more: brinon-conrad-cmi, Example 7.1.7(1).
Catalogue: nt-def-constant-group-scheme. -/
structure GroupScheme.ConstantStructure (G : Over S) [GrpObj G] (A : Type*) [CommGroup A]
    [Finite A] where
  equiv (T : Over S) : (T ⟶ G) ≃* LocallyConstant T.left A
  naturality {T T' : Over S} (φ : T' ⟶ T) (x : T ⟶ G) :
    equiv T' (φ ≫ x) = (equiv T x).comap ⟨φ.left, φ.left.continuous⟩

/-- An `α_{p^m}`-structure on `G` over an `𝔽_p`-scheme `S`: an identification, natural in `T`, of
`G(T)` with `{a ∈ Γ(T, O_T) | a^{p^m} = 0}` turning the group law into addition. Such `G` is
`Spec O_S[T]/(T^{p^m})` with `T` primitive, the kernel of `F^m` on `𝔾_a`.
See more: brinon-conrad-cmi, Example 7.1.7(3).
Catalogue: nt-def-alpha-p-m-group-scheme. -/
structure GroupScheme.AlphaStructure (G : Over S) [GrpObj G] (p m : ℕ) [Fact p.Prime] where
  charP : (p : Γ(S, ⊤)) = 0
  equiv (T : Over S) : (T ⟶ G) ≃ {a : Γ(T.left, ⊤) // a ^ p ^ m = 0}
  map_mul {T : Over S} (x y : T ⟶ G) : (equiv T (x * y)).1 = (equiv T x).1 + (equiv T y).1
  naturality {T T' : Over S} (φ : T' ⟶ T) (x : T ⟶ G) :
    (equiv T' (φ ≫ x)).1 = φ.left.appTop.hom (equiv T x).1

/-- The additive group `{a ∈ R | a^{p^m} = 0}` of `p^m`-th roots of zero in a ring `R` with
`p = 0` (closed under addition because `(a + b)^{p^m} = a^{p^m} + b^{p^m}` in characteristic `p`).
See more: brinon-conrad-cmi, Example 7.1.7(3).
Catalogue: nt-def-alpha-p-m-group-scheme. -/
def GroupScheme.alphaSubgroup (R : Type u) [CommRing R] (p m : ℕ) [Fact p.Prime]
    (hp : (p : R) = 0) : AddSubgroup R where
  carrier := {a | a ^ p ^ m = 0}
  zero_mem' := zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  add_mem' {a b} ha hb := by
    rcases subsingleton_or_nontrivial R with hR | hR
    · exact Subsingleton.elim _ _
    have : CharP R p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp
    change (a + b) ^ p ^ m = 0
    rw [add_pow_char_pow, show a ^ p ^ m = 0 from ha, show b ^ p ^ m = 0 from hb, add_zero]
  neg_mem' {a} ha := by
    change (-a) ^ p ^ m = 0
    rw [neg_pow, show a ^ p ^ m = 0 from ha, mul_zero]

/-- The `S`-points of the base change `S ×_{Spec Γ(S)} Spec A` of an affine `Spec Γ(S, ⊤)`-scheme
`Spec A` (along `S ⟶ Spec Γ(S, ⊤)`): a `T`-point is a ring map `A → Γ(T, O_T)` restricting to
`Γ(S, O_S) → Γ(T, O_T)` on `Γ(S, O_S)`.
See more: brinon-conrad-cmi, Example 7.1.7(3).
Catalogue: nt-def-alpha-p-m-group-scheme. -/
noncomputable def GroupScheme.baseChangeHomEquiv {A : CommRingCat.{u}} (i : Γ(S, ⊤) ⟶ A)
    (T : Over S) :
    (T ⟶ (Over.pullback S.toSpecΓ).obj (Over.mk (Spec.map i))) ≃
      {f : A ⟶ Γ(T.left, ⊤) // i ≫ f = T.hom.appTop} where
  toFun x := ⟨(ΓSpecIso A).inv ≫ (x.left ≫ pullback.fst _ _).appTop, by
    have hc : (x.left ≫ pullback.fst _ _) ≫ Spec.map i = T.hom ≫ S.toSpecΓ := by
      rw [Category.assoc]
      refine (congrArg (x.left ≫ ·) pullback.condition).trans ?_
      rw [← Category.assoc]
      exact congrArg (· ≫ S.toSpecΓ) (Over.w x)
    rw [ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop, hc, Scheme.Hom.comp_appTop,
      Scheme.toSpecΓ_appTop, Iso.inv_hom_id_assoc]⟩
  invFun f := Over.homMk (pullback.lift (T.left.toSpecΓ ≫ Spec.map f.1) T.hom (by
      change (T.left.toSpecΓ ≫ Spec.map f.1) ≫ Spec.map i = _
      rw [Category.assoc, ← Spec.map_comp, f.2, ← Scheme.toSpecΓ_naturality]))
    (pullback.lift_snd _ _ _)
  left_inv x :=
    have key (h : T.left ⟶ Spec A) : T.left.toSpecΓ ≫ Spec.map ((ΓSpecIso A).inv ≫ h.appTop) = h :=
      by rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
        toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
    Over.OverMorphism.ext (pullback.hom_ext ((pullback.lift_fst _ _ _).trans (key _))
      ((pullback.lift_snd _ _ _).trans (Over.w x).symm))
  right_inv f := by
    apply Subtype.ext
    change (ΓSpecIso A).inv ≫ Scheme.Hom.appTop (pullback.lift _ _ _ ≫ pullback.fst _ _) = f.1
    rw [pullback.lift_fst, Scheme.Hom.comp_appTop, ← ΓSpecIso_inv_naturality_assoc,
      Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Category.comp_id]

/-- The functor of points of `α_{p^m}`: an `S`-scheme `T` goes to the additive group
`{a ∈ Γ(T, O_T) | a^{p^m} = 0}` (written multiplicatively), functorial by pullback of functions.
See more: brinon-conrad-cmi, Example 7.1.7(3).
Catalogue: nt-def-alpha-p-m-group-scheme. -/
noncomputable def GroupScheme.alphaFunctor (S : Scheme.{u}) (p m : ℕ) [Fact p.Prime]
    (hp : (p : Γ(S, ⊤)) = 0) : (Over S)ᵒᵖ ⥤ CommGrpCat.{u} where
  obj T := CommGrpCat.of (Multiplicative (alphaSubgroup Γ(T.unop.left, ⊤) p m
    (by rw [← map_natCast T.unop.hom.appTop.hom, hp, map_zero])))
  map φ := CommGrpCat.ofHom
    { toFun a := Multiplicative.ofAdd ⟨φ.unop.left.appTop.hom (Multiplicative.toAdd a).1,
        (map_pow _ _ _).symm.trans ((congrArg _ (Multiplicative.toAdd a).2).trans (map_zero _))⟩
      map_one' := Subtype.ext (map_zero _)
      map_mul' a b := Subtype.ext (map_add _ _ _) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The structure map `Γ(S, O_S) → Γ(S, O_S)[X]/(X^N)` of the coordinate ring of `α_{p^m}`
(`N = p^m`).
See more: brinon-conrad-cmi, Example 7.1.7(3).
Catalogue: nt-def-alpha-p-m-group-scheme. -/
noncomputable abbrev GroupScheme.alphaCoordHom (S : Scheme.{u}) (N : ℕ) :
    Γ(S, ⊤) ⟶ CommRingCat.of (AdjoinRoot (Polynomial.X ^ N : Polynomial Γ(S, ⊤))) :=
  CommRingCat.ofHom (algebraMap _ _)

/-- A `Γ(S, O_S)`-algebra map `Γ(S, O_S)[X]/(X^{p^m}) → Γ(T, O_T)` is the image `a` of `X`, a
function with `a^{p^m} = 0`.
See more: brinon-conrad-cmi, Example 7.1.7(3).
Catalogue: nt-def-alpha-p-m-group-scheme. -/
noncomputable def GroupScheme.alphaCoordHomEquiv (p m : ℕ) [Fact p.Prime]
    (hp : (p : Γ(S, ⊤)) = 0) (T : Over S) :
    {f : CommRingCat.of (AdjoinRoot (Polynomial.X ^ (p ^ m) : Polynomial Γ(S, ⊤))) ⟶
        Γ(T.left, ⊤) // alphaCoordHom S (p ^ m) ≫ f = T.hom.appTop} ≃
      alphaSubgroup Γ(T.left, ⊤) p m (by rw [← map_natCast T.hom.appTop.hom, hp, map_zero]) where
  toFun f := ⟨f.1.hom (AdjoinRoot.root _), by
    change _ ^ p ^ m = 0
    rw [← map_pow, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self, map_zero]⟩
  invFun a :=
    have h : Polynomial.eval₂ T.hom.appTop.hom a.1 (Polynomial.X ^ (p ^ m)) = 0 := by
      rw [Polynomial.eval₂_X_pow]; exact a.2
    ⟨CommRingCat.ofHom (AdjoinRoot.lift _ a.1 h), by ext r; exact AdjoinRoot.lift_of h⟩
  left_inv f := by
    have h : Polynomial.eval₂ T.hom.appTop.hom (f.1.hom (AdjoinRoot.root _))
        (Polynomial.X ^ (p ^ m) : Polynomial Γ(S, ⊤)) = 0 := by
      rw [Polynomial.eval₂_X_pow, ← map_pow, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self,
        map_zero]
    dsimp only
    apply Subtype.ext
    apply CommRingCat.hom_ext
    apply AdjoinRoot.ringHom_ext
    · rw [CommRingCat.hom_ofHom]
      exact (AdjoinRoot.lift_comp_of h).trans (congrArg CommRingCat.Hom.hom f.2).symm
    · exact AdjoinRoot.lift_root h
  right_inv a := Subtype.ext (AdjoinRoot.lift_root (by rw [Polynomial.eval₂_X_pow]; exact a.2))

/-- The underlying `S`-scheme of `α_{p^m}` (`N = p^m`): the base change along
`S ⟶ Spec Γ(S, O_S)` of `Spec Γ(S, O_S)[X]/(X^N)`, i.e. `Spec_S O_S[X]/(X^N)`.
See more: brinon-conrad-cmi, Example 7.1.7(3).
Catalogue: nt-def-alpha-p-m-group-scheme. -/
noncomputable abbrev GroupScheme.alphaObj (S : Scheme.{u}) (N : ℕ) : Over S :=
  (Over.pullback S.toSpecΓ).obj (Over.mk (Spec.map (alphaCoordHom S N)))

/-- `Spec_S O_S[X]/(X^{p^m})` represents `T ↦ {a ∈ Γ(T, O_T) | a^{p^m} = 0}`.
See more: brinon-conrad-cmi, Example 7.1.7(3).
Catalogue: nt-def-alpha-p-m-group-scheme. -/
noncomputable def GroupScheme.alphaRepresentableBy (S : Scheme.{u}) (p m : ℕ) [Fact p.Prime]
    (hp : (p : Γ(S, ⊤)) = 0) :
    (alphaFunctor S p m hp ⋙ forget _).RepresentableBy (alphaObj S (p ^ m)) where
  homEquiv {T} := ((baseChangeHomEquiv _ T).trans (alphaCoordHomEquiv p m hp T)).trans
    Multiplicative.ofAdd
  homEquiv_comp φ g := by
    refine congrArg Multiplicative.ofAdd (Subtype.ext ?_)
    simp only [Equiv.trans_apply, Function.comp_apply]
    exact congrArg (fun f => f.hom (AdjoinRoot.root (Polynomial.X ^ (p ^ m) : Polynomial Γ(S, ⊤))))
      (show (baseChangeHomEquiv (alphaCoordHom S (p ^ m)) _ (φ ≫ g)).1 =
        (baseChangeHomEquiv (alphaCoordHom S (p ^ m)) _ g).1 ≫ φ.left.appTop from rfl)

/-- The group scheme `α_{p^m}` over an `𝔽_p`-scheme `S` (`p = 0` in `Γ(S, O_S)`):
`Spec_S O_S[X]/(X^{p^m})` with the additive group law of its functor of points
`T ↦ {a ∈ Γ(T, O_T) | a^{p^m} = 0}` (`CommGrpObj.ofRepresentableBy`), i.e. `X` primitive; it is
the kernel of `F^m` on `𝔾_a`.
See more: brinon-conrad-cmi, Example 7.1.7(3).
Catalogue: nt-def-alpha-p-m-group-scheme. -/
noncomputable def GroupScheme.alpha (S : Scheme.{u}) (p m : ℕ) [Fact p.Prime]
    (hp : (p : Γ(S, ⊤)) = 0) : CommGrp (Over S) :=
  letI := CommGrpObj.ofRepresentableBy _ (alphaFunctor S p m hp) (alphaRepresentableBy S p m hp)
  ⟨alphaObj S (p ^ m)⟩

/-- An infinitesimal group scheme over a field `k`: a finite group scheme over `k` whose underlying
space is connected (equivalently `G_red = Spec k`, as `G(k) ≠ ∅`).
See more: brinon-conrad-cmi, Example 7.1.7(4).
Catalogue: nt-def-infinitesimal-group-scheme. -/
structure GroupScheme.IsInfinitesimal {k : Type u} [Field k] (G : Over (Spec (.of k))) [GrpObj G] :
    Prop where
  isFinite : IsFinite G.hom
  connectedSpace : ConnectedSpace G.left

end AlgebraicGeometry
