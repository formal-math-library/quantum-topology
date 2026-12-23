import Canon.AlgebraicGeometry.HodgeStructure.Basic
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.CommGrp_
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Sites.LocallySurjective

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj

noncomputable section

namespace AlgebraicGeometry.Scheme

variable (S : Scheme.{u})

/-- `(F_n)` is l.c.c.: `F_n` are `ℤ/ℓⁿ`-sheaves represented finite étale, `F_m ⊗ ℤ/ℓⁿ ≅ F_n`.
See more: deligne-bourbaki-355, §3, (3.1).
Original citation: Milne (2013), Lectures on Étale Cohomology, §19.
See more: Stacks Project, Tag 03UM; Kindler and Rülling, Introductory course on ℓ-adic sheaves and
their ramification theory on curves, arXiv:1409.6899.
Catalogue: nt-def-lisse-l-adic-sheaf. -/
def IsLisseEllAdic (ℓ : ℕ) : ObjectProperty (ℕᵒᵖ ⥤ S.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) := fun F =>
  (∀ n, Presheaf.IsSheaf S.smallEtaleTopology (F.obj (op n))) ∧
  (∀ n, ((ℓ : ℤ) ^ n) • 𝟙 (F.obj (op n)) = 0) ∧
  (∀ n, ∃ G : Over S, IsFinite G.hom ∧ AlgebraicGeometry.Etale G.hom ∧ Nonempty
    (F.obj (op n) ⋙ CategoryTheory.forget AddCommGrpCat ≅ (Etale.forget S).op ⋙ yoneda.obj G)) ∧
  (∀ n m (h : n ≤ m), Presheaf.IsLocallySurjective S.smallEtaleTopology (F.map (homOfLE h).op)) ∧
  ∀ n m (h : n ≤ m) (U : S.Etaleᵒᵖ) (s : (F.obj (op m)).obj U),
    (F.map (homOfLE h).op).app U s = 0 →
      Presheaf.imageSieve (((ℓ : ℤ) ^ n) • 𝟙 (F.obj (op m))) s ∈ S.smallEtaleTopology U.unop

/-- The category of l.c.c. `ℤ_ℓ`-sheaves on `S`: morphisms are morphisms of projective systems.
See more: deligne-bourbaki-355, §3, (3.1).
Original citation: Milne (2013), Lectures on Étale Cohomology, §19.
See more: Stacks Project, Tag 03UM; Kindler and Rülling, Introductory course on ℓ-adic sheaves and
their ramification theory on curves, arXiv:1409.6899.
Catalogue: nt-def-lisse-l-adic-sheaf. -/
abbrev LisseEllAdicSheaf (ℓ : ℕ) := (IsLisseEllAdic S ℓ).FullSubcategory

/-- `ℓ`-isogenies: `f` with `g`, `k`, `gf = fg = ℓᵏ` (kernel and cokernel killed by a power of `ℓ`).
See more: deligne-bourbaki-355, §3, (3.1).
Catalogue: nt-def-lisse-ql-sheaf. -/
def LisseEllAdicSheaf.isogenies (ℓ : ℕ) : MorphismProperty (LisseEllAdicSheaf S ℓ) :=
  fun F G f => ∃ (g : G ⟶ F) (k : ℕ), (f ≫ g).hom = ((ℓ : ℤ) ^ k) • 𝟙 F.obj ∧
    (g ≫ f).hom = ((ℓ : ℤ) ^ k) • 𝟙 G.obj

/-- l.c.c. `ℚ_ℓ`-sheaves: l.c.c. `ℤ_ℓ`-sheaves modulo those killed by a power of `ℓ`.
See more: deligne-bourbaki-355, §3, (3.1).
Catalogue: nt-def-lisse-ql-sheaf. -/
abbrev LisseQlSheaf (ℓ : ℕ) := (LisseEllAdicSheaf.isogenies S ℓ).Localization

/-- Families `(f_ℓ)`: `ℓ`-isogenies on `T`, isomorphisms off `T` and at all but finitely many `ℓ`.
See more: deligne-bourbaki-355, §3, (3.1).
Catalogue: nt-def-at-sheaf-l-c-c-for-a-set-of-primes-t-and-its-limit-over-infi. -/
def adelicIsogenies (T : Set Nat.Primes) :
    MorphismProperty (∀ ℓ : Nat.Primes, LisseEllAdicSheaf S ℓ) := fun _ _ f =>
  (∀ ℓ ∈ T, LisseEllAdicSheaf.isogenies S ℓ (f ℓ)) ∧ (∀ ℓ ∉ T, IsIso (f ℓ)) ∧
    {ℓ | ¬ IsIso (f ℓ)}.Finite

/-- l.c.c. `A_T`-sheaves: `ℚ_ℓ`-sheaves at `ℓ ∈ T`, `ℤ_ℓ`-sheaves at `ℓ ∉ T` (`T = ∅`: `ℤ̂`).
See more: deligne-bourbaki-355, §3, (3.1).
Catalogue: nt-def-at-sheaf-l-c-c-for-a-set-of-primes-t-and-its-limit-over-infi. -/
abbrev LisseAdelicSheaf (T : Set Nat.Primes) := (adelicIsogenies S T).Localization

/-- Elliptic curve over `S`: proper, smooth of relative dimension 1, geometrically connected group.
See more: deligne-bourbaki-355, §3, (3.1), unnumbered.
Catalogue: nt-def-elliptic-curve-up-to-isogeny. -/
def IsEllipticCurve : ObjectProperty (CommGrp (Over S)) := fun E =>
  IsProper E.X.hom ∧ SmoothOfRelativeDimension 1 E.X.hom ∧ GeometricallyConnected E.X.hom

/-- The category of elliptic curves over `S` and homomorphisms.
See more: deligne-bourbaki-355, §3, (3.1), unnumbered.
Catalogue: nt-def-elliptic-curve-up-to-isogeny. -/
abbrev EllipticCurve := (IsEllipticCurve S).FullSubcategory

/-- Isogenies: homomorphisms that are finite, flat and surjective.
See more: deligne-bourbaki-355, §3, (3.1), unnumbered.
Catalogue: nt-def-elliptic-curve-up-to-isogeny. -/
def EllipticCurve.isogenies : MorphismProperty (EllipticCurve S) := fun _ _ f =>
  IsFinite ((CommGrp.forget _).map f.hom).left ∧ Flat ((CommGrp.forget _).map f.hom).left ∧
    Surjective ((CommGrp.forget _).map f.hom).left

/-- Elliptic curves over `S` up to isogeny: isogenies formally inverted.
See more: deligne-bourbaki-355, §3, (3.1), unnumbered.
Catalogue: nt-def-elliptic-curve-up-to-isogeny. -/
abbrev EllipticCurveUpToIsogeny := (EllipticCurve.isogenies S).Localization

/-- `S[ε] = S ×_ℤ Spec ℤ[ε]` over `S`.
See more: deligne-bourbaki-355, §3, (3.2).
Catalogue: nt-def-relative-lie-algebra-of-an-elliptic-curve. -/
abbrev dualNumberLine : Over S := Over.mk (prod.fst : S ⨯ Spec (.of (DualNumber (ULift.{u} ℤ))) ⟶ S)

/-- The zero section `S → S[ε]`, `ε ↦ 0`.
See more: deligne-bourbaki-355, §3, (3.2).
Catalogue: nt-def-relative-lie-algebra-of-an-elliptic-curve. -/
def dualNumberZero : 𝟙_ (Over S) ⟶ dualNumberLine S :=
  Over.homMk (prod.lift (𝟙 S) (specULiftZIsTerminal.from S ≫ Spec.map (CommRingCat.ofHom
    (TrivSqZeroExt.fstHom (ULift.{u} ℤ) (ULift.{u} ℤ) (ULift.{u} ℤ)).toRingHom)))
    (prod.lift_fst _ _)

variable {S}

/-- `E_N(U) = {x : U → E | x^N = 1}`, the `U`-points of the kernel of `[N]`.
See more: deligne-bourbaki-355, §3, (3.2).
Catalogue: nt-def-tate-module-3. -/
def torsionPoints (E : CommGrp (Over S)) (N : ℕ) (U : Over S) : Subgroup (U ⟶ E.X) :=
  (powMonoidHom N : (U ⟶ E.X) →* (U ⟶ E.X)).ker

/-- `E_N` as a presheaf of abelian groups on `S`-schemes (its functor of points).
See more: deligne-bourbaki-355, §3, (3.2).
Catalogue: nt-def-tate-module-3. -/
def torsionPresheaf (E : CommGrp (Over S)) (N : ℕ) : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := .of (Additive (torsionPoints E N U.unop))
  map {U V} f := AddCommGrpCat.ofHom (MonoidHom.toAdditive
    (show torsionPoints E N U.unop →* torsionPoints E N V.unop from
    { toFun x := ⟨f.unop ≫ x.1, by
        rw [torsionPoints, MonoidHom.mem_ker, powMonoidHom_apply, ← MonObj.comp_pow,
          show x.1 ^ N = 1 from x.2, MonObj.comp_one]⟩
      map_one' := Subtype.ext (MonObj.comp_one _)
      map_mul' x y := Subtype.ext (MonObj.comp_mul _ x.1 y.1) }))
  map_id U := by ext x; exact Subtype.ext (Category.id_comp _)
  map_comp f g := by ext x; exact Subtype.ext (Category.assoc _ _ _)

/-- The transition `E_{ℓⁿ⁺¹} → E_{ℓⁿ}`, multiplication by `ℓ`.
See more: deligne-bourbaki-355, §3, (3.2).
Catalogue: nt-def-tate-module-3. -/
def torsionPresheaf.mulEll (E : CommGrp (Over S)) (ℓ n : ℕ) :
    torsionPresheaf E (ℓ ^ (n + 1)) ⟶ torsionPresheaf E (ℓ ^ n) where
  app U := AddCommGrpCat.ofHom (MonoidHom.toAdditive
    (show torsionPoints E (ℓ ^ (n + 1)) U.unop →* torsionPoints E (ℓ ^ n) U.unop from
    { toFun x := ⟨x.1 ^ ℓ, by
        rw [torsionPoints, MonoidHom.mem_ker, powMonoidHom_apply, ← pow_mul, ← pow_succ']
        exact x.2⟩
      map_one' := Subtype.ext (one_pow ℓ)
      map_mul' x y := Subtype.ext (mul_pow x.1 y.1 ℓ) }))
  naturality U V f := by ext x; exact Subtype.ext (MonObj.comp_pow _ _ _).symm

/-- `T_ℓ(E)`: the system `(E_{ℓⁿ})_n` on `S_ét`; `E_{ℓᵐ} → E_{ℓⁿ}` is multiplication by `ℓ^{m-n}`.
See more: deligne-bourbaki-355, §3, (3.2).
Catalogue: nt-def-tate-module-3. -/
def ellAdicTateModule (E : CommGrp (Over S)) (ℓ : ℕ) : ℕᵒᵖ ⥤ S.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} :=
  Functor.ofOpSequence (X := fun n => torsionPresheaf E (ℓ ^ n)) (torsionPresheaf.mulEll E ℓ) ⋙
    (Functor.whiskeringLeft _ _ _).obj (Etale.forget S).op

/-- `T(E)`: the `ℤ̂`-sheaf `(T_ℓ(E))_ℓ`, given each `T_ℓ(E)` is lisse (true in characteristic 0).
See more: deligne-bourbaki-355, §3, (3.2).
Catalogue: nt-def-adelic-tate-module. -/
def adelicTateModule (E : CommGrp (Over S))
    (h : ∀ ℓ : Nat.Primes, IsLisseEllAdic S ℓ (ellAdicTateModule E ℓ)) : LisseAdelicSheaf S ∅ :=
  (adelicIsogenies S ∅).Q.obj fun ℓ => ⟨ellAdicTateModule E ℓ, h ℓ⟩

/-- `V_f(E) = T(E) ⊗ ℚ`: the image of `(T_ℓ(E))_ℓ` among `A_f`-sheaves (`T` = all primes).
See more: deligne-bourbaki-355, §3, (3.2).
Catalogue: nt-def-rational-tate-module-2. -/
def rationalTateModule (E : CommGrp (Over S))
    (h : ∀ ℓ : Nat.Primes, IsLisseEllAdic S ℓ (ellAdicTateModule E ℓ)) : LisseAdelicSheaf S .univ :=
  (adelicIsogenies S Set.univ).Q.obj fun ℓ => ⟨ellAdicTateModule E ℓ, h ℓ⟩

/-- `Lie(E/S)(U) = ker(E(U[ε]) → E(U))`, restriction along `ε ↦ 0`.
See more: deligne-bourbaki-355, §3, (3.2).
Catalogue: nt-def-relative-lie-algebra-of-an-elliptic-curve. -/
def liePoints (E : CommGrp (Over S)) (U : Over S) : Subgroup (U ⊗ dualNumberLine S ⟶ E.X) where
  carrier := {x | lift (𝟙 U) (toUnit U ≫ dualNumberZero S) ≫ x = 1}
  one_mem' := MonObj.comp_one _
  mul_mem' {x y} (hx : _ = 1) (hy : _ = 1) := by
    show _ ≫ (x * y) = 1; rw [MonObj.comp_mul, hx, hy, _root_.mul_one]
  inv_mem' {x} (hx : _ = 1) := by show _ ≫ x⁻¹ = 1; rw [GrpObj.comp_inv, hx, _root_.inv_one]

/-- `T_∞(E) = Lie(E/S)`, the presheaf `U ↦ ker(E(U[ε]) → E(U))` on `S`-schemes (dual to `ω`).
See more: deligne-bourbaki-355, §3, (3.2).
Catalogue: nt-def-relative-lie-algebra-of-an-elliptic-curve. -/
def relativeLieAlgebra (E : CommGrp (Over S)) : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := .of (Additive (liePoints E U.unop))
  map {U V} f := AddCommGrpCat.ofHom (MonoidHom.toAdditive
    (show liePoints E U.unop →* liePoints E V.unop from
    { toFun x := ⟨f.unop ▷ _ ≫ x.1, by
        have key : lift (𝟙 V.unop) (toUnit V.unop ≫ dualNumberZero S) ≫ f.unop ▷ _ =
            f.unop ≫ lift (𝟙 U.unop) (toUnit U.unop ≫ dualNumberZero S) := by
          simp only [lift_whiskerRight, Category.id_comp, comp_lift, Category.comp_id,
            comp_toUnit_assoc]
        show _ ≫ _ = 1
        rw [← Category.assoc, key, Category.assoc, show _ ≫ x.1 = 1 from x.2, MonObj.comp_one]⟩
      map_one' := Subtype.ext (MonObj.comp_one _)
      map_mul' x y := Subtype.ext (MonObj.comp_mul _ x.1 y.1) }))
  map_id U := by
    ext x
    exact Subtype.ext (by
      simp only [unop_id, id_whiskerRight, Category.id_comp, Subtype.coe_eta,
        ConcreteCategory.hom_ofHom, MonoidHom.toAdditive_apply_apply, MonoidHom.coe_mk,
        OneHom.coe_mk, ofMul_toMul, AddCommGrpCat.hom_id, AddMonoidHom.id_apply])
  map_comp f g := by
    ext x
    exact Subtype.ext (by
      simp only [unop_comp, comp_whiskerRight, Category.assoc, ConcreteCategory.hom_ofHom,
        MonoidHom.toAdditive_apply_apply, MonoidHom.coe_mk, OneHom.coe_mk,
        AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, MonoidHom.coe_toAdditive,
        Function.comp_apply, toMul_ofMul])

/-- `ℤ[ε] → B`, `ε ↦ e`, for `e² = 0` (maps `U → Spec ℤ[ε]` are square-zero sections on `U`).
See more: deligne-bourbaki-355, §3, (3.2).
Catalogue: nt-def-relative-lie-algebra-of-an-elliptic-curve. -/
def dualNumberEval {B : Type u} [CommRing B] (e : B) (he : e * e = 0) :
    DualNumber (ULift.{u} ℤ) →+* B where
  toFun x := (x.fst.down : B) + (x.snd.down : B) * e
  map_one' := by
    simp only [TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, ULift.one_down, ULift.zero_down,
      Int.cast_one, Int.cast_zero, zero_mul, add_zero]
  map_mul' x y := by
    simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, ULift.mul_down, ULift.add_down,
      smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Int.cast_mul, Int.cast_add]
    linear_combination -((x.snd.down : B) * y.snd.down) * he
  map_zero' := by
    simp only [TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero, ULift.zero_down, Int.cast_zero,
      zero_mul, add_zero]
  map_add' x y := by
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, ULift.add_down, Int.cast_add]
    ring

/-- The scaling `[a] : U[ε] → U[ε]` over `U`, `ε ↦ a ε`, for `a ∈ Γ(U, 𝒪_U)`.
See more: deligne-bourbaki-355, §3, (3.2).
Catalogue: nt-def-relative-lie-algebra-of-an-elliptic-curve. -/
def dualNumberLine.scale (U : Over S) (a : Γ(U.left, ⊤)) :
    U ⊗ dualNumberLine S ⟶ U ⊗ dualNumberLine S :=
  lift (fst U _) (Over.homMk (prod.lift (U ⊗ dualNumberLine S).hom
    ((U ⊗ dualNumberLine S).left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (dualNumberEval
      ((fst U (dualNumberLine S)).left.appTop a * ((snd U (dualNumberLine S)).left ≫
        prod.snd).appTop ((ΓSpecIso (.of (DualNumber (ULift.{u} ℤ)))).inv DualNumber.eps))
      (by
        rw [_root_.mul_mul_mul_comm, ← map_mul, ← map_mul, ← map_mul, DualNumber.eps_mul_eps,
          map_zero, map_zero, mul_zero])))))
    (prod.lift_fst _ _))

/-- The `𝒪`-action on `T_∞(E)`: `a • x = x ∘ [a]`, `[a]` induced by `ε ↦ a ε`. The module
laws (in particular `(a + b) • x = a • x + b • x`) are not recorded here.
See more: deligne-bourbaki-355, §3, (3.2).
Catalogue: nt-def-relative-lie-algebra-of-an-elliptic-curve. -/
instance relativeLieAlgebra.instSMul (E : CommGrp (Over S)) (U : (Over S)ᵒᵖ) :
    SMul Γ(U.unop.left, ⊤) ((relativeLieAlgebra E).obj U) where
  smul a x := Additive.ofMul ⟨dualNumberLine.scale U.unop a ≫ (Additive.toMul x).1, by
    let D := CommRingCat.of (DualNumber (ULift.{u} ℤ))
    have ext_eps {X : Scheme.{u}} (p q : X ⟶ Spec D)
        (h : p.appTop ((ΓSpecIso D).inv DualNumber.eps) =
          q.appTop ((ΓSpecIso D).inv DualNumber.eps)) : p = q := by
      refine ext_of_isAffine ((cancel_epi (ΓSpecIso D).inv).1 ?_)
      ext1
      ext y
      · have hy : y = ((y.down : ℤ) : ULift.{u} ℤ) := by ext; rw [ULift.down_intCast, Int.cast_id]
        rw [RingHom.comp_apply, RingHom.comp_apply, hy]
        simp only [map_intCast]
      · exact h
    have eval_eps {X : Scheme.{u}} (e : Γ(X, ⊤)) (he : e * e = 0) :
        (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (dualNumberEval e he))).appTop
          ((ΓSpecIso D).inv DualNumber.eps) = e := by
      simp only [Hom.comp_appTop, CommRingCat.comp_apply, toSpecΓ_appTop, dualNumberEval]
      rw [← CommRingCat.comp_apply (ΓSpecIso D).inv, ← ΓSpecIso_inv_naturality]
      simp only [CommRingCat.comp_apply, CommRingCat.hom_ofHom, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, Iso.inv_hom_id_apply, DualNumber.fst_eps, DualNumber.snd_eps,
        ULift.zero_down, ULift.one_down, Int.cast_zero, Int.cast_one, zero_add, _root_.one_mul]
    have h0 : ((toUnit U.unop).left ≫ (dualNumberZero S).left ≫ prod.snd).appTop
        ((ΓSpecIso D).inv DualNumber.eps) = 0 := by
      have := congrArg (fun φ => φ.hom DualNumber.eps) (ΓSpecIso_inv_naturality (CommRingCat.ofHom
        (TrivSqZeroExt.fstHom (ULift.{u} ℤ) (ULift.{u} ℤ) (ULift.{u} ℤ)).toRingHom))
      simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at this
      simp only [dualNumberZero, Over.homMk_left, Category.assoc, prod.lift_snd, Hom.comp_appTop,
        CommRingCat.comp_apply, D]
      rw [← this]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, TrivSqZeroExt.fstHom_apply,
        DualNumber.fst_eps, map_zero]
    let z := lift (𝟙 U.unop) (toUnit U.unop ≫ dualNumberZero S)
    have hz : z.left ≫ (snd U.unop (dualNumberLine S)).left ≫ prod.snd =
        (toUnit U.unop).left ≫ (dualNumberZero S).left ≫ prod.snd := by
      rw [← Category.assoc, ← Over.comp_left, lift_snd, Over.comp_left, Category.assoc]
    have key : z ≫ dualNumberLine.scale U.unop a = z := by
      refine CartesianMonoidalCategory.hom_ext _ _ (by
        simp only [z, dualNumberLine.scale, Category.assoc, lift_fst]) ?_
      simp only [dualNumberLine.scale, Category.assoc, lift_snd]
      ext1
      refine prod.hom_ext ((Over.w _).trans (Over.w _).symm) ?_
      simp only [Over.comp_left, Over.homMk_left, Category.assoc, prod.lift_snd]
      apply ext_eps
      rw [hz, h0, Hom.comp_appTop, CommRingCat.comp_apply, eval_eps, map_mul,
        ← CommRingCat.comp_apply ((snd U.unop (dualNumberLine S)).left ≫ prod.snd).appTop,
        ← Hom.comp_appTop, hz, h0, mul_zero]
    show z ≫ _ ≫ _ = 1
    rw [← Category.assoc, key]
    exact (Additive.toMul x).2⟩

end AlgebraicGeometry.Scheme
