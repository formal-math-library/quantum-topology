import Canon.AlgebraicGeometry.Group.FormalGroupLaw
import Canon.AlgebraicGeometry.Group.Multiplicative
import Canon.AlgebraicGeometry.Spectral.FormalGroup.Completion
import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.FormalGroup.Basic

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry

variable {R : Type u} [CommRing R]

variable (R) in
/-- The additive group `Ga` over `R`: the library's `additiveGroupFunctor` on `R`-algebras. -/
abbrev additiveGroupOver : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u} :=
  forget₂ (CommAlgCat.{u} R) CommRingCat.{u} ⋙ additiveGroupFunctor

variable (R) in
/-- The multiplicative group `Gm` over `R`: the library's `multiplicativeGroupFunctor` on
`R`-algebras, written additively (`Additive Bˣ`). -/
abbrev multiplicativeGroupOver : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u} :=
  forget₂ (CommAlgCat.{u} R) CommRingCat.{u} ⋙ multiplicativeGroupFunctor ⋙
    CommGrpCat.toAddCommGrp

variable (R) in
/-- The 2-dimensional group `Ga × Ga` over `R`, `B ↦ B × B`. -/
def additivePlaneOver : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u} where
  obj B := AddCommGrpCat.of (B × B)
  map φ := AddCommGrpCat.ofHom
    (AddMonoidHom.prodMap φ.hom.toRingHom.toAddMonoidHom φ.hom.toRingHom.toAddMonoidHom)
  map_id _ := AddCommGrpCat.ext fun _ => rfl
  map_comp _ _ := AddCommGrpCat.ext fun _ => rfl

/-- A coefficient of total degree `< n` of a lift of the class of `p` modulo
`(x₁, x₂)ⁿ` is the coefficient of `p`. -/
private theorem coeff_out_of_eq {n : ℕ}
    (q : MvPolynomial (Fin 2) R ⧸ MvPolynomial.idealOfVars (Fin 2) R ^ n)
    (p : MvPolynomial (Fin 2) R) (hq : q = Ideal.Quotient.mk _ p) (m : Fin 2 →₀ ℕ)
    (hm : Finsupp.degree m < n) : (Quotient.out q).coeff m = p.coeff m := by
  have h : Quotient.out q - p ∈ MvPolynomial.idealOfVars (Fin 2) R ^ n := by
    rw [← Ideal.Quotient.eq, Ideal.Quotient.mk_out, hq]
  rw [← sub_eq_zero, ← MvPolynomial.coeff_sub]
  exact (MvPolynomial.mem_pow_idealOfVars_iff' n _).1 h m hm

/-- Agreement: the formal completion of `Ga` at `0` is the nilradical,
`Ĝa(B) = {b ∈ B : b nilpotent}`, not all of `Ga(B)`. Catches a formal completion that drops the
reduction-to-`e` condition on `B_red`.
Catalogue: ht-def-trivializable-algebraic-group. -/
theorem mem_formalCompletionAtIdentity_additiveGroupOver {B : CommAlgCat.{u} R} (b : B) :
    b ∈ formalCompletionAtIdentity (additiveGroupOver R) B ↔ IsNilpotent b := by
  have key : Ideal.Quotient.mk (nilradical (B : Type u)) b = 0 ↔ IsNilpotent b :=
    Ideal.Quotient.eq_zero_iff_mem.trans mem_nilradical
  exact AddMonoidHom.mem_ker.trans key

/-- Agreement: the formal completion of `Gm` at `1` is `Ĝm(B) = {u ∈ Bˣ : u − 1 nilpotent}`
(the identity of `Gm` is `1`, not `0`). Catches a formal completion that is all of `G(B)`.
Catalogue: ht-def-trivializable-algebraic-group. -/
theorem mem_formalCompletionAtIdentity_multiplicativeGroupOver {B : CommAlgCat.{u} R} (u : Bˣ) :
    Additive.ofMul u ∈ formalCompletionAtIdentity (multiplicativeGroupOver R) B ↔
      IsNilpotent ((u : B) - 1) := by
  have key : Ideal.Quotient.mk (nilradical (B : Type u)) (u : B) = 1 ↔
      IsNilpotent ((u : B) - 1) := by
    rw [← map_one (Ideal.Quotient.mk (nilradical (B : Type u))), Ideal.Quotient.eq,
      mem_nilradical]
  refine AddMonoidHom.mem_ker.trans (Iff.trans ⟨fun h => ?_, fun h => ?_⟩ key)
  · exact congrArg (fun v => ((Additive.toMul v : (B ⧸ nilradical (B : Type u))ˣ) :
      B ⧸ nilradical (B : Type u))) h
  · apply Additive.toMul.injective
    apply Units.ext
    exact h

/-- `(a, b) ∈ (Ga × Ga)^(B)` iff `a` and `b` are nilpotent. -/
private theorem mem_formalCompletionAtIdentity_additivePlaneOver {B : CommAlgCat.{u} R}
    (a b : B) :
    ((a, b) : (additivePlaneOver R).obj B) ∈
        formalCompletionAtIdentity (additivePlaneOver R) B ↔
      IsNilpotent a ∧ IsNilpotent b := by
  have key : (Ideal.Quotient.mk (nilradical (B : Type u)) a,
      Ideal.Quotient.mk (nilradical (B : Type u)) b) = 0 ↔ IsNilpotent a ∧ IsNilpotent b := by
    rw [Prod.mk_eq_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem,
      mem_nilradical, mem_nilradical]
  exact AddMonoidHom.mem_ker.trans key

variable (R) in
/-- The coordinate `x(b) = b` of `Ga` at `0`. -/
def additiveCoordinate : Coordinate (additiveGroupOver R) where
  equiv _ :=
    { toFun g := ⟨g.1, mem_nilradical.2
        ((mem_formalCompletionAtIdentity_additiveGroupOver g.1).1 g.2)⟩
      invFun b := ⟨b.1,
        (mem_formalCompletionAtIdentity_additiveGroupOver b.1).2 (mem_nilradical.1 b.2)⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  equiv_zero _ := rfl
  equiv_naturality _ _ _ _ := rfl

variable (R) in
/-- The coordinate `x(u) = u − 1` of `Gm` at `1`. -/
def multiplicativeCoordinate : Coordinate (multiplicativeGroupOver R) where
  equiv B :=
    { toFun g := ⟨((Additive.toMul g.1 : Bˣ) : B) - 1, mem_nilradical.2
        ((mem_formalCompletionAtIdentity_multiplicativeGroupOver
          (Additive.toMul g.1 : Bˣ)).1 g.2)⟩
      invFun b := ⟨Additive.ofMul (mem_nilradical.1 b.2).isUnit_one_add.unit,
        (mem_formalCompletionAtIdentity_multiplicativeGroupOver _).2
          (by simpa using mem_nilradical.1 b.2)⟩
      left_inv g := Subtype.ext (Additive.toMul.injective (Units.ext
        (show 1 + (((Additive.toMul g.1 : Bˣ) : B) - 1) = ((Additive.toMul g.1 : Bˣ) : B) by
          ring)))
      right_inv b := Subtype.ext (show (1 + (b : B)) - 1 = (b : B) by ring) }
  equiv_zero B := sub_self (1 : B)
  equiv_naturality := @fun B _ φ g _ _ => by
    change φ.hom ((Additive.toMul g : Bˣ) : B) - 1 = φ.hom (((Additive.toMul g : Bˣ) : B) - 1)
    rw [map_sub, map_one]

/-- Test (Behrens §1.2, Remark 1.2.12): the coordinate `x(b) = b` of `Ga` over `ℤ`.
Catalogue: ht-def-trivializable-algebraic-group. -/
def additiveCoordinateInt : Coordinate (additiveGroupOver ℤ) :=
  additiveCoordinate ℤ

/-- Test (Behrens §1.2, Remark 1.2.12): the coordinate `x(u) = u − 1` of `Gm` over `ℤ`.
Catalogue: ht-def-trivializable-algebraic-group. -/
def multiplicativeCoordinateInt : Coordinate (multiplicativeGroupOver ℤ) :=
  multiplicativeCoordinate ℤ

/-- Test (Behrens §1.2, Remark 1.2.12): `Ga` is trivializable (over any `R`, in particular
over `ℤ`). Catches a notion of coordinate no honest group satisfies, or a trivializability
that asks for something other than a coordinate.
Catalogue: ht-def-trivializable-algebraic-group. -/
theorem isTrivializable_additiveGroupOver : IsTrivializable (additiveGroupOver R) :=
  ⟨additiveCoordinate R⟩

/-- Test (Behrens §1.2, Remark 1.2.12): `Gm` is trivializable (over any `R`, in particular
over `ℤ`). Catches a formal completion or coordinate taken at `0` rather than at the identity
`1` of `Gm`, and a trivializability that is not the existence of a coordinate.
Catalogue: ht-def-trivializable-algebraic-group. -/
theorem isTrivializable_multiplicativeGroupOver : IsTrivializable (multiplicativeGroupOver R) :=
  ⟨multiplicativeCoordinate R⟩

variable (R) in
/-- The test algebra `R[ε₁, ε₂]/(ε₁, ε₂)²`. -/
abbrev dualPlane : CommAlgCat.{u} R := CommAlgCat.of R (TrivSqZeroExt R (R × R))

variable (R) in
/-- The test algebra `R[ε]/ε²`. -/
abbrev dualLine : CommAlgCat.{u} R := CommAlgCat.of R (TrivSqZeroExt R R)

/-- The linear form `(m₁, m₂) ↦ c m₁ + d m₂`, inducing `εᵢ ↦ cᵢ ε`. -/
private def planeForm (c d : R) : (R × R) →ₗ[R] R :=
  c • LinearMap.fst R R R + d • LinearMap.snd R R R

private theorem planeForm_apply (c d : R) (m : R × R) :
    planeForm c d m = c * m.1 + d * m.2 := by
  simp [planeForm]

/-- The point `(ε₁, ε₂)` of `(Ga × Ga)^(R[ε₁, ε₂]/(ε₁, ε₂)²)`. -/
private def planePoint : formalCompletionAtIdentity (additivePlaneOver R) (dualPlane R) :=
  ⟨((TrivSqZeroExt.inr (1, 0) : TrivSqZeroExt R (R × R)), TrivSqZeroExt.inr (0, 1)),
    (mem_formalCompletionAtIdentity_additivePlaneOver _ _).2
      ⟨⟨2, by rw [pow_two, TrivSqZeroExt.inr_mul_inr]⟩,
        ⟨2, by rw [pow_two, TrivSqZeroExt.inr_mul_inr]⟩⟩⟩

/-- The point `(c ε, d ε)` of `(Ga × Ga)^(R[ε]/ε²)`. -/
private def linePoint (c d : R) : formalCompletionAtIdentity (additivePlaneOver R) (dualLine R) :=
  ⟨((TrivSqZeroExt.inr c : TrivSqZeroExt R R), TrivSqZeroExt.inr d),
    (mem_formalCompletionAtIdentity_additivePlaneOver _ _).2
      ⟨⟨2, by rw [pow_two, TrivSqZeroExt.inr_mul_inr]⟩,
        ⟨2, by rw [pow_two, TrivSqZeroExt.inr_mul_inr]⟩⟩⟩

/-- Naturality of a coordinate of `Ga × Ga` along `εᵢ ↦ cᵢ ε`. -/
private theorem coord_linePoint (x : Coordinate (additivePlaneOver R)) (c d : R) :
    ((x.equiv _ (linePoint c d) : dualLine R) : TrivSqZeroExt R R) =
      TrivSqZeroExt.map (planeForm c d) (x.equiv _ planePoint : dualPlane R) := by
  let φ : dualPlane R ⟶ dualLine R := CommAlgCat.ofHom (TrivSqZeroExt.map (planeForm c d))
  have hmap : ((additivePlaneOver R).map φ).hom planePoint.1 = (linePoint c d).1 := by
    change (TrivSqZeroExt.map (planeForm c d) (TrivSqZeroExt.inr (1, 0)),
      TrivSqZeroExt.map (planeForm c d) (TrivSqZeroExt.inr (0, 1))) =
        ((TrivSqZeroExt.inr c : TrivSqZeroExt R R), TrivSqZeroExt.inr d)
    rw [TrivSqZeroExt.map_inr, TrivSqZeroExt.map_inr, planeForm_apply, planeForm_apply]
    simp
  have hφg : ((additivePlaneOver R).map φ).hom planePoint.1 ∈
      formalCompletionAtIdentity (additivePlaneOver R) (dualLine R) := by
    rw [hmap]
    exact (linePoint c d).2
  have h := x.equiv_naturality φ planePoint.1 planePoint.2 hφg
  have e : (⟨_, hφg⟩ : formalCompletionAtIdentity (additivePlaneOver R) (dualLine R)) =
      linePoint c d := Subtype.ext hmap
  rw [e] at h
  exact h

/-- Non-instance: the 2-dimensional group `Ga × Ga` over a nontrivial ring has no coordinate (no
natural bijection `Nil(B)² ≃ Nil(B)`), although pointwise bijections exist over `ℚ`: naturality
along `R[ε₁, ε₂]/(ε₁, ε₂)² → R[ε]/ε²`, `εᵢ ↦ cᵢ ε`, makes `x` linear in `(c₁, c₂)`. Catches a
coordinate without the naturality law and a trivializability asking only for a bijection
`Ĝ(B) ≃ Nil(B)` for each `B` separately.
Catalogue: ht-def-trivializable-algebraic-group. -/
theorem not_isTrivializable_additivePlaneOver [Nontrivial R] :
    ¬ IsTrivializable (additivePlaneOver R) := by
  rintro ⟨x⟩
  set p : TrivSqZeroExt R (R × R) := (x.equiv _ planePoint : dualPlane R) with hp
  have inj (c d : R) (hcd : c * p.snd.1 + d * p.snd.2 = 0) : c = 0 ∧ d = 0 := by
    have h := (x.equiv (dualLine R)).injective (Subtype.ext ((coord_linePoint x c d).trans
      ((TrivSqZeroExt.ext (by simp) (by simp [planeForm_apply, ← hp, hcd])).trans
        (coord_linePoint x 0 0).symm)))
    have h1 := congrArg (fun q : formalCompletionAtIdentity (additivePlaneOver R) (dualLine R) =>
      TrivSqZeroExt.snd (q.1.1 : TrivSqZeroExt R R)) h
    have h2 := congrArg (fun q : formalCompletionAtIdentity (additivePlaneOver R) (dualLine R) =>
      TrivSqZeroExt.snd (q.1.2 : TrivSqZeroExt R R)) h
    exact ⟨by simpa [linePoint] using h1, by simpa [linePoint] using h2⟩
  by_cases h : p.snd.1 = 0 ∧ p.snd.2 = 0
  · exact one_ne_zero (inj 1 0 (by simp [h.1])).1
  · apply h
    have h' := inj p.snd.2 (-p.snd.1) (by ring)
    exact ⟨neg_eq_zero.1 h'.2, h'.1⟩

/-- Degenerate case (dimension `0`): the zero group functor `B ↦ 0` over a nontrivial ring is not
trivializable, since `Ĝ(R[ε]/ε²) = 0` while `Nil(R[ε]/ε²) ∋ ε ≠ 0`. Catches a trivializability
that holds for every group, or a coordinate asking for less than a bijection `Ĝ(B) ≃ Nil(B)`.
Catalogue: ht-def-trivializable-algebraic-group. -/
theorem not_isTrivializable_zero [Nontrivial R] :
    ¬ IsTrivializable ((Functor.const (CommAlgCat.{u} R)).obj (AddCommGrpCat.of.{u} PUnit)) := by
  rintro ⟨x⟩
  have hε : (TrivSqZeroExt.inr 1 : TrivSqZeroExt R R) ∈ nilradical (dualLine R) :=
    mem_nilradical.2 ⟨2, by rw [pow_two, TrivSqZeroExt.inr_mul_inr]⟩
  have h := (x.equiv (dualLine R)).symm.injective
    (Subtype.ext (Subsingleton.elim (α := PUnit) _ _) :
      (x.equiv (dualLine R)).symm ⟨_, hε⟩ = (x.equiv (dualLine R)).symm 0)
  have h1 := congrArg (fun q : nilradical (dualLine R) =>
    TrivSqZeroExt.snd (q : TrivSqZeroExt R R)) h
  simp at h1

/-- Degenerate case (reduced algebras): over a reduced `R`-algebra `B` the formal completion of any
group functor is trivial, `Ĝ(B) = 0`, since `B → B_red` is an isomorphism. Catches a formal
completion that is all of `G(B)`.
Catalogue: ht-def-trivializable-algebraic-group. -/
theorem formalCompletionAtIdentity_eq_bot_of_isReduced
    (G : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u}) (B : CommAlgCat.{u} R) [IsReduced B] :
    formalCompletionAtIdentity G B = ⊥ := by
  have hnil : nilradical B = ⊥ := nilradical_eq_zero B
  let r : B ⧸ nilradical B →ₐ[R] B :=
    Ideal.Quotient.liftₐ (nilradical B) (AlgHom.id R B) (fun a ha => by
      rw [hnil, Ideal.mem_bot] at ha
      simp [ha])
  have hr : CommAlgCat.ofHom (Ideal.Quotient.mkₐ R (nilradical B)) ≫ CommAlgCat.ofHom r =
      𝟙 B := by
    ext a
    rfl
  rw [eq_bot_iff]
  intro g hg
  have h := congrArg (G.map (CommAlgCat.ofHom r)).hom (AddMonoidHom.mem_ker.1 hg)
  rw [← AddCommGrpCat.comp_apply, ← G.map_comp, hr] at h
  erw [G.map_id] at h
  simpa using h

/-- Agreement with `Scheme.formalCompletion` (ht-def-algebroid-formal-group): if the points of a
commutative group functor `H` are identified with those of a group scheme `G` over `Spec R`,
naturally in `B` and carrying `0` to `1`, then the identification carries `Ĥ(B)` onto
`Ĝ(B) = ker (G(B) → G(B_red))`, the value at `B` of `Scheme.formalCompletion G`. Catches a
formal completion that is all of `H(B)` or differs from the scheme-level one.
Catalogue: ht-def-trivializable-algebraic-group. -/
theorem mem_formalCompletionAtIdentity_iff_mem_ker_nilReduction {R : CommRingCat.{u}}
    (H : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u}) (G : Over (Spec R)) [GrpObj G]
    (e : H ⋙ forget AddCommGrpCat ≅ Scheme.groupPoints G ⋙ forget GrpCat)
    (he : ∀ B, e.hom.app B (0 : H.obj B) = (1 : (Scheme.groupPoints G).obj B))
    (B : CommAlgCat.{u} R) (h : H.obj B) :
    h ∈ formalCompletionAtIdentity H B ↔
      e.hom.app B h ∈ ((Scheme.groupPoints G).map (Scheme.nilReduction B)).hom.ker := by
  let q := CommAlgCat.of R (B ⧸ nilradical B)
  have hnat : e.hom.app q ((H ⋙ forget AddCommGrpCat).map (Scheme.nilReduction B) h) =
      (Scheme.groupPoints G ⋙ forget GrpCat).map (Scheme.nilReduction B) (e.hom.app B h) :=
    ConcreteCategory.congr_hom (e.hom.naturality (Scheme.nilReduction B)) h
  have hinj : Function.Injective (e.hom.app q) :=
    ((isIso_iff_bijective _).1 inferInstance).1
  refine AddMonoidHom.mem_ker.trans (Iff.trans ?_ MonoidHom.mem_ker.symm)
  rw [← he q]
  exact ⟨fun h0 => hnat.symm.trans (congrArg (e.hom.app q) h0), fun h1 => hinj (hnat.trans h1)⟩

/-- Characterisation, easiest form: `F_G` is the power series `p` whenever `x(g₁ + g₂)` is the
class of `p` modulo `(x₁, x₂)ⁿ` for the universal pair `gᵢ = x⁻¹(xᵢ)`, for every `n`. Catches a
coefficient of degree `d` read modulo `(x₁, x₂)^d`, where it is not determined.
Catalogue: ht-con-formal-group-law-of-an-algebraic-group. -/
theorem formalGroupLaw_eq_of_universalSum {G : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u}}
    (x : Coordinate G) (p : MvPolynomial (Fin 2) R)
    (hp : ∀ n, ((x.universalSum n : Coordinate.jetAlgebra R n) :
      MvPolynomial (Fin 2) R ⧸ MvPolynomial.idealOfVars (Fin 2) R ^ n) =
        Ideal.Quotient.mk _ p) :
    x.formalGroupLaw = p := by
  ext m
  rw [MvPolynomial.coeff_coe]
  exact coeff_out_of_eq ((x.universalSum (Finsupp.degree m + 1) :
    Coordinate.jetAlgebra R (Finsupp.degree m + 1)) :
      MvPolynomial (Fin 2) R ⧸ MvPolynomial.idealOfVars (Fin 2) R ^ (Finsupp.degree m + 1))
    p (hp _) m (Nat.lt_succ_self _)

/-- Characterisation (first condition on a formal group law): `F_G(0, 0) = 0` for every coordinate,
since `x(e) = 0`. Catches a coordinate not normalised at `e` (a translate `x + c`) and a
constant term read modulo `(x₁, x₂)⁰ = (1)`.
Catalogue: ht-con-formal-group-law-of-an-algebraic-group. -/
theorem constantCoeff_formalGroupLaw {G : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u}}
    (x : Coordinate G) : MvPowerSeries.constantCoeff x.formalGroupLaw = 0 := by
  have hu : ∀ n, n = 1 → ((x.universalSum n : Coordinate.jetAlgebra R n) :
      MvPolynomial (Fin 2) R ⧸ MvPolynomial.idealOfVars (Fin 2) R ^ n) =
        Ideal.Quotient.mk _ 0 := by
    rintro n rfl
    have h0 (i : Fin 2) : Coordinate.jetVar R 1 i = 0 :=
      Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.2
        (by rw [pow_one]; exact Ideal.subset_span (Set.mem_range_self i)))
    have hs : (x.equiv (Coordinate.jetAlgebra R 1)).symm 0 = 0 :=
      (Equiv.symm_apply_eq _).2 (Subtype.ext (x.equiv_zero _).symm)
    rw [map_zero, Coordinate.universalSum, h0, h0, hs, add_zero]
    exact x.equiv_zero _
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  refine (coeff_out_of_eq ((x.universalSum (Finsupp.degree (0 : Fin 2 →₀ ℕ) + 1) :
    Coordinate.jetAlgebra R (Finsupp.degree (0 : Fin 2 →₀ ℕ) + 1)) :
      MvPolynomial (Fin 2) R ⧸
        MvPolynomial.idealOfVars (Fin 2) R ^ (Finsupp.degree (0 : Fin 2 →₀ ℕ) + 1))
    0 (hu _ (by simp)) 0 (Nat.lt_succ_self _)).trans ?_
  exact MvPolynomial.coeff_zero 0

/-- Test (Behrens §1.2, Example 1.2.4): in the coordinate `x(b) = b`,
`F_Ga(x₁, x₂) = x₁ + x₂`, Mathlib's additive formal group law `𝔾ₐ`. Catches a universal pair
built from one variable twice (`F(x₁, x₁)`).
Catalogue: ht-con-formal-group-law-of-an-algebraic-group. -/
theorem formalGroupLaw_additiveCoordinate :
    (additiveCoordinate R).formalGroupLaw = (FormalGroup.𝔾ₐ (R := R)).toPowerSeries := by
  have h : (FormalGroup.𝔾ₐ (R := R)).toPowerSeries =
      ((MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) R) :
        MvPowerSeries (Fin 2) R) := by
    simp [MvPolynomial.coe_add, MvPolynomial.coe_X]
  rw [h]
  exact formalGroupLaw_eq_of_universalSum _ _ fun n =>
    (map_add (Ideal.Quotient.mk (MvPolynomial.idealOfVars (Fin 2) R ^ n)) (MvPolynomial.X 0)
      (MvPolynomial.X 1)).symm

/-- Test (Behrens §1.2, Example 1.2.5): in the coordinate `x(u) = u − 1`,
`F_Gm(x₁, x₂) = x₁ + x₂ + x₁x₂`, Mathlib's multiplicative formal group law `𝔾ₘ` (the group law
`(1 + x₁)(1 + x₂) − 1`). Catches a universal sum that adds the coordinates `x₁ + x₂` instead of
taking the coordinate of the sum `x(g₁ + g₂)`, and a repeated variable.
Catalogue: ht-con-formal-group-law-of-an-algebraic-group. -/
theorem formalGroupLaw_multiplicativeCoordinate :
    (multiplicativeCoordinate R).formalGroupLaw = (FormalGroup.𝔾ₘ (R := R)).toPowerSeries := by
  have h : (FormalGroup.𝔾ₘ (R := R)).toPowerSeries =
      ((MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1 :
        MvPolynomial (Fin 2) R) : MvPowerSeries (Fin 2) R) := by
    simp [MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_X]
  rw [h]
  refine formalGroupLaw_eq_of_universalSum _ _ fun n => ?_
  change (1 + Ideal.Quotient.mk (MvPolynomial.idealOfVars (Fin 2) R ^ n) (MvPolynomial.X 0)) *
    (1 + Ideal.Quotient.mk (MvPolynomial.idealOfVars (Fin 2) R ^ n) (MvPolynomial.X 1)) - 1 = _
  simp only [map_add, map_mul]
  ring

end AlgebraicGeometry
