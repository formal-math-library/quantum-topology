import Canon.AlgebraicGeometry.Group.PDivisible.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.TensorProduct.Free

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.PDivisibleGroup.Sanity

variable (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime]

/-- The zero functor `A ↦ 0`. -/
def zeroFunctor : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u} :=
  (Functor.const _).obj (AddCommGrpCat.of PUnit)

instance (A : CommAlgCat.{u} R) : Subsingleton (CommAlgCat.of R R ⟶ A) :=
  ⟨fun _ _ => CommAlgCat.hom_ext (Subsingleton.elim (α := R →ₐ[R] A) _ _)⟩

/-- `Hom(ℤ/n, 0) ≅ Alg_R(R, -)`: both are singletons. -/
def zeroTorsionIso (n : ℕ) : PDivisibleGroup.torsion (zeroFunctor R) n ⋙ forget AddCommGrpCat ≅
    coyoneda.obj (Opposite.op (CommAlgCat.of R R)) :=
  NatIso.ofComponents (fun A => Equiv.toIso
    { toFun := fun _ => CommAlgCat.ofHom (Algebra.ofId R A)
      invFun := fun _ => (0 : ZMod n →+ (zeroFunctor R).obj A)
      left_inv := fun _ => AddMonoidHom.ext fun _ => Subsingleton.elim (α := PUnit) _ _
      right_inv := fun _ => CommAlgCat.hom_ext (Subsingleton.elim (α := R →ₐ[R] A) _ _) })
    fun _ => by ext; exact CommAlgCat.hom_ext (Subsingleton.elim (α := R →ₐ[R] _) _ _)

/-- The zero p-divisible group of height `0`, `B_t = R`. -/
def zero [Nontrivial R] : PDivisibleGroup R p 0 where
  toFunctor := zeroFunctor R
  torsionAlgebra _ := CommAlgCat.of R R
  torsionIso t := zeroTorsionIso R (p ^ t)
  finite _ := inferInstanceAs (Module.Finite R R)
  projective _ := inferInstanceAs (Module.Projective R R)
  rankAtStalk_eq t := by
    change Module.rankAtStalk (R := R) R = _
    rw [Module.rankAtStalk_self]; funext; simp
  exists_pow_smul_eq_zero _ _ := ⟨0, Subsingleton.elim (α := PUnit) _ _⟩
  exists_smul_eq_map A x := ⟨A, 𝟙 A, RingHom.FaithfullyFlat.of_bijective
    ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩, x, Subsingleton.elim (α := PUnit) _ _⟩

/-- The zero functor is a p-divisible group of height `0` over any nonzero ring. -/
theorem zero_functor_isPDivisibleGroup [Nontrivial R] :
    ∃ G : PDivisibleGroup R p 0, ∀ A, Subsingleton (G.toFunctor.obj A) :=
  ⟨zero R p, fun _ => inferInstanceAs (Subsingleton PUnit)⟩

/-- Over a nonzero ring, a p-divisible group of positive height is not the zero functor. -/
theorem not_subsingleton_of_height_pos [Nontrivial R] {h : ℕ} (hh : 0 < h)
    (G : PDivisibleGroup R p h) : ¬ ∀ A, Subsingleton (G.toFunctor.obj A) := by
  intro hs
  have hsub : ∀ A : CommAlgCat.{u} R, Subsingleton (G.torsionAlgebra 1 ⟶ A) := fun A =>
    ⟨fun f g => ((G.torsionIso 1).app A).toEquiv.symm.injective
      (AddMonoidHom.ext fun _ => (hs A).elim _ _)⟩
  let ι : CommAlgCat.of R R ⟶ G.torsionAlgebra 1 := CommAlgCat.ofHom (Algebra.ofId R _)
  have h1 : ι ≫ G.counit 1 = 𝟙 _ := Subsingleton.elim _ _
  have h2 : G.counit 1 ≫ ι = 𝟙 _ := (hsub _).elim _ _
  let e : G.torsionAlgebra 1 ≃ₗ[R] R := LinearEquiv.ofLinear (G.counit 1).hom.toLinearMap
    ι.hom.toLinearMap (LinearMap.ext fun x => congrArg (fun f => f.hom x) h1)
    (LinearMap.ext fun x => congrArg (fun f => f.hom x) h2)
  have hr := (Module.rankAtStalk_eq_of_equiv e).symm.trans (G.rankAtStalk_eq 1)
  rw [Module.rankAtStalk_self] at hr
  have h3 := congrFun hr (Nonempty.some inferInstance)
  simp only [Pi.one_apply, mul_one] at h3
  have hp := (Fact.out : p.Prime).one_lt
  have : p ≤ 1 := (le_self_pow hp.le hh.ne').trans h3.symm.le
  omega

/-- When `p` is a unit in `R` every p-divisible group has every dimension (`R/p = 0`). -/
theorem hasDimension_of_isUnit {h : ℕ} (G : PDivisibleGroup R p h) (hp : IsUnit (p : R))
    (d : ℕ) : G.HasDimension d := by
  funext P
  have h1 : (1 : R ⧸ Ideal.span {(p : R)}) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [Ideal.span_singleton_eq_top.mpr hp]; trivial)
  exact (P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (h1 ▸ P.asIdeal.zero_mem))).elim

/-- Over a nonzero ring the zero p-divisible group is not trivializable (`ω = 0`). -/
theorem zero_not_isTrivializable [Nontrivial R] : ¬ (zero R p).IsTrivializable := by
  rintro ⟨e⟩
  have hker : ∀ t, Subsingleton (RingHom.ker ((zero R p).counit t).hom) := fun t =>
    ⟨fun a b => Subtype.ext (by
      have key : ∀ x : R, ((zero R p).counit t).hom x = x := fun x =>
        ((zero R p).counit t).hom.commutes x
      have ha := (RingHom.mem_ker).mp a.2
      have hb := (RingHom.mem_ker).mp b.2
      exact ((key _).symm.trans ha).trans ((key _).symm.trans hb).symm)⟩
  have : ∀ t, Subsingleton (RingHom.ker ((zero R p).counit t).hom).Cotangent := fun t =>
    (Ideal.toCotangent_surjective _).subsingleton
  have : Subsingleton (zero R p).cotangentSpace := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  have : Subsingleton R := e.symm.injective.subsingleton
  exact false_of_nontrivial_of_subsingleton R

/-- Over the zero ring every p-divisible group is trivializable. -/
theorem isTrivializable_of_subsingleton [Subsingleton R] {h : ℕ} (G : PDivisibleGroup R p h) :
    G.IsTrivializable := by
  have := Module.subsingleton R G.cotangentSpace
  exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- The trivial group scheme over `ℚ` (Hopf algebra `ℚ`) is a truncated p-divisible group of
height `0`, level `t`; the structure is built in the proof. -/
theorem trivial_isTruncatedBarsottiTate (t : ℕ) :
    ∃ G : TruncatedBarsottiTateGroup ℚ p 0 t, Module.finrank ℚ G.carrier = 1 :=
  ⟨{ carrier := ℚ
     rankAtStalk_eq := by rw [Module.rankAtStalk_self]; funext; simp
     pow_eq_one := WithConv.ofConv_injective (Subsingleton.elim _ _)
     points κ _ _ _ _ := by
       have : Subsingleton (Multiplicative (Fin 0 → ZMod (p ^ t))) :=
         inferInstanceAs (Subsingleton (Fin 0 → ZMod (p ^ t)))
       exact ⟨{ toFun := fun _ => 1, invFun := fun _ => 1
                left_inv := fun _ => WithConv.ofConv_injective (Subsingleton.elim _ _)
                right_inv := fun _ => Subsingleton.elim _ _
                map_mul' := fun _ _ => (mul_one 1).symm }⟩
     frobenius_verschiebung κ _ _ _ _ _ := by
       exfalso
       have := (algebraMap ℚ κ).injective.ne
         (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : ℚ) ≠ 0)
       simp only [map_natCast, map_zero] at this
       exact this (CharP.cast_eq_zero κ p) }, Module.finrank_self ℚ⟩

/-- A truncated Barsotti–Tate group of height `1` and level `t ≥ 1` over `ℚ` has a nontrivial
`ℚ̄`-point (so the trivial group scheme is not one). -/
theorem nontrivial_points_of_height_one {t : ℕ} (ht : 0 < t)
    (G : TruncatedBarsottiTateGroup ℚ p 1 t) :
    Nontrivial (G.carrier →ₐ[ℚ] AlgebraicClosure ℚ) := by
  have hp := (Fact.out : p.Prime)
  have : Fact (1 < p ^ t) := ⟨Nat.one_lt_pow ht.ne' hp.one_lt⟩
  have hne : (p : AlgebraicClosure ℚ) ≠ 0 := by
    have := (algebraMap ℚ (AlgebraicClosure ℚ)).injective.ne
      (Nat.cast_ne_zero.mpr hp.ne_zero : (p : ℚ) ≠ 0)
    simpa using this
  obtain ⟨e⟩ := G.points (AlgebraicClosure ℚ) hne
  have : Nontrivial (WithConv (G.carrier →ₐ[ℚ] AlgebraicClosure ℚ)) := e.symm.injective.nontrivial
  exact WithConv.ofConv_injective.nontrivial

end AlgebraicGeometry.PDivisibleGroup.Sanity

namespace MvFormalGroup.Sanity

/-- The torsion algebra of level `0` of `F(p)` is `R[[X]]/(X)` (`[p⁰]_F = [1]_F = X`). -/
theorem nonempty_torsionAlgebra_zero_equiv {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] {m : ℕ} {F : MvFormalGroup R m} {p : ℕ}
    [Fact p.Prime] {h : ℕ} (G : F.AssociatedPDivisibleGroup p h) :
    Nonempty (G.torsionAlgebra 0 ≃ₐ[R] MvPowerSeries (Fin m) R ⧸
      Ideal.span (Set.range (MvPowerSeries.X : Fin m → MvPowerSeries (Fin m) R))) :=
  ⟨(G.algEquiv 0).trans (Ideal.quotientEquivAlgOfEq R (by simp [MvFormalGroup.nsmulSeries]))⟩

end MvFormalGroup.Sanity

namespace AlgebraicGeometry.PDivisibleGroup.Sanity

open WithConv

section Truncated

variable (p : ℕ) [Fact p.Prime] (t : ℕ)

/-- `Hom(G, Mˣ) ≃* Hom(G, M)` for a group `G`. -/
def homUnitsMulEquiv (G M : Type*) [CommGroup G] [CommMonoid M] : (G →* Mˣ) ≃* (G →* M) where
  toFun f := (Units.coeHom M).comp f
  invFun f := f.toHomUnits
  left_inv f := by ext; rfl
  right_inv f := by ext; rfl
  map_mul' f g := by ext; simp

/-- The points of `μ_{p^t}` in an algebraically closed field with `p ≠ 0`: `(ℤ/p^t)^1`. -/
theorem nonempty_muPointsEquiv (κ : Type) [Field κ] [IsAlgClosed κ] (hp : (p : κ) ≠ 0) :
    Nonempty ((Multiplicative (ZMod (p ^ t)) →* κ) ≃* Multiplicative (Fin 1 → ZMod (p ^ t))) := by
  have : NeZero (p ^ t) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have : NeZero ((p ^ t : ℕ) : κ) := ⟨by rw [Nat.cast_pow]; exact pow_ne_zero _ hp⟩
  have hcard : Nat.card (Multiplicative (ZMod (p ^ t))) = p ^ t := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have : HasEnoughRootsOfUnity κ (Nat.card (Multiplicative (ZMod (p ^ t)))) := by
    rw [hcard]; infer_instance
  obtain ⟨e⟩ := IsCyclic.monoidHom_equiv_self (Multiplicative (ZMod (p ^ t))) κ
  exact ⟨(homUnitsMulEquiv _ κ).symm.trans (e.trans
    (AddEquiv.toMultiplicative (AddEquiv.funUnique (Fin 1) (ZMod (p ^ t))).symm))⟩

/-- `μ_{p^t}` over `ℚ`: the Hopf algebra `ℚ[ℤ/p^t]`, as a truncated Barsotti–Tate group of
height `1` and level `t` (Hopkins–Lurie, Definition 3.1.3; condition (d) is vacuous over `ℚ`). -/
def muTruncated : AlgebraicGeometry.TruncatedBarsottiTateGroup ℚ p 1 t where
  carrier := AddMonoidAlgebra ℚ (ZMod (p ^ t))
  rankAtStalk_eq := by
    have : NeZero (p ^ t) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    rw [Module.rankAtStalk_eq_finrank_of_free]
    funext x
    rw [Pi.natCast_apply, Nat.cast_id]
    rw [(AddMonoidAlgebra.coeffLinearEquiv (S := ℚ) (M := ZMod (p ^ t)) ℚ).finrank_eq,
      Module.finrank_finsupp_self, ZMod.card, one_mul]
  pow_eq_one := by
    apply (AddMonoidAlgebra.liftMulEquiv (R := ℚ) (M := ZMod (p ^ t)) (A := _)).symm.injective
    rw [map_pow, map_one]
    refine MonoidHom.ext fun g => ?_
    rw [MonoidHom.pow_apply, MonoidHom.one_apply, ← map_pow]
    have : g ^ (p ^ t) = 1 := by
      rw [← toAdd_eq_zero, toAdd_pow, nsmul_eq_mul]
      simp
    rw [this, map_one]
  points κ _ _ _ hp := by
    obtain ⟨e⟩ := nonempty_muPointsEquiv p t κ hp
    exact ⟨(AddMonoidAlgebra.liftMulEquiv (R := ℚ) (M := ZMod (p ^ t)) (A := κ)).symm.trans e⟩
  frobenius_verschiebung κ _ _ _ _ _ := by
    exfalso
    have := (algebraMap ℚ κ).injective.ne
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : ℚ) ≠ 0)
    simp only [map_natCast, map_zero] at this
    exact this (CharP.cast_eq_zero κ p)

/-- `μ_{p^t} = Spec ℚ[ℤ/p^t]` over `ℚ` gives a truncated Barsotti–Tate group of height `1` and
level `t` (the Cartier dual of the constant group `ℤ/p^t` over a field of characteristic `≠ p`;
Hopkins–Lurie, Definition 3.1.3). The structure is built in the proof. -/
theorem nonempty_muTruncated :
    Nonempty (AlgebraicGeometry.TruncatedBarsottiTateGroup ℚ p 1 t) :=
  ⟨{ carrier := AddMonoidAlgebra ℚ (ZMod (p ^ t))
     rankAtStalk_eq := by
       have : NeZero (p ^ t) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
       rw [Module.rankAtStalk_eq_finrank_of_free]
       funext x
       rw [Pi.natCast_apply, Nat.cast_id]
       rw [(AddMonoidAlgebra.coeffLinearEquiv (S := ℚ) (M := ZMod (p ^ t)) ℚ).finrank_eq,
         Module.finrank_finsupp_self, ZMod.card, one_mul]
     pow_eq_one := by
       apply (AddMonoidAlgebra.liftMulEquiv (R := ℚ) (M := ZMod (p ^ t)) (A := _)).symm.injective
       rw [map_pow, map_one]
       refine MonoidHom.ext fun g => ?_
       rw [MonoidHom.pow_apply, MonoidHom.one_apply, ← map_pow]
       have : g ^ (p ^ t) = 1 := by
         rw [← toAdd_eq_zero, toAdd_pow, nsmul_eq_mul]
         simp
       rw [this, map_one]
     points κ _ _ _ hp := by
       obtain ⟨e⟩ := nonempty_muPointsEquiv p t κ hp
       exact ⟨(AddMonoidAlgebra.liftMulEquiv (R := ℚ) (M := ZMod (p ^ t)) (A := κ)).symm.trans e⟩
     frobenius_verschiebung κ _ _ _ _ _ := by
       exfalso
       have := (algebraMap ℚ κ).injective.ne
         (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : ℚ) ≠ 0)
       simp only [map_natCast, map_zero] at this
       exact this (CharP.cast_eq_zero κ p) }⟩

/-- `μ_4 = μ_{2^2}` over `ℚ`, Hopf algebra `ℚ[ℤ/4]`: a truncated 2-divisible group of height `1`
and level `2` (Hopkins–Lurie, Definition 3.1.3; `ℚ[ℤ/p^t]` is the Cartier dual of the constant
group `ℤ/p^t` over a field of characteristic `≠ p`). -/
def mu4 : AlgebraicGeometry.TruncatedBarsottiTateGroup ℚ 2 1 2 := muTruncated 2 2

end Truncated

section MuP

open TensorProduct

variable (p : ℕ) [Fact p.Prime]

/-- The group algebra `𝔽_p[ℤ/p]`, the Hopf algebra of `μ_p` over `𝔽_p`. -/
abbrev HP : Type := AddMonoidAlgebra (ZMod p) (ZMod p)

/-- The basis `(single g 1)_g` of `𝔽_p[ℤ/p]`. -/
def basisHP : Module.Basis (ZMod p) (ZMod p) (HP p) :=
  Finsupp.basisSingleOne.map (AddMonoidAlgebra.coeffLinearEquiv (ZMod p)).symm

theorem basisHP_apply (g : ZMod p) : basisHP p g = AddMonoidAlgebra.single g 1 := by
  simp [basisHP]

theorem finrank_HP : Module.finrank (ZMod p) (HP p) = p := by
  rw [Module.finrank_eq_card_basis (basisHP p), ZMod.card]

variable {p} in
/-- If every `p`-th power in `A` is a scalar, so is every `p`-th power in `S ⊗ A`. -/
theorem pow_mem_range_of_forall {A : Type} [CommRing A] [Algebra (ZMod p) A]
    (hA : ∀ b : A, ∃ r : ZMod p, b ^ p = algebraMap (ZMod p) A r) (S : Type*) [CommRing S]
    [Algebra (ZMod p) S] (x : S ⊗[ZMod p] A) : ∃ s : S, x ^ p = algebraMap S _ s := by
  have hp0 := (Fact.out : p.Prime).ne_zero
  rcases subsingleton_or_nontrivial (S ⊗[ZMod p] A) with _ | _
  · exact ⟨0, Subsingleton.elim _ _⟩
  have : CharP (S ⊗[ZMod p] A) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [zero_pow hp0, map_zero]⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [add_pow_char, ha, hb, map_add]⟩
  | tmul c b =>
    obtain ⟨r, hr⟩ := hA b
    refine ⟨r • c ^ p, ?_⟩
    rw [Algebra.TensorProduct.tmul_pow, hr, Algebra.algebraMap_eq_smul_one, ← smul_tmul,
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

/-- In `𝔽_p[ℤ/p]` every `p`-th power is a scalar (`g^p = 1`). -/
theorem HP_pow_mem_range (b : HP p) : ∃ r : ZMod p, b ^ p = algebraMap (ZMod p) (HP p) r := by
  have hp0 := (Fact.out : p.Prime).ne_zero
  have : CharP (HP p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  refine AddMonoidAlgebra.induction_linear b ⟨0, by rw [zero_pow hp0, map_zero]⟩ ?_ ?_
  · rintro f g ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [add_pow_char, ha, hb, map_add]⟩
  · intro g a
    refine ⟨a ^ p, ?_⟩
    have hg : p • g = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [AddMonoidAlgebra.single_pow, hg, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply]

variable {p} in
theorem span_pow_ker_eq_bot {A : Type} [CommRing A] [Algebra (ZMod p) A]
    (hA : ∀ b : A, ∃ r : ZMod p, b ^ p = algebraMap (ZMod p) A r) (S : Type*) [CommRing S]
    [Algebra (ZMod p) S] (φ : S ⊗[ZMod p] A →ₐ[S] S) :
    Ideal.span ((· ^ p) '' (RingHom.ker φ : Set (S ⊗[ZMod p] A))) = ⊥ := by
  rw [Ideal.span_eq_bot]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨s, hs⟩ := pow_mem_range_of_forall hA S x
  have h := congrArg φ hs
  rw [map_pow, (RingHom.mem_ker).mp hx, zero_pow (Fact.out : p.Prime).ne_zero, AlgHom.commutes,
    Algebra.algebraMap_self, RingHom.id_apply] at h
  change x ^ p = 0
  rw [hs, ← h, map_zero]

theorem finrank_quot_span_pow (κ : Type*) [Field κ] [Algebra (ZMod p) κ]
    (φ : κ ⊗[ZMod p] HP p →ₐ[κ] κ) :
    Module.finrank κ ((κ ⊗[ZMod p] HP p) ⧸
      Ideal.span ((· ^ p) '' (RingHom.ker φ : Set (κ ⊗[ZMod p] HP p)))) = p := by
  rw [(Ideal.quotientEquivAlgOfEq κ
      (span_pow_ker_eq_bot (HP_pow_mem_range p) κ φ)).toLinearEquiv.finrank_eq,
    (AlgEquiv.quotientBot κ _).toLinearEquiv.finrank_eq, Module.finrank_baseChange, finrank_HP]

variable {p} in
theorem rankAtStalk_quot_span_pow {A : Type} [CommRing A] [Algebra (ZMod p) A]
    [Module.Finite (ZMod p) A] (hA : ∀ b : A, ∃ r : ZMod p, b ^ p = algebraMap (ZMod p) A r)
    (S : Type) [CommRing S] [Nontrivial S] [Algebra (ZMod p) S] (φ : S ⊗[ZMod p] A →ₐ[S] S) :
    Module.rankAtStalk (R := S) ((S ⊗[ZMod p] A) ⧸
      Ideal.span ((· ^ p) '' (RingHom.ker φ : Set (S ⊗[ZMod p] A)))) =
        fun _ => Module.finrank (ZMod p) A := by
  rw [Module.rankAtStalk_eq_of_equiv
      (Ideal.quotientEquivAlgOfEq S (span_pow_ker_eq_bot hA S φ)).toLinearEquiv,
    Module.rankAtStalk_eq_of_equiv (AlgEquiv.quotientBot S _).toLinearEquiv,
    Module.rankAtStalk_eq_finrank_of_free, Module.finrank_baseChange]
  funext
  simp

variable {p} in
/-- The Frobenius kernel of `ε : A → 𝔽_p` is all of `A` when `p`-th powers in `A` are scalars. -/
theorem hasFrobeniusKernelDim_of_pow {A : Type} [CommRing A] [Algebra (ZMod p) A]
    [Module.Finite (ZMod p) A] (hA : ∀ b : A, ∃ r : ZMod p, b ^ p = algebraMap (ZMod p) A r)
    (ε : A →ₐ[ZMod p] ZMod p) {d : ℕ} (hd : Module.finrank (ZMod p) A = p ^ d) :
    ε.HasFrobeniusKernelDim p d := by
  have : Nontrivial (ZMod p ⧸ Ideal.span {(p : ZMod p)}) :=
    Ideal.Quotient.nontrivial_iff.mpr (by simp)
  unfold AlgHom.HasFrobeniusKernelDim
  rw [rankAtStalk_quot_span_pow hA, hd]

variable {p} in
theorem not_hasFrobeniusKernelDim_of_pow {A : Type} [CommRing A] [Algebra (ZMod p) A]
    [Module.Finite (ZMod p) A] (hA : ∀ b : A, ∃ r : ZMod p, b ^ p = algebraMap (ZMod p) A r)
    (ε : A →ₐ[ZMod p] ZMod p) {d d' : ℕ} (hd : Module.finrank (ZMod p) A = p ^ d)
    (hne : d ≠ d') : ¬ ε.HasFrobeniusKernelDim p d' := by
  intro H
  have H' := hasFrobeniusKernelDim_of_pow hA ε hd
  unfold AlgHom.HasFrobeniusKernelDim at H H'
  rw [H] at H'
  have : Nontrivial (ZMod p ⧸ Ideal.span {(p : ZMod p)}) :=
    Ideal.Quotient.nontrivial_iff.mpr (by simp)
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (ZMod p ⧸ Ideal.span {(p : ZMod p)})
  exact hne (Nat.pow_right_injective (Fact.out : p.Prime).two_le
    (congrFun H' ⟨M, hM.isPrime⟩)).symm

/-- A group-like element `g` has `Δ^[n] g = g^{⊗n}`. -/
theorem iterComul_of_comul_eq {R C : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
    [Coalgebra R C] (g : C) (h1 : Coalgebra.comul (R := R) g = g ⊗ₜ g)
    (h2 : Coalgebra.counit (R := R) g = 1) (n : ℕ) :
    Coalgebra.iterComul R C n g = PiTensorProduct.tprod R (fun _ => g) := by
  induction n with
  | zero =>
    simp only [Coalgebra.iterComul, LinearMap.comp_apply, h2, LinearEquiv.coe_coe]
    rw [LinearEquiv.symm_apply_eq, PiTensorProduct.isEmptyEquiv_apply_tprod]
  | succ n ih =>
    simp only [Coalgebra.iterComul, LinearMap.comp_apply, h1, TensorProduct.map_tmul, ih,
      LinearEquiv.coe_coe]
    rw [show (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 => C) 0).symm g =
      PiTensorProduct.tprod R (fun _ : Fin 1 => g) by
        rw [LinearEquiv.symm_apply_eq, PiTensorProduct.subsingletonEquiv_apply_tprod]]
    rw [← TensorPower.gMul_def, TensorPower.tprod_mul_tprod]
    congr 1
    funext i
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;> simp

variable (κ : Type) [Field κ] [CharP κ p] [Algebra (ZMod p) κ]

/-- The basis `(1 ⊗ single g 1)_g` of `κ ⊗ 𝔽_p[ℤ/p]`. -/
abbrev basisK : Module.Basis (ZMod p) κ (κ ⊗[ZMod p] HP p) :=
  Algebra.TensorProduct.basis κ (basisHP p)

theorem comul_basisK (g : ZMod p) : Coalgebra.comul (R := κ) (basisK p κ g) =
    basisK p κ g ⊗ₜ basisK p κ g := by
  simp [Algebra.TensorProduct.basis_apply, basisHP_apply, TensorProduct.comul_tmul,
    AddMonoidAlgebra.comul_single]

theorem counit_basisK (g : ZMod p) : Coalgebra.counit (R := κ) (basisK p κ g) = 1 := by
  simp [Algebra.TensorProduct.basis_apply, basisHP_apply, TensorProduct.counit_tmul,
    AddMonoidAlgebra.counit_single]

/-- The coefficient of `b_g^{⊗p}` on `(κ ⊗ 𝔽_p[ℤ/p])^{⊗p}`. -/
def coeffTensor (g : ZMod p) : ⨂[κ]^p (κ ⊗[ZMod p] HP p) →ₗ[κ] κ :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra κ (Fin p) κ).compLinearMap fun _ => (basisK p κ).coord g)

theorem coeffTensor_tprod (g : ZMod p) (f : Fin p → κ ⊗[ZMod p] HP p) :
    coeffTensor p κ g (PiTensorProduct.tprod κ f) = ∏ i, (basisK p κ).coord g (f i) := by
  simp [coeffTensor]

theorem coeffTensor_symmetrization (g : ZMod p) (z : ⨂[κ]^p (κ ⊗[ZMod p] HP p)) :
    coeffTensor p κ g (TensorPower.symmetrization κ p _ z) = 0 := by
  have hσ : ∀ σ : Equiv.Perm (Fin p), coeffTensor p κ g ∘ₗ
      (PiTensorProduct.reindex κ (fun _ : Fin p => κ ⊗[ZMod p] HP p) σ).toLinearMap =
        coeffTensor p κ g := by
    intro σ
    refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      PiTensorProduct.reindex_tprod, coeffTensor_tprod]
    exact Equiv.prod_comp σ.symm (fun i => (basisK p κ).coord g (f i))
  rw [TensorPower.symmetrization, LinearMap.sum_apply, map_sum]
  calc _ = ∑ _σ : Equiv.Perm (Fin p), coeffTensor p κ g z :=
        Finset.sum_congr rfl fun σ _ => LinearMap.congr_fun (hσ σ) z
    _ = 0 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
        (CharP.cast_eq_zero_iff κ p _).mpr (Nat.dvd_factorial (Fact.out : p.Prime).pos le_rfl),
        zero_mul]

variable {κ} in
theorem twist_algebraMap (H : Type) [CommRing H] [HopfAlgebra κ H] (c : κ) :
    HopfAlgebra.FrobeniusTwist.twist κ p H (algebraMap κ H c) =
      algebraMap κ (HopfAlgebra.FrobeniusTwist κ p H) (c ^ p) :=
  (congrArg (fun f => f.hom c) (Algebra.frobeniusTwist κ p H).condition).symm

theorem twist_smul (c : κ) (y : κ ⊗[ZMod p] HP p) :
    HopfAlgebra.FrobeniusTwist.twist κ p _ (c • y) =
      c ^ p • HopfAlgebra.FrobeniusTwist.twist κ p _ y := by
  rw [Algebra.smul_def c y, map_mul, twist_algebraMap, ← Algebra.smul_def]

theorem twist_expand (y : κ ⊗[ZMod p] HP p) :
    HopfAlgebra.FrobeniusTwist.twist κ p _ y = ∑ g, ((basisK p κ).coord g y) ^ p •
      HopfAlgebra.FrobeniusTwist.twist κ p _ (basisK p κ g) := by
  conv_lhs => rw [← (basisK p κ).sum_repr y]
  rw [map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [twist_smul, Module.Basis.coord_apply]

theorem list_sum_map_sum {α M : Type*} [AddCommMonoid M] {ι : Type*} [Fintype ι] (l : List α)
    (F : α → ι → M) : (l.map fun q => ∑ g, F q g).sum = ∑ g, (l.map fun q => F q g).sum := by
  induction l with
  | nil => simp
  | cons q l ih => simp [ih, Finset.sum_add_distrib]

/-- Every Verschiebung of `κ[ℤ/p]` sends `g` to `g^(p)`. -/
theorem verschiebung_basisK (V : HopfAlgebra.Verschiebung κ p (κ ⊗[ZMod p] HP p)) (g₀ : ZMod p) :
    V.toBialgHom (basisK p κ g₀) = HopfAlgebra.FrobeniusTwist.twist κ p _ (basisK p κ g₀) := by
  obtain ⟨l, hV, z, hz⟩ := V.exists_sub_mem_range (basisK p κ g₀)
  rw [iterComul_of_comul_eq _ (comul_basisK p κ g₀) (counit_basisK p κ g₀)] at hz
  have hc : ∀ g, (l.map fun q => q.1 * (basisK p κ).coord g q.2 ^ p).sum =
      (basisK p κ).coord g (basisK p κ g₀) ^ p := by
    intro g
    have h := congrArg (coeffTensor p κ g) hz
    rw [coeffTensor_symmetrization, map_sub, map_list_sum, List.map_map, coeffTensor_tprod,
      Fin.prod_const, eq_comm, sub_eq_zero] at h
    rw [h]
    congr 1
    refine List.map_congr_left fun q _ => ?_
    simp [coeffTensor_tprod, Fin.prod_const]
  have h1 : (l.map fun q => q.1 • HopfAlgebra.FrobeniusTwist.twist κ p _ q.2) =
      l.map fun q => ∑ g, (q.1 * (basisK p κ).coord g q.2 ^ p) •
        HopfAlgebra.FrobeniusTwist.twist κ p _ (basisK p κ g) :=
    List.map_congr_left fun q _ => by rw [twist_expand, Finset.smul_sum]; simp_rw [mul_smul]
  rw [hV, h1, list_sum_map_sum, twist_expand p κ (basisK p κ g₀)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← hc g, List.sum_smul, List.map_map]
  rfl

/-- A ring map of `𝔽_p`-algebras as an `𝔽_p`-algebra map. -/
def toZModAlgHom {A B : Type*} [Ring A] [Ring B] [Algebra (ZMod p) A] [Algebra (ZMod p) B]
    (f : A →+* B) : A →ₐ[ZMod p] B :=
  { f with
    commutes' := fun r => DFunLike.congr_fun
      (RingHom.ext_zmod (f.comp (algebraMap (ZMod p) A)) (algebraMap (ZMod p) B)) r }

theorem basisK_eq_pow (g : ZMod p) : basisK p κ g = basisK p κ 1 ^ g.val := by
  rw [Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.basis_apply, basisHP_apply,
    basisHP_apply, Algebra.TensorProduct.tmul_pow, one_pow, AddMonoidAlgebra.single_pow,
    one_pow, nsmul_one, ZMod.natCast_zmod_val]

/-- `G_κ[V]` of `μ_p` is trivial: `κ[ℤ/p]^(p) ⧸ (V(ker ε))` is `κ`, for every Verschiebung. -/
theorem finrank_quot_verschiebung (V : HopfAlgebra.Verschiebung κ p (κ ⊗[ZMod p] HP p)) :
    Module.finrank κ (HopfAlgebra.FrobeniusTwist κ p (κ ⊗[ZMod p] HP p) ⧸
      Ideal.span (V.toBialgHom '' (RingHom.ker (Bialgebra.counitAlgHom κ
        (κ ⊗[ZMod p] HP p)) : Set (κ ⊗[ZMod p] HP p)))) = 1 := by
  set H := κ ⊗[ZMod p] HP p
  set FT := HopfAlgebra.FrobeniusTwist κ p H
  set J := Ideal.span (V.toBialgHom '' (RingHom.ker (Bialgebra.counitAlgHom κ H) : Set H))
  set T := basisK p κ 1
  set tw := HopfAlgebra.FrobeniusTwist.twist κ p H
  have hT : tw T - 1 ∈ J := by
    have hmem : T - 1 ∈ RingHom.ker (Bialgebra.counitAlgHom κ H) := by
      rw [RingHom.mem_ker, map_sub, map_one, Bialgebra.counitAlgHom_apply, counit_basisK,
        sub_self]
    have : V.toBialgHom (T - 1) ∈ J :=
      Ideal.subset_span (Set.mem_image_of_mem V.toBialgHom hmem)
    rwa [map_sub, map_one, verschiebung_basisK] at this
  have hJ : J ≤ RingHom.ker (Bialgebra.counitAlgHom κ FT) := by
    rw [Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    change Coalgebra.counit (R := κ) (V.toBialgHom x) = 0
    rw [CoalgHomClass.counit_comp_apply]
    exact hx
  have hne : J ≠ ⊤ := fun h => by
    have := hJ (h ▸ Submodule.mem_top : (1 : FT) ∈ J)
    rw [RingHom.mem_ker, map_one] at this
    exact one_ne_zero this
  have : Nontrivial (FT ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hne
  let π : FT →ₐ[κ] FT ⧸ J := Ideal.Quotient.mkₐ κ J
  let s : FT →ₐ[κ] FT ⧸ J := (Algebra.ofId κ _).comp (Bialgebra.counitAlgHom κ FT)
  have hπT : π (tw T) = 1 := by
    rw [← sub_eq_zero, ← map_one π, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hT
  have hsT : s (tw T) = 1 := by
    change algebraMap κ _ (Coalgebra.counit (R := κ) (tw T)) = 1
    rw [← verschiebung_basisK p κ V 1, CoalgHomClass.counit_comp_apply, counit_basisK, map_one]
  letI : Algebra (ZMod p) (FT ⧸ J) :=
    ((algebraMap κ (FT ⧸ J)).comp (algebraMap (ZMod p) κ)).toAlgebra
  have htw : toZModAlgHom p ((π : FT →+* FT ⧸ J).comp tw) =
      toZModAlgHom p ((s : FT →+* FT ⧸ J).comp tw) := by
    refine Algebra.TensorProduct.ext (AlgHom.ext fun c => ?_) ?_
    · change π (tw (algebraMap κ H c)) = s (tw (algebraMap κ H c))
      rw [twist_algebraMap, AlgHom.commutes, AlgHom.commutes]
    · refine AddMonoidAlgebra.algHom_ext (fun g => ?_) (Subsingleton.elim _ _)
      change π (tw ((1 : κ) ⊗ₜ AddMonoidAlgebra.single g 1)) =
        s (tw ((1 : κ) ⊗ₜ AddMonoidAlgebra.single g 1))
      rw [← basisHP_apply, ← Algebra.TensorProduct.basis_apply]
      rw [basisK_eq_pow, map_pow, map_pow, map_pow]
      exact congrArg (· ^ g.val) (hπT.trans hsT.symm)
  have hext : π = s := AlgHom.coe_ringHom_injective <| congrArg CommRingCat.Hom.hom <|
    Limits.PushoutCocone.IsColimit.hom_ext (Algebra.frobeniusTwistIsColimit κ p H)
      (k := CommRingCat.ofHom (π : FT →+* FT ⧸ J))
      (l := CommRingCat.ofHom (s : FT →+* FT ⧸ J))
      (CommRingCat.hom_ext <| RingHom.ext fun c => (π.commutes c).trans (s.commutes c).symm)
      (CommRingCat.hom_ext <| RingHom.ext fun x => DFunLike.congr_fun htw x)
  have hbij : Function.Bijective (Algebra.ofId κ (FT ⧸ J)) := by
    refine ⟨(algebraMap κ (FT ⧸ J)).injective, fun q => ?_⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨_, (DFunLike.congr_fun hext y).symm⟩
  rw [← (AlgEquiv.ofBijective _ hbij).toLinearEquiv.finrank_eq, Module.finrank_self]

/-- `μ_p = Spec 𝔽_p[ℤ/p]` satisfies (d): `rank G_κ[F] · rank G_κ[V] = p · 1`. -/
theorem frobenius_verschiebung_HP (V : HopfAlgebra.Verschiebung κ p (κ ⊗[ZMod p] HP p)) :
    Module.finrank κ ((κ ⊗[ZMod p] HP p) ⧸ Ideal.span ((· ^ p) ''
      (RingHom.ker (Bialgebra.counitAlgHom κ (κ ⊗[ZMod p] HP p)) : Set (κ ⊗[ZMod p] HP p)))) *
    Module.finrank κ (HopfAlgebra.FrobeniusTwist κ p (κ ⊗[ZMod p] HP p) ⧸
      Ideal.span (V.toBialgHom '' (RingHom.ker (Bialgebra.counitAlgHom κ
        (κ ⊗[ZMod p] HP p)) : Set (κ ⊗[ZMod p] HP p)))) = p ^ 1 := by
  rw [finrank_quot_span_pow, finrank_quot_verschiebung, mul_one, pow_one]

theorem HP_rankAtStalk : Module.rankAtStalk (R := ZMod p) (HP p) = fun _ => p ^ (1 * 1) := by
  rw [Module.rankAtStalk_eq_finrank_of_free, finrank_HP]
  funext
  simp

theorem HP_pow_eq_one : toConv (AlgHom.id (ZMod p) (HP p)) ^ (p ^ 1) = 1 := by
  apply (AddMonoidAlgebra.liftMulEquiv (R := ZMod p) (M := ZMod p) (A := _)).symm.injective
  rw [map_pow, map_one]
  refine MonoidHom.ext fun g => ?_
  rw [MonoidHom.pow_apply, MonoidHom.one_apply, ← map_pow]
  have : g ^ (p ^ 1) = 1 := by
    rw [← toAdd_eq_zero, toAdd_pow, nsmul_eq_mul, pow_one]
    simp
  rw [this, map_one]

/-- Over an `𝔽_p`-algebra `p = 0`, so condition (c) is vacuous over `𝔽_p`. -/
theorem natCast_eq_zero_of_zmod (κ : Type*) [Ring κ] [Algebra (ZMod p) κ] : (p : κ) = 0 := by
  rw [← map_natCast (algebraMap (ZMod p) κ), ZMod.natCast_self, map_zero]

/-- `μ_p = Spec 𝔽_p[ℤ/p]` over `𝔽_p` is a truncated Barsotti–Tate group of height `1` and
level `1`: (c) is vacuous over `𝔽_p`, and (d) holds for every Verschiebung datum
(`rank G_κ[F] = p`, `rank G_κ[V] = 1`). The structure is built in the proof. -/
theorem nonempty_muPrime : Nonempty (TruncatedBarsottiTateGroup (ZMod p) p 1 1) :=
  ⟨{ carrier := HP p
     rankAtStalk_eq := HP_rankAtStalk p
     pow_eq_one := HP_pow_eq_one p
     points κ _ _ _ hp := (hp (natCast_eq_zero_of_zmod p κ)).elim
     frobenius_verschiebung κ _ _ _ _ V := frobenius_verschiebung_HP p κ V }⟩

/-- `μ_p` over `𝔽_p`, as a truncated p-divisible group, has dimension `1` and not `0`
(`G_0[F] = G`, of rank `p`). The structure is built in the proof. -/
theorem exists_truncated_hasDimension_one :
    ∃ G : TruncatedBarsottiTateGroup (ZMod p) p 1 1, G.HasDimension 1 ∧ ¬ G.HasDimension 0 :=
  ⟨{ carrier := HP p
     rankAtStalk_eq := HP_rankAtStalk p
     pow_eq_one := HP_pow_eq_one p
     points κ _ _ _ hp := (hp (natCast_eq_zero_of_zmod p κ)).elim
     frobenius_verschiebung κ _ _ _ _ V := frobenius_verschiebung_HP p κ V },
    hasFrobeniusKernelDim_of_pow (HP_pow_mem_range p) _ (by rw [finrank_HP, pow_one]),
    not_hasFrobeniusKernelDim_of_pow (HP_pow_mem_range p) _ (by rw [finrank_HP, pow_one])
      one_ne_zero⟩

end MuP

section Multiplicative

open MvPowerSeries

variable (p : ℕ) [Fact p.Prime]

/-- Frobenius in an `𝔽_p`-algebra: `(1 + x)^{p^t} = 1 + x^{p^t}`. -/
theorem one_add_pow_prime_pow {A : Type*} [CommRing A] [Algebra (ZMod p) A] (x : A) (t : ℕ) :
    (1 + x) ^ (p ^ t) = 1 + x ^ (p ^ t) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  · have : CharP A p := charP_of_injective_algebraMap (algebraMap (ZMod p) A).injective p
    rw [add_pow_char_pow, one_pow]

variable (A : Type*) [CommRing A]

/-- The polynomial `X + Y + XY` of the multiplicative formal group law. -/
def gmPoly : MvPolynomial (Fin 2 × Fin 1) A :=
  MvPolynomial.X (0, 0) + MvPolynomial.X (1, 0) + MvPolynomial.X (0, 0) * MvPolynomial.X (1, 0)

theorem subst₂_gm {τ : Type*} (a b : Fin 1 → MvPowerSeries τ A) :
    MvFormalGroup.subst₂ (fun _ => (gmPoly A : MvPowerSeries (Fin 2 × Fin 1) A)) a b =
      fun _ => a 0 + b 0 + a 0 * b 0 := by
  funext i
  simp only [MvFormalGroup.subst₂]
  rw [subst_coe]
  simp [gmPoly]

/-- The multiplicative formal group law `𝔾̂_m(X, Y) = X + Y + XY`, one-dimensional. -/
def gm : MvFormalGroup A 1 where
  toFun _ := (gmPoly A : MvPowerSeries (Fin 2 × Fin 1) A)
  truncTotal_two i := by
    have hXX : truncTotal 2 (X (0, 0) * X (1, 0) : MvPowerSeries (Fin 2 × Fin 1) A) = 0 := by
      ext d
      rw [coeff_truncTotal_eq_ite, MvPolynomial.coeff_zero]
      split_ifs with h
      · rw [X_def, X_def, monomial_mul_monomial, coeff_monomial, if_neg]
        rintro rfl
        simp only [Fin.isValue, map_add, Finsupp.degree_single, Nat.reduceAdd,
            lt_self_iff_false] at h
      · rfl
    fin_cases i
    simp only [gmPoly, MvPolynomial.coe_add, MvPolynomial.coe_X, MvPolynomial.coe_mul, map_add,
      hXX, add_zero]
    rfl
  assoc := by
    simp only [subst₂_gm]
    funext i
    ring

theorem gm_nsmulSeries_succ (n : ℕ) :
    (gm A).nsmulSeries (n + 1) = fun _ => (1 + X 0) ^ (n + 1) - 1 := by
  induction n with
  | zero =>
    funext i
    fin_cases i
    simp [MvFormalGroup.nsmulSeries]
  | succ n ih =>
    rw [show (gm A).nsmulSeries (n + 1 + 1) =
      MvFormalGroup.subst₂ (gm A).toFun X ((gm A).nsmulSeries (n + 1)) from rfl, ih]
    show MvFormalGroup.subst₂ (fun _ => (gmPoly A : MvPowerSeries (Fin 2 × Fin 1) A)) X _ = _
    rw [subst₂_gm]
    funext i
    ring

theorem gm_nsmulSeries_pow (t : ℕ) :
    (gm (ZMod p)).nsmulSeries (p ^ t) = fun _ => X 0 ^ (p ^ t) := by
  have h : p ^ t = (p ^ t - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_pow _ _
    (Fact.out : p.Prime).pos)).symm
  rw [h, gm_nsmulSeries_succ, ← h, one_add_pow_prime_pow, add_sub_cancel_left]

/-- The ideal `J_t = ([p^t]_F(X)) = (X^{p^t})` of `𝔽_p[[X]]`. -/
theorem span_range_nsmulSeries (t : ℕ) :
    Ideal.span (Set.range ((gm (ZMod p)).nsmulSeries (p ^ t))) =
      Ideal.span {(X 0 : MvPowerSeries (Fin 1) (ZMod p)) ^ (p ^ t)} := by
  rw [gm_nsmulSeries_pow, Set.range_const]

theorem mem_span_iff (t : ℕ) (f : MvPowerSeries (Fin 1) (ZMod p)) :
    f ∈ Ideal.span (Set.range ((gm (ZMod p)).nsmulSeries (p ^ t))) ↔
      ∀ m : Fin 1 →₀ ℕ, m 0 < p ^ t → coeff m f = 0 := by
  rw [span_range_nsmulSeries, Ideal.mem_span_singleton, X_pow_dvd_iff]

theorem le_single_iff (t : ℕ) (m : Fin 1 →₀ ℕ) :
    m ≤ Finsupp.single 0 (p ^ t - 1) ↔ m 0 < p ^ t := by
  have := Nat.one_le_pow t p (Fact.out : p.Prime).pos
  rw [Finsupp.le_def]
  constructor
  · intro h
    have := h 0
    simp only [Finsupp.single_eq_same] at this
    omega
  · intro h i
    fin_cases i
    simp only [Fin.zero_eta, Finsupp.single_eq_same]
    omega

variable {A}

theorem aeval_eq_zero_of_coeff {R : Type*} [CommRing R] [Algebra R A] {a : A} {N : ℕ}
    (ha : a ^ N = 0) (P : MvPolynomial (Fin 1) R) (hP : ∀ m, m 0 < N → P.coeff m = 0) :
    MvPolynomial.aeval (fun _ => a) P = 0 := by
  rw [P.as_sum, map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_one]
  have : N ≤ m 0 := by
    by_contra h
    exact (MvPolynomial.mem_support_iff.mp hm) (hP m (by omega))
  rw [pow_eq_zero_of_le this ha, mul_zero]

variable [Algebra (ZMod p) A]

/-- `f ↦ Σ_{i < p^t} f_i a^i`, evaluation at `a` with `a^{p^t} = 0`. -/
def evalLin (t : ℕ) (a : A) : MvPowerSeries (Fin 1) (ZMod p) →ₗ[ZMod p] A :=
  (MvPolynomial.aeval (fun _ : Fin 1 => a)).toLinearMap ∘ₗ
    trunc' (ZMod p) (Finsupp.single 0 (p ^ t - 1))

theorem evalLin_of_coeff (t : ℕ) (a : A) (f : MvPowerSeries (Fin 1) (ZMod p))
    (hf : ∀ m : Fin 1 →₀ ℕ, m 0 < p ^ t → coeff m f = 0) : evalLin p t a f = 0 := by
  have : trunc' (ZMod p) (Finsupp.single 0 (p ^ t - 1)) f = 0 := by
    ext m
    rw [coeff_trunc', MvPolynomial.coeff_zero]
    split_ifs with h
    · exact hf m ((le_single_iff p t m).mp h)
    · rfl
  simp only [evalLin, LinearMap.coe_comp, Function.comp_apply, this, map_zero]

theorem evalLin_coe (t : ℕ) {a : A} (ha : a ^ (p ^ t) = 0) (P : MvPolynomial (Fin 1) (ZMod p)) :
    evalLin p t a (P : MvPowerSeries (Fin 1) (ZMod p)) = MvPolynomial.aeval (fun _ => a) P := by
  have h := aeval_eq_zero_of_coeff ha
    (P - trunc' (ZMod p) (Finsupp.single 0 (p ^ t - 1)) (P : MvPowerSeries (Fin 1) (ZMod p)))
    fun m hm => by
      rw [MvPolynomial.coeff_sub, coeff_trunc', if_pos ((le_single_iff p t m).mpr hm),
        MvPolynomial.coeff_coe, sub_self]
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

theorem evalLin_mul (t : ℕ) {a : A} (ha : a ^ (p ^ t) = 0) (f g : MvPowerSeries (Fin 1) (ZMod p)) :
    evalLin p t a (f * g) = evalLin p t a f * evalLin p t a g := by
  set n : Fin 1 →₀ ℕ := Finsupp.single 0 (p ^ t - 1)
  have h1 : evalLin p t a f * evalLin p t a g =
      evalLin p t a ((trunc' (ZMod p) n f * trunc' (ZMod p) n g : MvPolynomial _ _) :
        MvPowerSeries (Fin 1) (ZMod p)) := by
    rw [evalLin_coe p t ha, map_mul]
    rfl
  rw [h1, ← sub_eq_zero, ← map_sub]
  refine evalLin_of_coeff p t a _ fun m hm => ?_
  rw [map_sub, MvPolynomial.coeff_coe,
    coeff_trunc'_mul_trunc'_eq_coeff_mul n f g ((le_single_iff p t m).mpr hm), sub_self]

/-- Evaluation at `a` (`a^{p^t} = 0`) as an algebra map `𝔽_p[[X]] → A`. -/
def evalAlgHom (t : ℕ) {a : A} (ha : a ^ (p ^ t) = 0) :
    MvPowerSeries (Fin 1) (ZMod p) →ₐ[ZMod p] A :=
  AlgHom.ofLinearMap (evalLin p t a)
    (by simp only [evalLin, LinearMap.coe_comp, Function.comp_apply, trunc'_one,
      AlgHom.toLinearMap_apply, map_one])
    (evalLin_mul p t ha)

/-- The torsion algebra `B_t = 𝔽_p[[X]]/([p^t](X))` of `𝔾̂_m`. -/
abbrev B (t : ℕ) : Type := (gm (ZMod p)).pPowTorsionAlgebra p t

/-- The class of `X` in `B_t`. -/
abbrev xB (t : ℕ) : B p t := Ideal.Quotient.mk _ (X 0)

/-- `B_t → A`, `X ↦ a`, for `a^{p^t} = 0`. -/
def evalQ (t : ℕ) {a : A} (ha : a ^ (p ^ t) = 0) : B p t →ₐ[ZMod p] A :=
  Ideal.Quotient.liftₐ _ (evalAlgHom p t ha) fun f hf =>
    evalLin_of_coeff p t a f ((mem_span_iff p t f).mp hf)

theorem evalQ_xB (t : ℕ) {a : A} (ha : a ^ (p ^ t) = 0) : evalQ p t ha (xB p t) = a := by
  change evalLin p t a (X 0) = a
  rw [← MvPolynomial.coe_X, evalLin_coe p t ha, MvPolynomial.aeval_X]

theorem xB_pow (t : ℕ) : xB p t ^ (p ^ t) = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, span_range_nsmulSeries]
  exact Ideal.mem_span_singleton_self _

theorem algHom_ext_B (t : ℕ) {ψ₁ ψ₂ : B p t →ₐ[ZMod p] A} (h : ψ₁ (xB p t) = ψ₂ (xB p t)) :
    ψ₁ = ψ₂ := by
  set J := Ideal.span (Set.range ((gm (ZMod p)).nsmulSeries (p ^ t)))
  set n : Fin 1 →₀ ℕ := Finsupp.single 0 (p ^ t - 1)
  have hpoly : ψ₁.comp ((Ideal.Quotient.mkₐ (ZMod p) J).comp
      (MvPolynomial.coeToMvPowerSeries.algHom (ZMod p))) = ψ₂.comp ((Ideal.Quotient.mkₐ _ J).comp
      (MvPolynomial.coeToMvPowerSeries.algHom (ZMod p))) :=
    MvPolynomial.algHom_ext fun i => by
      fin_cases i
      simpa [MvPolynomial.coeToMvPowerSeries.algHom_apply] using h
  refine Ideal.Quotient.algHom_ext _ (AlgHom.ext fun f => ?_)
  have hf : Ideal.Quotient.mk J f = Ideal.Quotient.mk J (trunc' (ZMod p) n f : MvPowerSeries _ _) :=
    Ideal.Quotient.eq.mpr ((mem_span_iff p t _).mpr fun m hm => by
      rw [map_sub, MvPolynomial.coeff_coe, coeff_trunc', if_pos ((le_single_iff p t m).mpr hm),
        sub_self])
  have := congrArg (fun φ => φ (trunc' (ZMod p) n f)) hpoly
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    MvPolynomial.coeToMvPowerSeries.algHom_apply, MvPowerSeries.map_id, Algebra.algebraMap_self,
    RingHom.id_apply] at this ⊢
  rw [hf]
  convert this

/-- The first `p^t` coefficients, `𝔽_p[[X]] → 𝔽_p^{p^t}`. -/
def coeffLin (t : ℕ) : MvPowerSeries (Fin 1) (ZMod p) →ₗ[ZMod p] (Fin (p ^ t) → ZMod p) :=
  LinearMap.pi fun i => MvPowerSeries.coeff (Finsupp.single 0 (i : ℕ))

theorem coeffLin_surjective (t : ℕ) : Function.Surjective (coeffLin p t) := by
  intro v
  refine ⟨∑ i : Fin (p ^ t), MvPowerSeries.monomial (Finsupp.single 0 (i : ℕ)) (v i), ?_⟩
  funext j
  simp only [coeffLin, LinearMap.pi_apply, map_sum, MvPowerSeries.coeff_monomial]
  rw [Finset.sum_eq_single j (fun i _ hij => if_neg fun h => hij (Fin.ext
    (Finsupp.single_injective 0 h).symm)) (by simp), if_pos rfl]

theorem ker_coeffLin (t : ℕ) : LinearMap.ker (coeffLin p t) =
    (Ideal.span (Set.range ((gm (ZMod p)).nsmulSeries (p ^ t)))).restrictScalars (ZMod p) := by
  ext f
  rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, mem_span_iff]
  constructor
  · intro h m hm
    have := congrFun h ⟨m 0, hm⟩
    rwa [Finsupp.unique_single m]
  · intro h
    funext i
    exact h _ (by simp)

/-- `B_t ≃ 𝔽_p^{p^t}` as `𝔽_p`-vector spaces. -/
def bLinearEquiv (t : ℕ) : B p t ≃ₗ[ZMod p] (Fin (p ^ t) → ZMod p) :=
  (Submodule.Quotient.restrictScalarsEquiv (ZMod p) _).symm ≪≫ₗ
    (Submodule.quotEquivOfEq _ _ (ker_coeffLin p t).symm) ≪≫ₗ
    (coeffLin p t).quotKerEquivOfSurjective (coeffLin_surjective p t)

theorem finrank_B (t : ℕ) : Module.finrank (ZMod p) (B p t) = p ^ t := by
  rw [(bLinearEquiv p t).finrank_eq, Module.finrank_fin_fun]

instance (t : ℕ) : Module.Finite (ZMod p) (B p t) := Module.Finite.equiv (bLinearEquiv p t).symm

/-- `μ_{p^∞}(A) = {u ∈ Aˣ | u^{p^t} = 1 for some t}`. -/
def muSub (A : Type*) [CommRing A] : Subgroup Aˣ where
  carrier := {u | ∃ t : ℕ, u ^ (p ^ t) = 1}
  mul_mem' := by
    rintro u v ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s + t, ?_⟩
    rw [mul_pow, pow_add, pow_mul, hs, one_pow, one_mul, mul_comm (p ^ s), pow_mul, ht, one_pow]
  one_mem' := ⟨0, one_pow _⟩
  inv_mem' := by
    rintro u ⟨t, ht⟩
    exact ⟨t, by rw [inv_pow, ht, inv_one]⟩

/-- `μ_{p^∞}(f)`. -/
def muMap {A A' : Type*} [CommRing A] [CommRing A'] (f : A →+* A') : muSub p A →* muSub p A' :=
  ((Units.map (f : A →* A')).comp (muSub p A).subtype).codRestrict (muSub p A') fun u => by
    obtain ⟨t, ht⟩ := u.2
    exact ⟨t, by rw [MonoidHom.comp_apply, ← map_pow, Subgroup.coe_subtype, ht, map_one]⟩

/-- The functor `μ_{p^∞} : CAlg_{𝔽_p} → Ab`. -/
def muFunctor : CommAlgCat.{0} (ZMod p) ⥤ AddCommGrpCat.{0} where
  obj A := AddCommGrpCat.of (Additive (muSub p A))
  map f := AddCommGrpCat.ofHom (MonoidHom.toAdditive (muMap p f.hom.toRingHom))
  map_id _ := rfl
  map_comp _ _ := rfl

variable {p} in
/-- The coordinate `u - 1` of the image `u` of `1` under `φ : ℤ/p^t → μ_{p^∞}(A)`. -/
def coordOf {A : CommAlgCat.{0} (ZMod p)} {t : ℕ} (φ : ZMod (p ^ t) →+ Additive (muSub p A)) : A :=
  ((Additive.toMul (φ 1) : muSub p A) : Aˣ) - 1

theorem coordOf_pow {A : CommAlgCat.{0} (ZMod p)} {t : ℕ}
    (φ : ZMod (p ^ t) →+ Additive (muSub p A)) : coordOf φ ^ (p ^ t) = 0 := by
  have h1 : (p ^ t) • φ 1 = 0 := by
    rw [← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, map_zero]
  have hu : (((Additive.toMul (φ 1) : muSub p A) : Aˣ) : A) ^ (p ^ t) = 1 := by
    have := congrArg (fun z => (((Additive.toMul z : muSub p A) : Aˣ) : A)) h1
    simpa using this
  have := one_add_pow_prime_pow p (coordOf φ) t
  rw [coordOf, add_sub_cancel, hu] at this
  exact (add_eq_left.mp this.symm)

variable {p} in
/-- The unit `1 + b`, `b^{p^t} = 0`, as a point of `μ_{p^∞}`. -/
def unitOf {A : CommAlgCat.{0} (ZMod p)} {t : ℕ} {b : A} (hb : b ^ (p ^ t) = 0) : muSub p A :=
  ⟨Units.ofPowEqOne (1 + b) (p ^ t) (by rw [one_add_pow_prime_pow, hb, add_zero])
    (pow_ne_zero _ (Fact.out : p.Prime).ne_zero),
    ⟨t, Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_ofPowEqOne, one_add_pow_prime_pow, hb, add_zero,
        Units.val_one])⟩⟩

theorem unitOf_val {A : CommAlgCat.{0} (ZMod p)} {t : ℕ} {b : A} (hb : b ^ (p ^ t) = 0) :
    (((unitOf hb : muSub p A) : Aˣ) : A) = 1 + b := rfl

theorem unitOf_pow {A : CommAlgCat.{0} (ZMod p)} {t : ℕ} {b : A} (hb : b ^ (p ^ t) = 0) :
    unitOf hb ^ (p ^ t) = 1 :=
  Subtype.ext (Units.ext (by
    rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val, unitOf_val, one_add_pow_prime_pow, hb,
      add_zero]
    rfl))

variable {p} in
/-- The homomorphism `ℤ/p^t → μ_{p^∞}(A)`, `1 ↦ 1 + b`. -/
def homOf {A : CommAlgCat.{0} (ZMod p)} {t : ℕ} {b : A} (hb : b ^ (p ^ t) = 0) :
    ZMod (p ^ t) →+ Additive (muSub p A) :=
  ZMod.lift (p ^ t) ⟨zmultiplesHom _ (Additive.ofMul (unitOf hb)), by
    rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, unitOf_pow, ofMul_one]⟩

theorem homOf_one {A : CommAlgCat.{0} (ZMod p)} {t : ℕ} {b : A} (hb : b ^ (p ^ t) = 0) :
    homOf hb 1 = Additive.ofMul (unitOf hb) := by
  have := ZMod.lift_coe (p ^ t) ⟨zmultiplesHom _ (Additive.ofMul (unitOf hb)), ?_⟩ 1
  · rw [Int.cast_one] at this
    rw [homOf, this]
    simp
  · rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, unitOf_pow, ofMul_one]

theorem addMonoidHom_ext_zmod {M : Type*} [AddCommGroup M] {n : ℕ} [NeZero n]
    {φ ψ : ZMod n →+ M} (h : φ 1 = ψ 1) : φ = ψ :=
  AddMonoidHom.ext fun x => by
    rw [← ZMod.natCast_zmod_val x, ← nsmul_one, map_nsmul, map_nsmul, h]

theorem xB_pow_map {A : CommAlgCat.{0} (ZMod p)} (t : ℕ) (ψ : B p t →ₐ[ZMod p] A) :
    ψ (xB p t) ^ (p ^ t) = 0 := by
  rw [← map_pow, xB_pow, map_zero]

/-- `G[p^t](A) ≅ Hom(B_t, A)`, naturally in `A`. -/
def muTorsionIso (t : ℕ) :
    AlgebraicGeometry.PDivisibleGroup.torsion (muFunctor p) (p ^ t) ⋙ forget AddCommGrpCat ≅
      coyoneda.obj (Opposite.op (CommAlgCat.of (ZMod p) (B p t))) :=
  have : NeZero (p ^ t) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  NatIso.ofComponents (fun A => Equiv.toIso
    { toFun := fun φ => CommAlgCat.ofHom (evalQ p t (coordOf_pow p φ))
      invFun := fun ψ => homOf (xB_pow_map p t ψ.hom)
      left_inv := fun φ => by
        refine addMonoidHom_ext_zmod ?_
        rw [homOf_one]
        apply Additive.toMul.injective
        refine Subtype.ext (Units.ext ?_)
        change 1 + evalQ p t (coordOf_pow p φ) (xB p t) = _
        rw [evalQ_xB]
        exact add_sub_cancel _ _
      right_inv := fun ψ => by
        refine CommAlgCat.hom_ext (algHom_ext_B p t ?_)
        change evalQ p t (coordOf_pow p _) (xB p t) = _
        rw [evalQ_xB]
        simp only [coordOf, homOf_one, toMul_ofMul, unitOf_val, add_sub_cancel_left] })
    fun {A A'} f => by
      ext φ
      refine CommAlgCat.hom_ext (algHom_ext_B p t ?_)
      change evalQ p t (coordOf_pow p _) (xB p t) = f.hom (evalQ p t (coordOf_pow p φ) (xB p t))
      rw [evalQ_xB, evalQ_xB]
      simp only [coordOf, map_sub, map_one]
      rfl

/-- `μ_{p^∞}` over `𝔽_p`, the p-divisible group of height `1` of `𝔾̂_m`: `G[p^t] = μ_{p^t}` is
corepresented by `B_t = 𝔽_p[[X]]/(X^{p^t})` (`X = u - 1`) of rank `p^t`. -/
def muPInfty : AlgebraicGeometry.PDivisibleGroup (ZMod p) p 1 where
  toFunctor := muFunctor p
  torsionAlgebra t := CommAlgCat.of (ZMod p) (B p t)
  torsionIso t := muTorsionIso p t
  finite t := inferInstanceAs (Module.Finite (ZMod p) (B p t))
  projective t := inferInstanceAs (Module.Projective (ZMod p) (B p t))
  rankAtStalk_eq t := by
    change Module.rankAtStalk (R := ZMod p) (B p t) = _
    rw [Module.rankAtStalk_eq_finrank_of_free, finrank_B, one_mul]
    rfl
  exists_pow_smul_eq_zero A x := by
    obtain ⟨t, ht⟩ := (Additive.toMul x).2
    refine ⟨t, Additive.toMul.injective (Subtype.ext ?_)⟩
    change ((Additive.toMul x : muSub p A) : Aˣ) ^ (p ^ t) = 1
    exact ht
  exists_smul_eq_map A x := by
    rcases subsingleton_or_nontrivial A with hA | hA
    · refine ⟨A, 𝟙 A, RingHom.FaithfullyFlat.of_bijective
        ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩, x, ?_⟩
      apply Additive.toMul.injective
      exact Subtype.ext (Units.ext (Subsingleton.elim _ _))
    · obtain ⟨t, ht⟩ := (Additive.toMul x).2
      set u : Aˣ := ((Additive.toMul x : muSub p A) : Aˣ) with hu
      have ht' : (u : A) ^ (p ^ t) = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_one]
        exact congrArg Units.val ht
      have hp0 := (Fact.out : p.Prime).ne_zero
      set g : Polynomial A := Polynomial.X ^ p - Polynomial.C (u : A)
      have hg : g.Monic := Polynomial.monic_X_pow_sub_C _ hp0
      have hdim : (AdjoinRoot.powerBasis' hg).dim = p := Polynomial.natDegree_X_pow_sub_C
      have : Nonempty (Fin (AdjoinRoot.powerBasis' hg).dim) := ⟨⟨0, by omega⟩⟩
      have : Module.Free A (AdjoinRoot g) := .of_basis (AdjoinRoot.powerBasis' hg).basis
      have : Nontrivial (AdjoinRoot g) :=
        (AdjoinRoot.powerBasis' hg).basis.repr.symm.injective.nontrivial
      have hroot : AdjoinRoot.root g ^ p = AdjoinRoot.of g (u : A) := by
        have := AdjoinRoot.eval₂_root g
        simpa [g, sub_eq_zero] using this
      let y : (AdjoinRoot g)ˣ := Units.ofPowEqOne (AdjoinRoot.root g) (p * p ^ t)
        (by rw [pow_mul, hroot, ← map_pow, ht', map_one]) (by positivity)
      refine ⟨CommAlgCat.of (ZMod p) (AdjoinRoot g),
        CommAlgCat.ofHom (IsScalarTower.toAlgHom (ZMod p) A (AdjoinRoot g)), ?_,
        Additive.ofMul ⟨y, ⟨t + 1, Units.ext ?_⟩⟩, ?_⟩
      · exact RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
      · rw [Units.val_pow_eq_pow_val, Units.val_ofPowEqOne, pow_succ', pow_mul, hroot, ← map_pow,
          ht', map_one, Units.val_one]
      · apply Additive.toMul.injective
        refine Subtype.ext (Units.ext ?_)
        change (y : AdjoinRoot g) ^ p = algebraMap A (AdjoinRoot g) (u : A)
        rw [Units.val_ofPowEqOne, hroot, AdjoinRoot.algebraMap_eq]

/-- `μ_{2^∞}` over `𝔽_2`, a 2-divisible group of height `1` (Hopkins–Lurie, Definition 3.1.1; the
p-divisible group of the height-`1` formal group `𝔾̂_m`, Behrens, Example 1.7.3). -/
def muTwoInfty : AlgebraicGeometry.PDivisibleGroup (ZMod 2) 2 1 := muPInfty 2

theorem trunc'_gmPoly {k : ℕ} (hk : 1 ≤ k) :
    trunc' (ZMod p) (Finsupp.equivFunOnFinite.symm fun _ => k)
      ((gmPoly (ZMod p) : MvPolynomial (Fin 2 × Fin 1) (ZMod p)) :
        MvPowerSeries (Fin 2 × Fin 1) (ZMod p)) = gmPoly (ZMod p) := by
  set e₁ : Fin 2 × Fin 1 →₀ ℕ := Finsupp.single (0, 0) 1
  set e₂ : Fin 2 × Fin 1 →₀ ℕ := Finsupp.single (1, 0) 1
  have hpoly : ((gmPoly (ZMod p) : MvPolynomial (Fin 2 × Fin 1) (ZMod p)) :
      MvPowerSeries (Fin 2 × Fin 1) (ZMod p)) =
      monomial e₁ 1 + monomial e₂ 1 + monomial (e₁ + e₂) 1 := by
    simp only [gmPoly, MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_X, X_def,
      monomial_mul_monomial, mul_one, e₁, e₂]
  have hmem : ∀ e : Fin 2 × Fin 1 →₀ ℕ, (∀ q, e q ≤ 1) →
      e ∈ Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => k) := fun e he => by
    rw [Finset.mem_Iic, Finsupp.le_def]
    intro q
    have := he q
    rw [Finsupp.coe_equivFunOnFinite_symm]
    omega
  have h₁ : ∀ q, e₁ q ≤ 1 := fun q => by
    simp only [e₁, Finsupp.single_apply]; split_ifs <;> omega
  have h₂ : ∀ q, e₂ q ≤ 1 := fun q => by
    simp only [e₂, Finsupp.single_apply]; split_ifs <;> omega
  have h₁₂ : ∀ q, (e₁ + e₂) q ≤ 1 := fun q => by
    fin_cases q <;> simp [e₁, e₂]
  rw [hpoly]
  change truncFinset _ _ _ = _
  rw [map_add, map_add, truncFinset_monomial _ (hmem _ h₁), truncFinset_monomial _ (hmem _ h₂),
    truncFinset_monomial _ (hmem _ h₁₂)]
  simp only [gmPoly, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, e₁, e₂]

end Multiplicative

section MuInfty

variable (p : ℕ) [Fact p.Prime]

/-- The augmentation `ε_t : B_t → 𝔽_p` of `μ_{p^∞}` (the unit section of `μ_{p^t}`). -/
abbrev counitB (t : ℕ) : B p t →ₐ[ZMod p] ZMod p := ((muPInfty p).counit t).hom

/-- The augmentation ideal `I_t = ker ε_t` of `B_t`. -/
abbrev IB (t : ℕ) : Ideal (B p t) := RingHom.ker (counitB p t)

theorem counit_xB (t : ℕ) : counitB p t (xB p t) = 0 := by
  change evalQ p t (coordOf_pow p _) (xB p t) = 0
  rw [evalQ_xB]
  exact sub_self (1 : ZMod p)

theorem transition_xB (t : ℕ) : ((muPInfty p).transition t).hom (xB p (t + 1)) = xB p t := by
  change evalQ p (t + 1) (coordOf_pow p _) (xB p (t + 1)) = _
  rw [evalQ_xB]
  change ((Additive.toMul (homOf (xB_pow_map p t
    (CommAlgCat.Hom.hom (𝟙 (CommAlgCat.of (ZMod p) (B p t)))))
      (ZMod.castHom (pow_dvd_pow p t.le_succ) (ZMod (p ^ t)) 1))).1.1 : B p t) - 1 = xB p t
  rw [map_one, homOf_one, toMul_ofMul, unitOf_val, add_sub_cancel_left]
  rfl

/-- In `B_1 = 𝔽_p[[X]]/(X^p)` every `p`-th power is a scalar. -/
theorem B_one_pow_mem_range (b : B p 1) :
    ∃ r : ZMod p, b ^ p = algebraMap (ZMod p) (B p 1) r := by
  have : Nontrivial (B p 1) := Module.nontrivial_of_finrank_pos (R := ZMod p)
    (by rw [finrank_B]; exact pow_pos (Fact.out : p.Prime).pos _)
  have : CharP (B p 1) p := charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  let F : B p 1 →ₐ[ZMod p] B p 1 :=
    { frobenius (B p 1) p with
      commutes' := fun r => by
        change algebraMap (ZMod p) (B p 1) r ^ p = _
        rw [← map_pow, ZMod.pow_card] }
  let E : B p 1 →ₐ[ZMod p] B p 1 := (Algebra.ofId _ _).comp (counitB p 1)
  have hFE : F = E := algHom_ext_B p 1 (by
    change xB p 1 ^ p = algebraMap (ZMod p) (B p 1) (counitB p 1 (xB p 1))
    rw [counit_xB, map_zero]
    simpa using xB_pow p 1)
  exact ⟨_, DFunLike.congr_fun hFE b⟩

/-- `μ_{p^∞}` over `𝔽_p` has dimension `1`. -/
theorem muPInfty_hasDimension_one : (muPInfty p).HasDimension 1 :=
  hasFrobeniusKernelDim_of_pow (B_one_pow_mem_range p) _ (by rw [finrank_B])

/-- `μ_{p^∞}` over `𝔽_p` does not have dimension `0`. -/
theorem muPInfty_not_hasDimension_zero : ¬ (muPInfty p).HasDimension 0 :=
  not_hasFrobeniusKernelDim_of_pow (B_one_pow_mem_range p) _ (by rw [finrank_B]) one_ne_zero

/-- The class `X̄ ∈ I_t/I_t²` of the coordinate, `I_t` the augmentation ideal of `B_t`. -/
def cotangentX (t : ℕ) : (IB p t).Cotangent :=
  Ideal.toCotangent _ ⟨xB p t, (RingHom.mem_ker).mpr (counit_xB p t)⟩

theorem cotangentTransition_cotangentX (t : ℕ) :
    (muPInfty p).cotangentTransition t (cotangentX p (t + 1)) = cotangentX p t := by
  rw [PDivisibleGroup.cotangentTransition, cotangentX]
  exact (Ideal.mapCotangent_toCotangent _ _ _ _ _).trans
    (congrArg _ (Subtype.ext (transition_xB p t)))

theorem cotangentTransition_smul (t : ℕ) (c : ZMod p) :
    (muPInfty p).cotangentTransition t (c • cotangentX p (t + 1)) = c • cotangentX p t :=
  (((muPInfty p).cotangentTransition t).map_smul c (cotangentX p (t + 1))).trans
    (congrArg _ (cotangentTransition_cotangentX p t))

theorem eps_pow_eq_zero {t : ℕ} (ht : 1 ≤ t) :
    (DualNumber.eps : DualNumber (ZMod p)) ^ (p ^ t) = 0 :=
  pow_eq_zero_of_le (Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt)
    (by rw [pow_two, DualNumber.eps_mul_eps])

theorem fst_evalQ_eps {t : ℕ} (ht : 1 ≤ t) (b : B p t) :
    (evalQ p t (eps_pow_eq_zero p ht) b).fst = counitB p t b := by
  have : (TrivSqZeroExt.fstHom (ZMod p) (ZMod p) (ZMod p)).comp (evalQ p t (eps_pow_eq_zero p ht))
      = counitB p t :=
    algHom_ext_B p t (by
      rw [AlgHom.comp_apply, evalQ_xB]
      exact (counit_xB p t).symm)
  exact DFunLike.congr_fun this b

/-- For `t ≥ 1`, `I_t/I_t²` is spanned by `X̄`. -/
theorem exists_eq_smul_cotangentX {t : ℕ} (ht : 1 ≤ t)
    (y : (IB p t).Cotangent) : ∃ c : ZMod p, y = c • cotangentX p t := by
  obtain ⟨a, rfl⟩ := Ideal.toCotangent_surjective (IB p t) y
  set d := evalQ p t (eps_pow_eq_zero p ht)
  have hx2 : (Ideal.Quotient.mk (IB p t ^ 2) (xB p t)) *
      (Ideal.Quotient.mk (IB p t ^ 2) (xB p t)) = 0 := by
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, pow_two]
    exact Ideal.mul_mem_mul (counit_xB p t) (counit_xB p t)
  let L : DualNumber (ZMod p) →ₐ[ZMod p] B p t ⧸ IB p t ^ 2 :=
    DualNumber.lift ⟨(Algebra.ofId (ZMod p) (B p t ⧸ IB p t ^ 2),
      Ideal.Quotient.mk (IB p t ^ 2) (xB p t)),
      hx2, fun _ => Commute.all (Ideal.Quotient.mk (IB p t ^ 2) (xB p t)) _⟩
  have hL : Ideal.Quotient.mkₐ (ZMod p) (IB p t ^ 2) = L.comp d := by
    refine algHom_ext_B (A := B p t ⧸ IB p t ^ 2) p t
      (ψ₁ := Ideal.Quotient.mkₐ (ZMod p) (IB p t ^ 2))
      (ψ₂ := L.comp d) ?_
    change Ideal.Quotient.mk (IB p t ^ 2) (xB p t) = L (d (xB p t))
    have hd : d (xB p t) = (DualNumber.eps : DualNumber (ZMod p)) :=
      evalQ_xB p t (eps_pow_eq_zero p ht)
    rw [hd]
    simp [L]
  have key : Ideal.Quotient.mk (IB p t ^ 2) (a : B p t) =
      (d a).snd • Ideal.Quotient.mk (IB p t ^ 2) (xB p t) := by
    have h := DFunLike.congr_fun hL (a : B p t)
    rw [AlgHom.comp_apply, ← TrivSqZeroExt.inl_fst_add_inr_snd_eq (d a), fst_evalQ_eps p ht,
      (RingHom.mem_ker).mp a.2, TrivSqZeroExt.inl_zero, zero_add, DualNumber.inr_eq_smul_eps,
      map_smul] at h
    simpa [L] using h
  refine ⟨(d a).snd, ?_⟩
  rw [cotangentX, ← algebraMap_smul (B p t) (d a).snd, ← map_smul, eq_comm, ← sub_eq_zero,
    ← map_sub, Ideal.toCotangent_eq_zero, Submodule.coe_sub, Submodule.coe_smul, smul_eq_mul,
    ← Ideal.Quotient.eq, map_mul, key, Algebra.smul_def, Ideal.Quotient.mk_algebraMap]

/-- For `t ≥ 1`, `X̄ ≠ 0` in `I_t/I_t²` (`X ∉ I_t²`). -/
theorem cotangentX_ne_zero {t : ℕ} (ht : 1 ≤ t) : cotangentX p t ≠ 0 := by
  set I := IB p t
  set d := evalQ p t (eps_pow_eq_zero p ht)
  rw [cotangentX, Ne, Ideal.toCotangent_eq_zero]
  intro hmem
  have key : ∀ y ∈ I ^ 2, (d y).snd = 0 := by
    intro y hy
    rw [pow_two] at hy
    refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · rw [map_mul, TrivSqZeroExt.snd_mul, fst_evalQ_eps p ht, fst_evalQ_eps p ht,
        (RingHom.mem_ker).mp ha, (RingHom.mem_ker).mp hb]
      simp
    · rw [map_add, TrivSqZeroExt.snd_add, hx, hy, add_zero]
  have := key _ hmem
  rw [evalQ_xB] at this
  exact one_ne_zero this

/-- `μ_{p^∞}` over `𝔽_p` is trivializable: `ω = 𝔽_p · (X̄)_t`. -/
theorem muPInfty_isTrivializable : (muPInfty p).IsTrivializable := by
  let e : (muPInfty p).cotangentSpace :=
    ⟨cotangentX p, fun t => cotangentTransition_cotangentX p t⟩
  have hinj : ∀ {t : ℕ}, 1 ≤ t → ∀ c c' : ZMod p,
      c • cotangentX p t = c' • cotangentX p t → c = c' :=
    fun ht c c' h => smul_left_injective (ZMod p) (cotangentX_ne_zero p ht) h
  let f : ZMod p →ₗ[ZMod p] (muPInfty p).cotangentSpace := LinearMap.toSpanSingleton _ _ e
  refine ⟨(LinearEquiv.ofBijective f ⟨fun c c' h => ?_, fun x => ?_⟩).symm⟩
  · have := congrArg (fun z : (muPInfty p).cotangentSpace => z.1 1) h
    exact hinj le_rfl c c' this
  · obtain ⟨c, hc⟩ := exists_eq_smul_cotangentX p le_rfl (x.1 1)
    have hall : ∀ t, 1 ≤ t → x.1 t = c • cotangentX p t := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact hc
      | succ t ht ih =>
        obtain ⟨c', hc'⟩ := exists_eq_smul_cotangentX p (by omega) (x.1 (t + 1))
        have h1 : c' • cotangentX p t = c • cotangentX p t := by
          rw [← ih, ← x.2 t, hc']
          exact (cotangentTransition_smul p t c').symm
        rw [hc', hinj ht c' c h1]
    refine ⟨c, Subtype.ext (funext fun t => ?_)⟩
    rcases t with _ | t
    · have h0 : x.1 0 = c • cotangentX p 0 := by
        rw [← x.2 0, hc]
        exact cotangentTransition_smul p 0 c
      exact h0.symm
    · exact (hall (t + 1) (by omega)).symm

end MuInfty

/-- `𝔽_p` is complete for its maximal ideal `0`. -/
theorem isAdicComplete_zmod (p : ℕ) [Fact p.Prime] :
    IsAdicComplete (IsLocalRing.maximalIdeal (ZMod p)) (ZMod p) := by
  rw [IsLocalRing.maximalIdeal_eq_bot]
  infer_instance

end AlgebraicGeometry.PDivisibleGroup.Sanity

namespace MvFormalGroup.Sanity

open AlgebraicGeometry.PDivisibleGroup.Sanity MvPowerSeries CategoryTheory

attribute [local instance] isAdicComplete_zmod

variable (p : ℕ) [Fact p.Prime]

/-- The p-divisible group `𝔾̂_m(p) = μ_{p^∞}` of the multiplicative formal group law over `𝔽_p`
(height `1`): `B_t = 𝔽_p[[X]]/([p^t](X))`, coordinates adding by `a + b + ab`. -/
def gmAssociated : (gm (ZMod p)).AssociatedPDivisibleGroup p 1 where
  toPDivisibleGroup := muPInfty p
  algEquiv t := AlgEquiv.refl
  add_coord t A k x y _ := by
    intro c hxy i
    have hc : ∀ z, c z 0 = coordOf z := fun z => evalQ_xB p t (coordOf_pow p z)
    fin_cases i
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h1 := (hxy 0).1
      rw [pow_zero] at h1
      have : Subsingleton A := subsingleton_of_zero_eq_one h1.symm
      exact Subsingleton.elim _ _
    · change c (x + y) 0 = MvPolynomial.aeval _ (trunc' (ZMod p) _
        ((gmPoly (ZMod p) : MvPolynomial (Fin 2 × Fin 1) (ZMod p)) :
          MvPowerSeries (Fin 2 × Fin 1) (ZMod p)))
      rw [trunc'_gmPoly p hk]
      simp only [gmPoly, map_add, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, hc]
      have h2 : coordOf (x + y) = (coordOf x + 1) * (coordOf y + 1) - 1 := by
        unfold coordOf
        rw [sub_add_cancel, sub_add_cancel]
        rfl
      rw [h2]
      ring
  coord_torsionInclusion t A z j := by
    fin_cases j
    change evalQ p (t + 1) (coordOf_pow p _) (xB p (t + 1)) = evalQ p t (coordOf_pow p z) (xB p t)
    rw [evalQ_xB, evalQ_xB]
    change ((Additive.toMul (z (ZMod.castHom (pow_dvd_pow p t.le_succ) (ZMod (p ^ t)) 1)) :
      muSub p A) : Aˣ) - 1 = coordOf z
    rw [map_one]
    rfl

/-- `𝔾̂_m(2) = μ_{2^∞}` over `𝔽_2`: the p-divisible group of the height-`1` multiplicative formal
group law (Hazewinkel, §B.2.1), `B_t = 𝔽_2[[X]]/(X^{2^t})`. -/
def gmAssociatedTwo : (gm (ZMod 2)).AssociatedPDivisibleGroup 2 1 := gmAssociated 2

/-- `𝔾̂_m(p)` over `𝔽_p` has height exactly `1`: an associated p-divisible group of height `h`
exists iff `h = 1` (`B_1 = 𝔽_p[[X]]/(X^p)` has rank `p`). -/
theorem nonempty_gm_associatedPDivisibleGroup_iff (h : ℕ) :
    Nonempty ((gm (ZMod p)).AssociatedPDivisibleGroup p h) ↔ h = 1 := by
  refine ⟨fun ⟨G⟩ => ?_, fun h1 => by subst h1; exact ⟨gmAssociated p⟩⟩
  have hr := G.rankAtStalk_eq 1
  rw [Module.rankAtStalk_eq_of_equiv (G.algEquiv 1).toLinearEquiv,
    Module.rankAtStalk_eq_finrank_of_free] at hr
  have := congrFun hr ⟨⊥, Ideal.isPrime_bot⟩
  change Module.finrank (ZMod p) (B p 1) = p ^ (h * 1) at this
  rw [finrank_B, mul_one] at this
  exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le this).symm

end MvFormalGroup.Sanity
