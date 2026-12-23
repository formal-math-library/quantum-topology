import Canon.AlgebraicGeometry.Spectral.FiniteFlat
import Canon.AlgebraicTopology.Quasicategory.CommMon.Sanity
import Canon.Lemmas.ComplementaryLemmas.FiniteFlat.Converse
import Canon.Lemmas.ComplementaryLemmas.FiniteFlat.GroupSchemes
import Canon.Lemmas.ComplementaryLemmas.HomotopyProduct.Basic
import Canon.Lemmas.InfinityCat.LocalizationBridgeConverse
import Mathlib.RingTheory.Flat.TorsionFree

namespace AlgebraicGeometry.Spectral.FiniteFlatSanity

universe u

open CategoryTheory Limits MonoidalClosed Simplicial TensorProduct EInfinityRingSpace SSet
  CommMonSanity ComplementaryLemmas.EilenbergMacLane ComplementaryLemmas.FiniteFlat
open Opposite (op)
open scoped Topology Topology.Homotopy

noncomputable section

/-- Over a discrete `E∞`-ring (`πₙ₊₁A = 0`), the homotopy data are finite flat iff `π₀M`
is a finitely generated projective `π₀A`-module and `πₖM = 0` for every `k ≠ 0`. -/
theorem isFiniteFlatGraded_iff_of_subsingleton {R : Type*} [CommRing R] {A : ℕ → Type*}
    {M : ℤ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)] [∀ k, AddCommGroup (M k)]
    [∀ k, Module R (M k)] [∀ n, Subsingleton (A n)]
    (μ : ∀ n : ℕ, M 0 ⊗[R] A n →ₗ[R] M ((n : ℤ) + 1)) :
    Module.IsFiniteFlatGraded (A := A) (M := M) μ ↔
      Module.Projective R (M 0) ∧ Module.Finite R (M 0) ∧ ∀ k, k ≠ 0 → Subsingleton (M k) := by
  have hbij (n : ℕ) : Function.Bijective (μ n) ↔ Subsingleton (M ((n : ℤ) + 1)) :=
    ⟨fun h => ⟨fun x y => by
        obtain ⟨a, rfl⟩ := h.2 x
        obtain ⟨b, rfl⟩ := h.2 y
        rw [Subsingleton.elim a b]⟩,
      fun _ => ⟨Function.injective_of_subsingleton _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩⟩
  constructor
  · rintro ⟨hp, hf, hneg, hμ⟩
    refine ⟨hp, hf, fun k hk => ?_⟩
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [Nat.cast_succ]
      exact (hbij m).1 (hμ m)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [Nat.cast_succ]
      exact hneg m
  · rintro ⟨hp, hf, h⟩
    exact ⟨hp, hf, fun n => h _ (by omega), fun n => (hbij n).2 (h _ (by omega))⟩

/-- Non-instance: if `π₀M` has torsion over a domain `π₀A` (e.g. `π₀M = ℤ/2` over `ℤ`: finitely
generated but not projective), the homotopy data are not finite flat. -/
theorem not_isFiniteFlatGraded_of_torsion {R : Type*} [CommRing R] [IsDomain R] {A : ℕ → Type*}
    {M : ℤ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)] [∀ k, AddCommGroup (M k)]
    [∀ k, Module R (M k)] (μ : ∀ n : ℕ, M 0 ⊗[R] A n →ₗ[R] M ((n : ℤ) + 1)) {r : R} (hr : r ≠ 0)
    {x : M 0} (hx : x ≠ 0) (hrx : r • x = 0) : ¬ Module.IsFiniteFlatGraded (A := A) (M := M) μ := by
  rintro ⟨hp, -, -, -⟩
  have h : IsSMulRegular (M 0) r :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hr)
  exact hx (h (show r • x = r • (0 : M 0) by rw [hrx, smul_zero]))

variable {P : Operad.EInfinityPair.{u}}

/-! ### Modules -/

/-- Over an ordinary ring `k` the module of a `k`-module `M` is finite flat exactly when `M` is
finitely generated and projective. -/
theorem isFiniteFlat_iff (k M : Type u) [CommRing k] [AddCommGroup M] [Module k M] :
    (eilenbergMacLane P k M).IsFiniteFlat ↔ Module.Finite k M ∧ Module.Projective k M :=
  isFiniteFlat_eilenbergMacLane_iff

/-- Its rank is the rank of `M`. -/
theorem isFiniteFlatOfRank_iff (k M : Type u) [CommRing k] [AddCommGroup M] [Module k M] (d : ℕ) :
    (eilenbergMacLane P k M).IsFiniteFlatOfRank d ↔ Module.Finite k M ∧ Module.Projective k M ∧
      ∀ p, Module.rankAtStalk (R := k) M p = d :=
  isFiniteFlatOfRank_eilenbergMacLane_iff

/-- The module of a free module of rank `d` is finite flat of rank `d`, and of no other rank. -/
theorem isFiniteFlatOfRank_pi_iff (k : Type u) [CommRing k] [Nontrivial k] (d e : ℕ) :
    (eilenbergMacLane P k (Fin d → k)).IsFiniteFlatOfRank e ↔ d = e := by
  have h (p : PrimeSpectrum k) : Module.rankAtStalk (R := k) (Fin d → k) p = d := by
    rw [Module.rankAtStalk_eq_finrank_of_free]
    exact Module.finrank_fin_fun k
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum k) := inferInstance
  exact (isFiniteFlatOfRank_iff k _ e).trans ⟨fun H => (h p).symm.trans (H.2.2 p),
    fun H => ⟨inferInstance, inferInstance, fun q => (h q).trans H⟩⟩

/-- The module of `ℤ / 2` over `ℤ` is not finite flat. -/
theorem not_isFiniteFlat_zmod (Q : Operad.EInfinityPair.{0}) :
    ¬ (eilenbergMacLane Q ℤ (ZMod 2)).IsFiniteFlat := fun h => by
  have := ((isFiniteFlat_iff ℤ (ZMod 2)).1 h).2
  have h2 : IsSMulRegular (ZMod 2) (2 : ℤ) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero two_ne_zero)
  exact one_ne_zero (h2 (show (2 : ℤ) • (1 : ZMod 2) = (2 : ℤ) • (0 : ZMod 2) from by decide))

/-- The comparison map of a finite flat structure is the product of loops: no other linear map
`π₀M ⊗ πₙ₊₁A → πₙ₊₁M` is one, not even an isomorphism. -/
theorem comparison_unique {A : EInfinityRingSpace P} {M : A.RingSpaceHomotopyModule}
    (s : M.FiniteFlatStructure) (n : ℕ)
    (μ : s.mod 0 ⊗[s.R.ring] (s.homotopy n).mod →ₗ[s.R.ring] s.mod ((n : ℤ) + 1))
    (hμ : ∀ ξ γ ζ, ComplementaryLemmas.IsHomotopyProduct M γ ξ ζ → s.equiv ((n : ℤ) + 1)
      (μ ((s.equiv 0).symm ⟦ξ⟧ ⊗ₜ (s.homotopy n).equiv.symm ⟦γ⟧)) = ⟦ζ⟧) : μ = s.comparison n := by
  refine TensorProduct.ext' fun x y => (s.equiv ((n : ℤ) + 1)).injective ?_
  obtain ⟨x, rfl⟩ := (s.equiv 0).symm.surjective x
  obtain ⟨y, rfl⟩ := (s.homotopy n).equiv.symm.surjective y
  induction x using Quotient.inductionOn with | _ ξ
  induction y using Quotient.inductionOn with | _ γ
  obtain ⟨ζ, h⟩ := ComplementaryLemmas.exists_isHomotopyProduct M γ ξ
  exact (hμ ξ γ ζ h).trans (s.comparison_tmul n ξ γ ζ h).symm

/-- A finite flat module over an ordinary ring is discrete. -/
theorem isDiscrete_of_isFiniteFlat (k : Type u) [CommRing k]
    (M : (ofCommRing P k).RingSpaceHomotopyModule) (h : M.IsFiniteFlat) : M.IsDiscrete := by
  obtain ⟨s⟩ := h
  have : ∀ n, Subsingleton (s.homotopy n).mod := fun n => (s.homotopy n).equiv.subsingleton
  have hs := (isFiniteFlatGraded_iff_of_subsingleton (A := fun n => (s.homotopy n).mod)
    (M := fun k => s.mod k) s.comparison).1 s.isFiniteFlatGraded
  intro k hk
  have := hs.2.2 k hk
  exact (s.equiv k).symm.subsingleton

/-- A finite flat module is connective. -/
theorem subsingleton_homotopyGroup_neg_of_isFiniteFlat {A : EInfinityRingSpace P}
    (M : A.RingSpaceHomotopyModule) (h : M.IsFiniteFlat) (n : ℕ) :
    Subsingleton (M.homotopyGroup (-((n : ℤ) + 1))) := by
  obtain ⟨s⟩ := h
  have := s.isFiniteFlatGraded.2.2.1 n
  exact (s.equiv _).symm.subsingleton

/-- `Mod^ff_k` contains the modules of the finitely generated projective `k`-modules. -/
theorem exists_finiteFlatModule (k M : Type u) [CommRing k] [AddCommGroup M] [Module k M]
    [Module.Finite k M] [Module.Projective k M] :
    ∃ X : FiniteFlatModule (ofCommRing P k), X.obj = eilenbergMacLane P k M :=
  ⟨⟨_, (isFiniteFlat_iff k M).2 ⟨inferInstance, inferInstance⟩⟩, rfl⟩

/-- Every object of `Mod^ff_k` is discrete. -/
theorem isDiscrete_of_finiteFlatModule (k : Type u) [CommRing k]
    (X : FiniteFlatModule (ofCommRing P k)) : X.obj.IsDiscrete :=
  isDiscrete_of_isFiniteFlat k X.obj X.property

/-! ### Schemes over a commutative ring -/

/-! ### Finite flat group schemes -/

open MonoidalCategory CartesianMonoidalCategory in
/-- For `ψ : hX ⥤ (0 < 1)`, a cone over `D` in `hX` with apex sent to `0` is not a product
cone when some cone over `D` has apex sent to `1` (the technique of
`CommMonSanity.not_isProductCone_bot`: the case `K = 𝟙`, read back through `X^𝟙 ⟶ X`). -/
lemma not_isProductCone_of_functor {X : SSet.{u}} (ψ : hoFunctor.obj X ⥤ Two.{u}) {ι : Type}
    {D : Discrete ι ⥤ hoFunctor.obj X} (c s : Cone D) (hc : ψ.obj c.pt = ULift.up 0)
    (hs : ψ.obj s.pt = ULift.up 1) : ¬ IsProductCone c := by
  intro h
  obtain ⟨hl⟩ := h (𝟙_ SSet)
  let c₀ : X ⟶ (ihom (𝟙_ SSet)).obj X := curry (snd _ _)
  let r : (ihom (𝟙_ SSet.{u})).obj X ⟶ X := (λ_ _).inv ≫ (ihom.ev _).app X
  have hcr : c₀ ≫ r = 𝟙 X := by
    simp only [c₀, r, ← Category.assoc, leftUnitor_inv_naturality]
    rw [Category.assoc, whiskerLeft_curry_ihom_ev_app, ← leftUnitor_hom, Iso.inv_hom_id]
  let F := (hoFunctor.map c₀).toFunctor
  let G := (hoFunctor.map r).toFunctor
  have hFG : F ⋙ G = 𝟭 _ := by
    have e : hoFunctor.map c₀ ≫ hoFunctor.map r = 𝟙 _ := by
      rw [← Functor.map_comp, hcr, CategoryTheory.Functor.map_id]
    exact congrArg Cat.Hom.toFunctor e
  have key (y : hoFunctor.obj X) : ψ.obj (G.obj (F.obj y)) = ψ.obj y :=
    congrArg ψ.obj (Functor.congr_obj hFG y)
  have hle : ψ.obj (G.obj (F.obj s.pt)) ≤ ψ.obj (G.obj (F.obj c.pt)) :=
    leOfHom (ψ.map (G.map (hl.lift (F.mapCone s))))
  rw [key, key, hs, hc] at hle
  exact absurd (ULift.up_le.1 hle) (by decide)

end

end AlgebraicGeometry.Spectral.FiniteFlatSanity
