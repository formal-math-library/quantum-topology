/-
Finite generation of twisted relative cohomology and existence of twisted intersection matrices.
-/
import Canon.Lemmas.CassonGordon.Twisted.CycleFinite
import Canon.Lemmas.CassonGordon.Twisted.DualFinite
import Canon.Lemmas.RelativeCohomology.Basic.Basic
import Canon.Lemmas.Tame.Laurent
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Finite generation of twisted relative cohomology

Let `X` be compact, Hausdorff and modelled on convex sets and `S` a subset of the same kind.  The
twisted cohomology of `X` and of `S` is finitely generated, as that of a complex of free modules
with finitely generated homology, and extension by zero gives the same for `(X, S)`.  A maximal
independent family of relative classes gives a twisted intersection matrix.

## Main definitions

* `Knot.CassonGordon.relativeTwistedCocycles`, `Knot.CassonGordon.relativeTwistedCoboundaries`.

## Main results

* `Knot.CassonGordon.exists_fg_relativeTwistedCocycles`: finite generation.
* `Knot.CassonGordon.exists_isTwistedIntersectionMatrix`: a twisted intersection matrix exists.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex
open scoped LaurentPolynomial

noncomputable section

namespace Knot.CassonGordon

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]

/-- Restriction of cochains to a subspace, linear over the coefficients. -/
def restrictCochain (S : Set X) (n : ℕ) : singularCochain X R n →ₗ[R] singularCochain S R n :=
  LinearMap.funLeft R R (singularSimplexMap n (subsetInclusion S))

/-- The cocycles of the twisted cochains that vanish on `S`. -/
def relativeTwistedCocycles (u : singularCochain X R 1) (S : Set X) (n : ℕ) :
    Submodule R (singularCochain X R n) :=
  LinearMap.ker (restrictCochain S n) ⊓ LinearMap.ker (twistedDifferential u n)

/-- The twisted coboundaries of the cochains that vanish on `S`. -/
def relativeTwistedCoboundaries (u : singularCochain X R 1) (S : Set X) (n : ℕ) :
    Submodule R (singularCochain X R (n + 1)) :=
  (LinearMap.ker (restrictCochain S n)).map (twistedDifferential u n)

/-- A cochain vanishes on `S` exactly when its restriction is zero. -/
theorem restrictCochain_eq_zero_iff {S : Set X} {n : ℕ} {φ : singularCochain X R n} :
    restrictCochain S n φ = 0 ↔ φ ∈ relativeCochains ℤ X R S n := by
  rw [mem_relativeCochains_iff_forall]
  exact funext_iff.trans (isVanishingOn_iff_comp_singularSimplexMap φ).symm

/-- The differential commutes with restriction. -/
theorem restrictCochain_twistedDifferential (u : singularCochain X R 1) (S : Set X) (n : ℕ)
    (φ : singularCochain X R n) :
    restrictCochain S (n + 1) (twistedDifferential u n φ) =
      twistedDifferential (fun e => u (singularSimplexMap 1 (subsetInclusion S) e)) n
        (restrictCochain S n φ) :=
  (twistedDifferential_comp (subsetInclusion S) u n φ).symm

/-- The multipliers of the restricted cocycle are the restricted multipliers. -/
theorem multiplier_comp {m : ℕ} (a : singularCochain X (ZMod m × ℤ) 1) (S : Set X) :
    multiplier (fun e => a (singularSimplexMap 1 (subsetInclusion S) e)) =
      fun e => multiplier a (singularSimplexMap 1 (subsetInclusion S) e) :=
  rfl

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}
  {a : singularCochain X (ZMod m × ℤ) 1}
  (hX : ∀ x : X, ∃ (C : Set F), Convex ℝ C ∧ ∃ Φ : OpenPartialHomeomorph X C, x ∈ Φ.source)
  (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1)
include hX ha

/-- The twisted differential squares to zero. -/
theorem twistedDifferential_twistedDifferential (n : ℕ) (φ : singularCochain X ℂ[T;T⁻¹] n) :
    twistedDifferential (multiplier a) (n + 1) (twistedDifferential (multiplier a) n φ) = 0 := by
  funext σ
  have h := linearCombination_twistedDifferential (multiplier a) (n + 1)
    (twistedDifferential (multiplier a) n φ) (Finsupp.single σ 1)
  rw [Finsupp.linearCombination_single, one_smul, linearCombination_twistedDifferential] at h
  rw [h, Pi.zero_apply]
  exact (congrArg _ (twistedBoundary_twistedBoundary hX ha (n + 1) (Finsupp.single σ 1))).trans
    (map_zero _)

/-- **The twisted cohomology of a compact space modelled on convex sets is finitely generated.** -/
theorem exists_fg_twisted_cocycles [NeZero m] [T2Space X] [CompactSpace X] (n : ℕ) :
    ∃ G : Submodule ℂ[T;T⁻¹] (singularCochain X ℂ[T;T⁻¹] (n + 1)), G.FG ∧
      LinearMap.ker (twistedDifferential (multiplier a) (n + 1)) ≤
        G ⊔ LinearMap.range (twistedDifferential (multiplier a) n) := by
  have := Skein.isPrincipalIdealRing_laurentPolynomial ℂ
  obtain ⟨G₁, hG₁, -, h₁⟩ := exists_fg_twisted_cycles hX ha (n + 1)
  obtain ⟨G₀, hG₀, hG₀d, h₀⟩ := exists_fg_twisted_cycles hX ha n
  obtain ⟨G, hG, -, hGle⟩ := LinearMap.exists_fg_ker_dualMap_le
    (twistedBoundary (multiplier a) (n + 1 + 1)) (twistedBoundary (multiplier a) (n + 1))
    (twistedBoundary (multiplier a) n)
    (LinearMap.ext fun c => twistedBoundary_twistedBoundary hX ha n c) hG₁ h₁ hG₀ hG₀d h₀
  let e : ∀ k, singularCochain X ℂ[T;T⁻¹] k ≃ₗ[ℂ[T;T⁻¹]]
      Module.Dual ℂ[T;T⁻¹] ((TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌ →₀ ℂ[T;T⁻¹]) := fun k =>
    Finsupp.llift ℂ[T;T⁻¹] ℂ[T;T⁻¹] ℂ[T;T⁻¹] _
  have he : ∀ k φ c, e k φ c = Finsupp.linearCombination ℂ[T;T⁻¹] φ c := fun k φ c => rfl
  refine ⟨G.map (e (n + 1)).symm.toLinearMap, hG.map _, fun φ hφ => ?_⟩
  have h1 : e (n + 1) φ ∈ LinearMap.ker (twistedBoundary (multiplier a) (n + 1 + 1)).dualMap :=
    LinearMap.ext fun c => by
      rw [LinearMap.dualMap_apply, LinearMap.zero_apply]
      exact (linearCombination_twistedDifferential _ _ φ c).symm.trans (by
        rw [show twistedDifferential (multiplier a) (n + 1) φ = 0 from hφ]
        simp)
  obtain ⟨g, hg, y, ⟨ψ, rfl⟩, hsum⟩ := Submodule.mem_sup.1 (hGle h1)
  refine Submodule.mem_sup.2 ⟨(e (n + 1)).symm g, ⟨g, hg, rfl⟩,
    twistedDifferential (multiplier a) n ((e n).symm ψ), ⟨_, rfl⟩, (e (n + 1)).injective ?_⟩
  rw [map_add, LinearEquiv.apply_symm_apply, ← hsum]
  refine congrArg (g + ·) (LinearMap.ext fun c => ?_)
  rw [he, linearCombination_twistedDifferential, LinearMap.dualMap_apply, ← he,
    LinearEquiv.apply_symm_apply]

/-- **The twisted relative cohomology is finitely generated.** -/
theorem exists_fg_relativeTwistedCocycles [NeZero m] [T2Space X] [CompactSpace X] {S : Set X}
    [CompactSpace S]
    (hS : ∀ x : S, ∃ (C : Set F), Convex ℝ C ∧ ∃ Φ : OpenPartialHomeomorph S C, x ∈ Φ.source)
    (n : ℕ) :
    ∃ G : Submodule ℂ[T;T⁻¹] (singularCochain X ℂ[T;T⁻¹] (n + 2)), G.FG ∧
      G ≤ relativeTwistedCocycles (multiplier a) S (n + 2) ∧
      relativeTwistedCocycles (multiplier a) S (n + 2) ≤
        G ⊔ relativeTwistedCoboundaries (multiplier a) S (n + 1) := by
  classical
  have := Skein.isPrincipalIdealRing_laurentPolynomial ℂ
  have haS : (fun e => a (singularSimplexMap 1 (subsetInclusion S) e)) ∈
      singularCocyclesB ℤ S (ZMod m × ℤ) 1 :=
    (singularCocycleMap ℤ (ZMod m × ℤ) 1 (subsetInclusion S) ⟨a, ha⟩).2
  set P := relativeTwistedCocycles (multiplier a) S (n + 2)
  set B := relativeTwistedCoboundaries (multiplier a) S (n + 1)
  obtain ⟨GX, hGX, hX'⟩ := exists_fg_twisted_cocycles hX ha (n + 1)
  obtain ⟨G₁, hG₁, hG₁P, h₁⟩ := Submodule.exists_fg_le_sup_inf hGX
    (show P ≤ GX ⊔ LinearMap.range (twistedDifferential (multiplier a) (n + 1)) from
      fun φ hφ => hX' hφ.2)
  obtain ⟨GS, hGS, hS'⟩ := exists_fg_twisted_cocycles hS haS n
  let ext : singularCochain S ℂ[T;T⁻¹] (n + 1) →ₗ[ℂ[T;T⁻¹]]
      singularCochain X ℂ[T;T⁻¹] (n + 1) :=
    { toFun := extendByZero S
      map_add' := fun χ ψ => funext fun σ => by
        simp only [extendByZero, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c χ => funext fun σ => by
        simp only [extendByZero, Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }
  obtain ⟨G₂, hG₂, hG₂P, h₂⟩ := Submodule.exists_fg_le_sup_inf
    (P := P ⊓ LinearMap.range (twistedDifferential (multiplier a) (n + 1))) (B := B)
    (hGS.map (twistedDifferential (multiplier a) (n + 1) ∘ₗ ext)) (by
      rintro _ ⟨⟨hP, -⟩, η, rfl⟩
      obtain ⟨g, hg, y, ⟨κ, rfl⟩, hsum⟩ := Submodule.mem_sup.1
        (hS' (x := restrictCochain S (n + 1) η) (by
          rw [LinearMap.mem_ker, multiplier_comp, ← restrictCochain_twistedDifferential]
          exact hP))
      let κ' : singularCochain X ℂ[T;T⁻¹] n := extendByZero S κ
      refine Submodule.mem_sup.2 ⟨_, ⟨g, hg, rfl⟩,
        twistedDifferential (multiplier a) (n + 1)
          (η - ext g - twistedDifferential (multiplier a) n κ'), ⟨_, ?_, rfl⟩, ?_⟩
      · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_sub,
          restrictCochain_twistedDifferential,
          show restrictCochain S n κ' = κ from funext (extendByZero_singularSimplexMap κ),
          show restrictCochain S (n + 1) (ext g) = g from
            funext (extendByZero_singularSimplexMap g), ← multiplier_comp, ← hsum]
        abel
      · rw [map_sub, twistedDifferential_twistedDifferential hX ha, sub_zero, map_sub,
          LinearMap.comp_apply, add_sub_cancel])
  refine ⟨G₁ ⊔ G₂, hG₁.sup hG₂, sup_le hG₁P (hG₂P.trans inf_le_left), h₁.trans ?_⟩
  refine sup_le (le_sup_left.trans le_sup_left) (h₂.trans ?_)
  exact sup_le (le_sup_right.trans le_sup_left) (inf_le_right.trans le_sup_right)

/-- **A twisted intersection matrix exists.** -/
theorem exists_isTwistedIntersectionMatrix [NeZero m] [T2Space X] [CompactSpace X] {S : Set X}
    [CompactSpace S]
    (hS : ∀ x : S, ∃ (C : Set F), Convex ℝ C ∧ ∃ Φ : OpenPartialHomeomorph S C, x ∈ Φ.source)
    (z : singularChain X 4) :
    ∃ (k : ℕ) (A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]),
      IsTwistedIntersectionMatrix.IsBasisMatrix S a z A := by
  have := Skein.isPrincipalIdealRing_laurentPolynomial ℂ
  obtain ⟨G, hG, hGP, hle⟩ := exists_fg_relativeTwistedCocycles hX ha hS 0
  set B := relativeTwistedCoboundaries (multiplier a) S 1
  let Q := G.map B.mkQ
  have : Module.Finite ℂ[T;T⁻¹] Q := Module.Finite.iff_fg.2 (hG.map _)
  let Q' := Q ⧸ Submodule.torsion ℂ[T;T⁻¹] Q
  have : Module.Free ℂ[T;T⁻¹] Q' := Module.free_of_finite_type_torsion_free'
  let β := Module.finBasis ℂ[T;T⁻¹] Q'
  have hlift : ∀ i, ∃ g ∈ G, ∃ h : B.mkQ g ∈ Q,
      (Submodule.Quotient.mk (⟨B.mkQ g, h⟩ : Q) : Q') = β i := fun i => by
    obtain ⟨⟨_, g, hg, rfl⟩, hq⟩ := Submodule.Quotient.mk_surjective _ (β i)
    exact ⟨g, hg, _, hq⟩
  choose φ hφ hmem hφβ using hlift
  have hmk : ∀ b : Fin (Module.finrank ℂ[T;T⁻¹] Q') → ℂ[T;T⁻¹],
      (Submodule.Quotient.mk (⟨B.mkQ (∑ i, b i • φ i),
        Submodule.mem_map_of_mem (Submodule.sum_mem _ fun i _ => G.smul_mem _ (hφ i))⟩ : Q) : Q') =
        ∑ i, b i • β i := fun b => by
    simp only [← hφβ]
    refine (congrArg _ (Subtype.ext ?_)).trans (map_sum (Submodule.mkQ _)
      (fun i => b i • (⟨B.mkQ (φ i), hmem i⟩ : Q)) Finset.univ)
    change B.mkQ (∑ i, b i • φ i) = _
    rw [Submodule.coe_sum, map_sum]
    simp
  refine ⟨_, fun i j => IsTwistedIntersectionMatrix.twistedPairing a z (φ i) (φ j),
    Nat.pos_of_neZero m, ha, φ,
    fun i => ⟨restrictCochain_eq_zero_iff.1 (hGP (hφ i)).1,
      (twistedDifferential_monomial a (φ i)).symm.trans (hGP (hφ i)).2⟩,
    fun _ _ => rfl, fun ψ hψ => ?_, fun b hb => ?_⟩
  · obtain ⟨g, hg, y, hy, rfl⟩ := Submodule.mem_sup.1 (hle
      (x := ψ) ⟨restrictCochain_eq_zero_iff.2 hψ.1,
        (twistedDifferential_monomial a ψ).trans hψ.2⟩)
    let q : Q := ⟨B.mkQ g, Submodule.mem_map_of_mem hg⟩
    have h1 := (β.sum_repr (Submodule.Quotient.mk q)).symm.trans (hmk _).symm
    obtain ⟨⟨c, hc⟩, hc'⟩ := (Submodule.mem_torsion_iff _).1 ((Submodule.Quotient.eq _).1 h1)
    set b : Fin (Module.finrank ℂ[T;T⁻¹] Q') → ℂ[T;T⁻¹] :=
      fun i => β.repr (Submodule.Quotient.mk q) i
    refine ⟨c, fun i => c * b i, nonZeroDivisors.ne_zero hc, ?_⟩
    have h2 : c • (g + y - ∑ i, b i • φ i) ∈ B := by
      rw [add_sub_right_comm, smul_add]
      refine B.add_mem ((Submodule.Quotient.mk_eq_zero B).1 ?_) (B.smul_mem _ hy)
      rw [← Submodule.mkQ_apply, map_smul, map_sub]
      exact congrArg Subtype.val hc'
    obtain ⟨η, hη, he⟩ := h2
    refine ⟨η, restrictCochain_eq_zero_iff.1 hη,
      (twistedDifferential_monomial a η).symm.trans (he.trans (funext fun σ => ?_))⟩
    simp [Finset.sum_apply, mul_sub, Finset.mul_sum, mul_assoc]
  · obtain ⟨η, hη, he⟩ := hb
    have h0 : (∑ i, b i • φ i) ∈ B := ⟨η, restrictCochain_eq_zero_iff.2 hη,
      (twistedDifferential_monomial a η).trans (he.trans (funext fun σ => by
        simp [Finset.sum_apply]))⟩
    refine funext fun i => Fintype.linearIndependent_iff.1 β.linearIndependent b ?_ i
    rw [← hmk b]
    exact (congrArg _ (Subtype.ext ((Submodule.Quotient.mk_eq_zero B).2 h0))).trans
      (Submodule.Quotient.mk_zero _)

end Knot.CassonGordon
