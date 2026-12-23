/-
The weighted signatures of the four-torus under the group of order nine.
-/
import Canon.Lemmas.CassonGordon.Trefoil.CapCoordinates
import Canon.Lemmas.CassonGordon.Trefoil.FibreShift
import Canon.Lemmas.CassonGordon.Signature.FixedPart
import Canon.Lemmas.CassonGordon.Signature.RelativeWeighted
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.Duality.OrientationPush
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Canon.Lemmas.Manifold.TorusPairSquares

/-!
# The weighted signatures of the four-torus

The group of order nine acts on the four-torus by `deck₄`, so on the cohomology through the turn
of both pairs of coordinates.  In the basis `pairBasis` of degree two, orthogonal for the cup
product, the first four tensors are invariant and the last two are killed by the sum over the
group.  The signature is `0`, and weighted by the reflection in the invariant classes it is `4`.

## Main definitions

* `Manifold.FlatTorus.ratPairClass`: the rational class of an integer tensor.
* `Knot.CassonGordon.Hex.torusChainOrientation`: the orientation of the torus on chains.

## Main results

* `Knot.CassonGordon.Hex.signatureOn_torus`, `Knot.CassonGordon.Hex.signatureOn_torus_reflection`.
-/

open Set Function AlgebraicTopology Module MonoidAlgebra Pointwise
open scoped Manifold ContDiff Matrix
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj matrixMap matrixContinuousMap pairForm pairValue coordPair cubeCycle)

noncomputable section

/-- The cup product on a chain with boundary in `S` descends to relative cohomology. -/
theorem Manifold.IntersectionForm.exists_bilinForm_of_boundary_mem {X : Type} [TopologicalSpace X]
    {S : Set X} {m : ℕ} {z : singularChain X (m + m)}
    (hz : singularChainBoundary X (m + m) z ∈ singularChainsIn X S (m + m - 1)) :
    ∃ P : LinearMap.BilinForm ℝ (relativeCohomology ℝ X ℝ S m),
      ∀ φ ψ : relativeCocycles ℝ X ℝ S m, P (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) m m φ.1 ψ.1) z :=
  ⟨(cupPairing S z).liftQ₂ _ _
      (fun _ hφ => LinearMap.mem_ker.2 (LinearMap.ext fun ψ => cupPairing_eq_zero_left hz hφ ψ))
      (fun _ hφ => LinearMap.mem_ker.2 (LinearMap.ext fun ψ => cupPairing_eq_zero_right hz hφ ψ)),
    fun _ _ => rfl⟩

/-! ### Rational classes of integer tensors -/

namespace Manifold.FlatTorus

/-- The rational cocycle of an integer tensor. -/
def ratPairForm (c : Matrix (Fin 4) (Fin 4) ℤ) : singularCochain (FlatTorus 4) ℚ 2 :=
  ∑ i, ∑ j, (c i j : ℚ) • fun σ => ((singularCochainMap ℤ ℤ (1 + 1) (coordPair i j)
    (cochainCup (LinearMap.mul ℤ ℤ) 1 1 TorusCup.windCochainOne TorusCup.windCochainTwo) σ : ℤ) : ℚ)

theorem ratPairForm_mem_singularCocycles (c : Matrix (Fin 4) (Fin 4) ℤ) :
    ratPairForm c ∈ singularCocyclesB ℚ (FlatTorus 4) ℚ 2 :=
  Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (intCast_mem_singularCocycles ℚ (singularCocycleMap ℤ ℤ (1 + 1) (coordPair i j)
      ⟨_, cochainCup_mem_singularCocycles (LinearMap.mul ℤ ℤ) TorusCup.windCochainOne_mem
        TorusCup.windCochainTwo_mem⟩).2)

/-- With real values the rational cocycle is the real one. -/
theorem realCochain_ratPairForm (c : Matrix (Fin 4) (Fin 4) ℤ) :
    realCochain (ratPairForm c) = pairForm c := by
  funext σ
  simp [realCochain, ratPairForm, pairForm, pairCochain, singularCochainMap_apply]

/-- The rational class of an integer tensor. -/
def ratPairClass (c : Matrix (Fin 4) (Fin 4) ℤ) :
    singularCohomologyB ℚ (FlatTorus 4) ℚ 2 :=
  cocycleClass (ratPairForm_mem_singularCocycles c)

end Manifold.FlatTorus

namespace Knot.CassonGordon.Hex

instance : MulAction (Multiplicative Deck) (FlatTorus 4) where
  smul g q := deck₄ g.toAdd q
  one_smul q := deck₄_zero q
  mul_smul g h q := (deck₄_deck₄ g.toAdd h.toAdd q).symm

theorem smul_torus (g : Multiplicative Deck) (q : FlatTorus 4) : g • q = deck₄ g.toAdd q := rfl

instance : ContinuousConstSMul (Multiplicative Deck) (FlatTorus 4) :=
  ⟨fun g => (contMDiff_deck₄ g.toAdd).continuous⟩

/-- The standard orientation of the four-torus on chains. -/
def torusChainOrientation (z : singularChain (FlatTorus 4) 4) (x : FlatTorus 4) : Prop :=
  Manifold.IsLocalCycleAt (Manifold.FlatTorus.orientation 4) z x

theorem isOrientation_torusChainOrientation : IsOrientation torusChainOrientation :=
  Manifold.isOrientation_isLocalCycleAt (Manifold.FlatTorus.orientation 4) (by simp) (by norm_num)
    fun x => BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := x)

theorem mapsOrientation_smul_torus (g : Multiplicative Deck) :
    MapsOrientation ((Homeomorph.smul g : FlatTorus 4 ≃ₜ FlatTorus 4) :
      C(FlatTorus 4, FlatTorus 4)) torusChainOrientation torusChainOrientation :=
  fun z p hz => Manifold.IsLocalCycleAt.push (by simp) _
    (BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := p))
    (BoundarylessManifold.isInteriorPoint (I := 𝓡 4))
    ((contMDiff_deck₄ g.toAdd).mdifferentiable (by simp) p) (preservesAt_deck₄ g.toAdd p)
    (fun _ h => (Homeomorph.smul g).injective h) hz

/-- The cube is a fundamental chain of the whole torus. -/
theorem isOrientedFundamentalChain_cubeCycle :
    IsOrientedFundamentalChain torusChainOrientation univ (cubeCycle 4) := by
  refine ⟨?_, fun x _ => (Manifold.FlatTorus.isFundamentalCycle_cubeCycle 3).2.2 x
    (BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := x))⟩
  rw [Manifold.FlatTorus.singularChainBoundary_cubeCycle 3]
  exact Submodule.zero_mem _

/-- The form on two cocycles is the value on the cube. -/
theorem selfPairing_torus_cast {φ ψ : singularCochain (FlatTorus 4) ℚ 2}
    (hφ : φ ∈ singularCocyclesB ℚ (FlatTorus 4) ℚ 2)
    (hψ : ψ ∈ singularCocyclesB ℚ (FlatTorus 4) ℚ 2) :
    ((Oriented.selfPairing isOrientation_torusChainOrientation (k := 2) rfl
        (cocycleClass hφ) (cocycleClass hψ) : ℚ) : ℝ) =
      Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.mul ℝ ℝ) 2 2 (realCochain φ) (realCochain ψ)) (cubeCycle 4) := by
  rw [Oriented.selfPairing_mk_eq _ _ hφ hψ isCompact_univ
    (by rw [compl_univ]; exact fun σ hσ => (hσ (stdSimplex.vertex 0)).elim)
    isOrientedFundamentalChain_cubeCycle, cochainCup_realCochain, realCochain,
    linearCombination_comp_addMonoidHom, ← cochainCup_eq_cochainCupAux]
  rfl

/-- **The form on a class and the pull back of another along a matrix.** -/
theorem selfPairing_ratPairClass_map (M c e : Matrix (Fin 4) (Fin 4) ℤ) :
    Oriented.selfPairing isOrientation_torusChainOrientation (k := 2) rfl
        (Manifold.FlatTorus.ratPairClass c) (singularCohomologyB.map ℚ ℚ 2 (matrixContinuousMap M)
          (Manifold.FlatTorus.ratPairClass e)) = (pairValue c (Mᵀ * e * M) : ℚ) := by
  refine Rat.cast_injective (α := ℝ) ?_
  rw [Manifold.FlatTorus.ratPairClass, Manifold.FlatTorus.ratPairClass, cocycleClass, cocycleClass,
    singularCohomologyB.map_mk]
  refine (selfPairing_torus_cast (Manifold.FlatTorus.ratPairForm_mem_singularCocycles c)
    (singularCocycleMap ℚ ℚ 2 (matrixContinuousMap M)
      ⟨_, Manifold.FlatTorus.ratPairForm_mem_singularCocycles e⟩).2).trans ?_
  rw [Rat.cast_intCast, ← Manifold.FlatTorus.linearCombination_cup_pairForm_map,
    ← Manifold.FlatTorus.realCochain_ratPairForm, ← Manifold.FlatTorus.realCochain_ratPairForm]
  rfl

theorem selfPairing_ratPairClass (c e : Matrix (Fin 4) (Fin 4) ℤ) :
    Oriented.selfPairing isOrientation_torusChainOrientation (k := 2) rfl
        (Manifold.FlatTorus.ratPairClass c) (Manifold.FlatTorus.ratPairClass e) =
      (pairValue c e : ℚ) := by
  have h := selfPairing_ratPairClass_map 1 c e
  rwa [show matrixContinuousMap (1 : Matrix (Fin 4) (Fin 4) ℤ) = ContinuousMap.id _ from
    ContinuousMap.ext Manifold.FlatTorus.matrixMap_one, singularCohomologyB.map_id,
    Matrix.transpose_one, one_mul, mul_one] at h

theorem iterate_matrixMap_turnPair (k : ℕ) (p : FlatTorus 4) :
    (matrixMap turnPair.1)^[k] p = matrixMap (turnPair.1 ^ k) p := by
  induction k with
  | zero => rw [pow_zero, Manifold.FlatTorus.matrixMap_one]; rfl
  | succ k ih => rw [iterate_succ_apply', ih, ← Manifold.FlatTorus.matrixMap_mul, ← pow_succ']

/-- **The group acts on cohomology through the turn.** -/
theorem cohomologyRep_torus (g : Multiplicative Deck)
    (x : singularCohomologyB ℚ (FlatTorus 4) ℚ 2) :
    cohomologyRep (Multiplicative Deck) (FlatTorus 4) 2 g x = singularCohomologyB.map ℚ ℚ 2
      (matrixContinuousMap (turnPair.1 ^ (-g.toAdd).2.val)) x := by
  obtain ⟨v, hv⟩ := Manifold.FlatTorus.proj_surjective
    (join₄ ((-g.toAdd).1.val • cusp) 0)
  set A := matrixContinuousMap (turnPair.1 ^ (-g.toAdd).2.val)
  have h : A.Homotopic ((Homeomorph.smul g⁻¹ : FlatTorus 4 ≃ₜ FlatTorus 4) :
      C(FlatTorus 4, FlatTorus 4)) := by
    refine ⟨{ toContinuousMap := (segmentShift v).comp ((ContinuousMap.id _).prodMap A)
              map_zero_left := fun p => segmentShift_zero v (A p)
              map_one_left := fun p => ?_ }⟩
    show segmentShift v (1, A p) = deck₄ (-g.toAdd) p
    rw [segmentShift_one, deck₄_eq, comp_apply, iterate_matrixMap_turnPair, hv]
    rfl
  exact (congrArg (fun f => f x) (singularCohomologyB.map_eq_of_homotopic ℚ ℚ 2 h)).symm

/-- The sum of a function of the turn over the group. -/
theorem sum_deck_neg_snd {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    ∑ g : Multiplicative Deck, f (-g.toAdd).2.val = 3 • (f 0 + (f 1 + f 2)) := by
  rw [show ∑ g : Multiplicative Deck, f (-g.toAdd).2.val = ∑ d : Deck, f d.2.val from
    Fintype.sum_equiv (Multiplicative.toAdd.trans (Equiv.neg Deck)) _ _ fun _ => rfl,
    Fintype.sum_prod_type]
  have h3 : ∀ F : ZMod 3 → R, ∑ y, F y = F 0 + F 1 + F 2 := Fin.sum_univ_three
  simp only
  rw [Finset.sum_const, h3, ← add_assoc]
  rfl

/-! ### The basis -/

/-- Six tensors, orthogonal for the cup product on the cube. -/
def pairBasis : Fin 6 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![!![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0],
    !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1; 0, 0, 0, 0],
    !![0, 0, 0, -1; 0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0],
    !![0, 0, 2, -1; 0, 0, -1, 2; 0, 0, 0, 0; 0, 0, 0, 0],
    !![0, 0, 2, -1; 0, 0, -1, -1; 0, 0, 0, 0; 0, 0, 0, 0],
    !![0, 0, 0, 1; 0, 0, 1, -1; 0, 0, 0, 0; 0, 0, 0, 0]]

theorem pairValue_pairBasis : ∀ i j, pairValue (pairBasis i) (pairBasis j) =
    if i = j then ![2, -2, -2, -6, 6, 2] i else 0 := by
  decide +kernel

/-- The first four tensors are invariant, and the turns of the last two add up to zero. -/
theorem sum_pairValue_turn_pairBasis : ∀ i j,
    pairValue (pairBasis i) ((turnPair.1 ^ 0)ᵀ * pairBasis j * turnPair.1 ^ 0) +
      (pairValue (pairBasis i) ((turnPair.1 ^ 1)ᵀ * pairBasis j * turnPair.1 ^ 1) +
        pairValue (pairBasis i) ((turnPair.1 ^ 2)ᵀ * pairBasis j * turnPair.1 ^ 2)) =
      if i = j then ![6, -6, -6, -18, 0, 0] i else 0 := by
  decide +kernel

/-- The classes of the six tensors span. -/
theorem exists_sum_ratPairClass (x : singularCohomologyB ℚ (FlatTorus 4) ℚ 2) :
    ∃ a : Fin 6 → ℚ, ∑ i, a i • Manifold.FlatTorus.ratPairClass (pairBasis i) = x := by
  classical
  set hO := isOrientation_torusChainOrientation
  set B := Oriented.selfPairing hO (k := 2) rfl
  have hB : B.IsSymm := Oriented.selfPairing_isSymm hO rfl even_two
  set d : Fin 6 → ℤ := ![2, -2, -2, -6, 6, 2]
  have hd : ∀ i, d i ≠ 0 := by decide
  have he : ∀ i j, B (Manifold.FlatTorus.ratPairClass (pairBasis i))
      (Manifold.FlatTorus.ratPairClass (pairBasis j)) = if i = j then (d i : ℚ) else 0 := by
    intro i j
    rw [selfPairing_ratPairClass, pairValue_pairBasis]
    split_ifs <;> simp [d]
  let a : Fin 6 → ℚ := fun i => B (Manifold.FlatTorus.ratPairClass (pairBasis i)) x / d i
  refine ⟨a, (sub_eq_zero.1 ?_).symm⟩
  set u := x - ∑ i, a i • Manifold.FlatTorus.ratPairClass (pairBasis i)
  have hu : ∀ i, B (Manifold.FlatTorus.ratPairClass (pairBasis i)) u = 0 := fun i => by
    simp [u, map_sum, he, a, Int.cast_ne_zero.2 (hd i)]
  clear_value u
  obtain ⟨φ, hφ, rfl⟩ := exists_cocycleClass_eq u
  refine Oriented.eq_zero_of_selfPairing hO (by norm_num) rfl fun y => ?_
  obtain ⟨ψ, hψ, rfl⟩ := exists_cocycleClass_eq y
  -- the real form
  have hz : singularChainBoundary (FlatTorus 4) (2 + 2) (cubeCycle 4) ∈
      singularChainsIn (FlatTorus 4) (∅ : Set (FlatTorus 4)) (2 + 2 - 1) := by
    rw [Manifold.FlatTorus.singularChainBoundary_cubeCycle 3]
    exact Submodule.zero_mem _
  obtain ⟨P, hPv⟩ := Manifold.IntersectionForm.exists_bilinForm_of_boundary_mem (m := 2) hz
  have hrel : ∀ {χ : singularCochain (FlatTorus 4) ℚ 2},
      χ ∈ singularCocyclesB ℚ (FlatTorus 4) ℚ 2 →
      realCochain χ ∈ relativeCocycles ℝ (FlatTorus 4) ℝ ∅ 2 := fun {χ} hχ => by
    refine ⟨mem_relativeCochains_iff_forall.2 fun _ h => (h stdSimplex.barycenter).elim,
      mem_singularCocycles_iff.2 ?_⟩
    rw [realCochain, singularCoboundary_comp_addMonoidHom_ringChange ℚ ℝ,
      mem_singularCocycles_iff.1 hχ]
    funext τ
    simp
  let R : ∀ {χ : singularCochain (FlatTorus 4) ℚ 2}, χ ∈ singularCocyclesB ℚ (FlatTorus 4) ℚ 2 →
      relativeCohomology ℝ (FlatTorus 4) ℝ ∅ 2 := fun {χ} h =>
    Submodule.Quotient.mk ⟨_, hrel h⟩
  have hP : ∀ {χ θ : singularCochain (FlatTorus 4) ℚ 2}
      (hχ : χ ∈ singularCocyclesB ℚ (FlatTorus 4) ℚ 2)
      (hθ : θ ∈ singularCocyclesB ℚ (FlatTorus 4) ℚ 2),
      P (R hχ) (R hθ) = (B (cocycleClass hχ) (cocycleClass hθ) : ℝ) := fun hχ hθ =>
    (hPv _ _).trans (selfPairing_torus_cast hχ hθ).symm
  let r : Fin 6 → relativeCohomology ℝ (FlatTorus 4) ℝ ∅ 2 := fun i =>
    R (Manifold.FlatTorus.ratPairForm_mem_singularCocycles (pairBasis i))
  have hr : ∀ i j, P (r i) (r j) = if i = j then (d i : ℝ) else 0 := fun i j => by
    rw [hP (Manifold.FlatTorus.ratPairForm_mem_singularCocycles (pairBasis i))
      (Manifold.FlatTorus.ratPairForm_mem_singularCocycles (pairBasis j))]
    have h := he i j
    rw [Manifold.FlatTorus.ratPairClass, Manifold.FlatTorus.ratPairClass] at h
    rw [h]
    split_ifs <;> simp
  have hli : LinearIndependent ℝ r := by
    refine Fintype.linearIndependent_iff.2 fun b hb i => ?_
    have h := congrArg (P (r i)) hb
    simpa [map_sum, hr, hd i] using h
  obtain ⟨hfin, hle⟩ :=
    Manifold.FlatTorus.finiteDimensional_relativeCohomology_two_and_finrank_le
  have hspan := hli.span_eq_top_of_card_eq_finrank'
    (le_antisymm hli.fintype_card_le_finrank (by simpa using hle))
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (hspan ▸ Submodule.mem_top : R hψ ∈ Submodule.span ℝ (range r))
  refine Rat.cast_injective (α := ℝ) ?_
  rw [← hP hφ hψ, ← hb, map_sum, Rat.cast_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, hP hφ (Manifold.FlatTorus.ratPairForm_mem_singularCocycles (pairBasis i)),
    hB.eq]
  have h := hu i
  rw [Manifold.FlatTorus.ratPairClass] at h
  rw [h, Rat.cast_zero, smul_zero]

/-- A symmetric form for which the six classes are orthogonal has the sum of their signs as
signature. -/
theorem signatureOn_torus_eq_sum
    (B : LinearMap.BilinForm ℚ (singularCohomologyB ℚ (FlatTorus 4) ℚ 2)) (hB : B.IsSymm)
    (v : Fin 6 → ℤ) (h : ∀ i j, B (Manifold.FlatTorus.ratPairClass (pairBasis i))
      (Manifold.FlatTorus.ratPairClass (pairBasis j)) = if i = j then (v i : ℚ) else 0) :
    B.signatureOn ⊤ = ∑ i, ((SignType.sign (v i) : SignType) : ℤ) := by
  have : FiniteDimensional ℚ (singularCohomologyB ℚ (FlatTorus 4) ℚ 2) :=
    Oriented.finiteDimensional_middle isOrientation_torusChainOrientation (by norm_num) (k := 2) rfl
  let e : Fin 6 → (⊤ : Submodule ℚ (singularCohomologyB ℚ (FlatTorus 4) ℚ 2)) := fun i =>
    ⟨Manifold.FlatTorus.ratPairClass (pairBasis i), Submodule.mem_top⟩
  rw [LinearMap.BilinForm.signatureOn_eq_sum_sign B hB e
    (fun i j hij => (h i j).trans (if_neg hij)) fun x => by
      obtain ⟨a, ha⟩ := exists_sum_ratPairClass x
      exact ⟨a, Subtype.ext (by simpa [e] using ha)⟩]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [e]
  rw [h, if_pos rfl]
  rcases lt_trichotomy (v i) 0 with hv | hv | hv
  · rw [sign_neg hv, sign_neg (Int.cast_lt_zero.2 hv)]
  · simp [hv]
  · rw [sign_pos hv, sign_pos (Int.cast_pos.2 hv)]

/-- **The signature of the torus is zero.** -/
theorem signatureOn_torus :
    (Oriented.selfPairing isOrientation_torusChainOrientation (k := 2) rfl).signatureOn ⊤ = 0 := by
  rw [signatureOn_torus_eq_sum _ (Oriented.selfPairing_isSymm _ rfl even_two)
    ![2, -2, -2, -6, 6, 2] fun i j => by
      rw [selfPairing_ratPairClass, pairValue_pairBasis]; split_ifs <;> simp]
  decide

/-- **The signature weighted by the reflection in the invariant classes is four.** -/
theorem signatureOn_torus_reflection [Fintype (⊤ : Subgroup (Multiplicative Deck))] :
    ((Oriented.selfPairing isOrientation_torusChainOrientation (k := 2) rfl).weighted
        (cohomologyRep (Multiplicative Deck) (FlatTorus 4) 2)
        (subgroupReflection (⊤ : Subgroup (Multiplicative Deck)))).signatureOn ⊤ = 4 := by
  set hO := isOrientation_torusChainOrientation
  set ρ := cohomologyRep (Multiplicative Deck) (FlatTorus 4) 2
  set B := Oriented.selfPairing hO (k := 2) rfl
  have havg : subgroupAverage (⊤ : Subgroup (Multiplicative Deck)) =
      (9 : ℚ)⁻¹ • ∑ g : Multiplicative Deck, MonoidAlgebra.single g 1 := by
    rw [subgroupAverage, show Nat.card (⊤ : Subgroup (Multiplicative Deck)) = 9 by
      rw [Subgroup.card_top, Nat.card_eq_fintype_card]; rfl]
    exact congrArg _ (Fintype.sum_equiv Subgroup.topEquiv.toEquiv _ _ fun h => rfl)
  rw [signatureOn_torus_eq_sum _ (LinearMap.BilinForm.weighted_isSymm
    (Oriented.selfPairing_isSymm hO rfl even_two)
    (Oriented.selfPairing_cohomologyRep hO mapsOrientation_smul_torus rfl)
    (mapDomain_inv_subgroupReflection ⊤)) ![-2, 2, 2, 6, 6, 2] fun i j => ?_]
  · decide
  have hsum : ∑ g : Multiplicative Deck, B (Manifold.FlatTorus.ratPairClass (pairBasis i))
      (ρ g (Manifold.FlatTorus.ratPairClass (pairBasis j))) =
      3 * (if i = j then (![6, -6, -6, -18, 0, 0] i : ℤ) else 0 : ℤ) := by
    simp only [ρ, cohomologyRep_torus, B, selfPairing_ratPairClass_map]
    rw [sum_deck_neg_snd fun k =>
      (pairValue (pairBasis i) ((turnPair.1 ^ k)ᵀ * pairBasis j * turnPair.1 ^ k) : ℚ),
      nsmul_eq_mul, ← sum_pairValue_turn_pairBasis i j]
    push_cast
    ring
  rw [LinearMap.BilinForm.weighted_apply, subgroupReflection, map_sub, map_one, map_smul, havg,
    map_smul, map_sum, LinearMap.sub_apply, Module.End.one_apply, map_sub,
    selfPairing_ratPairClass, pairValue_pairBasis]
  simp only [Representation.asAlgebraHom_single_one, LinearMap.smul_apply, LinearMap.sum_apply,
    map_smul, map_sum, smul_eq_mul]
  split_ifs with hij
  · subst hij
    rw [if_pos rfl] at hsum
    simp only [B, ρ] at hsum
    rw [hsum]
    fin_cases i <;> norm_num
  · rw [if_neg hij] at hsum
    simp only [B, ρ] at hsum
    rw [hsum]
    simp

end Knot.CassonGordon.Hex

end
