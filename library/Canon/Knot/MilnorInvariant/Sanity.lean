/-
Tests for Milnor's μ-invariants.
-/
import Canon.Knot.MilnorInvariant
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.Alexander.Multivariable
import Canon.Lemmas.Kirby.HopfComplement
import Canon.Lemmas.Kirby.HopfTriple
import Canon.Lemmas.Knot.MilnorFirstOrder
import Canon.Lemmas.Knot.MilnorGreatCircle
import Canon.Lemmas.Knot.MilnorSecondOrder
import Canon.Lemmas.Knot.MilnorWordOrder

/-!
# Tests for Milnor's μ-invariants

The first tests hold for every link: a number with one index is the coordinate of the last
component in the abelianised group of the other components, in the basis of the meridians;
there is exactly one such number, whatever the choices, and it is the linking number of the two
components.  Numbers exist for every non-empty sequence of indices, and the numbers with two
different indices in the two orders add up to the product of the two linking numbers.

The next tests are about numbers with two indices of different components, where the order of
the indices and of the letters of the word matters.  Such a number is read from any
homomorphism of the group of the first components to the integral Heisenberg group, which is
nilpotent of class two; when the first two components of a link of three components have a free
group on two meridians, in which the last component is the commutator of these meridians, the
number `μ_{1,2,3}` is `1` and the number `μ_{2,1,3}` is `-1`.  When the first two components
form a Hopf link, every integer is a value of `μ_{1,2,3}`: the numbers depend on the choices
when a number with fewer indices does not vanish.

The links of the last tests have the great circle of the 3-sphere as their first component,
whose group is infinite cyclic; the last component is then a power of the meridian, the exponent
being the number of times it winds around the circle.
-/

namespace Knot

namespace Link

open scoped Manifold
open Metric FundamentalGroup Knot.SphereTube

/-- There is no Milnor number for the empty sequence of indices: `μ_{i₁ … i_k, n}` needs
`k ≥ 1`. -/
theorem not_isMilnorNumber_nil {m : ℕ}
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)) (μ : ℤ) :
    ¬ L.IsMilnorNumber [] μ := by
  rintro ⟨-, -, -, -, -, -, -, h, -⟩
  simp at h

/-- A knot has no Milnor number: the source needs at least two components. -/
theorem not_isMilnorNumber_knot (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (I : List (Fin 0)) (μ : ℤ) : ¬ K.IsMilnorNumber I μ := by
  cases I with
  | nil => exact not_isMilnorNumber_nil K μ
  | cons i _ => exact i.elim0

/-- **Milnor's numbers with one index.**  Let `ψ` be a homomorphism from the group of the link
`L'` of the first components to the free abelian group on these components that sends every
meridian of the `j`-th component to the `j`-th basis vector and whose kernel is the commutator
subgroup.  The only value of `μ_{i, n}(L)` is the `i`-th coordinate of the image under `ψ` of
the last component, carried to the base point along any path: the number of times the last
component runs around the `i`-th one. -/
theorem isMilnorNumber_singleton_iff_toAdd {m : ℕ}
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)) (i : Fin m) (μ : ℤ)
    {x : L.initSublink.complement}
    (ψ : FundamentalGroup L.initSublink.complement x →* Multiplicative (Fin m → ℤ))
    (hker : ψ.ker = commutator (FundamentalGroup L.initSublink.complement x))
    (hψ : ∀ (j : Fin m) (g : FundamentalGroup L.initSublink.complement x),
      L.initSublink.IsMeridian j g → ψ g = Multiplicative.ofAdd (Pi.single j 1))
    (t : ℝ) (γ : Path (L.lastPoint t) x) :
    L.IsMilnorNumber [i] μ ↔
      Multiplicative.toAdd (ψ (fundamentalGroupMulEquivOfPath γ
        (fromPath (Path.Homotopic.Quotient.mk (L.lastLoop t))))) i = μ := by
  have := L.initSublink.pathConnectedSpace_complement_sphere
  let η : ∀ z : L.initSublink.complement, Path x z := fun z => PathConnectedSpace.somePath x z
  have hcont : Continuous L.lastPoint :=
    Continuous.subtype_mk (L.contMDiff (Fin.last m)).continuous _
  have hper : Function.Periodic L.lastPoint (2 * Real.pi) := fun u =>
    Subtype.ext (L.periodic (Fin.last m) u)
  -- the value of `ψ` on the last component depends neither on the starting point nor on the path
  have hval : ∀ (t' : ℝ) (δ : Path (L.lastPoint t') x),
      ψ (fundamentalGroupMulEquivOfPath δ
          (fromPath (Path.Homotopic.Quotient.mk (L.lastLoop t')))) =
        ψ (fundamentalGroupMulEquivOfPath γ
          (fromPath (Path.Homotopic.Quotient.mk (L.lastLoop t)))) := by
    intro t' δ
    rw [← pathValue_eq_mulEquivOfPath ψ η (L.lastLoop t') δ,
      ← pathValue_eq_mulEquivOfPath ψ η (L.lastLoop t) γ]
    exact pathValue_eq_of_periodic ψ η hcont hper _ _ (fun _ => rfl) (fun _ => rfl)
  constructor
  · rintro ⟨x₀, mer, t', γ', q, w, hmer, -, hq, hw, rfl⟩
    have hq' : 1 ≤ q - 1 := by
      simp only [List.length_cons, List.length_nil] at hq
      omega
    let p : Path x₀ x := PathConnectedSpace.somePath x₀ x
    let ψ' : FundamentalGroup L.initSublink.complement x₀ →* Multiplicative (Fin m → ℤ) :=
      ψ.comp (fundamentalGroupMulEquivOfPath p).toMonoidHom
    have hψ' : ∀ j, ψ' (mer j) = Multiplicative.ofAdd (Pi.single j 1) := fun j =>
      hψ j _ ((hmer j).map_path p)
    have h1 := Subgroup.map_eq_one_of_mem_lowerCentralSeries ψ' hq' hw
    rw [map_mul, map_inv, inv_mul_eq_one, FreeGroup.map_unop_lift_op_eq_lift_single mer ψ' hψ'] at h1
    have h2 : ψ' (fundamentalGroupMulEquivOfPath γ'
        (fromPath (Path.Homotopic.Quotient.mk (L.lastLoop t')))) =
        ψ (fundamentalGroupMulEquivOfPath (γ'.trans p)
          (fromPath (Path.Homotopic.Quotient.mk (L.lastLoop t')))) := by
      rw [fundamentalGroupMulEquivOfPath_trans]
      rfl
    rw [h2, hval] at h1
    rw [← h1]
    exact (FreeGroup.wordCoeff_singleton_magnus i w).symm
  · rintro rfl
    choose mer hmer using fun j => L.initSublink.exists_isMeridian_at j x
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = fundamentalGroupMulEquivOfPath γ
      (fromPath (Path.Homotopic.Quotient.mk (L.lastLoop t))) := ⟨_, rfl⟩
    rw [← hℓ]
    obtain ⟨w, hw⟩ : ∃ w : FreeGroup (Fin m), w = (List.ofFn fun j : Fin m =>
      (FreeGroup.of j : FreeGroup (Fin m)) ^ Multiplicative.toAdd (ψ ℓ) j).prod := ⟨_, rfl⟩
    have hψw : ψ ((FreeGroup.lift (fun i => MulOpposite.op (mer i)) w).unop) = ψ ℓ := by
      rw [FreeGroup.map_unop_lift_op_eq_lift_single mer ψ fun j => hψ j _ (hmer j), hw,
        FreeGroup.lift_prod_zpow_single, ofAdd_toAdd]
    refine ⟨x, mer, t, γ, 2, w, hmer, le_rfl, Nat.lt_succ_self 1, ?_, ?_⟩
    · rw [show 2 - 1 = 1 from rfl, Subgroup.top_lowerCentralSeries_one, ← hker, MonoidHom.mem_ker,
        map_mul, map_inv, hψw, ← hℓ, inv_mul_cancel]
    · have h := FreeGroup.wordCoeff_singleton_magnus i w
      rw [hw, FreeGroup.lift_prod_zpow_single, toAdd_ofAdd] at h
      rw [hw]
      exact h

/-- **The numbers with one index do not depend on the choices.**  Every link has exactly one
Milnor number `μ_{i, n}` for each index `i`: whatever the base point, the meridians, the path,
the integer `q` and the word, the same integer comes out.  There are no invariants with fewer
indices that could fail to vanish. -/
theorem existsUnique_isMilnorNumber_singleton {m : ℕ}
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)) (i : Fin m) :
    ∃! μ : ℤ, L.IsMilnorNumber [i] μ := by
  obtain ⟨ψ, -, hker, hψ⟩ := L.initSublink.exists_monoidHom_meridian (L.lastPoint 0)
  exact ⟨_, (isMilnorNumber_singleton_iff_toAdd L i _ ψ hker hψ 0 (Path.refl _)).2 rfl,
    fun μ hμ => ((isMilnorNumber_singleton_iff_toAdd L i μ ψ hker hψ 0 (Path.refl _)).1 hμ).symm⟩

/-- **The number `μ_{i,n}` is the linking number.**  For every link of the 3-sphere and every
index `i`, the only value of Milnor's invariant `μ_{i,n}` is the linking number of the `i`-th
component and the last one. -/
theorem isMilnorNumber_singleton_iff_sphereLinkingNumber {m : ℕ}
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)) (i : Fin m) (μ : ℤ) :
    L.IsMilnorNumber [i] μ ↔ μ = L.sphereLinkingNumber i.castSucc (Fin.last m) := by
  obtain ⟨ψ, -, hker, hψ⟩ := L.initSublink.exists_monoidHom_meridian (L.lastPoint 0)
  have h : Multiplicative.toAdd (ψ (fundamentalGroupMulEquivOfPath (Path.refl (L.lastPoint 0))
      (fromPath (Path.Homotopic.Quotient.mk (L.lastLoop 0))))) i =
      L.sphereLinkingNumber i.castSucc (Fin.last m) :=
    toAdd_apply_eq_sphereLinkingNumber L i ψ hker hψ (L.lastLoop 0)
      (fun s => by
        show L (Fin.last m) (0 + 2 * Real.pi * s) = _
        rw [zero_add]) (Path.refl _)
  rw [isMilnorNumber_singleton_iff_toAdd L i μ ψ hker hψ 0 (Path.refl _), h]
  exact eq_comm

/-- **Every link has Milnor numbers.**  For every link with at least two components and every
non-empty sequence `I` of indices there is a Milnor number `μ_{I, n}`: the meridians generate
the group of the first components modulo each term of its lower central series, so that a word
for the last component exists for every `q`, as the source says. -/
theorem exists_isMilnorNumber {m : ℕ}
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)) {I : List (Fin m)}
    (hI : I ≠ []) : ∃ μ : ℤ, L.IsMilnorNumber I μ := by
  choose mer hmer using fun j => L.initSublink.exists_isMeridian_at j (L.lastPoint 0)
  obtain ⟨w, hw⟩ := exists_unop_lift_inv_mul_mem_lowerCentralSeries (L := L.initSublink) mer hmer
    (fundamentalGroupMulEquivOfPath (Path.refl (L.lastPoint 0))
      (fromPath (Path.Homotopic.Quotient.mk (L.lastLoop 0)))) (I.length + 1 - 1)
  exact ⟨_, L.lastPoint 0, mer, 0, Path.refl _, I.length + 1, w, hmer,
    List.length_pos_iff.2 hI, Nat.lt_succ_self _, hw, rfl⟩

/-- **The two orders of two indices.**  Let `i` and `j` be two different components among the
first ones.  For the same choices, the numbers with the indices in the two orders add up to the
product of the linking numbers of the two components with the last one,
`μ_{i,j,n} + μ_{j,i,n} = μ_{i,n} μ_{j,n}`: the variables `X_i` and `X_j` do not commute, and the
two monomials `X_i X_j` and `X_j X_i` share the product of the terms of degree one.  So every
value `μ` of `μ_{i,j,n}(L)` gives the value `lk (L_i, L_n) lk (L_j, L_n) - μ` of
`μ_{j,i,n}(L)`. -/
theorem isMilnorNumber_swap {m : ℕ}
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)) {i j : Fin m}
    (hij : i ≠ j) {μ : ℤ} (h : L.IsMilnorNumber [i, j] μ) :
    L.IsMilnorNumber [j, i] (L.sphereLinkingNumber i.castSucc (Fin.last m) *
      L.sphereLinkingNumber j.castSucc (Fin.last m) - μ) := by
  obtain ⟨x₀, mer, t, γ, q, w, hmer, -, hq, hw, rfl⟩ := h
  have hq1 : 1 < q := by
    simp only [List.length_cons, List.length_nil] at hq
    omega
  -- the coefficients of degree one are the linking numbers
  have hi := (isMilnorNumber_singleton_iff_sphereLinkingNumber L i _).1
    ⟨x₀, mer, t, γ, q, w, hmer, le_rfl, hq1, hw, rfl⟩
  have hj := (isMilnorNumber_singleton_iff_sphereLinkingNumber L j _).1
    ⟨x₀, mer, t, γ, q, w, hmer, le_rfl, hq1, hw, rfl⟩
  refine ⟨x₀, mer, t, γ, q, w, hmer, by simp, hq, hw, ?_⟩
  rw [← hi, ← hj]
  have hs : FreeAlgebra.wordCoeff ℤ [j, i] (FreeGroup.magnus ℤ (Fin m) w :
        GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin m))) =
      FreeAlgebra.wordCoeff ℤ [i] (FreeGroup.magnus ℤ (Fin m) w :
          GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin m))) *
        FreeAlgebra.wordCoeff ℤ [j] (FreeGroup.magnus ℤ (Fin m) w :
          GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin m))) -
      FreeAlgebra.wordCoeff ℤ [i, j] (FreeGroup.magnus ℤ (Fin m) w :
        GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin m))) := by
    rw [← FreeGroup.wordCoeff_pair_magnus_add_swap hij w]
    ring
  exact hs

/-- **A repeated index.**  For every link and every index `i`, twice the number `μ_{i,i,n}(L)`
is `l (l - 1)`, where `l` is the linking number of the `i`-th component and the last one: the
only value of `μ_{i,i,n}(L)` is the binomial coefficient `l (l - 1) / 2`, whatever the choices
and however many components the link has.  Only the exponent sum `l` of the letter `x_i` in the
word for the last component matters, and the coefficient of `X_i ^ 2` in `(1 + X_i) ^ l` is this
binomial coefficient. -/
theorem isMilnorNumber_pair_self_iff {m : ℕ}
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)) (i : Fin m) (μ : ℤ) :
    L.IsMilnorNumber [i, i] μ ↔
      2 * μ = L.sphereLinkingNumber i.castSucc (Fin.last m) *
        (L.sphereLinkingNumber i.castSucc (Fin.last m) - 1) := by
  have key : ∀ ν : ℤ, L.IsMilnorNumber [i, i] ν →
      2 * ν = L.sphereLinkingNumber i.castSucc (Fin.last m) *
        (L.sphereLinkingNumber i.castSucc (Fin.last m) - 1) := by
    rintro ν ⟨x₀, mer, t, γ, q, w, hmer, -, hq, hw, rfl⟩
    have hq1 : 1 < q := by
      simp only [List.length_cons, List.length_nil] at hq
      omega
    -- the coefficient of degree one is the linking number
    have hi := (isMilnorNumber_singleton_iff_sphereLinkingNumber L i _).1
      ⟨x₀, mer, t, γ, q, w, hmer, le_rfl, hq1, hw, rfl⟩
    rw [← hi]
    exact FreeGroup.two_mul_wordCoeff_pair_magnus_self i w
  refine ⟨key μ, fun h => ?_⟩
  obtain ⟨ν, hν⟩ := exists_isMilnorNumber L (I := [i, i]) (List.cons_ne_nil _ _)
  have hνμ : ν = μ := by
    have := key ν hν
    omega
  rw [← hνμ]
  exact hν

/-- **A number with two indices, read in the Heisenberg group.**  Let `i` and `j` be two
different components of the link `L'` of the first components, and `Θ` a homomorphism from the
group of `L'` to the integral Heisenberg group, the triples of integers with the multiplication
`(a, b, c) (a', b', c') = (a + a', b + b', c + c' + a b')`, that sends the meridians of the
`i`-th component to triples `(1, 0, *)`, those of the `j`-th component to triples `(0, 1, *)`
and those of the other components to the unit.  If the image `(a, b, c)` of the last component,
carried to the base point along a path, has `a = b = 0`, then `-c` is the one and only value of
`μ_{i, j, n}(L)`, whatever the base point, the meridians, the path, the integer `q` and the
word.  The sign comes from Mathlib's product of loops, which runs along the right factor
first. -/
theorem isMilnorNumber_pair_iff {m : ℕ}
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)) {i j : Fin m}
    (hij : i ≠ j) {x : L.initSublink.complement}
    (Θ : FundamentalGroup L.initSublink.complement x →* HeisenbergInt)
    (hi : ∀ g, L.initSublink.IsMeridian i g → (Θ g).a = 1 ∧ (Θ g).b = 0)
    (hj : ∀ g, L.initSublink.IsMeridian j g → (Θ g).a = 0 ∧ (Θ g).b = 1)
    (hk : ∀ k, k ≠ i → k ≠ j → ∀ g, L.initSublink.IsMeridian k g → Θ g = 1)
    (t : ℝ) (γ : Path (L.lastPoint t) x)
    (ha : (Θ (fundamentalGroupMulEquivOfPath γ
      (fromPath (Path.Homotopic.Quotient.mk (L.lastLoop t))))).a = 0)
    (hb : (Θ (fundamentalGroupMulEquivOfPath γ
      (fromPath (Path.Homotopic.Quotient.mk (L.lastLoop t))))).b = 0)
    (μ : ℤ) :
    L.IsMilnorNumber [i, j] μ ↔ μ = -(Θ (fundamentalGroupMulEquivOfPath γ
      (fromPath (Path.Homotopic.Quotient.mk (L.lastLoop t))))).c := by
  have := L.initSublink.pathConnectedSpace_complement_sphere
  have hcont : Continuous L.lastPoint :=
    Continuous.subtype_mk (L.contMDiff (Fin.last m)).continuous _
  have hper : Function.Periodic L.lastPoint (2 * Real.pi) := fun u =>
    Subtype.ext (L.periodic (Fin.last m) u)
  -- every choice gives the central coordinate; some choice exists
  suffices key : ∀ ν : ℤ, L.IsMilnorNumber [i, j] ν → ν = -(Θ (fundamentalGroupMulEquivOfPath γ
      (fromPath (Path.Homotopic.Quotient.mk (L.lastLoop t))))).c by
    refine ⟨key μ, ?_⟩
    rintro rfl
    obtain ⟨ν, hν⟩ := exists_isMilnorNumber L (I := [i, j]) (List.cons_ne_nil _ _)
    rw [← key ν hν]
    exact hν
  intro ν h
  obtain ⟨x₀, mer, t', γ', q, w, hmer, -, hq, hw, rfl⟩ := h
  have hq' : 2 ≤ q - 1 := by
    simp only [List.length_cons, List.length_nil] at hq
    omega
  let p : Path x₀ x := PathConnectedSpace.somePath x₀ x
  let Θ' : FundamentalGroup L.initSublink.complement x₀ →* HeisenbergInt :=
    Θ.comp (fundamentalGroupMulEquivOfPath p).toMonoidHom
  -- the Heisenberg group is nilpotent of class two, and `q > 2`
  have h1 := HeisenbergInt.map_eq_one_of_mem_lowerCentralSeries Θ' hq' hw
  rw [map_mul, map_inv, inv_mul_eq_one] at h1
  have h2 : Θ' (FreeGroup.lift (fun i => MulOpposite.op (mer i)) w).unop =
      (FreeGroup.lift (fun k => MulOpposite.op (Θ' (mer k))) w).unop :=
    FreeGroup.map_unop_lift_op Θ' mer w
  -- the image of the last component does not depend on the starting point and on the path
  have h3 : Θ' (fundamentalGroupMulEquivOfPath γ'
      (fromPath (Path.Homotopic.Quotient.mk (L.lastLoop t')))) =
      Θ (fundamentalGroupMulEquivOfPath γ
        (fromPath (Path.Homotopic.Quotient.mk (L.lastLoop t)))) := by
    obtain ⟨u, hu⟩ := exists_conj_of_periodic hcont hper (L.lastLoop t) (L.lastLoop t')
      (fun _ => rfl) (fun _ => rfl) γ (γ'.trans p)
    have h4 : Θ' (fundamentalGroupMulEquivOfPath γ'
        (fromPath (Path.Homotopic.Quotient.mk (L.lastLoop t')))) =
        Θ (fundamentalGroupMulEquivOfPath (γ'.trans p)
          (fromPath (Path.Homotopic.Quotient.mk (L.lastLoop t')))) := by
      rw [fundamentalGroupMulEquivOfPath_trans]
      rfl
    rw [h4, hu, map_mul, map_mul, map_inv, HeisenbergInt.conj_eq_self ha hb]
  rw [h2, h3] at h1
  have h5 := HeisenbergInt.wordCoeff_pair_eq_neg_unop hij (fun k => Θ' (mer k))
    (hi _ ((hmer i).map_path p)) (hj _ ((hmer j).map_path p))
    (fun k hki hkj => hk k hki hkj _ ((hmer k).map_path p)) w
    (by rw [h1]; exact ha) (by rw [h1]; exact hb)
  rw [h1] at h5
  exact h5

/-- **The last component as a commutator of meridians.**  Let `L` be a link of three components
such that the group of its first two components is free on a meridian `x₁` of the first and a
meridian `x₂` of the second, and such that the last component, carried to the base point along
a path, runs along `x₁`, then `x₂`, then back along `x₁` and along `x₂`, the word
`x₁ x₂ x₁⁻¹ x₂⁻¹` of the source; in Mathlib's group, where `g * h` runs along `h` first, this
is the product `x₂⁻¹ x₁⁻¹ x₂ x₁`.  This is the situation of the Borromean rings, for which
these hypotheses are not proved here.  The Magnus expansion of the word is
`1 + X₁ X₂ - X₂ X₁ + ⋯`: the only value of `μ_{1,2,3}(L)` is `1` and the only value of
`μ_{2,1,3}(L)` is `-1`.  The two numbers differ: the variables do not commute, and the order
of the indices is the order in which the last component meets the letters. -/
theorem isMilnorNumber_pair_of_commutator
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3)
    {x : L.initSublink.complement}
    (mer : Fin 2 → FundamentalGroup L.initSublink.complement x)
    (hmer : ∀ k, L.initSublink.IsMeridian k (mer k))
    (hfree : Function.Bijective (FreeGroup.lift mer))
    (t : ℝ) (γ : Path (L.lastPoint t) x)
    (hℓ : fundamentalGroupMulEquivOfPath γ
        (fromPath (Path.Homotopic.Quotient.mk (L.lastLoop t))) =
      (mer 1)⁻¹ * (mer 0)⁻¹ * mer 1 * mer 0) (μ : ℤ) :
    (L.IsMilnorNumber [0, 1] μ ↔ μ = 1) ∧ (L.IsMilnorNumber [1, 0] μ ↔ μ = -1) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hfin : ∀ i j k : Fin 2, i ≠ j → k ≠ i → k ≠ j → False := by decide
  -- the word: the commutator of the two letters
  have hw : (FreeGroup.lift (fun i => MulOpposite.op (mer i))
      (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹)).unop =
      (mer 1)⁻¹ * (mer 0)⁻¹ * mer 1 * mer 0 := by
    simp [mul_assoc]
  have hmem : (FreeGroup.lift (fun i => MulOpposite.op (mer i))
      (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹)).unop⁻¹ *
        fundamentalGroupMulEquivOfPath γ
          (fromPath (Path.Homotopic.Quotient.mk (L.lastLoop t))) ∈
      (⊤ : Subgroup (FundamentalGroup L.initSublink.complement x)).lowerCentralSeries (3 - 1) := by
    rw [hw, hℓ, inv_mul_cancel]
    exact one_mem _
  -- the values that a choice can give, for the two orders of the indices
  have key : ∀ i j : Fin 2, i ≠ j → ∀ ν : ℤ, L.IsMilnorNumber [i, j] ν →
      ν = (if (0 : Fin 2) = i then 1 else 0) * (if (1 : Fin 2) = j then 1 else 0) -
        (if (1 : Fin 2) = i then 1 else 0) * (if (0 : Fin 2) = j then 1 else 0) := by
    intro i j hij ν hν
    let e : FreeGroup (Fin 2) ≃* FundamentalGroup L.initSublink.complement x :=
      MulEquiv.ofBijective (FreeGroup.lift mer) hfree
    let h₀ : Fin 2 → HeisenbergInt := fun k =>
      ⟨if k = i then 1 else 0, if k = j then 1 else 0, 0⟩
    let Θ : FundamentalGroup L.initSublink.complement x →* HeisenbergInt :=
      (FreeGroup.lift h₀).comp e.symm.toMonoidHom
    have hΘ : ∀ k, Θ (mer k) = h₀ k := by
      intro k
      have h : e.symm (mer k) = FreeGroup.of k := by
        rw [MulEquiv.symm_apply_eq]
        exact (FreeGroup.lift_apply_of).symm
      show FreeGroup.lift h₀ (e.symm (mer k)) = h₀ k
      rw [h, FreeGroup.lift_apply_of]
    have hconj : ∀ k g, L.initSublink.IsMeridian k g →
        (Θ g).a = (h₀ k).a ∧ (Θ g).b = (h₀ k).b := by
      intro k g hg
      obtain ⟨u, rfl⟩ := (hmer k).exists_conj hg
      rw [map_mul, map_mul, map_inv, HeisenbergInt.conj_a, HeisenbergInt.conj_b, hΘ]
      exact ⟨rfl, rfl⟩
    have hΘℓ : Θ (fundamentalGroupMulEquivOfPath γ
        (fromPath (Path.Homotopic.Quotient.mk (L.lastLoop t)))) =
        ⟨0, 0, (h₀ 1).a * (h₀ 0).b - (h₀ 0).a * (h₀ 1).b⟩ := by
      rw [hℓ, map_mul, map_mul, map_mul, map_inv, map_inv, hΘ, hΘ]
      ext <;> simp only [HeisenbergInt.mul_a, HeisenbergInt.mul_b, HeisenbergInt.mul_c,
        HeisenbergInt.inv_a, HeisenbergInt.inv_b, HeisenbergInt.inv_c] <;> ring
    have h := (isMilnorNumber_pair_iff L hij Θ
      (fun g hg => by
        have h := hconj i g hg
        simpa [h₀, hij] using h)
      (fun g hg => by
        have h := hconj j g hg
        simpa [h₀, Ne.symm hij] using h)
      (fun k hki hkj => (hfin i j k hij hki hkj).elim)
      t γ (by rw [hΘℓ]) (by rw [hΘℓ]) ν).1 hν
    rw [h, hΘℓ]
    simp only [h₀]
    ring
  refine ⟨⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
  · simpa using key 0 1 h01 μ h
  · rintro rfl
    exact ⟨x, mer, t, γ, 3, _, hmer, by simp, by simp, hmem,
      (FreeGroup.wordCoeff_pair_magnus_commutator h01).1⟩
  · simpa using key 1 0 (Ne.symm h01) μ h
  · rintro rfl
    exact ⟨x, mer, t, γ, 3, _, hmer, by simp, by simp, hmem,
      (FreeGroup.wordCoeff_pair_magnus_commutator h01).2⟩

/-- **The numbers depend on the choices.**  Let the first two components of a link `L` of three
components form the Hopf link.  Their group is commutative, so that the commutator of the two
meridians is trivial and the word of the last component can be multiplied by any power of the
commutator of the two letters, which adds any integer to the coefficient of `X₁ X₂`: every
integer is a value of `μ_{1,2,3}(L)`.  The source calls the number an invariant of the link
only when the numbers with fewer indices vanish; here the linking number of the first two
components is `1`. -/
theorem isMilnorNumber_pair_of_initSublink_eq_complexHopf
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3)
    (hL : L.initSublink = Kirby.complexHopf) (μ : ℤ) : L.IsMilnorNumber [0, 1] μ := by
  have hab : ∀ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      K = Kirby.complexHopf → ∀ y : K.complement,
        commutator (FundamentalGroup K.complement y) = ⊥ := by
    rintro K rfl y
    exact Kirby.commutator_fundamentalGroup_complement_complexHopf y
  obtain ⟨ψ, -, hker, hψ⟩ := L.initSublink.exists_monoidHom_meridian (L.lastPoint 0)
  have hinj : Function.Injective ψ :=
    (MonoidHom.ker_eq_bot_iff ψ).1 (hker.trans (hab _ hL _))
  choose mer hmer using fun j => L.initSublink.exists_isMeridian_at j (L.lastPoint 0)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = fundamentalGroupMulEquivOfPath (Path.refl (L.lastPoint 0))
    (fromPath (Path.Homotopic.Quotient.mk (L.lastLoop 0))) := ⟨_, rfl⟩
  -- a word for the last component
  obtain ⟨w, hw⟩ : ∃ w : FreeGroup (Fin 2), w = (List.ofFn fun j : Fin 2 =>
    (FreeGroup.of j : FreeGroup (Fin 2)) ^ Multiplicative.toAdd (ψ ℓ) j).prod := ⟨_, rfl⟩
  have hw' : (FreeGroup.lift (fun i => MulOpposite.op (mer i)) w).unop = ℓ := by
    apply hinj
    rw [FreeGroup.map_unop_lift_op_eq_lift_single mer ψ fun j => hψ j _ (hmer j), hw,
      FreeGroup.lift_prod_zpow_single, ofAdd_toAdd]
  -- the commutator of the two letters is trivial in the group
  have hc : (FreeGroup.lift (fun i => MulOpposite.op (mer i))
      (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹)).unop = 1 := by
    apply hinj
    rw [FreeGroup.map_unop_lift_op_eq_lift_single mer ψ fun j => hψ j _ (hmer j), map_one,
      map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (FreeGroup.lift _ (FreeGroup.of 0)),
      mul_inv_cancel_right, mul_inv_cancel]
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = μ - FreeAlgebra.wordCoeff ℤ [(0 : Fin 2), 1]
    (FreeGroup.magnus ℤ (Fin 2) w : GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin 2))) :=
    ⟨_, rfl⟩
  refine ⟨L.lastPoint 0, mer, 0, Path.refl _, 3,
    w * (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹) ^ n, hmer,
    by simp, by simp, ?_, ?_⟩
  · rw [map_mul, map_zpow, MulOpposite.unop_mul, MulOpposite.unop_zpow, hc, one_zpow, one_mul,
      hw', ← hℓ, inv_mul_cancel]
    exact one_mem _
  · have h := FreeGroup.wordCoeff_pair_magnus_mul_commutator_zpow (i := (0 : Fin 2)) (j := 1)
      (by decide) w n
    rw [hn, add_sub_cancel, ← hn] at h
    exact h

/-- **The Hopf link with a third circle.**  In the link `Kirby.tripleHopf` the first two
components are the great circles of the complex Hopf link, which are linked: every integer is a
value of its number `μ_{1,2,3}`. -/
theorem isMilnorNumber_pair_tripleHopf (μ : ℤ) : Kirby.tripleHopf.IsMilnorNumber [0, 1] μ :=
  isMilnorNumber_pair_of_initSublink_eq_complexHopf _ Kirby.sublink_tripleHopf μ

/-- **The great circle and its `k` times twisted parallel.**  The link formed by the great
circle and its parallel on the `k` times twisted tube, a torus link of type `(2, 2k)`, has the
number `μ_{1,2} = k` and no other: it is the trivial link for `k = 0` and a Hopf link for
`k = 1` and for `k = -1`. -/
theorem isMilnorNumber_corePair_tube (k μ : ℤ) :
    ((tube k).corePair 0).IsMilnorNumber [0] μ ↔ μ = k := by
  have hK : ((tube k).corePair 0).initSublink = greatCircle := sublink_castSuccEmb_corePair_tube k
  constructor
  · rintro ⟨x₀, mer, t, γ, q, w, hmer, -, hq, hw, rfl⟩
    have hq' : 1 ≤ q - 1 := by
      simp only [List.length_cons, List.length_nil] at hq
      omega
    rw [FreeGroup.unop_lift_op_fin_one] at hw
    have hw' := (mem_lowerCentralSeries_iff_windingEquiv hK hmer _ hq' w).1 hw
    rw [windingEquiv_transport, windingEquiv_parallel hK k t _ fun _ => corePair_tube_last k _,
      toAdd_ofAdd] at hw'
    subst hw'
    exact FreeGroup.wordCoeff_singleton_magnus_zpow 0 k
  · rintro rfl
    obtain ⟨mer, hmer⟩ := exists_forall_isMeridian ((tube μ).corePair 0).initSublink
      (((tube μ).corePair 0).lastPoint 0)
    refine ⟨_, mer, 0, Path.refl _, 2, FreeGroup.of 0 ^ μ, hmer, le_rfl, Nat.lt_succ_self 1, ?_,
      FreeGroup.wordCoeff_singleton_magnus_zpow 0 μ⟩
    rw [FreeGroup.unop_lift_op_fin_one, mem_lowerCentralSeries_iff_windingEquiv hK hmer _ le_rfl, windingEquiv_transport,
      windingEquiv_parallel hK μ 0 _ fun _ => corePair_tube_last μ _, toAdd_ofAdd]

/-- **A number with a repeated index.**  For the great circle and its `k` times twisted parallel
the word is `x₁ ^ k`, whose Magnus expansion is the binomial series `(1 + X₁) ^ k`: the only
value of `μ_{1,1,2}` is the binomial coefficient `k (k - 1) / 2`. -/
theorem isMilnorNumber_pair_corePair_tube (k μ : ℤ) :
    ((tube k).corePair 0).IsMilnorNumber [0, 0] μ ↔ 2 * μ = k * (k - 1) := by
  have hK : ((tube k).corePair 0).initSublink = greatCircle := sublink_castSuccEmb_corePair_tube k
  have hc := FreeGroup.two_mul_wordCoeff_pair_magnus_zpow (R := ℤ) (0 : Fin 1) k
  constructor
  · rintro ⟨x₀, mer, t, γ, q, w, hmer, -, hq, hw, rfl⟩
    have hq' : 1 ≤ q - 1 := by
      simp only [List.length_cons, List.length_nil] at hq
      omega
    rw [FreeGroup.unop_lift_op_fin_one] at hw
    have hw' := (mem_lowerCentralSeries_iff_windingEquiv hK hmer _ hq' w).1 hw
    rw [windingEquiv_transport, windingEquiv_parallel hK k t _ fun _ => corePair_tube_last k _,
      toAdd_ofAdd] at hw'
    subst hw'
    exact_mod_cast hc
  · intro h
    obtain ⟨mer, hmer⟩ := exists_forall_isMeridian ((tube k).corePair 0).initSublink
      (((tube k).corePair 0).lastPoint 0)
    refine ⟨_, mer, 0, Path.refl _, 3, FreeGroup.of 0 ^ k, hmer, by simp, by simp, ?_, ?_⟩
    · rw [FreeGroup.unop_lift_op_fin_one, mem_lowerCentralSeries_iff_windingEquiv hK hmer _ (by norm_num), windingEquiv_transport,
        windingEquiv_parallel hK k 0 _ fun _ => corePair_tube_last k _, toAdd_ofAdd]
    · have h2 : (2 : ℤ) * FreeAlgebra.wordCoeff ℤ [(0 : Fin 1), 0]
          (FreeGroup.magnus ℤ (Fin 1) (FreeGroup.of 0 ^ k) :
            GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin 1))) = 2 * μ := by
        rw [h]
        exact_mod_cast hc
      exact mul_left_cancel₀ two_ne_zero h2

/-- **The Hopf link.**  The great circle with its meridian, which runs around it by the
right-hand rule, is a Hopf link with linking number `1`: its only number `μ_{1,2}` is `1`. -/
theorem isMilnorNumber_meridianPair_tube (k μ : ℤ) :
    ((tube k).meridianPair 0).IsMilnorNumber [0] μ ↔ μ = 1 := by
  have hK : ((tube k).meridianPair 0).initSublink = greatCircle :=
    sublink_castSuccEmb_meridianPair_tube k
  constructor
  · rintro ⟨x₀, mer, t, γ, q, w, hmer, -, hq, hw, rfl⟩
    have hq' : 1 ≤ q - 1 := by
      simp only [List.length_cons, List.length_nil] at hq
      omega
    rw [FreeGroup.unop_lift_op_fin_one] at hw
    have hw' := (mem_lowerCentralSeries_iff_windingEquiv hK hmer _ hq' w).1 hw
    rw [windingEquiv_transport, windingEquiv_meridian hK k t _ fun _ => rfl, toAdd_ofAdd] at hw'
    subst hw'
    exact FreeGroup.wordCoeff_singleton_magnus_zpow 0 1
  · rintro rfl
    obtain ⟨mer, hmer⟩ := exists_forall_isMeridian ((tube k).meridianPair 0).initSublink
      (((tube k).meridianPair 0).lastPoint 0)
    refine ⟨_, mer, 0, Path.refl _, 2, FreeGroup.of 0 ^ (1 : ℤ), hmer, le_rfl, Nat.lt_succ_self 1,
      ?_, FreeGroup.wordCoeff_singleton_magnus_zpow 0 1⟩
    rw [FreeGroup.unop_lift_op_fin_one, mem_lowerCentralSeries_iff_windingEquiv hK hmer _ le_rfl, windingEquiv_transport,
      windingEquiv_meridian hK k 0 _ fun _ => rfl, toAdd_ofAdd]

/-- **The Hopf link with a component reversed.**  Reversing the meridian changes the sign: the
only number `μ_{1,2}` of the great circle with its meridian run backwards is `-1`. -/
theorem isMilnorNumber_reorient_meridianPair_tube (k μ : ℤ) :
    (((tube k).meridianPair 0).reorient ![false, true]).IsMilnorNumber [0] μ ↔ μ = -1 := by
  have hK : (((tube k).meridianPair 0).reorient ![false, true]).initSublink = greatCircle :=
    sublink_castSuccEmb_reorient_meridianPair_tube k
  constructor
  · rintro ⟨x₀, mer, t, γ, q, w, hmer, -, hq, hw, rfl⟩
    have hq' : 1 ≤ q - 1 := by
      simp only [List.length_cons, List.length_nil] at hq
      omega
    rw [FreeGroup.unop_lift_op_fin_one] at hw
    have hw' := (mem_lowerCentralSeries_iff_windingEquiv hK hmer _ hq' w).1 hw
    rw [windingEquiv_transport, windingEquiv_meridian_neg hK k t _ fun _ => rfl,
      toAdd_ofAdd] at hw'
    subst hw'
    exact FreeGroup.wordCoeff_singleton_magnus_zpow 0 (-1)
  · rintro rfl
    obtain ⟨mer, hmer⟩ := exists_forall_isMeridian
      (((tube k).meridianPair 0).reorient ![false, true]).initSublink
      ((((tube k).meridianPair 0).reorient ![false, true]).lastPoint 0)
    refine ⟨_, mer, 0, Path.refl _, 2, FreeGroup.of 0 ^ (-1 : ℤ), hmer, le_rfl,
      Nat.lt_succ_self 1, ?_, FreeGroup.wordCoeff_singleton_magnus_zpow 0 (-1)⟩
    rw [FreeGroup.unop_lift_op_fin_one, mem_lowerCentralSeries_iff_windingEquiv hK hmer _ le_rfl, windingEquiv_transport,
      windingEquiv_meridian_neg hK k 0 _ fun _ => rfl, toAdd_ofAdd]

end Link

end Knot
