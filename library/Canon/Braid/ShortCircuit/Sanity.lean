import Canon.Braid.ShortCircuit
import Canon.Lemmas.Braid.ShortCircuitUnknot
import Canon.Knot.FiniteType.Sanity
import Canon.Knot.Standard
import Canon.Lemmas.Braid.Combing.Basic
import Canon.Lemmas.Braid.CommutatorClosure
import Canon.Lemmas.Braid.CommutatorClosureJones
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Braid.GammaGroup.CycleBraid
import Canon.Lemmas.Braid.Geometric
import Canon.Lemmas.Braid.MarkovWord
import Canon.Lemmas.Braid.Pure
import Canon.Lemmas.Braid.Serpentine
import Canon.Lemmas.Braid.SerpentineOdd
import Canon.Lemmas.Braid.ShortCircuitArc.Isotopic
import Canon.Lemmas.Braid.ShortCircuitClosure.Assembly
import Canon.Lemmas.Braid.ShortCircuitDiagram
import Canon.Lemmas.Braid.ShortCircuitGamma
import Canon.Lemmas.Braid.ShortCircuitStabilise
import Canon.Lemmas.Braid.Stabilisation
import Canon.Lemmas.Braid.StrandTraversal
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.TrefoilKnotted
import Canon.Lemmas.LinkPoly.JonesLink
import Canon.Lemmas.Vassiliev.Fundamental.BraidValue

/-!
# Tests for the short-circuit closure

The group `P_∞` is the increasing union of the pure braid groups on an odd number of strands, in
which the strands keep their numbers, it carries the exponent sum and is not trivial; the terms of
its lower central series; the short-circuit closure of the unit is the unknot, and of nothing else;
a full twist of the two strands joined at the bottom does not change the closure; a knot that leaves
the plane of the picture outside the box is not in short-circuit position; the first properties of
γ_n-equivalence; a knot in short-circuit position runs down the first strand, up the second, and so
on; every closure of the commutator of two full twists is a non-trivial knot, so that γ_2-equivalent
knots need not be isotopic; two closures of one element have a common diagram and the same Jones
polynomial; γ_{d+1}-equivalent knots have the same coefficient of `h ^ d` in the Jones polynomial at
`t = e ^ h`; the closure of the commutator of two full twists is γ_2-equivalent and not
γ_3-equivalent to the unknot, and the commutator is not in `γ_3 P_∞`; an explicit closure on every
odd number of strands, so that every element of `P_∞` has a closure; a closure drawn for a braid
with two straight strands added on the right is a closure drawn for the braid itself, so that two
closures of one element are isotopic to knots in short-circuit position for one and the same word,
and hence to each other; every knot is the short-circuit closure of some element of `P_∞`.
-/

namespace Braid

namespace ShortCircuitSanity

open scoped Manifold commutatorElement

open PureBraidGroup InfinitePureBraidGroup IsShortCircuitClosure Knot


/-! ### The group `P_∞` -/

/-- The stabilisation adds two straight strands: on braids it is `BraidGroup.inclSucc` twice. -/
theorem coe_stabilise (k : ℕ) (x : ↥(PureBraidGroup (2 * k + 1))) :
    (stabilise k x : BraidGroup (2 * (k + 1) + 1)) =
      BraidGroup.inclSucc (2 * k + 1 + 1) (BraidGroup.inclSucc (2 * k + 1) x) :=
  rfl

/-- The two straight strands are added on the right: the stabilisation does not change Artin's
action of a braid on the free group on the natural numbers, in which the generator `σ i` acts on
the letters `x_i` and `x_{i+1}` only. -/
theorem artinNat_stabilise (k : ℕ) (x : ↥(PureBraidGroup (2 * k + 1))) :
    Combing.artinNat (2 * (k + 1) + 1) (stabilise k x : BraidGroup (2 * (k + 1) + 1)) =
      Combing.artinNat (2 * k + 1) (x : BraidGroup (2 * k + 1)) := by
  rw [coe_stabilise]
  exact (Combing.artinNat_inclSucc (2 * k + 1 + 1) _).trans
    (Combing.artinNat_inclSucc (2 * k + 1) _)

/-- The two straight strands are added after the last strand, so the strands keep their numbers:
the stabilisation sends the full twist of the strands `i` and `i + 1` of `2 * k + 1` strands to
the full twist of the strands `i` and `i + 1` of `2 * k + 3` strands. -/
theorem coe_stabilise_σ_sq (k : ℕ) (i : Fin (2 * k + 1 - 1)) :
    (stabilise k ⟨BraidGroup.σ i ^ 2, σ_sq_mem i⟩ : BraidGroup (2 * (k + 1) + 1)) =
      BraidGroup.σ (n := 2 * (k + 1) + 1) ⟨i.val, by omega⟩ ^ 2 := by
  rw [coe_stabilise]
  simp only [map_pow, BraidGroup.inclSucc_σ]

/-- The stabilisation is injective. -/
theorem stabilise_injective (k : ℕ) : Function.Injective (stabilise k) := by
  intro x y h
  have h1 := congrArg Subtype.val h
  rw [coe_stabilise, coe_stabilise] at h1
  exact Subtype.ext (Combing.inclSucc_injective _ (Combing.inclSucc_injective _ h1))

/-- The iterated stabilisation over no step is the identity. -/
theorem stabiliseLE_refl (i : ℕ) (x : ↥(PureBraidGroup (2 * i + 1))) :
    stabiliseLE (le_refl i) x = x := by
  simp [stabiliseLE]

/-- The iterated stabilisation over one more step is followed by one stabilisation. -/
theorem stabiliseLE_succ {i j : ℕ} (h : i ≤ j) (x : ↥(PureBraidGroup (2 * i + 1))) :
    stabiliseLE (Nat.le_succ_of_le h) x = stabilise j (stabiliseLE h x) := by
  simp only [stabiliseLE]
  rw [Nat.leRec_succ _ _ h]
  rfl

/-- The iterated stabilisation over one step is the stabilisation. -/
theorem stabiliseLE_one (k : ℕ) (x : ↥(PureBraidGroup (2 * k + 1))) :
    stabiliseLE (Nat.le_succ k) x = stabilise k x := by
  rw [stabiliseLE_succ (le_refl k), stabiliseLE_refl]

/-- The iterated stabilisations are injective. -/
theorem stabiliseLE_injective {i j : ℕ} (h : i ≤ j) : Function.Injective (stabiliseLE h) := by
  induction j, h using Nat.le_induction with
  | base => intro x y hxy; rwa [stabiliseLE_refl, stabiliseLE_refl] at hxy
  | succ m hm ih =>
    intro x y hxy
    rw [stabiliseLE_succ hm, stabiliseLE_succ hm] at hxy
    exact ih (stabilise_injective m hxy)

/-- A pure braid and its iterated stabilisations give the same element of `P_∞`. -/
theorem of_stabiliseLE {i j : ℕ} (h : i ≤ j) (x : ↥(PureBraidGroup (2 * i + 1))) :
    of j (stabiliseLE h x) = of i x :=
  (DirectLimit.eq_of_le (F := fun k : ℕ => ↥(PureBraidGroup (2 * k + 1)))
    (f := fun _ _ h => stabiliseLE h) ⟨i, x⟩ j h).symm

/-- A pure braid and its stabilisation give the same element of `P_∞`: the map to `P_∞` is
compatible with adding two straight strands. -/
theorem of_stabilise (k : ℕ) (x : ↥(PureBraidGroup (2 * k + 1))) :
    of (k + 1) (stabilise k x) = of k x := by
  rw [← stabiliseLE_one, of_stabiliseLE]

/-- The group `P_∞` is the union of the images of the groups `P_{2k+1}`: every element comes from
a pure braid on some odd number of strands. -/
theorem exists_of_eq (x : InfinitePureBraidGroup) :
    ∃ (k : ℕ) (y : ↥(PureBraidGroup (2 * k + 1))), of k y = x := by
  obtain ⟨k, y, rfl⟩ := DirectLimit.exists_eq_mk (f := fun _ _ h => stabiliseLE h) x
  exact ⟨k, y, rfl⟩

/-- Each group `P_{2k+1}` is a subgroup of `P_∞`: the map to the union is injective. -/
theorem of_injective (k : ℕ) : Function.Injective (of k) :=
  DirectLimit.mk_injective (f := fun _ _ h => stabiliseLE h)
    (fun _ _ h => stabiliseLE_injective h) k

/-- Two pure braids give the same element of `P_∞` exactly when they become equal after
straight strands have been added to both. -/
theorem of_eq_of_iff {i j : ℕ} (x : ↥(PureBraidGroup (2 * i + 1)))
    (y : ↥(PureBraidGroup (2 * j + 1))) :
    of i x = of j y ↔ ∃ (m : ℕ) (hi : i ≤ m) (hj : j ≤ m), stabiliseLE hi x = stabiliseLE hj y := by
  constructor
  · intro h
    have h1 := Quotient.exact h
    obtain ⟨m, hi, hj, hm⟩ := h1
    exact ⟨m, hi, hj, hm⟩
  · rintro ⟨m, hi, hj, hm⟩
    rw [← of_stabiliseLE hi, ← of_stabiliseLE hj, hm]

/-- The strands keep their numbers in `P_∞`: the full twist of the third and the fourth of five
strands and the full twist of the first two of three strands are different elements of `P_∞`.
So the map that adds two straight strands on the left of a pure braid, which takes the second
twist to the first, is not the inclusion of the group on three strands into the union. -/
theorem of_σ_two_sq_ne_of_σ_zero_sq :
    of 2 ⟨BraidGroup.σ ⟨2, by norm_num⟩ ^ 2, σ_sq_mem _⟩ ≠
      of 1 ⟨BraidGroup.σ ⟨0, by norm_num⟩ ^ 2, σ_sq_mem _⟩ := by
  intro h
  obtain ⟨m, hi, hj, hm⟩ := (of_eq_of_iff _ _).1 h
  rw [← stabiliseLE_comp (Nat.le_succ 1) hi, stabiliseLE_one] at hm
  have h1 := congrArg Subtype.val (stabiliseLE_injective hi hm)
  rw [coe_stabilise_σ_sq] at h1
  have h1' := congrArg (Combing.artinNat (2 * (1 + 1) + 1)) h1
  simp only [map_pow, Combing.artinNat_σ] at h1'
  have h2 := congrArg (fun φ : MulAut (FreeGroup ℕ) => φ (FreeGroup.of 3)) h1'
  simp only [sq, MulAut.mul_apply] at h2
  rw [Combing.swapAut_of (by norm_num), Combing.swapFun_right (by norm_num), map_mul, map_mul,
    map_inv, Combing.swapAut_of (by norm_num), Combing.swapAut_of (by norm_num),
    Combing.swapFun_right (by norm_num), Combing.swapFun_left,
    Combing.swapAut_of (by norm_num), Combing.swapFun_of_ne (by norm_num) (by norm_num),
    Combing.swapAut_of (by norm_num), Combing.swapFun_of_ne (by norm_num) (by norm_num)] at h2
  let ψ : FreeGroup ℕ →* Equiv.Perm (Fin 3) :=
    FreeGroup.lift fun i => if i = 2 then Equiv.swap 0 1 else if i = 3 then Equiv.swap 1 2 else 1
  have h3 := congrArg ψ h2
  simp only [map_mul, map_inv, ψ, FreeGroup.lift_apply_of] at h3
  revert h3
  decide

/-- The pure braid group on one strand is trivial, so it gives only the unit of `P_∞`. -/
theorem of_zero (x : ↥(PureBraidGroup (2 * 0 + 1))) : of 0 x = 1 := by
  have : Subsingleton (BraidGroup (2 * 0 + 1)) := BraidGroup.subsingleton_of_le_one (by norm_num)
  have hx : x = 1 := Subtype.ext (Subsingleton.elim _ _)
  rw [hx, map_one]



/-- Adding a straight strand does not change the exponent sum of a braid. -/
theorem exponentSum_inclSucc (n : ℕ) (β : BraidGroup n) :
    BraidGroup.exponentSum (n + 1) (BraidGroup.inclSucc n β) = BraidGroup.exponentSum n β := by
  have h : (BraidGroup.exponentSum (n + 1)).comp (BraidGroup.inclSucc n) =
      BraidGroup.exponentSum n := by
    refine BraidGroup.hom_ext fun i => ?_
    simp [BraidGroup.inclSucc, BraidGroup.exponentSum]
  exact congrArg (fun φ => φ β) h

/-- The stabilisation does not change the exponent sum of a pure braid. -/
theorem exponentSum_stabilise (k : ℕ) (x : ↥(PureBraidGroup (2 * k + 1))) :
    BraidGroup.exponentSum (2 * (k + 1) + 1) (stabilise k x) =
      BraidGroup.exponentSum (2 * k + 1) x := by
  show BraidGroup.exponentSum _ (BraidGroup.inclSucc (2 * k + 1 + 1)
    (BraidGroup.inclSucc (2 * k + 1) x)) = _
  rw [exponentSum_inclSucc, exponentSum_inclSucc]

/-- The iterated stabilisations do not change the exponent sum of a pure braid. -/
theorem exponentSum_stabiliseLE {i j : ℕ} (h : i ≤ j) (x : ↥(PureBraidGroup (2 * i + 1))) :
    BraidGroup.exponentSum (2 * j + 1) (stabiliseLE h x) =
      BraidGroup.exponentSum (2 * i + 1) x := by
  induction j, h using Nat.le_induction with
  | base => rw [stabiliseLE_refl]
  | succ m hm ih => rw [stabiliseLE_succ hm, exponentSum_stabilise, ih]

/-- The exponent sum is defined on `P_∞`: there is a homomorphism from `P_∞` to the integers
whose value on the element given by a pure braid is the exponent sum of the braid. -/
theorem exists_exponentSum :
    ∃ φ : InfinitePureBraidGroup →* Multiplicative ℤ,
      ∀ (k : ℕ) (x : ↥(PureBraidGroup (2 * k + 1))),
        φ (of k x) = BraidGroup.exponentSum (2 * k + 1) x := by
  let g : ∀ k : ℕ, ↥(PureBraidGroup (2 * k + 1)) →* Multiplicative ℤ := fun k =>
    (BraidGroup.exponentSum (2 * k + 1)).comp (PureBraidGroup (2 * k + 1)).subtype
  have hg : ∀ (i j : ℕ) (h : i ≤ j) (x : ↥(PureBraidGroup (2 * i + 1))),
      g i x = g j (stabiliseLE h x) := fun i j h x => (exponentSum_stabiliseLE h x).symm
  refine ⟨{ toFun := DirectLimit.lift (fun _ _ h => stabiliseLE h) (fun k => ⇑(g k)) hg
            map_one' := DirectLimit.lift_one g hg
            map_mul' := DirectLimit.lift_mul g hg }, fun k x => rfl⟩

/-- The full twist of the first two of three strands, as an element of `P_∞`. -/
noncomputable def twist : InfinitePureBraidGroup :=
  of 1 ⟨BraidGroup.σ ⟨0, by norm_num⟩ ^ 2, σ_sq_mem _⟩

/-- The group `P_∞` is not trivial: the full twist of two strands is not the unit. -/
theorem twist_ne_one : twist ≠ 1 := by
  obtain ⟨φ, hφ⟩ := exists_exponentSum
  intro h
  have h1 := hφ 1 ⟨BraidGroup.σ ⟨0, by norm_num⟩ ^ 2, σ_sq_mem _⟩
  rw [show of 1 ⟨BraidGroup.σ ⟨0, by norm_num⟩ ^ 2, σ_sq_mem _⟩ = twist from rfl, h, map_one] at h1
  have h2 := congrArg Multiplicative.toAdd h1
  simp at h2

/-! ### The lower central series of `P_∞` -/

/-- The first term of the lower central series is the whole group. -/
theorem gamma_one : gamma 1 = ⊤ := rfl

/-- For `n = 0` the convention gives the whole group as well. -/
theorem gamma_zero : gamma 0 = ⊤ := rfl

/-- Each term of the lower central series is the commutator of the previous one with the whole
group. -/
theorem gamma_succ_succ (n : ℕ) : gamma (n + 2) = ⁅gamma (n + 1), (⊤ : Subgroup _)⁆ := rfl

/-- The second term of the lower central series is the commutator subgroup. -/
theorem gamma_two : gamma 2 = commutator InfinitePureBraidGroup := rfl

/-- The lower central series is decreasing. -/
theorem gamma_antitone : Antitone gamma := by
  intro m n h
  exact (⊤ : Subgroup InfinitePureBraidGroup).lowerCentralSeries_antitone (Nat.sub_le_sub_right h 1)

/-- The commutator of an element of `γ_n P_∞` with any element lies in `γ_{n+1} P_∞`. -/
theorem commutatorElement_mem_gamma {n : ℕ} (hn : 0 < n) {x : InfinitePureBraidGroup}
    (hx : x ∈ gamma n) (y : InfinitePureBraidGroup) : ⁅x, y⁆ ∈ gamma (n + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [gamma_succ_succ]
  exact Subgroup.commutator_mem_commutator hx (Subgroup.mem_top y)

/-- The full twist of two strands does not lie in `γ_2 P_∞`: its exponent sum is not zero. -/
theorem twist_not_mem_gamma_two : twist ∉ gamma 2 := by
  obtain ⟨φ, hφ⟩ := exists_exponentSum
  intro h
  have hker : commutator InfinitePureBraidGroup ≤ φ.ker := by
    rw [commutator_eq_closure]
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨a, b, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_commute.2 (Commute.all _ _)
  have h0 : φ twist = 1 := MonoidHom.mem_ker.1 (hker (gamma_two ▸ h))
  have h1 := hφ 1 ⟨BraidGroup.σ ⟨0, by norm_num⟩ ^ 2, σ_sq_mem _⟩
  rw [show of 1 ⟨BraidGroup.σ ⟨0, by norm_num⟩ ^ 2, σ_sq_mem _⟩ = twist from rfl, h0] at h1
  have h2 := congrArg Multiplicative.toAdd h1
  simp at h2

/-- The lower central series of `P_∞` does not stop at its first term. -/
theorem gamma_two_ne_top : gamma 2 ≠ ⊤ := fun h =>
  twist_not_mem_gamma_two (h ▸ Subgroup.mem_top _)



/-! ### The short-circuit closure -/

/-- Being the short-circuit closure of a given element only depends on the isotopy class of the
knot. -/
theorem isShortCircuitClosure_of_isotopic {x : InfinitePureBraidGroup}
    {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsShortCircuitClosure x K) (hK : K.IsotopicB K') : IsShortCircuitClosure x K' := by
  obtain ⟨k, w, hw, hx, K₀, h₀, hpos⟩ := h
  exact ⟨k, w, hw, hx, K₀, h₀.trans hK, hpos⟩

/-- A knot in short-circuit position for a pure word is the short-circuit closure of the braid
of the word. -/
theorem isShortCircuitClosure_of_inPosition {k : ℕ} (w : List (Fin (2 * k + 1 - 1) × Bool))
    (hw : BraidGroup.mk (2 * k + 1) (FreeGroup.mk w) ∈ PureBraidGroup (2 * k + 1))
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : InPosition w K) :
    IsShortCircuitClosure (of k ⟨BraidGroup.mk (2 * k + 1) (FreeGroup.mk w), hw⟩) K :=
  ⟨k, w, hw, rfl, K, Link.IsotopicB.refl K, h⟩

/-- A knot in short-circuit position contains the geometric braid of the word. -/
theorem geometricBraid_subset_carrier {k : ℕ} {w : List (Fin (2 * k + 1 - 1) × Bool)}
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : InPosition w K) : geometricBraid w ⊆ K.carrier := by
  rw [← h.1]
  exact Set.inter_subset_left

/-- A knot in short-circuit position passes through the top ends `(j, 0, 1)` of the strands. -/
theorem top_mem_carrier {k : ℕ} {w : List (Fin (2 * k + 1 - 1) × Bool)}
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : InPosition w K) (j : Fin (2 * k + 1)) :
    !₂[(j.val : ℝ), 0, 1] ∈ K.carrier :=
  geometricBraid_subset_carrier h (top_mem_geometricBraid w j)

/-- The geometric braid of a word lies in the box of the braids on as many strands. -/
theorem geometricBraid_subset_braidBox {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    geometricBraid w ⊆ braidBox n := by
  intro p hp
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := geometricBraid_subset_box hp
  rw [abs_le] at h3
  refine ⟨by linarith, by linarith, by linarith [h3.1], by linarith [h3.2], h4, h5⟩

/-- A knot in short-circuit position lies in the plane of the picture outside the thin slab
around it that contains the braid: its second coordinate is at most `1 / 2` in absolute value. -/
theorem abs_apply_one_le {k : ℕ} {w : List (Fin (2 * k + 1 - 1) × Bool)}
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : InPosition w K) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ K.carrier) :
    |p 1| ≤ 1 / 2 := by
  by_cases hb : p ∈ braidBox (2 * k + 1)
  · have hp' : p ∈ geometricBraid w := by rw [← h.1]; exact ⟨hp, hb⟩
    exact (geometricBraid_subset_box hp').2.1
  · rw [h.2.1 p hp hb]; norm_num

/-! ### γ_n-equivalence -/

/-- γ_n-equivalence is symmetric. -/
theorem gammaEquivalent_symm {n : ℕ}
    {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : GammaEquivalent n K₁ K₂) : GammaEquivalent n K₂ K₁ := by
  obtain ⟨x₁, x₂, h₁, h₂, hx⟩ := h
  refine ⟨x₂, x₁, h₂, h₁, ?_⟩
  have := (gamma n).inv_mem hx
  rwa [mul_inv_rev, inv_inv] at this

/-- γ_m-equivalent knots are γ_n-equivalent for every `n ≤ m`. -/
theorem gammaEquivalent_of_le {m n : ℕ} (hnm : n ≤ m)
    {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : GammaEquivalent m K₁ K₂) : GammaEquivalent n K₁ K₂ := by
  obtain ⟨x₁, x₂, h₁, h₂, hx⟩ := h
  exact ⟨x₁, x₂, h₁, h₂,
    (⊤ : Subgroup InfinitePureBraidGroup).lowerCentralSeries_antitone
      (Nat.sub_le_sub_right hnm 1) hx⟩

/-- Two knots are γ_1-equivalent as soon as both are short-circuit closures. -/
theorem gammaEquivalent_one_iff
    {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    GammaEquivalent 1 K₁ K₂ ↔
      (∃ x, IsShortCircuitClosure x K₁) ∧ ∃ x, IsShortCircuitClosure x K₂ := by
  constructor
  · rintro ⟨x₁, x₂, h₁, h₂, -⟩
    exact ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩⟩
  · rintro ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩⟩
    exact ⟨x₁, x₂, h₁, h₂, Subgroup.mem_top _⟩

/-- For `n = 0` the relation is the one for `n = 1`. -/
theorem gammaEquivalent_zero_iff
    {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    GammaEquivalent 0 K₁ K₂ ↔ GammaEquivalent 1 K₁ K₂ :=
  Iff.rfl

/-- γ_n-equivalence only depends on the isotopy classes of the two knots. -/
theorem gammaEquivalent_of_isotopic {n : ℕ}
    {K₁ K₂ K₁' K₂' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : GammaEquivalent n K₁ K₂) (h₁ : K₁.IsotopicB K₁') (h₂ : K₂.IsotopicB K₂') :
    GammaEquivalent n K₁' K₂' := by
  obtain ⟨x₁, x₂, hx₁, hx₂, hx⟩ := h
  exact ⟨x₁, x₂, isShortCircuitClosure_of_isotopic hx₁ h₁,
    isShortCircuitClosure_of_isotopic hx₂ h₂, hx⟩

/-- A short-circuit closure is γ_n-equivalent to itself, for every `n`. -/
theorem gammaEquivalent_self {x : InfinitePureBraidGroup}
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsShortCircuitClosure x K) (n : ℕ) : GammaEquivalent n K K :=
  ⟨x, x, h, h, by rw [mul_inv_cancel]; exact (gamma n).one_mem⟩

/-- The closures of two elements that differ by a commutator are γ_2-equivalent. -/
theorem gammaEquivalent_two_of_commutator {x a b : InfinitePureBraidGroup}
    {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : IsShortCircuitClosure (⁅a, b⁆ * x) K₁) (h₂ : IsShortCircuitClosure x K₂) :
    GammaEquivalent 2 K₁ K₂ := by
  refine ⟨_, _, h₁, h₂, ?_⟩
  rw [mul_inv_cancel_right]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)


/-! ### Examples -/

/-- The knot made of one straight strand and of a planar arc is in short-circuit position for
the empty word on one strand. -/
theorem inPosition_witness :
    InPosition ([] : List (Fin (2 * 0 + 1 - 1) × Bool)) ShortCircuitWitness.dKnot := by
  refine ⟨ShortCircuitWitness.dKnot_carrier_inter_braidBox, ?_, ?_, ?_, ?_⟩
  · intro p hp _
    obtain ⟨i, t, rfl⟩ := Link.mem_carrier.1 hp
    exact ShortCircuitWitness.dKnot_apply_one i t
  · intro j hj
    exact absurd hj (Nat.not_lt_zero j)
  · intro j hj
    exact absurd hj (Nat.not_lt_zero j)
  · have h := ShortCircuitWitness.dKnot_runs
    simpa [RunsOutside] using h

/-- Running outside the box is about the arc between the two parameters: the same knot does not
run outside the box from the bottom end of its strand back to this end, because on the way it
goes through the strand. -/
theorem not_runsOutside_bottom_bottom :
    ¬ RunsOutside ShortCircuitWitness.dKnot (braidBox (2 * 0 + 1)) !₂[(0 : ℝ), 0, 0]
      !₂[(0 : ℝ), 0, 0] :=
  ShortCircuitWitness.dKnot_not_runs

/-- The short-circuit closure of the unit of `P_∞` is the unknot: the knot made of one straight
strand and of an arc in the plane of the picture that joins its two ends is trivial. -/
theorem isShortCircuitClosure_one_unknot : IsShortCircuitClosure 1 unknot := by
  have hw : BraidGroup.mk (2 * 0 + 1) (FreeGroup.mk ([] : List (Fin (2 * 0 + 1 - 1) × Bool))) ∈
      PureBraidGroup (2 * 0 + 1) := by
    rw [← FreeGroup.one_eq_mk, map_one]
    exact (PureBraidGroup (2 * 0 + 1)).one_mem
  exact ⟨0, [], hw, of_zero _, ShortCircuitWitness.dKnot,
    ShortCircuitWitness.dKnot_isotopic_unknot, inPosition_witness⟩

/-- The unknot is γ_n-equivalent to itself, for every `n`. -/
theorem gammaEquivalent_unknot (n : ℕ) : GammaEquivalent n unknot unknot :=
  gammaEquivalent_self isShortCircuitClosure_one_unknot n

/-- The unit circle of the horizontal plane is not in short-circuit position, for any word: it
does not pass through the top end of the first strand. -/
theorem not_inPosition_unknot {k : ℕ} (w : List (Fin (2 * k + 1 - 1) × Bool)) :
    ¬ InPosition w unknot := by
  intro h
  have h1 := top_mem_carrier h ⟨0, by omega⟩
  obtain ⟨i, t, ht⟩ := Link.mem_carrier.1 h1
  have h2 : (unknot i t) 2 = 1 := by rw [ht]; rfl
  have h3 : (unknot i t) 2 = 0 := rfl
  rw [h3] at h2
  exact zero_ne_one h2

/-! ### Examples on three strands -/

/-- The serpentine closure of a word on three strands that does not permute the strands is in
short-circuit position for this word: inside the box it is the geometric braid of the word, and
outside it runs in the plane of the picture from the bottom of the first strand to the bottom of
the second, from the top of the second to the top of the third, and from the bottom of the third
around the box to the top of the first. -/
theorem inPosition_serpentine (w : List (Fin (2 * 1 + 1 - 1) × Bool))
    (hw : strandPerm w = 1) : InPosition w (Serpentine.serpentine w hw) := by
  refine ⟨Serpentine.serpentine_carrier_inter_braidBox w hw, ?_, ?_, ?_, ?_⟩
  · intro p hp hbox
    obtain ⟨i, t, rfl⟩ := Link.mem_carrier.1 hp
    exact Serpentine.curve_apply_one_of_notMem hw hbox
  · intro j hj
    obtain rfl : j = 0 := by omega
    have h := Serpentine.serpentine_arc_top w hw
    simpa [RunsOutside] using h
  · intro j hj
    obtain rfl : j = 0 := by omega
    have h := Serpentine.serpentine_arc_bottom w hw
    simpa [RunsOutside] using h
  · have h := Serpentine.serpentine_arc_back w hw
    simpa [RunsOutside] using h

/-- The serpentine closure of a word on three strands whose braid is pure is the short-circuit
closure of this braid. -/
theorem isShortCircuitClosure_serpentine (w : List (Fin (2 * 1 + 1 - 1) × Bool))
    (hw : BraidGroup.mk (2 * 1 + 1) (FreeGroup.mk w) ∈ PureBraidGroup (2 * 1 + 1)) :
    IsShortCircuitClosure (of 1 ⟨BraidGroup.mk (2 * 1 + 1) (FreeGroup.mk w), hw⟩)
      (Serpentine.serpentine w (Serpentine.strandPerm_eq_one_of_mem hw)) :=
  isShortCircuitClosure_of_inPosition w hw (inPosition_serpentine w _)

/-- The unit of `P_∞` is also given by the trivial braid on three strands, and the serpentine
closure of the empty word, three straight strands joined in turn, is a short-circuit closure of
the unit. -/
theorem isShortCircuitClosure_one_serpentine :
    IsShortCircuitClosure 1 (Serpentine.serpentine [] strandPerm_nil) := by
  have hw : BraidGroup.mk (2 * 1 + 1) (FreeGroup.mk ([] : List (Fin (2 * 1 + 1 - 1) × Bool))) ∈
      PureBraidGroup (2 * 1 + 1) := by
    rw [← FreeGroup.one_eq_mk, map_one]
    exact (PureBraidGroup (2 * 1 + 1)).one_mem
  have h := isShortCircuitClosure_serpentine [] hw
  have e : of 1 ⟨BraidGroup.mk (2 * 1 + 1)
      (FreeGroup.mk ([] : List (Fin (2 * 1 + 1 - 1) × Bool))), hw⟩ = 1 := by
    have : (⟨BraidGroup.mk (2 * 1 + 1) (FreeGroup.mk ([] : List (Fin (2 * 1 + 1 - 1) × Bool))),
        hw⟩ : ↥(PureBraidGroup (2 * 1 + 1))) = 1 := by
      apply Subtype.ext
      show BraidGroup.mk (2 * 1 + 1) (FreeGroup.mk []) = 1
      rw [← FreeGroup.one_eq_mk, map_one]
    rw [this, map_one]
  rw [e] at h
  exact h

/-- The word of the commutator of the full twists of the first two and of the last two of three
strands. -/
def commutatorWord : List (Fin (2 * 1 + 1 - 1) × Bool) :=
  [(0, true), (0, true), (1, true), (1, true), (0, false), (0, false), (1, false), (1, false)]

/-- The braid of the commutator word is the commutator of the two full twists. -/
theorem mk_commutatorWord :
    BraidGroup.mk (2 * 1 + 1) (FreeGroup.mk commutatorWord) =
      ⁅BraidGroup.σ (0 : Fin (2 * 1 + 1 - 1)) ^ 2, BraidGroup.σ (1 : Fin (2 * 1 + 1 - 1)) ^ 2⁆ := by
  have e : FreeGroup.mk commutatorWord =
      ⁅(FreeGroup.of (0 : Fin (2 * 1 + 1 - 1))) ^ 2,
        (FreeGroup.of (1 : Fin (2 * 1 + 1 - 1))) ^ 2⁆ := by
    rfl
  rw [e, map_commutatorElement, map_pow, map_pow, BraidGroup.mk_of, BraidGroup.mk_of]

/-- The commutator word does not permute the strands. -/
theorem strandPerm_commutatorWord : strandPerm commutatorWord = 1 := by
  decide

/-- The commutator word gives a pure braid. -/
theorem mk_commutatorWord_mem :
    BraidGroup.mk (2 * 1 + 1) (FreeGroup.mk commutatorWord) ∈ PureBraidGroup (2 * 1 + 1) := by
  rw [mk_commutatorWord, commutatorElement_def]
  have h0 := σ_sq_mem (0 : Fin (2 * 1 + 1 - 1))
  have h1 := σ_sq_mem (1 : Fin (2 * 1 + 1 - 1))
  exact mul_mem (mul_mem (mul_mem h0 h1) (inv_mem h0)) (inv_mem h1)

/-- Two knots that are γ_2-equivalent: the serpentine closure of the commutator of two full
twists on three strands and the serpentine closure of the trivial braid. -/
theorem gammaEquivalent_two_serpentine :
    GammaEquivalent 2
      (Serpentine.serpentine commutatorWord
        (Serpentine.strandPerm_eq_one_of_mem mk_commutatorWord_mem))
      (Serpentine.serpentine [] strandPerm_nil) := by
  refine ⟨_, 1, isShortCircuitClosure_serpentine commutatorWord mk_commutatorWord_mem,
    isShortCircuitClosure_one_serpentine, ?_⟩
  rw [inv_one, mul_one]
  have e : (⟨BraidGroup.mk (2 * 1 + 1) (FreeGroup.mk commutatorWord), mk_commutatorWord_mem⟩ :
      ↥(PureBraidGroup (2 * 1 + 1))) =
      ⁅(⟨BraidGroup.σ (0 : Fin (2 * 1 + 1 - 1)) ^ 2, σ_sq_mem _⟩ : ↥(PureBraidGroup (2 * 1 + 1))),
        ⟨BraidGroup.σ (1 : Fin (2 * 1 + 1 - 1)) ^ 2, σ_sq_mem _⟩⁆ :=
    Subtype.ext mk_commutatorWord
  rw [e, map_commutatorElement]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- Adding two straight strands does not change the closure: the closure of the trivial braid on
three strands is the unknot, as is the closure of the trivial braid on one strand. -/
theorem isotopic_unknot_of_isShortCircuitClosure_one_serpentine :
    (Serpentine.serpentine [] strandPerm_nil).IsotopicB unknot ∧
      IsShortCircuitClosure 1 (Serpentine.serpentine [] strandPerm_nil) ∧
      IsShortCircuitClosure 1 unknot :=
  ⟨Serpentine.serpentine_nil_isotopic_unknot, isShortCircuitClosure_one_serpentine,
    isShortCircuitClosure_of_isotopic isShortCircuitClosure_one_serpentine
      Serpentine.serpentine_nil_isotopic_unknot⟩

/-- The closure of the commutator of two full twists on three strands is γ_2-equivalent to the
unknot. -/
theorem gammaEquivalent_two_serpentine_unknot :
    GammaEquivalent 2
      (Serpentine.serpentine commutatorWord
        (Serpentine.strandPerm_eq_one_of_mem mk_commutatorWord_mem)) unknot :=
  gammaEquivalent_of_isotopic gammaEquivalent_two_serpentine (Link.IsotopicB.refl _)
    Serpentine.serpentine_nil_isotopic_unknot

/-- The class in `P_∞` of the commutator of two full twists on three strands is not the unit. -/
theorem of_commutatorWord_ne_one :
    of 1 ⟨BraidGroup.mk (2 * 1 + 1) (FreeGroup.mk commutatorWord), mk_commutatorWord_mem⟩ ≠ 1 := by
  intro h
  rw [← map_one (of 1)] at h
  have h1 := congrArg Subtype.val (of_injective 1 h)
  exact BraidGroup.commutator_σ_sq_ne_one (mk_commutatorWord.symm.trans h1)

/-- The class in `P_∞` of the commutator of two full twists on three strands lies in `γ_2`. -/
theorem of_commutatorWord_mem_gamma_two :
    of 1 ⟨BraidGroup.mk (2 * 1 + 1) (FreeGroup.mk commutatorWord), mk_commutatorWord_mem⟩ ∈
      gamma 2 := by
  have e : (⟨BraidGroup.mk (2 * 1 + 1) (FreeGroup.mk commutatorWord), mk_commutatorWord_mem⟩ :
      ↥(PureBraidGroup (2 * 1 + 1))) =
      ⁅(⟨BraidGroup.σ (0 : Fin (2 * 1 + 1 - 1)) ^ 2, σ_sq_mem _⟩ : ↥(PureBraidGroup (2 * 1 + 1))),
        ⟨BraidGroup.σ (1 : Fin (2 * 1 + 1 - 1)) ^ 2, σ_sq_mem _⟩⁆ :=
    Subtype.ext mk_commutatorWord
  rw [e, map_commutatorElement]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- The γ_2-equivalence of the closure of the commutator of two full twists with the unknot is
witnessed by two different elements of `P_∞`: a non-trivial element of `γ_2`, of which the first
knot is the short-circuit closure, and the unit, of which the unknot is the short-circuit
closure. -/
theorem exists_ne_one_mem_gamma_two_isShortCircuitClosure :
    ∃ x : InfinitePureBraidGroup, x ≠ 1 ∧ x ∈ gamma 2 ∧
      IsShortCircuitClosure x (Serpentine.serpentine commutatorWord
        (Serpentine.strandPerm_eq_one_of_mem mk_commutatorWord_mem)) ∧
      IsShortCircuitClosure 1 unknot :=
  ⟨_, of_commutatorWord_ne_one, of_commutatorWord_mem_gamma_two,
    isShortCircuitClosure_serpentine commutatorWord mk_commutatorWord_mem,
    isShortCircuitClosure_one_unknot⟩

/-! ### The closure of the unit, and the choice of the word -/

/-- The knot in short-circuit position does not depend, up to isotopy, on the word chosen for the
braid: a knot in short-circuit position for a word is isotopic to a knot in short-circuit position
for any other word of the same braid. -/
theorem exists_inPosition_of_mk_eq {k : ℕ}
    {w w' : List (Fin (2 * k + 1 - 1) × Bool)}
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : InPosition w K)
    (h : BraidGroup.mk (2 * k + 1) (FreeGroup.mk w) =
      BraidGroup.mk (2 * k + 1) (FreeGroup.mk w')) :
    ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ InPosition w' K' :=
  hK.exists_isotopic_of_mk_eq h

/-- The short-circuit closure of the unit of `P_∞` is unique: every knot made of the geometric
braid of a word of the trivial braid, on any odd number of strands, and of closing arcs in the
plane of the picture is trivial. -/
theorem isotopic_unknot_of_isShortCircuitClosure_one
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsShortCircuitClosure 1 K) : K.IsotopicB unknot := by
  obtain ⟨k, w, hw, hx, K', hiso, hpos⟩ := h
  have h1 : BraidGroup.mk (2 * k + 1) (FreeGroup.mk w) = 1 := by
    rw [← map_one (of k)] at hx
    exact congrArg Subtype.val (of_injective k hx)
  exact hiso.symm.trans (isotopic_unknot_of_mk_eq_one hpos.1 hpos.2.1 h1)

/-- The knots whose short-circuit closure is the unit of `P_∞` are exactly the trivial knots. -/
theorem isShortCircuitClosure_one_iff
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    IsShortCircuitClosure 1 K ↔ K.IsotopicB unknot :=
  ⟨isotopic_unknot_of_isShortCircuitClosure_one,
    fun h => isShortCircuitClosure_of_isotopic isShortCircuitClosure_one_unknot h.symm⟩

/-- The trefoil is not the short-circuit closure of the unit of `P_∞`. -/
theorem not_isShortCircuitClosure_one_leftTrefoil : ¬ IsShortCircuitClosure 1 leftTrefoil :=
  fun h => not_isotopic_leftTrefoil_unknot (isotopic_unknot_of_isShortCircuitClosure_one h)

/-- The mirror image of the trefoil is not the short-circuit closure of the unit of `P_∞`
either. -/
theorem not_isShortCircuitClosure_one_rightTrefoil : ¬ IsShortCircuitClosure 1 rightTrefoil :=
  fun h => not_isotopic_rightTrefoil_unknot (isotopic_unknot_of_isShortCircuitClosure_one h)

/-- Two closures of the unit of `P_∞` are isotopic: at the unit the short-circuit closure is
single-valued. -/
theorem isotopic_of_isShortCircuitClosure_one
    {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : IsShortCircuitClosure 1 K₁) (h₂ : IsShortCircuitClosure 1 K₂) : K₁.IsotopicB K₂ :=
  (isotopic_unknot_of_isShortCircuitClosure_one h₁).trans
    (isotopic_unknot_of_isShortCircuitClosure_one h₂).symm

/-- An element of `P_∞` whose short-circuit closure is the trefoil is not the unit. -/
theorem ne_one_of_isShortCircuitClosure_leftTrefoil {x : InfinitePureBraidGroup}
    (h : IsShortCircuitClosure x leftTrefoil) : x ≠ 1 := by
  rintro rfl
  exact not_isShortCircuitClosure_one_leftTrefoil h

/-! ### A full twist of the two strands joined at the bottom -/

/-- A full twist of the first two of three strands, which the closure joins at the bottom, can be
undone below a word: the serpentine closure of a word followed by the twist is isotopic to a knot
in short-circuit position for the word alone. -/
theorem exists_inPosition_append_twistWord (w : List (Fin (2 * 1 + 1 - 1) × Bool))
    (ε : Bool) (hw : strandPerm w = 1) (hw' : strandPerm (w ++ Serpentine.twistWord ε) = 1) :
    ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (Serpentine.serpentine (w ++ Serpentine.twistWord ε) hw').IsotopicB K ∧
        InPosition w K := by
  obtain ⟨K, hiso, hbox, hplane, hout, hfix⟩ :=
    Serpentine.exists_isotopic_serpentine_append_twistWord w ε hw hw'
  have hruns : ∀ a b : EuclideanSpace ℝ (Fin 3), (a 2 = 0 ∨ a 2 = 1) → (b 2 = 0 ∨ b 2 = 1) →
      (∃ s t : ℝ, s < t ∧ Serpentine.serpentine (w ++ Serpentine.twistWord ε) hw' 0 s = a ∧
        Serpentine.serpentine (w ++ Serpentine.twistWord ε) hw' 0 t = b ∧
        ∀ u ∈ Set.Ioo s t,
          Serpentine.serpentine (w ++ Serpentine.twistWord ε) hw' 0 u ∉ braidBox 3) →
      RunsOutside K (braidBox (2 * 1 + 1)) a b := by
    rintro a b ha hb ⟨s, t, hst, hs, ht, hu⟩
    simp only [Serpentine.serpentine_apply] at hs ht hu
    have hzs : Serpentine.height (Real.sin s) = 0 ∨ Serpentine.height (Real.sin s) = 1 := by
      rw [← Serpentine.curve_apply_two (w ++ Serpentine.twistWord ε) s, hs]
      exact ha
    have hzt : Serpentine.height (Real.sin t) = 0 ∨ Serpentine.height (Real.sin t) = 1 := by
      rw [← Serpentine.curve_apply_two (w ++ Serpentine.twistWord ε) t, ht]
      exact hb
    refine ⟨s, t, hst, ?_, ?_, fun u hu' => ?_⟩
    · rw [hfix s hzs, hs]
    · rw [hfix t hzt, ht]
    · rw [hout u (hu u hu')]
      exact hu u hu'
  refine ⟨K, hiso, hbox, hplane, ?_, ?_, ?_⟩
  · intro j hj
    obtain rfl : j = 0 := by omega
    have h := hruns _ _ (Or.inr (by simp)) (Or.inr (by simp))
      (Serpentine.serpentine_arc_top (w ++ Serpentine.twistWord ε) hw')
    simpa using h
  · intro j hj
    obtain rfl : j = 0 := by omega
    have h := hruns _ _ (Or.inl (by simp)) (Or.inl (by simp))
      (Serpentine.serpentine_arc_bottom (w ++ Serpentine.twistWord ε) hw')
    simpa using h
  · have h := hruns _ _ (Or.inl (by simp)) (Or.inr (by simp))
      (Serpentine.serpentine_arc_back (w ++ Serpentine.twistWord ε) hw')
    simpa using h

/-- The braid of a word followed by the word of the full twist is the product of the braid of the
word and of the square of the first generator. -/
theorem mk_append_twistWord (w : List (Fin (2 * 1 + 1 - 1) × Bool)) :
    BraidGroup.mk (2 * 1 + 1) (FreeGroup.mk (w ++ Serpentine.twistWord true)) =
      BraidGroup.mk (2 * 1 + 1) (FreeGroup.mk w) *
        BraidGroup.σ (0 : Fin (2 * 1 + 1 - 1)) ^ 2 := by
  have e : FreeGroup.mk (w ++ Serpentine.twistWord true) =
      FreeGroup.mk w * (FreeGroup.of (0 : Fin (2 * 1 + 1 - 1))) ^ 2 := by
    rw [← FreeGroup.mul_mk]
    rfl
  rw [e, map_mul, map_pow, BraidGroup.mk_of]

/-- **Multiplying on the right by the full twist of the two strands joined at the bottom does not
change the closure.** For every pure braid `x` on three strands there is a knot that is the
short-circuit closure both of `x` and of the product of `x` and the full twist of the first two
strands. -/
theorem exists_isShortCircuitClosure_mul_twist (w : List (Fin (2 * 1 + 1 - 1) × Bool))
    (hw : BraidGroup.mk (2 * 1 + 1) (FreeGroup.mk w) ∈ PureBraidGroup (2 * 1 + 1)) :
    ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsShortCircuitClosure (of 1 ⟨BraidGroup.mk (2 * 1 + 1) (FreeGroup.mk w), hw⟩) K ∧
        IsShortCircuitClosure
          (of 1 ⟨BraidGroup.mk (2 * 1 + 1) (FreeGroup.mk w), hw⟩ * twist) K := by
  have hmem : BraidGroup.mk (2 * 1 + 1) (FreeGroup.mk (w ++ Serpentine.twistWord true)) ∈
      PureBraidGroup (2 * 1 + 1) := by
    rw [mk_append_twistWord]
    exact mul_mem hw (σ_sq_mem _)
  have hw1 := Serpentine.strandPerm_eq_one_of_mem hw
  have hw2 := Serpentine.strandPerm_eq_one_of_mem hmem
  obtain ⟨K, hiso, hpos⟩ := exists_inPosition_append_twistWord w true hw1 hw2
  refine ⟨K, isShortCircuitClosure_of_inPosition w hw hpos, ?_⟩
  have h := isShortCircuitClosure_of_isotopic
    (isShortCircuitClosure_serpentine (w ++ Serpentine.twistWord true) hmem) hiso
  have e : of 1 ⟨BraidGroup.mk (2 * 1 + 1) (FreeGroup.mk (w ++ Serpentine.twistWord true)),
      hmem⟩ = of 1 ⟨BraidGroup.mk (2 * 1 + 1) (FreeGroup.mk w), hw⟩ * twist := by
    rw [twist, ← map_mul]
    exact congrArg (of 1) (Subtype.ext (mk_append_twistWord w))
  rwa [e] at h

/-- The short-circuit closure of the full twist of the first two of three strands is the unknot:
the closure joins these two strands at the bottom, and the twist is undone by turning the arc
that joins them. -/
theorem isShortCircuitClosure_twist_unknot : IsShortCircuitClosure twist unknot := by
  have hw : BraidGroup.mk (2 * 1 + 1) (FreeGroup.mk ([] : List (Fin (2 * 1 + 1 - 1) × Bool))) ∈
      PureBraidGroup (2 * 1 + 1) := by
    rw [← FreeGroup.one_eq_mk, map_one]
    exact (PureBraidGroup (2 * 1 + 1)).one_mem
  obtain ⟨K, h1, h2⟩ := exists_isShortCircuitClosure_mul_twist [] hw
  have e : of 1 ⟨BraidGroup.mk (2 * 1 + 1)
      (FreeGroup.mk ([] : List (Fin (2 * 1 + 1 - 1) × Bool))), hw⟩ = 1 := by
    have : (⟨BraidGroup.mk (2 * 1 + 1) (FreeGroup.mk ([] : List (Fin (2 * 1 + 1 - 1) × Bool))),
        hw⟩ : ↥(PureBraidGroup (2 * 1 + 1))) = 1 := by
      apply Subtype.ext
      show BraidGroup.mk (2 * 1 + 1) (FreeGroup.mk []) = 1
      rw [← FreeGroup.one_eq_mk, map_one]
    rw [this, map_one]
  rw [e] at h1
  rw [e, one_mul] at h2
  exact isShortCircuitClosure_of_isotopic h2 (isotopic_unknot_of_isShortCircuitClosure_one h1)

/-- The short-circuit closure is not injective: the full twist of two strands and the unit of
`P_∞` are different elements, and the unknot is the closure of both. -/
theorem twist_ne_one_and_isShortCircuitClosure_unknot :
    twist ≠ 1 ∧ IsShortCircuitClosure twist unknot ∧ IsShortCircuitClosure 1 unknot :=
  ⟨twist_ne_one, isShortCircuitClosure_twist_unknot, isShortCircuitClosure_one_unknot⟩

/-- The two elements of `P_∞` in the definition of γ_n-equivalence are not determined by the two
knots: the unknot is the closure of the full twist and of the unit, whose quotient is not in
`γ_2 P_∞`, while it is γ_2-equivalent to itself through the unit taken twice. -/
theorem exists_isShortCircuitClosure_unknot_not_mem_gamma_two :
    ∃ x₁ x₂ : InfinitePureBraidGroup, IsShortCircuitClosure x₁ unknot ∧
      IsShortCircuitClosure x₂ unknot ∧ x₁ * x₂⁻¹ ∉ gamma 2 ∧ GammaEquivalent 2 unknot unknot :=
  ⟨twist, 1, isShortCircuitClosure_twist_unknot, isShortCircuitClosure_one_unknot,
    by rw [inv_one, mul_one]; exact twist_not_mem_gamma_two, gammaEquivalent_unknot 2⟩

/-! ### A knot that leaves the plane of the picture -/

/-- The serpentine closure of the empty word on three strands, with its way back pushed out of the
plane of the picture, satisfies every condition of the short-circuit position but one: it meets
the box exactly in the trivial braid, and outside the box it runs between the ends of the strands
as the serpentine closure does. -/
theorem pushed_carrier_inter_and_runsOutside :
    Serpentine.pushed.carrier ∩ braidBox (2 * 1 + 1) =
        geometricBraid ([] : List (Fin (2 * 1 + 1 - 1) × Bool)) ∧
      RunsOutside Serpentine.pushed (braidBox (2 * 1 + 1)) !₂[(1 : ℝ), 0, 1] !₂[(2 : ℝ), 0, 1] ∧
      RunsOutside Serpentine.pushed (braidBox (2 * 1 + 1)) !₂[(0 : ℝ), 0, 0] !₂[(1 : ℝ), 0, 0] ∧
      RunsOutside Serpentine.pushed (braidBox (2 * 1 + 1)) !₂[(2 : ℝ), 0, 0] !₂[(0 : ℝ), 0, 1] := by
  have hbox : ∀ x z : ℝ, -1 / 2 ≤ x → x ≤ 5 / 2 → 0 ≤ z → z ≤ 1 →
      (!₂[x, 0, z] : EuclideanSpace ℝ (Fin 3)) ∈ braidBox 3 := fun x z h1 h2 h3 h4 =>
    Serpentine.mem_braidBox_three.2 ⟨h1, h2, by norm_num, by norm_num, h3, h4⟩
  exact ⟨Serpentine.pushed_carrier_inter_braidBox,
    Serpentine.pushed_runs (hbox 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (hbox 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (Serpentine.serpentine_arc_top [] strandPerm_nil),
    Serpentine.pushed_runs (hbox 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (hbox 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (Serpentine.serpentine_arc_bottom [] strandPerm_nil),
    Serpentine.pushed_runs (hbox 2 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (hbox 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (Serpentine.serpentine_arc_back [] strandPerm_nil)⟩

/-- The plane of the picture is part of the short-circuit position: the pushed serpentine is not
in short-circuit position for the empty word, because it passes through the point
`(3, 1, 1 / 2)`, which lies outside the box and outside the plane. -/
theorem not_inPosition_pushed :
    ¬ InPosition ([] : List (Fin (2 * 1 + 1 - 1) × Bool)) Serpentine.pushed := by
  intro h
  have h1 := h.2.1 _ Serpentine.mem_pushed_carrier (fun hb => by
    have h2 := (Serpentine.mem_braidBox_three.1 hb).2.1
    norm_num at h2)
  norm_num at h1

/-! ### The direction of the closure -/

/-- **The direction of the closure**: a knot in short-circuit position for a word of a pure braid
runs down the strands with an even number. On the strand `2 * j` it goes along the geometric
braid from the top end of the strand to its bottom end, and its height decreases. In particular
it runs down the first strand. -/
theorem exists_strictAntiOn_of_inPosition {k : ℕ} {w : List (Fin (2 * k + 1 - 1) × Bool)}
    (hw : BraidGroup.mk (2 * k + 1) (FreeGroup.mk w) ∈ PureBraidGroup (2 * k + 1))
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : InPosition w K) (j : ℕ) (hj : j ≤ k) :
    ∃ a b : ℝ, a < b ∧ (∀ t ∈ Set.Icc a b, K 0 t ∈ geometricBraid w) ∧
      K 0 a = !₂[(2 * j : ℝ), 0, 1] ∧ K 0 b = !₂[(2 * j : ℝ), 0, 0] ∧
        StrictAntiOn (fun t => K 0 t 2) (Set.Icc a b) := by
  have hpure : strandPerm w = 1 := by
    rw [strandPerm_eq_toPerm_inv, PureBraidGroup.mem_iff.1 hw, inv_one]
  obtain ⟨hbox, hplane, hT, hB, hback⟩ := h
  obtain ⟨a, b, htr⟩ := Traversal.exists_isTraversal hpure hbox hT hB hback
  have hj' : 2 * j < 2 * k + 1 := by omega
  have hjk : 2 * j ≤ 2 * k + 1 - 1 := by omega
  have hlt := htr.chain.lt (2 * j) hjk
  have hper := htr.chain.lt_period (2 * j) hjk
  have hon := htr.chain.on (2 * j) hj' hjk
  have hs := htr.chain.start (2 * j) hjk
  have he := htr.chain.stop (2 * j) hjk
  have htop : Traversal.point w ⟨2 * j, hj'⟩ 0 = !₂[(2 * j : ℝ), 0, 1] := by
    rw [Traversal.point_zero]
    simp
  have hbot : Traversal.point w ⟨2 * j, hj'⟩ 1 = !₂[(2 * j : ℝ), 0, 0] := by
    rw [Traversal.point_one, hpure]
    simp
  have haj : a (2 * j) ∈ Set.Icc (a (2 * j)) (b (2 * j)) := ⟨le_rfl, hlt.le⟩
  have hbj : b (2 * j) ∈ Set.Icc (a (2 * j)) (b (2 * j)) := ⟨hlt.le, le_rfl⟩
  have hev : Even (2 * j) := even_two_mul j
  rw [if_pos hev] at hs he
  have hanti := Traversal.strictAntiOn_height hlt hper hon hs he
  refine ⟨a (2 * j), b (2 * j), hlt, fun t ht => ?_, ?_, ?_, hanti⟩
  · rw [hon t ht]
    refine Traversal.point_mem_geometricBraid w _ ?_ ?_
    · have := hanti.antitoneOn haj ht ht.1
      simp only at this
      linarith
    · have := hanti.antitoneOn ht hbj ht.2
      simp only at this
      linarith
  · rw [hon _ haj, hs, sub_self, htop]
  · rw [hon _ hbj, he, sub_zero, hbot]

/-- A knot in short-circuit position for a word of a pure braid runs up the strands with an odd
number: on the strand `2 * j + 1` it goes along the geometric braid from the bottom end of the
strand to its top end, and its height increases. -/
theorem exists_strictMonoOn_of_inPosition {k : ℕ} {w : List (Fin (2 * k + 1 - 1) × Bool)}
    (hw : BraidGroup.mk (2 * k + 1) (FreeGroup.mk w) ∈ PureBraidGroup (2 * k + 1))
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : InPosition w K) (j : ℕ) (hj : j < k) :
    ∃ a b : ℝ, a < b ∧ (∀ t ∈ Set.Icc a b, K 0 t ∈ geometricBraid w) ∧
      K 0 a = !₂[(2 * j + 1 : ℝ), 0, 0] ∧ K 0 b = !₂[(2 * j + 1 : ℝ), 0, 1] ∧
        StrictMonoOn (fun t => K 0 t 2) (Set.Icc a b) := by
  have hpure : strandPerm w = 1 := by
    rw [strandPerm_eq_toPerm_inv, PureBraidGroup.mem_iff.1 hw, inv_one]
  obtain ⟨hbox, hplane, hT, hB, hback⟩ := h
  obtain ⟨a, b, htr⟩ := Traversal.exists_isTraversal hpure hbox hT hB hback
  have hj' : 2 * j + 1 < 2 * k + 1 := by omega
  have hjk : 2 * j + 1 ≤ 2 * k + 1 - 1 := by omega
  have hlt := htr.chain.lt (2 * j + 1) hjk
  have hper := htr.chain.lt_period (2 * j + 1) hjk
  have hon := htr.chain.on (2 * j + 1) hj' hjk
  have hs := htr.chain.start (2 * j + 1) hjk
  have he := htr.chain.stop (2 * j + 1) hjk
  have htop : Traversal.point w ⟨2 * j + 1, hj'⟩ 0 = !₂[(2 * j + 1 : ℝ), 0, 1] := by
    rw [Traversal.point_zero]
    simp
  have hbot : Traversal.point w ⟨2 * j + 1, hj'⟩ 1 = !₂[(2 * j + 1 : ℝ), 0, 0] := by
    rw [Traversal.point_one, hpure]
    simp
  have haj : a (2 * j + 1) ∈ Set.Icc (a (2 * j + 1)) (b (2 * j + 1)) := ⟨le_rfl, hlt.le⟩
  have hbj : b (2 * j + 1) ∈ Set.Icc (a (2 * j + 1)) (b (2 * j + 1)) := ⟨hlt.le, le_rfl⟩
  have hev : ¬ Even (2 * j + 1) := by
    rw [Nat.not_even_iff_odd]
    exact odd_two_mul_add_one j
  rw [if_neg hev] at hs he
  have hmono := Traversal.strictMonoOn_height hlt hper hon hs he
  refine ⟨a (2 * j + 1), b (2 * j + 1), hlt, fun t ht => ?_, ?_, ?_, hmono⟩
  · rw [hon t ht]
    refine Traversal.point_mem_geometricBraid w _ ?_ ?_
    · have := hmono.monotoneOn ht hbj ht.2
      simp only at this
      linarith
    · have := hmono.monotoneOn haj ht ht.1
      simp only at this
      linarith
  · rw [hon _ haj, hs, sub_zero, hbot]
  · rw [hon _ hbj, he, sub_self, htop]

/-! ### The closures of the commutator of two full twists -/

/-- The iterated stabilisations compose. -/
theorem stabiliseLE_stabiliseLE {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (x : ↥(PureBraidGroup (2 * i + 1))) :
    stabiliseLE hjk (stabiliseLE hij x) = stabiliseLE (hij.trans hjk) x :=
  DirectedSystem.map_map (f := fun _ _ h => ⇑(stabiliseLE h)) hij hjk x

/-- With straight strands added, the commutator of two full twists on three strands is the
commutator of the full twists of the first two and of the next two of `2 * k + 1` strands: the
braid of the same word. -/
theorem coe_stabiliseLE_commutatorWord {k : ℕ} (hk : 1 ≤ k) :
    (stabiliseLE hk ⟨BraidGroup.mk (2 * 1 + 1) (FreeGroup.mk commutatorWord),
        mk_commutatorWord_mem⟩ : BraidGroup (2 * k + 1)) =
      BraidGroup.mk (2 * k + 1)
        (FreeGroup.mk (CommutatorClosure.word (2 * k + 1) (by omega))) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [stabiliseLE_refl]
    rfl
  | succ m hm ih =>
    rw [stabiliseLE_succ hm, coe_stabilise, ih, BraidGroup.inclSucc_mk_mk,
      BraidGroup.inclSucc_mk_mk]
    rfl

/-- **The closure of a non-trivial element**: every short-circuit closure of the commutator of two
full twists on three strands is a non-trivial knot. The commutator may be given by any word of a
pure braid on any odd number of strands; the knot is isotopic to a knot in short-circuit position
for the commutator word on the same number of strands, which has a diagram with eight crossings
and a Fox colouring modulo `13` with several colours. -/
theorem not_isotopic_unknot_of_isShortCircuitClosure_commutatorWord
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsShortCircuitClosure
      (of 1 ⟨BraidGroup.mk (2 * 1 + 1) (FreeGroup.mk commutatorWord), mk_commutatorWord_mem⟩) K) :
    ¬ K.IsotopicB unknot := by
  obtain ⟨k, w, hw, hx, K', hiso, hpos⟩ := h
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact absurd (hx.symm.trans (of_zero _)) of_commutatorWord_ne_one
  · obtain ⟨m, hi, hj, hm⟩ := (of_eq_of_iff _ _).1 hx
    have h1 := stabiliseLE_stabiliseLE hk hi
      ⟨BraidGroup.mk (2 * 1 + 1) (FreeGroup.mk commutatorWord), mk_commutatorWord_mem⟩
    have h2 := stabiliseLE_injective hi (hm.trans h1.symm)
    have h3 : BraidGroup.mk (2 * k + 1) (FreeGroup.mk w) = BraidGroup.mk (2 * k + 1)
        (FreeGroup.mk (CommutatorClosure.word (2 * k + 1) (by omega))) :=
      (congrArg Subtype.val h2).trans (coe_stabiliseLE_commutatorWord hk)
    obtain ⟨K'', hiso', hpos'⟩ := exists_inPosition_of_mk_eq hpos h3
    intro hKu
    exact CommutatorClosure.not_isotopic_unknot _ hpos'.1 hpos'.2.1 hpos'.2.2.1 hpos'.2.2.2.1
      hpos'.2.2.2.2 (hiso'.symm.trans (hiso.trans hKu))

/-- The serpentine closure of the commutator of two full twists on three strands is a non-trivial
knot. -/
theorem not_isotopic_serpentine_commutatorWord_unknot :
    ¬ (Serpentine.serpentine commutatorWord
      (Serpentine.strandPerm_eq_one_of_mem mk_commutatorWord_mem)).IsotopicB unknot :=
  not_isotopic_unknot_of_isShortCircuitClosure_commutatorWord
    (isShortCircuitClosure_serpentine commutatorWord mk_commutatorWord_mem)

/-- The unknot is not a short-circuit closure of the commutator of two full twists: the closure
depends on the element of `P_∞`, also away from the unit. -/
theorem not_isShortCircuitClosure_commutatorWord_unknot :
    ¬ IsShortCircuitClosure
      (of 1 ⟨BraidGroup.mk (2 * 1 + 1) (FreeGroup.mk commutatorWord), mk_commutatorWord_mem⟩)
      unknot :=
  fun h => not_isotopic_unknot_of_isShortCircuitClosure_commutatorWord h (Link.IsotopicB.refl _)

/-- A closure of the commutator of two full twists and a closure of the unit are never isotopic:
the short-circuit closure tells the two elements of `P_∞` apart. -/
theorem not_isotopic_of_isShortCircuitClosure_commutatorWord_of_one
    {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : IsShortCircuitClosure
      (of 1 ⟨BraidGroup.mk (2 * 1 + 1) (FreeGroup.mk commutatorWord), mk_commutatorWord_mem⟩) K₁)
    (h₂ : IsShortCircuitClosure 1 K₂) : ¬ K₁.IsotopicB K₂ := fun h =>
  not_isotopic_unknot_of_isShortCircuitClosure_commutatorWord h₁
    (h.trans (isotopic_unknot_of_isShortCircuitClosure_one h₂))

/-- Two knots that are γ_2-equivalent and not isotopic: the closure of the commutator of two full
twists on three strands and the unknot. So γ_2-equivalence is coarser than isotopy. -/
theorem gammaEquivalent_two_and_not_isotopic :
    GammaEquivalent 2
        (Serpentine.serpentine commutatorWord
          (Serpentine.strandPerm_eq_one_of_mem mk_commutatorWord_mem)) unknot ∧
      ¬ (Serpentine.serpentine commutatorWord
        (Serpentine.strandPerm_eq_one_of_mem mk_commutatorWord_mem)).IsotopicB unknot :=
  ⟨gammaEquivalent_two_serpentine_unknot, not_isotopic_serpentine_commutatorWord_unknot⟩

/-- A short-circuit closure that is knotted: the commutator of two full twists on three strands
has a closure, and this closure is not the unknot. -/
theorem exists_isShortCircuitClosure_commutatorWord_not_isotopic_unknot :
    ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsShortCircuitClosure
        (of 1 ⟨BraidGroup.mk (2 * 1 + 1) (FreeGroup.mk commutatorWord), mk_commutatorWord_mem⟩) K ∧
      ¬ K.IsotopicB unknot :=
  ⟨_, isShortCircuitClosure_serpentine commutatorWord mk_commutatorWord_mem,
    not_isotopic_serpentine_commutatorWord_unknot⟩

/-- A knot that is γ_2-equivalent to the unknot without being the unknot. -/
theorem exists_gammaEquivalent_two_unknot_not_isotopic :
    ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      GammaEquivalent 2 K unknot ∧ ¬ K.IsotopicB unknot :=
  ⟨_, gammaEquivalent_two_and_not_isotopic⟩

/-! ### The diagrams of the closures, and Vassiliev invariants -/

/-- **The closure does not depend on the choices, for the diagrams.** Two short-circuit closures
of one element of `P_∞`, for any numbers of strands, any words of the braid and any closing arcs,
have a common diagram. -/
theorem exists_isDiagramOf_of_isShortCircuitClosure {x : InfinitePureBraidGroup}
    {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : IsShortCircuitClosure x K₁) (h₂ : IsShortCircuitClosure x K₂) :
    ∃ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOf o K₁ ∧ P.IsDiagramOf o K₂ :=
  h₁.exists_isDiagramOf h₂

/-- Two short-circuit closures of one element of `P_∞` have the same Jones polynomial, on all
their diagrams. -/
theorem jones_eq_of_isShortCircuitClosure {x : InfinitePureBraidGroup}
    {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : IsShortCircuitClosure x K₁) (h₂ : IsShortCircuitClosure x K₂)
    {D₁ D₂ : Diagram.PD} {o₁ : D₁.Orientation} {o₂ : D₂.Orientation}
    (hD₁ : D₁.IsDiagramOf o₁ K₁) (hD₂ : D₂.IsDiagramOf o₂ K₂) :
    LinkPoly.jones D₁ o₁ = LinkPoly.jones D₂ o₂ := by
  obtain ⟨P, o, hP1, hP2⟩ := h₁.exists_isDiagramOf h₂
  exact (LinkPoly.jones_eq_of_isDiagramOf hD₁ hP1).trans
    (LinkPoly.jones_eq_of_isDiagramOf hP2 hD₂)

/-- **γ_{d+1}-equivalent knots and the Jones polynomial.** Two γ_{d+1}-equivalent knots have the
same coefficient of `h ^ d` in the Jones polynomial at `t = e ^ h`, a Vassiliev invariant of
order at most `d`. -/
theorem coeff_jones_eq_of_gammaEquivalent {d : ℕ}
    {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : GammaEquivalent (d + 1) K₁ K₂)
    {D₁ D₂ : Diagram.PD} {o₁ : D₁.Orientation} {o₂ : D₂.Orientation}
    (hD₁ : D₁.IsDiagramOf o₁ K₁) (hD₂ : D₂.IsDiagramOf o₂ K₂) :
    PowerSeries.coeff d (LaurentPolynomial.expExpansion (1 / 2) (LinkPoly.jones D₁ o₁)) =
      PowerSeries.coeff d (LaurentPolynomial.expExpansion (1 / 2) (LinkPoly.jones D₂ o₂)) := by
  obtain ⟨v, hv, hval⟩ := Link.Sanity.exists_isVassilievOfOrderLE_jones d
  have e := h.eq_of_isVassilievOfOrderLE hv
    fun K K' P o hP hP' => (hval K P o hP).trans (hval K' P o hP').symm
  rwa [hval _ _ _ hD₁, hval _ _ _ hD₂] at e

/-- **Two knots that are not γ_n-equivalent**, for `n ≥ 3`: the unknot and the left-handed
trefoil. The coefficient of `h ^ 2` in the Jones polynomial at `t = e ^ h`, a Vassiliev invariant
of order at most `2`, is `0` on the first and `-3` on the second. -/
theorem not_gammaEquivalent_unknot_leftTrefoil {n : ℕ} (hn : 3 ≤ n) :
    ¬ GammaEquivalent n unknot leftTrefoil := by
  intro h
  obtain ⟨v, hv, hval, h0, h3, -⟩ := Link.Sanity.exists_isVassilievOfOrderLE_two_jones
  have e := (gammaEquivalent_of_le hn h).eq_of_isVassilievOfOrderLE hv
    fun K K' P o hP hP' => (hval K P o hP).trans (hval K' P o hP').symm
  rw [h0, h3] at e
  norm_num at e

/-- The two trefoils are not γ_n-equivalent for `n ≥ 4`: the coefficient of `h ^ 3` in the Jones
polynomial at `t = e ^ h`, a Vassiliev invariant of order at most `3`, is `6` on the left-handed
trefoil and `-6` on the right-handed one. -/
theorem not_gammaEquivalent_leftTrefoil_rightTrefoil {n : ℕ} (hn : 4 ≤ n) :
    ¬ GammaEquivalent n leftTrefoil rightTrefoil := by
  intro h
  obtain ⟨v, hv, hval, -, hl, hr⟩ := Link.Sanity.exists_isVassilievOfOrderLE_three_jones
  have e := (gammaEquivalent_of_le hn h).eq_of_isVassilievOfOrderLE hv
    fun K K' P o hP hP' => (hval K P o hP).trans (hval K' P o hP').symm
  rw [hl, hr] at e
  norm_num at e

/-! ### The closure of the commutator of two full twists and the unknot -/

/-- The serpentine closure of the commutator of two full twists on three strands has the diagram
with eight crossings read off the commutator word. -/
theorem isDiagramOf_serpentine_commutatorWord :
    CommutatorClosure.diagram.IsDiagramOf CommutatorClosure.orientation
      (Serpentine.serpentine commutatorWord
        (Serpentine.strandPerm_eq_one_of_mem mk_commutatorWord_mem)) := by
  have hpos := inPosition_serpentine commutatorWord
    (Serpentine.strandPerm_eq_one_of_mem mk_commutatorWord_mem)
  exact (CommutatorClosure.isDiagramOf (k := 1) le_rfl hpos.1 hpos.2.1 hpos.2.2.1 hpos.2.2.2.1
    hpos.2.2.2.2).of_isotopic (Link.isotopic_mapEquiv_rotX _ _).symm

open LaurentPolynomial in
/-- **The Jones polynomial of the closures of the commutator of two full twists.** Every diagram
of every short-circuit closure of the commutator of two full twists on three strands has the
Jones polynomial `-t ^ (-3) + 2 t ^ (-2) - 2 t ^ (-1) + 3 - 2 t + 2 t ^ 2 - t ^ 3` of the knot
`6_3`; the variable of the Laurent polynomial is `t ^ (1 / 2)`. -/
theorem jones_of_isShortCircuitClosure_commutatorWord
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsShortCircuitClosure
      (of 1 ⟨BraidGroup.mk (2 * 1 + 1) (FreeGroup.mk commutatorWord), mk_commutatorWord_mem⟩) K)
    {D : Diagram.PD} {o : D.Orientation} (hD : D.IsDiagramOf o K) :
    LinkPoly.jones D o = -T (-6) + 2 * T (-4) - 2 * T (-2) + 3 - 2 * T 2 + 2 * T 4 - T 6 := by
  rw [jones_eq_of_isShortCircuitClosure h
    (isShortCircuitClosure_serpentine commutatorWord mk_commutatorWord_mem) hD
    isDiagramOf_serpentine_commutatorWord, CommutatorClosure.jones_diagram]

open LaurentPolynomial in
/-- **A closure of the commutator of two full twists is not γ_3-equivalent to the unknot.** The
coefficient of `h ^ 2` in the Jones polynomial at `t = e ^ h`, a Vassiliev invariant of order at
most `2`, is `-3` on every closure of the commutator and `0` on the unknot. -/
theorem not_gammaEquivalent_three_of_isShortCircuitClosure_commutatorWord
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsShortCircuitClosure
      (of 1 ⟨BraidGroup.mk (2 * 1 + 1) (FreeGroup.mk commutatorWord), mk_commutatorWord_mem⟩) K) :
    ¬ GammaEquivalent 3 K unknot := by
  intro hg
  obtain ⟨v, hv, hval, h0, -, -⟩ := Link.Sanity.exists_isVassilievOfOrderLE_two_jones
  have e := hg.eq_of_isVassilievOfOrderLE hv
    fun K K' P o hP hP' => (hval K P o hP).trans (hval K' P o hP').symm
  obtain ⟨D, o, hD⟩ := Diagram.PD.exists_isDiagramOf_link K
  have e3 : (3 : ℤ[T;T⁻¹]) = 1 + 1 + 1 := by norm_num
  rw [h0, hval K D o hD, jones_of_isShortCircuitClosure_commutatorWord h hD, e3] at e
  simp only [two_mul, map_add, map_sub, map_neg, map_one,
    LaurentPolynomial.coeff_expExpansion_T, PowerSeries.coeff_one] at e
  norm_num [Nat.factorial] at e

/-- **Two knots that are γ_2-equivalent and not γ_3-equivalent**: the closure of the commutator
of two full twists on three strands and the unknot. Both are short-circuit closures, of the
commutator and of the unit, so the relations of γ_n-equivalence get strictly finer from `n = 2`
to `n = 3`. -/
theorem gammaEquivalent_two_and_not_gammaEquivalent_three :
    GammaEquivalent 2
        (Serpentine.serpentine commutatorWord
          (Serpentine.strandPerm_eq_one_of_mem mk_commutatorWord_mem)) unknot ∧
      ¬ GammaEquivalent 3
        (Serpentine.serpentine commutatorWord
          (Serpentine.strandPerm_eq_one_of_mem mk_commutatorWord_mem)) unknot :=
  ⟨gammaEquivalent_two_serpentine_unknot,
    not_gammaEquivalent_three_of_isShortCircuitClosure_commutatorWord
      (isShortCircuitClosure_serpentine commutatorWord mk_commutatorWord_mem)⟩

/-- The class in `P_∞` of the commutator of two full twists on three strands, an element of
`γ_2`, does not lie in `γ_3`: otherwise its closure would be γ_3-equivalent to the unknot, the
closure of the unit. -/
theorem of_commutatorWord_not_mem_gamma_three :
    of 1 ⟨BraidGroup.mk (2 * 1 + 1) (FreeGroup.mk commutatorWord), mk_commutatorWord_mem⟩ ∉
      gamma 3 := by
  intro hmem
  refine not_gammaEquivalent_three_of_isShortCircuitClosure_commutatorWord
    (isShortCircuitClosure_serpentine commutatorWord mk_commutatorWord_mem)
    ⟨_, 1, isShortCircuitClosure_serpentine commutatorWord mk_commutatorWord_mem,
      isShortCircuitClosure_one_unknot, ?_⟩
  rwa [inv_one, mul_one]

/-- The lower central series of `P_∞` decreases strictly from its second to its third term. -/
theorem gamma_three_lt_gamma_two : gamma 3 < gamma 2 :=
  lt_of_le_of_ne (gamma_antitone (by norm_num)) fun h =>
    of_commutatorWord_not_mem_gamma_three (h ▸ of_commutatorWord_mem_gamma_two)

/-! ### Closures on every odd number of strands -/

/-- The planar serpentine on `2 * n + 1` strands is in short-circuit position for the empty word:
it runs down the strand `0`, under the box to the strand `1`, up this strand, over the box to the
strand `2`, and so on, and from the bottom of the last strand back to the top of the first one. -/
theorem inPosition_planar {n : ℕ} (hn : 1 ≤ n) :
    InPosition ([] : List (Fin (2 * n + 1 - 1) × Bool)) (OddSerpentine.planar n hn) := by
  refine ⟨OddSerpentine.planar_carrier_inter_braidBox hn, ?_, ?_, ?_, ?_⟩
  · intro p hp _
    obtain ⟨i, t, rfl⟩ := Link.mem_carrier.1 hp
    exact OddSerpentine.planar_apply_one hn i t
  · intro j hj
    exact OddSerpentine.planar_arc_top hn hj
  · intro j hj
    exact OddSerpentine.planar_arc_bottom hn hj
  · exact OddSerpentine.planar_arc_back hn

/-- On five strands: the planar serpentine is in short-circuit position, with the top ends `1`,
`2` and `3`, `4` joined, and the bottom ends `0`, `1` and `2`, `3`. -/
theorem inPosition_planar_two :
    InPosition ([] : List (Fin (2 * 2 + 1 - 1) × Bool)) (OddSerpentine.planar 2 one_le_two) :=
  inPosition_planar one_le_two

/-- The top end `2` is not joined to the top end `3`: from the top of a strand with an even number
the planar serpentine goes down this strand, so it does not run outside the box from there to any
point. -/
theorem not_runsOutside_planar_top_even {n : ℕ} (hn : 1 ≤ n) {r : ℕ} (hr : r ≤ 2 * n)
    (he : Even r) (q : EuclideanSpace ℝ (Fin 3)) :
    ¬ RunsOutside (OddSerpentine.planar n hn) (braidBox (2 * n + 1)) !₂[(r : ℝ), 0, 1] q :=
  OddSerpentine.planar_not_runs_of_top_even hn hr he q

/-- **Every pure braid on an odd number of strands can be closed.** For every word of a pure
braid on `2 * k + 1` strands there is a knot in short-circuit position. -/
theorem exists_inPosition {k : ℕ} (w : List (Fin (2 * k + 1 - 1) × Bool))
    (hw : BraidGroup.mk (2 * k + 1) (FreeGroup.mk w) ∈ PureBraidGroup (2 * k + 1)) :
    ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1, InPosition w K := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · match w, hw with
    | [], _ => exact ⟨_, inPosition_witness⟩
    | a :: _, _ => exact a.1.elim0
  · obtain ⟨K, hK, -⟩ := (inPosition_planar hk).exists_word strandPerm_nil
      (IsShortCircuitClosure.strandPerm_eq_one hw)
    exact ⟨K, hK⟩

/-- **The short-circuit closure is defined on all of `P_∞`.** Every element of `P_∞` has a
short-circuit closure. -/
theorem exists_isShortCircuitClosure (x : InfinitePureBraidGroup) :
    ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsShortCircuitClosure x K := by
  obtain ⟨k, y, rfl⟩ := exists_of_eq x
  obtain ⟨f, hf⟩ := BraidGroup.mk_surjective (2 * k + 1) y.1
  obtain ⟨w, rfl⟩ := Quot.exists_rep f
  have hw : BraidGroup.mk (2 * k + 1) (FreeGroup.mk w) ∈ PureBraidGroup (2 * k + 1) := by
    rw [show FreeGroup.mk w = Quot.mk _ w from rfl, hf]
    exact y.2
  obtain ⟨K, hK⟩ := exists_inPosition w hw
  refine ⟨K, k, w, hw, ?_, K, Link.IsotopicB.refl K, hK⟩
  congr 1
  exact Subtype.ext hf

/-! ### The closure and the stabilisation -/

/-- A word on `2 * k + 1` strands read on `2 * k + 3` strands is a word of the stabilised
braid. -/
theorem mk_map_castLE {k : ℕ} (w : List (Fin (2 * k + 1 - 1) × Bool))
    (hw : BraidGroup.mk (2 * k + 1) (FreeGroup.mk w) ∈ PureBraidGroup (2 * k + 1))
    (hle : 2 * k + 1 - 1 ≤ 2 * (k + 1) + 1 - 1) :
    BraidGroup.mk (2 * (k + 1) + 1) (FreeGroup.mk (w.map (Prod.map (Fin.castLE hle) id))) =
      (stabilise k ⟨BraidGroup.mk (2 * k + 1) (FreeGroup.mk w), hw⟩ :
        BraidGroup (2 * (k + 1) + 1)) := by
  have e : w.map (Prod.map (Fin.castLE hle) id) =
      (IsShortCircuitClosure.wordSucc (IsShortCircuitClosure.wordSucc w) :
        List (Fin (2 * k + 1 + 1 + 1 - 1) × Bool)) := by
    unfold IsShortCircuitClosure.wordSucc
    rw [List.map_map]
    rfl
  rw [e, coe_stabilise]
  show BraidGroup.mk (2 * k + 1 + 1 + 1)
      (FreeGroup.mk (IsShortCircuitClosure.wordSucc (IsShortCircuitClosure.wordSucc w))) = _
  rw [IsShortCircuitClosure.mk_wordSucc, IsShortCircuitClosure.mk_wordSucc]

/-- **The picture of the stabilised braid is a picture of the braid.** A knot in short-circuit
position for a word read on two more strands, that is with two straight strands added on the
right, is in short-circuit position for the word itself: the two new strands and the arcs at
their ends make up the arc from the bottom of the last strand to the top of the first one. -/
theorem inPosition_of_inPosition_map_castLE {k : ℕ} {w : List (Fin (2 * k + 1 - 1) × Bool)}
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hle : 2 * k + 1 - 1 ≤ 2 * (k + 1) + 1 - 1)
    (h : InPosition (k := k + 1) (w.map (Prod.map (Fin.castLE hle) id)) K) : InPosition w K :=
  h.of_map_castLE hle

/-- **A closure of the stabilised braid is a closure of the braid.** Let `w` be a word of a pure
braid on `2 * k + 1` strands. A knot in short-circuit position for any word of the stabilised
braid, on `2 * k + 3` strands, is isotopic to a knot in short-circuit position for `w`: the
closures of the stabilised braid drawn on `2 * k + 3` strands are closures of the braid drawn on
`2 * k + 1` strands. -/
theorem exists_inPosition_of_inPosition_stabilise {k : ℕ} (w : List (Fin (2 * k + 1 - 1) × Bool))
    (hw : BraidGroup.mk (2 * k + 1) (FreeGroup.mk w) ∈ PureBraidGroup (2 * k + 1))
    {w' : List (Fin (2 * (k + 1) + 1 - 1) × Bool)}
    (hw' : BraidGroup.mk (2 * (k + 1) + 1) (FreeGroup.mk w') =
      (stabilise k ⟨BraidGroup.mk (2 * k + 1) (FreeGroup.mk w), hw⟩ :
        BraidGroup (2 * (k + 1) + 1)))
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : InPosition w' K) :
    ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ InPosition w K' := by
  have hle : 2 * k + 1 - 1 ≤ 2 * (k + 1) + 1 - 1 := by omega
  obtain ⟨K', hiso, hK'⟩ := exists_inPosition_of_mk_eq h
    (hw'.trans (mk_map_castLE w hw hle).symm)
  exact ⟨K', hiso, inPosition_of_inPosition_map_castLE hle hK'⟩

/-- The same for several stabilisations: a knot in short-circuit position for any word of a pure
braid on `2 * i + 1` strands with `2 * (j - i)` straight strands added is isotopic to a knot in
short-circuit position for any given word of the braid itself. -/
theorem exists_inPosition_of_inPosition_stabiliseLE {i j : ℕ} (hij : i ≤ j)
    (w : List (Fin (2 * i + 1 - 1) × Bool))
    (hw : BraidGroup.mk (2 * i + 1) (FreeGroup.mk w) ∈ PureBraidGroup (2 * i + 1))
    {w' : List (Fin (2 * j + 1 - 1) × Bool)}
    (hw' : BraidGroup.mk (2 * j + 1) (FreeGroup.mk w') =
      (stabiliseLE hij ⟨BraidGroup.mk (2 * i + 1) (FreeGroup.mk w), hw⟩ :
        BraidGroup (2 * j + 1)))
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : InPosition w' K) :
    ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ InPosition w K' := by
  induction j, hij using Nat.le_induction generalizing K with
  | base =>
    rw [stabiliseLE_refl] at hw'
    exact exists_inPosition_of_mk_eq h hw'
  | succ m hm ih =>
    obtain ⟨f, hf⟩ := BraidGroup.mk_surjective (2 * m + 1)
      (stabiliseLE hm ⟨BraidGroup.mk (2 * i + 1) (FreeGroup.mk w), hw⟩).1
    obtain ⟨v, rfl⟩ := Quot.exists_rep f
    have hv : BraidGroup.mk (2 * m + 1) (FreeGroup.mk v) ∈ PureBraidGroup (2 * m + 1) := by
      rw [show FreeGroup.mk v = Quot.mk _ v from rfl, hf]
      exact (stabiliseLE hm ⟨BraidGroup.mk (2 * i + 1) (FreeGroup.mk w), hw⟩).2
    have hv' : (⟨BraidGroup.mk (2 * m + 1) (FreeGroup.mk v), hv⟩ :
        ↥(PureBraidGroup (2 * m + 1))) =
        stabiliseLE hm ⟨BraidGroup.mk (2 * i + 1) (FreeGroup.mk w), hw⟩ := Subtype.ext hf
    obtain ⟨K₁, hiso₁, hK₁⟩ := exists_inPosition_of_inPosition_stabilise v hv
      (by rw [hw', stabiliseLE_succ hm, hv']) h
    obtain ⟨K₂, hiso₂, hK₂⟩ := ih (congrArg Subtype.val hv') hK₁
    exact ⟨K₂, hiso₁.trans hiso₂, hK₂⟩

/-- **Two closures of one element differ only in their closing arcs.** Two short-circuit closures
of one element of `P_∞`, for any numbers of strands and any words, are isotopic to two knots in
short-circuit position for one and the same word of one and the same braid that gives the
element: up to isotopy, the closure depends neither on the number of strands nor on the word, and
the only choice left is that of the closing arcs. -/
theorem exists_inPosition_inPosition_of_isShortCircuitClosure {x : InfinitePureBraidGroup}
    {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : IsShortCircuitClosure x K₁) (h₂ : IsShortCircuitClosure x K₂) :
    ∃ (k : ℕ) (w : List (Fin (2 * k + 1 - 1) × Bool))
      (hw : BraidGroup.mk (2 * k + 1) (FreeGroup.mk w) ∈ PureBraidGroup (2 * k + 1)),
      of k ⟨BraidGroup.mk (2 * k + 1) (FreeGroup.mk w), hw⟩ = x ∧
      ∃ K₁' K₂' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        K₁.IsotopicB K₁' ∧ K₂.IsotopicB K₂' ∧ InPosition w K₁' ∧ InPosition w K₂' := by
  have key : ∀ {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
      {i j : ℕ} (_ : i ≤ j) (w : List (Fin (2 * i + 1 - 1) × Bool))
      (hw : BraidGroup.mk (2 * i + 1) (FreeGroup.mk w) ∈ PureBraidGroup (2 * i + 1))
      (w' : List (Fin (2 * j + 1 - 1) × Bool))
      (hw' : BraidGroup.mk (2 * j + 1) (FreeGroup.mk w') ∈ PureBraidGroup (2 * j + 1)),
      of i ⟨BraidGroup.mk (2 * i + 1) (FreeGroup.mk w), hw⟩ = x →
      of j ⟨BraidGroup.mk (2 * j + 1) (FreeGroup.mk w'), hw'⟩ = x →
      InPosition w K → InPosition w' K' →
      ∃ K'' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        K'.IsotopicB K'' ∧ InPosition w K'' := by
    intro K K' i j hij w hw w' hw' hx hx' _ hK'
    have e : (⟨BraidGroup.mk (2 * j + 1) (FreeGroup.mk w'), hw'⟩ :
        ↥(PureBraidGroup (2 * j + 1))) =
        stabiliseLE hij ⟨BraidGroup.mk (2 * i + 1) (FreeGroup.mk w), hw⟩ :=
      of_injective j (by rw [hx', of_stabiliseLE, hx])
    exact exists_inPosition_of_inPosition_stabiliseLE hij w hw (congrArg Subtype.val e) hK'
  obtain ⟨k₁, w₁, hw₁, hx₁, L₁, hiso₁, hpos₁⟩ := h₁
  obtain ⟨k₂, w₂, hw₂, hx₂, L₂, hiso₂, hpos₂⟩ := h₂
  rcases le_total k₁ k₂ with hle | hle
  · obtain ⟨L, hiso, hL⟩ := key hle w₁ hw₁ w₂ hw₂ hx₁ hx₂ hpos₁ hpos₂
    exact ⟨k₁, w₁, hw₁, hx₁, L₁, L, hiso₁.symm, hiso₂.symm.trans hiso, hpos₁, hL⟩
  · obtain ⟨L, hiso, hL⟩ := key hle w₂ hw₂ w₁ hw₁ hx₂ hx₁ hpos₂ hpos₁
    exact ⟨k₂, w₂, hw₂, hx₂, L, L₂, hiso₁.symm.trans hiso, hiso₂.symm, hL, hpos₂⟩

/-! ### The closure as a map of `P_∞` onto the knots -/

/-- **The short-circuit closure is single-valued.** Two short-circuit closures of one element of
`P_∞` are isotopic: neither the number of strands, nor the word, nor the closing arcs matter, so
the relation is the graph of a map from `P_∞` to the isotopy classes of knots. -/
theorem isotopic_of_isShortCircuitClosure {x : InfinitePureBraidGroup}
    {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : IsShortCircuitClosure x K₁) (h₂ : IsShortCircuitClosure x K₂) : K₁.IsotopicB K₂ := by
  obtain ⟨k, w, hw, -, K₁', K₂', hi₁, hi₂, hp₁, hp₂⟩ :=
    exists_inPosition_inPosition_of_isShortCircuitClosure h₁ h₂
  exact (hi₁.trans (InPosition.isotopic hw hp₁ hp₂)).trans hi₂.symm

/-- The closures of an element of `P_∞` make up exactly one isotopy class of knots. -/
theorem isShortCircuitClosure_iff_isotopic {x : InfinitePureBraidGroup}
    {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsShortCircuitClosure x K) : IsShortCircuitClosure x K' ↔ K.IsotopicB K' :=
  ⟨isotopic_of_isShortCircuitClosure h, isShortCircuitClosure_of_isotopic h⟩

/-- **The short-circuit closure is onto.** Every knot is the short-circuit closure of an element
of `P_∞`: by Alexander's theorem it closes a braid, which is conjugate to a pure braid times a
cycle braid, and such a closure is the short-circuit closure of a doubled pure braid. -/
theorem exists_isShortCircuitClosure_knot
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ x : InfinitePureBraidGroup, IsShortCircuitClosure x K := by
  obtain ⟨n, β, hβ⟩ := Vassiliev.exists_isClosure_knot K
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 :=
    ⟨n - 1, by have := Vassiliev.one_le_of_isClosure hβ; omega⟩
  obtain ⟨c, ι, hc, hS⟩ := exists_cycle_hom_isShortCircuitClosure
  obtain ⟨a, q, hq, hab⟩ := exists_conj_eq_pure_mul hβ (hc k)
  have hK : IsClosure (q * c k) K := hab ▸ hβ.conj a
  exact ⟨of k (ι k ⟨q, hq⟩), hS k ⟨q, hq⟩ K hK⟩

/-- Both trefoils are short-circuit closures, and of different elements of `P_∞`. -/
theorem exists_ne_isShortCircuitClosure_trefoils :
    ∃ x y : InfinitePureBraidGroup, x ≠ y ∧
      IsShortCircuitClosure x leftTrefoil ∧ IsShortCircuitClosure y rightTrefoil := by
  obtain ⟨x, hx⟩ := exists_isShortCircuitClosure_knot leftTrefoil
  obtain ⟨y, hy⟩ := exists_isShortCircuitClosure_knot rightTrefoil
  refine ⟨x, y, fun e => ?_, hx, hy⟩
  subst e
  exact not_gammaEquivalent_leftTrefoil_rightTrefoil (n := 4) le_rfl
    ⟨x, x, hx, hy, by rw [mul_inv_cancel]; exact (gamma 4).one_mem⟩

/-- All knots form one class for γ_1-equivalence. -/
theorem gammaEquivalent_one
    (K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    GammaEquivalent 1 K₁ K₂ :=
  gammaEquivalent_one_iff.2
    ⟨exists_isShortCircuitClosure_knot K₁, exists_isShortCircuitClosure_knot K₂⟩

/-- γ_n-equivalence is reflexive on all knots. -/
theorem gammaEquivalent_refl (n : ℕ)
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    GammaEquivalent n K K := by
  obtain ⟨x, hx⟩ := exists_isShortCircuitClosure_knot K
  exact gammaEquivalent_self hx n

/-- Multiplying a pure braid on three strands on the right by the full twist of the two strands
joined at the bottom does not change the set of its closures. -/
theorem isShortCircuitClosure_mul_twist_iff (w : List (Fin (2 * 1 + 1 - 1) × Bool))
    (hw : BraidGroup.mk (2 * 1 + 1) (FreeGroup.mk w) ∈ PureBraidGroup (2 * 1 + 1))
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    IsShortCircuitClosure (of 1 ⟨BraidGroup.mk (2 * 1 + 1) (FreeGroup.mk w), hw⟩ * twist) K ↔
      IsShortCircuitClosure (of 1 ⟨BraidGroup.mk (2 * 1 + 1) (FreeGroup.mk w), hw⟩) K := by
  obtain ⟨K₀, h₁, h₂⟩ := exists_isShortCircuitClosure_mul_twist w hw
  rw [isShortCircuitClosure_iff_isotopic h₁, isShortCircuitClosure_iff_isotopic h₂]

end ShortCircuitSanity

end Braid
