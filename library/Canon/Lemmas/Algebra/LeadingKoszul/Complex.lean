import Canon.Lemmas.Algebra.LeadingKoszul.Torus
import Canon.RingTheory.HopfAlgebra.Cohomology
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.StdBasis

/-!
# The trivial module of an algebra with a leading basis has finite `Ext`

For an algebra with a leading basis `x α * K μ` over a torus, on finitely many ordered variables,
let `C_j` be the product of the induced modules of weight `e_S`, `S` a set of `j` variables.  Their
monomials `x α g_S` are normal when every variable of `α` is at least some member of `S`.  The
differential sends `g_S`, with least member `s`, to the difference of `x_s g_{S - s}` and a
combination of normal monomials with the same image.  By the order it takes the normal monomials
bijectively onto the cycles, so the complex resolves the trivial module.

* `LeadingPBW.hasFiniteExt_augmentationModule`: the trivial module has finite `Ext`.
-/

noncomputable section

universe u

open Submodule CategoryTheory
open scoped ModuleCat

namespace LeadingPBW

variable {k A σ τ O : Type u} [Field k] [Ring A] [Algebra k A] [Fintype τ] [DecidableEq τ]
  [Fintype σ] [LinearOrder σ] [AddCommMonoid O] [LinearOrder O] [IsOrderedCancelAddMonoid O]
  (P : LeadingPBW k A σ τ O)

omit [Fintype τ] [DecidableEq τ] [Fintype σ] [LinearOrder σ] [IsOrderedCancelAddMonoid O] in
/-- The scalar of commutation is additive in the exponent. -/
theorem twist_add (μ : τ → ℤ) (α β : σ → ℕ) :
    P.twist μ (α + β) = P.twist μ α * P.twist μ β := by
  obtain ⟨c, hc, h⟩ := P.x_mul α β
  set L := P.x α * P.x β - c • P.x (α + β) with hL
  let f : A →ₗ[k] k := P.basis.coord (α + β, μ)
  have hKL : f (P.K (.ofAdd μ) * L) = 0 := by
    have hle : span k (P.basis '' {p | P.ord p.1 < P.ord (α + β)}) ≤
        LinearMap.ker (f.comp (LinearMap.mulLeft k (P.K (.ofAdd μ)))) := by
      rw [span_le]
      rintro _ ⟨p, hp, rfl⟩
      have hne : (p.1, μ + p.2) ≠ (α + β, μ) := fun e => by
        have hp' : P.ord p.1 < P.ord (α + β) := hp
        exact absurd (congrArg (fun q => P.ord q.1) e :) hp'.ne
      simp [f, P.K_mul_basis, hne]
    exact hle h
  have hLK : f (L * P.K (.ofAdd μ)) = 0 := by
    have hle : span k (P.basis '' {p | P.ord p.1 < P.ord (α + β)}) ≤
        LinearMap.ker (f.comp (LinearMap.mulRight k (P.K (.ofAdd μ)))) := by
      rw [span_le]
      rintro _ ⟨p, hp, rfl⟩
      have hne : (p.1, p.2 + μ) ≠ (α + β, μ) := fun e => by
        have hp' : P.ord p.1 < P.ord (α + β) := hp
        exact absurd (congrArg (fun q => P.ord q.1) e :) hp'.ne
      simp [f, P.basis_mul_K, hne]
    exact hle h
  have hx : P.x α * P.x β = c • P.x (α + β) + L := by rw [hL]; abel
  have e : P.K (.ofAdd μ) * (P.x α * P.x β) =
      (P.twist μ α * P.twist μ β) • (P.x α * P.x β * P.K (.ofAdd μ)) := by
    rw [← mul_assoc, P.K_mul_x, smul_mul_assoc, mul_assoc, P.K_mul_x, mul_smul_comm, smul_smul,
      mul_assoc]
  have e' := congrArg f e
  rw [hx, mul_add, mul_smul_comm, P.K_mul_x, add_mul, smul_mul_assoc,
    ← P.basis_apply (α + β, μ)] at e'
  simp only [map_add, map_smul, hKL, hLK, smul_eq_mul, add_zero] at e'
  have h1 : f (P.basis (α + β, μ)) = 1 := by simp [f]
  rw [h1, mul_one, mul_one, mul_comm c] at e'
  exact mul_right_cancel₀ hc e'

omit [Fintype τ] [DecidableEq τ] [Fintype σ] [LinearOrder σ] [IsOrderedCancelAddMonoid O] in
/-- The exponent zero commutes with the torus. -/
theorem twist_exp_zero (μ : τ → ℤ) : P.twist μ 0 = 1 := by
  have h := P.K_mul_x μ 0
  rw [P.x_zero, mul_one, one_mul, ← one_mul (P.K (.ofAdd μ)), ← P.x_zero,
    ← P.basis_apply (0, μ)] at h
  simpa using (congrArg (fun a => P.basis.repr a (0, μ)) h).symm

/-- The sets of `j` variables. -/
abbrev Face (σ : Type u) (j : ℕ) : Type u := {S : Finset σ // S.card = j}

/-- The exponent of a set of variables. -/
def faceExp (S : Finset σ) : σ → ℕ := fun i => if i ∈ S then 1 else 0

/-- The module in degree `j` of the complex. -/
abbrev Chain (j : ℕ) : Type u := (S : Face σ j) → P.Induced (P.twistChar (faceExp S.1))

/-- The indices of the monomials in degree `j`. -/
abbrev Index (σ : Type u) (j : ℕ) : Type u := Σ _ : Face σ j, (σ → ℕ)

/-- The monomials in degree `j`. -/
def chainBasis (j : ℕ) : Module.Basis (Index σ j) k (P.Chain j) :=
  Pi.basis fun S => P.inducedBasis (P.twistChar (faceExp S.1))

omit [IsOrderedCancelAddMonoid O] in
/-- A monomial is in one coordinate. -/
theorem chainBasis_apply {j : ℕ} (p : Index σ j) :
    P.chainBasis j p = Pi.single p.1 (P.inducedBasis _ p.2) := by
  rw [chainBasis, Pi.basis_apply]

/-- The total exponent of a monomial. -/
def degree {j : ℕ} (p : Index σ j) : σ → ℕ := p.2 + faceExp p.1.1

/-- A monomial is normal when every variable of it is at least a member of its face. -/
def IsNormal {j : ℕ} (p : Index σ j) : Prop := ∀ r, p.2 r ≠ 0 → ∃ t ∈ p.1.1, t ≤ r

/-- The span of the normal monomials. -/
def normalSpan (j : ℕ) : Submodule k (P.Chain j) :=
  span k (P.chainBasis j '' {p | IsNormal p})

/-- The span of the monomials of order at most a bound. -/
def levelLE (j : ℕ) (o : O) : Submodule k (P.Chain j) :=
  span k (P.chainBasis j '' {p | P.ord (degree p) ≤ o})

/-- The span of the monomials of order below a bound. -/
def levelLT (j : ℕ) (o : O) : Submodule k (P.Chain j) :=
  span k (P.chainBasis j '' {p | P.ord (degree p) < o})

omit [IsOrderedCancelAddMonoid O] in
/-- A monomial is of its own order. -/
theorem chainBasis_mem_levelLE {j : ℕ} (p : Index σ j) {o : O} (h : P.ord (degree p) ≤ o) :
    P.chainBasis j p ∈ P.levelLE j o :=
  subset_span ⟨p, h, rfl⟩

omit [IsOrderedCancelAddMonoid O] in
/-- A monomial of small order. -/
theorem levelLE_le_levelLT (j : ℕ) {o o' : O} (h : o < o') : P.levelLE j o ≤ P.levelLT j o' :=
  span_mono (Set.image_mono fun _ hp => lt_of_le_of_lt hp h)

omit [IsOrderedCancelAddMonoid O] in
/-- The levels increase. -/
theorem levelLE_mono (j : ℕ) {o o' : O} (h : o ≤ o') : P.levelLE j o ≤ P.levelLE j o' :=
  span_mono (Set.image_mono fun _ hp => le_trans hp h)

omit [IsOrderedCancelAddMonoid O] in
/-- Being below a bound implies being at most it. -/
theorem levelLT_le_levelLE (j : ℕ) (o : O) : P.levelLT j o ≤ P.levelLE j o :=
  span_mono (Set.image_mono fun _ hp => le_of_lt hp)

omit [IsOrderedCancelAddMonoid O] in
/-- An element is of the order of one of the exponents of its monomials. -/
theorem exists_mem_levelLE {j : ℕ} {o : O} {y : P.Chain j} (hy : y ∈ P.levelLE j o) (hy0 : y ≠ 0) :
    ∃ δ, y ∈ P.levelLE j (P.ord δ) ∧ P.ord δ ≤ o := by
  obtain ⟨p, hp, hmax⟩ := ((P.chainBasis j).repr y).support.exists_max_image
    (fun p => P.ord (degree p))
    (Finsupp.support_nonempty_iff.2 fun h => hy0 ((P.chainBasis j).repr.map_eq_zero_iff.1 h))
  exact ⟨degree p, (P.chainBasis j).mem_span_image.2 fun q hq => hmax q hq,
    (P.chainBasis j).mem_span_image.1 hy hp⟩

omit [IsOrderedCancelAddMonoid O] in
/-- An element below a bound is of an order below it. -/
theorem exists_mem_levelLE_of_lt {j : ℕ} {o : O} {y : P.Chain j} (hy : y ∈ P.levelLT j o)
    (hy0 : y ≠ 0) : ∃ δ, y ∈ P.levelLE j (P.ord δ) ∧ P.ord δ < o := by
  obtain ⟨p, hp, hmax⟩ := ((P.chainBasis j).repr y).support.exists_max_image
    (fun p => P.ord (degree p))
    (Finsupp.support_nonempty_iff.2 fun h => hy0 ((P.chainBasis j).repr.map_eq_zero_iff.1 h))
  exact ⟨degree p, (P.chainBasis j).mem_span_image.2 fun q hq => hmax q hq,
    (P.chainBasis j).mem_span_image.1 hy hp⟩

omit [IsOrderedCancelAddMonoid O] in
/-- Every element is of some order. -/
theorem exists_mem_levelLE' {j : ℕ} (y : P.Chain j) : ∃ δ, y ∈ P.levelLE j (P.ord δ) := by
  by_cases hy : y = 0
  · exact ⟨0, hy ▸ zero_mem _⟩
  obtain ⟨p, hp, hmax⟩ := ((P.chainBasis j).repr y).support.exists_max_image
    (fun p => P.ord (degree p))
    (Finsupp.support_nonempty_iff.2 fun h => hy ((P.chainBasis j).repr.map_eq_zero_iff.1 h))
  exact ⟨degree p, (P.chainBasis j).mem_span_image.2 fun q hq => hmax q hq⟩

/-- **The leading term of a monomial times a monomial of the complex.** -/
theorem exists_x_smul_chainBasis {j : ℕ} (α : σ → ℕ) (p : Index σ j) : ∃ c : k, c ≠ 0 ∧
    P.x α • P.chainBasis j p - c • P.chainBasis j ⟨p.1, α + p.2⟩ ∈
      P.levelLT j (P.ord α + P.ord (degree p)) := by
  obtain ⟨S, β⟩ := p
  obtain ⟨c, hc, h⟩ := P.x_mul α β
  refine ⟨c, hc, ?_⟩
  let f : A →ₗ[k] P.Chain j :=
    (LinearMap.single k (fun S : Face σ j => P.Induced (P.twistChar (faceExp S.1))) S).comp
      ((P.torusIdeal (P.twistChar (faceExp S.1)) Finset.univ).mkQ.restrictScalars k)
  have hle : span k (P.basis '' {q | P.ord q.1 < P.ord (α + β)}) ≤
      (P.levelLT j (P.ord α + P.ord (degree (⟨S, β⟩ : Index σ j)))).comap f := by
    rw [span_le]
    rintro _ ⟨q, hq, rfl⟩
    show Pi.single S (Submodule.Quotient.mk (P.basis q)) ∈ P.levelLT j _
    rw [P.mk_basis]
    erw [Pi.single_smul (f := fun S : Face σ j => P.Induced (P.twistChar (faceExp S.1))) S
      (P.twistChar (faceExp S.1) (.ofAdd q.2)) (P.inducedBasis _ q.1)]
    refine smul_mem _ _ (subset_span ⟨⟨S, q.1⟩, ?_, P.chainBasis_apply _⟩)
    show P.ord (q.1 + faceExp S.1) < P.ord α + P.ord (β + faceExp S.1)
    rw [← map_add, ← add_assoc, map_add, map_add _ (α + β)]
    exact add_lt_add_left hq _
  have e : f (P.x α * P.x β - c • P.x (α + β)) =
      P.x α • P.chainBasis j ⟨S, β⟩ - c • P.chainBasis j ⟨S, α + β⟩ := by
    rw [map_sub, map_smul]
    congr 1
    · rw [P.chainBasis_apply, P.inducedBasis_apply, ← Pi.single_smul]
      rfl
    · rw [P.chainBasis_apply, P.inducedBasis_apply]
      rfl
  rw [← e]
  exact hle h

/-- A monomial raises the order by its own. -/
theorem x_smul_mem_levelLE {j : ℕ} (α : σ → ℕ) {o : O} {y : P.Chain j} (hy : y ∈ P.levelLE j o) :
    P.x α • y ∈ P.levelLE j (P.ord α + o) := by
  have hle : P.levelLE j o ≤
      (P.levelLE j (P.ord α + o)).comap (Algebra.lsmul k k (P.Chain j) (P.x α)) := by
    rw [levelLE, span_le]
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨c, -, h⟩ := P.exists_x_smul_chainBasis α p
    show P.x α • P.chainBasis j p ∈ P.levelLE j _
    rw [show P.x α • P.chainBasis j p = (P.x α • P.chainBasis j p -
      c • P.chainBasis j ⟨p.1, α + p.2⟩) + c • P.chainBasis j ⟨p.1, α + p.2⟩ by abel]
    refine add_mem (P.levelLE_mono j (add_le_add_right hp _) (P.levelLT_le_levelLE j _ h))
      (smul_mem _ _ (P.chainBasis_mem_levelLE _ ?_))
    show P.ord (α + p.2 + faceExp p.1.1) ≤ _
    rw [add_assoc, map_add]
    exact add_le_add_right hp _
  exact hle hy

omit [IsOrderedCancelAddMonoid O] in
/-- The torus acts on a monomial by the scalar of its total exponent. -/
theorem K_smul_chainBasis {j : ℕ} (μ : τ → ℤ) (p : Index σ j) :
    P.K (.ofAdd μ) • P.chainBasis j p = P.twist μ (degree p) • P.chainBasis j p := by
  obtain ⟨S, β⟩ := p
  have h : P.K (.ofAdd μ) • P.inducedBasis (P.twistChar (faceExp S.1)) β =
      P.twist μ (β + faceExp S.1) • P.inducedBasis (P.twistChar (faceExp S.1)) β := by
    rw [P.inducedBasis_apply, ← Submodule.Quotient.mk_smul, smul_eq_mul, P.K_mul_x,
      Submodule.Quotient.mk_smul, ← P.basis_apply (β, μ), P.mk_basis, smul_smul,
      P.inducedBasis_apply, P.twist_add]
    rfl
  rw [P.chainBasis_apply]
  exact ((Pi.single_smul (f := fun S : Face σ j => P.Induced (P.twistChar (faceExp S.1))) S
    (P.K (.ofAdd μ)) _).symm.trans (congrArg (Pi.single S) h)).trans
      (Pi.single_smul (f := fun S : Face σ j => P.Induced (P.twistChar (faceExp S.1))) S _ _)

omit [IsOrderedCancelAddMonoid O] in
/-- The torus minus a scalar on a monomial. -/
theorem torus_smul_chainBasis {j : ℕ} (μ : τ → ℤ) (c : k) (p : Index σ j) :
    (P.K (.ofAdd μ) - algebraMap k A c) • P.chainBasis j p =
      (P.twist μ (degree p) - c) • P.chainBasis j p := by
  refine (sub_smul (P.K (.ofAdd μ)) (algebraMap k A c) (P.chainBasis j p)).trans
    (Eq.trans ?_ (sub_smul (P.twist μ (degree p)) c (P.chainBasis j p)).symm)
  rw [P.K_smul_chainBasis, algebraMap_smul]

omit [IsOrderedCancelAddMonoid O] in
/-- The torus minus a scalar preserves the normal monomials. -/
theorem torus_smul_mem_normalSpan {j : ℕ} (μ : τ → ℤ) (c : k) {y : P.Chain j}
    (hy : y ∈ P.normalSpan j) :
    (P.K (.ofAdd μ) - algebraMap k A c) • y ∈ P.normalSpan j := by
  have hle : P.normalSpan j ≤ (P.normalSpan j).comap
      (Algebra.lsmul k k (P.Chain j) (P.K (.ofAdd μ) - algebraMap k A c)) := by
    rw [normalSpan, span_le]
    rintro _ ⟨p, hp, rfl⟩
    show (P.K (.ofAdd μ) - algebraMap k A c) • P.chainBasis j p ∈ P.normalSpan j
    rw [P.torus_smul_chainBasis]
    exact smul_mem _ _ (subset_span ⟨p, hp, rfl⟩)
  exact hle hy

/-- A map out of a degree whose normal monomials map injectively onto its image, respecting the
order. -/
structure IsNormalised {j : ℕ} {Q : Type u} [AddCommGroup Q] [Module A Q]
    (D : P.Chain j →ₗ[A] Q) : Prop where
  /-- No nonzero normal element is a cycle. -/
  eq_zero : ∀ y ∈ P.normalSpan j, D y = 0 → y = 0
  /-- Every image is that of a normal element of no larger order. -/
  exists_normal : ∀ o, ∀ y ∈ P.levelLE j o, ∃ w ∈ P.normalSpan j, w ∈ P.levelLE j o ∧ D w = D y

section Step

variable {j : ℕ} {Q : Type u} [AddCommGroup Q] [Module A Q] {D : P.Chain j →ₗ[A] Q}
  (hD : P.IsNormalised D)

/-- The least member of a nonempty face. -/
def least (S : Face σ (j + 1)) : σ := S.1.min' (Finset.card_pos.1 (by rw [S.2]; omega))

omit [Fintype σ] in
/-- The least member is a member. -/
theorem least_mem (S : Face σ (j + 1)) : least S ∈ S.1 := Finset.min'_mem _ _

omit [Fintype σ] in
/-- The least member is least. -/
theorem least_le (S : Face σ (j + 1)) {t : σ} (ht : t ∈ S.1) : least S ≤ t := Finset.min'_le _ _ ht

/-- A face without its least member. -/
def tailFace (S : Face σ (j + 1)) : Face σ j :=
  ⟨S.1.erase (least S), by rw [Finset.card_erase_of_mem (least_mem S), S.2]; omega⟩

omit [Fintype σ] in
/-- The exponent of a face splits off its least member. -/
theorem single_least_add (S : Face σ (j + 1)) :
    Pi.single (least S) 1 + faceExp (tailFace S).1 = faceExp S.1 := by
  funext i
  by_cases hi : i = least S
  · subst hi
    simp [faceExp, tailFace, least_mem S]
  · simp [faceExp, tailFace, hi]

/-- The leading index of the image of a monomial. -/
def leadIndex (p : Index σ (j + 1)) : Index σ j :=
  ⟨tailFace p.1, p.2 + Pi.single (least p.1) 1⟩

omit [Fintype σ] in
/-- The leading index has the same total exponent. -/
theorem degree_leadIndex (p : Index σ (j + 1)) : degree (leadIndex p) = degree p := by
  show p.2 + Pi.single (least p.1) 1 + faceExp (tailFace p.1).1 = p.2 + faceExp p.1.1
  rw [add_assoc, single_least_add]

omit [Fintype σ] in
/-- The leading index is not normal. -/
theorem not_isNormal_leadIndex (p : Index σ (j + 1)) : ¬ IsNormal (leadIndex p) := fun h => by
  obtain ⟨t, ht, hle⟩ := h (least p.1) (by simp [leadIndex])
  have ht' := Finset.mem_erase.1 ht
  exact ht'.1 (le_antisymm hle (least_le _ ht'.2))

omit [Fintype σ] in
/-- Normal monomials have different leading indices. -/
theorem leadIndex_injOn {p q : Index σ (j + 1)} (hp : IsNormal p) (hq : IsNormal q)
    (h : leadIndex p = leadIndex q) : p = q := by
  obtain ⟨S, α⟩ := p
  obtain ⟨T, β⟩ := q
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
  have h2' : α + Pi.single (least S) 1 = β + Pi.single (least T) 1 := eq_of_heq h2
  have hle : ∀ {S T : Face σ (j + 1)} {α β : σ → ℕ}, IsNormal (⟨T, β⟩ : Index σ (j + 1)) →
      α + Pi.single (least S) 1 = β + Pi.single (least T) 1 → least T ≤ least S := by
    intro S T α β hT e
    by_contra hlt
    have hne : least S ≠ least T := fun h => hlt h.ge
    have hb : β (least S) ≠ 0 := by
      have := congrFun e (least S)
      simp [Pi.single_eq_of_ne hne] at this
      omega
    obtain ⟨t, ht, htle⟩ := hT _ hb
    exact hlt ((least_le T ht).trans htle)
  have hs : least S = least T := le_antisymm (hle hp h2'.symm) (hle hq h2')
  have hST : S = T := Subtype.ext (by
    have h3 : S.1.erase (least S) = T.1.erase (least T) := congrArg (fun F : Face σ j => F.1) h1
    rw [← Finset.insert_erase (least_mem S), ← Finset.insert_erase (least_mem T), h3, hs])
  subst hST
  rw [add_right_cancel h2']

/-- Every monomial that is not normal is a leading index of a normal one. -/
theorem exists_leadIndex_eq (q : Index σ j) (hq : ¬ IsNormal q) :
    ∃ p : Index σ (j + 1), IsNormal p ∧ leadIndex p = q := by
  obtain ⟨T, β⟩ := q
  simp only [IsNormal, not_forall, not_exists, not_and, not_le] at hq
  obtain ⟨r, hr, hlt⟩ := hq
  have hne : (Finset.univ.filter fun i => β i ≠ 0).Nonempty := ⟨r, by simp [hr]⟩
  set s := (Finset.univ.filter fun i => β i ≠ 0).min' hne with hs
  have hβs : β s ≠ 0 := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
  have hsr : s ≤ r := Finset.min'_le _ _ (by simp [hr])
  have hsT : ∀ t ∈ T.1, s < t := fun t ht => hsr.trans_lt (hlt t ht)
  have hnot : s ∉ T.1 := fun h => lt_irrefl _ (hsT s h)
  let S : Face σ (j + 1) := ⟨insert s T.1, by rw [Finset.card_insert_of_notMem hnot, T.2]⟩
  have hleast : least S = s := le_antisymm (least_le S (Finset.mem_insert_self _ _))
    ((Finset.le_min'_iff _ _).2 fun t ht => by
      rcases Finset.mem_insert.1 ht with rfl | ht
      · rfl
      · exact (hsT t ht).le)
  have hT : tailFace S = T := Subtype.ext (by
    show (insert s T.1).erase (least S) = T.1
    rw [hleast, Finset.erase_insert hnot])
  refine ⟨⟨S, β - Pi.single s 1⟩, fun i hi => ⟨s, Finset.mem_insert_self _ _, ?_⟩, ?_⟩
  · exact Finset.min'_le _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h0 => hi (by simp [h0])⟩)
  · refine Sigma.ext hT (heq_of_eq ?_)
    show β - Pi.single s 1 + Pi.single (least S) 1 = β
    funext i
    rw [hleast]
    by_cases hi : i = s
    · subst hi
      simp
      omega
    · simp [hi]

/-- The image of the generator of a face. -/
def stepValue (S : Face σ (j + 1)) : P.Chain j :=
  P.chainBasis j ⟨tailFace S, Pi.single (least S) 1⟩ -
    (hD.exists_normal (P.ord (faceExp S.1)) _ (P.chainBasis_mem_levelLE
      ⟨tailFace S, Pi.single (least S) 1⟩ (by rw [degree, single_least_add]))).choose

omit [IsOrderedCancelAddMonoid O] in
include hD in
/-- The image of a generator: a leading monomial minus a normal element, a cycle. -/
theorem exists_stepValue_eq (S : Face σ (j + 1)) : ∃ w ∈ P.normalSpan j,
    w ∈ P.levelLE j (P.ord (faceExp S.1)) ∧
      P.stepValue hD S = P.chainBasis j ⟨tailFace S, Pi.single (least S) 1⟩ - w ∧
      D (P.stepValue hD S) = 0 := by
  have hw := (hD.exists_normal (P.ord (faceExp S.1)) _ (P.chainBasis_mem_levelLE
    ⟨tailFace S, Pi.single (least S) 1⟩ (by rw [degree, single_least_add]))).choose_spec
  exact ⟨_, hw.1, hw.2.1, rfl, by rw [stepValue, map_sub, hw.2.2, sub_self]⟩

omit [IsOrderedCancelAddMonoid O] in
include hD in
/-- The image of a generator has the weight of its face. -/
theorem torus_smul_stepValue (S : Face σ (j + 1)) (μ : τ → ℤ) :
    (P.K (.ofAdd μ) - algebraMap k A (P.twistChar (faceExp S.1) (.ofAdd μ))) •
      P.stepValue hD S = 0 := by
  obtain ⟨w, hwN, -, hv, hcyc⟩ := P.exists_stepValue_eq hD S
  have hb : (P.K (.ofAdd μ) - algebraMap k A (P.twistChar (faceExp S.1) (.ofAdd μ))) •
      P.chainBasis j ⟨tailFace S, Pi.single (least S) 1⟩ = 0 := by
    rw [P.torus_smul_chainBasis, degree, single_least_add]
    exact (congrArg (fun c : k => c • P.chainBasis j _) (sub_self _)).trans
      (zero_smul k (P.chainBasis j _))
  refine hD.eq_zero _ ?_ (by rw [map_smul, hcyc, smul_zero])
  rw [hv, smul_sub, hb, zero_sub]
  exact neg_mem (P.torus_smul_mem_normalSpan μ _ hwN)

/-- The next differential. -/
def step : P.Chain (j + 1) →ₗ[A] P.Chain j :=
  ∑ S, (P.inducedLift _ (P.stepValue hD S) (P.torus_smul_stepValue hD S)).comp (LinearMap.proj S)

omit [IsOrderedCancelAddMonoid O] in
include hD in
/-- The next differential on a monomial. -/
theorem step_chainBasis (p : Index σ (j + 1)) :
    P.step hD (P.chainBasis (j + 1) p) = P.x p.2 • P.stepValue hD p.1 := by
  rw [step, LinearMap.sum_apply, Finset.sum_eq_single p.1]
  · rw [LinearMap.comp_apply, LinearMap.proj_apply, P.chainBasis_apply, Pi.single_eq_same,
      P.inducedBasis_apply, P.inducedLift_mk]
  · intro S _ hS
    rw [LinearMap.comp_apply, LinearMap.proj_apply, P.chainBasis_apply, Pi.single_eq_of_ne hS,
      map_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

omit [IsOrderedCancelAddMonoid O] in
include hD in
/-- The composite of two differentials is zero. -/
theorem comp_step : D.comp (P.step hD) = 0 := by
  refine LinearMap.ext fun y => ?_
  have hy : y ∈ span k (Set.range (P.chainBasis (j + 1))) := by
    rw [Module.Basis.span_eq]; trivial
  show D (P.step hD y) = 0
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p, rfl⟩ := hy
    obtain ⟨w, -, -, -, hcyc⟩ := P.exists_stepValue_eq hD p.1
    rw [P.step_chainBasis hD, map_smul, hcyc, smul_zero]
  | zero => rw [map_zero, map_zero]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | smul c a _ ha =>
    rw [← algebraMap_smul A c a, map_smul, map_smul, ha, smul_zero]

include hD in
/-- The next differential respects the order. -/
theorem step_mem_levelLE {o : O} {y : P.Chain (j + 1)} (hy : y ∈ P.levelLE (j + 1) o) :
    P.step hD y ∈ P.levelLE j o := by
  have hle : P.levelLE (j + 1) o ≤
      (P.levelLE j o).comap ((P.step hD).restrictScalars k) := by
    rw [levelLE, span_le]
    rintro _ ⟨p, hp, rfl⟩
    show P.step hD (P.chainBasis (j + 1) p) ∈ P.levelLE j o
    obtain ⟨w, -, hwF, hv, -⟩ := P.exists_stepValue_eq hD p.1
    rw [P.step_chainBasis hD]
    refine P.levelLE_mono j ?_ (P.x_smul_mem_levelLE p.2 (o := P.ord (faceExp p.1.1)) ?_)
    · exact le_of_eq_of_le (map_add _ _ _).symm hp
    · rw [hv]
      exact sub_mem (P.chainBasis_mem_levelLE _ (by rw [degree, single_least_add])) hwF
  exact hle hy

include hD in
/-- **The leading term of the next differential on a normal monomial.** -/
theorem exists_step_chainBasis_sub_mem {p : Index σ (j + 1)} (hp : IsNormal p) :
    ∃ c : k, c ≠ 0 ∧ P.step hD (P.chainBasis (j + 1) p) - c • P.chainBasis j (leadIndex p) ∈
      P.normalSpan j ⊔ P.levelLT j (P.ord (degree p)) := by
  obtain ⟨S, α⟩ := p
  obtain ⟨w, hwN, hwF, hv, -⟩ := P.exists_stepValue_eq hD S
  have hord : P.ord α + P.ord (faceExp S.1) = P.ord (degree (⟨S, α⟩ : Index σ (j + 1))) :=
    (map_add _ _ _).symm
  obtain ⟨c, hc, hlead⟩ := P.exists_x_smul_chainBasis α
    (⟨tailFace S, Pi.single (least S) 1⟩ : Index σ j)
  rw [degree, single_least_add, hord] at hlead
  refine ⟨c, hc, ?_⟩
  have hw : P.x α • w ∈ P.normalSpan j ⊔ P.levelLT j (P.ord (degree (⟨S, α⟩ : Index σ (j + 1)))) :=
      by
    have hmem : w ∈ span k (P.chainBasis j '' {q | IsNormal q ∧
        P.ord (degree q) ≤ P.ord (faceExp S.1)}) := by
      rw [(P.chainBasis j).mem_span_image]
      exact fun q hq => ⟨(P.chainBasis j).mem_span_image.1 hwN hq,
        (P.chainBasis j).mem_span_image.1 hwF hq⟩
    have hle : span k (P.chainBasis j '' {q | IsNormal q ∧
        P.ord (degree q) ≤ P.ord (faceExp S.1)}) ≤
        (P.normalSpan j ⊔ P.levelLT j (P.ord (degree (⟨S, α⟩ : Index σ (j + 1))))).comap
          (Algebra.lsmul k k (P.Chain j) (P.x α)) := by
      rw [span_le]
      rintro _ ⟨q, ⟨hqN, hqo⟩, rfl⟩
      show P.x α • P.chainBasis j q ∈ P.normalSpan j ⊔ P.levelLT j _
      rcases lt_or_eq_of_le hqo with hlt | heq
      · refine mem_sup_right (P.levelLE_le_levelLT j ?_
          (P.x_smul_mem_levelLE α (P.chainBasis_mem_levelLE q le_rfl)))
        rw [← hord]
        exact add_lt_add_right hlt _
      · have hdeg : q.2 + faceExp q.1.1 = faceExp S.1 := P.ord_injective heq
        have hsub : ∀ t ∈ q.1.1, t ∈ S.1 := fun t ht => by
          have := congrFun hdeg t
          by_contra h
          simp [faceExp, ht, h] at this
        have hleast : least S ∈ q.1.1 := by
          by_contra h
          have hγ : q.2 (least S) ≠ 0 := by
            have := congrFun hdeg (least S)
            simp [faceExp, h, least_mem S] at this
            omega
          obtain ⟨t, ht, hts⟩ := hqN _ hγ
          exact h (le_antisymm (least_le S (hsub t ht)) hts ▸ ht)
        obtain ⟨c', -, h'⟩ := P.exists_x_smul_chainBasis α q
        rw [heq, hord] at h'
        rw [show P.x α • P.chainBasis j q = c' • P.chainBasis j ⟨q.1, α + q.2⟩ +
          (P.x α • P.chainBasis j q - c' • P.chainBasis j ⟨q.1, α + q.2⟩) by abel]
        refine add_mem (mem_sup_left (smul_mem _ _ (subset_span ⟨_, fun r hr => ?_, rfl⟩)))
          (mem_sup_right h')
        by_cases hγ : q.2 r = 0
        · obtain ⟨t, ht, htr⟩ := hp r (by simpa [hγ] using hr)
          exact ⟨_, hleast, (least_le S ht).trans htr⟩
        · exact hqN r hγ
    exact hle hmem
  rw [P.step_chainBasis hD, hv, smul_sub, sub_sub, add_comm (P.x α • w), ← sub_sub]
  exact sub_mem (mem_sup_right hlead) hw

include hD in
/-- No nonzero normal element is a cycle of the next differential. -/
theorem eq_zero_of_step_eq_zero {u : P.Chain (j + 1)} (hu : u ∈ P.normalSpan (j + 1))
    (h0 : P.step hD u = 0) : u = 0 := by
  set b := P.chainBasis (j + 1)
  by_contra hne
  obtain ⟨p₀, hp₀, hmax⟩ := (b.repr u).support.exists_max_image (fun p => P.ord (degree p))
    (Finsupp.support_nonempty_iff.2 fun h => hne (b.repr.map_eq_zero_iff.1 h))
  have hnormal : ∀ p ∈ (b.repr u).support, IsNormal p := fun p hp => b.mem_span_image.1 hu hp
  set o := P.ord (degree p₀) with ho
  let φ := (P.chainBasis j).coord (leadIndex p₀)
  have hkill : P.normalSpan j ⊔ P.levelLT j o ≤ LinearMap.ker φ := by
    refine sup_le (span_le.2 ?_) (span_le.2 ?_) <;> rintro _ ⟨q, hq, rfl⟩
    · have : q ≠ leadIndex p₀ := fun e => not_isNormal_leadIndex p₀ (e ▸ hq)
      simp [φ, this]
    · have : q ≠ leadIndex p₀ := fun e => by
        have hq' : P.ord (degree q) < o := hq
        rw [e, degree_leadIndex] at hq'
        exact lt_irrefl _ hq'
      simp [φ, this]
  have hterm : ∀ p ∈ (b.repr u).support, p ≠ p₀ → φ (P.step hD (b p)) = 0 := by
    intro p hp hpne
    obtain ⟨c, -, h⟩ := P.exists_step_chainBasis_sub_mem hD (hnormal p hp)
    rcases lt_or_eq_of_le (hmax p hp) with hlt | heq
    · exact LinearMap.mem_ker.1 (hkill (mem_sup_right (P.levelLE_le_levelLT j hlt
        (P.step_mem_levelLE hD (P.chainBasis_mem_levelLE p le_rfl)))))
    · rw [heq] at h
      have h' := LinearMap.mem_ker.1 (hkill h)
      have hne' : leadIndex p ≠ leadIndex p₀ := fun e =>
        hpne (leadIndex_injOn (hnormal p hp) (hnormal p₀ hp₀) e)
      simpa [φ, hne'] using h'
  obtain ⟨c, hc, h⟩ := P.exists_step_chainBasis_sub_mem hD (hnormal p₀ hp₀)
  have hp₀val : φ (P.step hD (b p₀)) = c := by
    have h' := LinearMap.mem_ker.1 (hkill h)
    simpa [φ, sub_eq_zero] using h'
  have hu' : u = ∑ p ∈ (b.repr u).support, b.repr u p • b p := by
    conv_lhs => rw [← b.linearCombination_repr u]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
  have hz : φ (((P.step hD).restrictScalars k) u) = 0 := by
    rw [LinearMap.restrictScalars_apply, h0, map_zero]
  rw [hu', map_sum, map_sum, Finset.sum_eq_single p₀
    (fun p hp hpne => by
      rw [map_smul, map_smul, LinearMap.restrictScalars_apply, hterm p hp hpne, smul_zero])
    (fun h => absurd hp₀ h), map_smul, map_smul, LinearMap.restrictScalars_apply, hp₀val,
    smul_eq_mul] at hz
  exact mul_ne_zero (Finsupp.mem_support_iff.1 hp₀) hc hz

include hD in
/-- **The cycles are the images of normal elements of no larger order.** -/
theorem exists_step_eq (δ : σ → ℕ) : ∀ z ∈ P.levelLE j (P.ord δ), D z = 0 →
    ∃ w ∈ P.normalSpan (j + 1), w ∈ P.levelLE (j + 1) (P.ord δ) ∧ P.step hD w = z := by
  classical
  induction δ using P.wellFounded.induction with
  | _ δ ih =>
    intro z hz hDz
    set b := P.chainBasis j
    set Top := (b.repr z).support.filter fun q => ¬ IsNormal q ∧ P.ord (degree q) = P.ord δ
    have hsel : ∀ q ∈ Top, ∃ p : Index σ (j + 1), IsNormal p ∧ leadIndex p = q ∧
        ∃ c : k, c ≠ 0 ∧ P.step hD (P.chainBasis (j + 1) p) - c • b q ∈
          P.normalSpan j ⊔ P.levelLT j (P.ord δ) := by
      intro q hq
      obtain ⟨-, hqn, hqd⟩ := Finset.mem_filter.1 hq
      obtain ⟨p, hp, rfl⟩ := exists_leadIndex_eq q hqn
      obtain ⟨c, hc, h⟩ := P.exists_step_chainBasis_sub_mem hD hp
      rw [← degree_leadIndex, hqd] at h
      exact ⟨p, hp, rfl, c, hc, h⟩
    choose p hpN hpl c hc hpc using hsel
    set w := ∑ q : Top, ((c q.1 q.2)⁻¹ * b.repr z q.1) • P.chainBasis (j + 1) (p q.1 q.2)
    have hwN : w ∈ P.normalSpan (j + 1) :=
      sum_mem fun q _ => smul_mem _ _ (subset_span ⟨_, hpN q.1 q.2, rfl⟩)
    have hwF : w ∈ P.levelLE (j + 1) (P.ord δ) := sum_mem fun q _ => smul_mem _ _
      (P.chainBasis_mem_levelLE _ (by
        rw [← degree_leadIndex, hpl q.1 q.2, (Finset.mem_filter.1 q.2).2.2]))
    have hr : z - P.step hD w ∈ P.normalSpan j ⊔ P.levelLT j (P.ord δ) := by
      have e : z - P.step hD w = (z - ∑ q ∈ Top, b.repr z q • b q) -
          ∑ q : Top, ((c q.1 q.2)⁻¹ * b.repr z q.1) •
            (P.step hD (P.chainBasis (j + 1) (p q.1 q.2)) - c q.1 q.2 • b q.1) := by
        rw [← Finset.sum_coe_sort Top fun q => b.repr z q • b q]
        simp only [w, map_sum, LinearMap.map_smul_of_tower, smul_sub, smul_smul,
          Finset.sum_sub_distrib]
        rw [Finset.sum_congr rfl fun (q : Top) _ =>
          show ((c q.1 q.2)⁻¹ * b.repr z q.1 * c q.1 q.2) • b q.1 = b.repr z q.1 • b q.1 by
            rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (hc q.1 q.2), one_mul]]
        abel
      rw [e]
      refine sub_mem ?_ (sum_mem fun q _ => smul_mem _ _ (hpc q.1 q.2))
      rw [show z - ∑ q ∈ Top, b.repr z q • b q =
          ∑ q ∈ (b.repr z).support.filter (fun q => ¬ (¬ IsNormal q ∧ P.ord (degree q) = P.ord δ)),
            b.repr z q • b q by
        rw [sub_eq_iff_eq_add', Finset.sum_filter_add_sum_filter_not]
        conv_lhs => rw [← b.linearCombination_repr z]
        rw [Finsupp.linearCombination_apply, Finsupp.sum]]
      refine sum_mem fun q hq => smul_mem _ _ ?_
      obtain ⟨hqs, hq'⟩ := Finset.mem_filter.1 hq
      by_cases hqn : IsNormal q
      · exact mem_sup_left (subset_span ⟨q, hqn, rfl⟩)
      · exact mem_sup_right (subset_span ⟨q, lt_of_le_of_ne
          (b.mem_span_image.1 hz hqs) fun e => hq' ⟨hqn, e⟩, rfl⟩)
    have hDr : D (z - P.step hD w) = 0 := by
      rw [map_sub, hDz, ← LinearMap.comp_apply, P.comp_step hD]
      exact sub_zero _
    obtain ⟨n, hn, l, hl, hnl⟩ := mem_sup.1 hr
    by_cases hl0 : l = 0
    · rw [hl0, add_zero] at hnl
      rw [← hnl] at hDr
      rw [hD.eq_zero n hn hDr, eq_comm, sub_eq_zero] at hnl
      exact ⟨w, hwN, hwF, hnl.symm⟩
    · obtain ⟨δ', hlδ, hlt⟩ := P.exists_mem_levelLE_of_lt hl hl0
      obtain ⟨wl, hwlN, hwlF, hwlD⟩ := hD.exists_normal _ l hlδ
      have hnwl : n + wl = 0 := hD.eq_zero _ (add_mem hn hwlN) (by
        rw [map_add, hwlD, ← map_add, hnl, hDr])
      have hr' : z - P.step hD w ∈ P.levelLE j (P.ord δ') := by
        rw [← hnl, eq_neg_of_add_eq_zero_left hnwl]
        exact add_mem (neg_mem hwlF) hlδ
      obtain ⟨w', hw'N, hw'F, hw'⟩ := ih δ' hlt _ hr' hDr
      exact ⟨w + w', add_mem hwN hw'N, add_mem hwF (P.levelLE_mono _ hlt.le hw'F),
        by rw [map_add, hw']; abel⟩

include hD in
/-- The next differential is normalised. -/
theorem isNormalised_step : P.IsNormalised (P.step hD) where
  eq_zero _ hy h := P.eq_zero_of_step_eq_zero hD hy h
  exists_normal o y hy := by
    by_cases h0 : P.step hD y = 0
    · exact ⟨0, zero_mem _, zero_mem _, by rw [map_zero, h0]⟩
    · obtain ⟨δ, hδ, hle⟩ := P.exists_mem_levelLE (P.step_mem_levelLE hD hy) h0
      obtain ⟨w, hw, hwF, hwy⟩ := P.exists_step_eq hD δ _ hδ
        (LinearMap.congr_fun (P.comp_step hD) y)
      exact ⟨w, hw, P.levelLE_mono _ hle hwF, hwy⟩

include hD in
/-- **The next differential presents the cycles** of a normalised map. -/
theorem exists_shortExact_ker :
    ∃ (i : ModuleCat.of A (LinearMap.ker (P.step hD)) ⟶ ModuleCat.of A (P.Chain (j + 1)))
      (p : ModuleCat.of A (P.Chain (j + 1)) ⟶ ModuleCat.of A (LinearMap.ker D)) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact := by
  let i : ModuleCat.of A (LinearMap.ker (P.step hD)) ⟶ ModuleCat.of A (P.Chain (j + 1)) :=
    ModuleCat.ofHom (LinearMap.ker (P.step hD)).subtype
  let p : ModuleCat.of A (P.Chain (j + 1)) ⟶ ModuleCat.of A (LinearMap.ker D) :=
    ModuleCat.ofHom ((P.step hD).codRestrict (LinearMap.ker D)
      fun y => LinearMap.congr_fun (P.comp_step hD) y)
  have w : i ≫ p = 0 := ModuleCat.hom_ext (LinearMap.ext fun y => Subtype.ext y.2)
  refine ⟨i, p, w, ShortComplex.ShortExact.mk' ?_ ?_ ?_⟩
  · refine (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 fun y => ⟨fun hy =>
      ⟨⟨y, congrArg Subtype.val hy⟩, rfl⟩, ?_⟩
    rintro ⟨z, rfl⟩
    exact Subtype.ext z.2
  · exact (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  · refine (ModuleCat.epi_iff_surjective _).2 fun z => ?_
    obtain ⟨δ, hδ⟩ := P.exists_mem_levelLE' (z : P.Chain j)
    obtain ⟨w', -, -, hw'⟩ := P.exists_step_eq hD δ _ hδ z.2
    exact ⟨w', Subtype.ext hw'⟩

end Step

/-- The cycles of a normalised map have finite `Ext`. -/
theorem hasFiniteExt_ker : ∀ (d j : ℕ), Fintype.card σ < j + d → ∀ {Q : Type u} [AddCommGroup Q]
    [Module A Q] (D : P.Chain j →ₗ[A] Q), P.IsNormalised D →
      ModuleCat.HasFiniteExt k (ModuleCat.of A (LinearMap.ker D))
  | 0, j, hj, Q, _, _, D, hD => by
    have : IsEmpty (Face σ j) := ⟨fun S => by
      have := S.1.card_le_univ
      rw [S.2] at this
      omega⟩
    exact ModuleCat.hasFiniteExt_of_subsingleton _
  | d + 1, j, hj, Q, _, _, D, hD => by
    obtain ⟨i, p, w, hS⟩ := P.exists_shortExact_ker hD
    exact ModuleCat.HasFiniteExt.of_shortExact_right hS
      (hasFiniteExt_ker d (j + 1) (by omega) (P.step hD) (P.isNormalised_step hD))
      (ModuleCat.hasFiniteExt_pi (fun S : Face σ (j + 1) =>
        ModuleCat.of A (P.Induced (P.twistChar (faceExp S.1))))
        fun S => P.hasFiniteExt_induced _)

omit [IsOrderedCancelAddMonoid O] in
/-- The module of a character that is one on the torus is the image of a normalised map. -/
theorem exists_isNormalised_augmentationModule (ε : A →ₐ[k] k)
    (hK : ∀ μ, ε (P.K (.ofAdd μ)) = 1) :
    ∃ D : P.Chain 0 →ₗ[A] ε.augmentationModule, P.IsNormalised D ∧ Function.Surjective D := by
  let : Module A k := Module.compHom k ε.toRingHom
  let S₀ : Face σ 0 := ⟨∅, rfl⟩
  have hexp : faceExp (∅ : Finset σ) = 0 := funext fun i => by simp [faceExp]
  have hv : ∀ μ, (P.K (.ofAdd μ) -
      algebraMap k A (P.twistChar (faceExp S₀.1) (.ofAdd μ))) • (1 : k) = 0 := fun μ => by
    show ε (P.K (.ofAdd μ) - algebraMap k A (P.twistChar (faceExp S₀.1) (.ofAdd μ))) * 1 = 0
    rw [map_sub, hK, AlgHom.commutes, mul_one]
    show 1 - P.twist μ (faceExp ∅) = 0
    rw [hexp, P.twist_exp_zero, sub_self]
  let D : P.Chain 0 →ₗ[A] k :=
    (P.inducedLift (P.twistChar (faceExp S₀.1)) (1 : k) hv).comp (LinearMap.proj S₀)
  have hface : ∀ S : Face σ 0, S = S₀ := fun S => Subtype.ext (Finset.card_eq_zero.1 S.2)
  have hDs : ∀ (c : k) (y : P.Chain 0), D (c • y) = c * D y := fun c y => by
    rw [← algebraMap_smul A c y, map_smul]
    show ε (algebraMap k A c) * D y = c * D y
    rw [AlgHom.commutes]
    rfl
  have hzero : ∀ p : Index σ 0, IsNormal p → p = ⟨S₀, 0⟩ := by
    rintro ⟨S, α⟩ hp
    obtain rfl := hface S
    refine Sigma.ext rfl (heq_of_eq (funext fun r => ?_))
    by_contra hr
    obtain ⟨t, ht, -⟩ := hp r hr
    simp [S₀] at ht
  have hD₀ : D (P.chainBasis 0 ⟨S₀, 0⟩) = 1 := by
    show P.inducedLift _ _ hv (P.chainBasis 0 ⟨S₀, 0⟩ S₀) = _
    rw [P.chainBasis_apply, Pi.single_eq_same, P.inducedBasis_apply, P.inducedLift_mk, P.x_zero,
      one_smul]
  have hD : P.IsNormalised D :=
    { eq_zero := fun y hy h => by
        have hy' : y ∈ span k {P.chainBasis 0 ⟨S₀, 0⟩} := by
          refine span_mono ?_ hy
          rintro _ ⟨p, hp, rfl⟩
          rw [hzero p hp]
          rfl
        obtain ⟨c, rfl⟩ := mem_span_singleton.1 hy'
        rw [hDs, hD₀, mul_one] at h
        rw [h, zero_smul]
      exists_normal := fun o y hy => by
        by_cases hy0 : y = 0
        · exact ⟨0, zero_mem _, zero_mem _, by rw [hy0]⟩
        obtain ⟨δ, -, hle⟩ := P.exists_mem_levelLE hy hy0
        refine ⟨D y • P.chainBasis 0 ⟨S₀, 0⟩, smul_mem _ _ (subset_span ⟨_, ?_, rfl⟩),
          smul_mem _ _ (P.chainBasis_mem_levelLE _ ?_), ?_⟩
        · intro r hr
          exact absurd rfl hr
        · show P.ord (0 + faceExp S₀.1) ≤ o
          rw [zero_add, hexp]
          exact (P.ord_zero_le δ).trans hle
        · rw [hDs, hD₀, mul_one] }
  have hs : Function.Surjective D := fun c => ⟨c • P.chainBasis 0 ⟨S₀, 0⟩, by
    rw [hDs, hD₀, mul_one]⟩
  exact ⟨D, hD, hs⟩

/-- **The module of a character of an algebra with a leading basis has finite `Ext`** when the
character is one on the torus. -/
theorem hasFiniteExt_augmentationModule (ε : A →ₐ[k] k)
    (hK : ∀ μ, ε (P.K (.ofAdd μ)) = 1) :
    ModuleCat.HasFiniteExt k ε.augmentationModule := by
  obtain ⟨D, hD, hs⟩ := P.exists_isNormalised_augmentationModule ε hK
  exact ModuleCat.HasFiniteExt.of_shortExact_right (LinearMap.shortExact_shortComplexKer hs)
    (P.hasFiniteExt_ker (Fintype.card σ + 1) 0 (by omega) D hD)
    (ModuleCat.hasFiniteExt_pi (fun S : Face σ 0 =>
      ModuleCat.of A (P.Induced (P.twistChar (faceExp S.1)))) fun S => P.hasFiniteExt_induced _)

end LeadingPBW

end
