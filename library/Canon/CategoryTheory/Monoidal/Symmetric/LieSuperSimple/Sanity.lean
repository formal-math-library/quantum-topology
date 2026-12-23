import Canon.CategoryTheory.Monoidal.Symmetric.LieSuperSimple
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.FinCases
import Canon.Models.OspOneTwo
import Canon.Lemmas.LieSuper.GradedExamples
import Canon.CategoryTheory.Monoidal.Symmetric.LieObject.Sanity

noncomputable section

open Matrix

namespace LieSuperSimpleSanity

open LieSuperalgebra.Witness

section Props

variable (k : Type*) [Field k]

/-- The first summand of `so₃ ⊕ so₃` is a graded ideal. -/
theorem isGradedIdeal_so3Sq_inl : (so3Sq k).IsGradedIdeal (inlIdeal k) := {
  homogeneous _ hx i := decompose_evenGrading_mem k _ _ hx i
  bracket_mem x y hy := by
    obtain ⟨a, rfl⟩ := LinearMap.mem_range.1 hy
    exact LinearMap.mem_range.2 ⟨x.1 ⨯₃ a, by simp [so3Sq]⟩ }

/-- The second summand of `so₃ ⊕ so₃` is a graded ideal. -/
theorem isGradedIdeal_so3Sq_inr : (so3Sq k).IsGradedIdeal (inrIdeal k) := {
  homogeneous _ hx i := decompose_evenGrading_mem k _ _ hx i
  bracket_mem x y hy := by
    obtain ⟨a, rfl⟩ := LinearMap.mem_range.1 hy
    exact LinearMap.mem_range.2 ⟨x.2 ⨯₃ a, by simp [so3Sq]⟩ }

/-- In the abelian super plane `k^{1|1}` the diagonal `k (1, 1)` absorbs the (zero) bracket but is
not homogeneous, hence is not a graded ideal. -/
theorem not_isGradedIdeal_diagonal :
    ¬ (abelianPlane k).IsGradedIdeal (Submodule.span k {((1 : k), (1 : k))}) := by
  intro h
  have h0 := h.homogeneous _ (Submodule.mem_span_singleton_self _) 0
  have e : (DirectSum.decompose (superPlane k) ((1 : k), (1 : k)) 0 : k × k) = (1, 0) := by
    have : ((1 : k), (1 : k)) = LinearMap.inl k k k 1 + LinearMap.inr k k k 1 := by simp
    rw [this, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
      DirectSum.decompose_of_mem_same _ (inl_mem_superPlane k 1),
      DirectSum.decompose_of_mem_ne _ (inr_mem_superPlane k 1) (by decide)]
    simp
  rw [e] at h0
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h0
  have h1 := congrArg Prod.fst ha
  have h2 := congrArg Prod.snd ha
  simp only [Prod.smul_mk, smul_eq_mul, mul_one] at h1 h2
  exact one_ne_zero (h1.symm.trans h2)

/-- `so₃`, purely even and over any field, is simple. -/
theorem isSimple_so3 : (so3 k).IsSimple := {
  bracket_ne_zero h := by
    have := congrArg (fun f => f ![1, 0, 0] ![0, 1, 0] 2) h
    simp [so3, cross_apply] at this
  eq_bot_or_eq_top J hJ := by
    by_cases h : J = ⊥
    · exact Or.inl h
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff J).1 h
    exact Or.inr (eq_top_of_cross_closed k J (fun w v hv => hJ.bracket_mem w v hv) hv hv0) }

/-- A line in `so₃` is not a graded ideal: it is homogeneous and closed under the bracket, but
`[e₁, e₀] = -e₂` leaves the line through `e₀`. -/
theorem not_isGradedIdeal_so3_line :
    ¬ (so3 k).IsGradedIdeal (Submodule.span k {(![1, 0, 0] : Fin 3 → k)}) := by
  intro h
  have h1 := h.bracket_mem ![0, 1, 0] _ (Submodule.mem_span_singleton_self _)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
  have h2 := congrFun hc 2
  simp [so3, cross_apply] at h2

/-- The odd line with zero bracket is not simple, although its only graded ideals are `0` and
the line itself: the condition that the bracket is not zero is what excludes it. -/
theorem not_isSimple_oddLine :
    ¬ (oddLine k).IsSimple ∧ ∀ J, (oddLine k).IsGradedIdeal J → J = ⊥ ∨ J = ⊤ :=
  ⟨fun h => h.bracket_ne_zero rfl, fun J _ => Ideal.eq_bot_or_top J⟩

/-- `so₃ ⊕ so₃` is not simple: its first summand is a proper non-zero graded ideal. -/
theorem not_isSimple_so3Sq : ¬ (so3Sq k).IsSimple := fun h =>
  (h.eq_bot_or_eq_top _ (isGradedIdeal_so3Sq_inl k)).elim (inlIdeal_ne_bot k) (inlIdeal_ne_top k)

end Props

section FormPlumbing

variable {k : Type*} [Field k] {L : Type*} [AddCommGroup L] [Module k L]
  {𝓛 : ZMod 2 → Submodule k L} [DirectSum.Decomposition 𝓛]

/-- For an even bilinear form, pairing a homogeneous `y ∈ Lᵢ` with `z` sees only the
component `zᵢ`. -/
theorem form_decompose_eq_of_even (B : L →ₗ[k] L →ₗ[k] k)
    (heven : ∀ i j x y, x ∈ 𝓛 i → y ∈ 𝓛 j → i ≠ j → B x y = 0) {i : ZMod 2} {y : L}
    (hy : y ∈ 𝓛 i) (z : L) : B y (DirectSum.decompose 𝓛 z i) = B y z := by
  induction z using DirectSum.Decomposition.inductionOn 𝓛 with
  | zero => rw [DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
  | @homogeneous l m =>
    by_cases hl : l = i
    · subst hl
      rw [DirectSum.decompose_of_mem_same _ m.2]
    · rw [DirectSum.decompose_of_mem_ne _ m.2 hl, map_zero, heven i l y m hy m.2 (Ne.symm hl)]
  | add a b ha hb =>
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, map_add, map_add, ha, hb]

end FormPlumbing

section Summands

variable {k : Type*} [Field k] {L : Type*} [AddCommGroup L] [Module k L]
  {𝓛 : ZMod 2 → Submodule k L} [DirectSum.Decomposition 𝓛]

/-- A graded ideal absorbs the bracket on the right too: `[y, x] ∈ J` for `y ∈ J` and every `x`
(super skew-symmetry on the homogeneous components of `y`, which lie in `J`). -/
theorem bracket_mem_right_of_isGradedIdeal {g : LieSuperalgebra 𝓛} {J : Submodule k L}
    (hJ : g.IsGradedIdeal J) {y : L} (hy : y ∈ J) (x : L) : g.bracket y x ∈ J := by
  classical
  rw [← DirectSum.sum_support_decompose 𝓛 y, map_sum, LinearMap.sum_apply]
  refine J.sum_mem fun i _ => ?_
  have hyi : (DirectSum.decompose 𝓛 y i : L) ∈ J := hJ.homogeneous y hy i
  induction x using DirectSum.Decomposition.inductionOn 𝓛 with
  | zero => rw [map_zero]; exact J.zero_mem
  | homogeneous m =>
    rw [g.skew i _ _ _ (DirectSum.decompose 𝓛 y i).2 m.2]
    exact J.neg_mem (J.smul_mem _ (hJ.bracket_mem _ _ hyi))
  | add a b ha hb => rw [map_add]; exact J.add_mem ha hb

/-- Two graded ideals that meet only in `0` commute: `[I, J] ⊆ I ∩ J = 0`. -/
theorem bracket_eq_zero_of_disjoint {g : LieSuperalgebra 𝓛} {I J : Submodule k L}
    (hI : g.IsGradedIdeal I) (hJ : g.IsGradedIdeal J) (hIJ : Disjoint I J) {x y : L}
    (hx : x ∈ I) (hy : y ∈ J) : g.bracket x y = 0 :=
  Submodule.disjoint_def.1 hIJ _
    (LieSuperSimpleSanity.bracket_mem_right_of_isGradedIdeal hI hx y) (hJ.bracket_mem x y hy)

/-- For `L` the internal direct sum of graded ideals `Jᵢ`, a subspace `I ≤ Jᵢ` is a graded ideal
of `g` iff it is a graded ideal of `Jᵢ` with the restricted bracket and grading: homogeneous, and
`[x, y] ∈ I` for `x ∈ Jᵢ` and `y ∈ I`. -/
theorem isGradedIdeal_iff_of_le_summand {g : LieSuperalgebra 𝓛} {ι : Type*} [DecidableEq ι]
    {J : ι → Submodule k L} (hJ : ∀ i, g.IsGradedIdeal (J i)) (hint : DirectSum.IsInternal J)
    {i : ι} {I : Submodule k L} (hI : I ≤ J i) :
    g.IsGradedIdeal I ↔ (∀ x ∈ I, ∀ j, (DirectSum.decompose 𝓛 x j : L) ∈ I) ∧
      ∀ x ∈ J i, ∀ y ∈ I, g.bracket x y ∈ I := by
  refine ⟨fun h => ⟨h.homogeneous, fun x _ y hy => h.bracket_mem x y hy⟩,
    fun h => ⟨h.1, fun x y hy => ?_⟩⟩
  have hx : x ∈ ⨆ j, J j := by rw [hint.submodule_iSup_eq_top]; exact Submodule.mem_top
  refine Submodule.iSup_induction J (motive := fun z => g.bracket z y ∈ I) hx (fun j z hz => ?_)
    (by rw [map_zero, LinearMap.zero_apply]; exact I.zero_mem)
    (fun a b ha hb => by rw [map_add, LinearMap.add_apply]; exact I.add_mem ha hb)
  by_cases hji : j = i
  · subst hji
    exact h.2 z hz y hy
  · rw [LieSuperSimpleSanity.bracket_eq_zero_of_disjoint (hJ j) (hJ i)
      (hint.submodule_iSupIndep.pairwiseDisjoint hji) hz (hI hy)]
    exact I.zero_mem

/-- The meet of two graded ideals is a graded ideal. -/
theorem isGradedIdeal_inf {g : LieSuperalgebra 𝓛} {I J : Submodule k L}
    (hI : g.IsGradedIdeal I) (hJ : g.IsGradedIdeal J) : g.IsGradedIdeal (I ⊓ J) :=
  ⟨fun x hx i => ⟨hI.homogeneous x hx.1 i, hJ.homogeneous x hx.2 i⟩,
    fun x y hy => ⟨hI.bracket_mem x y hy.1, hJ.bracket_mem x y hy.2⟩⟩

/-- A supremum of graded ideals is a graded ideal. -/
theorem isGradedIdeal_iSup {g : LieSuperalgebra 𝓛} {ι : Sort*} {J : ι → Submodule k L}
    (hJ : ∀ i, g.IsGradedIdeal (J i)) : g.IsGradedIdeal (⨆ i, J i) := by
  refine ⟨fun x hx j => ?_, fun x y hy => ?_⟩
  · refine Submodule.iSup_induction J
      (motive := fun z => (DirectSum.decompose 𝓛 z j : L) ∈ ⨆ i, J i) hx
      (fun i z hz => Submodule.mem_iSup_of_mem i ((hJ i).homogeneous z hz j)) ?_ ?_
    · rw [DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
      exact Submodule.zero_mem _
    · intro a b ha hb
      rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
      exact Submodule.add_mem _ ha hb
  · refine Submodule.iSup_induction J (motive := fun z => g.bracket x z ∈ ⨆ i, J i) hy
      (fun i z hz => Submodule.mem_iSup_of_mem i ((hJ i).bracket_mem x z hz)) ?_ ?_
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a b ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb

/-- For an even invariant form, the orthogonal `{z | ∀ y ∈ I, B y z = 0}` of a graded ideal is a
graded ideal. -/
theorem isGradedIdeal_orthogonal {g : LieSuperalgebra 𝓛} (B : L →ₗ[k] L →ₗ[k] k)
    (heven : ∀ i j x y, x ∈ 𝓛 i → y ∈ 𝓛 j → i ≠ j → B x y = 0)
    (hinv : ∀ x y z, B (g.bracket x y) z = B x (g.bracket y z)) {I : Submodule k L}
    (hI : g.IsGradedIdeal I) : g.IsGradedIdeal (⨅ y : I, LinearMap.ker (B y)) := by
  classical
  have mem : ∀ z, z ∈ (⨅ y : I, LinearMap.ker (B y)) ↔ ∀ y ∈ I, B y z = 0 := fun z => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall]
  refine ⟨fun z hz j => (mem _).2 fun y hy => ?_, fun w z hz => (mem _).2 fun y hy => ?_⟩
  · rw [← DirectSum.sum_support_decompose 𝓛 y, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hyi := (DirectSum.decompose 𝓛 y i).2
    by_cases hij : i = j
    · subst hij
      rw [LieSuperSimpleSanity.form_decompose_eq_of_even B heven hyi z]
      exact (mem z).1 hz _ (hI.homogeneous y hy i)
    · exact heven i j _ _ hyi (DirectSum.decompose 𝓛 z j).2 hij
  · rw [← hinv]
    exact (mem z).1 hz _ (LieSuperSimpleSanity.bracket_mem_right_of_isGradedIdeal hI hy w)

/-- In finite dimension, below a non-zero graded ideal lies a minimal non-zero graded ideal. -/
theorem exists_minimal_isGradedIdeal_le [FiniteDimensional k L] {g : LieSuperalgebra 𝓛}
    {M : Submodule k L} (hM : g.IsGradedIdeal M) (hM0 : M ≠ ⊥) :
    ∃ I, g.IsGradedIdeal I ∧ I ≠ ⊥ ∧ I ≤ M ∧
      ∀ I', g.IsGradedIdeal I' → I' ≤ I → I' = ⊥ ∨ I' = I := by
  classical
  have hex : ∃ n, ∃ I, g.IsGradedIdeal I ∧ I ≠ ⊥ ∧ I ≤ M ∧ Module.finrank k I = n :=
    ⟨_, M, hM, hM0, le_rfl, rfl⟩
  obtain ⟨I, hI, hI0, hIM, hIn⟩ := Nat.find_spec hex
  refine ⟨I, hI, hI0, hIM, fun I' hI' hI'I => ?_⟩
  by_cases h : I' = ⊥
  · exact Or.inl h
  · refine Or.inr (Submodule.eq_of_le_of_finrank_le hI'I ?_)
    rw [hIn]
    exact Nat.find_min' hex ⟨I', hI', h, hI'I.trans hIM, rfl⟩

end Summands

/-- `so₃(ℂ) ≅ sl₂(ℂ)` is simple. -/
theorem isSimple_so3_complex : (so3 ℂ).IsSimple := isSimple_so3 ℂ

/-- `so₃(ℂ) ⊕ 0` is a graded ideal of `so₃(ℂ) ⊕ so₃(ℂ)`.  The grading is purely even, so every
subspace is homogeneous here (`decompose_evenGrading_mem`) and only the bracket matters. -/
theorem isGradedIdeal_so3Sq_complex : (so3Sq ℂ).IsGradedIdeal (inlIdeal ℂ) :=
  isGradedIdeal_so3Sq_inl ℂ

section OspOneTwoBlock

/-- The decomposition of `osp(1|2)` into its even part `sl₂` and its odd part `k²`. -/
scoped instance decompositionOsp12 (k : Type*) [Field k] :
    DirectSum.Decomposition (OspOneTwo.grading k) :=
  (OspOneTwo.grading_isInternal k).chooseDecomposition

/-- The decomposition of `osp(1|2) ⊕ osp(1|2)` into its even part and its odd part. -/
scoped instance decompositionOsp12Sq (k : Type*) [Field k] :
    DirectSum.Decomposition (OspOneTwo.grading₂ k) :=
  (OspOneTwo.grading₂_isInternal k).chooseDecomposition

variable {k : Type*} [Field k]

/-- Two graded ideals that meet in `0` bracket to zero, with the elements and their memberships
taken in the order `x, x ∈ I, y, y ∈ J`: `[x, y]` lies in `J` by absorption and in `I` by right
absorption (`bracket_mem_right_of_isGradedIdeal`). -/
theorem bracket_eq_zero_of_disjoint_of_mem {L : Type*} [AddCommGroup L] [Module k L]
    {𝓛 : ZMod 2 → Submodule k L} [DirectSum.Decomposition 𝓛] {g : LieSuperalgebra 𝓛}
    {I J : Submodule k L} (hI : g.IsGradedIdeal I) (hJ : g.IsGradedIdeal J) (hIJ : Disjoint I J)
    (x : L) (hx : x ∈ I) (y : L) (hy : y ∈ J) : g.bracket x y = 0 :=
  (Submodule.disjoint_def.1 hIJ) _ (bracket_mem_right_of_isGradedIdeal hI hx y)
    (hJ.bracket_mem x y hy)

/-- The orthosymplectic Lie superalgebra `osp(1|2)`, of super dimension `(3|2)`.  The carrier is
`k³ × k²`; the even part `k³ × 0` is `sl₂` with `(p, q, r) ↔ [[p, q], [r, -p]]` and the commutator
bracket; the odd part `0 × k²` is the standard representation of `sl₂`; two odd vectors bracket
to the traceless matrix `w ↦ u ω(v, w) + v ω(u, w)`, where `ω(v, w) = v₀ w₁ - v₁ w₀`. -/
def osp12 (k : Type*) [Field k] : LieSuperalgebra (OspOneTwo.grading k) := OspOneTwo.lie k

/-- Identification of the bracket of `osp(1|2)` on pairs `(even, odd)`. -/
theorem osp12_bracket (x y : OspOneTwo.Carrier k) :
    (osp12 k).bracket x y = (OspOneTwo.slBracket k x.1 y.1 + OspOneTwo.sym k x.2 y.2,
      OspOneTwo.act k x.1 y.2 - OspOneTwo.act k y.1 x.2) := rfl

/-- `osp(1|2)` is simple when `2 ≠ 0` in `k`. -/
theorem isSimple_osp12 (h2 : (2 : k) ≠ 0) : (osp12 k).IsSimple := {
  bracket_ne_zero := OspOneTwo.bracket_ne_zero k
  eq_bot_or_eq_top J hJ := OspOneTwo.eq_bot_or_eq_top k h2 J hJ.homogeneous hJ.bracket_mem }

/-- On odd elements the bracket is symmetric (the field `skew` at `i = j = 1`, true of every Lie
superalgebra); at `osp(1|2)` it is moreover not zero there. -/
theorem osp12_bracket_odd :
    (∀ x ∈ OspOneTwo.grading ℂ 1, ∀ y ∈ OspOneTwo.grading ℂ 1,
      (osp12 ℂ).bracket x y = (osp12 ℂ).bracket y x) ∧
    ∃ x ∈ OspOneTwo.grading ℂ 1, ∃ y ∈ OspOneTwo.grading ℂ 1, (osp12 ℂ).bracket x y ≠ 0 := by
  refine ⟨fun x hx y hy => ?_, OspOneTwo.exists_odd_bracket_ne_zero ℂ⟩
  rw [(osp12 ℂ).skew 1 1 x y hx hy]
  simp [ZMod.val_one]

/-- The bracket of `osp(1|2)` is not zero on two odd elements. -/
theorem osp12_exists_odd_bracket_ne_zero :
    ∃ x ∈ OspOneTwo.grading ℂ 1, ∃ y ∈ OspOneTwo.grading ℂ 1, (osp12 ℂ).bracket x y ≠ 0 :=
  OspOneTwo.exists_odd_bracket_ne_zero ℂ

/-- The even part `sl₂ ⊕ 0` of `osp(1|2)` is not a graded ideal (it is homogeneous but does not
absorb the bracket), whereas for a purely even grading every subspace is homogeneous. -/
theorem not_isGradedIdeal_even_osp12 :
    ¬ (osp12 ℂ).IsGradedIdeal (OspOneTwo.grading ℂ 0) := fun h =>
  OspOneTwo.not_bracket_mem_even ℂ h.bracket_mem

/-- `osp(1|2)` over `ℂ` is simple. -/
theorem isSimple_osp12_complex : (osp12 ℂ).IsSimple := isSimple_osp12 two_ne_zero

/-- `osp(1|2)` is simple and its odd part is not zero, while the zero superalgebra is not simple
and the odd part of the purely even grading of `so₃ ⊕ so₃` is zero. -/
theorem osp12_separation :
    (osp12 ℂ).IsSimple ∧ ¬ (unitLie ℂ).IsSimple ∧ OspOneTwo.grading ℂ 1 ≠ ⊥ ∧
      evenGrading ℂ ((Fin 3 → ℂ) × (Fin 3 → ℂ)) 1 = ⊥ :=
  ⟨isSimple_osp12_complex, fun h => h.bracket_ne_zero rfl, fun h => by
    have hm : ((0, ![1, 0]) : OspOneTwo.Carrier ℂ) ∈ OspOneTwo.grading ℂ 1 :=
      (OspOneTwo.mem_grading_one ℂ).2 ⟨_, rfl⟩
    rw [h, Submodule.mem_bot] at hm
    have := congrArg (fun p => p.2 0) hm
    simp at this, by rw [evenGrading, if_neg (by decide)]⟩

/-- `osp(1|2)` is simple and its odd part is not zero, while the zero superalgebra is not
simple. -/
theorem osp12_separation_simple :
    (osp12 ℂ).IsSimple ∧ ¬ (unitLie ℂ).IsSimple ∧ OspOneTwo.grading ℂ 1 ≠ ⊥ :=
  ⟨osp12_separation.1, osp12_separation.2.1, osp12_separation.2.2.1⟩

/-- `osp(1|2) ⊕ osp(1|2)`, of super dimension `(6|4)`: the carrier is `(k³ × k³) × (k² × k²)`,
the two copies of `sl₂` even and the two copies of `k²` odd, with the bracket of `osp12` on each
copy and `[copy 1, copy 2] = 0`. -/
def osp12Sq (k : Type*) [Field k] : LieSuperalgebra (OspOneTwo.grading₂ k) := OspOneTwo.lie₂ k

/-- Identification of the bracket of `osp(1|2) ⊕ osp(1|2)`: componentwise. -/
theorem osp12Sq_bracket (x y : OspOneTwo.Carrier₂ k) :
    (osp12Sq k).bracket x y =
      OspOneTwo.ι₁ k ((osp12 k).bracket (OspOneTwo.π₁ k x) (OspOneTwo.π₁ k y)) +
        OspOneTwo.ι₂ k ((osp12 k).bracket (OspOneTwo.π₂ k x) (OspOneTwo.π₂ k y)) := rfl

/-- The first summand `osp(1|2) ⊕ 0` is a graded ideal. -/
theorem isGradedIdeal_osp12Sq_fst : (osp12Sq k).IsGradedIdeal (OspOneTwo.ideal₁ k) := {
  homogeneous x hx i := by
    obtain ⟨z, rfl⟩ := hx
    rw [OspOneTwo.decompose₂_ι₁]
    exact ⟨_, rfl⟩
  bracket_mem := OspOneTwo.bracket₂_ideal₁ k }

/-- The second summand `0 ⊕ osp(1|2)` is a graded ideal. -/
theorem isGradedIdeal_osp12Sq_snd : (osp12Sq k).IsGradedIdeal (OspOneTwo.ideal₂ k) := {
  homogeneous x hx i := by
    obtain ⟨z, rfl⟩ := hx
    rw [OspOneTwo.decompose₂_ι₂]
    exact ⟨_, rfl⟩
  bracket_mem := OspOneTwo.bracket₂_ideal₂ k }

/-- `osp(1|2) ⊕ osp(1|2)` is not simple: `osp(1|2) ⊕ 0` is a graded ideal other than `0` and all. -/
theorem not_isSimple_osp12Sq : ¬ (osp12Sq k).IsSimple := fun h => by
  have hne : ∀ z : OspOneTwo.Carrier k, z ≠ 0 → OspOneTwo.ι₂ k z ∉ OspOneTwo.ideal₁ k := by
    rintro z hz ⟨w, hw⟩
    have h2 := congrArg (OspOneTwo.π₂ k) hw
    rw [OspOneTwo.π₂_ι₂, OspOneTwo.π₂_ι₁] at h2
    exact hz h2.symm
  have e0 : ((0, ![1, 0]) : OspOneTwo.Carrier k) ≠ 0 := fun h0 => by
    have := congrArg (fun p => p.2 0) h0
    simp at this
  rcases h.eq_bot_or_eq_top _ isGradedIdeal_osp12Sq_fst with hb | ht
  · have hm : OspOneTwo.ι₁ k (0, ![1, 0]) ∈ OspOneTwo.ideal₁ k := ⟨_, rfl⟩
    rw [hb, Submodule.mem_bot] at hm
    have := congrArg (OspOneTwo.π₁ k) hm
    rw [OspOneTwo.π₁_ι₁, map_zero] at this
    exact e0 this
  · exact hne _ e0 (by rw [ht]; exact Submodule.mem_top)

/-- `[ideal₁, ideal₂] = 0` in `osp(1|2) ⊕ osp(1|2)`, read from the general statement for two
graded ideals meeting in `0` (`bracket_eq_zero_of_disjoint_of_mem`). -/
theorem osp12Sq_bracket_fst_snd : ∀ x ∈ OspOneTwo.ideal₁ ℂ, ∀ y ∈ OspOneTwo.ideal₂ ℂ,
    (osp12Sq ℂ).bracket x y = 0 :=
  bracket_eq_zero_of_disjoint_of_mem isGradedIdeal_osp12Sq_fst isGradedIdeal_osp12Sq_snd
    (OspOneTwo.isCompl_ideal ℂ).disjoint

/-- `osp(1|2) ⊕ osp(1|2)` is not simple, although it is not zero and its odd part is not
zero. -/
theorem osp12Sq_separation :
    ¬ (osp12Sq ℂ).IsSimple ∧ (⊤ : Submodule ℂ (OspOneTwo.Carrier₂ ℂ)) ≠ ⊥ ∧
      OspOneTwo.grading₂ ℂ 1 ≠ ⊥ := by
  have hm : OspOneTwo.ι₁ ℂ (0, ![1, 0]) ∈ OspOneTwo.grading₂ ℂ 1 :=
    OspOneTwo.ι₁_mem ℂ ((OspOneTwo.mem_grading_one ℂ).2 ⟨_, rfl⟩)
  have hne : OspOneTwo.ι₁ ℂ (0, ![1, 0]) ≠ 0 := fun h0 => by
    have := congrArg (fun p => p.2.1 0) h0
    simp [OspOneTwo.ι₁] at this
  refine ⟨not_isSimple_osp12Sq, fun h => hne ?_, fun h => hne ?_⟩
  · have hm' : OspOneTwo.ι₁ ℂ (0, ![1, 0]) ∈ (⊤ : Submodule ℂ (OspOneTwo.Carrier₂ ℂ)) :=
      Submodule.mem_top
    rwa [h, Submodule.mem_bot] at hm'
  · rwa [h, Submodule.mem_bot] at hm

/-- `osp(1|2) ⊕ osp(1|2)` is not simple, although its odd part is not zero. -/
theorem osp12Sq_separation_odd :
    ¬ (osp12Sq ℂ).IsSimple ∧ OspOneTwo.grading₂ ℂ 1 ≠ ⊥ :=
  ⟨osp12Sq_separation.1, osp12Sq_separation.2.2⟩

/-- Identification of the summand `osp(1|2) ⊕ 0`: an element lies in `ideal₁` exactly when its
component in the second copy of `osp(1|2)` is zero. -/
theorem osp12Sq_mem_ideal₁_iff (x : OspOneTwo.Carrier₂ k) :
    x ∈ OspOneTwo.ideal₁ k ↔ OspOneTwo.π₂ k x = 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    exact OspOneTwo.π₂_ι₁ k z
  · intro h
    refine ⟨OspOneTwo.π₁ k x, ?_⟩
    conv_rhs => rw [OspOneTwo.eq_ι₁_add_ι₂ k x, h, map_zero, add_zero]

/-- `osp(1|2) ⊕ 0` is a graded ideal of `osp(1|2) ⊕ osp(1|2)` over `ℂ`.  Here the grading is not
purely even: the homogeneous components of `ι₁ z` are `ι₁` of those of `z`
(`OspOneTwo.decompose₂_ι₁`), and some subspaces are not homogeneous
(`isGradedIdeal_osp12Sq_separation`). -/
theorem isGradedIdeal_osp12Sq_complex : (osp12Sq ℂ).IsGradedIdeal (OspOneTwo.ideal₁ ℂ) :=
  isGradedIdeal_osp12Sq_fst

/-- `osp(1|2) ⊕ 0` absorbs the bracket on the right too: `[y, x] ∈ ideal₁` for `y ∈ ideal₁`, by
homogeneity and super skew-symmetry (`bracket_mem_right_of_isGradedIdeal`). -/
theorem isGradedIdeal_osp12Sq_complex_bracket_mem_right :
    ∀ y ∈ OspOneTwo.ideal₁ ℂ, ∀ x, (osp12Sq ℂ).bracket y x ∈ OspOneTwo.ideal₁ ℂ :=
  fun _ hy x => bracket_mem_right_of_isGradedIdeal isGradedIdeal_osp12Sq_complex hy x

/-- In `osp(1|2) ⊕ osp(1|2)` the line through `ι₁ (h, e₀)` is not homogeneous (its even
component `ι₁ (h, 0)` is not on it), while in the purely even `so₃ ⊕ so₃` every subspace is
homogeneous. -/
theorem isGradedIdeal_osp12Sq_separation :
    (∃ S : Submodule ℂ (OspOneTwo.Carrier₂ ℂ), ∃ x ∈ S, ∃ i,
      (DirectSum.decompose (OspOneTwo.grading₂ ℂ) x i : OspOneTwo.Carrier₂ ℂ) ∉ S) ∧
    ¬ (∃ S : Submodule ℂ ((Fin 3 → ℂ) × (Fin 3 → ℂ)), ∃ x ∈ S, ∃ i,
      (DirectSum.decompose (evenGrading ℂ ((Fin 3 → ℂ) × (Fin 3 → ℂ))) x i :
        (Fin 3 → ℂ) × (Fin 3 → ℂ)) ∉ S) := by
  refine ⟨⟨Submodule.span ℂ {OspOneTwo.ι₁ ℂ (![1, 0, 0], ![1, 0])},
    _, Submodule.mem_span_singleton_self _, 0, fun h => ?_⟩,
    fun ⟨S, x, hx, i, hi⟩ => hi (decompose_evenGrading_mem ℂ _ S hx i)⟩
  rw [OspOneTwo.decompose₂_ι₁, OspOneTwo.decompose_zero] at h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
  have h1 := congrArg (fun p => (OspOneTwo.π₁ ℂ p).2 0) hc
  have h2 := congrArg (fun p => (OspOneTwo.π₁ ℂ p).1 0) hc
  simp only [map_smul, OspOneTwo.π₁_ι₁] at h1 h2
  simp at h1 h2
  rw [h1] at h2
  simp at h2

end OspOneTwoBlock

section Bridge

open LieObjectSanity (toLieSuperalgebraB isCompl_part zmod_two_cases)

variable {k : Type*} [Field k] {L : Type*} [AddCommGroup L] [Module k L]
  {𝓛 : ZMod 2 → Submodule k L} [DirectSum.Decomposition 𝓛]

/-- The zero subspace is a graded ideal. -/
theorem isGradedIdeal_bot (g : LieSuperalgebra 𝓛) : g.IsGradedIdeal ⊥ := by
  refine ⟨fun x hx i => ?_, fun x y hy => ?_⟩
  · rw [(Submodule.mem_bot k).1 hx, DirectSum.decompose_zero, DirectSum.zero_apply,
      ZeroMemClass.coe_zero]
    exact Submodule.zero_mem _
  · rw [(Submodule.mem_bot k).1 hy, map_zero]
    exact Submodule.zero_mem _

/-- The whole space is a graded ideal. -/
theorem isGradedIdeal_top (g : LieSuperalgebra 𝓛) : g.IsGradedIdeal ⊤ :=
  ⟨fun _ _ _ => Submodule.mem_top, fun _ _ _ => Submodule.mem_top⟩

/-- An element is the sum of its even and its odd component. -/
theorem decompose_zero_add_decompose_one (𝓛 : ZMod 2 → Submodule k L)
    [DirectSum.Decomposition 𝓛] (x : L) :
    (DirectSum.decompose 𝓛 x 0 : L) + (DirectSum.decompose 𝓛 x 1 : L) = x := by
  have hx : x ∈ 𝓛 0 ⊔ 𝓛 1 := by
    rw [(isCompl_part 𝓛).sup_eq_top]
    trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  rw [DirectSum.decompose_add, DirectSum.add_apply, DirectSum.add_apply, Submodule.coe_add,
    Submodule.coe_add, DirectSum.decompose_of_mem_same 𝓛 ha,
    DirectSum.decompose_of_mem_ne 𝓛 hb (by decide : (1 : ZMod 2) ≠ 0),
    DirectSum.decompose_of_mem_ne 𝓛 ha (by decide : (0 : ZMod 2) ≠ 1),
    DirectSum.decompose_of_mem_same 𝓛 hb, add_zero, zero_add]

/-- A subspace is a graded ideal exactly when it is an ideal, in the sense of
`LieSuperalgebraB.IsIdeal`, of the associated `LieSuperalgebraB`: the sum of its intersections
with the even and the odd part, and stable under the bracket with every element. -/
theorem isGradedIdeal_iff_isIdeal (g : LieSuperalgebra 𝓛) (J : Submodule k L) :
    g.IsGradedIdeal J ↔ (toLieSuperalgebraB g).IsIdeal J := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun x y hy => h.bracket_mem x y hy⟩
    rw [← decompose_zero_add_decompose_one 𝓛 x]
    exact Submodule.add_mem_sup
      (Submodule.mem_inf.2 ⟨h.homogeneous x hx 0, (DirectSum.decompose 𝓛 x 0).2⟩)
      (Submodule.mem_inf.2 ⟨h.homogeneous x hx 1, (DirectSum.decompose 𝓛 x 1).2⟩)
  · intro h
    refine ⟨fun x hx i => ?_, fun x y hy => h.2 x y hy⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h.1 hx)
    obtain ⟨haJ, ha0⟩ := Submodule.mem_inf.1 ha
    obtain ⟨hbJ, hb1⟩ := Submodule.mem_inf.1 hb
    have ha0' : a ∈ 𝓛 0 := ha0
    have hb1' : b ∈ 𝓛 1 := hb1
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
    rcases zmod_two_cases i with rfl | rfl
    · rw [DirectSum.decompose_of_mem_same 𝓛 ha0',
        DirectSum.decompose_of_mem_ne 𝓛 hb1' (by decide : (1 : ZMod 2) ≠ 0), add_zero]
      exact haJ
    · rw [DirectSum.decompose_of_mem_ne 𝓛 ha0' (by decide : (0 : ZMod 2) ≠ 1),
        DirectSum.decompose_of_mem_same 𝓛 hb1', zero_add]
      exact hbJ

/-- A `LieSuperalgebra` is simple exactly when the associated `LieSuperalgebraB` is simple in
the sense of `LieSuperalgebraB.IsSimple`. -/
theorem isSimple_iff_isSimple (g : LieSuperalgebra 𝓛) :
    g.IsSimple ↔ (toLieSuperalgebraB g).IsSimple := by
  constructor
  · intro h
    refine ⟨?_, fun I hI => h.eq_bot_or_eq_top I ((isGradedIdeal_iff_isIdeal g I).2 hI)⟩
    by_contra hne
    push Not at hne
    exact h.bracket_ne_zero (LinearMap.ext fun x => LinearMap.ext fun y => hne x y)
  · rintro ⟨⟨x, y, hxy⟩, hI⟩
    refine ⟨fun h0 => hxy ?_, fun J hJ => hI J ((isGradedIdeal_iff_isIdeal g J).1 hJ)⟩
    change g.bracket x y = 0
    rw [h0]
    rfl

/-- `osp(1|2)` over `ℂ`, seen as a `LieSuperalgebraB`, is simple. -/
theorem isSimple_toLieSuperalgebraB_osp12 : (toLieSuperalgebraB (osp12 ℂ)).IsSimple :=
  (isSimple_iff_isSimple (osp12 ℂ)).1 isSimple_osp12_complex

/-- The even part `sl₂` of `osp(1|2)` is not an ideal of the associated `LieSuperalgebraB`. -/
theorem not_isIdeal_toLieSuperalgebraB_osp12_even :
    ¬(toLieSuperalgebraB (osp12 ℂ)).IsIdeal (OspOneTwo.grading ℂ 0) := fun h =>
  not_isGradedIdeal_even_osp12 ((isGradedIdeal_iff_isIdeal (osp12 ℂ) _).2 h)

end Bridge

end LieSuperSimpleSanity
