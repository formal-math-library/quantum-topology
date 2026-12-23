/-
Tests for the varieties of Cautis and Kamnitzer.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Variety
import Canon.AlgebraicGeometry.Variety.Geometric
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Agreement
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Bundle
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.LineModel
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

/-!
# Tests for the varieties `Y_n`

Values of `z`; over `ℂ` a chain is a sequence of subspaces of dimensions `0, …, n`; the chains,
fibres and line subbundles for small `N` and `n`; the rank two of the fibres and their line
subbundles as the longer chains; existence and composition of base changes; models, among them
`ℙ¹` for `Y_1`, and non-models; projective space is proper, projective and has rational points, and
the affine line is not projective; agreement with the projective varieties over a general field.
-/

noncomputable section

namespace CautisKamnitzer.VarietySanity

open CategoryTheory AlgebraicGeometry Module

/-! ### The endomorphism `z` -/

theorem shift_apply (A : Type) [CommRing A] (N : ℕ) (v : Fin 2 × Fin N → A) (b : Fin 2) (j : Fin N)
    (h : (j : ℕ) + 1 < N) : shift A N v (b, j) = v (b, ⟨j + 1, h⟩) := by
  simp [shift, h]

theorem shift_apply_last (A : Type) [CommRing A] (N : ℕ) (v : Fin 2 × Fin N → A) (b : Fin 2)
    (j : Fin N) (h : (j : ℕ) + 1 = N) : shift A N v (b, j) = 0 := by
  simp [shift, h]

/-- `z e₂ = e₁`, `z f₂ = f₁`. -/
theorem shift_single_one (b : Fin 2) :
    shift ℂ 2 (Pi.single (b, 1) 1) = Pi.single (b, 0) 1 := by
  funext ⟨c, j⟩
  fin_cases b <;> fin_cases c <;> fin_cases j <;> simp [shift, Pi.single_apply]

/-- `z e₁ = 0`, `z f₁ = 0`. -/
theorem shift_single_zero (N : ℕ) (b : Fin 2) :
    shift ℂ (N + 1) (Pi.single (b, 0) 1) = 0 := by
  funext ⟨c, j⟩
  by_cases h : (j : ℕ) + 1 < N + 1
  · rw [shift_apply ℂ (N + 1) _ c j h, Pi.single_eq_of_ne (fun h' => by simpa using congrArg (fun p => (p.2 : ℕ)) h'),
      Pi.zero_apply]
  · simp [shift, h]

theorem shift_one_eq_zero (A : Type) [CommRing A] : shift A 1 = 0 := by
  refine LinearMap.ext fun v => funext fun ⟨b, j⟩ => ?_
  simp [shift]

/-- `z` is nilpotent of order `2` for `N = 2`. -/
theorem shift_two_sq : shift ℂ 2 ^ 2 = 0 ∧ shift ℂ 2 ≠ 0 := by
  constructor
  · refine LinearMap.ext fun v => funext fun ⟨b, j⟩ => ?_
    fin_cases j <;> simp [pow_two, shift]
  · intro h
    have := congrFun (congrArg (fun f => f (Pi.single ((0 : Fin 2), (1 : Fin 2)) (1 : ℂ))) h) (0, 0)
    rw [shift_single_one] at this
    simp at this

/-! ### Chains over `ℂ` -/

theorem finrank_vectors (N : ℕ) : finrank ℂ (Fin 2 × Fin N → ℂ) = 2 * N := by
  simp [Module.finrank_fintype_fun_eq_card]

/-- Over `ℂ`, subspaces of dimensions `0, …, n` give a chain. -/
def ofSubspaces {N n : ℕ} (S : Fin (n + 1) → Submodule ℂ (Fin 2 × Fin N → ℂ)) (h0 : S 0 = ⊥)
    (hle : ∀ i : Fin n, S i.castSucc ≤ S i.succ)
    (hz : ∀ i : Fin n, (S i.succ).map (shift ℂ N) ≤ S i.castSucc)
    (hdim : ∀ i, finrank ℂ (S i) = (i : ℕ)) : Chain ℂ N n where
  space := S
  space_zero := h0
  le_succ := hle
  map_shift_le := hz
  finite_quotient _ := inferInstance
  projective_quotient _ := inferInstance
  rankAtStalk_quotient i q := by
    rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id, ← hdim i,
      Submodule.finrank_quotient_add_finrank, finrank_vectors]

/-- Over `ℂ`, the `i`-th member of a chain has dimension `i`. -/
theorem finrank_space {N n : ℕ} (L : Chain ℂ N n) (i : Fin (n + 1)) :
    finrank ℂ (L.space i) = (i : ℕ) := by
  have h := L.rankAtStalk_quotient i ⟨⊥, Ideal.isPrime_bot⟩
  rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id] at h
  have h2 := (L.space i).finrank_quotient_add_finrank
  rw [finrank_vectors] at h2
  omega

/-- The first member lies in the kernel of `z`. -/
theorem shift_eq_zero_of_mem {A : Type} [CommRing A] {N : ℕ} (L : Chain A N 1)
    (v : Fin 2 × Fin N → A) (hv : v ∈ L.space 1) : shift A N v = 0 := by
  have h := L.map_shift_le 0 (Submodule.mem_map_of_mem (by simpa using hv))
  rwa [show (0 : Fin 1).castSucc = 0 from rfl, L.space_zero, Submodule.mem_bot] at h

/-- No chain of `N = 2` begins with the line of `e₂`. -/
theorem single_one_notMem (L : Chain ℂ 2 1) : Pi.single ((0 : Fin 2), (1 : Fin 2)) 1 ∉ L.space 1 := by
  intro h
  have := shift_eq_zero_of_mem L _ h
  rw [shift_single_one] at this
  simpa using congrFun this (0, 0)

/-- A chain longer than `2N` does not exist. -/
theorem isEmpty_chain_zero_one : IsEmpty (Chain ℂ 0 1) :=
  ⟨fun L => by
    have h := finrank_space L 1
    have h2 := Submodule.finrank_le (L.space 1)
    rw [finrank_vectors] at h2
    simp at h
    omega⟩

instance subsingleton_chain_zero (A : Type) [CommRing A] (N : ℕ) : Subsingleton (Chain A N 0) :=
  ⟨fun L L' => Chain.ext (funext fun i => by
    obtain rfl := Fin.fin_one_eq_zero i
    rw [L.space_zero, L'.space_zero])⟩

/-- The chain `⊥` of length zero. -/
def zeroChain (A : Type) [CommRing A] (N : ℕ) : Chain A N 0 where
  space _ := ⊥
  space_zero := rfl
  le_succ i := i.elim0
  map_shift_le i := i.elim0
  finite_quotient _ := Module.Finite.equiv (Submodule.quotEquivOfEqBot _ rfl).symm
  projective_quotient _ := Module.Projective.of_equiv (Submodule.quotEquivOfEqBot _ rfl).symm
  rankAtStalk_quotient i q := by
    haveI : Nontrivial A := ⟨⟨0, 1, fun h => q.2.ne_top <| by
      rw [Ideal.eq_top_iff_one, ← h]; exact zero_mem _⟩⟩
    rw [Module.rankAtStalk_eq_of_equiv (Submodule.quotEquivOfEqBot _ rfl),
      Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id]
    obtain rfl := Fin.fin_one_eq_zero i
    simp [Module.finrank_fintype_fun_eq_card]

/-- The line through the first vector of the block `b`. -/
def line (N : ℕ) (b : Fin 2) : Submodule ℂ (Fin 2 × Fin (N + 1) → ℂ) :=
  Submodule.span ℂ {Pi.single (b, 0) 1}

theorem finrank_line (N : ℕ) (b : Fin 2) : finrank ℂ (line N b) = 1 :=
  finrank_span_singleton (by simp)

theorem map_shift_line (N : ℕ) (b : Fin 2) : (line N b).map (shift ℂ (N + 1)) = ⊥ := by
  rw [line, Submodule.map_span, Set.image_singleton, shift_single_zero, Submodule.span_zero_singleton]

/-- The chain `0 ⊂ ⟨e₁⟩`, or `0 ⊂ ⟨f₁⟩`. -/
def lineChain (N : ℕ) (b : Fin 2) : Chain ℂ (N + 1) 1 :=
  ofSubspaces (fun i => if i = 0 then ⊥ else line N b) rfl
    (fun i => by obtain rfl := Fin.fin_one_eq_zero i; simp)
    (fun i => by obtain rfl := Fin.fin_one_eq_zero i; simp [map_shift_line])
    (fun i => by fin_cases i <;> simp [finrank_line])

theorem lineChain_space_one (N : ℕ) (b : Fin 2) : (lineChain N b).space 1 = line N b := rfl

theorem mem_line_iff (N : ℕ) (b : Fin 2) (v : Fin 2 × Fin (N + 1) → ℂ) :
    v ∈ line N b ↔ ∀ p, p ≠ (b, 0) → v p = 0 := by
  rw [line, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩ p hp
    simp [hp]
  · intro h
    refine ⟨v (b, 0), funext fun p => ?_⟩
    by_cases hp : p = (b, 0)
    · subst hp; simp
    · simp [hp, h p hp]

theorem lineChain_ne (N : ℕ) : lineChain N 0 ≠ lineChain N 1 := by
  intro h
  have h1 : (Pi.single ((0 : Fin 2), (0 : Fin (N + 1))) 1 : _ → ℂ) ∈ line N 1 := by
    rw [← lineChain_space_one, ← h, lineChain_space_one]
    exact Submodule.subset_span rfl
  simpa using (mem_line_iff N 1 _).1 h1 (0, 0) (by simp)

/-- There is a chain with a line. -/
theorem nonempty_chain : Nonempty (Chain ℂ 1 1) :=
  ⟨lineChain 0 0⟩

/-- The complete flag `0 ⊂ ⟨e₁⟩ ⊂ ℂ²` for `N = 1`. -/
def flag : Chain ℂ 1 2 :=
  ofSubspaces (fun i => if i = 0 then ⊥ else if i = 1 then line 0 0 else ⊤) rfl
    (fun i => by fin_cases i <;> simp)
    (fun i => by fin_cases i <;> simp [shift_one_eq_zero])
    (fun i => by fin_cases i <;> simp [finrank_line])

/-! ### Forgetting the last member -/

theorem truncate_flag : flag.truncate = lineChain 0 0 :=
  Chain.ext (funext fun i => by fin_cases i <;> rfl)

/-- The complete flag `0 ⊂ ⟨f₁⟩ ⊂ ℂ²` for `N = 1`. -/
def secondFlag : Chain ℂ 1 2 :=
  ofSubspaces (fun i => if i = 0 then ⊥ else if i = 1 then line 0 1 else ⊤) rfl
    (fun i => by fin_cases i <;> simp)
    (fun i => by fin_cases i <;> simp [shift_one_eq_zero])
    (fun i => by fin_cases i <;> simp [finrank_line])

/-- Flags with different lines keep them: the first members are not forgotten. -/
theorem truncate_flag_ne : flag.truncate ≠ secondFlag.truncate := fun h =>
  lineChain_ne 0 (truncate_flag.symm.trans (h.trans
    (Chain.ext (funext fun i => by fin_cases i <;> rfl) : secondFlag.truncate = lineChain 0 1)))

theorem truncate_lineChain (N : ℕ) (b : Fin 2) :
    (lineChain N b).truncate = zeroChain ℂ (N + 1) :=
  Subsingleton.elim _ _

/-! ### Base change -/

theorem isBaseChange_id_iff {A : Type} [CommRing A] {N n : ℕ} (L L' : Chain A N n) :
    IsBaseChange (RingHom.id A) L L' ↔ L' = L := by
  have h : ∀ i, Submodule.span A
      ((fun v => (RingHom.id A : A → A) ∘ v) '' (L.space i : Set (Fin 2 × Fin N → A))) =
      L.space i := fun i => by
    simp [Submodule.span_eq]
  simp only [IsBaseChange]
  constructor
  · exact fun H => Chain.ext (funext fun i => (H i).trans (h i))
  · rintro rfl i; exact (h i).symm

/-- A base change is unique. -/
theorem isBaseChange_unique {A B : Type} [CommRing A] [CommRing B] {N n : ℕ} (f : A →+* B)
    {L : Chain A N n} {L' L'' : Chain B N n} (h : IsBaseChange f L L') (h' : IsBaseChange f L L'') :
    L' = L'' :=
  Chain.ext (funext fun i => (h i).trans (h' i).symm)

theorem not_isBaseChange_lineChain (N : ℕ) :
    ¬ IsBaseChange (RingHom.id ℂ) (lineChain N 0) (lineChain N 1) := fun h =>
  lineChain_ne N ((isBaseChange_id_iff _ _).1 h).symm

/-- Complex conjugation fixes the line of `e₁`. -/
theorem isBaseChange_conj :
    IsBaseChange (starRingEnd ℂ) (lineChain 0 0) (lineChain 0 0) := by
  intro i
  fin_cases i
  · simp [lineChain, ofSubspaces]
  · refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · refine Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.subset_span ?_))
      exact ⟨Pi.single (0, 0) 1, Submodule.subset_span rfl, funext fun p => by
        by_cases hp : p = ((0 : Fin 2), (0 : Fin 1)) <;> simp [hp]⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact (mem_line_iff 0 0 _).2 fun p hp => by
        simp [(mem_line_iff 0 0 v).1 hv p hp]

/-! ### The fibre of the next member -/

theorem preimageLast_zeroChain (N : ℕ) :
    (zeroChain ℂ N).preimageLast = LinearMap.ker (shift ℂ N) := rfl

/-- Below the line of `e₁` for `N = 2` the next member lies in the span of `e₁, e₂, f₁`. -/
theorem preimageLast_lineChain :
    (lineChain 1 0).preimageLast =
      LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) ((1 : Fin 2), (1 : Fin 2))) := by
  ext v
  show shift ℂ 2 v ∈ line 1 0 ↔ _
  rw [mem_line_iff]
  refine ⟨fun h => by simpa [shift] using h (1, 0) (by simp), fun h p hp => ?_⟩
  obtain ⟨b, j⟩ := p
  fin_cases b <;> fin_cases j <;> simp_all [shift]

theorem single_mem_preimageLast :
    Pi.single ((0 : Fin 2), (1 : Fin 2)) 1 ∈ (lineChain 1 0).preimageLast ∧
      Pi.single ((1 : Fin 2), (1 : Fin 2)) 1 ∉ (lineChain 1 0).preimageLast := by
  simp [preimageLast_lineChain]

theorem finrank_preimageLast_lineChain : finrank ℂ (lineChain 1 0).preimageLast = 3 := by
  rw [preimageLast_lineChain]
  let f := LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 × Fin 2 => ℂ) ((1 : Fin 2), (1 : Fin 2))
  have hf : LinearMap.range f = ⊤ :=
    LinearMap.range_eq_top.2 fun c => ⟨Pi.single (1, 1) c, by simp [f]⟩
  have h := f.finrank_range_add_finrank_ker
  rw [hf, finrank_top, Module.finrank_self, finrank_vectors] at h
  show finrank ℂ (LinearMap.ker f) = 3
  omega

theorem finrank_comap_subtype {V : Type} [AddCommGroup V] [Module ℂ V] (K P : Submodule ℂ V)
    (h : P ≤ K) : finrank ℂ (P.comap K.subtype) = finrank ℂ P :=
  (Submodule.comapSubtypeEquivOfLe h).finrank_eq

theorem finrank_quotient_comap {N : ℕ} (K P : Submodule ℂ (Fin 2 × Fin N → ℂ)) (h : P ≤ K) :
    finrank ℂ (K ⧸ P.comap K.subtype) + finrank ℂ P = finrank ℂ K := by
  have := (P.comap K.subtype).finrank_quotient_add_finrank
  rwa [finrank_comap_subtype K P h] at this

/-- The fibre has rank two below `⟨e₁⟩` for `N = 2`. -/
theorem finrank_lastQuotient_lineChain : finrank ℂ (lineChain 1 0).lastQuotient = 2 := by
  have hle : (lineChain 1 0).space (Fin.last 1) ≤ (lineChain 1 0).preimageLast := fun v hv => by
    show shift ℂ 2 v ∈ (lineChain 1 0).space (Fin.last 1)
    rw [shift_eq_zero_of_mem (lineChain 1 0) v hv]
    exact zero_mem _
  have h := finrank_quotient_comap (lineChain 1 0).preimageLast
    ((lineChain 1 0).space (Fin.last 1)) hle
  rw [finrank_space, finrank_preimageLast_lineChain, Fin.val_last] at h
  exact Nat.add_right_cancel h

theorem preimageLast_zeroChain_one : (zeroChain ℂ 1).preimageLast = ⊤ := by
  rw [preimageLast_zeroChain, shift_one_eq_zero, LinearMap.ker_zero]

theorem finrank_preimageLast_zeroChain_one : finrank ℂ (zeroChain ℂ 1).preimageLast = 2 := by
  rw [preimageLast_zeroChain_one, finrank_top, finrank_vectors]

/-- For `N = 1` the line of `e₁` is a line subbundle of the fibre below the empty chain. -/
theorem isLineSubbundle_line : (zeroChain ℂ 1).IsLineSubbundle (line 0 0) := by
  refine ⟨bot_le, preimageLast_zeroChain_one ▸ le_top, inferInstance, inferInstance, fun q => ?_⟩
  have h := finrank_quotient_comap (zeroChain ℂ 1).preimageLast (line 0 0)
    (preimageLast_zeroChain_one ▸ le_top)
  rw [finrank_line, finrank_preimageLast_zeroChain_one] at h
  rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id]
  omega

/-- Neither `0` nor everything is a line subbundle. -/
theorem not_isLineSubbundle :
    ¬ (zeroChain ℂ 1).IsLineSubbundle ⊥ ∧ ¬ (zeroChain ℂ 1).IsLineSubbundle ⊤ := by
  constructor <;> rintro ⟨-, hle, -, -, h⟩ <;> have h1 := h ⟨⊥, Ideal.isPrime_bot⟩ <;>
    rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id] at h1 <;>
    have h2 := finrank_quotient_comap (zeroChain ℂ 1).preimageLast _ hle <;>
    rw [finrank_preimageLast_zeroChain_one] at h2
  · rw [finrank_bot] at h2; omega
  · rw [finrank_top, finrank_vectors] at h2; omega

/-- Line subbundles exist. -/
theorem exists_isLineSubbundle : ∃ (L : Chain ℂ 1 0) (P : Submodule ℂ (Fin 2 × Fin 1 → ℂ)),
    L.IsLineSubbundle P :=
  ⟨zeroChain ℂ 1, line 0 0, isLineSubbundle_line⟩

/-- A line subbundle contains the last member. -/
theorem not_isLineSubbundle_of_notMem (P : Submodule ℂ (Fin 2 × Fin 2 → ℂ))
    (h : Pi.single ((0 : Fin 2), (0 : Fin 2)) 1 ∉ P) : ¬ (lineChain 1 0).IsLineSubbundle P :=
  fun hP => h (hP.1 (Submodule.subset_span rfl))

/-! ### Chains for different `N` -/

theorem agreeBelow_refl {A : Type} [CommRing A] {N n : ℕ} (k : ℕ) (L : Chain A N n) :
    L.AgreeBelow k L := by
  intro i v v' _ _ h
  have : v = v' := funext fun ⟨b, j⟩ => h b j j rfl
  rw [this]

/-- The lines of `e₁` agree for `N = 1` and `N = 2`. -/
theorem agreeBelow_lineChain : (lineChain 0 0).AgreeBelow 1 (lineChain 1 0) := by
  intro i v v' hv hv' h
  fin_cases i
  · show v ∈ (⊥ : Submodule ℂ _) ↔ v' ∈ (⊥ : Submodule ℂ _)
    simp only [Submodule.mem_bot, funext_iff, Prod.forall, Pi.zero_apply]
    refine ⟨fun hz b j => ?_, fun hz b j => ?_⟩
    · fin_cases j
      · simpa using (h b 0 0 rfl).symm.trans (hz b 0)
      · exact hv' b 1 le_rfl
    · fin_cases j
      simpa using (h b 0 0 rfl).trans (hz b 0)
  · show v ∈ line 0 0 ↔ v' ∈ line 1 0
    simp only [mem_line_iff, Prod.forall]
    refine ⟨fun hz b j hp => ?_, fun hz b j hp => ?_⟩
    · fin_cases j
      · exact (h b 0 0 rfl).symm.trans (hz b 0 (by simpa using hp))
      · exact hv' b 1 le_rfl
    · fin_cases j
      exact (h b 0 0 rfl).trans (hz b 0 (by simpa using hp))

theorem not_agreeBelow_lineChain : ¬ (lineChain 0 0).AgreeBelow 1 (lineChain 0 1) := by
  intro h
  have h' := h 1 (Pi.single (0, 0) 1) (Pi.single (0, 0) 1) (fun b j hj => absurd hj (by omega))
    (fun b j hj => absurd hj (by omega)) (fun b j j' hj => by rw [Fin.ext hj])
  have := (mem_line_iff 0 1 _).1 (h'.1 (Submodule.subset_span rfl)) (0, 0) (by simp)
  simp at this

/-- Two chains need not agree. -/
theorem exists_not_agreeBelow : ∃ L L' : Chain ℂ 1 1, ¬ L.AgreeBelow 1 L' :=
  ⟨lineChain 0 0, lineChain 0 1, not_agreeBelow_lineChain⟩

/-! ### Points and models -/

/-- `Spec ℂ` has one point in every algebra. -/
def pointsEquivBase (A : Type) [CommRing A] [Algebra ℂ A] :
    complexAlgebraPoints (𝟙 (Spec (.of ℂ))) A ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨Spec.map (CommRingCat.ofHom (algebraMap ℂ A)), Category.comp_id _⟩
  left_inv g := Subtype.ext ((g.2.symm.trans (Category.comp_id _)))
  right_inv _ := rfl

/-- `Y_0` is a point. -/
def pointsModelZero (N : ℕ) : PointsModel N 0 (𝟙 (Spec (.of ℂ))) where
  pointsEquiv A _ _ :=
    (pointsEquivBase A).trans
      ⟨fun _ => zeroChain A N, fun _ => (), fun _ => rfl, fun _ => Subsingleton.elim _ _⟩
  natural A B _ _ _ _ f g g' _ i := by
    obtain rfl := Fin.fin_one_eq_zero i
    rw [Chain.space_zero, Chain.space_zero]
    exact (Submodule.span_eq_bot.2 (by rintro _ ⟨v, hv, rfl⟩; simp_all [funext_iff])).symm

/-- `Y_1` is not a point. -/
theorem isEmpty_pointsModel_one (N : ℕ) : IsEmpty (PointsModel (N + 1) 1 (𝟙 (Spec (.of ℂ)))) :=
  ⟨fun P => lineChain_ne N
    (((P.pointsEquiv ℂ).symm.trans (pointsEquivBase ℂ)).injective (Subsingleton.elim _ _))⟩

/-- The points with values in `A` are the morphisms of Mathlib's category of schemes over
`Spec ℂ`, from `Spec A` to the scheme. -/
theorem exists_equiv_overHom {Y : Scheme.{0}} (p : Y ⟶ Spec (.of ℂ)) (A : Type) [CommRing A]
    [Algebra ℂ A] :
    ∃ e : complexAlgebraPoints p A ≃
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ A))) ⟶ Over.mk p),
      ∀ g, (e g).left = g.1 :=
  ⟨⟨fun g => Over.homMk g.1 g.2, fun f => ⟨f.left, Over.w f⟩, fun _ => rfl, fun _ => rfl⟩,
    fun _ => rfl⟩

/-- The affine line has at least two rational points. -/
theorem exists_ne_complexAlgebraPoints :
    ∃ g h : complexAlgebraPoints (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))) ℂ,
      g ≠ h := by
  let pt : ℂ → complexAlgebraPoints (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))) ℂ :=
    fun c => ⟨Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c)), by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      ext a
      simp⟩
  refine ⟨pt 0, pt 1, fun h => zero_ne_one (α := ℂ) ?_⟩
  have h' := congrArg CommRingCat.Hom.hom (Spec.map_injective (congrArg Subtype.val h))
  simpa [pt] using congrArg (fun φ => φ Polynomial.X) h'

/-- The points of an affine scheme are the maps of algebras. -/
def pointsEquivAlgHom (B A : Type) [CommRing B] [Algebra ℂ B] [CommRing A] [Algebra ℂ A] :
    complexAlgebraPoints (Spec.map (CommRingCat.ofHom (algebraMap ℂ B))) A ≃ (B →ₐ[ℂ] A) where
  toFun g :=
    { (Spec.preimage g.1).hom with
      commutes' := fun c => by
        have h := g.2
        rw [← Spec.map_preimage g.1, ← Spec.map_comp] at h
        exact congrArg (fun φ => φ.hom c) (Spec.map_injective h) }
  invFun f := ⟨Spec.map (CommRingCat.ofHom f.toRingHom), by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext c
    exact f.commutes c⟩
  left_inv g := Subtype.ext (Spec.map_preimage g.1)
  right_inv f := AlgHom.ext fun b => congrArg (fun φ => φ.hom b)
    (Spec.preimage_map (φ := CommRingCat.ofHom f.toRingHom))

/-- The vector with entry `1` in block `b` and `a` in the other. -/
def chartVector {A : Type} [CommRing A] (b : Fin 2) (a : A) : Fin 2 × Fin 1 → A :=
  fun p => if p.1 = b then 1 else a

/-- The equation `v (b+1) = a v b` of the line through `chartVector b a`. -/
def chartForm {A : Type} [CommRing A] (b : Fin 2) (a : A) : (Fin 2 × Fin 1 → A) →ₗ[A] A :=
  LinearMap.proj (b + 1, 0) - a • LinearMap.proj (b, 0)

theorem ker_chartForm {A : Type} [CommRing A] (b : Fin 2) (a : A) :
    LinearMap.ker (chartForm b a) = Submodule.span A {chartVector b a} := by
  ext v
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro h
    refine ⟨v (b, 0), funext fun ⟨c, j⟩ => ?_⟩
    obtain rfl := Fin.fin_one_eq_zero j
    simp only [chartForm, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul, sub_eq_zero] at h
    fin_cases b <;> fin_cases c <;> simp_all [chartVector, mul_comm]
  · rintro ⟨r, rfl⟩
    fin_cases b <;> simp [chartForm, chartVector, mul_comm]

theorem range_chartForm {A : Type} [CommRing A] (b : Fin 2) (a : A) :
    LinearMap.range (chartForm b a) = ⊤ :=
  LinearMap.range_eq_top.2 fun c =>
    ⟨Pi.single (b + 1, 0) c, by fin_cases b <;> simp [chartForm]⟩

/-- The quotient by the line of a chart is the ring. -/
def chartQuotient {A : Type} [CommRing A] (b : Fin 2) (a : A) :
    ((Fin 2 × Fin 1 → A) ⧸ Submodule.span A {chartVector b a}) ≃ₗ[A] A :=
  (Submodule.quotEquivOfEq _ _ (ker_chartForm b a).symm).trans
    ((chartForm b a).quotKerEquivOfSurjective (LinearMap.range_eq_top.1 (range_chartForm b a)))

/-- The chains of the two charts of `Y_1`. -/
def chartChain {A : Type} [CommRing A] (b : Fin 2) (a : A) : Chain A 1 1 where
  space i := if i = 0 then ⊥ else Submodule.span A {chartVector b a}
  space_zero := rfl
  le_succ i := by obtain rfl := Fin.fin_one_eq_zero i; simp
  map_shift_le i := by obtain rfl := Fin.fin_one_eq_zero i; simp [shift_one_eq_zero]
  finite_quotient i := by
    fin_cases i
    · exact (zeroChain A 1).finite_quotient 0
    · exact Module.Finite.equiv (chartQuotient b a).symm
  projective_quotient i := by
    fin_cases i
    · exact (zeroChain A 1).projective_quotient 0
    · exact Module.Projective.of_equiv (chartQuotient b a).symm
  rankAtStalk_quotient i q := by
    fin_cases i
    · exact (zeroChain A 1).rankAtStalk_quotient 0 q
    · have : Nontrivial A := ⟨⟨0, 1, fun h => q.2.ne_top <| by
        rw [Ideal.eq_top_iff_one, ← h]; exact zero_mem _⟩⟩
      show Module.rankAtStalk (_ ⧸ Submodule.span A {chartVector b a}) q + 1 = 2
      rw [Module.rankAtStalk_eq_of_equiv (chartQuotient b a),
        Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id, Module.finrank_self]

theorem isBaseChange_chartChain {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (b : Fin 2)
    (a : A) : IsBaseChange f (chartChain b a) (chartChain b (f a)) := by
  intro i
  fin_cases i
  · refine (Submodule.span_eq_bot.2 ?_).symm
    rintro _ ⟨v, hv, rfl⟩
    obtain rfl : v = 0 := hv
    funext p
    simp
  · have hf : f ∘ chartVector b a = chartVector b (f a) := by
      funext p
      by_cases hp : p.1 = b <;> simp [chartVector, hp]
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · exact Submodule.span_le.2 (Set.singleton_subset_iff.2
        (Submodule.subset_span ⟨chartVector b a, Submodule.subset_span rfl, hf⟩))
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hv
      refine Submodule.mem_span_singleton.2 ⟨f r, ?_⟩
      funext p
      simp [← hf]

open LaurentPolynomial in
theorem chartChain_T : chartChain 0 (T 1 : LaurentPolynomial ℂ) = chartChain 1 (T (-1)) := by
  have h1 : (T 1 * T (-1) : LaurentPolynomial ℂ) = 1 := by rw [← T_add]; norm_num
  have h2 : (T (-1) * T 1 : LaurentPolynomial ℂ) = 1 := by rw [← T_add]; norm_num
  refine Chain.ext (funext fun i => ?_)
  fin_cases i
  · rfl
  · refine le_antisymm ?_ ?_ <;> refine Submodule.span_le.2 (Set.singleton_subset_iff.2 ?_) <;>
      refine Submodule.mem_span_singleton.2 ?_
    · exact ⟨T 1, funext fun ⟨c, j⟩ => by fin_cases c <;> simp [chartVector, h1, h2]⟩
    · exact ⟨T (-1), funext fun ⟨c, j⟩ => by fin_cases c <;> simp [chartVector, h1, h2]⟩

open LaurentPolynomial in
/-- A polynomial in `T` that is a polynomial in `T⁻¹` is constant. -/
theorem eq_C_of_aeval_eq (p q : Polynomial ℂ)
    (h : Polynomial.aeval (T 1 : LaurentPolynomial ℂ) p = Polynomial.aeval (T (-1)) q) :
    p = Polynomial.C (p.coeff 0) := by
  have h1 : Polynomial.aeval (T 1 : LaurentPolynomial ℂ) = Polynomial.toLaurentAlg :=
    Polynomial.algHom_ext (by simp)
  have h2 : Polynomial.aeval (T (-1) : LaurentPolynomial ℂ) =
      (invert (R := ℂ)).toAlgHom.comp Polynomial.toLaurentAlg :=
    Polynomial.algHom_ext (by simp)
  rw [h1, h2] at h
  simp at h
  refine Polynomial.ext fun n => ?_
  rcases n with - | n
  · simp
  · rw [Polynomial.coeff_C_succ]
    have hn := congrArg (fun F : LaurentPolynomial ℂ => F.coeff ((n + 1 : ℕ) : ℤ)) h
    simp only [invert_apply, LaurentPolynomial.coeff_toLaurent] at hn
    rw [show ((n + 1 : ℕ) : ℤ) = Nat.castEmbedding (n + 1) from rfl,
      Finsupp.mapDomain_apply Nat.castEmbedding.injective, Finsupp.mapDomain_notin_range] at hn
    · exact hn
    · rintro ⟨m, hm⟩; simp at hm; omega

/-- No compatible family of bijections identifies the lines with the elements of the algebras. -/
theorem false_of_natural
    (e : ∀ (A : Type) [CommRing A] [Algebra ℂ A], (Polynomial ℂ →ₐ[ℂ] A) ≃ Chain A 1 1)
    (hnat : ∀ (A B : Type) [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
      (f : A →ₐ[ℂ] B) (g : Polynomial ℂ →ₐ[ℂ] A) (L' : Chain B 1 1),
      IsBaseChange f.toRingHom (e A g) L' → (e B).symm L' = f.comp g) : False := by
  have hg : ∀ (B : Type) [CommRing B] [Algebra ℂ B] (b : Fin 2) (c : B),
      (e B).symm (chartChain b c) =
        (Polynomial.aeval c).comp ((e _).symm (chartChain b Polynomial.X)) := fun B _ _ b c => by
    refine hnat _ B (Polynomial.aeval c) _ _ ?_
    rw [Equiv.apply_symm_apply]
    have h := isBaseChange_chartChain (Polynomial.aeval (R := ℂ) c).toRingHom b Polynomial.X
    rwa [show (Polynomial.aeval (R := ℂ) c).toRingHom Polynomial.X = c from Polynomial.aeval_X c] at h
  have hT : Polynomial.aeval (LaurentPolynomial.T 1 : LaurentPolynomial ℂ)
      ((e _).symm (chartChain 0 Polynomial.X) Polynomial.X) =
      Polynomial.aeval (LaurentPolynomial.T (-1) : LaurentPolynomial ℂ)
        ((e _).symm (chartChain 1 Polynomial.X) Polynomial.X) :=
    congrArg (fun φ => φ Polynomial.X)
      ((hg _ 0 _).symm.trans ((congrArg _ chartChain_T).trans (hg _ 1 _)))
  have hc : ∀ c : ℂ, (e ℂ).symm (chartChain 0 c) = (e ℂ).symm (chartChain 0 0) := fun c => by
    rw [hg ℂ 0 c, hg ℂ 0 0]
    refine Polynomial.algHom_ext ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, eq_C_of_aeval_eq _ _ hT]
    simp
  have h01 : chartChain 0 (1 : ℂ) = chartChain 0 0 := (e ℂ).symm.injective (hc 1)
  have hmem : chartVector 0 (1 : ℂ) ∈ LinearMap.ker (chartForm 0 (0 : ℂ)) := by
    rw [ker_chartForm]
    have h : chartVector 0 (1 : ℂ) ∈ (chartChain 0 (1 : ℂ)).space 1 := Submodule.subset_span rfl
    rw [h01] at h
    exact h
  simp [chartForm, chartVector] at hmem

/-- The affine line is not `Y_1`: the two charts glue on `ℂ[T, T⁻¹]`. -/
theorem isEmpty_pointsModel_affineLine : IsEmpty
    (PointsModel 1 1 (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ))))) := by
  refine ⟨fun P => false_of_natural
    (fun A _ _ => (pointsEquivAlgHom (Polynomial ℂ) A).symm.trans (P.pointsEquiv A)) ?_⟩
  intro A B _ _ _ _ f g L' hL
  have h := P.natural A B f ((pointsEquivAlgHom (Polynomial ℂ) A).symm g)
    ((pointsEquivAlgHom (Polynomial ℂ) B).symm (f.comp g)) (by
      show Spec.map _ = Spec.map _ ≫ Spec.map _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rfl)
  rw [Equiv.symm_apply_eq]
  exact isBaseChange_unique _ hL h

/-- The point `Spec ℂ` has one rational point: only morphisms over `ℂ` count. -/
theorem subsingleton_complexAlgebraPoints_point :
    Subsingleton (complexAlgebraPoints (𝟙 (Spec (.of ℂ))) ℂ) :=
  (pointsEquivBase ℂ).subsingleton

/-- For `N = 1` nothing lies above a complete flag. -/
theorem subsingleton_lastQuotient_flag : ∀ L : Chain ℂ 1 2, Subsingleton L.lastQuotient := fun L => by
  have htop : L.space (Fin.last 2) = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [finrank_space, finrank_vectors]; rfl)
  rw [Submodule.Quotient.subsingleton_iff, htop, Submodule.comap_top]

/-! ### Projective space -/

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The grading of `ℂ[X₀, …, X_m]`. -/
abbrev grading (m : ℕ) : ℕ → Submodule ℂ (MvPolynomial (Fin (m + 1)) ℂ) :=
  MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℂ

theorem algebraMap_zero_surjective (m : ℕ) : Function.Surjective (algebraMap ℂ ((grading m) 0)) := by
  rintro ⟨p, hp⟩
  refine ⟨p.coeff 0, Subtype.ext ?_⟩
  rw [MvPolynomial.mem_homogeneousSubmodule, ← MvPolynomial.totalDegree_zero_iff_isHomogeneous] at hp
  exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 hp).symm

/-- `ℙ^m` is proper over `ℂ`. -/
theorem isProper_complexProjectiveSpace (m : ℕ) : IsProper (complexProjectiveSpace m).hom := by
  haveI : IsScalarTower ℂ ((grading m) 0) (MvPolynomial (Fin (m + 1)) ℂ) :=
    IsScalarTower.of_algebraMap_eq (R := ℂ) (S := (grading m) 0)
      (A := MvPolynomial (Fin (m + 1)) ℂ) fun _ => rfl
  haveI : Algebra.FiniteType ((grading m) 0) (MvPolynomial (Fin (m + 1)) ℂ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ _ _
  haveI : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap ℂ ((grading m) 0)))) :=
    IsClosedImmersion.spec_of_surjective _ (algebraMap_zero_surjective m)
  haveI h1 : IsProper (Proj.toSpecZero (grading m)) := inferInstance
  haveI h2 : IsProper (Spec.map (CommRingCat.ofHom (algebraMap ℂ ((grading m) 0)))) := inferInstance
  exact MorphismProperty.comp_mem @IsProper _ _ h1 h2

/-- The point of `ℙ^m` whose only non-zero coordinate is the `i`-th. -/
def coordinatePointHom (m : ℕ) (i : Fin (m + 1)) :
    HomogeneousLocalization.Away (grading m) (MvPolynomial.X i) →+* ℂ :=
  (IsLocalization.Away.lift (S := Localization.Away (MvPolynomial.X (R := ℂ) i))
      (g := MvPolynomial.eval (fun j => if j = i then (1 : ℂ) else 0)) (MvPolynomial.X i)
      (by simp)).comp
    (algebraMap (HomogeneousLocalization.Away (grading m) (MvPolynomial.X i))
      (Localization.Away (MvPolynomial.X (R := ℂ) i)))

def coordinatePoint (m : ℕ) (i : Fin (m + 1)) :
    Spec (.of ℂ) ⟶ (complexProjectiveSpace m).left :=
  Spec.map (CommRingCat.ofHom (coordinatePointHom m i)) ≫
    Proj.awayι (grading m) (MvPolynomial.X i) ((MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_X ℂ i)) Nat.one_pos

theorem coordinatePoint_hom (m : ℕ) (i : Fin (m + 1)) :
    coordinatePoint m i ≫ (complexProjectiveSpace m).hom = 𝟙 _ := by
  show (_ ≫ _) ≫ Proj.toSpecZero _ ≫ _ = _
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp,
    ← Spec.map_id]
  congr 1
  ext c
  show coordinatePointHom m i (HomogeneousLocalization.fromZeroRingHom _ _ (algebraMap ℂ _ c)) = c
  rw [coordinatePointHom, RingHom.comp_apply]
  show IsLocalization.Away.lift _ _ (algebraMap (MvPolynomial (Fin (m + 1)) ℂ) _
    (MvPolynomial.C c)) = c
  simp

/-- A point is projective. -/
theorem isProjectiveOverComplex_point : IsProjectiveOverComplex (𝟙 (Spec (.of ℂ))) := by
  refine ⟨1, coordinatePoint 1 0, ?_, coordinatePoint_hom 1 0⟩
  haveI := isProper_complexProjectiveSpace 1
  haveI : IsClosedImmersion (coordinatePoint 1 0 ≫ (complexProjectiveSpace 1).hom) := by
    rw [coordinatePoint_hom]; infer_instance
  exact IsClosedImmersion.of_comp _ (complexProjectiveSpace 1).hom

/-- The two coordinate points of `ℙ¹` are different. -/
theorem coordinatePoint_ne : coordinatePoint 1 0 ≠ coordinatePoint 1 1 := by
  intro h
  have hX : ∀ i : Fin 2, MvPolynomial.X (R := ℂ) i ∈ (grading 1) 1 := fun i =>
    (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_X ℂ i)
  let q : PrimeSpectrum ℂ := ⟨⊥, Ideal.isPrime_bot⟩
  have h1 : (coordinatePoint 1 1).base q ∈ Proj.basicOpen (grading 1) (MvPolynomial.X 1) := by
    rw [← Proj.opensRange_awayι (grading 1) (MvPolynomial.X 1) (hX 1) Nat.one_pos]
    exact ⟨(Spec.map (CommRingCat.ofHom (coordinatePointHom 1 1))).base q, rfl⟩
  rw [← h] at h1
  have h2 : (Spec.map (CommRingCat.ofHom (coordinatePointHom 1 0))).base q ∈
      Proj.awayι (grading 1) (MvPolynomial.X 0) (hX 0) Nat.one_pos ⁻¹ᵁ
        Proj.basicOpen (grading 1) (MvPolynomial.X 1) := h1
  rw [Proj.awayι_preimage_basicOpen (grading 1) (hX 0) Nat.one_pos (hX 1) Nat.one_pos] at h2
  refine h2 ?_
  show coordinatePointHom 1 0 _ ∈ (⊥ : Ideal ℂ)
  rw [Ideal.mem_bot, coordinatePointHom, RingHom.comp_apply]
  have hv : algebraMap (HomogeneousLocalization.Away (grading 1) (MvPolynomial.X (0 : Fin (1 + 1))))
      (Localization.Away (MvPolynomial.X (R := ℂ) (0 : Fin (1 + 1))))
      (HomogeneousLocalization.Away.isLocalizationElem (hX 0) (hX 1)) =
      IsLocalization.mk' _ (MvPolynomial.X 1)
        (⟨MvPolynomial.X 0, Submonoid.mem_powers _⟩ : Submonoid.powers (MvPolynomial.X (R := ℂ) (0 : Fin (1 + 1)))) := by
    rw [HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.Away.val_mk,
      Localization.mk_eq_mk']
    simp
  rw [hv, IsLocalization.Away.lift, IsLocalization.lift_mk']
  simp

/-- A variety over `ℂ` is a projective variety when it is projective over `ℂ`. -/
theorem isProjectiveVariety_iff {Y : Scheme.{0}} (p : Y ⟶ Spec (.of ℂ)) [IsVariety p] :
    Scheme.Hom.IsProjectiveVariety p ↔ IsProjectiveOverComplex p :=
  ⟨fun h => h.exists_isClosedImmersion, fun h => { exists_isClosedImmersion := h }⟩

/-- The affine line is not projective. -/
theorem not_isProjectiveOverComplex_affineLine :
    ¬ IsProjectiveOverComplex (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))) := by
  rintro ⟨m, i, hi, hm⟩
  haveI := isProper_complexProjectiveSpace m
  have : IsProper (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))) := by
    rw [← hm]; infer_instance
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))) :=
    IsFinite.iff_isProper_and_isAffineHom.2 ⟨inferInstance, inferInstance⟩
  rw [IsFinite.SpecMap_iff] at this
  exact Polynomial.not_finite (RingHom.finite_algebraMap.1 this)

/-! ### The source's properties for general `N`, `n` and coefficients -/

section General

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {N N' n k : ℕ}

/-- Beyond the smaller of two different `N` nothing agrees. -/
theorem not_agreeBelow_of_lt (hN' : N' < k) (hN : N' < N) (L : Chain ℂ N n) (L' : Chain ℂ N' n) :
    ¬ L.AgreeBelow k L' := by
  intro h
  let v : Fin 2 × Fin N → ℂ := Pi.single (0, ⟨N', hN⟩) 1
  have h' := (h 0 v 0
    (fun b j hj => Pi.single_eq_of_ne (fun e => by
      have := congrArg (fun p : Fin 2 × Fin N => (p.2 : ℕ)) e
      simp at this; omega) _)
    (fun _ _ _ => rfl)
    (fun b j j' hj => Pi.single_eq_of_ne (fun e => by
      have := congrArg (fun p : Fin 2 × Fin N => (p.2 : ℕ)) e
      simp at this; have := j'.2; omega) _)).2 (zero_mem _)
  rw [L.space_zero, Submodule.mem_bot] at h'
  simpa [v] using congrFun h' (0, ⟨N', hN⟩)

/-- Every chain has a base change along every ring map. -/
theorem exists_isBaseChange (f : A →+* B) (L : Chain A N n) : ∃ L', IsBaseChange f L L' :=
  ⟨L.map f, Chain.isBaseChange_iff.2 rfl⟩

/-- A base change of a base change is the base change along the composite. -/
theorem isBaseChange_comp {f : A →+* B} {g : B →+* C} {L : Chain A N n} {L' : Chain B N n}
    {L'' : Chain C N n} (h : IsBaseChange f L L') (h' : IsBaseChange g L' L'') :
    IsBaseChange (g.comp f) L L'' := by
  obtain rfl := Chain.isBaseChange_iff.1 h
  obtain rfl := Chain.isBaseChange_iff.1 h'
  exact Chain.isBaseChange_iff.2 (Chain.map_map f g L)

/-- The fibre `z⁻¹(L k) / L k` makes sense and has rank two everywhere for `k < N`. -/
theorem lastQuotient_rankTwo (hk : k + 1 ≤ N) (L : Chain A N k) :
    L.space (Fin.last k) ≤ L.preimageLast ∧ Module.Finite A L.lastQuotient ∧
      Module.Projective A L.lastQuotient ∧
      ∀ q : PrimeSpectrum A, Module.rankAtStalk L.lastQuotient q = 2 :=
  ⟨L.last_le_preimageLast, L.lastQuotient_isRankTwo hk⟩

/-- The chains one longer over `L` are, through their last member, its line subbundles. -/
theorem isLineSubbundle_iff_exists_truncate (hk : k + 1 ≤ N) (L : Chain A N k)
    (P : Submodule A (Fin 2 × Fin N → A)) :
    L.IsLineSubbundle P ↔
      ∃! L₁ : Chain A N (k + 1), L₁.truncate = L ∧ L₁.space (Fin.last (k + 1)) = P := by
  refine ⟨Chain.existsUnique_of_isLineSubbundle hk, ?_⟩
  rintro ⟨L₁, ⟨h, rfl⟩, -⟩
  exact Chain.isLineSubbundle_last hk L₁ h

/-- The last member of a chain is a line subbundle over its truncation. -/
theorem isLineSubbundle_truncate (hk : k + 1 ≤ N) (L₁ : Chain A N (k + 1)) :
    L₁.truncate.IsLineSubbundle (L₁.space (Fin.last (k + 1))) :=
  Chain.isLineSubbundle_last hk L₁ rfl

/-- Agreement below `k` is symmetric. -/
theorem agreeBelow_symm {L : Chain A N n} {L' : Chain A N' n} (h : L.AgreeBelow k L') :
    L'.AgreeBelow k L :=
  h.symm

/-- Agreement below `k` is transitive. -/
theorem agreeBelow_trans {N'' : ℕ} {L : Chain A N n} {L' : Chain A N' n} {L'' : Chain A N'' n}
    (h : L.AgreeBelow k L') (h' : L'.AgreeBelow k L'') : L.AgreeBelow k L'' :=
  h.trans h'

/-- For `n ≤ k` chains in the same `A^{2N}` agree below `k` only when they are equal. -/
theorem agreeBelow_iff_eq (hn : n ≤ k) {L L' : Chain A N n} : L.AgreeBelow k L' ↔ L = L' :=
  ⟨fun h => Chain.AgreeBelow.unique hn (agreeBelow_refl k L) h, fun e => e ▸ agreeBelow_refl k L⟩

/-- For `n ≤ k ≤ N, N'` agreement below `k` is the graph of a bijection between the chains in
`A^{2N}` and those in `A^{2N'}`: the chains do not depend on `N`. -/
theorem exists_equiv_agreeBelow (hn : n ≤ k) (hN : k ≤ N) (hN' : k ≤ N') :
    ∃ e : Chain A N n ≃ Chain A N' n, ∀ L L', L.AgreeBelow k L' ↔ e L = L' :=
  Chain.exists_equiv_agreeBelow hn hN hN'

/-- The bijection commutes with base change, so it is one of functors of points. -/
theorem agreeBelow_isBaseChange (f : A →+* B) (hn : n ≤ k) (hN : k ≤ N) (hN' : k ≤ N')
    {L : Chain A N n} {L' : Chain A N' n} (h : L.AgreeBelow k L') {M : Chain B N n}
    {M' : Chain B N' n} (hM : IsBaseChange f L M) (hM' : IsBaseChange f L' M') :
    M.AgreeBelow k M' := by
  obtain rfl := Chain.isBaseChange_iff.1 hM
  obtain rfl := Chain.isBaseChange_iff.1 hM'
  exact h.map hn hN hN' f

end General

/-- `Y_n` has a model for every `n ≤ N`, projective over `ℂ`. -/
theorem exists_pointsModel {N n : ℕ} (h : n ≤ N) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ Spec (.of ℂ)),
      Nonempty (PointsModel N n p) ∧ IsProjectiveOverComplex p := by
  obtain ⟨m, fr, hfr⟩ := exists_surjective_frames (N := N) (n := n) (by omega)
  exact ⟨chainScheme fr, chainSchemeStr fr, nonempty_pointsModel_chainScheme hfr,
    isProjectiveOverComplex_chainScheme fr⟩

/-- The projective line is a model of `Y_1`. -/
theorem nonempty_pointsModel_projectiveLine :
    Nonempty (PointsModel 1 1 (complexProjectiveSpace 1).hom) := by
  obtain ⟨P⟩ := nonempty_pointsModel_chainScheme lineFrames_surjective
  have := isIso_chainSchemeι_lineFrames
  let e : chainScheme lineFrames ≅ (complexProjectiveSpace 1).left :=
    @asIso _ _ _ _ (chainSchemeι lineFrames) this
  have he : e.inv ≫ chainSchemeStr lineFrames = (complexProjectiveSpace 1).hom :=
    (Iso.inv_comp_eq e).2 rfl
  let T : ∀ (A : Type) [CommRing A] [Algebra ℂ A],
      complexAlgebraPoints (complexProjectiveSpace 1).hom A ≃
        complexAlgebraPoints (chainSchemeStr lineFrames) A := fun A _ _ =>
    { toFun := fun g => ⟨g.1 ≫ e.inv, (Category.assoc _ _ _).trans (he.symm ▸ g.2)⟩
      invFun := fun g => ⟨g.1 ≫ e.hom, by
        rw [Category.assoc, ← he, e.hom_inv_id_assoc, g.2]⟩
      left_inv := fun g => Subtype.ext ((Category.assoc _ _ _).trans (by simp))
      right_inv := fun g => Subtype.ext ((Category.assoc _ _ _).trans (by simp)) }
  refine ⟨{ pointsEquiv := fun A _ _ => (T A).trans (P.pointsEquiv A), natural := ?_ }⟩
  intro A B _ _ _ _ f g g' hg
  exact P.natural A B f (T A g) (T B g') (show g'.1 ≫ e.inv = _ ≫ g.1 ≫ e.inv by rw [hg, Category.assoc])

/-- Projective space is projective. -/
theorem isProjectiveOverComplex_projectiveSpace (m : ℕ) :
    IsProjectiveOverComplex (complexProjectiveSpace m).hom :=
  ⟨m, 𝟙 _, inferInstance, Category.id_comp _⟩

/-- A projective scheme over `ℂ` is proper. -/
theorem isProper_of_isProjectiveOverComplex {Y : Scheme.{0}} {p : Y ⟶ Spec (.of ℂ)}
    (h : IsProjectiveOverComplex p) : IsProper p := by
  obtain ⟨m, i, hi, rfl⟩ := h
  have := isProper_complexProjectiveSpace m
  infer_instance

end CautisKamnitzer.VarietySanity
end
