/-
Base change, local frames and descent of the chains of Cautis and Kamnitzer.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Variety
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Locality

/-!
# Chains

Base change of chains, their local frames, descent, and the kernels of the powers of `z`.
-/

noncomputable section

namespace CautisKamnitzer

open Submodule

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {N n : ℕ}

theorem card_index (N : ℕ) : Fintype.card (Fin 2 × Fin N) = 2 * N := by simp

theorem shift_apply_of_lt (v : Fin 2 × Fin N → A) (b : Fin 2) (j : Fin N) (h : (j : ℕ) + 1 < N) :
    shift A N v (b, j) = v (b, ⟨j + 1, h⟩) := by
  simp [shift, h]

theorem shift_apply_of_le (v : Fin 2 × Fin N → A) (b : Fin 2) (j : Fin N) (h : N ≤ (j : ℕ) + 1) :
    shift A N v (b, j) = 0 := by
  simp [shift, Nat.not_lt.2 h]

theorem shift_comp (f : A →+* B) (v : Fin 2 × Fin N → A) :
    f ∘ shift A N v = shift B N (f ∘ v) := by
  funext ⟨b, j⟩
  by_cases h : (j : ℕ) + 1 < N
  · simp [shift_apply_of_lt _ _ _ h]
  · simp [shift_apply_of_le _ _ _ (Nat.le_of_not_lt h)]

theorem shift_pow_apply (k : ℕ) (v : Fin 2 × Fin N → A) (b : Fin 2) (j : Fin N) :
    (shift A N ^ k) v (b, j) = if h : (j : ℕ) + k < N then v (b, ⟨j + k, h⟩) else 0 := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    by_cases h : (j : ℕ) + 1 < N
    · rw [shift_apply_of_lt _ _ _ h, ih]
      have e : (j : ℕ) + 1 + k = j + (k + 1) := by omega
      simp only [e]
    · rw [shift_apply_of_le _ _ _ (Nat.le_of_not_lt h), dif_neg (by omega)]

/-- The kernel of `z ^ k` consists of the vectors supported on the first `k` of each block. -/
theorem mem_ker_shift_pow {k : ℕ} {v : Fin 2 × Fin N → A} :
    v ∈ LinearMap.ker (shift A N ^ k) ↔ ∀ (b : Fin 2) (j : Fin N), k ≤ (j : ℕ) → v (b, j) = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h b j hj
    have := congrFun h (b, ⟨(j : ℕ) - k, by omega⟩)
    rw [shift_pow_apply, dif_pos (show (j : ℕ) - k + k < N by omega), Pi.zero_apply] at this
    simpa [Nat.sub_add_cancel hj] using this
  · intro h
    funext ⟨b, j⟩
    rw [shift_pow_apply, Pi.zero_apply]
    split_ifs with hj
    · exact h b _ (Nat.le_add_left k _)
    · rfl

theorem ker_shift_pow_eq_span (k : ℕ) :
    LinearMap.ker (shift A N ^ k) = Submodule.span A
      {v | ∃ (b : Fin 2) (j : Fin N), (j : ℕ) < k ∧ v = Pi.single (b, j) 1} := by
  refine le_antisymm (fun v hv => ?_) (span_le.2 ?_)
  · rw [pi_eq_sum_univ' v]
    refine sum_mem fun p _ => ?_
    rcases lt_or_ge (p.2 : ℕ) k with h | h
    · exact smul_mem _ _ (subset_span ⟨p.1, p.2, h, rfl⟩)
    · rw [show v p = 0 from mem_ker_shift_pow.1 hv p.1 p.2 h, zero_smul]
      exact zero_mem _
  · rintro _ ⟨b, j, hj, rfl⟩
    rw [SetLike.mem_coe, mem_ker_shift_pow]
    intro c i hi
    rw [Pi.single_eq_of_ne]
    simp only [ne_eq, Prod.mk.injEq, not_and, Fin.ext_iff]
    omega

namespace Chain

theorem shift_mem (L : Chain A N n) (i : Fin n) {v : Fin 2 × Fin N → A}
    (hv : v ∈ L.space i.succ) : shift A N v ∈ L.space i.castSucc :=
  L.map_shift_le i (mem_map_of_mem hv)

theorem space_le_ker_shift_pow (L : Chain A N n) (i : Fin (n + 1)) :
    L.space i ≤ LinearMap.ker (shift A N ^ (i : ℕ)) := by
  induction i using Fin.induction with
  | zero => simp [L.space_zero]
  | succ i ih =>
    intro v hv
    rw [Fin.val_succ, LinearMap.mem_ker, pow_succ, Module.End.mul_apply]
    exact LinearMap.mem_ker.1 (ih (L.shift_mem i hv))

theorem space_le_ker_shift_pow_length (L : Chain A N n) (i : Fin (n + 1)) :
    L.space i ≤ LinearMap.ker (shift A N ^ n) := fun _ hv =>
  mem_ker_shift_pow.2 fun b j hj =>
    mem_ker_shift_pow.1 (L.space_le_ker_shift_pow i hv) b j (le_trans (Nat.le_of_lt_succ i.2) hj)

/-- The base change of a chain along a ring map. -/
def map (f : A →+* B) (L : Chain A N n) : Chain B N n where
  space i := coordMap f (L.space i)
  space_zero := by rw [L.space_zero, coordMap_bot]
  le_succ i := coordMap_mono (L.le_succ i)
  map_shift_le i := by
    rw [coordMap, map_span, span_le]
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    rw [← shift_comp]
    exact comp_mem_coordMap (L.shift_mem i hv)
  finite_quotient i :=
    letI := f.toAlgebra
    haveI := L.finite_quotient i
    finite_quotient_coordMap (L.space i)
  projective_quotient i :=
    letI := f.toAlgebra
    haveI := L.projective_quotient i
    projective_quotient_coordMap (L.space i)
  rankAtStalk_quotient i q := by
    let := f.toAlgebra
    have := L.finite_quotient i
    have := L.projective_quotient i
    have h := rankAtStalk_quotient_coordMap (B := B) (L.space i) q
    rw [RingHom.algebraMap_toAlgebra] at h
    rw [h]
    exact L.rankAtStalk_quotient i _

theorem isBaseChange_iff {f : A →+* B} {L : Chain A N n} {L' : Chain B N n} :
    IsBaseChange f L L' ↔ L' = L.map f :=
  ⟨fun h => Chain.ext (funext h), fun h i => by rw [h]; rfl⟩

theorem map_id (L : Chain A N n) : L.map (RingHom.id A) = L :=
  Chain.ext (funext fun i => coordMap_id (L.space i))

theorem map_map (f : A →+* B) (g : B →+* C) (L : Chain A N n) :
    (L.map f).map g = L.map (g.comp f) :=
  Chain.ext (funext fun i => coordMap_coordMap f g (L.space i))

/-- A tuple of frames for the members of a chain. -/
abbrev Frame (N n : ℕ) : Type := ∀ i : Fin (n + 1), Fin (i : ℕ) → Fin 2 × Fin N

/-- Every member of the chain is framed by the tuple. -/
def IsFramedBy (L : Chain A N n) (s : Frame N n) : Prop :=
  ∀ i, (L.space i).IsFramed (s i)

theorem IsFramedBy.map {L : Chain A N n} {s : Frame N n} (h : L.IsFramedBy s) (f : A →+* B) :
    (L.map f).IsFramedBy s :=
  fun i => (h i).coordMap f

/-- Near every prime a chain is framed by some tuple. -/
theorem exists_isFramedBy (L : Chain A N n) (q : PrimeSpectrum A) :
    ∃ g ∉ q.asIdeal, ∃ s : Frame N n,
      (L.map (algebraMap A (Localization.Away g))).IsFramedBy s := by
  choose g hg s hs using fun i => by
    haveI := L.finite_quotient i
    haveI := L.projective_quotient i
    exact Submodule.exists_isFramed_coordMap (L.space i) (i := (i : ℕ))
      (fun p => by rw [card_index]; exact L.rankAtStalk_quotient i p) q
  refine ⟨∏ i, g i, ?_, s, fun i => ?_⟩
  · exact fun h => let ⟨i, _, hi⟩ := Ideal.IsPrime.prod_mem_iff.1 h; hg i hi
  · let B := Localization.Away (∏ j, g j)
    have hu : IsUnit (algebraMap A B (g i)) :=
      isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem g (Finset.mem_univ i)))
        (IsLocalization.Away.algebraMap_isUnit (∏ j, g j))
    let e : Localization.Away (g i) →+* B := IsLocalization.Away.lift (g i) hu
    have he : e.comp (algebraMap A _) = algebraMap A B := IsLocalization.Away.lift_comp (g i) hu
    have := (hs i).coordMap e
    rwa [coordMap_coordMap, he] at this

/-- Finitely many basic open sets on which a chain is framed cover the spectrum. -/
theorem exists_cover_isFramedBy (L : Chain A N n) :
    ∃ (σ : Type) (_ : Fintype σ) (g : σ → A), Ideal.span (Set.range g) = ⊤ ∧
      ∀ j, ∃ s : Frame N n, (L.map (algebraMap A (Localization.Away (g j)))).IsFramedBy s := by
  classical
  choose g hg hs using L.exists_isFramedBy
  have hspan : Ideal.span (Set.range g) = ⊤ := by
    by_contra h
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ h
    exact hg ⟨P, hP.isPrime⟩ (hle (Ideal.subset_span ⟨⟨P, hP.isPrime⟩, rfl⟩))
  obtain ⟨T, hT, hT'⟩ := (Ideal.span_eq_top_iff_finite _).1 hspan
  choose q hq using fun x : {x // x ∈ T} => hT x.2
  exact ⟨{x // x ∈ T}, inferInstance, fun x => g (q x),
    by simpa [hq, Set.range] using hT', fun j => hs (q j)⟩

variable {σ : Type} (g : σ → A) (B : σ → Type) [∀ j, CommRing (B j)] [∀ j, Algebra A (B j)]
  [∀ j, IsLocalization.Away (g j) (B j)]

include g in
theorem eq_of_forall_map_eq (hg : Ideal.span (Set.range g) = ⊤) {L L' : Chain A N n}
    (h : ∀ j, L.map (algebraMap A (B j)) = L'.map (algebraMap A (B j))) : L = L' :=
  Chain.ext (funext fun i => eq_of_forall_coordMap_eq g B hg
    fun j => congrArg (fun K : Chain (B j) N n => K.space i) (h j))

variable [Fintype σ]

include g in
/-- Framed chains over the localisations which agree on the overlaps glue. -/
theorem exists_map_eq (hg : Ideal.span (Set.range g) = ⊤) (Lj : ∀ j, Chain (B j) N n)
    (hs : ∀ j, ∃ s : Frame N n, (Lj j).IsFramedBy s)
    (h : ∀ (j k : σ) (C : Type) [CommRing C] [Algebra A C] (φ : B j →ₐ[A] C) (ψ : B k →ₐ[A] C),
      (Lj j).map φ.toRingHom = (Lj k).map ψ.toRingHom) :
    ∃ L : Chain A N n, ∀ j, L.map (algebraMap A (B j)) = Lj j := by
  choose s hs using hs
  choose sp hsp using fun i => Submodule.exists_coordMap_eq g B (fun j => (Lj j).space i)
    fun j k C _ _ φ ψ => congrArg (fun K : Chain C N n => K.space i) (h j k C φ ψ)
  have hfr (i : Fin (n + 1)) (j : σ) :
      ∃ t : Fin (i : ℕ) → Fin 2 × Fin N, (coordMap (algebraMap A (B j)) (sp i)).IsFramed t :=
    ⟨s j i, hsp i j ▸ hs j i⟩
  have hproj (i : Fin (n + 1)) : Module.Projective A ((Fin 2 × Fin N → A) ⧸ sp i) :=
    projective_quotient_of_forall_isFramed g B hg (sp i) (hfr i)
  refine ⟨{
    space := sp
    space_zero := eq_of_forall_coordMap_eq g B hg fun j => by
      rw [hsp 0 j, (Lj j).space_zero, coordMap_bot]
    le_succ := fun i v hv => mem_of_forall_comp_mem g B hg fun j => by
      rw [hsp i.succ j]
      exact (Lj j).le_succ i (hsp i.castSucc j ▸ comp_mem_coordMap hv)
    map_shift_le := fun i => map_le_iff_le_comap.2 fun v hv =>
      mem_comap.2 <| mem_of_forall_comp_mem g B hg fun j => by
        rw [hsp i.castSucc j, shift_comp]
        exact (Lj j).shift_mem i (hsp i.succ j ▸ comp_mem_coordMap hv)
    finite_quotient := fun i => inferInstance
    projective_quotient := hproj
    rankAtStalk_quotient := fun i q => ?_ }, fun j => Chain.ext (funext fun i => hsp i j)⟩
  have := hproj i
  obtain ⟨j, hj⟩ : ∃ j, g j ∉ q.asIdeal := by
    by_contra! hall
    exact q.2.ne_top (top_le_iff.1 (hg ▸ Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hall j)))
  obtain ⟨p, hp⟩ : q ∈ Set.range (PrimeSpectrum.comap (algebraMap A (B j))) := by
    rw [PrimeSpectrum.localization_away_comap_range (B j) (g j)]
    exact hj
  rw [← hp, ← rankAtStalk_quotient_coordMap, hsp i j]
  exact (Lj j).rankAtStalk_quotient i p

end Chain

end CautisKamnitzer
