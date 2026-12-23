/-
The bundle of rank two over the chains.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Stack
import Mathlib.Algebra.Exact.Basic

/-!
# The quotient `z⁻¹(L k) / L k`

For a chain of length `k < N` the quotient `z⁻¹(L k) / L k` is projective of rank two, its
formation commutes with base change, and the chains of length `k + 1` over it are its line
subbundles.
-/

noncomputable section

namespace Submodule

variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]

/-- A projective quotient splits the quotient by a smaller submodule. -/
theorem nonempty_quotient_equiv_prod {S T : Submodule A M} (h : S ≤ T)
    [Module.Projective A (M ⧸ T)] :
    Nonempty ((M ⧸ S) ≃ₗ[A] (T ⧸ S.comap T.subtype) × (M ⧸ T)) := by
  let f : (T ⧸ S.comap T.subtype) →ₗ[A] M ⧸ S := (S.comap T.subtype).mapQ S T.subtype le_rfl
  let g : (M ⧸ S) →ₗ[A] M ⧸ T := factor h
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ x
    simp only [f, LinearMap.mem_ker, mapQ_apply, mem_bot, Quotient.mk_eq_zero]
    exact fun hx => hx
  have hfg : Function.Exact f g := by
    intro y
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective _ y
    simp only [g, ← mkQ_apply, factor_mk]
    simp only [mkQ_apply, Quotient.mk_eq_zero]
    constructor
    · exact fun hy => ⟨Quotient.mk ⟨y, hy⟩, rfl⟩
    · rintro ⟨x, hx⟩
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ x
      rw [show f (Quotient.mk x) = Quotient.mk (x : M) from rfl, Quotient.eq] at hx
      simpa using sub_mem x.2 (h hx)
  obtain ⟨l, hl⟩ := Module.projective_lifting_property g LinearMap.id (factor_surjective h)
  exact ⟨(hfg.splitSurjectiveEquiv hf ⟨l, hl⟩).1⟩

theorem projective_subquotient {S T : Submodule A M} (h : S ≤ T)
    [Module.Finite A (M ⧸ S)] [Module.Projective A (M ⧸ S)] [Module.Projective A (M ⧸ T)] :
    Module.Finite A (T ⧸ S.comap T.subtype) ∧ Module.Projective A (T ⧸ S.comap T.subtype) ∧
      ∀ q : PrimeSpectrum A, Module.rankAtStalk (T ⧸ S.comap T.subtype) q +
        Module.rankAtStalk (M ⧸ T) q = Module.rankAtStalk (M ⧸ S) q := by
  obtain ⟨e⟩ := nonempty_quotient_equiv_prod h
  have hp := Module.Projective.of_equiv e
  have hf : Module.Finite A (T ⧸ S.comap T.subtype) := Module.Finite.of_surjective
    (LinearMap.fst A _ _ ∘ₗ e.toLinearMap) (Prod.fst_surjective.comp e.surjective)
  have hpT : Module.Projective A (T ⧸ S.comap T.subtype) := Module.Projective.of_split
    (LinearMap.inl A _ (M ⧸ T)) (LinearMap.fst A _ _) (LinearMap.fst_comp_inl A _ _)
  have : Module.Finite A (M ⧸ T) := Module.Finite.of_surjective
    (LinearMap.snd A _ _ ∘ₗ e.toLinearMap) (Prod.snd_surjective.comp e.surjective)
  exact ⟨hf, hpT, fun q => by rw [Module.rankAtStalk_eq_of_equiv e, Module.rankAtStalk_prod]; rfl⟩

end Submodule

namespace CautisKamnitzer

open Submodule

variable {A B : Type} [CommRing A] [CommRing B] {N k : ℕ}

/-- The right inverse of `z` moving every coordinate one step up. -/
def shiftUp (A : Type) [CommRing A] (N : ℕ) :
    (Fin 2 × Fin N → A) →ₗ[A] (Fin 2 × Fin N → A) where
  toFun v p := if (p.2 : ℕ) = 0 then 0 else v (p.1, ⟨(p.2 : ℕ) - 1, by omega⟩)
  map_add' v w := by funext p; by_cases h : (p.2 : ℕ) = 0 <;> simp [h]
  map_smul' c v := by funext p; by_cases h : (p.2 : ℕ) = 0 <;> simp [h]

theorem shiftUp_apply (v : Fin 2 × Fin N → A) (b : Fin 2) (j : Fin N) :
    shiftUp A N v (b, j) =
      if (j : ℕ) = 0 then 0 else v (b, ⟨(j : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩) :=
  rfl

variable (A) in
/-- The vector with the given values in the last coordinate of each block. -/
def lastVector (h : 0 < N) : (Fin 2 → A) →ₗ[A] (Fin 2 × Fin N → A) where
  toFun a p := if p.2 = ⟨N - 1, by omega⟩ then a p.1 else 0
  map_add' v w := by
    funext p
    by_cases hp : p.2 = (⟨N - 1, by omega⟩ : Fin N) <;> simp [hp]
  map_smul' c v := by
    funext p
    by_cases hp : p.2 = (⟨N - 1, by omega⟩ : Fin N) <;> simp [hp]

theorem lastVector_apply (h : 0 < N) (a : Fin 2 → A) (b : Fin 2) (j : Fin N) :
    lastVector A h a (b, j) = if j = ⟨N - 1, by omega⟩ then a b else 0 :=
  rfl

theorem shift_shiftUp_add (h : 0 < N) (v : Fin 2 × Fin N → A) :
    shift A N (shiftUp A N v) + lastVector A h (fun b => v (b, ⟨N - 1, by omega⟩)) = v := by
  funext ⟨b, j⟩
  rw [Pi.add_apply, lastVector_apply]
  by_cases hj : (j : ℕ) + 1 < N
  · rw [shift_apply_of_lt _ _ _ hj, shiftUp_apply, if_neg (by simp),
      if_neg (by simp only [Fin.ext_iff]; omega), add_zero]
    congr 2
  · have hj' : j = ⟨N - 1, by omega⟩ := Fin.ext (show (j : ℕ) = N - 1 by omega)
    rw [shift_apply_of_le _ _ _ (Nat.le_of_not_lt hj), if_pos hj', zero_add, hj']

theorem shift_apply_top (h : 0 < N) (v : Fin 2 × Fin N → A) (b : Fin 2) :
    shift A N v (b, ⟨N - 1, by omega⟩) = 0 :=
  shift_apply_of_le _ _ _ (show N ≤ N - 1 + 1 by omega)

/-- The image of `z` consists of the vectors vanishing in the last coordinate of each block. -/
theorem mem_range_shift_iff (h : 0 < N) {v : Fin 2 × Fin N → A} :
    v ∈ LinearMap.range (shift A N) ↔ ∀ b : Fin 2, v (b, ⟨N - 1, by omega⟩) = 0 := by
  refine ⟨?_, fun hv => ⟨shiftUp A N v, ?_⟩⟩
  · rintro ⟨u, rfl⟩ b
    exact shift_apply_top h u b
  · have h' := shift_shiftUp_add h v
    rwa [show (fun b => v (b, (⟨N - 1, by omega⟩ : Fin N))) = 0 from funext hv, map_zero,
      add_zero] at h'

/-- For a submodule inside the image of `z`, the quotient by it splits off the quotient by its
preimage under `z` and the last coordinates. -/
theorem nonempty_quotient_equiv_comap_shift (h : 0 < N) {S : Submodule A (Fin 2 × Fin N → A)}
    (hS : S ≤ LinearMap.range (shift A N)) :
    Nonempty (((Fin 2 × Fin N → A) ⧸ S) ≃ₗ[A]
      ((Fin 2 × Fin N → A) ⧸ S.comap (shift A N)) × (Fin 2 → A)) := by
  let top : (Fin 2 × Fin N → A) →ₗ[A] (Fin 2 → A) :=
    LinearMap.funLeft A A fun b => (b, ⟨N - 1, by omega⟩)
  let Φ : (Fin 2 × Fin N → A) →ₗ[A]
      ((Fin 2 × Fin N → A) ⧸ S.comap (shift A N)) × (Fin 2 → A) :=
    ((S.comap (shift A N)).mkQ ∘ₗ shiftUp A N).prod top
  have hsplit (v : Fin 2 × Fin N → A) (h2 : top v = 0) : shift A N (shiftUp A N v) = v := by
    have h' := shift_shiftUp_add h v
    rwa [show (fun b => v (b, (⟨N - 1, by omega⟩ : Fin N))) = 0 from h2, map_zero, add_zero] at h'
  have hker : LinearMap.ker Φ = S := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.prod_apply, Function.prod, Prod.mk_eq_zero,
      LinearMap.comp_apply, mkQ_apply, Quotient.mk_eq_zero, mem_comap]
    refine ⟨fun ⟨h1, h2⟩ => hsplit v h2 ▸ h1, fun hv => ?_⟩
    have h2 : top v = 0 := funext ((mem_range_shift_iff h).1 (hS hv))
    exact ⟨(hsplit v h2).symm ▸ hv, h2⟩
  have hsurj : Function.Surjective Φ := by
    intro ⟨x, a⟩
    obtain ⟨u, rfl⟩ := (S.comap (shift A N)).mkQ_surjective x
    refine ⟨shift A N u + lastVector A h a, Prod.ext ?_ (funext fun b => ?_)⟩
    · show (S.comap (shift A N)).mkQ (shiftUp A N _) = (S.comap (shift A N)).mkQ u
      rw [mkQ_apply, mkQ_apply, Submodule.Quotient.eq, mem_comap, map_sub]
      have h' := shift_shiftUp_add h (shift A N u + lastVector A h a)
      have htop : (fun b => (shift A N u + lastVector A h a) (b, (⟨N - 1, by omega⟩ : Fin N))) =
          a := funext fun b => by
        rw [Pi.add_apply, shift_apply_top h, lastVector_apply, if_pos rfl, zero_add]
      rw [htop] at h'
      rw [add_right_cancel h', sub_self]
      exact zero_mem _
    · show (shift A N u + lastVector A h a) (b, ⟨N - 1, by omega⟩) = a b
      rw [Pi.add_apply, shift_apply_top h, lastVector_apply, if_pos rfl, zero_add]
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (Φ.quotKerEquivOfSurjective hsurj)⟩

/-- For a submodule inside the image of `z` the quotient by its preimage is projective, of rank
two less than the quotient by it. -/
theorem quotient_comap_shift (h : 0 < N) {S : Submodule A (Fin 2 × Fin N → A)}
    (hS : S ≤ LinearMap.range (shift A N)) [Module.Projective A ((Fin 2 × Fin N → A) ⧸ S)] :
    Module.Finite A ((Fin 2 × Fin N → A) ⧸ S.comap (shift A N)) ∧
      Module.Projective A ((Fin 2 × Fin N → A) ⧸ S.comap (shift A N)) ∧
      ∀ q : PrimeSpectrum A,
        Module.rankAtStalk ((Fin 2 × Fin N → A) ⧸ S.comap (shift A N)) q + 2 =
          Module.rankAtStalk ((Fin 2 × Fin N → A) ⧸ S) q := by
  obtain ⟨e⟩ := nonempty_quotient_equiv_comap_shift h hS
  have := Module.Projective.of_equiv e
  have hp : Module.Projective A ((Fin 2 × Fin N → A) ⧸ S.comap (shift A N)) :=
    Module.Projective.of_split (LinearMap.inl A _ (Fin 2 → A)) (LinearMap.fst A _ _)
      (LinearMap.fst_comp_inl A _ _)
  refine ⟨inferInstance, hp, fun q => ?_⟩
  have : Nontrivial A :=
    ⟨⟨0, 1, fun h0 => q.2.ne_top ((Ideal.eq_top_iff_one _).2 (h0 ▸ q.asIdeal.zero_mem))⟩⟩
  rw [Module.rankAtStalk_eq_of_equiv e, Module.rankAtStalk_prod, Pi.add_apply,
    Module.rankAtStalk_eq_finrank_of_free (M := Fin 2 → A), Pi.natCast_apply, Nat.cast_id,
    Module.finrank_pi, Fintype.card_fin]

theorem coordMap_map_shift (f : A →+* B) (S : Submodule A (Fin 2 × Fin N → A)) :
    coordMap f (S.map (shift A N)) = (coordMap f S).map (shift B N) := by
  refine le_antisymm (span_le.2 ?_) ?_
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨f ∘ v, comp_mem_coordMap hv, (shift_comp f v).symm⟩
  · rw [coordMap, map_span, span_le]
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    rw [← shift_comp]
    exact comp_mem_coordMap (mem_map_of_mem hv)

/-- Preimages under `z` of submodules inside its image commute with base change. -/
theorem coordMap_comap_shift (f : A →+* B) {S : Submodule A (Fin 2 × Fin N → A)}
    (hS : S ≤ LinearMap.range (shift A N)) :
    coordMap f (S.comap (shift A N)) = (coordMap f S).comap (shift B N) := by
  refine le_antisymm (span_le.2 ?_) fun w hw => ?_
  · rintro _ ⟨v, hv, rfl⟩
    show shift B N (f ∘ v) ∈ coordMap f S
    rw [← shift_comp]
    exact comp_mem_coordMap hv
  · rw [mem_comap, ← map_comap_eq_self hS, coordMap_map_shift] at hw
    obtain ⟨u, hu, hzu⟩ := hw
    rw [← add_sub_cancel u w]
    refine add_mem hu (coordMap_mono (fun v hv => ?_) (?_ : w - u ∈ coordMap f
      (LinearMap.ker (shift A N ^ 1))))
    · rw [pow_one] at hv
      rw [mem_comap, LinearMap.mem_ker.1 hv]
      exact zero_mem _
    · have hk : w - u ∈ LinearMap.ker (shift B N ^ 1) := by
        rw [pow_one, LinearMap.mem_ker, map_sub, hzu, sub_self]
      rw [ker_shift_pow_eq_span] at hk
      refine span_le.2 ?_ hk
      rintro _ ⟨b, j, hj, rfl⟩
      have hmem : Pi.single (b, j) (1 : A) ∈ LinearMap.ker (shift A N ^ 1) := by
        rw [ker_shift_pow_eq_span]
        exact subset_span ⟨b, j, hj, rfl⟩
      have := comp_mem_coordMap (f := f) hmem
      rwa [show f ∘ Pi.single (b, j) (1 : A) = Pi.single (b, j) 1 from
        funext fun q => by by_cases h : q = (b, j) <;> simp [h]] at this

namespace Chain

theorem last_le_preimageLast (L : Chain A N k) : L.space (Fin.last k) ≤ L.preimageLast := by
  intro v hv
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0
    rw [show (Fin.last 0) = 0 from rfl, L.space_zero, mem_bot] at hv
    rw [preimageLast, mem_comap, hv, map_zero]
    exact zero_mem _
  · have hlast : (Fin.last k) = Fin.succ ⟨k - 1, by omega⟩ :=
      Fin.ext (show k = k - 1 + 1 by omega)
    have hv' : v ∈ L.space (Fin.succ ⟨k - 1, by omega⟩) := hlast ▸ hv
    exact (show shift A N v ∈ L.space (Fin.last k) from hlast ▸ L.le_succ _ (L.shift_mem _ hv'))

/-- For `k < N` the last member lies in the image of `z`. -/
theorem last_le_range_shift (hk : k + 1 ≤ N) (L : Chain A N k) :
    L.space (Fin.last k) ≤ LinearMap.range (shift A N) := fun v hv =>
  (mem_range_shift_iff (show 0 < N by omega)).2 fun b =>
    mem_ker_shift_pow.1 (L.space_le_ker_shift_pow_length _ hv) b _ (show k ≤ N - 1 by omega)

theorem preimageLast_quotient (hk : k + 1 ≤ N) (L : Chain A N k) :
    Module.Finite A ((Fin 2 × Fin N → A) ⧸ L.preimageLast) ∧
      Module.Projective A ((Fin 2 × Fin N → A) ⧸ L.preimageLast) ∧
      ∀ q : PrimeSpectrum A,
        Module.rankAtStalk ((Fin 2 × Fin N → A) ⧸ L.preimageLast) q + (k + 2) = 2 * N := by
  have := L.projective_quotient (Fin.last k)
  obtain ⟨h1, h2, h3⟩ := quotient_comap_shift (show 0 < N by omega) (L.last_le_range_shift hk)
  refine ⟨h1, h2, fun q => ?_⟩
  have e1 : Module.rankAtStalk ((Fin 2 × Fin N → A) ⧸ L.preimageLast) q + 2 =
      Module.rankAtStalk ((Fin 2 × Fin N → A) ⧸ L.space (Fin.last k)) q := h3 q
  have e2 := L.rankAtStalk_quotient (Fin.last k) q
  simp only [Fin.val_last] at e2
  omega

theorem lastQuotient_isRankTwo (hk : k + 1 ≤ N) (L : Chain A N k) :
    Module.Finite A L.lastQuotient ∧ Module.Projective A L.lastQuotient ∧
      ∀ q : PrimeSpectrum A, Module.rankAtStalk L.lastQuotient q = 2 := by
  obtain ⟨-, hp, hr⟩ := L.preimageLast_quotient hk
  have := L.finite_quotient (Fin.last k)
  have := L.projective_quotient (Fin.last k)
  obtain ⟨h1, h2, h3⟩ := projective_subquotient L.last_le_preimageLast
  refine ⟨h1, h2, fun q => ?_⟩
  have e1 : Module.rankAtStalk L.lastQuotient q +
      Module.rankAtStalk ((Fin 2 × Fin N → A) ⧸ L.preimageLast) q =
      Module.rankAtStalk ((Fin 2 × Fin N → A) ⧸ L.space (Fin.last k)) q := h3 q
  have e2 := hr q
  have e3 := L.rankAtStalk_quotient (Fin.last k) q
  simp only [Fin.val_last] at e3
  omega

theorem preimageLast_map (hk : k + 1 ≤ N) (f : A →+* B) (L : Chain A N k) :
    (L.map f).preimageLast = coordMap f L.preimageLast :=
  (coordMap_comap_shift f (L.last_le_range_shift hk)).symm

theorem isLineSubbundle_last (hk : k + 1 ≤ N) {L : Chain A N k} (L₁ : Chain A N (k + 1))
    (h : L₁.truncate = L) : L.IsLineSubbundle (L₁.space (Fin.last (k + 1))) := by
  subst h
  have hPE : L₁.space (Fin.last (k + 1)) ≤ L₁.truncate.preimageLast :=
    fun v hv => L₁.shift_mem_truncate hv
  obtain ⟨-, hp, hr⟩ := L₁.truncate.preimageLast_quotient hk
  have := L₁.finite_quotient (Fin.last (k + 1))
  have := L₁.projective_quotient (Fin.last (k + 1))
  obtain ⟨h1, h2, h3⟩ := projective_subquotient hPE
  refine ⟨L₁.truncate_last_le, hPE, h1, h2, fun q => ?_⟩
  have e1 := h3 q
  have e2 := hr q
  have e3 := L₁.rankAtStalk_quotient (Fin.last (k + 1)) q
  simp only [Fin.val_last] at e3
  omega

theorem existsUnique_of_isLineSubbundle (hk : k + 1 ≤ N) {L : Chain A N k}
    {P : Submodule A (Fin 2 × Fin N → A)} (hP : L.IsLineSubbundle P) :
    ∃! L₁ : Chain A N (k + 1), L₁.truncate = L ∧ L₁.space (Fin.last (k + 1)) = P := by
  obtain ⟨hLP, hPE, hf, hp, hr⟩ := hP
  obtain ⟨hEf, hEp, hEr⟩ := L.preimageLast_quotient hk
  obtain ⟨e⟩ := nonempty_quotient_equiv_prod hPE
  refine ⟨L.snoc P hLP (map_le_iff_le_comap.2 hPE) inferInstance
    (Module.Projective.of_equiv e.symm) (fun q => ?_),
    ⟨truncate_snoc _ _ _ _ _ _ _, snoc_space_last _ _ _ _ _ _ _⟩, fun L₁ hL₁ =>
      ext_truncate (hL₁.1.trans (truncate_snoc _ _ _ _ _ _ _).symm)
        (hL₁.2.trans (snoc_space_last _ _ _ _ _ _ _).symm)⟩
  rw [Module.rankAtStalk_eq_of_equiv e, Module.rankAtStalk_prod, Pi.add_apply, hr q]
  have := hEr q
  omega

end Chain

end CautisKamnitzer
