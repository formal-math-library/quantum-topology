import Canon.AlgebraicTopology.Spectrum.Symmetric.InjectionMonoidModule

open CategoryTheory

attribute [local instance high] Rep.hV2

namespace InjectionMonoid

/-- The successor map `i ↦ i + 1` of `ω` as an element of `M`. -/
def succMap : InjectionMonoid := ⟨Nat.succ, Nat.succ_injective⟩

/-- The element of `M` fixing `{1, …, n}` and adding `c + 1` above. -/
def bumpAbove (n c : ℕ) : InjectionMonoid :=
  ⟨fun i ↦ if i < n then i else i + (c + 1), show Function.Injective _ from
    fun a b (h : (if a < n then a else a + (c + 1)) = if b < n then b else b + (c + 1)) ↦ by
      split_ifs at h <;> omega⟩

/-- The one-tuple `(1) ∈ I_1`. -/
def tupleZero : Fin 1 ↪ ℕ := ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩

section

variable {W : Type*} [AddCommGroup W] {_ : Module ℤ W}

/-- Membership in `W^(n)`, unfolded. -/
theorem mem_filtration (ρ : Representation ℤ InjectionMonoid W) (n : ℕ) (x : W) :
    x ∈ filtration ρ n ↔ ∀ f : InjectionMonoid, (n : ℕ∞) ≤ fixLength f → ρ f x = x := Iff.rfl

/-- `|f| ≥ n` iff `f` fixes `{1, …, n}` elementwise; catches an off-by-one in `|f|` (counting
from `1` in the `ℕ`-model, or `≤` for `<`).
Catalogue: ht-def-filtration-of-an-injective-map-and-of-an-element-of-an-m-mod. -/
theorem le_fixLength_iff (f : InjectionMonoid) (n : ℕ) :
    (n : ℕ∞) ≤ fixLength f ↔ ∀ i < n, f.1 i = i := by
  simp only [fixLength, le_iInf_iff, Nat.cast_le]
  exact ⟨fun h i hi ↦ Classical.byContradiction fun hne ↦ absurd (h i hne) (by omega),
    fun h i hne ↦ Classical.byContradiction fun hlt ↦ hne (h i (by omega))⟩

/-- The identity of `ω` moves nothing: `|1| = ⊤`; catches a convention giving `|1|` a finite
value (which would drop `id` from the maps defining `W^(n)`).
Catalogue: ht-def-filtration-of-an-injective-map-and-of-an-element-of-an-m-mod. -/
theorem fixLength_one : fixLength 1 = ⊤ := iInf₂_eq_top.2 fun _ hi ↦ (hi rfl).elim

/-- The successor moves `1 ∈ ω`, so `|succ| = 0`; catches `|f|` counted from `1`.
Catalogue: ht-def-filtration-of-an-injective-map-and-of-an-element-of-an-m-mod. -/
theorem fixLength_succMap : fixLength succMap = 0 := by
  refine le_antisymm ?_ zero_le
  have := iInf₂_le (f := fun (i : ℕ) (_ : succMap.1 i ≠ i) ↦ (i : ℕ∞)) 0 (Nat.succ_ne_self 0)
  exact this.trans_eq Nat.cast_zero

/-- `W` is tame iff every element has finite filtration, i.e. the `W^(n)` exhaust `W`; catches a
tameness condition on maps fixing the wrong set, and a filtration of `x` that is not the least `n`.
Catalogue: ht-def-tame-module-over-the-injection-monoid. -/
theorem isTame_iff_elementFiltration_lt_top (ρ : Representation ℤ InjectionMonoid W) :
    IsTame ρ ↔ ∀ x, elementFiltration ρ x < ⊤ := by
  simp only [IsTame, elementFiltration, iInf_lt_iff, mem_filtration, le_fixLength_iff,
    ENat.natCast_lt_top, exists_prop, and_true]

/-- `(sh W)^(n) = W^(1+n)`: shifting an `M`-module shifts its filtration; catches `sh W = W`.
Catalogue: ht-con-shift-homomorphism-sh-m-m-and-the-shifted-m-module-sh-w. -/
theorem filtration_shiftRep (ρ : Representation ℤ InjectionMonoid W) (n : ℕ) :
    filtration (shiftRep ρ) n = filtration ρ (n + 1) := by
  ext x
  simp only [mem_filtration, le_fixLength_iff, shiftRep, MonoidHom.coe_comp, Function.comp_apply]
  constructor
  · intro hx g hg
    have gi : Function.Injective g.1 := g.2
    have hg0 : g.1 0 = 0 := hg 0 n.succ_pos
    have hpos (i : ℕ) : g.1 (i + 1) ≠ 0 := fun h ↦ Nat.succ_ne_zero i (gi (h.trans hg0.symm))
    let f : InjectionMonoid := ⟨fun i ↦ g.1 (i + 1) - 1, show Function.Injective _ from
      fun a b (h : g.1 (a + 1) - 1 = g.1 (b + 1) - 1) ↦ by
        have := hpos a; have := hpos b
        exact Nat.succ_injective (gi (show g.1 (a + 1) = g.1 (b + 1) by omega))⟩
    have hsf : shiftHom f = g := Subtype.ext <| funext fun i ↦ by
      rcases i with _ | i
      · exact hg0.symm
      · show g.1 (i + 1) - 1 + 1 = g.1 (i + 1)
        have := hpos i; omega
    rw [← hsf]
    exact hx f fun i hi ↦ by
      show g.1 (i + 1) - 1 = i
      have := hg (i + 1) (by omega); omega
  · intro hx f hf
    refine hx (shiftHom f) fun i hi ↦ ?_
    rcases i with _ | i
    · rfl
    · show f.1 i + 1 = i + 1
      rw [hf i (by omega)]

/-- On `M` alone the twisted one-fold shift is the shift: `(1, f)` acts as `sh f`; catches a
twisted shift not restricting to `sh` (or `sh W = W`).
Catalogue: ht-con-the-m-twisted-m-fold-shift-sh-m-w-of-an-m-module. -/
theorem twistedShift_one_one (ρ : Representation ℤ InjectionMonoid W) (f : InjectionMonoid) :
    twistedShift 1 ρ (1, f) = shiftRep ρ f := by
  show ((Equiv.Perm.sign (1 : Equiv.Perm (Fin 1)) : ℤ)) • ρ (permExtend 1 1 * shiftPow 1 f) =
    ρ (shiftHom f)
  rw [map_one, map_one, one_mul, Units.val_one, one_smul]
  all_goals rfl

end

/-- The free `ℤM`-module of rank one is not tame; catches tameness asking `f`
to fix the numbers above `n` (which `1 ∈ ℤM` satisfies) instead of `{1, …, n}`.
Catalogue: ht-def-tame-module-over-the-injection-monoid. -/
theorem not_isTame_leftRegular :
    ¬ IsTame (Representation.ofMulAction ℤ InjectionMonoid InjectionMonoid) := fun h ↦ by
  obtain ⟨n, hn⟩ := h (MonoidAlgebra.single 1 1)
  have h1 := hn (bumpAbove n 0) fun i hi ↦ if_pos hi
  rw [Representation.ofMulAction_single, smul_eq_mul, mul_one] at h1
  have hne : bumpAbove n 0 ≠ 1 := fun he ↦ by
    have h2 : (bumpAbove n 0).1 n = n := congrArg (fun g : InjectionMonoid ↦ g.1 n) he
    simp [bumpAbove] at h2
  have h3 := congrArg (fun y ↦ MonoidAlgebra.coeff y (bumpAbove n 0)) h1
  simp [MonoidAlgebra.coeff_single, hne.symm] at h3

/-- `ℤ` with the trivial `M`-action is tame, with `n = 0` (degenerate case); catches a tameness
condition that no module satisfies.
Catalogue: ht-def-tame-module-over-the-injection-monoid. -/
theorem isTame_trivial : IsTame (Representation.trivial ℤ InjectionMonoid ℤ) :=
  fun _ ↦ ⟨0, fun _ _ ↦ rfl⟩

/-- `P_0 = ℤ` with the trivial `M`-action (`I_0` is the single empty tuple);
catches a carrier other than the free abelian group on `I_n`.
Catalogue: ht-con-the-tame-m-modules-p-n-of-ordered-n-tuples-of-distinct-natur. -/
theorem tupleRep_zero (f : InjectionMonoid) : tupleRep 0 f = LinearMap.id := by
  have h : (fun t : Fin 0 ↪ ℕ ↦ f • t) = id :=
    funext fun t ↦ Function.Embedding.ext fun i ↦ i.elim0
  rw [tupleRep, Representation.ofMulAction_def, h, Finsupp.lmapDomain_id]
  exact LinearMap.ext fun x ↦ by simp

/-- A basis tuple with all entries in `{1, …, m}` lies in `P_n^(m)`; catches an action on `I_n`
other than postcomposition.
Catalogue: ht-con-the-tame-m-modules-p-n-of-ordered-n-tuples-of-distinct-natur. -/
theorem single_mem_filtration_tupleRep {n m : ℕ} (t : Fin n ↪ ℕ) (ht : ∀ j, t j < m) :
    MonoidAlgebra.single t (1 : ℤ) ∈ filtration (tupleRep n) m :=
  (mem_filtration _ _ _).2 fun f hf ↦ by
    have hft : f • t = t :=
      Function.Embedding.ext fun j ↦ (le_fixLength_iff f m).1 hf _ (ht j)
    rw [tupleRep, Representation.ofMulAction_single, hft]

/-- `P_n^(m) = 0` for `m < n`: an `n`-tuple of distinct numbers has an entry outside `{1, …, m}`;
catches a trivial `M`-action on `I_n` and a filtration using `|f| > n`.
Catalogue: ht-con-the-tame-m-modules-p-n-of-ordered-n-tuples-of-distinct-natur. -/
theorem filtration_tupleRep_eq_bot {m n : ℕ} (h : m < n) : filtration (tupleRep n) m = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun x hx ↦ ?_
  rw [← MonoidAlgebra.coeff_eq_zero]
  ext t
  obtain ⟨j, hj⟩ : ∃ j, m ≤ t j := by
    by_contra hc
    simp only [not_exists, not_le] at hc
    have := Fintype.card_le_of_embedding (⟨fun j ↦ ⟨t j, hc j⟩, fun a b hab ↦
      t.injective (congrArg Fin.val hab)⟩ : Fin n ↪ Fin m)
    simp only [Fintype.card_fin] at this
    omega
  have hg : (m : ℕ∞) ≤ fixLength (bumpAbove m (t j)) :=
    (le_fixLength_iff _ _).2 fun i hi ↦ if_pos hi
  have key : t ∉ Set.range (fun s : Fin n ↪ ℕ ↦ bumpAbove m (t j) • s) := by
    rintro ⟨s, hs⟩
    have h1 : (if s j < m then s j else s j + (t j + 1)) = t j :=
      congrArg (fun e : Fin n ↪ ℕ ↦ e j) hs
    split_ifs at h1 <;> omega
  have hx' : ∀ f : InjectionMonoid, (m : ℕ∞) ≤ fixLength f → tupleRep n f x = x := hx
  rw [← hx' _ hg]
  exact Finsupp.mapDomain_of_notMem_range x.coeff t key

/-- The basis element `(1) ∈ P_1` has filtration exactly `1`; catches the filtration of an
element taken as a supremum, a filtration using `|f| > n`, and a trivial action on `I_1`.
Catalogue: ht-def-filtration-of-an-injective-map-and-of-an-element-of-an-m-mod. -/
theorem elementFiltration_single_tupleZero :
    elementFiltration (tupleRep 1) (MonoidAlgebra.single tupleZero 1) = 1 := by
  unfold elementFiltration
  refine le_antisymm ?_ (le_iInf₂ fun i hi ↦ ?_)
  · exact (iInf₂_le 1 (single_mem_filtration_tupleRep tupleZero fun _ ↦ Nat.zero_lt_one)).trans_eq
      Nat.cast_one
  · rcases i with _ | i
    · rw [filtration_tupleRep_eq_bot Nat.zero_lt_one, AddSubgroup.mem_bot,
        MonoidAlgebra.single_eq_zero] at hi
      exact absurd hi one_ne_zero
    · exact_mod_cast Nat.succ_le_succ (Nat.zero_le i)

/-- `sh(succ)` fixes `1 ∈ ω` and sends `2 ↦ 3` (in `ℕ`: `0 ↦ 0`, `1 ↦ 2`); catches `sh f` not
fixing the new first point, or not adding one.
Catalogue: ht-con-shift-homomorphism-sh-m-m-and-the-shifted-m-module-sh-w. -/
theorem shiftHom_succMap : (shiftHom succMap).1 0 = 0 ∧ (shiftHom succMap).1 1 = 2 := ⟨rfl, rfl⟩

/-- `sh²(succ)` fixes `1, 2 ∈ ω` and sends `3 ↦ 4`; catches an `m`-fold shift not iterated
`m` times.
Catalogue: ht-con-the-m-twisted-m-fold-shift-sh-m-w-of-an-m-module. -/
theorem shiftPow_two_succMap : (shiftPow 2 succMap).1 1 = 1 ∧ (shiftPow 2 succMap).1 2 = 3 :=
  ⟨rfl, rfl⟩

/-- The transposition of `{1, 2}` acts on `sh² ℤ` (trivial action) by `-1`; catches an untwisted
`Σ_m`-action (no sign).
Catalogue: ht-con-the-m-twisted-m-fold-shift-sh-m-w-of-an-m-module. -/
theorem twistedShift_swap_trivial (x : ℤ) :
    twistedShift 2 (Representation.trivial ℤ InjectionMonoid ℤ) (Equiv.swap 0 1, 1) x = -x := by
  simp [twistedShift, Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide)]

/-- `σ + f` on an example: `(τ₁₂, succ) ∈ Σ_2 × M` swaps `1, 2` and sends `3 ↦ 4`; catches a block
sum that forgets the permutation or the shifted map.
Catalogue: ht-con-the-m-twisted-m-fold-shift-sh-m-w-of-an-m-module. -/
theorem blockSum_swap_succMap : (blockSum 2 (Equiv.swap 0 1, succMap)).1 0 = 1 ∧
    (blockSum 2 (Equiv.swap 0 1, succMap)).1 2 = 3 := by
  decide

/-- The transposition acts on `sh² ℤ` in `Rep` by `-1`; catches a packaged `Σ_N`-action that
ignores `σ` or drops the sign.
Catalogue: ht-con-the-m-twisted-m-fold-shift-sh-m-w-of-an-m-module. -/
theorem twistedShiftPerm_swap_trivial (x : ℤ) :
    (twistedShiftPerm 2 (Rep.trivial ℤ InjectionMonoid ℤ) (Equiv.swap 0 1)).hom x = -x :=
  twistedShift_swap_trivial x

/-- `Δ(χ_{1,2}) ∈ Σ_3` (`n = 1`) sends `1 ↦ 3` and `2 ↦ 1`; catches `χ_{p,1}` for `χ_{1,p}` and a
block transposition.
Catalogue: ht-con-inverting-a-graded-shifted-selfmap-of-a-graded-m-module. -/
theorem blockShuffle_one_two : (blockShuffle 1 2 ⟨0, by decide⟩ : ℕ) = 2 ∧
    (blockShuffle 1 2 ⟨1, by decide⟩ : ℕ) = 0 := by
  decide

/-- The constant graded `M`-module `ℤ` with trivial action. -/
abbrev trivialGraded : ℤ → Rep ℤ InjectionMonoid := fun _ ↦ Rep.trivial ℤ InjectionMonoid ℤ

/-- The identity of `ℤ` as a graded-shifted selfmap `ℤ → sh^n ℤ[k]`. -/
def trivialSelfMap (n : ℕ) (k : ℤ) : GradedShiftedSelfMap trivialGraded n k := fun _ ↦
  Rep.ofHom ⟨LinearMap.id, fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩

/-- For `n = 0`, `k = 1` on trivial `ℤ`, `V(f,1) → V(f,2)` is `-1`; catches a transition map
without the sign `(-1)^{kp}`.
Catalogue: ht-con-inverting-a-graded-shifted-selfmap-of-a-graded-m-module. -/
theorem localizationMap_sign (x : ℤ) :
    (localizationMap trivialGraded 0 1 (trivialSelfMap 0 1) 0 1).hom x = -x := by
  change ((-1 : ℤ) ^ ((1 : ℤ).natAbs * 1)) • ((Equiv.Perm.sign (blockShuffle 0 1) : ℤ) • x) = -x
  rw [show Equiv.Perm.sign (blockShuffle 0 1) = 1 by decide]
  simp

/-- For `n = 1`, `k = 0` on trivial `ℤ`, `V(f,1) → V(f,2)` is `-1`: `Δ(χ_{1,1})` is a
transposition acting through the sign-twisted `Σ_2`-action; catches a transition map without
`Δ(χ_{1,p})` or with an untwisted action.
Catalogue: ht-con-inverting-a-graded-shifted-selfmap-of-a-graded-m-module. -/
theorem localizationMap_shuffle_one (x : ℤ) :
    (localizationMap trivialGraded 1 0 (trivialSelfMap 1 0) 0 1).hom x = -x := by
  change ((-1 : ℤ) ^ ((0 : ℤ).natAbs * 1)) • ((Equiv.Perm.sign (blockShuffle 1 1) : ℤ) • x) = -x
  rw [show Equiv.Perm.sign (blockShuffle 1 1) = -1 by decide]
  simp

/-- For `n = 1`, `k = 0` on trivial `ℤ`, `V(f,2) → V(f,3)` is `+1`: `Δ(χ_{1,2})` is a 3-cycle;
catches a block transposition in place of `χ_{1,p}`.
Catalogue: ht-con-inverting-a-graded-shifted-selfmap-of-a-graded-m-module. -/
theorem localizationMap_shuffle_two (x : ℤ) :
    (localizationMap trivialGraded 1 0 (trivialSelfMap 1 0) 0 2).hom x = x := by
  change ((-1 : ℤ) ^ ((0 : ℤ).natAbs * 2)) • ((Equiv.Perm.sign (blockShuffle 1 2) : ℤ) • x) = x
  rw [show Equiv.Perm.sign (blockShuffle 1 2) = 1 by decide]
  simp

/-- Inverting the zero selfmap gives `0`; catches `f⁻¹V` taken as a term of the sequence rather
than its colimit.
Catalogue: ht-con-inverting-a-graded-shifted-selfmap-of-a-graded-m-module. -/
theorem isZero_localization_zero (n : ℕ) (k l : ℤ) :
    Limits.IsZero (localization trivialGraded n k (fun _ ↦ 0) l) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  refine Limits.colimit.hom_ext fun p ↦ ?_
  have h : localizationMap trivialGraded n k (fun _ ↦ 0) l p = 0 := by
    unfold localizationMap
    rw [show Rep.resMap (shiftPow (p * n)) (0 : trivialGraded (l + p * k) ⟶
      Rep.res (shiftPow n) (trivialGraded (l + p * k + k))) = 0 from rfl, Limits.zero_comp]
  have hι : Limits.colimit.ι (Functor.ofSequence (localizationMap trivialGraded n k (fun _ ↦ 0) l))
      p = 0 := by
    rw [← Limits.colimit.w _ (homOfLE (Nat.le_add_right p 1)), Functor.ofSequence_map_homOfLE_succ,
      h]
    exact Limits.zero_comp
  rw [hι]
  exact Limits.zero_comp.trans Limits.zero_comp.symm

end InjectionMonoid
