import Canon.Bridge.Proofs.Manifold3.Ohtsuki.ForgetBrackets
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.MarksPure
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.YBound

/-!
# The base braid and the commutator of a marked presentation

A marked presentation in which each mark is one fixed position is conjugate to a braid of the
other strands followed by a commutator of pure braids, the marks at the first positions: a pure
conjugation clears the linking of a mark with each position, as its sum over each component
vanishes. The classes of the presentation are then those of the forgotten sets of marks.

## Main results

* `Canon.BraidGroup.IsMarkedPresentation.exists_tail_commutator`.
-/

noncomputable section

open Function

namespace Canon.BraidGroup

variable {d n t : ℕ}

/-- A function whose sums over orbits vanish is a coboundary; `rep` is a point of each orbit. -/
theorem exists_sub_comp_eq {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (rep : α → α) (hrep : ∀ s, ∃ k : ℕ, (σ ^ k) s = rep s) (a : α → ℤ)
    (ha : ∀ c, (∑ s, if rep s = c then a s else 0) = 0) :
    ∃ y : α → ℤ, ∀ r, y r - y (σ r) = a r := by
  have step : ∀ (k : ℕ) (s : α), ∃ y : α → ℤ, ∀ r,
      y r - y (σ r) = (if r = s then 1 else 0) - if r = (σ ^ k) s then 1 else 0 := by
    intro k
    induction k with
    | zero => exact fun s => ⟨0, fun r => by simp⟩
    | succ k ih =>
      intro s
      obtain ⟨y, hy⟩ := ih (σ s)
      refine ⟨fun r => y r - if r = σ s then 1 else 0, fun r => ?_⟩
      have h := hy r
      rw [pow_succ, Equiv.Perm.mul_apply]
      simp only [σ.injective.eq_iff]
      linarith
  choose y hy using fun s => step (hrep s).choose s
  refine ⟨fun r => ∑ s, a s * y s r, fun r => ?_⟩
  rw [← Finset.sum_sub_distrib]
  simp only [← mul_sub, hy, fun s => (hrep s).choose_spec]
  simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  have e : (∑ s, if r = rep s then a s else 0) = 0 := by simpa only [eq_comm] using ha r
  rw [e, sub_zero]

/-- A permutation of the positions from `t` on is made by a braid of those strands. -/
theorem exists_tailBraids_toPerm_eq (π : Equiv.Perm (Fin n))
    (hπ : ∀ p : Fin n, (p : ℕ) < t → π p = p) : ∃ K ∈ tailBraids n t, toPerm K = π := by
  have hswap : ∀ (a b : Fin n), t ≤ (a : ℕ) → a ≤ b →
      Equiv.swap a b ∈ (tailBraids n t).map toPerm := by
    suffices key : ∀ (k : ℕ) (a b : Fin n), t ≤ (a : ℕ) → (a : ℕ) + k = b →
        Equiv.swap a b ∈ (tailBraids n t).map toPerm from fun a b ha hab =>
      key ((b : ℕ) - a) a b ha (Nat.add_sub_cancel' hab)
    intro k
    induction k with
    | zero =>
      intro a b _ h
      rw [show a = b from Fin.ext h, Equiv.swap_self]
      exact one_mem _
    | succ k ih =>
      intro a b ha h
      let c : Fin n := ⟨(a : ℕ) + k, by omega⟩
      have hcb : Equiv.swap c b ∈ (tailBraids n t).map toPerm := by
        refine ⟨natGen n c, natGen_mem_tailBraids (by simp [c]; omega), ?_⟩
        rw [natGen_of_lt (show (c : ℕ) < n - 1 by simp [c]; omega), toPerm_σ]
        congr 1
        exact Fin.ext (by simp [c, right]; omega)
      rcases eq_or_ne k 0 with rfl | hk
      · rwa [show c = a from Fin.ext (by simp [c])] at hcb
      rw [show Equiv.swap a b = Equiv.swap c b * Equiv.swap a c * Equiv.swap c b from
        (Equiv.swap_comm a b).trans (Equiv.swap_mul_swap_mul_swap (x := a) (y := c) (z := b)
          (by simp [c, Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)).symm]
      exact mul_mem (mul_mem hcb (ih a c ha rfl)) hcb
  have h : ∀ p : Fin n, t ≤ (π p : ℕ) ↔ t ≤ (p : ℕ) := fun p => by
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> by_contra hp
    · rw [hπ p (not_le.1 hp)] at h; exact hp h
    · have e := π.injective (hπ _ (not_le.1 hp))
      rw [e] at hp
      exact hp h
  rw [← Equiv.Perm.ofSubtype_subtypePerm (p := fun p : Fin n => t ≤ (p : ℕ)) h
    (fun p hp => not_lt.1 fun h' => hp (hπ p h'))]
  show Equiv.Perm.ofSubtype (π.subtypePerm (p := fun p : Fin n => t ≤ (p : ℕ)) h) ∈
    (tailBraids n t).map toPerm
  generalize π.subtypePerm (p := fun p : Fin n => t ≤ (p : ℕ)) h = τ
  induction τ using Equiv.Perm.swap_induction_on with
  | one => rw [map_one]; exact one_mem _
  | swap_mul τ a b _ ih =>
    rw [map_mul, Equiv.Perm.ofSubtype_swap_eq]
    refine mul_mem ?_ ih
    rcases le_total (a : Fin n) b with h' | h'
    · exact hswap _ _ a.2 h'
    · rw [Equiv.swap_comm]; exact hswap _ _ b.2 h'

/-- A braid of the strands from `t` on keeps the earlier positions. -/
theorem toPerm_tailBraids {K : BraidGroup n} (hK : K ∈ tailBraids n t) {p : Fin n}
    (hp : (p : ℕ) < t) : toPerm K p = p := by
  induction hK using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    unfold natGen
    split_ifs with h
    · rw [toPerm_σ]
      exact Equiv.swap_apply_of_ne_of_ne (by simp [left, Fin.ext_iff]; omega)
        (by simp [right, Fin.ext_iff]; omega)
    · simp
  | one => simp
  | mul x y _ _ hx hy => rw [map_mul, Equiv.Perm.mul_apply, hy, hx]
  | inv x _ hx => rw [map_inv, Equiv.Perm.inv_eq_iff_eq, hx]

/-- A braid of the strands from `t` on has no crossing with a label seen only before `t`. -/
theorem crossingCount_tailBraids_eq_zero {κ : Type*} {K : BraidGroup n}
    (hK : K ∈ tailBraids n t) {f : Fin n → κ} {a : κ} (hf : ∀ p : Fin n, t ≤ (p : ℕ) → f p ≠ a)
    {z : Sym2 κ} (hz : a ∈ z) : crossingCount K f z = 0 := by
  have htail : ∀ {g : BraidGroup n}, g ∈ tailBraids n t → ∀ p : Fin n, t ≤ (p : ℕ) →
      t ≤ (toPerm g p : ℕ) := fun hg p hp => by
    by_contra h
    have e := (toPerm _).injective (toPerm_tailBraids hg (not_le.1 h))
    rw [e] at h
    exact h hp
  have hone : ∀ g : Fin n → κ, crossingCount (1 : BraidGroup n) g z = 0 := fun g => by
    have := crossingCount_mul (1 : BraidGroup n) 1 g z
    simpa using this
  induction hK using Subgroup.closure_induction generalizing f with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    unfold natGen
    split_ifs with h
    · have hne : ∀ p : Fin n, t ≤ (p : ℕ) → f p ≠ a := hf
      rw [show σ (⟨i, h⟩ : Fin (n - 1)) = ofWord [(⟨i, h⟩, true)] by simp [ofWord_cons],
        crossingCount_ofWord]
      have e : s(f (left ⟨i, h⟩), f (right ⟨i, h⟩)) ≠ z := fun e => by
        rw [← e, Sym2.mem_iff] at hz
        rcases hz with hz | hz <;> refine hne _ ?_ hz.symm <;> simp [left, right] <;> omega
      simp [BraidWord.crossingLabelSum, pairIndicator, e]
    · exact hone f
  | one => exact hone f
  | mul x y hx _ ihx ihy =>
    rw [crossingCount_mul, ihx hf, ihy (f := f ∘ toPerm x) fun p hp => hf _ (htail hx p hp),
      add_zero]
  | inv x hx ihx =>
    have h := crossingCount_mul x⁻¹ x f z
    rw [inv_mul_cancel, hone, ihx (f := f ∘ toPerm x⁻¹) fun p hp => hf _ (htail (inv_mem hx) p hp),
      add_zero] at h
    exact h.symm

/-- The counts between a label of one strand and another label, from those of the strands. -/
theorem crossingCount_labels_eq_sum {κ : Type*} [DecidableEq κ] (g : pureBraidGroup n)
    (f : Fin n → κ) {i : Fin n} {c : κ} (hi : ∀ p, f p = f i → p = i) :
    crossingCount (g : BraidGroup n) f s(f i, c) =
      ∑ r, if f r = c then crossingCount (g : BraidGroup n) id s(i, r) else 0 := by
  induction (closure_bands n ▸ Subgroup.mem_top g : g ∈ Subgroup.closure _)
    using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨a, b, h⟩ := hg
    rw [crossingCount_band_labels h, pairIndicator]
    by_cases e : s(f a, f b) = s(f i, c)
    · obtain ⟨r, hr, hrc⟩ : ∃ r, s(a, b) = s(i, r) ∧ f r = c := by
        rcases Sym2.eq_iff.1 e with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
        · exact ⟨b, by rw [hi a e₁], e₂⟩
        · exact ⟨a, by rw [hi b e₂, Sym2.eq_swap], e₁⟩
      rw [if_pos e, Finset.sum_eq_single r (fun s _ hs => ?_) (by simp), if_pos hrc,
        crossingCount_band h, if_pos hr, mul_one]
      split_ifs
      · rw [crossingCount_band h, if_neg fun e' => hs ?_]
        rcases Sym2.eq_iff.1 (hr.symm.trans e') with ⟨-, e''⟩ | ⟨e₁, e₂⟩
        · exact e''.symm
        · exact e₁ ▸ e₂.symm ▸ rfl
      · rfl
    · rw [if_neg e, mul_zero]
      refine (Finset.sum_eq_zero fun r _ => ?_).symm
      split_ifs with hr
      · rw [crossingCount_band h, if_neg fun e' => e ?_]
        rw [← hr, ← Sym2.map_mk, e', Sym2.map_mk]
      · rfl
  | one =>
    refine (congrArg Multiplicative.toAdd (map_one (pureCrossingCount f s(f i, c)))).trans ?_
    refine (Finset.sum_eq_zero fun r _ => ?_).symm
    rw [show crossingCount ((1 : pureBraidGroup n) : BraidGroup n) id s(i, r) = 0 from
      congrArg Multiplicative.toAdd (map_one (pureCrossingCount id s(i, r))), ite_self]
  | mul p q _ _ hp hq =>
    rw [crossingCount_coe_mul, hp, hq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by rw [crossingCount_coe_mul]; split_ifs <;> simp
  | inv p _ hp =>
    rw [crossingCount_coe_inv, hp, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ => by rw [crossingCount_coe_inv]; split_ifs <;> simp

/-- The counts with strands forgotten. -/
theorem crossingCount_forgetStrands (U : Finset (Fin n)) (g : pureBraidGroup n) (a b : Fin n) :
    crossingCount (forgetStrands U g : BraidGroup n) id s(a, b) =
      if a ∈ U ∨ b ∈ U then 0 else crossingCount (g : BraidGroup n) id s(a, b) := by
  have key : (pureCrossingCount id s(a, b)).comp (forgetStrands U) =
      if a ∈ U ∨ b ∈ U then 1 else pureCrossingCount id s(a, b) := by
    refine pureBraidGroup_hom_ext fun l k => ?_
    have hband : pureCrossingCount id s(a, b) (standardBand l k) = .ofAdd
        (if s((⟨k, k.2.trans l.2⟩ : Fin n), l) = s(a, b) then 2 else 0 : ℤ) :=
      congrArg Multiplicative.ofAdd (crossingCount_band (isBand_standardBand l k) _)
    rw [MonoidHom.comp_apply, forgetStrands_standardBand]
    by_cases hab : a ∈ U ∨ b ∈ U
    · rw [if_pos hab, MonoidHom.one_apply]
      split_ifs with h
      · exact map_one _
      · rw [hband, if_neg fun e => h ?_, ofAdd_zero]
        rcases Sym2.eq_iff.1 e with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂]
        · exact hab.symm
        · exact hab
    · rw [if_neg hab]
      split_ifs with h
      · rw [map_one, hband, if_neg fun e => hab ?_, ofAdd_zero]
        rcases Sym2.eq_iff.1 e with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂] at h
        · exact h.symm
        · exact h
      · rfl
  have h := congrArg Multiplicative.toAdd (DFunLike.congr_fun key g)
  refine h.trans ?_
  split_ifs <;> rfl

/-- A strand that is forgotten without effect crosses no other, counted with sign. -/
theorem crossingCount_eq_zero_of_forgetStrand {x : pureBraidGroup n} {v : Fin n}
    (h : forgetStrand v x = x) (w : Fin n) : crossingCount (x : BraidGroup n) id s(v, w) = 0 := by
  have h' := crossingCount_forgetStrands {v} x v w
  rw [← Finset.insert_empty, forgetStrands_insert (Finset.notMem_empty v), forgetStrands_empty,
    MonoidHom.comp_id, h] at h'
  simpa using h'

/-- With the strands before `t` forgotten a braid of the later strands is left. -/
theorem forgetStrands_mem_tailBraids (U : Finset (Fin n)) (hU : ∀ p : Fin n, (p : ℕ) < t → p ∈ U)
    (g : pureBraidGroup n) : (forgetStrands U g : BraidGroup n) ∈ tailBraids n t := by
  suffices key : (⊤ : Subgroup (pureBraidGroup n)) ≤
      (tailBraids n t).comap ((pureBraidGroup n).subtype.comp (forgetStrands U)) from
    key (Subgroup.mem_top g)
  rw [← closure_standardBands, Subgroup.closure_le]
  rintro _ ⟨⟨l, k⟩, rfl⟩
  show ((forgetStrands U (standardBand l k) : pureBraidGroup n) : BraidGroup n) ∈ tailBraids n t
  rw [forgetStrands_standardBand]
  split_ifs with h
  · exact one_mem _
  · have hk : t ≤ (k : ℕ) := not_lt.1 fun hk => h (.inr (hU _ hk))
    rw [coe_standardBand]
    refine inclusion_mem_tailBraids _ ?_
    rw [lastLoop]
    have hto : toLast (l : ℕ) ((k : ℕ) + 1) ∈ tailBraids ((l : ℕ) + 1) t :=
      Subgroup.list_prod_mem (tailBraids ((l : ℕ) + 1) t) fun x hx => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
        exact natGen_mem_tailBraids (by have := i.2; omega)
    exact mul_mem (mul_mem hto (pow_mem (natGen_mem_tailBraids hk) 2)) (inv_mem hto)

/-- A forgotten strand stays forgotten. -/
theorem forgetStrand_forgetStrands_of_mem {U : Finset (Fin n)} {p : Fin n} (hp : p ∈ U)
    (g : pureBraidGroup n) : forgetStrand p (forgetStrands U g) = forgetStrands U g := by
  suffices key : (forgetStrand p).comp (forgetStrands U) = forgetStrands U from
    DFunLike.congr_fun key g
  refine pureBraidGroup_hom_ext fun l k => ?_
  simp only [MonoidHom.comp_apply, forgetStrands_standardBand, apply_ite (forgetStrand p),
    map_one, forgetStrand_standardBand]
  split_ifs with h₁ h₂ <;> try rfl
  rcases h₂ with rfl | h₂
  · exact absurd (.inl hp) h₁
  · exact absurd (.inr (show (⟨k, k.2.trans l.2⟩ : Fin n) ∈ U from
      (Fin.ext h₂ : p = ⟨k, k.2.trans l.2⟩) ▸ hp)) h₁

/-- The kept strands of a band one of whose strands is deleted. -/
theorem keepBraid_band_eq_one {N : ℕ} {a b : Fin n} {g : pureBraidGroup n} (h : IsBand a b g)
    (s : Fin n → Bool) (hs : s a = false ∨ s b = false) : keepBraid N (g : BraidGroup n) s = 1 := by
  by_cases hN : keptCount s ≤ N
  swap
  · exact dif_neg hN
  obtain ⟨u, i, rfl, hp⟩ := h
  show keepBraid N (u * σ i ^ 2 * u⁻¹) s = 1
  set s' := s ∘ toPerm u
  have hc : keptCount s' ≤ N := (keptCount_comp s _).trans_le hN
  have hoff : ¬(s' (left i) = true ∧ s' (right i) = true) := by
    rintro ⟨h₁, h₂⟩
    rcases Sym2.eq_iff.1 hp with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rcases hs with hs | hs <;>
      simp [s', e₁, e₂, hs] at h₁ h₂
  have hsq : keepBraid N (σ i ^ 2) s' = 1 := by
    rw [pow_two, keepBraid_mul, keepBraid_σ _ _ hc, if_neg hoff,
      keepBraid_σ _ _ ((keptCount_comp _ _).trans_le hc), if_neg, one_mul]
    simpa [and_comm] using hoff
  have hs' : s ∘ toPerm (u * σ i ^ 2) = s' := by
    rw [map_mul, toPerm_sq, mul_one]
  rw [keepBraid_mul, keepBraid_mul, hs', hsq, mul_one, keepBraid_inv, mul_inv_cancel]

/-- The kept strands do not see what is forgotten only at deleted strands. -/
theorem keepBraid_forgetStrands {N : ℕ} (s : Fin n → Bool) {U : Finset (Fin n)}
    (hU : ∀ p ∈ U, s p = false) (g : pureBraidGroup n) :
    keepBraid N (forgetStrands U g : BraidGroup n) s = keepBraid N (g : BraidGroup n) s := by
  let keep : pureBraidGroup n →* BraidGroup N := MonoidHom.mk' (fun g => keepBraid N g s)
    fun p q => by
      rw [Subgroup.coe_mul, keepBraid_mul, show toPerm (p : BraidGroup n) = 1 from p.2,
        Equiv.Perm.coe_one, comp_id]
  suffices key : keep.comp (forgetStrands U) = keep from DFunLike.congr_fun key g
  refine pureBraidGroup_hom_ext fun l k => ?_
  rw [MonoidHom.comp_apply, forgetStrands_standardBand]
  split_ifs with h
  · rw [map_one]
    refine (keepBraid_band_eq_one (isBand_standardBand l k) s ?_).symm
    rcases h with h | h
    exacts [.inr (hU _ h), .inl (hU _ h)]
  · rfl

/-- A deleted strand that is forgotten and has a number `±1` may be kept. -/
theorem keepClass_eq_of_forgetStrand_eq {p : Fin (n + 1)} (hp : (p : ℕ) < t)
    {K : BraidGroup (n + 1)} (hK : K ∈ tailBraids (n + 1) t) (g : pureBraidGroup (n + 1))
    (hg : forgetStrand p g = g) {φ : Fin (n + 1) → ℤ} (hφ : φ p = 1 ∨ φ p = -1)
    {s s' : Fin (n + 1) → Bool} (hs : ∀ q, s (toPerm (K * (g : BraidGroup (n + 1))) q) = s q)
    (hs' : ∀ q, s' (toPerm (K * (g : BraidGroup (n + 1))) q) = s' q)
    (hss : s ∘ p.succAbove = s' ∘ p.succAbove) :
    keepClass (K * (g : BraidGroup (n + 1))) φ s =
      keepClass (K * (g : BraidGroup (n + 1))) φ s' := by
  obtain ⟨K₀, -, -, hK₀⟩ := exists_tailBraids_conj hp hK
  set u := fromLast n p
  have hconj : u⁻¹ * (K * (g : BraidGroup (n + 1))) * u =
      inclusion n.le_succ (K₀ * (deleteStrand p g : BraidGroup n)) := by
    have e : (g : BraidGroup (n + 1)) = u * inclusion n.le_succ (deleteStrand p g) * u⁻¹ := by
      rw [← coe_forgetStrand, hg]
    rw [map_mul, ← hK₀]
    conv_lhs => rw [e]
    group
  have hsnoc : ∀ {α : Type} (f : Fin (n + 1) → α),
      f ∘ toPerm u = Fin.snoc (f ∘ p.succAbove) (f p) := fun f => funext fun q => by
    induction q using Fin.lastCases with
    | last => simp [u, toPerm_fromLast]
    | cast q => simp [u, toPerm_fromLast_castSucc]
  rw [← keepClass_conj _ u φ hs, ← keepClass_conj _ u φ hs', hconj, hsnoc, hsnoc, hsnoc,
    keepClass_inclusion _ _ _ hφ, keepClass_inclusion _ _ _ hφ, hss]

/-- Deleting forgotten strands with numbers `±1`. -/
theorem keepClass_eq_closureClass {K : BraidGroup n} (hK : K ∈ tailBraids n t)
    (g : pureBraidGroup n) (φ : Fin n → ℤ) : ∀ U : Finset (Fin n),
    (∀ p ∈ U, (p : ℕ) < t ∧ forgetStrand p g = g ∧ (φ p = 1 ∨ φ p = -1)) →
    keepClass (K * (g : BraidGroup n)) φ (fun p => decide (p ∉ U)) =
      closureClass (K * (g : BraidGroup n)) φ := by
  intro U
  induction U using Finset.induction_on with
  | empty => intro _; simpa using keepClass_all (K * (g : BraidGroup n)) φ
  | insert p U hpU ih =>
    intro hU
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := p.2; omega⟩
    rw [← ih fun q hq => hU q (Finset.mem_insert_of_mem hq)]
    obtain ⟨hp, hg, hφ⟩ := hU p (Finset.mem_insert_self _ _)
    have hinv : ∀ V : Finset (Fin (m + 1)), (∀ q ∈ V, (q : ℕ) < t) → ∀ q,
        decide (toPerm (K * (g : BraidGroup (m + 1))) q ∉ V) = decide (q ∉ V) := fun V hV q => by
      rw [map_mul, show toPerm (g : BraidGroup (m + 1)) = 1 from g.2, mul_one]
      refine decide_eq_decide.2 (not_congr ⟨fun h => ?_, fun h => ?_⟩)
      · rwa [(toPerm K).injective (toPerm_tailBraids hK (hV _ h))] at h
      · rwa [toPerm_tailBraids hK (hV _ h)]
    refine keepClass_eq_of_forgetStrand_eq hp hK g hg hφ (hinv _ fun q hq => (hU q hq).1)
      (hinv _ fun q hq => (hU q (Finset.mem_insert_of_mem hq)).1) (funext fun q => ?_)
    simp [Fin.succAbove_ne]

namespace IsMarkedPresentation

variable {x : Finset (Fin d) → HomologySphereClass →₀ ℚ} {β : BraidGroup n} {φ : Fin n → ℤ}
  {T : Fin n → Option (Fin d)}

/-- The marks of a presentation with fixed marks go to the first positions. -/
theorem exists_first (h : IsMarkedPresentation x β φ T)
    (hfix : ∀ p, T p ≠ none → toPerm β p = p) :
    ∃ (hd : d ≤ n) (β' : BraidGroup n) (φ' : Fin n → ℤ) (T' : Fin n → Option (Fin d)),
      IsMarkedPresentation x β' φ' T' ∧ (∀ p : Fin n, (p : ℕ) < d → toPerm β' p = p) ∧
        ∀ p i, T' p = some i ↔ p = Fin.castLE hd i := by
  have huniq : ∀ p q i, T p = some i → T q = some i → p = q := fun p q i hp hq => by
    by_contra hne
    have hπ : toPerm β p = p := hfix p (by simp [hp])
    have := h.eq_of_mark (fun r => if r = p then 1 else 0) (fun r => if_congr
      ⟨fun e => (toPerm β).injective (e.trans hπ.symm), fun e => e ▸ hπ⟩ rfl rfl) p q i hp hq
    simp [Ne.symm hne] at this
  choose m hm using h.exists_position
  have hinj : Injective m := fun i j e => Option.some.inj ((hm i).symm.trans (e ▸ hm j))
  have hd : d ≤ n := by simpa using Fintype.card_le_of_injective m hinj
  obtain ⟨g, hg⟩ := exists_toPerm_apply hd m hinj
  refine ⟨hd, _, _, _, h.conj g, fun p hp => ?_, fun p i => ?_⟩
  · have e : toPerm g p = m ⟨p, hp⟩ := hg ⟨p, hp⟩
    rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_eq_iff_eq, e, hfix _ (by simp [hm])]
  · rw [comp_apply]
    exact ⟨fun e => (toPerm g).injective ((huniq _ _ i e (hm i)).trans (hg i).symm),
      fun e => e ▸ (hg i).symm ▸ hm i⟩

/-- **The base and the commutator.** -/
theorem exists_tail_commutator (h : IsMarkedPresentation x β φ T)
    (hfix : ∀ p, T p ≠ none → toPerm β p = p) :
    ∃ (hd : d ≤ n) (ψ : Fin n → ℤ) (K : BraidGroup n) (g : pureBraidGroup n),
      (∀ p : Fin n, (p : ℕ) < d → ψ p = 1 ∨ ψ p = -1) ∧ K ∈ tailBraids n d ∧
      (g : BraidGroup n) ∈ ⁅pureBraidGroup n, pureBraidGroup n⁆ ∧
      ∀ U : Finset (Fin d),
        closureClass (K * (forgetStrands (U.map (Fin.castLEEmb hd)) g : BraidGroup n)) ψ =
          x Uᶜ := by
  classical
  obtain ⟨hd, β, φ, T, h, hπd, hT⟩ := h.exists_first hfix
  set π := toPerm β with hπdef
  obtain ⟨K, hK, hKπ⟩ := exists_tailBraids_toPerm_eq π hπd
  let g : pureBraidGroup n :=
    ⟨K⁻¹ * β, MonoidHom.mem_ker.2 (by rw [map_mul, map_inv, hKπ, inv_mul_cancel])⟩
  -- a point of each cycle
  let orbit := Equiv.Perm.SameCycle.setoid π
  let rep : Fin n → Fin n := fun r => (Quotient.mk orbit r).out
  have hrep : ∀ r, π.SameCycle r (rep r) := fun r =>
    Equiv.Perm.SameCycle.symm (Quotient.exact (Quotient.out_eq (Quotient.mk orbit r)))
  have hrepπ : ∀ r, rep (π r) = rep r := fun r => congrArg Quotient.out
    (Quotient.sound (show π.SameCycle (π r) r from
      Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _)))
  have hfixc : ∀ {p r : Fin n}, (p : ℕ) < d → π.SameCycle r p → r = p := fun hp hr => by
    obtain ⟨k, hk⟩ := hr.symm
    rwa [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (hπd _ hp), eq_comm] at hk
  have hrep_mark : ∀ p : Fin n, (p : ℕ) < d → rep p = p := fun p hp =>
    hfixc hp (hrep p).symm
  have hrep_eq : ∀ {p r : Fin n}, (p : ℕ) < d → rep r = p → r = p := fun hp e =>
    hfixc hp (e ▸ hrep _)
  have hmarkT : ∀ p : Fin n, ∀ hp : (p : ℕ) < d, T p = some ⟨p, hp⟩ := fun p hp =>
    (hT p ⟨p, hp⟩).2 (Fin.ext rfl)
  -- the counts of a mark sum to zero over each cycle
  have hsum : ∀ i : Fin n, (i : ℕ) < d → ∀ c, c ≠ i →
      (∑ r, if rep r = c then crossingCount (g : BraidGroup n) id s(i, r) else 0) = 0 := by
    intro i hi c hc
    by_cases hne : ∃ r, rep r = c
    swap
    · push Not at hne
      exact Finset.sum_eq_zero fun r _ => if_neg (hne r)
    obtain ⟨r₀, rfl⟩ := hne
    let f : Fin n → ℕ := fun r => rep r
    have hf : ∀ r, f (π r) = f r := fun r => congrArg Fin.val (hrepπ r)
    have hi' : ∀ r, f r = f i → r = i := fun r e =>
      hrep_eq hi ((Fin.ext e).trans (hrep_mark i hi))
    have hc' : f r₀ ≠ f i := fun e => hc ((Fin.ext e).trans (hrep_mark i hi))
    have hsplit := h.split f hf i r₀ _ (hmarkT i hi) (fun r e => hi' r e ▸ hmarkT i hi)
      hc'.symm
    rw [show β = K * (g : BraidGroup n) by simp [g], crossingCount_mul, hKπ,
      show f ∘ ⇑π = f from funext hf,
      crossingCount_tailBraids_eq_zero hK (fun p hp e => by have := hi' p e; omega)
        (Sym2.mem_mk_left _ _), zero_add, crossingCount_labels_eq_sum g f hi'] at hsplit
    simpa [f, Fin.val_inj] using hsplit
  -- half the counts, cleared by a pure conjugation
  obtain ⟨M, hM, -⟩ := ofMul_of_eq_sum g
  have hcob : ∀ i : Fin n, ∃ y : Fin n → ℤ, (i : ℕ) < d → ∀ r : Fin n, d ≤ (r : ℕ) →
      y r - y (π r) = -M s(i, r) := fun i => by
    by_cases hi : (i : ℕ) < d
    swap
    · exact ⟨0, fun h' => absurd h' hi⟩
    suffices ha : ∀ c,
        (∑ r, if rep r = c then (if (r : ℕ) < d then 0 else -M s(i, r)) else 0) = 0 by
      obtain ⟨y, hy⟩ := exists_sub_comp_eq π rep (fun s => (hrep s).exists_nat_pow_eq) _ ha
      exact ⟨y, fun _ r hr => by rw [hy r, if_neg (by omega)]⟩
    intro c
    by_cases hc : (c : ℕ) < d
    · refine Finset.sum_eq_zero fun r _ => ?_
      split_ifs with h₁ h₂ <;> try rfl
      exact absurd (hrep_eq hc h₁ ▸ hc) h₂
    · have h2 := hsum i hi c (fun e => hc (e ▸ hi))
      simp only [hM] at h2
      have e : ∀ r, (if rep r = c then (if (r : ℕ) < d then 0 else -M s(i, r)) else 0) =
          -(if rep r = c then M s(i, r) else 0) := fun r => by
        split_ifs with h₁ h₂ <;> simp
        exact absurd ((hrep_mark r h₂).symm.trans h₁ ▸ h₂) hc
      rw [Finset.sum_congr rfl fun r _ => e r, Finset.sum_neg_distrib, neg_eq_zero]
      have h3 : (∑ r, if rep r = c then 2 * M s(i, r) else 0) =
          2 * ∑ r, if rep r = c then M s(i, r) else 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
      omega
  choose Y hY using hcob
  let G : Fin n → Fin n → ℤ := fun a b =>
    if (a : ℕ) < d ∧ d ≤ (b : ℕ) then Y a b else 0
  obtain ⟨y, hy⟩ := exists_crossingCount_eq
    (Sym2.lift ⟨fun a b => G a b + G b a, fun a b => add_comm _ _⟩)
  let z : pureBraidGroup n := ⟨K⁻¹ * (y⁻¹ : pureBraidGroup n) * K, MonoidHom.mem_ker.2 (by
    rw [map_mul, map_mul, show toPerm ((y⁻¹ : pureBraidGroup n) : BraidGroup n) = 1 from y⁻¹.2,
      mul_one, map_inv, inv_mul_cancel])⟩
  let g₁ : pureBraidGroup n := z * g * y
  have hy1 : toPerm (y : BraidGroup n) = 1 := y.2
  have h₁ : IsMarkedPresentation x (K * (g₁ : BraidGroup n)) φ T := by
    have := h.conj (y : BraidGroup n)
    rw [hy1, Equiv.Perm.coe_one, comp_id, comp_id] at this
    convert this using 1
    simp only [g₁, z, g, Subgroup.coe_mul, Subgroup.coe_inv]
    group
  -- a mark crosses nothing
  have hzero : ∀ i r : Fin n, (i : ℕ) < d → r ≠ i →
      crossingCount (g₁ : BraidGroup n) id s(i, r) = 0 := by
    intro i r hi hr
    have hπr : π r ≠ i := fun e => hr (π.injective (e.trans (hπd i hi).symm))
    rw [crossingCount_coe_mul, crossingCount_coe_mul,
      crossingCount_conj_pure K⁻¹ y⁻¹ z (by simp [z]), crossingCount_coe_inv, map_inv, hKπ,
      Sym2.map_mk, Equiv.Perm.inv_def, Equiv.symm_symm, hπd i hi,
      hy _ (by simpa using hπr.symm), hy _ (by simpa using hr.symm)]
    simp only [Sym2.lift_mk, G]
    by_cases hrd : (r : ℕ) < d
    · have hπr' : π r = r := hπd r hrd
      have h0 : crossingCount (g : BraidGroup n) id s(i, r) = 0 := by
        have hs := hsum i hi r hr
        rwa [Finset.sum_eq_single r (fun s _ hs => if_neg fun e => hs (hrep_eq hrd e)) (by simp),
          if_pos (hrep_mark r hrd)] at hs
      simp [hπr', hrd, h0, not_le.2 hrd, hi]
    · have hπd' : ¬(π r : ℕ) < d := fun h' => hrd ((π.injective (hπd _ h')) ▸ h')
      simp only [hi, not_lt.1 hrd, not_lt.1 hπd', hrd, hπd', and_self, if_true, false_and,
        if_false, add_zero, hM]
      linarith [hY i hi r (not_lt.1 hrd)]
  -- the part of the other strands goes to the base
  let D : Finset (Fin n) := Finset.univ.filter fun p => (p : ℕ) < d
  let q : pureBraidGroup n := forgetStrands D g₁
  have hq : (q : BraidGroup n) ∈ tailBraids n d :=
    forgetStrands_mem_tailBraids D (fun p hp => by simp [D, hp]) g₁
  have hcomm : ((q⁻¹ * g₁ : pureBraidGroup n) : BraidGroup n) ∈
      ⁅pureBraidGroup n, pureBraidGroup n⁆ := by
    refine inv_mul_mem_commutator fun w hw => ?_
    induction w using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa using hw
      rw [crossingCount_forgetStrands]
      split_ifs with hD
      · rcases hD with hD | hD <;> simp only [D, Finset.mem_filter] at hD
        · exact (hzero a b hD.2 hab.symm).symm
        · rw [Sym2.eq_swap]; exact (hzero b a hD.2 hab).symm
      · rfl
  refine ⟨hd, φ, K * (q : BraidGroup n), q⁻¹ * g₁,
    fun p hp => h.number_mark p _ (hmarkT p hp), mul_mem hK hq, hcomm, fun U => ?_⟩
  set V := U.map (Fin.castLEEmb hd)
  set g' := q⁻¹ * g₁
  have hprod : K * (g₁ : BraidGroup n) = K * (q : BraidGroup n) * (g' : BraidGroup n) := by
    simp [g', mul_assoc]
  have hmark : markSet T Uᶜ = fun p => decide (p ∉ V) := funext fun p => by
    by_cases hp : (p : ℕ) < d
    · rw [markSet, hmarkT p hp, Option.elim_some]
      refine decide_eq_decide.2 (Finset.mem_compl.trans (not_congr ?_))
      exact ⟨fun hU => Finset.mem_map.2 ⟨⟨p, hp⟩, hU, Fin.ext rfl⟩, fun hU => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hU
        exact hi⟩
    · have hn : T p = none := Option.eq_none_iff_forall_not_mem.2 fun i hi => hp (by
        rw [(hT p i).1 hi]; exact i.2)
      have hV : p ∉ V := fun hV => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hV
        exact hp i.2
      simp [markSet, hn, hV]
  have hsV : ∀ p, decide (toPerm (K * (q : BraidGroup n)) p ∉ V) = decide (p ∉ V) := fun p => by
    have := h₁.apply_mark p
    rw [map_mul, show toPerm (g₁ : BraidGroup n) = 1 from g₁.2, mul_one] at this
    rw [map_mul, show toPerm (q : BraidGroup n) = 1 from q.2, mul_one]
    have e := congrFun hmark
    rw [← e, ← e, markSet, markSet, this]
  rw [← keepClass_eq_closureClass (mul_mem hK hq) (forgetStrands V g') φ V fun p hp => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hp
    exact ⟨i.2, forgetStrand_forgetStrands_of_mem hp g', h.number_mark _ i ((hT _ i).2 rfl)⟩]
  rw [← h₁.class_eq Uᶜ, hmark, hprod]
  set s : Fin n → Bool := fun p => decide (p ∉ V)
  rw [keepClass, keepClass, keepBraid_mul, keepBraid_mul _ (g' : BraidGroup n) s,
    show s ∘ toPerm (K * (q : BraidGroup n)) = s from funext hsV,
    keepBraid_forgetStrands s (fun p hp => by simp [s, hp]) g']

end IsMarkedPresentation

end Canon.BraidGroup

end
