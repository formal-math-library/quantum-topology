/-
The words in five half twists that act on the orbifold group of the six pointed sphere by a
conjugation.
-/
import Canon.Lemmas.Braid.InvolutionEvenConj
import Canon.Lemmas.Braid.InvolutionProductEven
import Canon.Lemmas.Braid.SphereOrbifoldTwists
import Canon.Lemmas.GroupTheory.SphereBraidRelations
import Mathlib.Tactic.FinCases

/-!
# Words acting by a conjugation

A word in the five half twists that acts on the orbifold group of the sphere with six cone points
by a conjugation has a permutation fixing every point, so up to the relations of six points it is
a word in the first four.  If such a word, when it acts trivially, acts on the even elements of
the free product of five groups of order two by a conjugation, then it is a power of the full
twist, and the first word maps to one in every group in which five elements satisfy those
relations.

## Main results

* `SphereOrbifold.lift_eq_one_of_wordTwist`.
-/

noncomputable section

namespace SphereOrbifold

open InvolutionProduct

/-- Words in the five half twists. -/
def wordTwist : FreeGroup (Fin 5) →* MulAut (SphereOrbifold 5) :=
  FreeGroup.lift fun k => halfTwist (k.val + 1)

/-- Words in the four substitutions of neighbouring generators. -/
def fourTwist : FreeGroup (Fin 4) →* MulAut (InvolutionProduct (Fin 5)) :=
  FreeGroup.lift fun k => twistEquiv k.castSucc k.succ (Fin.castSucc_lt_succ (i := k)).ne

/-- The permutation of the six points by a word. -/
def wordPerm : FreeGroup (Fin 5) →* Equiv.Perm ℕ :=
  FreeGroup.lift fun k => Equiv.swap k.val (k.val + 1)

/-- The value on a letter. -/
@[simp] theorem wordTwist_of (k : Fin 5) :
    wordTwist (FreeGroup.of k) = halfTwist (k.val + 1) := by simp [wordTwist]

/-- The value on a letter. -/
@[simp] theorem fourTwist_of (k : Fin 4) (g : InvolutionProduct (Fin 5)) :
    fourTwist (FreeGroup.of k) g = twist k.castSucc k.succ g := by simp [fourTwist]

/-- The substitutions descend to the half twists. -/
theorem wordTwist_map_mk (v : FreeGroup (Fin 4)) (g : InvolutionProduct (Fin 5)) :
    wordTwist (FreeGroup.map Fin.castSucc v) (mk g) = mk (fourTwist v g) := by
  induction v using FreeGroup.induction_on generalizing g with
  | C1 => simp
  | of k => simp [halfTwist_mk]
  | inv_of k ih =>
    rw [map_inv, map_inv, map_inv, MulAut.inv_def, MulAut.inv_def, MulEquiv.symm_apply_eq, ih,
      MulEquiv.apply_symm_apply]
  | mul x y hx hy => simp [map_mul, hx, hy]

/-- Words in the first four half twists fix the last point. -/
theorem wordTwist_map_last (v : FreeGroup (Fin 4)) :
    wordTwist (FreeGroup.map Fin.castSucc v) (last 5) = last 5 := by
  have hb : ∀ k : Fin 4, fourTwist (FreeGroup.of k) (allProd 5) = allProd 5 := fun k => by
    rw [fourTwist_of]
    fin_cases k <;> simp [allProd_five, twist, mul_assoc]
  have hv : fourTwist v (allProd 5) = allProd 5 := by
    induction v using FreeGroup.induction_on with
    | C1 => simp
    | of k => exact hb k
    | inv_of k ih => rw [map_inv, MulAut.inv_def, MulEquiv.symm_apply_eq, hb k]
    | mul x y hx hy => simp [map_mul, hx, hy]
  exact (wordTwist_map_mk v _).trans (congrArg mk hv)

/-- A word fixes the numbers beyond five. -/
theorem wordPerm_of_le (w : FreeGroup (Fin 5)) {m : ℕ} (hm : 6 ≤ m) : wordPerm w m = m := by
  have hgen : ∀ k : Fin 5, wordPerm (FreeGroup.of k) m = m := fun k => by
    simp only [wordPerm, FreeGroup.lift_apply_of]
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of k => exact hgen k
  | inv_of k ih => rw [map_inv, Equiv.Perm.inv_eq_iff_eq, hgen k]
  | mul x y hx hy => rw [map_mul, Equiv.Perm.mul_apply, hy, hx]

/-- A word carries the six involutions to conjugates of their permuted ones. -/
theorem isConj_wordTwist_point (w : FreeGroup (Fin 5)) :
    ∀ m < 6, IsConj (wordTwist w (point m)) (point (wordPerm w m)) := by
  have hgen : ∀ (k : Fin 5) (m : ℕ), m < 6 →
      IsConj (halfTwist (k.val + 1) (point m)) (point (Equiv.swap k.val (k.val + 1) m)) := by
    intro k m hm
    refine (isConj_halfTwist_point (k.val + 1) m).trans ?_
    rw [point_congr (b := Equiv.swap k.val (k.val + 1) m) ?_]
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  have hlt : ∀ (k : Fin 5) (m : ℕ), m < 6 → Equiv.swap k.val (k.val + 1) m < 6 := fun k m hm => by
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  induction w using FreeGroup.induction_on with
  | C1 =>
    intro m _
    simp only [map_one, MulAut.one_apply, Equiv.Perm.one_apply]
    exact IsConj.refl _
  | of k => exact fun m hm => by simpa [wordPerm] using hgen k m hm
  | inv_of k ih =>
    intro m hm
    have hm' : wordPerm (FreeGroup.of k)⁻¹ m = Equiv.swap k.val (k.val + 1) m := by
      simp [wordPerm]
    have h := hgen k _ (hlt k m hm)
    rw [Equiv.swap_apply_self] at h
    rw [hm', map_inv, wordTwist_of]
    have := (MonoidHom.map_isConj ((halfTwist (k.val + 1))⁻¹ : MulAut _).toMonoidHom h).symm
    rwa [MulEquiv.coe_toMonoidHom, MulAut.inv_apply_self] at this
  | mul x y hx hy =>
    intro m hm
    have hy' : wordPerm y m < 6 := by
      by_contra h
      have := (wordPerm y).injective (wordPerm_of_le y (not_lt.1 h))
      omega
    rw [map_mul, map_mul, MulAut.mul_apply, Equiv.Perm.mul_apply]
    exact (MonoidHom.map_isConj (wordTwist x).toMonoidHom (hy m hm)).trans (hx _ hy')

/-- The inner automorphisms form a normal subgroup. -/
theorem normal_range_conj {Γ : Type*} [Group Γ] :
    (MulAut.conj : Γ →* MulAut Γ).range.Normal :=
  ⟨fun _ ⟨y, hy⟩ φ => ⟨φ y, MulEquiv.ext fun z => by simp [← hy, map_mul, MulAut.inv_def]⟩⟩

/-- The transpositions of six points satisfy the relations of six points. -/
theorem isSixPoint_swap :
    SphereBraid.IsSixPoint fun i : ℕ => (Equiv.swap (i - 1) i : Equiv.Perm ℕ) := by
  have hfix : ∀ a b m : ℕ, a ≤ 5 → b ≤ 5 → 6 ≤ m → Equiv.swap a b m = m := fun a b m ha hb hm =>
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  refine ⟨fun i j h1 h2 h3 => Equiv.ext fun m => ?_, fun i h1 h2 => ?_,
    Equiv.ext fun m => ?_, Equiv.ext fun m => ?_⟩
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    split_ifs <;> omega
  · simp only [Nat.add_sub_cancel]
    rw [Equiv.swap_mul_swap_mul_swap (by omega) (by omega), Equiv.swap_comm i (i + 1),
      Equiv.swap_comm (i - 1) i, Equiv.swap_mul_swap_mul_swap (by omega) (by omega), Equiv.swap_comm]
  · rcases Nat.lt_or_ge m 6 with hm | hm
    · interval_cases m <;> decide
    · simp [hfix, show 6 ≤ m from hm]
  · rcases Nat.lt_or_ge m 6 with hm | hm
    · interval_cases m <;> decide
    · simp [pow_succ, hfix, show 6 ≤ m from hm]

/-- The images of generators in a braid group. -/
def braidWord : FreeGroup (Fin 4) →* Braid.BraidGroup 5 :=
  FreeGroup.lift fun k => Braid.BraidGroup.σ (n := 5) k

/-- The action of a braid on five generators is the action of its word. -/
theorem involutionAction_braidWord (v : FreeGroup (Fin 4)) (g : InvolutionProduct (Fin 5)) :
    Braid.BraidGroup.involutionAction 5 (braidWord v)
        (InvolutionProduct.lift (fun i : Fin 5 => gen i.val) (fun _ => gen_mul_gen _) g) =
      InvolutionProduct.lift (fun i : Fin 5 => gen i.val) (fun _ => gen_mul_gen _)
        (fourTwist v g) := by
  set emb := InvolutionProduct.lift (fun i : Fin 5 => (gen i.val : InvolutionProduct ℕ))
    fun _ => gen_mul_gen _
  induction v using FreeGroup.induction_on generalizing g with
  | C1 => simp
  | of k =>
    refine DFunLike.congr_fun (InvolutionProduct.hom_ext
      (f := (Braid.BraidGroup.involutionAction 5 (braidWord (FreeGroup.of k))).toMonoidHom.comp emb)
      (g := emb.comp (fourTwist (FreeGroup.of k)).toMonoidHom) fun j => ?_) g
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, braidWord, FreeGroup.lift_apply_of,
      Braid.BraidGroup.involutionAction_σ, fourTwist_of]
    fin_cases k <;> fin_cases j <;> simp [emb, twist]
  | inv_of k ih =>
    rw [map_inv, map_inv, map_inv, MulAut.inv_def, MulAut.inv_def, MulEquiv.symm_apply_eq, ih,
      MulEquiv.apply_symm_apply]
  | mul x y hx hy => simp [map_mul, hx, hy]

/-- **Words acting by a conjugation are trivial for six points.** -/
theorem lift_eq_one_of_wordTwist {G : Type*} [Group G] {s : ℕ → G}
    (hs : SphereBraid.IsSixPoint s) {w : FreeGroup (Fin 5)}
    (hw : wordTwist w ∈ (MulAut.conj : SphereOrbifold 5 →* _).range)
    (htop : ∀ v : FreeGroup (Fin 4), wordTwist (FreeGroup.map Fin.castSucc v) = 1 →
      ∃ u, ∀ g, InvolutionProduct.parity g = 1 → fourTwist v g = u * g * u⁻¹) :
    FreeGroup.lift (fun k : Fin 5 => s (k.val + 1)) w = 1 := by
  set φ := FreeGroup.lift fun k : Fin 5 => s (k.val + 1)
  have hI : (MulAut.conj : SphereOrbifold 5 →* _).range.Normal := normal_range_conj
  let out : FreeGroup (Fin 5) →* MulAut (SphereOrbifold 5) ⧸ (MulAut.conj).range :=
    (QuotientGroup.mk' _).comp wordTwist
  let K : Subgroup (FreeGroup (Fin 5)) := φ.ker ⊓ wordPerm.ker ⊓ out.ker
  have hK : K.Normal := ⟨fun x ⟨⟨h₁, h₂⟩, h₃⟩ g => ⟨⟨(MonoidHom.normal_ker φ).conj_mem x h₁ g,
    (MonoidHom.normal_ker wordPerm).conj_mem x h₂ g⟩, (MonoidHom.normal_ker out).conj_mem x h₃ g⟩⟩
  -- the five letters modulo what is trivial for all three
  let e : ℕ → FreeGroup (Fin 5) := fun i => FreeGroup.of (Fin.ofNat 5 (i - 1))
  let s' : ℕ → FreeGroup (Fin 5) ⧸ K := fun i => QuotientGroup.mk (e i)
  have hφ : ∀ i, 1 ≤ i → i ≤ 5 → φ (e i) = s i := fun i h h' => by
    simp only [φ, e, FreeGroup.lift_apply_of, Fin.ofNat_eq_cast, Fin.val_natCast]
    congr 1
    omega
  have hperm : ∀ i, 1 ≤ i → i ≤ 5 → wordPerm (e i) = Equiv.swap (i - 1) i := fun i h h' => by
    simp only [wordPerm, e, FreeGroup.lift_apply_of, Fin.ofNat_eq_cast, Fin.val_natCast]
    rw [show (i - 1) % 5 = i - 1 by omega, show i - 1 + 1 = i by omega]
  have hout : ∀ i, 1 ≤ i → i ≤ 5 → out (e i) = QuotientGroup.mk (halfTwist i) := fun i h h' => by
    simp only [out, e, MonoidHom.comp_apply, QuotientGroup.mk'_apply, wordTwist_of,
      Fin.ofNat_eq_cast, Fin.val_natCast]
    congr 2
    omega
  have key : ∀ a b : FreeGroup (Fin 5), φ a = φ b → wordPerm a = wordPerm b → out a = out b →
      (QuotientGroup.mk a : FreeGroup (Fin 5) ⧸ K) = QuotientGroup.mk b := fun a b h₁ h₂ h₃ =>
    QuotientGroup.eq.2 ⟨⟨by simp [h₁], by simp [h₂]⟩, by simp [h₃]⟩
  have hsw := isSixPoint_swap
  have hs' : SphereBraid.IsSixPoint s' := by
    refine ⟨fun i j h1 h2 h3 => ?_, fun i h1 h2 => ?_, ?_, ?_⟩
    · refine key (e i * e j) (e j * e i) ?_ ?_ ?_
      · rw [map_mul, map_mul, hφ i h1 (by omega), hφ j (by omega) h3, hs.comm i j h1 h2 h3]
      · rw [map_mul, map_mul, hperm i h1 (by omega), hperm j (by omega) h3]
        exact hsw.comm i j h1 h2 h3
      · rw [map_mul, map_mul, hout i h1 (by omega), hout j (by omega) h3, ← QuotientGroup.mk_mul,
          ← QuotientGroup.mk_mul]
        have hc := commute_halfTwist i (j - i) (by omega) (by omega)
        rw [show i + (j - i) = j by omega] at hc
        rw [hc.eq]
    · refine key (e i * e (i + 1) * e i) (e (i + 1) * e i * e (i + 1)) ?_ ?_ ?_
      · simp only [map_mul]
        rw [hφ i h1 (by omega), hφ (i + 1) (by omega) (by omega), hs.braid i h1 h2]
      · simp only [map_mul]
        rw [hperm i h1 (by omega), hperm (i + 1) (by omega) (by omega)]
        exact hsw.braid i h1 h2
      · simp only [map_mul]
        rw [hout i h1 (by omega), hout (i + 1) (by omega) (by omega)]
        simp only [← QuotientGroup.mk_mul, halfTwist_braid]
    · refine key (e 5 * e 4 * e 3 * e 2 * e 1 * (e 1 * e 2 * e 3 * e 4 * e 5)) 1 ?_ ?_ ?_
      · simp only [map_mul, map_one]
        rw [hφ 1 le_rfl (by omega), hφ 2 (by omega) (by omega), hφ 3 (by omega) (by omega),
          hφ 4 (by omega) (by omega), hφ 5 (by omega) le_rfl]
        exact hs.sphere
      · simp only [map_mul, map_one]
        rw [hperm 1 le_rfl (by omega), hperm 2 (by omega) (by omega),
          hperm 3 (by omega) (by omega), hperm 4 (by omega) (by omega), hperm 5 (by omega) le_rfl]
        exact hsw.sphere
      · simp only [map_mul, map_one]
        rw [hout 1 le_rfl (by omega), hout 2 (by omega) (by omega), hout 3 (by omega) (by omega),
          hout 4 (by omega) (by omega), hout 5 (by omega) le_rfl]
        simp only [← QuotientGroup.mk_mul, descending_mul_ascending]
        exact (QuotientGroup.eq_one_iff _).2 ⟨_, rfl⟩
    · refine key ((e 1 * e 2 * e 3 * e 4 * e 5) ^ 6) 1 ?_ ?_ ?_
      · simp only [map_pow, map_mul, map_one]
        rw [hφ 1 le_rfl (by omega), hφ 2 (by omega) (by omega), hφ 3 (by omega) (by omega),
          hφ 4 (by omega) (by omega), hφ 5 (by omega) le_rfl]
        exact hs.fullTwist
      · simp only [map_pow, map_mul, map_one]
        rw [hperm 1 le_rfl (by omega), hperm 2 (by omega) (by omega),
          hperm 3 (by omega) (by omega), hperm 4 (by omega) (by omega), hperm 5 (by omega) le_rfl]
        exact hsw.fullTwist
      · simp only [map_pow, map_mul, map_one]
        rw [hout 1 le_rfl (by omega), hout 2 (by omega) (by omega), hout 3 (by omega) (by omega),
          hout 4 (by omega) (by omega), hout 5 (by omega) le_rfl]
        simp only [← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow, ascending_pow_six,
          QuotientGroup.mk_one]
  -- the word fixes the last point, so it is one in the first four letters
  obtain ⟨y, hy⟩ := hw
  have h5 : wordPerm w 5 = 5 := by
    have hlt : wordPerm w 5 < 6 := by
      by_contra h
      have := (wordPerm w).injective (wordPerm_of_le w (not_lt.1 h))
      omega
    have hc : IsConj (point 5) (point (wordPerm w 5)) :=
      ((isConj_iff.2 ⟨y, rfl⟩ : IsConj (point 5) (MulAut.conj y (point 5))).trans
        (hy ▸ isConj_wordTwist_point w 5 (by norm_num)))
    have := point_eq_of_isConj hc
    omega
  have hmem : (QuotientGroup.mk w : FreeGroup (Fin 5) ⧸ K) ∈
      Subgroup.closure (s' '' Set.Icc 1 4) := by
    refine hs'.mem_closure_four (QuotientGroup.lift K wordPerm fun x hx => hx.1.2)
      (fun i h h' => hperm i h h') ?_ h5
    have hle : (⊤ : Subgroup (FreeGroup (Fin 5))) ≤
        (Subgroup.closure (s' '' Set.Icc 1 5)).comap (QuotientGroup.mk' K) := by
      rw [← FreeGroup.closure_range_of, Subgroup.closure_le]
      rintro _ ⟨k, rfl⟩
      exact Subgroup.subset_closure ⟨k.val + 1, ⟨by omega, by omega⟩, by simp [s', e]⟩
    exact hle (Subgroup.mem_top w)
  have hle : Subgroup.closure (s' '' Set.Icc 1 4) ≤
      ((QuotientGroup.mk' K).comp (FreeGroup.map Fin.castSucc)).range := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, ⟨hi, hi'⟩, rfl⟩
    refine ⟨FreeGroup.of (⟨i - 1, by omega⟩ : Fin 4), ?_⟩
    simp only [MonoidHom.comp_apply, FreeGroup.map.of, QuotientGroup.mk'_apply, s', e]
    congr 2
    exact Fin.ext (by simp only [Fin.val_castSucc, Fin.ofNat_eq_cast, Fin.val_natCast]; omega)
  obtain ⟨v, hv⟩ := hle hmem
  obtain ⟨⟨hφv, -⟩, hσv⟩ := QuotientGroup.eq.1 hv
  have hφw : φ w = φ (FreeGroup.map Fin.castSucc v) := by
    have h : φ ((FreeGroup.map Fin.castSucc v)⁻¹ * w) = 1 := hφv
    rw [map_mul, map_inv, inv_mul_eq_one] at h
    exact h.symm
  obtain ⟨z, hz⟩ : wordTwist (FreeGroup.map Fin.castSucc v) ∈
      (MulAut.conj : SphereOrbifold 5 →* _).range := by
    have h1 : wordTwist ((FreeGroup.map Fin.castSucc v)⁻¹ * w) ∈
        (MulAut.conj : SphereOrbifold 5 →* _).range := (QuotientGroup.eq_one_iff _).1 hσv
    have := mul_mem (show wordTwist w ∈ (MulAut.conj : SphereOrbifold 5 →* _).range from ⟨y, hy⟩)
      (inv_mem h1)
    rwa [map_mul, map_inv, mul_inv_rev, inv_inv, mul_inv_cancel_left] at this
  have hzl : Commute z (last 5) := by
    have := wordTwist_map_last v
    rw [← hz, MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at this
    exact this
  -- the full twist of four makes it act trivially
  let δ : FreeGroup (Fin 4) := (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2 * FreeGroup.of 3) ^ 5
  have hδ : wordTwist (FreeGroup.map Fin.castSucc δ) = MulAut.conj (last 5) := by
    rw [← ascendingFour_pow_five]
    have h : ∀ k : Fin 4, wordTwist (FreeGroup.map Fin.castSucc (FreeGroup.of k)) =
        halfTwist (k.val + 1) := fun k => by rw [FreeGroup.map.of, wordTwist_of, Fin.val_castSucc]
    simp only [δ, map_pow, map_mul, h, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
      Nat.reduceAdd]
  have hφδ : φ (FreeGroup.map Fin.castSucc δ) = 1 := by
    simp only [δ, map_pow, map_mul, FreeGroup.map.of, φ, FreeGroup.lift_apply_of]
    exact hs.pow_five_eq_one
  obtain ⟨v', hv', hφv'⟩ : ∃ v', wordTwist (FreeGroup.map Fin.castSucc v') = 1 ∧
      φ (FreeGroup.map Fin.castSucc v') = φ w := by
    rcases eq_one_or_eq_last_of_commute (by norm_num) hzl with rfl | rfl
    · exact ⟨v, by rw [← hz, map_one], hφw.symm⟩
    · refine ⟨v * δ, ?_, by rw [map_mul, map_mul, hφδ, mul_one, hφw]⟩
      rw [map_mul, map_mul, hδ, ← hz, ← map_mul, last_mul_last, map_one]
  -- so it is a power of the full twist
  obtain ⟨u, hu⟩ := htop v' hv'
  set emb := InvolutionProduct.lift (fun i : Fin 5 => (gen i.val : InvolutionProduct ℕ))
    fun _ => gen_mul_gen _
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (Braid.BraidGroup.mem_zpowers_turn_of_conj_pairs
    (n := 5) (by norm_num) (braidWord v') (emb u) fun i hi j hj => by
      have := involutionAction_braidWord v' (gen (⟨i, hi⟩ : Fin 5) * gen ⟨j, hj⟩)
      rw [hu _ (by simp [← ofAdd_add, CharTwo.add_self_eq_zero])] at this
      simpa [emb] using this)
  let ρ : Braid.BraidGroup 5 →* G := Braid.BraidGroup.lift (fun i => s (i.val + 1))
    (fun i j h => hs.comm _ _ (by omega) (by omega) (by omega))
    (fun i j h => by
      rw [← h]
      exact hs.braid _ (by omega) (by omega))
  have hρ : ρ.comp braidWord = φ.comp (FreeGroup.map Fin.castSucc) := FreeGroup.ext_hom _ _
    fun i => by
      simp only [MonoidHom.comp_apply, braidWord, FreeGroup.lift_apply_of, FreeGroup.map.of, φ, ρ,
        Braid.BraidGroup.lift_σ, Fin.val_castSucc]
  rw [← hφv', ← MonoidHom.comp_apply, ← hρ, MonoidHom.comp_apply, ← hk, map_zpow, map_pow]
  rw [show ((List.finRange (5 - 1)).map (Braid.BraidGroup.σ (n := 5))).prod =
    braidWord (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2 * FreeGroup.of 3) by
      simp [braidWord, List.finRange_succ, mul_assoc]]
  rw [← MonoidHom.comp_apply, hρ]
  simp only [MonoidHom.comp_apply, map_mul, FreeGroup.map.of, φ, FreeGroup.lift_apply_of]
  simp [hs.pow_five_eq_one]

end SphereOrbifold
