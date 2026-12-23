/-
Sliding one component of a closed intertwiner over another.
-/
import Canon.Bridge.Proofs.HenningsSmall.State
import Canon.Bridge.Proofs.HenningsSmall.DoubledIntertwiner
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidBeads.DoubledCycles
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Slides

The component `i` slides over the component `j`: the strands of `j` are doubled and one parallel
joins `i` at a crossing. For a functional with the left invariance of an integral the value does
not change when `j` has no change of framing, and the linking matrix is transformed by the
transvection of `i` and `j`.

## Main results

* `HenningsSmall.Closed.exists_slide`: the slide.
-/

noncomputable section

open scoped TensorProduct
open Matrix Function Canon.BraidBeads

namespace HenningsSmall

variable {k A H : Type*} [Field k] [Ring A] [HopfAlgebra k A] [Ring H] [HopfAlgebra k H] {q : kˣ}
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {D : CartanGrading q 𝒜} {ℓ : ℕ} [NeZero ℓ]

namespace Closed

variable {n m : ℕ} (S : Closed D n m) (j : Fin n)

/-- The strands with a second copy of those of the component `j`, numbered. -/
def parallelEquiv : Fin m ⊕ {p // S.cmp p = j} ≃
    Fin (Fintype.card (Fin m ⊕ {p // S.cmp p = j})) :=
  Fintype.equivFin _

/-- The doubling of the component `j`. -/
def parallels : Doubling m (Fin (Fintype.card (Fin m ⊕ {p // S.cmp p = j}))) where
  first p := S.parallelEquiv j (Sum.inl p)
  second p := if h : S.cmp p = j then S.parallelEquiv j (Sum.inr ⟨p, h⟩)
    else S.parallelEquiv j (Sum.inl p)
  doubled p := decide (S.cmp p = j)
  first_injective := (S.parallelEquiv j).injective.comp Sum.inl_injective
  second_injOn p hp t ht e := by
    simp only [Set.mem_ofPred_eq, decide_eq_true_eq] at hp ht
    simpa [hp, ht] using e
  first_ne_second p t ht := by
    simp only [decide_eq_true_eq] at ht
    simp [ht]

/-- The strand of a parallel. -/
def parent : Fin (Fintype.card (Fin m ⊕ {p // S.cmp p = j})) → Fin m :=
  Sum.elim id Subtype.val ∘ (S.parallelEquiv j).symm

/-- The parallels of the doubling come back to their strands. -/
theorem isParent_parent : IsParent (S.parallels j) (S.parent j) where
  first p := by simp [parallels, parent]
  second p hp := by
    simp only [parallels, decide_eq_true_eq] at hp
    simp [parallels, parent, hp]

/-- Every parallel is in the block of its strand. -/
theorem mem_block_parent (x : Fin (Fintype.card (Fin m ⊕ {p // S.cmp p = j}))) :
    x ∈ block (S.parallels j) (S.parent j x) := by
  obtain ⟨y, rfl⟩ := (S.parallelEquiv j).surjective x
  rcases y with p | ⟨p, hp⟩
  · simp only [block, parent, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, id_eq]
    split_ifs <;> simp [parallels]
  · simp [block, parent, parallels, hp]

/-- The first parallels and the second parallels follow their strands. -/
def parallelPerm : Equiv.Perm (Fin (Fintype.card (Fin m ⊕ {p // S.cmp p = j}))) :=
  (S.parallelEquiv j).permCongr
    (Equiv.sumCongr S.perm (S.perm.subtypePerm fun p => by rw [S.cmp_perm]))

/-- The components after sliding `i` over `j`. -/
def slideCmp (i : Fin n) : Fin (Fintype.card (Fin m ⊕ {p // S.cmp p = j})) → Fin n :=
  Sum.elim S.cmp (fun _ => i) ∘ (S.parallelEquiv j).symm

variable {r : CrossingReduction D H ℓ} {R : H ⊗[k] H} {v : H} {hv : Canon.IsRibbonElement R v}

omit [NeZero ℓ] in
/-- The beads of framings on undoubled strands, doubled. -/
theorem double_frameBeads (hv : Canon.IsRibbonElement R v) (e : Fin m → ℤ)
    (he : ∀ p, S.cmp p = j → e p = 0) :
    (S.parallels j).double k H (frameBeads hv e) =
      frameBeads hv (∑ p, Pi.single ((S.parallels j).first p) (e p)) := by
  suffices key : ∀ s : Finset (Fin m), (S.parallels j).double k H
      (frameBeads hv (∑ p ∈ s, Pi.single p (e p))) =
        frameBeads hv (∑ p ∈ s, Pi.single ((S.parallels j).first p) (e p)) by
    have h := key Finset.univ
    rwa [Finset.univ_sum_single] at h
  intro s
  induction s using Finset.induction with
  | empty => simp [frameBeads_zero]
  | insert p s hp ih =>
    rw [Finset.sum_insert hp, Finset.sum_insert hp, frameBeads_add, frameBeads_add, map_mul, ih,
      frameBeads_single, frameBeads_single, Doubling.double_single]
    congr 1
    by_cases h : S.cmp p = j
    · rw [he p h, frameBead_zero, map_one, map_one]
    · rw [Doubling.bead_of_not_doubled _ (by simp [parallels, h])]

/-- **The slide of `i` over `j`.** -/
theorem exists_slide (hr : IsBraidReduction r hv) {μ : H →ₗ[k] k}
    (hμ : ∀ x y, μ (x * y) = μ (y * x))
    (hl : ∀ z, Canon.leftHit μ z = μ z • HopfAlgebra.antipode k (Canon.balancedElement hv))
    (S : Closed D n m) {i j : Fin n} (hij : i ≠ j) :
    ∃ (m' : ℕ) (S' : Closed D n m'),
      S'.B = Matrix.transvection i j 1 * S.B * (Matrix.transvection i j 1)ᵀ ∧
      ∀ h : Fin n → ℤ, h j = 0 → S'.value r hv μ h = S.value r hv μ h := by
  classical
  obtain ⟨pi, hpi⟩ := S.surjective i
  obtain ⟨pj, hpj⟩ := S.surjective j
  have hne : pj ≠ pi := fun e => hij (hpi.symm.trans (e ▸ hpj))
  have hperm : S.top.Perm (pj :: pi :: (S.top.erase pj).erase pi) :=
    (List.perm_cons_erase (S.mem_top pj)).trans ((List.perm_cons_erase
      ((List.mem_erase_of_ne hne.symm).2 (S.mem_top pi))).cons pj)
  obtain ⟨T, htop, hB, -, hcmp, hval⟩ := S.exists_top_perm hr hperm
  set w := (S.top.erase pj).erase pi
  rw [← hcmp] at hpi hpj
  have htnd : (pj :: pi :: w).Nodup := htop ▸ T.nodup_top
  have htnd' : (pi :: pj :: w).Nodup := (List.Perm.swap pj pi w).nodup_iff.2 htnd
  have hw : ∀ p ∈ w, p ≠ pi ∧ p ≠ pj := fun p hp => by
    obtain ⟨h₁, h₂⟩ := List.nodup_cons.1 htnd
    exact ⟨ne_of_mem_of_not_mem hp (List.nodup_cons.1 h₂).1,
      ne_of_mem_of_not_mem (List.mem_cons_of_mem _ hp) h₁⟩
  set d := T.parallels j
  set par := T.parent j
  have hpar := T.isParent_parent j
  have hblk := T.mem_block_parent j
  have hdj : d.doubled pj = true := by simp [d, parallels, hpj]
  have hdi : ¬d.doubled pi = true := by simp [d, parallels, hpi, hij]
  set τ₀ := T.parallelPerm j
  set τ := (Equiv.swap (d.second pj) (d.first pi)) * τ₀
  have hτ₀₁ : ∀ p, τ₀ (d.first p) = d.first (T.perm p) := fun p => by
    simp [τ₀, parallelPerm, d, parallels]
  have hτ₀₂ : ∀ p, d.doubled p = true → τ₀ (d.second p) = d.second (T.perm p) := fun p hp => by
    simp only [d, parallels, decide_eq_true_eq] at hp
    simp [τ₀, parallelPerm, d, parallels, hp, T.cmp_perm]
  have hτ₁ : ∀ p, τ (d.first p) = Equiv.swap (d.second pj) (d.first pi) (d.first (T.perm p)) :=
    fun p => by rw [Equiv.Perm.mul_apply, hτ₀₁]
  have hτ₂ : ∀ p, d.doubled p = true →
      τ (d.second p) = Equiv.swap (d.second pj) (d.first pi) (d.second (T.perm p)) :=
    fun p hp => by rw [Equiv.Perm.mul_apply, hτ₀₂ p hp]
  -- the components
  set cmp' := T.slideCmp j i
  have hc₁ : ∀ p, cmp' (d.first p) = T.cmp p := fun p => by simp [cmp', slideCmp, d, parallels]
  have hc₂ : ∀ p, d.doubled p = true → cmp' (d.second p) = i := fun p hp => by
    simp only [d, parallels, decide_eq_true_eq] at hp
    simp [cmp', slideCmp, d, parallels, hp]
  have hstep : ∀ x, cmp' (τ x) = cmp' x := fun x => by
    have h₀ : cmp' (τ₀ x) = cmp' x := by
      obtain ⟨y, rfl⟩ := (T.parallelEquiv j).surjective x
      rcases y with p | p <;> simp [cmp', slideCmp, τ₀, parallelPerm, T.cmp_perm]
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    split_ifs with h₁ h₂
    · rw [hc₁, hpi, ← h₀, h₁, hc₂ pj hdj]
    · rw [hc₂ pj hdj, ← h₀, h₂, hc₁, hpi]
    · exact h₀
  have hconst : ∀ x y, τ.SameCycle x y → cmp' x = cmp' y := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := hxy.exists_nat_pow_eq
    clear hxy
    induction a with
    | zero => rfl
    | succ a ih => rw [pow_succ', Equiv.Perm.mul_apply, hstep, ← ih]
  have hfix₁ : ∀ p, T.perm p ≠ pi → τ (d.first p) = d.first (T.perm p) := fun p hp => by
    rw [hτ₁, Equiv.swap_apply_of_ne_of_ne (d.first_ne_second _ _ hdj) (d.first_injective.ne hp)]
  have hfix₂ : ∀ p, d.doubled p = true → T.perm p ≠ pj → τ (d.second p) = d.second (T.perm p) := by
    intro p hp hpne
    have hσ : d.doubled (T.perm p) = true := by simpa [d, parallels, T.cmp_perm] using hp
    rw [hτ₂ p hp, Equiv.swap_apply_of_ne_of_ne (fun e => hpne (d.second_injOn hσ hdj e))
      (d.first_ne_second _ _ hσ).symm]
  have hfirst : ∀ p t, T.perm.SameCycle p t → T.cmp p ≠ i ∨ p = pi →
      τ.SameCycle (d.first p) (d.first t) := by
    intro p t hpt hp
    obtain ⟨a, rfl⟩ := hpt.exists_nat_pow_eq
    clear hpt
    induction a with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ a ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      by_cases hnext : T.perm ((T.perm ^ a) p) = pi
      · rcases hp with hp | rfl
        · refine absurd ?_ hp
          rw [← hpi, ← hnext, T.cmp_perm]
          exact (T.cmp_eq_iff _ _).2 ⟨(a : ℤ), rfl⟩
        · rw [hnext]
      · exact ih.trans ⟨1, by rw [zpow_one, hfix₁ _ hnext]⟩
  have hsecond : ∀ p, T.cmp p = j → τ.SameCycle (d.second pj) (d.second p) := by
    intro p hp
    obtain ⟨a, rfl⟩ := ((T.cmp_eq_iff pj p).1 (hpj.trans hp.symm)).exists_nat_pow_eq
    clear hp
    induction a with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ a ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      have hd' : d.doubled ((T.perm ^ a) pj) = true := by
        simp only [d, parallels, decide_eq_true_eq]
        exact ((T.cmp_eq_iff _ _).2 ⟨(a : ℤ), rfl⟩).symm.trans hpj
      by_cases hnext : T.perm ((T.perm ^ a) pj) = pj
      · rw [hnext]
      · exact ih.trans ⟨1, by rw [zpow_one, hfix₂ _ hd' hnext]⟩
  have hjoin : ∀ x, cmp' x = i → τ.SameCycle (d.first pi) x := by
    have hcross : τ.SameCycle (d.first pi) (d.second pj) := by
      set p := T.perm.symm pi
      have hσ : T.perm p = pi := Equiv.apply_symm_apply _ _
      refine (hfirst pi p ((T.cmp_eq_iff _ _).1 ?_) (Or.inr rfl)).trans
        ⟨1, by rw [zpow_one, hτ₁, hσ, Equiv.swap_apply_right]⟩
      rw [← hσ, T.cmp_perm]
    intro x hx
    obtain ⟨y, rfl⟩ := (T.parallelEquiv j).surjective x
    rcases y with p | ⟨p, hp⟩
    · exact hfirst pi p ((T.cmp_eq_iff _ _).1
        (hpi.trans (by simpa [cmp', slideCmp] using hx.symm))) (Or.inr rfl)
    · refine hcross.trans ?_
      rw [show T.parallelEquiv j (Sum.inr ⟨p, hp⟩) = d.second p by simp [d, parallels, hp]]
      exact hsecond p hp
  have hiff : ∀ x y, cmp' x = cmp' y ↔ τ.SameCycle x y := by
    refine fun x y => ⟨fun e => ?_, hconst x y⟩
    by_cases hxi : cmp' x = i
    · exact (hjoin x hxi).symm.trans (hjoin y (e ▸ hxi))
    · obtain ⟨y', rfl⟩ := (T.parallelEquiv j).surjective y
      obtain ⟨x', rfl⟩ := (T.parallelEquiv j).surjective x
      rcases x' with p | p <;> rcases y' with t | t <;>
        simp only [cmp', slideCmp, Function.comp_apply, Equiv.symm_apply_apply,
          Sum.elim_inl, Sum.elim_inr]
          at e hxi
      · exact hfirst p t ((T.cmp_eq_iff _ _).1 e) (Or.inl hxi)
      · exact absurd e hxi
      · exact absurd trivial hxi
      · exact absurd trivial hxi
  -- the intertwiner
  let f : Intertwiner D (pi :: pj :: w) T.top :=
    (r.letterIn false (u := []) (w := w) rfl htop htnd').comp
      (r.kinkIn true htnd' List.mem_cons_self)
  let W₀ := T.W.comp f
  have hblocks : blocks d (pi :: pj :: w) =
      d.first pi :: d.first pj :: d.second pj :: blocks d w := by
    simp [blocks, block, hdi, hdj]
  have hnd : (d.first pj :: d.first pi :: d.second pj :: blocks d w).Nodup :=
    (List.Perm.swap _ _ _).nodup_iff.2 (hblocks ▸ nodup_blocks hpar htnd')
  let W' : Intertwiner D (d.first pj :: d.first pi :: d.second pj :: blocks d w)
      (blocks d T.bot) :=
    (W₀.double r hpar hblk).comp (r.letterIn true (u := []) rfl (by rw [hblocks]; rfl) hnd)
  have hmap : (blocks d T.bot).map τ = d.first pj :: d.first pi :: d.second pj :: blocks d w := by
    have e₁ : (blocks d T.bot).map τ =
        (blocks d T.top).map (Equiv.swap (d.second pj) (d.first pi)) := by
      rw [← T.map_bot]
      simp only [blocks, List.map_flatMap, List.flatMap_map]
      refine List.flatMap_congr fun p _ => ?_
      have hd' : d.doubled (T.perm p) = d.doubled p := by simp [d, parallels, T.cmp_perm]
      by_cases hp : d.doubled p = true
      · simp [block, hp, hd', hτ₁, hτ₂ p hp]
      · simp [block, hp, hd', hτ₁]
    have e₂ : (blocks d w).map (Equiv.swap (d.second pj) (d.first pi)) = blocks d w := by
      refine (List.map_congr_left fun x hx => ?_).trans (List.map_id _)
      obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
      have hx' := hpar.eq_of_mem hx
      exact Equiv.swap_apply_of_ne_of_ne
        (fun e => (hw p hp).2 (hx'.symm.trans (e ▸ hpar.second pj hdj)))
        (fun e => (hw p hp).1 (hx'.symm.trans (e ▸ hpar.first pi)))
    rw [e₁, htop, blocks, List.flatMap_cons, List.flatMap_cons, List.map_append, List.map_append,
      ← blocks, e₂]
    simp [block, hdi, hdj, Equiv.swap_apply_of_ne_of_ne (d.first_ne_second pj pj hdj)
      (d.first_injective.ne hne)]
  set T' := Matrix.transvection i j (1 : ℤ)
  let u : Fin n → Fin m → ℤ := fun c =>
    fibreInd T.cmp c + (if c = i then (1 : ℤ) else 0) • fibreInd T.cmp j
  have hpush : ∀ (c : Fin n) (g : Fin m → ℤ),
      fibreInd cmp' c ⬝ᵥ (fun x => g (par x)) = u c ⬝ᵥ g := by
    intro c g
    simp only [dotProduct, ← (T.parallelEquiv j).sum_comp, Fintype.sum_sum_type, cmp', par,
      slideCmp, parent, fibreInd, Function.comp_apply, Equiv.symm_apply_apply,
      Sum.elim_inl, Sum.elim_inr,
      id_eq, u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    congr 1
    refine Eq.trans ?_ ((Finset.sum_filter (fun p => T.cmp p = j)
      fun p => (if i = c then (1 : ℤ) else 0) * g p).trans
        (Finset.sum_congr rfl fun p _ => by split_ifs <;> grind))
    rw [Finset.sum_subtype (Finset.univ.filter fun p => T.cmp p = j) (p := fun p => T.cmp p = j)
      (F := inferInstance) (by simp)]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  have hu : ∀ c, u c = ∑ e, T' c e • fibreInd T.cmp e := fun c => by
    simp only [u, T', Matrix.transvection, Matrix.add_apply, add_smul, Finset.sum_add_distrib,
      Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    congr 1
    rcases eq_or_ne c i with rfl | hc
    · simp [Matrix.single_apply]
    · simp [hc, Ne.symm hc]
  have htwo : ∀ c e, fibreInd cmp' c ⬝ᵥ W'.X *ᵥ fibreInd cmp' e = 2 * (T' * T.B * T'ᵀ) c e := by
    intro c e
    have hX0 : fibreInd cmp' c ⬝ᵥ pullMatrix par W₀.X *ᵥ fibreInd cmp' e =
        u c ⬝ᵥ W₀.X *ᵥ u e := by
      rw [show pullMatrix par W₀.X *ᵥ fibreInd cmp' e = fun x => (W₀.X *ᵥ u e) (par x) from
        funext fun x => by
          simp only [mulVec]
          rw [show pullMatrix par W₀.X x = fun y => W₀.X (par x) (par y) from rfl,
            dotProduct_comm, hpush, dotProduct_comm], hpush]
    have hui : ∀ c, u c pi = if c = i then 1 else 0 := fun c => by
      simp [u, fibreInd, hpi, hij, eq_comm, ite_apply]
    have huj : ∀ c, u c pj = (if c = j then 1 else 0) + if c = i then 1 else 0 := fun c => by
      simp [u, fibreInd, hpj, eq_comm, ite_apply]
    have hq : ∀ p t (s : ℤ), u c ⬝ᵥ crossMatrix p t s *ᵥ u e =
        s * (u c p * u e t + u c t * u e p) := fun p t s => by
      simp only [crossMatrix, add_mulVec, dotProduct_add, Matrix.single_mulVec]
      rw [show Function.update (0 : Fin m → ℤ) p (s * u e t) = Pi.single p _ from rfl,
        show Function.update (0 : Fin m → ℤ) t (s * u e p) = Pi.single t _ from rfl,
        dotProduct_single, dotProduct_single]
      ring
    have hk : u c ⬝ᵥ Matrix.single pi pi (2 * sgn true) *ᵥ u e = 2 * (u c pi * u e pi) := by
      rw [Matrix.single_mulVec,
        show Function.update (0 : Fin m → ℤ) pi (2 * sgn true * u e pi) = Pi.single pi _ from rfl,
        dotProduct_single]
      simp [sgn]
      ring
    have hXuu : u c ⬝ᵥ T.W.X *ᵥ u e = 2 * (T' * T.B * T'ᵀ) c e := by
      rw [hu, hu]
      simp only [mulVec_sum, mulVec_smul, dotProduct_sum, sum_dotProduct, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, T.two_mul_B, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    have hX' : W'.X = pullMatrix par W₀.X + crossMatrix (d.first pj) (d.first pi) (sgn true) :=
      rfl
    rw [hX', add_mulVec, dotProduct_add, hX0, fibreInd_crossMatrix]
    simp only [W₀, f, Intertwiner.comp_X, CrossingReduction.letterIn, CrossingReduction.kinkIn,
      add_mulVec, dotProduct_add, hq, hk, hXuu, hui, huj]
    simp only [fibreInd, hc₁, hpi, hpj, eq_comm (a := i), eq_comm (a := j), sgn, if_true,
      Bool.false_eq_true, if_false]
    ring
  let S' : Closed D n (Fintype.card (Fin m ⊕ {p // T.cmp p = j})) :=
    { top := d.first pj :: d.first pi :: d.second pj :: blocks d w
      bot := blocks d T.bot
      nodup_top := hnd
      mem_top := fun x => by
        refine ((List.Perm.swap _ _ _).mem_iff).2 ?_
        rw [← hblocks]
        exact List.mem_flatMap.2 ⟨par x,
          ((List.Perm.swap pj pi w).mem_iff).2 (htop ▸ T.mem_top (par x)), hblk x⟩
      W := W'
      perm := τ
      map_bot := hmap
      cmp := cmp'
      surjective := fun c => by
        obtain ⟨p, hp⟩ := T.surjective c
        exact ⟨d.first p, (hc₁ p).trans hp⟩
      cmp_eq_iff := hiff
      B := T' * T.B * T'ᵀ
      isSymm := Matrix.IsSymm.ext fun a b => congrFun (congrFun (show
        (T' * T.B * T'ᵀ)ᵀ = T' * T.B * T'ᵀ by
          simp [Matrix.transpose_mul, T.isSymm.eq, mul_assoc]) a) b
      two_mul_B := htwo }
  refine ⟨_, S', congrArg (fun B => T' * B * T'ᵀ) hB, fun h hj => ?_⟩
  have hwt : ∀ p, T.cmp p = j → T.weights h p = 0 := fun p hp => by simp [weights, hp, hj]
  have hS : S.value r hv μ h = T.valueAt r hv μ (T.weights h) := by
    rw [value, ← hval μ hμ]
    exact T.valueAt_congr r hv μ fun c => by rw [T.fibreInd_weights, hcmp, S.fibreInd_weights]
  rw [hS, value, S'.valueAt_congr r hv μ
    (e' := ∑ p, Pi.single (d.first p) (T.weights h p)) fun c => ?_]
  · have hdS : d.IsSurjective := fun x => by
      have hx : x ∈ block d (par x) := hblk x
      by_cases hp : d.doubled (par x) = true
      · exact ⟨par x, by simpa [block, hp] using hx⟩
      · exact ⟨par x, Or.inl (by simpa [block, hp] using hx)⟩
    have hG := (Canon.isPivotalElement_balancedElement hv).isGroupLikeElem
    show cycleTrace μ τ (closingBeads hv _ * frameBeads hv _ * W'.ev r.toCartanReduction) = _
    rw [← T.double_frameBeads j hv (T.weights h) hwt]
    have hclose : d.double k H (closingBeads hv (Fin m)) =
        closingBeads hv (Fin (Fintype.card (Fin m ⊕ {p // T.cmp p = j}))) :=
      d.double_tprod_const hG.antipode hdS
    simp only [W', Intertwiner.ev_comp, r.ev_double hpar hblk, r.ev_letterIn]
    rw [← hclose, ← mul_assoc, ← map_mul, ← map_mul, hr.crossing_eq true (d.first_injective.ne hne),
      letterBeads, if_pos rfl, show Canon.BeadCalculus.crossingElement hv true = R from rfl,
      d.cycleTrace_double_slide_left hv hμ hl (fun hs => hij (hpi.symm.trans
        (((T.cmp_eq_iff _ _).2 hs).symm.trans hpj)))
        (fun p => by
          simp only [d, parallels, decide_eq_true_eq]
          rw [← T.cmp_eq_iff, hpj, eq_comm]) hdS hτ₁ hτ₂, valueAt]
    simp only [W₀, f, Intertwiner.ev_comp, r.ev_letterIn, r.ev_kinkIn, hr.curl_eq]
    rw [hr.crossing_eq false hne.symm, letterBeads, if_neg Bool.false_ne_true]
    have hcv : Canon.BraidBeads.single k pi (curlBead hv true) * 
        Canon.BraidBeads.single k pi v = 1 := by
      rw [← map_mul, show curlBead hv true * v = 1 from by
        rw [curlBead, if_pos rfl]; exact hv.isUnit.val_inv_mul, map_one]
    have hLL : legs k pj pi (Canon.BeadCalculus.crossingElement hv false) * legs k pj pi R = 1 := by
      rw [← legs_mul hne, show Canon.BeadCalculus.crossingElement hv false * R = 1 from
        hv.isUniversalRMatrix.isUnit.val_inv_mul, legs_one]
    refine congrArg _ ?_
    simp only [bead, Canon.BraidBeads.single, mul_assoc] at hcv hLL ⊢
    rw [← mul_assoc (Canon.BraidBeads.single k pi (curlBead hv true)), hcv, one_mul, hLL, mul_one]
  · rw [S'.fibreInd_weights, dotProduct_sum]
    simp only [dotProduct_single, fibreInd, hc₁, S']
    rw [← T.fibreInd_weights h c, dotProduct]
    rfl

end Closed

end HenningsSmall
