/-
The stack charts are affine spaces and cover all chains.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Stack
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Stack charts are affine spaces

For `n ≤ N` the chains framed by the stacks of a word are the points of an affine space, every
chain is locally framed by some stacks, and any two stack charts have a common complex point.
-/

noncomputable section

namespace CautisKamnitzer

open Submodule Matrix

variable {A B : Type} [CommRing A] [CommRing B] {N n : ℕ}

theorem comp_stepVector (φ : A →+* B) (w : ℕ → Fin 2) (hn : n < N)
    (M : Matrix (Fin 2 × Fin N) (Fin n) A) (t : A) :
    φ ∘ Chain.stepVector w hn M t = Chain.stepVector w hn (M.map φ) (φ t) := by
  have hv : φ ∘ Chain.stepValues (w n) t = Chain.stepValues (w n) (φ t) := by
    funext c
    simp only [Function.comp_apply, Chain.stepValues]
    split_ifs <;> simp
  have hc : φ ∘ liftCoeff (stack w hn.le) (height w n) (Chain.stepValues (w n) t) =
      liftCoeff (stack w hn.le) (height w n) (Chain.stepValues (w n) (φ t)) := by
    rw [← hv]
    funext l
    simp only [Function.comp_apply, liftCoeff, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs <;> simp
  funext ⟨c, j⟩
  rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
  · rw [Function.comp_apply, Chain.stepVector, Chain.stepVector, lift_apply_zero _ _ _ h0,
      lift_apply_zero _ _ _ h0, ← hv]
    split_ifs <;> simp
  · have hjj : j = ⟨(j : ℕ) - 1 + 1, by omega⟩ := Fin.ext (show (j : ℕ) = (j : ℕ) - 1 + 1 by omega)
    rw [hjj, Function.comp_apply, Chain.stepVector, Chain.stepVector,
      lift_apply_succ _ c ⟨(j : ℕ) - 1, by omega⟩ (by show (j : ℕ) - 1 + 1 < N; omega),
      lift_apply_succ _ c ⟨(j : ℕ) - 1, by omega⟩ (by show (j : ℕ) - 1 + 1 < N; omega),
      RingHom.map_mulVec, hc]

namespace Chain

theorem step_map (φ : A →+* B) {w : ℕ → Fin 2} {hn : n < N} {L : Chain A N n}
    {M : Matrix (Fin 2 × Fin N) (Fin n) A}
    (hM : (L.space (Fin.last n)).IsFrameMatrix (stack w hn.le) M) (t : A) :
    (L.step (hn := hn) hM t).map φ = (L.map φ).step (hn := hn) (hM.coordMap φ) (φ t) := by
  refine ext_truncate ?_ ?_
  · rw [truncate_map, truncate_step]
    exact (truncate_step _ _ _).symm
  · refine Eq.trans ?_ (step_space_last _ _ _).symm
    change coordMap φ ((L.step (hn := hn) hM t).space (Fin.last (n + 1))) = _
    rw [step_space_last, ← comp_stepVector]
    apply le_antisymm
    · rw [coordMap, span_le]
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨l, hl, x, hx, rfl⟩ := mem_sup.1 hu
      obtain ⟨r, rfl⟩ := mem_span_singleton.1 hx
      show φ ∘ (l + r • _) ∈ _
      rw [comp_add, comp_smul]
      exact add_mem (mem_sup_left (comp_mem_coordMap hl))
        (mem_sup_right (smul_mem _ _ (mem_span_singleton_self _)))
    · exact sup_le (coordMap_mono le_sup_left) ((span_singleton_le_iff_mem _ _).2
        (comp_mem_coordMap (mem_sup_right (mem_span_singleton_self _))))

/-- A universal chain on the stack chart of the first `n` letters of a word extends to one on
the chart of `n + 1` letters, over the ring with one variable more. -/
theorem exists_universal_step (w : ℕ → Fin 2) (hn : n < N)
    {L : Chain (MvPolynomial (Fin n) ℂ) N n} (hL : L.IsFramedBy (stackFrame w hn.le))
    (huniv : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (L' : Chain A N n),
      L'.IsFramedBy (stackFrame w hn.le) →
        ∃! φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A, L.map φ.toRingHom = L') :
    ∃ L₁ : Chain (MvPolynomial (Fin (n + 1)) ℂ) N (n + 1),
      L₁.truncate = L.map (MvPolynomial.rename Fin.castSucc :
          MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ).toRingHom ∧
        L₁.IsFramedBy (stackFrame w (Nat.succ_le_of_lt hn)) ∧
        ∀ (A : Type) [CommRing A] [Algebra ℂ A] (L' : Chain A N (n + 1)),
          L'.IsFramedBy (stackFrame w (Nat.succ_le_of_lt hn)) →
            ∃! φ : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] A, L₁.map φ.toRingHom = L' := by
  let ι₀ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ :=
    MvPolynomial.rename Fin.castSucc
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 2 × Fin N) (Fin n) (MvPolynomial (Fin (n + 1)) ℂ),
      ((L.map ι₀.toRingHom).space (Fin.last n)).IsFrameMatrix
        (stack w (Nat.le_of_succ_le hn)) M :=
    (hL.map ι₀.toRingHom) (Fin.last n)
  let L₁ := (L.map ι₀.toRingHom).step (w := w) (hn := hn) hM (MvPolynomial.X (Fin.last n))
  have htr : L₁.truncate = L.map ι₀.toRingHom := truncate_step _ hM _
  have hfr : L₁.IsFramedBy (stackFrame w hn) := by
    refine (isFramedBy_stackFrame_succ w hn L₁).2 ⟨htr ▸ hL.map _, ?_⟩
    rw [step_space_last _ hM]
    exact ⟨_, isFrameMatrix_step (hn := hn) hM _⟩
  refine ⟨L₁, htr, hfr, fun A _ _ L' hL' => ?_⟩
  obtain ⟨hL't, hL'last⟩ := (isFramedBy_stackFrame_succ w hn L').1 hL'
  obtain ⟨φ₀, hφ₀, huniq⟩ := huniv A L'.truncate hL't
  obtain ⟨M', hM'⟩ : ∃ M' : Matrix (Fin 2 × Fin N) (Fin n) A,
      (L'.truncate.space (Fin.last n)).IsFrameMatrix (stack w (Nat.le_of_succ_le hn)) M' :=
    hL't (Fin.last n)
  obtain ⟨t, ht⟩ := exists_space_last_eq (w := w) (hn := hn) hM' hL'last
  -- the image of the universal step under a map extending `φ₀`
  have himage (ψ : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] A)
      (hψ : ψ.comp ι₀ = φ₀) :
      (L₁.map ψ.toRingHom).truncate = L'.truncate ∧
        (L₁.map ψ.toRingHom).space (Fin.last (n + 1)) = L'.truncate.space (Fin.last n) ⊔
          span A {stepVector w hn M' (ψ (MvPolynomial.X (Fin.last n)))} := by
    have h1 : (L.map ι₀.toRingHom).map ψ.toRingHom = L'.truncate := by
      rw [map_map, ← hφ₀, ← hψ]
      rfl
    refine ⟨by rw [truncate_map, htr, h1], ?_⟩
    have hMM : M.map ψ.toRingHom = M' := by
      have := hM.coordMap ψ.toRingHom
      rw [show coordMap ψ.toRingHom ((L.map ι₀.toRingHom).space (Fin.last n)) =
        L'.truncate.space (Fin.last n) from congrArg (fun K : Chain A N n => K.space _) h1]
        at this
      exact this.unique hM'
    have h2 : L₁.map ψ.toRingHom = ((L.map ι₀.toRingHom).map ψ.toRingHom).step (w := w)
        (hn := hn) (hM.coordMap ψ.toRingHom) (ψ.toRingHom (MvPolynomial.X (Fin.last n))) :=
      step_map ψ.toRingHom hM _
    refine (congrArg (fun K : Chain A N (n + 1) => K.space (Fin.last (n + 1))) h2).trans
      ((step_space_last _ _ _).trans ?_)
    rw [h1, hMM]
    rfl
  let φ : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] A :=
    MvPolynomial.aeval (Fin.snoc (fun i => φ₀ (MvPolynomial.X i)) t)
  have hφ : φ.comp ι₀ = φ₀ := MvPolynomial.algHom_ext fun i => by simp [φ, ι₀]
  have hφX : φ (MvPolynomial.X (Fin.last n)) = t := by simp [φ]
  refine ⟨φ, ?_, fun ψ hψ => ?_⟩
  · refine ext_truncate (himage φ hφ).1 ?_
    rw [(himage φ hφ).2, hφX, ← ht]
  · have hψ₀ : ψ.comp ι₀ = φ₀ := huniq _ <| by
      have := congrArg truncate hψ
      rw [truncate_map, htr, map_map] at this
      exact this
    have hlast := (himage ψ hψ₀).2
    rw [hψ, ht] at hlast
    have := stepVector_injective hM' hlast
    refine MvPolynomial.algHom_ext fun i => ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [hφX, this]
    · have h1 := DFunLike.congr_fun hψ₀ (MvPolynomial.X j)
      have h2 := DFunLike.congr_fun hφ (MvPolynomial.X j)
      simp [ι₀] at h1 h2
      rw [h1, h2]

/-- The stack chart of a word has a universal chain over the polynomial ring in `n` variables. -/
theorem exists_universal_stackFrame (w : ℕ → Fin 2) (hn : n ≤ N) :
    ∃ L : Chain (MvPolynomial (Fin n) ℂ) N n, L.IsFramedBy (stackFrame w hn) ∧
      ∀ (A : Type) [CommRing A] [Algebra ℂ A] (L' : Chain A N n),
        L'.IsFramedBy (stackFrame w hn) →
          ∃! φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A, L.map φ.toRingHom = L' := by
  induction n with
  | zero =>
    have hfr (i : Fin 1) : (⊥ : Submodule (MvPolynomial (Fin 0) ℂ) _).IsFrameMatrix
        (stackFrame w hn i) 0 := by
      obtain rfl := Fin.fin_one_eq_zero i
      refine ⟨Matrix.ext fun a => a.elim0, ?_⟩
      rw [Matrix.mulVecLin_zero, LinearMap.range_zero]
    let L₀ : Chain (MvPolynomial (Fin 0) ℂ) N 0 :=
      { space := fun _ => ⊥
        space_zero := rfl
        le_succ := fun i => i.elim0
        map_shift_le := fun i => i.elim0
        finite_quotient := fun i => IsFramed.finite_quotient ⟨_, hfr i⟩
        projective_quotient := fun i => IsFramed.projective_quotient ⟨_, hfr i⟩
        rankAtStalk_quotient := fun i q => by
          have := IsFramed.rankAtStalk_quotient ⟨_, hfr i⟩ q
          rwa [Fintype.card_fin, card_index] at this }
    refine ⟨L₀, fun i => ⟨_, hfr i⟩, fun A _ _ L' _ => ?_⟩
    exact ⟨MvPolynomial.aeval Fin.elim0, subsingleton_zero.elim _ _,
      fun φ _ => MvPolynomial.algHom_ext fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨L, hL, huniv⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨L₁, -, h⟩ := exists_universal_step w hn hL huniv
    exact ⟨L₁, h⟩

/-- The coordinate ring of a stack chart is a polynomial ring. -/
theorem nonempty_chartRing_equiv (w : ℕ → Fin 2) (hn : n ≤ N) :
    Nonempty (ChartRing (stackFrame w hn) ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) := by
  obtain ⟨L, hL, huniv⟩ := exists_universal_stackFrame w hn
  obtain ⟨φ, hφ⟩ := exists_map_universalChain_eq hL
  obtain ⟨ψ, hψ, -⟩ := huniv _ _ (isFramedBy_universalChain (stackFrame w hn))
  refine ⟨AlgEquiv.ofAlgHom φ ψ ?_ ?_⟩
  · obtain ⟨χ, -, hu⟩ := huniv _ L hL
    rw [hu (φ.comp ψ) ?_, hu (AlgHom.id ℂ _) (L.map_id)]
    exact ((L.map_map ψ.toRingHom φ.toRingHom).symm.trans (by rw [hψ, hφ]))
  · refine algHom_ext_of_map_universalChain ?_
    exact ((universalChain _).map_map φ.toRingHom ψ.toRingHom).symm.trans
      (by rw [hφ, hψ]; exact (map_id _).symm)

theorem stack_congr {w w' : ℕ → Fin 2} {k : ℕ} (hk : k ≤ N) (h : ∀ l < k, w l = w' l) :
    stack w hk = stack w' hk := by
  funext l
  have hh : height w l (w l) = height w' l (w' l) := by
    rw [h l l.2, height, height]
    congr 1
    exact Finset.filter_congr fun j hj => by rw [h j ((Finset.mem_range.1 hj).trans l.2)]
  exact Prod.ext (h l l.2) (Fin.ext hh)

/-- Near every prime a chain is framed by the stacks of some word. -/
theorem exists_isFramedBy_stackFrame (hn : n ≤ N) (L : Chain A N n) (q : PrimeSpectrum A) :
    ∃ g ∉ q.asIdeal, ∃ w : ℕ → Fin 2,
      (L.map (algebraMap A (Localization.Away g))).IsFramedBy (stackFrame w hn) := by
  induction n with
  | zero =>
    refine ⟨1, q.2.one_notMem, fun _ => 0, fun i => ⟨0, ?_⟩⟩
    obtain rfl := Fin.fin_one_eq_zero i
    refine ⟨Matrix.ext fun a => a.elim0, ?_⟩
    rw [Matrix.mulVecLin_zero, LinearMap.range_zero, (L.map _).space_zero]
  | succ n ih =>
    obtain ⟨g₁, hg₁, w, hw⟩ := ih (Nat.le_of_succ_le hn) L.truncate
    obtain ⟨g₂, hg₂, s, hs⟩ := L.exists_isFramedBy q
    let g := g₁ * g₂
    have hgq : g ∉ q.asIdeal := fun h => (q.2.mem_or_mem h).elim hg₁ hg₂
    let B := Localization.Away g
    let f := algebraMap A B
    let f₁ : Localization.Away g₁ →+* B := IsLocalization.Away.lift g₁ (g := f)
      (isUnit_of_dvd_unit (map_dvd f (dvd_mul_right g₁ g₂))
        (IsLocalization.Away.algebraMap_isUnit g))
    let f₂ : Localization.Away g₂ →+* B := IsLocalization.Away.lift g₂ (g := f)
      (isUnit_of_dvd_unit (map_dvd f (dvd_mul_left g₂ g₁))
        (IsLocalization.Away.algebraMap_isUnit g))
    have hwB : (L.map f).truncate.IsFramedBy (stackFrame w (Nat.le_of_succ_le hn)) := by
      have := hw.map f₁
      rw [map_map, show f₁.comp (algebraMap A _) = f from IsLocalization.Away.lift_comp _ _] at this
      exact this
    obtain ⟨K, hK⟩ : ∃ K : Matrix (Fin 2 × Fin N) (Fin (n + 1)) B,
        ((L.map f).space (Fin.last (n + 1))).IsFrameMatrix (s (Fin.last (n + 1))) K := by
      have := hs.map f₂
      rw [map_map, show f₂.comp (algebraMap A _) = f from IsLocalization.Away.lift_comp _ _] at this
      exact this (Fin.last (n + 1))
    obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 2 × Fin N) (Fin n) B,
        ((L.map f).truncate.space (Fin.last n)).IsFrameMatrix (stack w (Nat.le_of_succ_le hn)) M :=
      hwB (Fin.last n)
    -- the prime above `q`
    obtain ⟨p, hp⟩ : q ∈ Set.range (PrimeSpectrum.comap f) := by
      rw [PrimeSpectrum.localization_away_comap_range B g]
      exact hgq
    have hst : IsStack (stack w (Nat.le_of_succ_le hn)) (height w n) := isStack_stack w hn
    have hker : (L.map f).truncate.space (Fin.last n) ≤ LinearMap.ker (shift B N ^ n) :=
      fun u hu => by simpa using (L.map f).truncate.space_le_ker_shift_pow (Fin.last n) hu
    let u : Fin (n + 1) → (Fin 2 × Fin N → B) := fun b =>
      residual M (stack w (Nat.le_of_succ_le hn)) fun x => K x b
    have hu (b : Fin (n + 1)) : u b ∈ (L.map f).space (Fin.last (n + 1)) :=
      sub_mem (hK.col_mem b) ((L.map f).truncate_last_le (hM.mulVec_mem _))
    by_cases hex : ∃ (b : Fin (n + 1)) (c : Fin 2), u b (top hst c) ∉ p.asIdeal
    · obtain ⟨b, c, hbc⟩ := hex
      obtain ⟨a, k, hk⟩ := (IsLocalization.Away.surj g (u b (top hst c))).imp fun k =>
        fun ⟨a, ha⟩ => (⟨a, ha⟩ : ∃ a : A, u b (top hst c) * f g ^ k = f a)
      have hkq : k ∉ q.asIdeal := by
        intro hkq
        rw [← hp, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, ← hk] at hkq
        rcases p.2.mem_or_mem hkq with h | h
        · exact hbc h
        · refine hgq ?_
          rw [← hp]
          exact p.2.mem_of_pow_mem _ h
      let g' := g * k
      let B' := Localization.Away g'
      let e : B →+* B' := IsLocalization.Away.lift g (g := algebraMap A B')
        (isUnit_of_dvd_unit (map_dvd _ (dvd_mul_right g k))
          (IsLocalization.Away.algebraMap_isUnit g'))
      have he : e.comp f = algebraMap A B' := IsLocalization.Away.lift_comp _ _
      have hunit : IsUnit (e (u b (top hst c))) := by
        have h1 : IsUnit (algebraMap A B' k) := isUnit_of_dvd_unit (map_dvd _ (dvd_mul_left k g))
          (IsLocalization.Away.algebraMap_isUnit g')
        rw [← he, RingHom.comp_apply, ← hk, map_mul] at h1
        exact isUnit_of_mul_isUnit_left h1
      refine ⟨g', fun h => (q.2.mem_or_mem h).elim hgq hkq, fun l => if l = n then c else w l, ?_⟩
      have hw' : ∀ l < n, (fun l => if l = n then c else w l) l = w l := fun l hl => if_neg hl.ne
      rw [← he, ← map_map, isFramedBy_stackFrame_succ _ hn]
      refine ⟨fun i => ?_, ?_⟩
      · have := (hwB.map e) i
        rwa [stackFrame, ← stack_congr _ fun l hl =>
          hw' l (lt_of_lt_of_le hl (Nat.le_of_lt_succ i.2))] at this
      · have hM' := hM.coordMap e
        obtain ⟨r, hr⟩ := hunit.exists_left_inv
        let v := r • (e ∘ u b)
        have hv0 : v ∘ stack w (Nat.le_of_succ_le hn) = 0 := by
          funext l
          have := congrFun (residual_comp hM fun x => K x b) l
          simp only [Function.comp_apply, Pi.zero_apply] at this
          simp [v, u, this]
        have hv1 : v (top hst c) = 1 := by simp [v, hr]
        have hext := isFrameMatrix_extend hM' hv0 hv1
        have hle : coordMap e ((L.map f).truncate.space (Fin.last n)) ⊔ span B' {v} ≤
            ((L.map f).map e).space (Fin.last (n + 1)) :=
          sup_le (coordMap_mono (L.map f).truncate_last_le)
            ((span_singleton_le_iff_mem _ _).2 (smul_mem _ _ (comp_mem_coordMap (hu b))))
        have hstack : stack (fun l => if l = n then c else w l) hn =
            Fin.snoc (stack w (Nat.le_of_succ_le hn)) (top hst c) := by
          rw [stack_succ _ hn]
          congr 1
          · exact stack_congr _ hw'
          · refine Prod.ext (if_pos rfl) (Fin.ext ?_)
            show height (fun l => if l = n then c else w l) n (if n = n then c else w n) =
              height w n c
            rw [if_pos rfl, height, height]
            congr 1
            exact Finset.filter_congr fun j hj => by
              show (if j = n then c else w j) = c ↔ w j = c
              rw [if_neg (Finset.mem_range.1 hj).ne]
        rw [hstack]
        refine ⟨_, hext.1, le_antisymm ?_ (hext.2 ▸ hle)⟩
        -- both quotients are projective of the same rank
        rw [← hext.2]
        have := IsFramed.finite_quotient ⟨_, hext⟩
        have := IsFramed.projective_quotient ⟨_, hext⟩
        have := ((L.map f).map e).finite_quotient (Fin.last (n + 1))
        have := ((L.map f).map e).projective_quotient (Fin.last (n + 1))
        intro x hx
        have hinj := Module.injective_of_surjective_of_rankAtStalk_eq
          (Submodule.factor hle) (Submodule.factor_surjective hle) fun p' => by
            have h1 := IsFramed.rankAtStalk_quotient ⟨_, hext⟩ p'
            have h2 := ((L.map f).map e).rankAtStalk_quotient (Fin.last (n + 1)) p'
            rw [Fintype.card_fin, card_index] at h1
            simp only [Fin.val_last] at h2
            omega
        refine (Quotient.mk_eq_zero _).1 (hinj ?_)
        rw [map_zero, ← Submodule.mkQ_apply, Submodule.factor_mk, Submodule.mkQ_apply,
          Quotient.mk_eq_zero]
        exact hx
    · exfalso
      push Not at hex
      let φ : B →+* p.asIdeal.ResidueField := algebraMap B _
      have hM' := hM.coordMap φ
      have hsM : M.submatrix (stack w (Nat.le_of_succ_le hn)) id = 1 := hM.1
      have hzero (b : Fin (n + 1)) : φ ∘ u b = 0 := by
        refine eq_zero_of_shift_mem hst hM' ?_ ?_ fun c => ?_
        · rw [← shift_comp]
          exact comp_mem_coordMap ((L.map f).shift_mem_truncate (hu b))
        · funext l
          have := congrFun (residual_comp hM fun x => K x b) l
          simp only [Function.comp_apply, Pi.zero_apply] at this
          simp [u, this]
        · exact (Ideal.algebraMap_residueField_eq_zero).2 (hex b c)
      have hfac : M.map φ * (K.map φ).submatrix (stack w (Nat.le_of_succ_le hn)) id = K.map φ := by
        ext x b
        have := congrFun (hzero b) x
        simp only [u, Function.comp_apply, residual, Pi.sub_apply, Pi.zero_apply, map_sub,
          RingHom.map_mulVec, sub_eq_zero] at this
        exact this.symm
      have h1 := congrArg (fun X : Matrix _ _ _ => X.submatrix (s (Fin.last (n + 1))) id) hfac
      simp only [Matrix.submatrix_mul _ _ (s (Fin.last (n + 1))) id id Function.bijective_id,
        submatrix_id_id] at h1
      simp only [submatrix_map] at h1
      rw [hK.1, Matrix.map_one _ (map_zero φ) (map_one φ)] at h1
      have h2 := congrArg Matrix.rank h1
      rw [Matrix.rank_one, Fintype.card_fin] at h2
      have h3 := Matrix.rank_mul_le_left ((M.map φ).submatrix (s (Fin.last (n + 1))) id)
        ((K.map φ).submatrix (stack w (Nat.le_of_succ_le hn)) id)
      simp only [submatrix_map] at h3
      rw [h2] at h3
      have h4 := Matrix.rank_le_card_width ((M.map φ).submatrix (s (Fin.last (n + 1))) id)
      simp only [submatrix_map, Fintype.card_fin, Fin.val_last] at h4 h3
      omega

/-- Two stack charts have a common complex point. -/
theorem exists_isFramedBy_pair (w w' : ℕ → Fin 2) (hn : n ≤ N) :
    ∃ L : Chain ℂ N n, L.IsFramedBy (stackFrame w hn) ∧ L.IsFramedBy (stackFrame w' hn) := by
  induction n with
  | zero =>
    obtain ⟨L, -, huniv⟩ := exists_universal_stackFrame (N := N) (n := 0) w hn
    let φ : MvPolynomial (Fin 0) ℂ →+* ℂ := (MvPolynomial.aeval Fin.elim0).toRingHom
    have hfr (v : ℕ → Fin 2) : (L.map φ).IsFramedBy (stackFrame v hn) := by
      intro i
      obtain rfl := Fin.fin_one_eq_zero i
      refine ⟨0, Matrix.ext fun a => a.elim0, ?_⟩
      rw [Matrix.mulVecLin_zero, LinearMap.range_zero, (L.map φ).space_zero]
    exact ⟨L.map φ, hfr w, hfr w'⟩
  | succ n ih =>
    obtain ⟨L, hw, hw'⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 2 × Fin N) (Fin n) ℂ,
        (L.space (Fin.last n)).IsFrameMatrix (stack w (Nat.le_of_succ_le hn)) M := hw (Fin.last n)
    obtain ⟨M', hM'⟩ : ∃ M' : Matrix (Fin 2 × Fin N) (Fin n) ℂ,
        (L.space (Fin.last n)).IsFrameMatrix (stack w' (Nat.le_of_succ_le hn)) M' :=
          hw' (Fin.last n)
    let st' : IsStack (stack w' (Nat.le_of_succ_le hn)) (height w' n) := isStack_stack w' hn
    let ℓ : (Fin 2 → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj (top st' (w' n)) ∘ₗ
      (LinearMap.id - M'.mulVecLin ∘ₗ LinearMap.funLeft ℂ ℂ (stack w' (Nat.le_of_succ_le hn))) ∘ₗ
        lift M (stack w (Nat.le_of_succ_le hn)) (height w n)
    -- `ℓ` is not zero
    have hker : L.space (Fin.last n) ≤ LinearMap.ker (shift ℂ N ^ n) :=
      fun u hu => by simpa using L.space_le_ker_shift_pow (Fin.last n) hu
    let x := lift M' (stack w' (Nat.le_of_succ_le hn)) (height w' n) (stepValues (w' n) 0)
    let r := residual M (stack w (Nat.le_of_succ_le hn)) x
    have hr : r = lift M (stack w (Nat.le_of_succ_le hn)) (height w n)
        fun c => r (top (isStack_stack w hn) c) := by
      refine eq_lift_of_shift_mem (isStack_stack w hn) hM hker hn ?_ (residual_comp hM x)
      show shift ℂ N (x - M *ᵥ (x ∘ _)) ∈ _
      rw [map_sub]
      refine sub_mem (shift_lift_mem hM' hker hn _) ?_
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        rw [show x ∘ stack w (Nat.le_of_succ_le hn) = 0 from funext fun l => l.elim0, mulVec_zero,
          map_zero]
        exact zero_mem _
      · have hlast : (Fin.last n) = Fin.succ ⟨n - 1, by omega⟩ :=
          Fin.ext (show n = n - 1 + 1 by omega)
        have hv' := hM.mulVec_mem (x ∘ stack w (Nat.le_of_succ_le hn))
        rw [hlast] at hv' ⊢
        exact L.le_succ _ (L.shift_mem _ hv')
    have hℓ : ℓ (fun c => r (top (isStack_stack w hn) c)) = 1 := by
      change (residual M' (stack w' (Nat.le_of_succ_le hn))
        (lift M (stack w (Nat.le_of_succ_le hn)) (height w n) _)) (top st' (w' n)) = 1
      rw [← hr]
      have hres (l : Fin 2 × Fin N → ℂ) (hl : l ∈ L.space (Fin.last n)) :
          residual M' (stack w' (Nat.le_of_succ_le hn)) (x - l) = x := by
        have h1 := hM'.mem_iff.1 hl
        have h2 : x ∘ stack w' (Nat.le_of_succ_le hn) = 0 := lift_comp st' hM' _
        funext p
        have h3 : (x - l) ∘ stack w' (Nat.le_of_succ_le hn) =
            -(l ∘ stack w' (Nat.le_of_succ_le hn)) := by
          funext a
          have := congrFun h2 a
          simp only [Function.comp_apply, Pi.zero_apply] at this
          simp [this]
        simp [residual, h3, mulVec_neg, h1]
      rw [show r = x - M *ᵥ (x ∘ stack w (Nat.le_of_succ_le hn)) from rfl,
        hres _ (hM.mulVec_mem _), show x (top st' (w' n)) = _ from lift_top st' hM' _ _]
      simp [stepValues]
    obtain ⟨t, ht⟩ : ∃ t : ℂ, ℓ (stepValues (w n) t) ≠ 0 := by
      by_contra! hall
      have h0 := hall 0
      have h1 := hall 1
      have hsplit : ℓ (stepValues (w n) 1) =
          ℓ (stepValues (w n) 0) + ℓ (Pi.single (1 - w n) 1) := by
        rw [← map_add]
        congr 1
        funext d
        by_cases hd : d = w n
        · simp [stepValues, hd, show w n ≠ 1 - w n by omega]
        · simp [stepValues, show d = 1 - w n by omega, show 1 - w n ≠ w n by omega]
      rw [h0, h1, zero_add] at hsplit
      have hzero : ∀ α, ℓ α = 0 := by
        intro α
        have : α = α (w n) • stepValues (w n) 0 + α (1 - w n) • Pi.single (1 - w n) 1 := by
          funext d
          by_cases hd : d = w n
          · simp [stepValues, hd, show w n ≠ 1 - w n by omega]
          · simp [stepValues, show d = 1 - w n by omega, show 1 - w n ≠ w n by omega]
        rw [this, map_add, map_smul, map_smul, h0, ← hsplit, smul_zero, smul_zero, add_zero]
      exact one_ne_zero (hℓ ▸ hzero _)
    refine ⟨L.step (w := w) (hn := hn) hM t, ?_, ?_⟩
    · refine (isFramedBy_stackFrame_succ w hn _).2 ⟨?_, ?_⟩
      · rw [truncate_step]; exact hw
      · rw [step_space_last]; exact ⟨_, isFrameMatrix_step (hn := hn) hM t⟩
    · refine (isFramedBy_stackFrame_succ w' hn _).2 ⟨?_, ?_⟩
      · rw [truncate_step]; exact hw'
      · rw [step_space_last]
        let v := residual M' (stack w' (Nat.le_of_succ_le hn)) (stepVector w hn M t)
        let c : ℂ := v (top st' (w' n))
        have hc : c ≠ 0 := ht
        have hv0 : (c⁻¹ • v) ∘ stack w' (Nat.le_of_succ_le hn) = 0 := by
          funext l
          have := congrFun (residual_comp hM' (stepVector w hn M t)) l
          simp only [Function.comp_apply, Pi.zero_apply] at this
          simp [v, this]
        have hext := isFrameMatrix_extend hM' hv0 (p := top st' (w' n))
          (show (c⁻¹ • v) (top st' (w' n)) = 1 from inv_mul_cancel₀ hc)
        have heq : L.space (Fin.last n) ⊔ span ℂ {c⁻¹ • v} =
            L.space (Fin.last n) ⊔ span ℂ {stepVector w hn M t} := by
          refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;>
            rw [span_singleton_le_iff_mem]
          · exact smul_mem _ _ (sub_mem (mem_sup_right (mem_span_singleton_self _))
              (mem_sup_left (hM'.mulVec_mem _)))
          · have : stepVector w hn M t = c • (c⁻¹ • v) +
                M' *ᵥ (stepVector w hn M t ∘ stack w' (Nat.le_of_succ_le hn)) := by
              rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
              simp [v, residual]
            rw [this]
            exact add_mem (smul_mem _ _ (mem_sup_right (mem_span_singleton_self _)))
              (mem_sup_left (hM'.mulVec_mem _))
        rw [heq] at hext
        rw [show stack w' hn = Fin.snoc (stack w' (Nat.le_of_succ_le hn)) (top st' (w' n)) from
          stack_succ w' hn]
        exact ⟨_, hext⟩

end Chain

end CautisKamnitzer
