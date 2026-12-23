import Canon.AlgebraicTopology.Spectrum.Global.PowerFunctor

open CategoryTheory OnePoint Filter Topology
open scoped Matrix Wreath

universe u

local notation "𝕊" n:max => OnePoint (Fin n → ℝ)

namespace OrthogonalSpectrum

/-- The reduced `A`-linearization of the spheres, `n ↦ A[Sⁿ]`, for an abelian monoid `A`: `O(n)`
acts through `Sⁿ`, `σ(Σ aᵢ xᵢ, v) = Σ aᵢ (xᵢ ∧ v)`, the basepoint is `0`.
See more: Schwede, Global homotopy theory, Construction 5.3.8.
See more: Schwede, Global homotopy theory, Example 5.3.10.
Catalogue: ht-con-eilenberg-mac-lane-spectrum. -/
noncomputable def reducedLinearization (A : Type u) [AddCommMonoid A] : OrthogonalSpectrum.{u} :=
  have hball : ∀ {k : ℕ} {t : Set (Fin k → ℝ)}, IsCompact t →
      ∃ r, ∀ w ∈ t, ‖w‖ ≤ r :=
    fun ht => by
    obtain ⟨r, hr⟩ := ht.isBounded.subset_closedBall 0
    exact ⟨r, fun w hw => by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hr hw⟩
  have celim : ∀ {P X Z : Type} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Z]
      [T2Space X] (g : P → X → OnePoint Z), (Continuous fun q : P × X => g q.1 q.2) →
      (∀ p₀ (t : Set Z), IsClosed t → IsCompact t → ∃ U ∈ 𝓝 p₀, ∃ L : Set X,
        IsCompact L ∧
        ∀ p ∈ U, ∀ x, g p x ∈ ((↑) '' t : Set (OnePoint Z)) → x ∈ L) →
      Continuous fun q : P × OnePoint X => q.2.elim ∞ (g q.1) := by
    intro P X Z _ _ _ _ g hg hp
    refine continuous_iff_continuousAt.2 fun ⟨p₀, x₀⟩ => ?_
    induction x₀ using OnePoint.rec with
    | infty =>
      refine (hasBasis_nhds_infty.tendsto_right_iff).2 fun t ⟨htc, htk⟩ => ?_
      obtain ⟨U, hU, L, hL, hUL⟩ := hp p₀ t htc htk
      have hN : ((↑) '' Lᶜ ∪ {∞} : Set (OnePoint X)) ∈ 𝓝 ∞ :=
        hasBasis_nhds_infty.mem_of_mem ⟨hL.isClosed, hL⟩
      filter_upwards [prod_mem_nhds hU hN] with ⟨p, x⟩ ⟨hp', hx⟩
      induction x using OnePoint.rec with
      | infty => exact Or.inr rfl
      | coe x =>
        rw [← compl_image_coe]
        intro hxt
        obtain ⟨y, hy, hyx⟩ := hx.resolve_right
          (by simp only [Set.mem_singleton_iff, coe_ne_infty, not_false_eq_true])
        rw [coe_injective hyx] at hy
        exact hy (hUL p hp' x hxt)
    | coe x₀ =>
      exact ((IsOpenEmbedding.id.prodMap isOpenEmbedding_coe).continuousAt_iff
        (x := (p₀, x₀))).1 hg.continuousAt
  have hsm : ∀ n m k (h : n + m = k), Continuous fun p : 𝕊 m × 𝕊 n => p.1.elim ∞ fun b =>
      p.2.elim ∞ fun a => ((Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ) : 𝕊 k) := by
    intro n m k h
    have hna : ∀ (a : Fin n → ℝ) (b : Fin m → ℝ),
        ‖a‖ ≤ ‖(Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ)‖ ∧
          ‖b‖ ≤ ‖(Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ)‖ := fun a b => by
      subst h
      constructor <;> refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
      · simpa only [Real.norm_eq_abs, Fin.cast_refl, CompTriple.comp_eq, Fin.append_left] using
          norm_le_pi_norm (Fin.append a b) (Fin.castAdd m i)
      · simpa only [Real.norm_eq_abs, Fin.cast_refl, CompTriple.comp_eq, Fin.append_right] using
          norm_le_pi_norm (Fin.append a b) (Fin.natAdd n i)
    have hcat : Continuous fun q : (Fin m → ℝ) × (Fin n → ℝ) =>
        (Fin.append q.2 q.1 ∘ Fin.cast h.symm : Fin k → ℝ) := by
      subst h
      refine continuous_pi fun i => Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [Function.comp_apply, Fin.cast_eq_self, Fin.append_left]; fun_prop
      · simp only [Function.comp_apply, Fin.cast_eq_self, Fin.append_right]; fun_prop
    refine (celim (fun (x : 𝕊 n) (b : Fin m → ℝ) => x.elim ∞ fun a =>
      ((Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ) : 𝕊 k))
      ((celim (fun (b : Fin m → ℝ)
        (a : Fin n → ℝ) => ((Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ) : 𝕊 k))
        (continuous_coe.comp hcat) fun b₀ t _ ht => ?_).comp continuous_swap)
        fun x₀ t _ ht => ?_).comp continuous_swap
    · obtain ⟨r, hr⟩ := hball ht
      refine ⟨_, univ_mem, Metric.closedBall 0 r, isCompact_closedBall _ _, fun b _ a hat => ?_⟩
      obtain ⟨w, hw, hwe⟩ := hat
      rw [coe_injective.eq_iff] at hwe
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        (hna a b).1.trans (hr _ (hwe ▸ hw))
    · obtain ⟨r, hr⟩ := hball ht
      refine ⟨_, univ_mem, Metric.closedBall 0 r, isCompact_closedBall _ _, fun x _ b hbt => ?_⟩
      induction x using OnePoint.rec with
      | infty => simp only [elim_infty, Set.mem_image, coe_ne_infty, and_false, exists_const] at hbt
      | coe a =>
        obtain ⟨w, hw, hwe⟩ := hbt
        rw [elim_some, coe_injective.eq_iff] at hwe
        simpa only [Metric.mem_closedBall, dist_zero_right] using
          (hna a b).2.trans (hr _ (hwe ▸ hw))
  have hact : ∀ n, Continuous fun p : Matrix.orthogonalGroup (Fin n) ℝ × 𝕊 n =>
      OnePoint.map (p.1 : Matrix (Fin n) (Fin n) ℝ).mulVec p.2 := by
    intro n
    have hle : ∀ (B : Matrix.orthogonalGroup (Fin n) ℝ) (a : Fin n → ℝ),
        ‖a‖ ≤ n * ‖(B : Matrix (Fin n) (Fin n) ℝ) *ᵥ a‖ := fun B a => by
      have h1 : (B : Matrix (Fin n) (Fin n) ℝ)ᵀ * B = 1 := by
        simpa only [Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.mem_unitaryGroup_iff').1 B.2
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      have ha :
          a = (B : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ
            ((B : Matrix (Fin n) (Fin n) ℝ) *ᵥ a) := by
        rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
      rw [show a i = ∑ j, (B : Matrix (Fin n) (Fin n) ℝ)ᵀ i j * (B *ᵥ a) j from
        congrFun ha i]
      calc ‖∑ j, (B : Matrix (Fin n) (Fin n) ℝ)ᵀ i j * (B *ᵥ a) j‖
          ≤ ∑ j, ‖(B : Matrix (Fin n) (Fin n) ℝ)ᵀ i j * (B *ᵥ a) j‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin n, ‖(B : Matrix (Fin n) (Fin n) ℝ) *ᵥ a‖ :=
          Finset.sum_le_sum fun j _ => by
            rw [norm_mul]
            exact (mul_le_of_le_one_left (norm_nonneg _)
              (entry_norm_bound_of_unitary B.2 j i)).trans (norm_le_pi_norm _ j)
        _ = n * ‖(B : Matrix (Fin n) (Fin n) ℝ) *ᵥ a‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have e : (fun p : Matrix.orthogonalGroup (Fin n) ℝ × 𝕊 n =>
        OnePoint.map (p.1 : Matrix (Fin n) (Fin n) ℝ).mulVec p.2) = fun p => p.2.elim ∞ fun a =>
          (((p.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ a : Fin n → ℝ) : 𝕊 n) := by
      funext ⟨B, x⟩; induction x using OnePoint.rec <;> rfl
    rw [e]
    refine celim (fun (B : Matrix.orthogonalGroup (Fin n) ℝ) (a : Fin n → ℝ) =>
      (((B : Matrix (Fin n) (Fin n) ℝ) *ᵥ a : Fin n → ℝ) : 𝕊 n))
      (continuous_coe.comp ((continuous_subtype_val.comp continuous_fst).matrix_mulVec
      continuous_snd)) fun B₀ t _ ht => ?_
    obtain ⟨r, hr⟩ := hball ht
    refine ⟨_, univ_mem, Metric.closedBall 0 (n * r), isCompact_closedBall _ _,
      fun B _ a hat => ?_⟩
    obtain ⟨w, hw, hwe⟩ := hat
    rw [coe_injective.eq_iff] at hwe
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact (hle B a).trans (mul_le_mul_of_nonneg_left (hwe ▸ hr _ hw) (by positivity))
  have hblock : ∀ {n m k : ℕ} (h : n + m = k) (B : Matrix (Fin n) (Fin n) ℝ)
      (C : Matrix (Fin m) (Fin m) ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ),
      Matrix.reindex (finSumFinEquiv.trans (finCongr h)) (finSumFinEquiv.trans (finCongr h))
        (Matrix.fromBlocks B 0 0 C) *ᵥ (Fin.append a b ∘ Fin.cast h.symm) =
        Fin.append (B *ᵥ a) (C *ᵥ b) ∘ Fin.cast h.symm := by
    intro n m k h B C a b
    have hs : ∀ {p q : ℕ} (x : Fin p → ℝ) (y : Fin q → ℝ),
        Sum.elim x y ∘ finSumFinEquiv.symm = Fin.append x y := fun x y => by
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        simp only [Function.comp_apply, finSumFinEquiv_symm_apply_castAdd,
          finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr, Fin.append_left,
          Fin.append_right]
    subst h
    rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, ← hs, ← hs]
    funext i
    simp only [Matrix.fromBlocks_mulVec, Function.comp_def, Equiv.trans_apply,
      Equiv.symm_trans_apply, finCongr_symm, finCongr_apply, Fin.cast_eq_self,
      Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, add_zero, zero_add]
  have hO : ∀ n, CompactSpace (Matrix.orthogonalGroup (Fin n) ℝ) := fun n =>
    isCompact_iff_compactSpace.mp <| IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ =>
      isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℝ) 1)
      ((isClosed_eq (continuous_star.matrix_mul continuous_id) continuous_const).inter
        (isClosed_eq (continuous_id.matrix_mul continuous_star) continuous_const))
      fun U hU i _ j _ => mem_closedBall_zero_iff.mpr (entry_norm_bound_of_unitary hU i j)
  letI τ : ∀ n : ℕ, TopologicalSpace {f : 𝕊 n →₀ A // f ∞ = 0} := fun n =>
    ⨆ (j : ℕ) (a : Fin j → A), TopologicalSpace.coinduced (fun x : Fin j → 𝕊 n =>
      (⟨(∑ i, Finsupp.single (x i) (a i)).erase ∞, Finsupp.erase_same⟩ :
        {f : 𝕊 n →₀ A // f ∞ = 0})) inferInstance
  have herase : ∀ {n k : ℕ} (g : 𝕊 n → 𝕊 k) (F : 𝕊 n →₀ A), g ∞ = ∞ →
      ((F.erase ∞).mapDomain g).erase ∞ = (F.mapDomain g).erase ∞ := fun g F hg => by
    conv_rhs => rw [← Finsupp.single_add_erase ∞ F]
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.erase_add, hg,
      Finsupp.erase_single, zero_add]
  have hid : ∀ {n : ℕ} (f : {f : 𝕊 n →₀ A // f ∞ = 0}), f.1.erase ∞ = f.1 := fun f =>
    Finsupp.erase_of_notMem_support
      (by simpa only [Finsupp.mem_support_iff, ne_eq, not_not] using f.2)
  have hlin : ∀ {P : Type} [TopologicalSpace P] [LocallyCompactSpace P] {n k : ℕ}
      (φ : P → 𝕊 n → 𝕊 k), (Continuous fun q : P × 𝕊 n => φ q.1 q.2) →
      (∀ p, φ p ∞ = ∞) →
      Continuous fun q : P × {f : 𝕊 n →₀ A // f ∞ = 0} =>
        (⟨(q.2.1.mapDomain (φ q.1)).erase ∞, Finsupp.erase_same⟩ :
          {f : 𝕊 k →₀ A // f ∞ = 0}) := by
    intro P _ _ n k φ hφ hφi
    have hgen : ∀ (p : P) {j : ℕ} (a : Fin j → A) (x : Fin j → 𝕊 n),
        (((∑ i, Finsupp.single (x i) (a i)).erase ∞).mapDomain (φ p)).erase ∞ =
          (∑ i, Finsupp.single (φ p (x i)) (a i)).erase ∞ := fun p j a x => by
      rw [herase _ _ (hφi p), Finsupp.mapDomain_finsetSum]
      simp only [Finsupp.mapDomain_single]
    have hgc : ∀ {j : ℕ} (a : Fin j → A), Continuous fun x : Fin j → 𝕊 k =>
        (⟨(∑ i, Finsupp.single (x i) (a i)).erase ∞, Finsupp.erase_same⟩ :
          {f : 𝕊 k →₀ A // f ∞ = 0}) :=
      fun {j} a => continuous_iSup_rng (i := j)
        (continuous_iSup_rng (i := a) continuous_coinduced_rng)
    have hpt : ∀ {j : ℕ} (x : Fin j → 𝕊 n), Continuous fun p : P => fun i => φ p (x i) :=
      fun x => continuous_pi fun i => hφ.comp (continuous_id.prodMk continuous_const)
    let G : {f : 𝕊 n →₀ A // f ∞ = 0} → C(P, {f : 𝕊 k →₀ A // f ∞ = 0}) :=
      fun f =>
      ⟨fun p => ⟨(f.1.mapDomain (φ p)).erase ∞, Finsupp.erase_same⟩, by
        obtain ⟨e, he⟩ :
            ∃ e : Fin f.1.support.card ≃ f.1.support, e = f.1.support.equivFin.symm :=
          ⟨_, rfl⟩
        have h1 : (∑ i, Finsupp.single (e i : 𝕊 n) (f.1 (e i))).erase ∞ = f.1 := by
          rw [e.sum_comp (fun x : f.1.support => Finsupp.single (x : 𝕊 n) (f.1 x)),
            Finset.sum_coe_sort f.1.support (fun x => Finsupp.single x (f.1 x))]
          exact (congrArg _ f.1.sum_single).trans (hid f)
        have h2 : (fun p => (⟨(f.1.mapDomain (φ p)).erase ∞, Finsupp.erase_same⟩ :
            {f : 𝕊 k →₀ A // f ∞ = 0})) = fun p => ⟨(∑ i, Finsupp.single (φ p (e i))
              (f.1 (e i))).erase ∞, Finsupp.erase_same⟩ :=
          funext fun p => Subtype.ext (by dsimp only; rw [← hgen p, h1])
        rw [h2]
        exact (hgc _).comp (hpt fun i => (e i : 𝕊 n))⟩
    have hG : Continuous G := by
      refine continuous_iSup_dom.2 fun j => continuous_iSup_dom.2 fun a =>
        continuous_coinduced_dom.2 ?_
      have e : G ∘ (fun x : Fin j → 𝕊 n => (⟨(∑ i, Finsupp.single (x i) (a i)).erase ∞,
          Finsupp.erase_same⟩ : {f : 𝕊 n →₀ A // f ∞ = 0})) =
          ContinuousMap.curry ⟨fun q : (Fin j → 𝕊 n) × P =>
            (⟨(∑ i, Finsupp.single (φ q.2 (q.1 i)) (a i)).erase ∞, Finsupp.erase_same⟩ :
              {f : 𝕊 k →₀ A // f ∞ = 0}), (hgc a).comp (continuous_pi fun i =>
                hφ.comp (continuous_snd.prodMk ((continuous_apply i).comp continuous_fst)))⟩ :=
        funext fun x => ContinuousMap.ext fun p => Subtype.ext (hgen p a x)
      rw [e]
      exact ContinuousMap.continuous _
    exact (ContinuousMap.continuous_uncurry_of_continuous ⟨G, hG⟩).comp continuous_swap
  { X := fun n => {f : 𝕊 n →₀ A // f ∞ = 0}
    top := τ
    base := fun _ => ⟨0, Finsupp.zero_apply⟩
    act := fun n B f =>
      ⟨(f.1.mapDomain (OnePoint.map (B : Matrix (Fin n) (Fin n) ℝ).mulVec)).erase ∞,
      Finsupp.erase_same⟩
    σ := fun n m k h f v => ⟨(f.1.mapDomain fun (x : 𝕊 n) => v.elim ∞ fun b =>
      x.elim ∞ fun a => ((Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ) : 𝕊 k)).erase
        ∞, Finsupp.erase_same⟩
    act_one := fun n f => Subtype.ext <| by
      rw [Finsupp.mapDomain_congr (g := id) fun x _ => by
        induction x using OnePoint.rec <;>
          simp only [OneMemClass.coe_one, map_infty, map_some, Matrix.one_mulVec, id_eq],
        Finsupp.mapDomain_id]
      exact hid f
    act_mul := fun n B C f => Subtype.ext <| by
      dsimp only
      rw [herase, ← Finsupp.mapDomain_comp]
      · exact congrArg _ (Finsupp.mapDomain_congr fun x _ => by
          induction x using OnePoint.rec <;> simp only [Submonoid.coe_mul, map_infty, map_some,
            Function.comp_apply, Matrix.mulVec_mulVec])
      · rfl
    act_base := fun n B => Subtype.ext <| by
      simp only [Finsupp.mapDomain_zero, Finsupp.support_zero, Finset.notMem_empty,
        not_false_eq_true, Finsupp.erase_of_notMem_support]
    continuous_act := fun n => by
      haveI := hO n
      exact hlin (fun (B : Matrix.orthogonalGroup (Fin n) ℝ) =>
        OnePoint.map (B : Matrix (Fin n) (Fin n) ℝ).mulVec) (hact n) fun _ => rfl
    continuous_σ := fun n m k h => (hlin (fun (v : 𝕊 m) (x : 𝕊 n) => v.elim ∞ fun b =>
      x.elim ∞ fun a => ((Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ) : 𝕊 k))
        (hsm n m k h)
        fun v => by induction v using OnePoint.rec <;> rfl).comp continuous_swap
    σ_base := fun n m k h v => Subtype.ext <| by
      simp only [Finsupp.mapDomain_zero, Finsupp.support_zero, Finset.notMem_empty,
        not_false_eq_true, Finsupp.erase_of_notMem_support]
    σ_infty := fun n m k h f => Subtype.ext <| Finsupp.ext fun y => by
      rcases eq_or_ne y ∞ with rfl | hy
      · simp only [elim_infty, Finsupp.erase_same, Finsupp.coe_zero, Pi.zero_apply]
      · rw [Finsupp.erase_ne hy, Finsupp.mapDomain_of_notMem_range _ _
          (by rintro ⟨x, hx⟩; exact hy hx.symm)]
        rfl
    σ_zero := fun n f => Subtype.ext <| by
      rw [Finsupp.mapDomain_congr (g := id) fun x _ => ?_, Finsupp.mapDomain_id]
      · exact hid f
      induction x using OnePoint.rec with
      | infty => rfl
      | coe a =>
        simp only [elim_some, id]
        congr 1
        rw [Fin.append_right_nil _ _ rfl]
        rfl
    σ_assoc := fun n m p k l h₁ h₂ f a b => Subtype.ext <| by
      subst h₁ h₂
      dsimp only
      rw [herase, ← Finsupp.mapDomain_comp]
      swap; · rfl
      refine congrArg _ (Finsupp.mapDomain_congr fun x _ => ?_)
      induction x using OnePoint.rec with
      | infty => rfl
      | coe c =>
        simp only [Function.comp_apply, elim_some]
        congr 1
        show Fin.append (Fin.append c a) b ∘ Fin.cast _ = _
        rw [Fin.append_assoc, Function.comp_assoc]
        rfl
    σ_equivariant := fun n m k h B C D hD f v => Subtype.ext <| by
      dsimp only
      rw [herase, herase, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      rotate_left
      · induction v using OnePoint.rec <;> rfl
      · induction v using OnePoint.rec <;> rfl
      refine congrArg _ (Finsupp.mapDomain_congr fun x _ => ?_)
      induction v using OnePoint.rec with
      | infty => induction x using OnePoint.rec <;> rfl
      | coe b =>
        induction x using OnePoint.rec with
        | infty => rfl
        | coe a =>
          simp only [Function.comp_apply, map_some, elim_some]
          rw [hD, hblock] }

/-- The Eilenberg–Mac Lane orthogonal spectrum `HA`, `(HA)(ℝⁿ) = A[Sⁿ]`, of an abelian group
`A`.
See more: Schwede, Global homotopy theory, Construction 5.3.8.
Catalogue: ht-con-eilenberg-mac-lane-spectrum. -/
noncomputable def eilenbergMacLane (A : Type u) [AddCommGroup A] : OrthogonalSpectrum.{u} :=
  reducedLinearization A

/-- The symmetric product spectrum `Spⁿ`, `n ∈ ℕ ∪ {∞}`: the orthogonal subspectrum of
`ℕ[S^•]` (reduced free abelian monoids) of the sums `Σ cᵢ xᵢ` with `Σ cᵢ ≤ n`,
subspace topology.
See more: Schwede, Global homotopy theory, §5.3, unnumbered (prose after Proposition 5.3.12).
Catalogue: ht-con-filtration-of-the-infinite-symmetric-product-spectrum-by-fin. -/
noncomputable def symmetricProduct (n : ℕ∞) : OrthogonalSpectrum.{0} :=
  have hle : ∀ {k l : ℕ} (g : 𝕊 k → 𝕊 l) (F : 𝕊 k →₀ ℕ),
      (((F.mapDomain g).erase ∞).sum fun _ c => c) ≤ F.sum fun _ c => c := fun {k l} g F => by
    have h1 := congrArg (Finsupp.sum · fun _ c => c) (Finsupp.single_add_erase ∞ (F.mapDomain g))
    simp only [Finsupp.sum_add_index' (h := fun (_ : 𝕊 l) (c : ℕ) => c) (fun _ => rfl)
        (fun _ _ _ => rfl), Finsupp.sum_single_index (h := fun (_ : 𝕊 l) (c : ℕ) => c) rfl,
      Finsupp.sum_mapDomain_index (h := fun (_ : 𝕊 l) (c : ℕ) => c) (fun _ => rfl)
        (fun _ _ _ => rfl)] at h1
    omega
  have hS : ∀ {k l : ℕ} (g : 𝕊 k → 𝕊 l) (F : 𝕊 k →₀ ℕ),
      ((F.sum fun _ c => c : ℕ) : ℕ∞) ≤ n →
      ((((F.mapDomain g).erase ∞).sum fun _ c => c : ℕ) : ℕ∞) ≤ n := fun g F hF =>
    (Nat.cast_le.2 (hle g F)).trans hF
  { X := fun k => {f : (reducedLinearization ℕ).X k //
      (((f : {f : 𝕊 k →₀ ℕ // f ∞ = 0}).1.sum fun _ c => c : ℕ) : ℕ∞) ≤ n}
    top := fun _ => instTopologicalSpaceSubtype
    base := fun k => ⟨(reducedLinearization ℕ).base k, by
      change (((0 : 𝕊 k →₀ ℕ).sum fun _ c => c : ℕ) : ℕ∞) ≤ n
      simp only [Finsupp.sum_zero_index, CharP.cast_eq_zero, zero_le]⟩
    act := fun k B f => ⟨(reducedLinearization ℕ).act k B f.1, hS _ _ f.2⟩
    σ := fun k m l h f v => ⟨(reducedLinearization ℕ).σ k m l h f.1 v, hS _ _ f.2⟩
    act_one := fun k f => Subtype.ext ((reducedLinearization ℕ).act_one k f.1)
    act_mul := fun k B C f => Subtype.ext ((reducedLinearization ℕ).act_mul k B C f.1)
    act_base := fun k B => Subtype.ext ((reducedLinearization ℕ).act_base k B)
    continuous_act := fun k => by
      refine continuous_induced_rng.2 ?_
      have b : Continuous fun p : Matrix.orthogonalGroup (Fin k) ℝ ×
          {f : (reducedLinearization ℕ).X k //
            (((f : {f : 𝕊 k →₀ ℕ // f ∞ = 0}).1.sum fun _ c => c : ℕ) : ℕ∞) ≤ n}
          =>
          (p.1, p.2.1) :=
        continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
      have c := ((reducedLinearization ℕ).continuous_act k).comp b
      exact c
    continuous_σ := fun k m l h => by
      refine continuous_induced_rng.2 ?_
      have b : Continuous fun p : {f : (reducedLinearization ℕ).X k //
          (((f : {f : 𝕊 k →₀ ℕ // f ∞ = 0}).1.sum fun _ c => c : ℕ) : ℕ∞) ≤ n} ×
            𝕊 m =>
          (p.1.1, p.2) :=
        (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
      have c := ((reducedLinearization ℕ).continuous_σ k m l h).comp b
      exact c
    σ_base := fun k m l h v => Subtype.ext ((reducedLinearization ℕ).σ_base k m l h v)
    σ_infty := fun k m l h f => Subtype.ext ((reducedLinearization ℕ).σ_infty k m l h f.1)
    σ_zero := fun k f => Subtype.ext ((reducedLinearization ℕ).σ_zero k f.1)
    σ_assoc := fun k m p l q h₁ h₂ f a b =>
      Subtype.ext ((reducedLinearization ℕ).σ_assoc k m p l q h₁ h₂ f.1 a b)
    σ_equivariant := fun k m l h B C D hD f v =>
      Subtype.ext ((reducedLinearization ℕ).σ_equivariant k m l h B C D hD f.1 v) }

/-- The infinite symmetric product spectrum `Sp^∞ = {Sp^∞(Sⁿ)}ₙ`.
See more: Schwede, Global homotopy theory, Example 5.3.10.
Catalogue: ht-con-infinite-symmetric-product. -/
noncomputable def infiniteSymmetricProduct : OrthogonalSpectrum.{0} := symmetricProduct ⊤

/-- The filtration map `Spⁿ → Spᵐ`, `n ≤ m`: levelwise the inclusion of the sums
`Σ cᵢ xᵢ` with
`Σ cᵢ ≤ n` among those with `Σ cᵢ ≤ m` (so `Sp¹ ⊆ Sp² ⊆ ⋯ ⊆ Sp^∞`).
See more: Schwede, Global homotopy theory, §5.3, unnumbered (prose after Proposition 5.3.12).
Catalogue: ht-con-filtration-of-the-infinite-symmetric-product-spectrum-by-fin. -/
noncomputable def symmetricProductMap {n m : ℕ∞} (h : n ≤ m) :
    symmetricProduct n ⟶ symmetricProduct m where
  f _ x := ⟨x.1, x.2.trans h⟩
  continuous_f _ := continuous_induced_rng.2 continuous_subtype_val
  f_base _ := rfl
  f_act _ _ _ := rfl
  f_σ _ _ _ _ _ _ := rfl

/-- The morphism `Sp^∞ → Hℤ` (5.3.11), levelwise the inclusion `ℕ[Sⁿ] ⊆ ℤ[Sⁿ]`.
See more: Schwede, Global homotopy theory, Example 5.3.10.
Catalogue: ht-con-infinite-symmetric-product. -/
noncomputable def infiniteSymmetricProductToEilenbergMacLane :
    infiniteSymmetricProduct ⟶ eilenbergMacLane ℤ :=
  have hR : ∀ {k : ℕ} (F : 𝕊 k →₀ ℕ), (F.erase ∞).mapRange (Nat.castAddMonoidHom ℤ)
      (map_zero _) = (F.mapRange (Nat.castAddMonoidHom ℤ) (map_zero _)).erase ∞ := fun F => by
    ext y
    rcases eq_or_ne y ∞ with rfl | hy <;>
      simp only [Nat.coe_castAddMonoidHom, Finsupp.mapRange_apply, Finsupp.erase_same,
        CharP.cast_eq_zero, ne_eq, not_false_eq_true, Finsupp.erase_ne, *]
  have hD : ∀ {k l : ℕ} (g : 𝕊 k → 𝕊 l) (F : 𝕊 k →₀ ℕ),
      ((F.mapDomain g).erase ∞).mapRange (Nat.castAddMonoidHom ℤ) (map_zero _) =
        ((F.mapRange (Nat.castAddMonoidHom ℤ) (map_zero _)).mapDomain g).erase ∞ := fun g F =>
    (hR _).trans (congrArg _ (Finsupp.mapDomain_mapRange _ _ _ _ fun _ _ => Nat.cast_add _ _).symm)
  { f := fun k x => (⟨(x.1 : {f : 𝕊 k →₀ ℕ // f ∞ = 0}).1.mapRange
      (Nat.castAddMonoidHom ℤ)
      (map_zero _), by
        simp only [Nat.coe_castAddMonoidHom, Finsupp.mapRange_apply,
          (x.1 : {f : 𝕊 k →₀ ℕ // f ∞ = 0}).2, CharP.cast_eq_zero]⟩ :
        {f : 𝕊 k →₀ ℤ // f ∞ = 0})
    continuous_f := fun k => by
      have hg : @Continuous ((reducedLinearization ℕ).X k) ((reducedLinearization ℤ).X k) _ _
          fun y => ⟨(y : {f : 𝕊 k →₀ ℕ // f ∞ = 0}).1.mapRange
            (Nat.castAddMonoidHom ℤ)
            (map_zero _), by
              simp only [Nat.coe_castAddMonoidHom, Finsupp.mapRange_apply,
                (y : {f : 𝕊 k →₀ ℕ // f ∞ = 0}).2, CharP.cast_eq_zero]⟩ := by
        refine continuous_iSup_dom.2 fun j => continuous_iSup_dom.2 fun a =>
          continuous_coinduced_dom.2 ?_
        have e : ∀ x : Fin j → 𝕊 k, ((∑ i, Finsupp.single (x i) (a i)).erase ∞).mapRange
            (Nat.castAddMonoidHom ℤ) (map_zero _) =
              (∑ i, Finsupp.single (x i) ((a i : ℕ) : ℤ)).erase ∞ := fun x => by
          rw [hR, Finsupp.mapRange_finsetSum]
          simp only [Nat.coe_castAddMonoidHom, Finsupp.mapRange_single]
        exact (continuous_iSup_rng (i := j) (continuous_iSup_rng (i := fun i => ((a i : ℕ) : ℤ))
          continuous_coinduced_rng)).congr fun x => Subtype.ext (e x).symm
      have hc := hg.comp (continuous_subtype_val (p := fun f : (reducedLinearization ℕ).X k =>
        (((f : {f : 𝕊 k →₀ ℕ // f ∞ = 0}).1.sum fun _ c => c : ℕ) : ℕ∞) ≤ ⊤))
      exact hc
    f_base := fun _ => Subtype.ext (Finsupp.mapRange_zero (hf := map_zero _))
    f_act := fun _ _ _ => Subtype.ext (hD _ _)
    f_σ := fun _ _ _ _ _ _ => Subtype.ext (hD _ _) }

end OrthogonalSpectrum

open Classical in
/-- The induced class function
`(Ind_H^G χ)(g) = |H|⁻¹ Σ_{γ ∈ G, γ⁻¹gγ ∈ H} χ(γ⁻¹gγ)`: the
character of the induced representation, hence of the transfer `tr_H^G` of `RU`.
See more: Schwede, Global homotopy theory, Example 5.3.18, definitional part.
Catalogue: ht-def-representation-ring-4. -/
noncomputable def Subgroup.inducedCharacter {G : Type} [Group G] [Finite G] (H : Subgroup G)
    (χ : H → ℂ) (g : G) : ℂ :=
  (Nat.card H : ℂ)⁻¹ * ∑ᶠ γ : G, if h : γ⁻¹ * g * γ ∈ H then χ ⟨_, h⟩ else 0

/-- The character of `V^{⊗m}`, `V = ℂⁿ` through `ρ`, with `Σ_m ≀ G` acting by
`(f; σ)(v₁ ⊗ ⋯ ⊗ vₘ) = f₁ v_{σ⁻¹1} ⊗ ⋯ ⊗ fₘ v_{σ⁻¹m}`:
`Σ_J Πᵢ ρ(fᵢ)_{J i, J(σ⁻¹ i)}`.
See more: Schwede, Global homotopy theory, Example 5.3.18, power-operation part.
Catalogue: ht-con-power-operations-on-the-representation-ring-and-the-total-po. -/
noncomputable def MonoidHom.tensorPowerCharacter {G : Type} [Group G] {n : ℕ}
    (ρ : G →* GL (Fin n) ℂ) (m : ℕ) (x : ≀[m] G) : ℂ :=
  ∑ J : Fin m → Fin n,
    ∏ i, (ρ (x.left i) : Matrix (Fin n) (Fin n) ℂ) (J i) (J (x.right⁻¹ i))

/-- `R` is the unitary representation ring global functor `RU` on finite groups: injective
characters `R(G) → (G → ℂ)` onto the virtual characters, `α^*` restricting characters along
`α`, `tr_H^G` inducing them.
See more: Schwede, Global homotopy theory, Example 5.3.18, definitional part.
Catalogue: ht-def-representation-ring-4. -/
structure GlobalGreenFunctor.IsUnitaryRepresentationRing (R : GlobalGreenFunctor.{u}) where
  /-- The character map `R(G) → (G → ℂ)`. -/
  χ (G : Type) [Group G] [Finite G] : R.obj G →+* (G → ℂ)
  χ_injective (G : Type) [Group G] [Finite G] : Function.Injective (χ G)
  χ_range (G : Type) [Group G] [Finite G] : (χ G).range = Subring.closure
    {c | ∃ (n : ℕ) (ρ : G →* GL (Fin n) ℂ),
      c = fun g => (ρ g : Matrix (Fin n) (Fin n) ℂ).trace}
  χ_res {G K : Type} [Group G] [Finite G] [Group K] [Finite K] (α : K →* G) (x : R.obj G) :
    χ K (R.res α x) = χ G x ∘ α
  χ_tr {G : Type} [Group G] [Finite G] (H : Subgroup G) (x : R.obj H) :
    χ G (R.tr H x) = H.inducedCharacter (χ H x)

/-- `R` is `RU` with its power operations: `P^m[V] = [V^{⊗m}]` on classes of representations (so
the total power map `x ↦ (P^m x)_m` into `exp(RU; G)` is the additive extension of `[V] ↦
([V^{⊗m}])_m`, by `PowerOperations.pow_add`).
See more: Schwede, Global homotopy theory, Example 5.3.18, power-operation part.
Catalogue: ht-con-power-operations-on-the-representation-ring-and-the-total-po. -/
structure GlobalPowerFunctor.IsUnitaryRepresentationRing (R : GlobalPowerFunctor.{u}) extends
    R.toGlobalGreenFunctor.IsUnitaryRepresentationRing where
  χ_pow {G : Type} [Group G] [Finite G] {n : ℕ} (ρ : G →* GL (Fin n) ℂ)
    (x : R.toGlobalGreenFunctor.obj G)
    (hx : χ G x = fun g => (ρ g : Matrix (Fin n) (Fin n) ℂ).trace) (m : ℕ) :
    χ (≀[m] G) (R.P.pow m x) = ρ.tensorPowerCharacter m
