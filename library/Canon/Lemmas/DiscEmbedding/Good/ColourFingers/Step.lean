/-
One colour commutation.
-/
import Canon.Lemmas.DiscEmbedding.Good.ColourFingers.Position
import Canon.Lemmas.DiscEmbedding.Good.ColourFingers.ThinSurfaces
import Canon.Lemmas.SimplyConnectedFour.Position.FingerMeridians

/-!
# One colour commutation

In a connected open set `W` of interior points of a four-manifold, inside the open set of a colour
position, let two charts show the translate by one colour `b` as a plane and meet no other
translate, and let a closed set `T`, thin in `W`, hold the part of `Q`.  Then a finger of that
translate from the second chart to the first, inside `W` off `T`, gives a position in which the
classes of the two meridians commute, and every loop in `T` keeps its classes.

## Main results

* `DiscEmbedding.IsColourPosition.exists_commute`: the move.
-/

open scoped Pointwise Manifold ContDiff
open Set Function Topology Module SimplyConnectedFour

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ EM H}
  {E G : Type*} [TopologicalSpace E] [ChartedSpace H E] [IsManifold J ∞ E] [T2Space E]
  [LocallyPathConnectedSpace E] [Group G] [MulAction G E] [ContinuousConstSMul G E]
  {Q N : Set E} {F : Finset G} {h : E → E}

/-- **A colour commutation.** -/
theorem IsColourPosition.exists_commute (hdim : 3 < finrank ℝ EM)
    (hh : IsColourPosition Q N F h) (hQ : IsCompact Q)
    (hN : ∀ x : G, ∀ n ∈ N, x • n ∈ N → x = 1) {b : G} (hb : b ≠ 1) (hbF : b ∈ F)
    {W : Set E} (hW : IsOpen W) (hWN : W ⊆ N) (hWi : ∀ x ∈ W, J.IsInteriorPoint x)
    (hC : IsPathConnected (W \ colouredPart Q F h))
    {T : Set E} (hT : IsClosed T) (hQT : Q ∩ W ⊆ T) {ι : Type*} [Countable ι] {u : ι → ℂ → E}
    {O : ι → Set ℂ} (hO : ∀ i, IsOpen (O i))
    (hu : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) J ∞ (u i) (O i)) (hTu : T ⊆ ⋃ i, u i '' O i)
    {fA fB : ℂ × ℂ → E} (hfA : IsOpenEmbedding fA)
    (hfA' : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) J ∞ fA) (hfAW : range fA ⊆ W \ T)
    (hfAm : ∀ q, ∀ x : G, x ≠ 1 → (fA q ∈ x • (h '' Q) ↔ x = b ∧ q.1 = 0))
    (hfB : IsOpenEmbedding fB)
    (hfB' : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) J ∞ fB) (hfBW : range fB ⊆ W \ T)
    (hfBm : ∀ q, ∀ x : G, x ≠ 1 → (fB q ∈ x • (h '' Q) ↔ x = b ∧ q.1 = 0))
    (hAB : Disjoint (range fA) (range fB)) (x₀ : ↥(W \ colouredPart Q F h))
    {g₁ g₂ : FundamentalGroup ↥(W \ colouredPart Q F h) x₀}
    (hg₁ : g₁ ∈ meridianClasses (W \ colouredPart Q F h) x₀ fA)
    (hg₂ : g₂ ∈ meridianClasses (W \ colouredPart Q F h) x₀ fB) :
    ∃ (h' : E → E) (K : Set E), IsColourPosition Q N F h' ∧ IsCompact K ∧ K ⊆ W ∧ Disjoint K T ∧
      (∀ q ∈ N \ K, ∀ x : G, q ∈ x • (h' '' Q) ↔ q ∈ x • (h '' Q)) ∧
      (∀ p ∈ Q, h' p = h p ∨ b • h' p ∈ K) ∧ IsPathConnected (W \ colouredPart Q F h') ∧
      ∃ (x : ↥(W \ colouredPart Q F h'))
        (φ : FundamentalGroup ↥(W \ colouredPart Q F h) x₀ →*
          FundamentalGroup ↥(W \ colouredPart Q F h') x),
        Commute (φ g₁) (φ g₂) ∧ ∀ e : ℂ × ℂ → E, range e ⊆ T →
          φ '' meridianClasses (W \ colouredPart Q F h) x₀ e ⊆
            meridianClasses (W \ colouredPart Q F h') x e := by
  classical
  have hXc : IsClosed (colouredPart Q F h) := (isCompact_colouredPart hQ hh.continuousOn).isClosed
  have haxis : ∀ {f : ℂ × ℂ → E}, (∀ q, ∀ x : G, x ≠ 1 → (f q ∈ x • (h '' Q) ↔ x = b ∧ q.1 = 0)) →
      ∀ q, f q ∈ colouredPart Q F h ↔ q.1 = 0 := fun {f} hf q => by
    constructor
    · intro hq
      obtain ⟨x, -, hx, p, hp, he⟩ := mem_colouredPart.1 hq
      exact ((hf q x hx).1 ⟨_, ⟨p, hp, rfl⟩, he⟩).2
    · intro hq
      obtain ⟨_, ⟨p, hp, rfl⟩, he⟩ := (hf q b hb).2 ⟨rfl, hq⟩
      exact mem_colouredPart.2 ⟨b, hbF, hb, p, hp, he⟩
  -- the piece which moves
  set B := (fun v => fB (0, v)) '' Metric.closedBall 0 1 with hBdef
  set U := fB '' (univ ×ˢ Metric.ball 0 1) with hUdef
  have hB : IsClosed B := ((isCompact_closedBall 0 1).image
    (hfB.continuous.comp (by fun_prop))).isClosed
  have hU : IsOpen U := hfB.isOpenMap _ (isOpen_univ.prod Metric.isOpen_ball)
  set A := Wᶜ ∪ colouredPart Q F h \ U with hAdef
  have hA : IsClosed A := hW.isClosed_compl.union (hXc.sdiff hU)
  have hBW : B ⊆ W := by
    rintro _ ⟨v, -, rfl⟩
    exact (hfBW (mem_range_self _)).1
  have hBX : B ⊆ b • (h '' Q) := by
    rintro _ ⟨v, -, rfl⟩
    exact (hfBm _ b hb).2 ⟨rfl, rfl⟩
  have hBX' : B ⊆ colouredPart Q F h := by
    rintro _ ⟨v, -, rfl⟩
    exact (haxis hfBm _).2 rfl
  have hun : A ∪ B = Wᶜ ∪ colouredPart Q F h := by
    refine Subset.antisymm (union_subset (union_subset_union_right _ sdiff_subset)
      (hBX'.trans subset_union_right)) (union_subset (subset_union_left.trans subset_union_left) ?_)
    intro y hy
    by_cases hyU : y ∈ U
    · obtain ⟨q, ⟨-, hq⟩, rfl⟩ := hyU
      refine Or.inr ⟨q.2, Metric.ball_subset_closedBall hq, ?_⟩
      show fB (0, q.2) = fB q
      rw [← (haxis hfBm q).1 hy]
    · exact Or.inl (Or.inr ⟨hy, hyU⟩)
  have hcompl : (A ∪ B)ᶜ = W \ colouredPart Q F h := by
    rw [hun, compl_union, compl_compl, Set.sdiff_eq]
  set fB₁ := fB ∘ SimplyConnectedFour.squeeze 1 0 with hfB₁
  have hfB₁U : range fB₁ ⊆ U := by
    rintro _ ⟨q, rfl⟩
    exact mem_image_of_mem fB ⟨mem_univ _, (squeeze_mem one_pos 0 q).2⟩
  have hpA : IsPlaneChart A B fA :=
    { isOpenEmbedding := hfA
      mem_iff := fun q => by
        refine ⟨?_, fun hq => Or.inr ⟨(haxis hfAm q).2 hq, fun ⟨q', _, he⟩ =>
          disjoint_left.1 hAB (mem_range_self q) ⟨q', he⟩⟩⟩
        rintro (hq | hq)
        · exact absurd (hfAW (mem_range_self q)).1 hq
        · exact (haxis hfAm q).1 hq.1
      notMem := fun q ⟨v, _, he⟩ => disjoint_left.1 hAB (mem_range_self q) ⟨(0, v), he⟩ }
  have hplane : IsPlaneChart (A ∪ B) ∅ fB :=
    { isOpenEmbedding := hfB
      mem_iff := fun q => by
        rw [hun]
        exact (or_iff_right fun hc => hc (hfBW (mem_range_self q)).1).trans (haxis hfBm q)
      notMem := fun _ => notMem_empty _ }
  have hpB : IsPlaneChart B A fB₁ :=
    { isOpenEmbedding := (hplane.squeeze one_pos 0).isOpenEmbedding
      mem_iff := fun q => by
        rw [← squeeze_fst_eq_zero_iff 1 0 q]
        refine ⟨fun ⟨v, _, he⟩ => ?_, fun hq => ⟨_, Metric.ball_subset_closedBall
          (squeeze_mem one_pos 0 q).2, ?_⟩⟩
        · exact (congrArg Prod.fst (hfB.injective he)).symm
        · exact congrArg fB (Prod.ext hq.symm rfl)
      notMem := fun q hq => hq.elim (fun hc => hc (hfBW (mem_range_self _)).1)
        fun hc => hc.2 (hfB₁U (mem_range_self q)) }
  have hdim' : IsOpen (W \ T) := hW.sdiff hT
  -- the finger
  have key : ∀ C : Set E, (A ∪ B)ᶜ = C → IsPathConnected C → ∀ (x₀ : C)
      (g₁ g₂ : FundamentalGroup C x₀), g₁ ∈ meridianClasses C x₀ fA →
      g₂ ∈ meridianClasses C x₀ fB →
      ∃ (Θ : ℝ → E ≃ₘ⟮J, J⟯ E) (K : Set E), IsCompact K ∧ (∀ y ∉ K, Θ 1 y = y) ∧ K ⊆ W \ T ∧
        K ∩ A ⊆ range fA ∧ K ∩ B ⊆ range fB₁ ∧ ∀ C' : Set E, (A ∪ Θ 1 '' B)ᶜ = C' →
          IsPathConnected C' ∧ ∃ (x : C') (φ : FundamentalGroup C x₀ →* FundamentalGroup C' x),
            Commute (φ g₁) (φ g₂) ∧ ∀ e : ℂ × ℂ → E, range e ⊆ T →
              φ '' meridianClasses C x₀ e ⊆ meridianClasses C' x e := by
    rintro C rfl hC x₀ g₁ g₂ hg₁ hg₂
    have hg₂' : g₂ ∈ meridianClasses (A ∪ B)ᶜ x₀ fB₁ :=
      (meridianClasses_subset_of_circle (e' := fB₁) x₀ hfB.continuous
        (fun z hz hm => hz ((hplane.mem_iff z).1 hm))
        (show (0 : ℝ) < 1 / √2 by positivity) 0
        fun t => congrArg fB (squeeze_circle one_pos 0 t)).1 hg₂
    have hint : ∀ y ∈ (A ∪ B)ᶜ, y ∈ W := fun y hy => (hcompl ▸ hy : y ∈ W \ colouredPart Q F h).1
    obtain ⟨Θ, K, x, φ, -, hK, hfix, hKO, hKA, hKB, hC', -, -, hcomm, hnat⟩ :=
      Finger.exists_fingerMove_commute_within hA hB hC hdim' (fun y hy => hWi y hy.2.1)
        (fun {p q} hp hq γ => by
          obtain ⟨γ', hγ', hhom⟩ := exists_homotopic_off_surfaces hdim hO hu hT hTu
            (hA.union hB).isOpen_compl (fun y hy => hWi y (hint y hy)) hp.2 hq.2 γ
          exact ⟨γ', fun t => ⟨hint _ (γ' t).2, hγ' t⟩, hhom⟩)
        hpA hfA' hfAW hpB
        (fun q => IsLocalDiffeomorphAt.comp J E (isLocalDiffeomorph_squeeze one_pos 0 q) (hfB' _))
        ((range_comp_subset_range _ _).trans hfBW) x₀ hg₁ hg₂'
    refine ⟨Θ, K, hK, hfix, hKO, hKA, hKB, ?_⟩
    rintro C' rfl
    exact ⟨hC', x, φ, hcomm, fun e he => hnat e (disjoint_left.2 fun y hy hyK =>
      (hKO hyK).2 (he hy))⟩
  obtain ⟨Θ, K, hK, hfix, hKO, hKA, hKB, hfin⟩ :=
    key _ hcompl hC x₀ g₁ g₂ hg₁ hg₂
  have hKW : K ⊆ W := hKO.trans sdiff_subset
  have hfixAB : ∀ y ∈ A, y ∈ B → Θ 1 y = y := fun y hyA hyB => hfix y fun hyK =>
    disjoint_left.1 hAB (hKA ⟨hyK, hyA⟩) (range_comp_subset_range _ _ (hKB ⟨hyK, hyB⟩))
  -- the new position
  let h' : E → E := fun p => if b • h p ∈ B then b⁻¹ • Θ 1 (b • h p) else h p
  have hcov : ∀ p ∈ Q, b • h p ∈ A ∪ B := fun p hp =>
    hun ▸ Or.inr (mem_colouredPart.2 ⟨b, hbF, hb, p, hp, rfl⟩)
  have hA' : ∀ p ∈ Q, b • h p ∈ A → h' p = h p := fun p _ hA' => by
    by_cases hB' : b • h p ∈ B
    · simp [h', hB', hfixAB _ hA' hB']
    · simp [h', hB']
  have hcont : ContinuousOn h' Q := by
    have hbc : ContinuousOn (fun p => b • h p) Q :=
      (continuous_const_smul b).comp_continuousOn hh.continuousOn
    have hQd : Q = (Q ∩ (fun p => b • h p) ⁻¹' A) ∪ (Q ∩ (fun p => b • h p) ⁻¹' B) := by
      rw [← inter_union_distrib_left, ← preimage_union]
      exact (inter_eq_left.2 hcov).symm
    have hcA := hbc.preimage_isClosed_of_isClosed hQ.isClosed hA
    have hcB := hbc.preimage_isClosed_of_isClosed hQ.isClosed hB
    rw [hQd]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hcA hcB
    · exact (hh.continuousOn.mono inter_subset_left).congr fun p hp => hA' p hp.1 hp.2
    · exact (((continuous_const_smul b⁻¹).comp (Θ 1).continuous).comp_continuousOn
        (hbc.mono inter_subset_left)).congr fun p hp => if_pos hp.2
  have hmove : ∀ p ∈ Q, h' p = h p ∨ b • h p ∈ K ∧ b • h' p ∈ K ∧
      ∀ z : G, z ≠ b → ∀ p' ∈ Q, b • h' p ≠ z • h p' := by
    intro p hp
    by_cases hB' : b • h p ∈ B
    swap
    · exact Or.inl (if_neg hB')
    by_cases hK' : b • h p ∈ K
    swap
    · exact Or.inl (by simp [h', hB', hfix _ hK'])
    have hP : b • h' p = Θ 1 (b • h p) := by simp [h', hB']
    have hPK : Θ 1 (b • h p) ∈ K := by
      by_contra hn
      exact hn (((Θ 1).injective (hfix _ hn)).symm ▸ hK')
    refine Or.inr ⟨hK', hP ▸ hPK, fun z hz p' hp' he => ?_⟩
    rw [hP] at he
    have hzF : z ∈ F := hh.mem_finset z p' hp' (he ▸ hWN (hKW hPK))
    by_cases hz1 : z = 1
    · subst hz1
      rw [one_smul] at he
      exact (hKO hPK).2 (hQT ⟨he ▸ hh.mem_of_mem p' hp' (he ▸ hWN (hKW hPK)), hKW hPK⟩)
    rcases hun.superset (Or.inr (mem_colouredPart.2 ⟨z, hzF, hz1, p', hp', he.symm⟩) :
        Θ 1 (b • h p) ∈ Wᶜ ∪ colouredPart Q F h) with hPA | hPB
    · obtain ⟨q, hq⟩ := hKA ⟨hPK, hPA⟩
      exact hz ((hfAm q z hz1).1 (hq ▸ ⟨_, ⟨p', hp', rfl⟩, he.symm⟩)).1
    · obtain ⟨_, ⟨p₂, hp₂, rfl⟩, he₂⟩ := hBX hPB
      exact hz (hh.eq_of_smul_eq hp' hp₂ (he.symm.trans he₂.symm))
  obtain ⟨hpos, hsame⟩ := hh.move hN hb hbF (hKW.trans hWN) hcont hmove
  have hnew : (A ∪ Θ 1 '' B)ᶜ = W \ colouredPart Q F h' := by
    suffices A ∪ Θ 1 '' B = Wᶜ ∪ colouredPart Q F h' by
      rw [this, compl_union, compl_compl, Set.sdiff_eq]
    refine Subset.antisymm ?_ (union_subset (subset_union_left.trans subset_union_left) ?_)
    · rintro y ((hy | ⟨hy, hyU⟩) | ⟨y, hy, rfl⟩)
      · exact Or.inl hy
      · by_cases hyW : y ∈ W
        swap
        · exact Or.inl hyW
        obtain ⟨x, hxF, hx, p, hp, rfl⟩ := mem_colouredPart.1 hy
        refine Or.inr (mem_colouredPart.2 ⟨x, hxF, hx, p, hp, ?_⟩)
        rcases hmove p hp with e | ⟨hK', -, -⟩
        · rw [e]
        · obtain rfl : x = b := mul_inv_eq_one.1
            (hN _ _ (hWN (hKW hK')) (by rw [mul_smul, inv_smul_smul]; exact hWN hyW))
          rw [hA' p hp (Or.inr ⟨hy, hyU⟩)]
      · obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hBX hy
        exact Or.inr (mem_colouredPart.2 ⟨b, hbF, hb, p, hp, by simp [h', hy]⟩)
    · intro y hy
      obtain ⟨x, hxF, hx, p, hp, rfl⟩ := mem_colouredPart.1 hy
      by_cases hyW : x • h' p ∈ W
      swap
      · exact Or.inl (Or.inl hyW)
      by_cases hB' : b • h p ∈ B
      · by_cases hxb : x = b
        · subst hxb
          exact Or.inr ⟨_, hB', by simp [h', hB']⟩
        rcases hmove p hp with e | ⟨-, hK', -⟩
        · rw [e] at hyW ⊢
          rcases hun.superset (Or.inr (mem_colouredPart.2 ⟨x, hxF, hx, p, hp, rfl⟩) :
              x • h p ∈ Wᶜ ∪ colouredPart Q F h) with h₁ | h₁
          · exact Or.inl h₁
          · obtain ⟨_, ⟨p₂, hp₂, rfl⟩, he₂⟩ := hBX h₁
            exact absurd (hh.eq_of_smul_eq hp hp₂ he₂.symm) hxb
        · exact absurd (mul_inv_eq_one.1 (hN _ _ (hWN (hKW hK'))
            (by rw [mul_smul, inv_smul_smul]; exact hWN hyW))) hxb
      · rw [show h' p = h p from if_neg hB'] at hyW ⊢
        rcases hun.superset (Or.inr (mem_colouredPart.2 ⟨x, hxF, hx, p, hp, rfl⟩) :
            x • h p ∈ Wᶜ ∪ colouredPart Q F h) with h₁ | h₁
        · exact Or.inl h₁
        · obtain ⟨_, ⟨p₂, hp₂, rfl⟩, he₂⟩ := hBX h₁
          obtain rfl : x = b := hh.eq_of_smul_eq hp hp₂ he₂.symm
          exact absurd h₁ hB'
  obtain ⟨hC', x, φ, hcomm, hnat⟩ := hfin _ hnew
  exact ⟨h', K, hpos, hK, hKW, disjoint_left.2 fun y hy hyT => (hKO hy).2 hyT, hsame,
    fun p hp => (hmove p hp).imp_right fun hm => hm.2.1, hC', x, φ, hcomm, hnat⟩

end DiscEmbedding
