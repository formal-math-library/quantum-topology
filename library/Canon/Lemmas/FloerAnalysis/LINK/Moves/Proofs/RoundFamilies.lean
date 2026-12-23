/-
Families of a system and round circles about all axes but one.
-/
import Canon.Lemmas.FloerAnalysis.INV.PieceFamily
import Canon.Lemmas.FloerAnalysis.INV.SlidFamilies
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Placed
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SquareRegion
import Canon.Lemmas.FloerAnalysis.MOV.Systems

/-!
# Families of a system and round circles about axes

A system of a surface together with thin round circles about the axes of all pairs but one is a
pointed family for one end of every axis and a point off the others.  The axis of the pair that is
left out may then be any path off the family, which is how one axis is rerouted.

## Main results

* `FloerAnalysis.Link.exists_isPointedFamily_rounds`: the family.
* `FloerAnalysis.Link.exists_rerouteFamily`: the family of a numbered diagram for rerouting an axis.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S]

/-- The round circle about the axis of a disc is smoothly embedded. -/
theorem isSmoothEmbedding_axisRound {φ : ℂ → S} {O : Set ℂ} (h : BP.IsDisc φ O)
    (hO : closedBall (0 : ℂ) 2 ⊆ O) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (axisRound φ) := by
  set m : ℂ → ℂ := fun z => 0 + z * (3 / 2 : ℝ) with hm
  have hmd : BP.IsDisc m univ := isDisc_affine (by norm_num)
  have hd : BP.IsDisc (φ ∘ m) (m ⁻¹' O) :=
    ⟨h.isOpen.preimage (continuous_const.add (continuous_id.mul continuous_const)),
      h.contMDiffOn.comp (hmd.contMDiffOn.mono (subset_univ _)) (mapsTo_preimage _ _),
      fun a ha b hb e => hmd.injOn (mem_univ _) (mem_univ _) (h.injOn ha hb e), fun z hz =>
        BP.det_mfderiv_comp_pos (hmd.mdifferentiableAt (mem_univ z)) (h.mdifferentiableAt hz)
          (hmd.det_pos z (mem_univ z)) (h.det_pos _ hz)⟩
  have e : axisRound φ = BP.discCircle (φ ∘ m) 0 := funext fun u => by
    simp [axisRound, BP.discCircle, hm, Complex.real_smul, mul_comm]
  rw [e]
  refine hd.isSmoothEmbedding_discCircle fun z hz => hO ?_
  rw [mem_sphere_zero_iff_norm] at hz
  simp only [mem_closedBall_zero_iff, hm, zero_add, norm_mul, hz, one_mul, Complex.norm_real]
  norm_num

/-- **A system and the rounds of all axes but one form a pointed family.**  The axes of the pairs
other than `i₀` are disjoint and off the system, each holds the point `w` of its pair, and `w i₀`
and a closed set `A` are off them.  There are round circles in every neighbourhood of the axes, so
the family misses the axes and `A`. -/
theorem exists_isPointedFamily_rounds {g k d : ℕ} (hd : d + 1 = g + k)
    {G : Fin g → Circle → S} (hG : MOV.IsSystem ∅ G) {w : Fin k → S} {ξ : Fin k → ℂ → S}
    (i₀ : Fin k) (hξ : ∀ i ≠ i₀, ∃ O, BP.IsDisc (ξ i) O ∧ axisSeg ⊆ O)
    (hdis : ∀ i ≠ i₀, ∀ j ≠ i₀, i ≠ j → Disjoint (ξ i '' axisSeg) (ξ j '' axisSeg))
    (hoffG : ∀ i ≠ i₀, Disjoint (ξ i '' axisSeg) (⋃ l, range (G l)))
    (hw : ∀ i ≠ i₀, w i ∈ ξ i '' axisSeg) {A : Set S} (hA : IsClosed A) (hw₀ : w i₀ ∈ A)
    (hAξ : ∀ i ≠ i₀, Disjoint A (ξ i '' axisSeg)) (hAG : Disjoint A (⋃ l, range (G l))) :
    ∃ a : Fin d → Circle → S, INV.IsPointedFamily w a ∧ Disjoint A (⋃ l, range (a l)) ∧
      (∀ i ≠ i₀, Disjoint (ξ i '' axisSeg) (⋃ l, range (a l))) ∧
      ∀ l, (∃ j, a l = G j) ∨
        ∃ (φ : ℂ → S) (O : Set ℂ), BP.IsDisc φ O ∧ closedBall (0 : ℂ) 2 ⊆ O ∧ a l = axisRound φ := by
  let ι := {i : Fin k // i ≠ i₀}
  set Gs : Set S := ⋃ l, range (G l)
  have hGc : IsClosed Gs := (isCompact_iUnion fun l => isCompact_range
    (hG.isSmoothEmbedding l).isEmbedding.continuous).isClosed
  have hc : ∀ i : ι, IsCompact (ξ i.1 '' axisSeg) := fun i =>
    let ⟨_, hO, hs⟩ := hξ i.1 i.2
    isCompact_image_axisSeg hO hs
  -- disjoint neighbourhoods of the axes off `A` and the system
  have hnd : Pairwise fun i j : ι =>
      Disjoint (𝓝ˢ (ξ i.1 '' axisSeg)) (𝓝ˢ (ξ j.1 '' axisSeg)) := fun i j hij =>
    (SeparatedNhds.of_isCompact_isCompact (hc i) (hc j)
      (hdis i.1 i.2 j.1 j.2 fun e => hij (Subtype.ext e))).disjoint_nhdsSet
  obtain ⟨N, hN, hNd⟩ := hnd.exists_mem_filter_of_disjoint
  choose φ O hφ hO hφl hφr hax hφW using fun i : ι =>
    exists_axisDisc (W := interior (N i) \ (A ∪ Gs)) (hξ i.1 i.2).choose_spec.1
      (hξ i.1 i.2).choose_spec.2 (isOpen_interior.sdiff (hA.union hGc)) fun p hp =>
      ⟨subset_interior_iff_mem_nhdsSet.2 (hN i) hp, fun h => h.elim
        (fun h => disjoint_left.1 (hAξ i.1 i.2) h hp) fun h => disjoint_left.1 (hoffG i.1 i.2) hp h⟩
  have hsub : ∀ {i : ι} {r : ℝ}, r ≤ 2 →
      φ i '' closedBall (0 : ℂ) r ⊆ interior (N i) \ (A ∪ Gs) := fun {i r} hr =>
    (image_mono (closedBall_subset_closedBall hr)).trans (hφW i)
  have hDd : ∀ i j : ι, i ≠ j →
      Disjoint (φ i '' closedBall (0 : ℂ) 2) (φ j '' closedBall (0 : ℂ) 2) := fun i j hij =>
    (hNd hij).mono ((hφW i).trans (sdiff_subset.trans interior_subset))
      ((hφW j).trans (sdiff_subset.trans interior_subset))
  -- the family
  have hcard : Fintype.card (Fin g ⊕ ι) = d := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, ι]
    have := i₀.pos
    omega
  let E : Fin d ≃ Fin g ⊕ ι := (Fintype.equivFinOfCardEq hcard).symm
  let γ : Fin g ⊕ ι → Circle → S := Sum.elim G fun i => axisRound (φ i)
  have hround : ∀ i : ι, range (axisRound (φ i)) ⊆ φ i '' closedBall (0 : ℂ) (3 / 2) := fun i => by
    rw [range_axisRound]
    exact image_mono sphere_subset_closedBall
  have hγd : Pairwise fun p q => Disjoint (range (γ p)) (range (γ q)) := by
    rintro (p | p) (q | q) hpq
    · exact hG.disjoint fun e => hpq (congrArg _ e)
    · exact disjoint_right.2 fun x hx hxG =>
        ((hsub (by norm_num)) (hround q hx)).2 (Or.inr (mem_iUnion.2 ⟨p, hxG⟩))
    · exact disjoint_left.2 fun x hx hxG =>
        ((hsub (by norm_num)) (hround p hx)).2 (Or.inr (mem_iUnion.2 ⟨q, hxG⟩))
    · exact (hDd p q fun e => hpq (congrArg _ e)).mono
        ((hround p).trans (image_mono (closedBall_subset_closedBall (by norm_num))))
        ((hround q).trans (image_mono (closedBall_subset_closedBall (by norm_num))))
  set a : Fin d → Circle → S := γ ∘ E
  have hunion : ⋃ l, range (a l) = Gs ∪ ⋃ i : ι, range (axisRound (φ i)) := by
    refine (E.surjective.iUnion_comp fun p => range (γ p)).trans ?_
    rw [iUnion_sum]
    rfl
  have hax' : ∀ i : ι, ξ i.1 '' axisSeg ⊆ φ i '' ball (0 : ℂ) (3 / 2) := fun i => by
    rw [← hax i]
    exact image_mono (axisSeg_subset_closedBall.trans (closedBall_subset_ball (by norm_num)))
  have hinside : ∀ i : ι, φ i '' ball (0 : ℂ) (3 / 2) ⊆ (⋃ l, range (a l))ᶜ := by
    rintro i _ ⟨z, hz, rfl⟩ hm
    rw [hunion] at hm
    rcases hm with hm | hm
    · exact (hsub (by norm_num) ⟨z, ball_subset_closedBall hz, rfl⟩).2 (Or.inr hm)
    obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    have hz2 : z ∈ closedBall (0 : ℂ) 2 :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))) hz
    rcases eq_or_ne j i with rfl | hji
    · rw [range_axisRound] at hj
      obtain ⟨z', hz', he⟩ := hj
      obtain rfl := (hφ j).injOn (hO j ((closedBall_subset_closedBall (by norm_num))
        (sphere_subset_closedBall hz'))) (hO j hz2) he
      exact absurd (mem_sphere.1 hz') (ne_of_lt (mem_ball.1 hz))
    · exact disjoint_left.1 (hDd j i hji)
        ((image_mono (closedBall_subset_closedBall (by norm_num))) (hround j hj)) ⟨z, hz2, rfl⟩
  -- the outside
  set Out : Set S := Gsᶜ \ ⋃ i : ι, φ i '' closedBall (0 : ℂ) (3 / 2)
  have hcl : ∀ i : ι, IsClosed (φ i '' closedBall (0 : ℂ) (3 / 2)) := fun i =>
    ((isCompact_closedBall _ _).image_of_continuousOn ((hφ i).contMDiffOn.continuousOn.mono
      ((closedBall_subset_closedBall (by norm_num)).trans (hO i)))).isClosed
  have hOuto : IsOpen Out := hGc.isOpen_compl.sdiff (isClosed_iUnion_of_finite hcl)
  have hOutc : IsPreconnected Out := by
    suffices h : ∀ t : Finset ι,
        IsPreconnected (Gsᶜ \ ⋃ i ∈ t, φ i '' closedBall (0 : ℂ) (3 / 2)) by
      have := h Finset.univ
      simpa [Out] using this
    intro t
    induction t using Finset.induction with
    | empty => simpa [Gs] using hG.isPreconnected_compl
    | @insert i t hit ih =>
      rw [Finset.set_biUnion_insert, union_comm, ← sdiff_sdiff]
      refine (hφ i).isPreconnected_diff_image_closedBall (by norm_num)
        (show (3 / 2 : ℝ) < 2 by norm_num) (ball_subset_closedBall.trans (hO i)) ih ?_
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨fun h => (hsub le_rfl ⟨z, ball_subset_closedBall hz, rfl⟩).2 (Or.inr h), fun h => ?_⟩
      obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (hDd j i fun e => hit (e ▸ hj))
        (image_mono (closedBall_subset_closedBall (by norm_num)) hm)
        ⟨z, ball_subset_closedBall hz, rfl⟩
  have hAout : A ⊆ Out := fun x hx => ⟨fun h => disjoint_left.1 hAG hx h, fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact (hsub (by norm_num) hi).2 (Or.inl hx)⟩
  have hOutF : Out ⊆ (⋃ l, range (a l))ᶜ := fun x hx hm => by
    rw [hunion] at hm
    rcases hm with hm | hm
    · exact hx.1 hm
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact hx.2 (mem_iUnion.2 ⟨i, hround i hi⟩)
  -- the components
  have hcomp : ∀ p ∉ ⋃ l, range (a l), (∃ i : ι, p ∈ φ i '' ball (0 : ℂ) (3 / 2)) ∨ p ∈ Out := by
    intro p hp
    by_cases h : ∃ i : ι, p ∈ φ i '' closedBall (0 : ℂ) (3 / 2)
    · obtain ⟨i, z, hz, rfl⟩ := h
      rcases (mem_closedBall.1 hz).eq_or_lt with he | hlt
      · refine absurd ?_ hp
        rw [hunion]
        exact Or.inr (mem_iUnion.2 ⟨i, (range_axisRound (φ i)).ge ⟨z, he, rfl⟩⟩)
      · exact .inl ⟨i, z, hlt, rfl⟩
    · refine .inr ⟨fun hG' => hp ?_, by simpa using h⟩
      rw [hunion]
      exact Or.inl hG'
  have hCin : ∀ (i : ι), ∀ p ∈ φ i '' ball (0 : ℂ) (3 / 2),
      connectedComponentIn (⋃ l, range (a l))ᶜ p = φ i '' ball (0 : ℂ) (3 / 2) := by
    intro i p hp
    have hbO : closedBall (0 : ℂ) (3 / 2) ⊆ O i :=
      (closedBall_subset_closedBall (by norm_num)).trans (hO i)
    refine INV.connectedComponentIn_eq_of_isOpen
      ((hφ i).isOpen_image isOpen_ball (ball_subset_closedBall.trans hbO))
      ((convex_ball _ _).isPreconnected.image _
        ((hφ i).contMDiffOn.continuousOn.mono (ball_subset_closedBall.trans hbO)))
      (hinside i) ?_ hp
    rintro x ⟨hx, hxF⟩
    obtain ⟨z, hz, rfl⟩ := (hcl i).closure_subset_iff.2 (image_mono ball_subset_closedBall) hx
    rcases (mem_closedBall.1 hz).eq_or_lt with he | hlt
    · refine absurd ?_ hxF
      rw [hunion]
      exact Or.inr (mem_iUnion.2 ⟨i, (range_axisRound (φ i)).ge ⟨z, he, rfl⟩⟩)
    · exact ⟨z, hlt, rfl⟩
  have hCout : ∀ p ∈ Out, connectedComponentIn (⋃ l, range (a l))ᶜ p = Out := by
    intro p hp
    refine INV.connectedComponentIn_eq_of_isOpen hOuto hOutc hOutF ?_ hp
    rintro x ⟨hx, hxF⟩
    rcases hcomp x hxF with ⟨i, hi⟩ | h
    · have hbo : IsOpen (φ i '' ball (0 : ℂ) (3 / 2)) := (hφ i).isOpen_image isOpen_ball
        (ball_subset_closedBall.trans ((closedBall_subset_closedBall (by norm_num)).trans (hO i)))
      obtain ⟨y, hy, hyOut⟩ := mem_closure_iff.1 hx _ hbo hi
      exact absurd (mem_iUnion.2 ⟨i, image_mono ball_subset_closedBall hy⟩) hyOut.2
    · exact h
  refine ⟨a, ⟨fun l => ?_, fun l l' hl => hγd (E.injective.ne hl), fun m => ?_, fun p hp => ?_⟩,
    disjoint_left.2 fun x hx => hOutF (hAout hx), fun i hi =>
      disjoint_left.2 fun x hx => hinside ⟨i, hi⟩ (hax' ⟨i, hi⟩ hx), fun l => ?_⟩
  · show Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ (E l))
    rcases E l with j | i
    · exact hG.isSmoothEmbedding j
    · exact isSmoothEmbedding_axisRound (hφ i) (hO i)
  · rcases eq_or_ne m i₀ with rfl | hm
    · exact hOutF (hAout hw₀)
    · exact hinside ⟨m, hm⟩ (hax' ⟨m, hm⟩ (hw m hm))
  · rcases hcomp p hp with ⟨i, hi⟩ | hp'
    · rw [hCin i p hi]
      refine ⟨i.1, hax' i (hw i.1 i.2), fun m hm => ?_⟩
      rcases eq_or_ne m i₀ with rfl | hm0
      · exact absurd (Or.inl hw₀) (hsub (by norm_num) (image_mono ball_subset_closedBall hm)).2
      · by_contra hne
        exact disjoint_left.1 (hDd ⟨m, hm0⟩ i fun e => hne (congrArg Subtype.val e))
          (image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
            (hax' ⟨m, hm0⟩ (hw m hm0)))
          (image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))) hm)
    · rw [hCout p hp']
      refine ⟨i₀, hAout hw₀, fun m hm => ?_⟩
      by_contra hne
      exact hm.2 (mem_iUnion.2 ⟨⟨m, hne⟩,
        image_mono ball_subset_closedBall (hax' ⟨m, hne⟩ (hw m hne))⟩)
  · show (∃ j, γ (E l) = G j) ∨ ∃ (φ : ℂ → S) (O : Set ℂ),
      BP.IsDisc φ O ∧ closedBall (0 : ℂ) 2 ⊆ O ∧ γ (E l) = axisRound φ
    rcases E l with j | i
    · exact .inl ⟨j, rfl⟩
    · exact .inr ⟨φ i, O i, hφ i, hO i, rfl⟩

section

open MOV Canon

variable {M : Canon.ClosedOrientedManifold 3} {k : ℕ}

/-- The last circles of an isotopy avoid what the isotopy avoids. -/
theorem disjoint_of_isotopy {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n n' : ℕ}
    {avoid : Set S} {γ : Fin n → Circle → S} {γ' : Fin n' → Circle → S}
    (h : IsSmoothCircleIsotopy avoid γ γ') : Disjoint avoid (⋃ j, range (γ' j)) := by
  obtain ⟨F, -, -, h1, h2⟩ := h
  refine disjoint_iUnion_right.2 fun j => ?_
  obtain ⟨i, hi⟩ := h1.symm.le (mem_range_self j)
  exact ((h2 1 (right_mem_Icc.2 zero_le_one)).1 i).2.symm.mono_right hi.symm.le

/-- The family for rerouting the axis `i`: it misses both systems of axes. -/
theorem exists_rerouteFamily (P : LinkPointed k) {U : Set M.carrier} {e : P.D.Surface → M.carrier}
    (he : Continuous e) (heU : ∀ x, e x ∈ U) {G : Fin P.D.genus → Circle → P.D.Surface}
    (hG : IsSystem ∅ G)
    (hGnull : ∀ j, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ U ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (G j u))
    {x y : Fin k → P.D.Surface} {ξ : Fin k → ℂ → P.D.Surface}
    (hξ : IsAxes x y (⋃ j, range (G j)) ξ) {i : Fin k} {ζ : ℂ → P.D.Surface}
    (hζ : IsAxes x y (⋃ j, range (G j)) (update ξ i ζ)) (hw : ∀ m, P.w m = x m ∨ P.w m = y m) :
    ∃ a : Fin P.D.d → Circle → P.D.Surface, INV.IsPointedFamily P.D.w a ∧
      IsAxes x y (⋃ j, range (a j)) ξ ∧ IsAxes x y (⋃ j, range (a j)) (update ξ i ζ) ∧
      ∀ j, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ U ∧
        ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (a j u) := by
  have hend : ∀ m, P.w m ∈ ξ m '' axisSeg := fun m => by
    rcases hw m with h | h
    · exact h ▸ hξ.left m ▸ ⟨_, ⟨-1, by norm_num, by simp⟩, rfl⟩
    · exact h ▸ hξ.right m ▸ ⟨_, ⟨1, by norm_num, by simp⟩, rfl⟩
  have hci : ∀ {ψ : ℂ → P.D.Surface}, (∃ O, BP.IsDisc ψ O ∧ axisSeg ⊆ O) →
      IsClosed (ψ '' axisSeg) := fun ⟨_, h1, h2⟩ => (isCompact_image_axisSeg h1 h2).isClosed
  have hzi : ∃ O, BP.IsDisc ζ O ∧ axisSeg ⊆ O := by simpa using hζ.isDisc i
  obtain ⟨a, ha, hAa, hother, hkind⟩ := exists_isPointedFamily_rounds
    (P.D.d_add_one.trans (by rw [P.k_eq])) hG (w := P.w) i (fun m _ => hξ.isDisc m)
    (fun m _ m' _ hne => hξ.disjoint hne) (fun m _ => hξ.avoids m) (fun m _ => hend m)
    (A := ξ i '' axisSeg ∪ ζ '' axisSeg) ((hci (hξ.isDisc i)).union (hci hzi)) (Or.inl (hend i))
    (fun m hm => disjoint_union_left.2 ⟨hξ.disjoint hm.symm, by
      simpa [hm] using hζ.disjoint hm.symm⟩)
    (disjoint_union_left.2 ⟨hξ.avoids i, by simpa using hζ.avoids i⟩)
  obtain ⟨hAξ, hAζ⟩ := disjoint_union_left.1 hAa
  choose σ hσ using fun m => show ∃ m', P.w m' = P.D.w m from P.range_w.ge (mem_range_self m)
  have hσb : Bijective σ := (Fintype.bijective_iff_injective_and_card σ).2
    ⟨fun m m' e => P.D.w_injective (by rw [← hσ m, e, hσ m']), by simp [P.k_eq]⟩
  have ha' : INV.IsPointedFamily P.D.w a := by
    have h := ha.comp_equiv (Equiv.ofBijective σ hσb)
    rwa [show P.w ∘ Equiv.ofBijective σ hσb = P.D.w from funext hσ] at h
  refine ⟨a, ha', ⟨hξ.isDisc, hξ.left, hξ.right, hξ.disjoint, fun m => ?_⟩,
    ⟨hζ.isDisc, hζ.left, hζ.right, hζ.disjoint, fun m => ?_⟩, fun j => ?_⟩
  · rcases eq_or_ne m i with rfl | hm
    exacts [hAξ, hother m hm]
  · rcases eq_or_ne m i with rfl | hm
    · simpa using hAζ
    · simpa [hm] using hother m hm
  · rcases hkind j with ⟨j', hj⟩ | ⟨φ, O, hφ, hO, hj⟩
    · rw [hj]; exact hGnull j'
    · have hmem : ∀ ζ : closedBall (0 : ℂ) 1, (3 / 2 : ℝ) • (ζ : ℂ) ∈ O := fun ζ => hO (by
        have h1 : ‖(ζ : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 ζ.2
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith)
      refine ⟨⟨fun ζ => e (φ ((3 / 2 : ℝ) • (ζ : ℂ))), he.comp
        (hφ.contMDiffOn.continuousOn.comp_continuous
          (continuous_subtype_val.const_smul (3 / 2 : ℝ)) hmem)⟩, ?_, fun ζ u hu => ?_⟩
      · rintro _ ⟨ζ, rfl⟩
        exact heU _
      · rw [hj]
        exact congrArg (fun z : ℂ => e (φ ((3 / 2 : ℝ) • z))) hu

end

end FloerAnalysis.Link

end
