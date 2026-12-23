/-
A diagram whose families slide to small circles round basepoints is joined to a free tower.
-/
import Canon.Lemmas.FloerAnalysis.INV.FamilyDiagrams
import Canon.Lemmas.FloerAnalysis.INV.RoundCircles
import Canon.Lemmas.FloerAnalysis.INV.StabilisedAdmissible
import Canon.Lemmas.FloerAnalysis.MOV.DiagramsJoined

/-!
# Free towers from small circles round the basepoints

Let a base diagram have the surface of a diagram `D`, some of its basepoints and some circles.
Free stabilisations in discs round further basepoints build a tower over it.  If slides of the
families of `D` end in the circles of the base and in circles round these basepoints inside
small open sets, then isotopies there end at the top of the tower, so `D` is joined to it by
admissible moves as soon as the base is admissible.

## Main results

* `FloerAnalysis.INV.exists_tower`: the tower.
* `FloerAnalysis.INV.exists_isotopy_to_discs`: small circles round the basepoints in the position
  of free stabilisations.
* `FloerAnalysis.INV.exists_tower_joined`: the diagram is joined to the tower.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.INV

variable {D E₀ : PointedDiagram} {ι : Type*}

/-- One more free stabilisation, in a disc given on the surface of `D`. -/
theorem exists_tower_step {E : PointedDiagram}
    (φ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ E.Surface) (hT : IsFreeTower E₀ E) (hE : E.IsAdmissible)
    {W : Set D.Surface} {L U : Set (Set D.Surface)} (hw : range E.w = φ '' W)
    (hl : range (range ∘ E.lower) = image φ '' L) (hu : range (range ∘ E.upper) = image φ '' U)
    {ψ : ℂ → D.Surface} {O : Set ℂ} (hψ : BP.IsDisc ψ O) (hO : closedBall (0 : ℂ) 2 ⊆ O)
    (hd : Disjoint (ψ '' closedBall 0 2) (W ∪ ⋃₀ L ∪ ⋃₀ U)) :
    ∃ (E' : PointedDiagram) (φ' : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ E'.Surface),
      IsFreeTower E₀ E' ∧ E'.IsAdmissible ∧ range E'.w = φ' '' insert (ψ 0) W ∧
      range (range ∘ E'.lower) =
        image φ' '' insert (range (BP.discCircle ψ (-(1 / 2)))) L ∧
      range (range ∘ E'.upper) = image φ' '' insert (range (BP.discCircle ψ (1 / 2))) U := by
  set φr := MOV.realDiffeomorph φ
  have hdisc : BP.IsDisc (φ ∘ ψ) O :=
    ⟨hψ.isOpen, φr.contMDiff.comp_contMDiffOn hψ.contMDiffOn,
      fun x hx y hy h => hψ.injOn hx hy (φ.injective h), fun z hz =>
      BP.det_mfderiv_comp_pos (f := ψ) (g := φ) (hψ.mdifferentiableAt hz)
        (φr.contMDiff.mdifferentiable (by simp) _) (hψ.det_pos z hz)
        (BP.det_mfderiv_pos_of_complex (φ.contMDiff.mdifferentiable (by simp) _)
          (φ.mfderivToContinuousLinearEquiv (by simp) _).injective)⟩
  have hset : ∀ {n : ℕ} (c : Fin n → Circle → E.Surface) (S : Set (Set D.Surface)),
      range (range ∘ c) = image φ '' S → (⋃ i, range (c i)) = φ '' ⋃₀ S := fun c S h => by
    rw [image_sUnion, ← h, sUnion_range]
    rfl
  have hfree : BP.IsFreeDisc E ∅ (φ (ψ 0)) (φ ∘ ψ) O := by
    refine ⟨finite_empty, hdisc, hO, rfl, ?_⟩
    rw [image_comp, BP.obstacles, hset _ L hl, hset _ U hu, hw, ← image_union, ← image_union,
      empty_sdiff, union_empty]
    exact disjoint_image_of_injective φ.injective (hd.mono_right (by
      rintro x ((hx | hx) | hx)
      exacts [Or.inl (Or.inr hx), Or.inr hx, Or.inl (Or.inl hx)]))
  refine ⟨hfree.stabilised, φ, hT.tail ⟨_, _, _, hfree, Diffeomorph.refl 𝓘(ℝ, ℂ) _ ∞,
    ?_, image_empty _⟩, isAdmissible_stabilised hfree hE, ?_, ?_, ?_⟩
  · exact ⟨MOV.isOrientationPreservingOn_refl _, rfl, rfl, image_id _⟩
  · rw [image_insert_eq, hfree.range_w, hw]
    rfl
  · rw [image_insert_eq, hfree.range_lower, hl, ← range_comp]
    rfl
  · rw [image_insert_eq, hfree.range_upper, hu, ← range_comp]
    rfl

/-- **The tower.**  Free stabilisations of the base in disjoint discs off what it has. -/
theorem exists_tower (φ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ E₀.Surface) (hE : E₀.IsAdmissible)
    {W : Set D.Surface} {L U : Set (Set D.Surface)} (hw : range E₀.w = φ '' W)
    (hl : range (range ∘ E₀.lower) = image φ '' L) (hu : range (range ∘ E₀.upper) = image φ '' U)
    {ψ : ι → ℂ → D.Surface} {O : ι → Set ℂ} (s : Finset ι)
    (hψ : ∀ i ∈ s, BP.IsDisc (ψ i) (O i) ∧ closedBall (0 : ℂ) 2 ⊆ O i)
    (hdis : (s : Set ι).Pairwise fun i j =>
      Disjoint (ψ i '' closedBall 0 2) (ψ j '' closedBall 0 2))
    (hd : ∀ i ∈ s, Disjoint (ψ i '' closedBall 0 2) (W ∪ ⋃₀ L ∪ ⋃₀ U)) :
    ∃ (E : PointedDiagram) (φ' : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ E.Surface),
      IsFreeTower E₀ E ∧ E.IsAdmissible ∧
      range E.w = φ' '' (W ∪ (fun i => ψ i 0) '' s) ∧
      range (range ∘ E.lower) =
        image φ' '' (L ∪ (fun i => range (BP.discCircle (ψ i) (-(1 / 2)))) '' s) ∧
      range (range ∘ E.upper) =
        image φ' '' (U ∪ (fun i => range (BP.discCircle (ψ i) (1 / 2))) '' s) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨E₀, φ, .refl, hE, by simpa using hw, by simpa using hl, by simpa using hu⟩
  | insert j s hj ih =>
    rw [Finset.coe_insert] at hdis
    obtain ⟨E, φ', hT, hEa, hw', hl', hu'⟩ := ih (fun i hi => hψ i (Finset.mem_insert_of_mem hi))
      (hdis.mono (subset_insert _ _)) fun i hi => hd i (Finset.mem_insert_of_mem hi)
    obtain ⟨hψj, hOj⟩ := hψ j (Finset.mem_insert_self _ _)
    have hne : ∀ i ∈ s, Disjoint (ψ j '' closedBall 0 2) (ψ i '' closedBall 0 2) := fun i hi =>
      hdis (mem_insert _ _) (mem_insert_of_mem _ hi) fun h => hj (h ▸ hi)
    have hcirc : ∀ c : ℂ, ‖c‖ = 1 / 2 → ∀ i ∈ s,
        range (BP.discCircle (ψ i) c) ⊆ ψ i '' closedBall 0 2 := fun c hc i _ => by
      rw [BP.range_discCircle]
      exact image_mono (BP.ball_half_subset hc).2.1
    obtain ⟨E', φ'', hT', hE', hw'', hl'', hu''⟩ := exists_tower_step φ' hT hEa hw' hl' hu' hψj hOj
      (disjoint_left.2 fun x hx hx' => by
        rcases hx' with ((h | ⟨i, hi, rfl⟩) | ⟨t, ht, hxt⟩) | ⟨t, ht, hxt⟩
        · exact disjoint_left.1 (hd j (Finset.mem_insert_self _ _)) hx (Or.inl (Or.inl h))
        · exact disjoint_left.1 (hne i hi) hx
            (mem_image_of_mem _ (mem_closedBall_self zero_le_two))
        · rcases ht with ht | ⟨i, hi, rfl⟩
          · exact disjoint_left.1 (hd j (Finset.mem_insert_self _ _)) hx
              (Or.inl (Or.inr ⟨t, ht, hxt⟩))
          · exact disjoint_left.1 (hne i hi) hx (hcirc _ (by simp) i hi hxt)
        · rcases ht with ht | ⟨i, hi, rfl⟩
          · exact disjoint_left.1 (hd j (Finset.mem_insert_self _ _)) hx
              (Or.inr ⟨t, ht, hxt⟩)
          · exact disjoint_left.1 (hne i hi) hx (hcirc _ (by simp) i hi hxt))
    refine ⟨E', φ'', hT', hE', ?_, ?_, ?_⟩
    · rw [hw'', Finset.coe_insert, image_insert_eq (a := j), union_insert]
    · rw [hl'', Finset.coe_insert, image_insert_eq (a := j), union_insert]
    · rw [hu'', Finset.coe_insert, image_insert_eq (a := j), union_insert]

/-- **Isotopy into the discs.**  Circles in open sets round basepoints, each the unit circle of a
disc centred there, are isotopic off the basepoints, the other circles standing still, to the
circles of radius one about the points `c` in discs given in these open sets. -/
theorem exists_isotopy_to_discs {g m : ℕ} {f : Fin m → Fin D.k}
    {e : Fin g ⊕ Fin m ≃ Fin D.d} {a a' : Fin D.d → Circle → D.Surface}
    (ha' : IsPointedFamily D.w a')
    (hkeep : ∀ i, range (a' (e (.inl i))) = range (a (e (.inl i))))
    {U : Fin m → Set D.Surface} (hUdis : Pairwise fun i j => Disjoint (U i) (U j))
    (hUw : ∀ j l, D.w l ∈ U j → l = f j)
    (hUa : ∀ i j, Disjoint (range (a (e (.inl i)))) (U j))
    {ψ : Fin m → ℂ → D.Surface} {O : Fin m → Set ℂ}
    (hψ : ∀ j, BP.IsDisc (ψ j) (O j) ∧ closedBall (0 : ℂ) 2 ⊆ O j ∧ ψ j 0 = D.w (f j) ∧
      ψ j '' closedBall 0 2 ⊆ U j)
    (hχ : ∀ j, ∃ χ P, BP.IsDisc χ P ∧ closedBall (0 : ℂ) 2 ⊆ P ∧ χ 0 = D.w (f j) ∧
      χ '' closedBall 0 2 ⊆ U j ∧ range (a' (e (.inr j))) = χ '' sphere 0 1)
    {c : ℂ} (hc : ‖c‖ < 1) :
    ∃ a'' : Fin D.d → Circle → D.Surface, IsSmoothCircleIsotopy (range D.w) a' a'' ∧
      range (range ∘ a'') = (range fun i => range (a (e (.inl i)))) ∪
        range fun j => range (BP.discCircle (ψ j) c) := by
  set T : Fin g ⊕ Fin m → Circle → D.Surface :=
    Sum.elim (fun i => a' (e (.inl i))) fun j => BP.discCircle (ψ j) c with hT
  set V : Fin g ⊕ Fin m → Set D.Surface :=
    Sum.elim (fun i => range (a (e (.inl i)))) fun j => U j \ {ψ j 0} with hV
  refine ⟨fun l => T (e.symm l), IsCircleMove.glue (V := fun l => V (e.symm l)) (fun l => ?_)
    (fun l l' hl => ?_) fun l => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective l
    simp only [Equiv.symm_apply_apply]
    rcases x with i | j
    · exact isCircleMove_refl (ha'.isSmoothEmbedding _) (hkeep i).subset
    · obtain ⟨h1, h2, h3, h4⟩ := hψ j
      obtain ⟨χ, P, k1, k2, k3, k4, k5⟩ := hχ j
      exact (isCircleMove_discs h1 h2 k1 k2 (h3.trans k3.symm) h4 k4 hc).congr
        (by rw [k5, BP.range_discCircle]) rfl
  · have hne : e.symm l ≠ e.symm l' := e.symm.injective.ne hl
    show Disjoint (V (e.symm l)) (V (e.symm l'))
    revert hne
    rcases e.symm l with i | j <;> rcases e.symm l' with i' | j' <;> intro hne
    · simp only [hV, Sum.elim_inl, ← hkeep]
      exact ha'.disjoint fun h => hne (e.injective h)
    · exact (hUa i j').mono_right sdiff_subset
    · exact ((hUa i' j).mono_right sdiff_subset).symm
    · exact (hUdis fun h => hne (congrArg Sum.inr h)).mono sdiff_subset sdiff_subset
  · rcases e.symm l with i | j
    · simp only [hV, Sum.elim_inl, ← hkeep]
      exact disjoint_left.2 fun x hx ⟨k, hk⟩ => ha'.notMem k (hk ▸ mem_iUnion.2 ⟨_, hx⟩)
    · refine disjoint_left.2 ?_
      rintro _ hx ⟨k, rfl⟩
      exact hx.2 (by rw [hUw j k hx.1, mem_singleton_iff, (hψ j).2.2.1])
  · rw [show (range ∘ fun l => T (e.symm l)) = (range ∘ T) ∘ e.symm from rfl,
      e.symm.surjective.range_comp]
    simp only [hT, Sum.comp_elim, Sum.elim_range]
    exact congrArg (· ∪ _) (congrArg range (funext hkeep))

/-- **The diagram is joined to the tower.** -/
theorem exists_tower_joined (hD : D.IsAdmissible) (φ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ E₀.Surface)
    (hE : E₀.IsAdmissible) {W : Set D.Surface} {L U : Set (Set D.Surface)}
    (hw : range E₀.w = φ '' W) (hl : range (range ∘ E₀.lower) = image φ '' L)
    (hu : range (range ∘ E₀.upper) = image φ '' U) {ψ : ι → ℂ → D.Surface} {O : ι → Set ℂ}
    (s : Finset ι) (hψ : ∀ i ∈ s, BP.IsDisc (ψ i) (O i) ∧ closedBall (0 : ℂ) 2 ⊆ O i)
    (hdis : (s : Set ι).Pairwise fun i j =>
      Disjoint (ψ i '' closedBall 0 2) (ψ j '' closedBall 0 2))
    (hd : ∀ i ∈ s, Disjoint (ψ i '' closedBall 0 2) (W ∪ ⋃₀ L ∪ ⋃₀ U))
    (hW : range D.w = W ∪ (fun i => ψ i 0) '' s)
    {a' a'' b' b'' : Fin D.d → Circle → D.Surface}
    (ha : Relation.ReflTransGen (IsFamilyStep D.w) D.lower a')
    (hb : Relation.ReflTransGen (IsFamilyStep D.w) D.upper b')
    (ha'' : IsSmoothCircleIsotopy (range D.w) a' a'')
    (hb'' : IsSmoothCircleIsotopy (range D.w) b' b'')
    (hal : range (range ∘ a'') = L ∪ (fun i => range (BP.discCircle (ψ i) (-(1 / 2)))) '' s)
    (hbu : range (range ∘ b'') = U ∪ (fun i => range (BP.discCircle (ψ i) (1 / 2))) '' s) :
    ∃ F, IsFreeTower E₀ F ∧ F.k = D.k ∧ D.AreJoinedByAdmissibleMoves ∅ F ∅ := by
  obtain ⟨E, φ', hT, hEa, hw', hl', hu'⟩ := exists_tower φ hE hw hl hu s hψ hdis hd
  rw [← hW] at hw'
  have hk : E.k = D.k := by
    have h := congrArg Set.ncard hw'
    rwa [← range_comp, ncard_range_of_injective E.w_injective,
      ncard_range_of_injective ((EquivLike.injective φ').comp D.w_injective), Nat.card_fin,
      Nat.card_fin] at h
  rw [← hal] at hl'
  rw [← hbu] at hu'
  obtain ⟨a₁, h₁, hiso, hj⟩ := exists_goodPair_of_steps (isGoodPair_self hD) ha hb
  refine ⟨E, hT, hk, MOV.areJoined_trans (D' := h₁.diagram) (z' := ∅) hj
    (MOV.areJoined_of_isMove h₁.isAdmissible hEa
      (.inr (.inl ⟨φ', hw'.symm, image_empty _, ?_, ?_⟩)))⟩
  · obtain ⟨F, hF, h0, h1, ht⟩ := MOV.isSmoothCircleIsotopy_map
      (MOV.isSmoothCircleIsotopy_trans (MOV.isSmoothCircleIsotopy_symm hiso) ha'')
      (MOV.realDiffeomorph φ')
    rw [union_empty, hw']
    refine ⟨F, hF, h0, h1.trans ?_, ht⟩
    rw [hl', ← range_comp]
    exact congrArg range (funext fun i => range_comp _ _)
  · obtain ⟨F, hF, h0, h1, ht⟩ := MOV.isSmoothCircleIsotopy_map hb''
      (MOV.realDiffeomorph φ')
    rw [union_empty, hw']
    refine ⟨F, hF, h0, h1.trans ?_, ht⟩
    rw [hu', ← range_comp]
    exact congrArg range (funext fun i => range_comp _ _)

end FloerAnalysis.INV

end
