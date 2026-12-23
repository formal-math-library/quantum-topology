/-
Tower models on first stages whose sockets carry storeys with witnesses.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.StoreyEmbedding
import Canon.Lemmas.DiscEmbedding.Tower.RootPieces
import Canon.Lemmas.DiscEmbedding.Tower.RootRooms

/-!
# Tower models on first stages

Let a node step be given and let the first stages of finitely many discs have thin embedded models
of a stage with halved children.  If the sockets of the stages carry storeys with compact
witnesses, disjoint off the circles, that the double point loops of their caps die, then the
children get rooms and states off thin models, so each disc gets an extension step, good first
blocks and a map of their model.  The maps are disjoint, over the circles they are thin fibres,
and elsewhere they avoid the base and any given compact set off stages, storeys and witnesses.

## Main results

* `DiscEmbedding.exists_towerModels_of_witnesses`: the models.
-/

open Set Metric Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

attribute [local instance] ChartedPattern.finite BingWhitehead.Tower.finite

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [T2Space M]
  [IsManifold (𝓡∂ 4) ∞ M]

/-- The model of a stage with `n` punctured tori and halved children. -/
private abbrev stageDom (n : ℕ) : Set (ℂ × ℂ) :=
  blockDom (cellRadius []) (topRadius []) (rootHandle n)

/-- **Tower models from witnessed storeys.** -/
theorem exists_towerModels_of_witnesses (hN : IsNodeStep M) {ι : Type} [Finite ι] {n : ι → ℕ}
    {X K : Set M} (hX : IsClosed X) (hK : IsCompact K) {St : ι → Set M}
    (hSt : ∀ i, IsCompact (St i)) (hKSt : Disjoint K (⋃ i, St i))
    {C : (Σ i, Fin (n i) × Bool) → ℂ × ℂ → M} (hC : ∀ c, IsTube (𝓡∂ 4) circlePeriods (C c))
    {m : (Σ i, Fin (n i) × Bool) → ℕ}
    {P : (Σ i, Fin (n i) × Bool) → Set (Σ ι : Type, PlumbedDiscs (𝓡∂ 4) M ι)}
    {S E : (Σ i, Fin (n i) × Bool) → Set M} (hm : ∀ c, 6 ≤ m c)
    (hS : ∀ c, IsStorey (𝓡∂ 4) (⋃ _ : Unit, range fun s : ℝ => C c ((s : ℂ), 0))
      (fun _ : Unit => C c) (m c) (P c) (S c))
    (hSX : ∀ c, S c ∩ (X ∪ ⋃ i, St i) = range fun s : ℝ => C c ((s : ℂ), 0))
    (hE : ∀ c, IsCompact (E c) ∧ E c ⊆ (𝓡∂ 4).interior M ∧
      Disjoint (E c) ((X ∪ ⋃ i, St i) ∪ storeyBody (P c) (S c)))
    (hKW : ∀ c, Disjoint K (S c ∪ E c))
    (hloop : ∀ c W, IsOpen W → E c ⊆ W → W ⊆ (𝓡∂ 4).interior M →
      ∀ d ∈ P c, d.2.HasNullDoubleLoops W)
    (hsep : ∀ c d, c ≠ d → S c ∩ S d ⊆ X ∪ ⋃ i, St i ∧ Disjoint (E c) (S d ∪ E d))
    (hside : ∃ r > (0 : ℝ), ∀ c z w, |z.im| < r → ‖w‖ < r →
      (C c (z, w) ∈ X ∪ ⋃ i, St i → w.re ≤ 0) ∧ ∀ d, d ≠ c → (C c (z, w) ∈ S d → w.re ≤ 0) ∧
        ∀ z' w', |z'.im| < r → ‖w'‖ < r → C c (z, w) = C d (z', w') → 0 < w.re → w'.re ≤ 0)
    {D : ι → ℂ × ℂ → M}
    (hmodel : ∃ a > (0 : ℝ), ∀ U, IsOpen U → (⋃ i, St i) ⊆ U → ∀ ε₀ > (0 : ℝ),
      ∃ ε ∈ Ioo 0 ε₀, ∃ (η : ℝ) (ψ : ι → ℂ × ℂ → M) (ζ ν : (Σ i, Fin (n i) × Bool) → ℝ),
        (0 < η ∧ η ≤ ε) ∧
        (∀ i, ContinuousOn (ψ i) (stageDom (n i)) ∧ InjOn (ψ i) (stageDom (n i)) ∧
          MapsTo (ψ i) (stageDom (n i)) (U ∩ (𝓡∂ 4).interior M) ∧
          (∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ ≤ topRadius [] → ψ i (z, w) = D i (z, η • w)) ∧
          ∀ y ∈ stageDom (n i), ψ i y ∈ X → ‖y.1‖ = 1) ∧
        (Pairwise fun i j => Disjoint (ψ i '' stageDom (n i)) (ψ j '' stageDom (n j))) ∧
        (∀ c, 0 < ζ c ∧ ζ c * topRadius [] ≤ ε ∧ |ν c| = 1) ∧
        (∀ c s w, ‖w‖ ≤ topRadius [] →
          ψ c.1 (longMap (cellRadius []) (rootHandle (n c.1) c.2) (edgePoint s w)) =
            stateCollar (shiftCircle (C c) ε) (ζ c) s 0 (StageEmbedding.stageFibre (ν c) w)) ∧
        ∀ c z w, |z.im| ≤ a → ‖w‖ ≤ a → C c (z, w) ∈ ⋃ i, ψ i '' stageDom (n i) → w.re ≤ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (η : ℝ) (G : ι → List Bool → (ℂ × ℂ → ℂ × ℂ) → Set (ℂ × ℂ) → Prop)
      (R : ι → ∀ k, RootPiece k) (κ : ι → ℂ × ℂ → M),
      (0 < η ∧ η ≤ δ) ∧ (∀ i, IsExtensionStep (G i)) ∧ (∀ i k, (R i k).IsGood (G i)) ∧
      (∀ i, ContinuousOn (κ i) (R i rootChambers).model) ∧
      (∀ i, InjOn (κ i) (R i rootChambers).model) ∧
      (∀ i, MapsTo (κ i) (R i rootChambers).model ((𝓡∂ 4).interior M)) ∧
      (Pairwise fun i j =>
        Disjoint (κ i '' (R i rootChambers).model) (κ j '' (R j rootChambers).model)) ∧
      (∀ i, ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ ≤ 5 / 12 → κ i (z, w) = D i (z, η • w)) ∧
      ∀ i, ∀ y ∈ (R i rootChambers).model, κ i y ∈ X ∪ K → ‖y.1‖ = 1 := by
  classical
  set X₀ := X ∪ ⋃ i, St i with hX₀
  have hX₀c : IsClosed X₀ := hX.union (isClosed_iUnion_of_finite fun i => (hSt i).isClosed)
  have hr : 0 < cellRadius [] := cellRadius_pos []
  have hcore : ∀ c (s : ℝ), C c ((s : ℂ), 0) ∈ S c := fun c s =>
    ((hSX c).superset ⟨s, rfl⟩).1
  -- `K` joins the base
  choose b hb hKb using fun c => (hC c).exists_circle_mem hK.isClosed.isOpen_compl fun s h =>
    disjoint_left.1 (hKW c) h (Or.inl (hcore c s))
  choose δc hδc hcol using fun c => (hS c).exists_collar (fun _ => hC c) ()
  obtain ⟨r, hr0, hside⟩ := hside
  obtain ⟨a, ha, hmodel⟩ := hmodel
  obtain ⟨r', hr', hball⟩ := Metric.eventually_nhds_iff.1
    (((Filter.eventually_all.2 fun c => (eventually_lt_nhds (hb c)).and
      (eventually_lt_nhds (hδc c))).and
      ((eventually_lt_nhds hr0).and (eventually_lt_nhds ha))) :
      ∀ᶠ x in 𝓝 (0 : ℝ), (∀ c, x < b c ∧ x < δc c) ∧ x < r ∧ x < a)
  set ρ := r' / 2 with hρ
  have hρ0 : 0 < ρ := half_pos hr'
  obtain ⟨hρc, hρr, hρa⟩ := hball (show dist ρ 0 < r' by
    rw [dist_zero_right, Real.norm_of_nonneg hρ0.le]; exact half_lt_self hr')
  obtain ⟨ε₁, hε₁, hrooms⟩ := exists_rootRooms (hX₀c.union hK.isClosed) hC hm hS
    (fun c => by rw [inter_union_distrib_left, hSX c, union_eq_left]
                 exact fun y hy => absurd (Or.inl hy.1) (disjoint_left.1 (hKW c) hy.2))
    (fun c => ⟨(hE c).1, (hE c).2.1, disjoint_union_right.2 ⟨disjoint_union_right.2
      ⟨(hE c).2.2.mono_right subset_union_left,
        ((hKW c).mono_right subset_union_right).symm⟩,
      (hE c).2.2.mono_right subset_union_right⟩⟩)
    hloop (fun c d h => ⟨(hsep c d h).1.trans subset_union_left, (hsep c d h).2⟩)
    ⟨ρ, hρ0, fun c z w hz hw => ⟨fun h => h.elim
      ((hside c z w (hz.trans hρr) (hw.trans hρr)).1)
      fun h => absurd h (hKb c z w (hz.trans (hρc c).1) (hw.trans (hρc c).1)),
      fun d hd => ⟨((hside c z w (hz.trans hρr) (hw.trans hρr)).2 d hd).1,
        fun z' w' hz' hw' => ((hside c z w (hz.trans hρr) (hw.trans hρr)).2 d hd).2 z' w'
          (hz'.trans hρr) (hw'.trans hρr)⟩⟩⟩
  -- the models avoid `K`, the witnesses and all of the storeys but their collars
  let V : (Σ i, Fin (n i) × Bool) → Set M := fun c =>
    C c '' {p | |p.1.im| < ρ ∧ ‖p.2‖ < ρ}
  have hV : ∀ c, IsOpen (V c) := fun c => (hC c).isOpen_image
    ((isOpen_lt ((continuous_abs.comp Complex.continuous_im).comp continuous_fst)
      continuous_const).inter (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const))
  set U := (K ∪ (⋃ c, E c) ∪ ⋃ c, S c \ V c)ᶜ with hUdef
  have hU : IsOpen U := ((hK.isClosed.union (isClosed_iUnion_of_finite fun c =>
    (hE c).1.isClosed)).union (isClosed_iUnion_of_finite fun c =>
      ((hS c).isCompact.diff (hV c)).isClosed)).isOpen_compl
  have hStU : (⋃ i, St i) ⊆ U := fun y hy => by
    rintro ((h | h) | h)
    · exact disjoint_left.1 hKSt h hy
    · obtain ⟨c, hc⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hE c).2.2 hc (Or.inl (Or.inr hy))
    · obtain ⟨c, hc, hcV⟩ := mem_iUnion.1 h
      obtain ⟨s, hs⟩ := (hSX c).subset ⟨hc, Or.inr hy⟩
      exact hcV ⟨((s : ℂ), 0), ⟨by simpa using hρ0, by simpa using hρ0⟩, hs⟩
  obtain ⟨ε, hε, η, ψ, ζ, ν, hη, hψ, hψd, hζ, hread, hlevel⟩ :=
    hmodel U hU hStU (min (min ε₁ δ) (ρ / 3)) (by positivity)
  simp only [mem_Ioo, lt_min_iff] at hε
  set I := ⋃ i, ψ i '' stageDom (n i) with hI
  have hIc : IsCompact I := isCompact_iUnion fun i =>
    (isCompact_blockDom hr fun c => (isLevelled_rootHandle c).isHandleMap).image_of_continuousOn
      (hψ i).1
  have hIU : ∀ y ∈ I, y ∈ U ∧ y ∈ (𝓡∂ 4).interior M := fun y hy => by
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hy
    exact (hψ i).2.2.1 hz
  have hedge : ∀ i (c : Fin (n i) × Bool), ∀ q ∈ edge (topRadius []),
      longMap (cellRadius []) (rootHandle (n i) c) q ∈ stageDom (n i) := fun i c q hq => by
    rw [stageDom, ← blockDom_rootHandles (n := n i) (k := 0) rfl]
    exact (rootHandles (n i) 0).longMap_mem_blockDom hr (cellRadius_lt_topRadius []).le ⟨(), c⟩ hq
  have hT : topRadius [true] = topRadius [] := topRadius_cons_true []
  obtain ⟨Y, hY, hYd, hstate⟩ := hrooms ε ⟨hε.1, hε.2.1.1⟩ I hIc
    (fun c => disjoint_left.2 fun y hy hyE =>
      (hIU y hy).1 (Or.inl (Or.inr (mem_iUnion.2 ⟨c, hyE⟩))))
    (fun c y ⟨hy, hyS⟩ => by
      obtain ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩ : y ∈ V c := by
        by_contra h
        exact (hIU y hy).1 (Or.inr (mem_iUnion.2 ⟨c, hyS, h⟩))
      obtain ⟨hzi, hwi, hwr⟩ := hcol c z w (hz.trans (hρc c).2) (hw.trans (hρc c).2) hyS
      refine ⟨z.re, w.re, ⟨hwr, hlevel c z w (hz.trans hρa).le (hw.trans hρa).le hy⟩,
        congrArg (C c) (Prod.ext (Complex.ext rfl (by simpa using hzi.symm))
          (Complex.ext rfl (by simpa using hwi.symm)))⟩)
    (fun c z w hz hw h => hlevel c z w (hz.trans (by linarith [hε.2.2, hρa]))
      (hw.trans (by linarith [hε.2.2, hρa])) h)
    (topRadius [true])
    (fun c z => ψ c.1 (longMap (cellRadius []) (rootHandle (n c.1) c.2) z)) ζ ν
    (fun c => by rw [hT]; exact hζ c)
    fun c s w hw => ⟨hread c s w (hT ▸ hw), mem_iUnion.2 ⟨c.1,
      mem_image_of_mem _ (hedge _ _ _ (edgePoint_mem (hT ▸ hw)))⟩⟩
  choose G R κ hG hR hκc hκi hκint hκ using fun i => exists_rootPieces hN (hψ i).1 (hψ i).2.1
    (fun z hz => ((hψ i).2.2.1 hz).2) (fun c => (hY ⟨i, c⟩).1)
    (fun c y hy => ((hY ⟨i, c⟩).2 hy).1)
    (fun c d h => hYd fun e => h (by simpa using e))
    (fun c => disjoint_left.2 fun y hy hy' =>
      ((hY ⟨i, c⟩).2 hy).2 (Or.inr (mem_iUnion.2 ⟨i, hy'⟩)))
    fun c => hstate ⟨i, c⟩
  refine ⟨η, G, R, κ, ⟨hη.1, hη.2.trans hε.2.1.2.le⟩, hG, hR, hκc, hκi, hκint, fun i j hij => ?_,
    fun i z w hz hw => ?_, fun i y hy hyX => ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', he⟩
    rcases hκ i y hy with ⟨hz, hκy⟩ | ⟨-, hκy⟩ <;>
      rcases hκ j y' hy' with ⟨hz', hκy'⟩ | ⟨-, hκy'⟩
    · exact disjoint_left.1 (hψd hij) ⟨y, hz, hκy.symm⟩ ⟨y', hz', hκy'.symm.trans he⟩
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hκy'
      exact ((hY ⟨j, c⟩).2 hc).2 (Or.inr (mem_iUnion.2 ⟨i, y, hz, hκy.symm.trans he.symm⟩))
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hκy
      exact ((hY ⟨i, c⟩).2 hc).2 (Or.inr (mem_iUnion.2 ⟨j, y', hz', hκy'.symm.trans he⟩))
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hκy
      obtain ⟨d, hd⟩ := mem_iUnion.1 hκy'
      exact disjoint_left.1 (hYd fun e => hij (congrArg Sigma.fst e : i = j)) hc (he ▸ hd)
  · have hmem : (z, w) ∈ (R i rootChambers).model := Or.inl ⟨⟨hz.le, hw⟩, fun h => by
      obtain ⟨c, q, hq, he⟩ := mem_iUnion.1 h
      have h1 : ‖(z, w).1‖ < 1 :=
        he ▸ (((R i rootChambers).handles.isHandleMap c).isLong hr).mapsTo_open hq
      exact h1.ne hz⟩
    rcases hκ i _ hmem with ⟨-, h⟩ | ⟨h, -⟩
    · rw [h]
      exact (hψ i).2.2.2.1 z w hz (hw.trans (by norm_num [topRadius, sheetRadius, levelAt]))
    · exact absurd hz h.ne
  · rcases hκ i y hy with ⟨hz, h⟩ | ⟨-, h⟩
    · rw [h] at hyX
      exact (hψ i).2.2.2.2 y hz (hyX.resolve_right fun hk =>
        ((hψ i).2.2.1 hz).1 (Or.inl (Or.inl hk)))
    · obtain ⟨c, hc⟩ := mem_iUnion.1 h
      exact absurd (Or.inl (hyX.imp Or.inl id)) ((hY ⟨i, c⟩).2 hc).2

end DiscEmbedding
