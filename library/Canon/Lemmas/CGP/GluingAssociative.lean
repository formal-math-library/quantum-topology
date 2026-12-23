/-
Associativity of the gluing of decorated cobordisms.
-/
import Canon.Lemmas.AlgebraicTopology.PullbackOn
import Canon.Lemmas.Bordism.CarriedLagrangian
import Canon.Lemmas.Bordism.GluingAssoc
import Canon.Lemmas.CGP.GluingExists.Join

/-!
# Associativity of the gluing of decorated cobordisms

Let `W`, `M` and `N` be three composable decorated cobordisms.  A gluing of a gluing of `W` and
`M` with `N` is a gluing of `W` with every gluing of `M` and `N`: the bordisms are reassociated,
the figures agree outside the marked points of the two seams, there is one class relative to the
base points of all four surfaces which restricts to the classes of both bracketings, and the two
sums of Maslov indices in the weights agree by the exchange identity across the middle bordism
(`BordismB.maslovIndexB_exchange`).

## Main results

* `CGP.DecoratedCobordism.IsGluing.assoc`: associativity.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set Manifold

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r]

omit [NeZero r] in
/-- The coloured points of the image of a figure outside a set are the images of those outside
its preimage. -/
private theorem sep_notMem_map {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] (f : X → Y) (F : ManifoldFigure r X)
    (A : Set Y) :
    {z ∈ (F.map f).1 | z.1 ∉ A} = (ManifoldFigure.map f ({z ∈ F.1 | f z.1 ∉ A}, F.2)).1 := by
  ext z
  constructor
  · rintro ⟨⟨z₀, hz₀, rfl⟩, hA⟩
    exact ⟨z₀, ⟨hz₀, hA⟩, rfl⟩
  · rintro ⟨z₀, ⟨hz₀, hA⟩, rfl⟩
    exact ⟨⟨z₀, hz₀, rfl⟩, hA⟩

namespace DecoratedCobordism

variable {R S T U : DecoratedSurface r} {W : DecoratedCobordism R S}
  {M : DecoratedCobordism S T} {N : DecoratedCobordism T U} {WM : DecoratedCobordism R T}
  {MN : DecoratedCobordism S U} {Z : DecoratedCobordism R U}

/-- **Associativity.**  A gluing of a gluing of `W` and `M` with `N` is a gluing of `W` with
every gluing of `M` and `N`. -/
theorem IsGluing.assoc (h₁ : W.IsGluing M WM) (h₂ : M.IsGluing N MN) (h : WM.IsGluing N Z) :
    W.IsGluing MN Z := by
  obtain ⟨i₁, i₂, hi, hsi, hfi, hsqi, ⟨c₁₂, hpi₁, hpi₂, hpi⟩, βS, hβS, hwi⟩ := h₁
  obtain ⟨l₂, l₃, hl, hsl, hfl, hsql, ⟨c₂₃, hpl₂, hpl₃, hpl⟩, βl, hβl', hwl⟩ := h₂
  obtain ⟨k₁₂, k₃, hk, hsk, hfk, hsqk, ⟨c₀, hpk₁, hpk₃, hpk⟩, βk, hβk, hwk⟩ := h
  set μ := hl.desc (k₁₂ ∘ i₂) k₃
  have hA : BordismB.IsGluing W.toBordismB MN.toBordismB Z.toBordismB (k₁₂ ∘ i₁) μ :=
    hi.assoc hl hk
  have hμ₂ : ∀ w, μ (l₂ w) = k₁₂ (i₂ w) := hi.assocMap_left hl hk
  have hμ₃ : ∀ w, μ (l₃ w) = k₃ w := hi.assocMap_right hl hk
  have hsA : Z.graph.support = (k₁₂ ∘ i₁) '' W.graph.support ∪ μ '' MN.graph.support := by
    rw [hsk, hsi, hsl, image_union, image_union, image_image, image_image, image_image,
      image_image]
    simp only [hμ₂, hμ₃, Function.comp_apply]
    exact union_assoc _ _ _
  have hiseam : ∀ y, i₂ (M.toBordismB.inEnd y) = i₁ (W.toBordismB.outEnd y) := fun y =>
    ((hi.eq_iff _ _).2 ⟨y, rfl, rfl⟩).symm
  have hlseam : ∀ y, μ (l₂ (M.toBordismB.outEnd y)) = k₁₂ (WM.toBordismB.outEnd y) := fun y => by
    rw [hμ₂, hi.apply_outEnd]
  have hseam₁₂ : ∀ w y, i₁ w ≠ WM.toBordismB.outEnd y := fun w y e =>
    hi.left_not_mem_outSeam w ((mem_image_collar_zero_iff _ _).2 ⟨y, e⟩)
  -- differentiability at the points of the figures
  have hdi₁ : ∀ z ∈ W.graph.figure.1,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) i₁ z.1 := fun z hz =>
    (hi.isLocalDiffeomorphAt_left _ (W.graph.fst_mem_of_mem_figure hz).2.2).mdifferentiableAt
      (by simp)
  have hdi₂ : ∀ z ∈ M.graph.figure.1,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) i₂ z.1 := fun z hz =>
    (hi.isLocalDiffeomorphAt_right _ (M.graph.fst_mem_of_mem_figure hz).2.1).mdifferentiableAt
      (by simp)
  have hdl₂ : ∀ z ∈ M.graph.figure.1,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) l₂ z.1 := fun z hz =>
    (hl.isLocalDiffeomorphAt_left _ (M.graph.fst_mem_of_mem_figure hz).2.2).mdifferentiableAt
      (by simp)
  have hdl₃ : ∀ z ∈ N.graph.figure.1,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) l₃ z.1 := fun z hz =>
    (hl.isLocalDiffeomorphAt_right _ (N.graph.fst_mem_of_mem_figure hz).2.1).mdifferentiableAt
      (by simp)
  have hmapW : (W.graph.figure.map i₁).map k₁₂ = W.graph.figure.map (k₁₂ ∘ i₁) :=
    ManifoldFigure.map_map _ _ _ hdi₁ fun z _ =>
      (hk.isLocalDiffeomorphAt_left _ (hi.left_not_mem_outSeam _)).mdifferentiableAt (by simp)
  have hmapM : (M.graph.figure.map i₂).map k₁₂ = M.graph.figure.map (k₁₂ ∘ i₂) :=
    ManifoldFigure.map_map _ _ _ hdi₂ fun z hz =>
      (hk.isLocalDiffeomorphAt_left _ fun h0 => (M.graph.fst_mem_of_mem_figure hz).2.2
        ((hi.right_mem_outSeam_iff _).1 h0)).mdifferentiableAt (by simp)
  have hmapl₂ : (M.graph.figure.map l₂).map μ = M.graph.figure.map (k₁₂ ∘ i₂) := by
    rw [ManifoldFigure.map_map _ _ _ hdl₂ fun z hz =>
      (hA.isLocalDiffeomorphAt_right _ fun h0 => (M.graph.fst_mem_of_mem_figure hz).2.1
        ((hl.left_mem_inSeam_iff _).1 h0)).mdifferentiableAt (by simp),
      show μ ∘ l₂ = k₁₂ ∘ i₂ from funext hμ₂]
  have hmapl₃ : (N.graph.figure.map l₃).map μ = N.graph.figure.map k₃ := by
    rw [ManifoldFigure.map_map _ _ _ hdl₃ fun z _ =>
      (hA.isLocalDiffeomorphAt_right _ (hl.right_not_mem_inSeam _)).mdifferentiableAt (by simp),
      show μ ∘ l₃ = k₃ from funext hμ₃]
  -- the figure
  set seam₁ := range ((k₁₂ ∘ i₁) ∘ W.toBordismB.outEnd) with hseam₁
  set seam₂ := range (k₁₂ ∘ WM.toBordismB.outEnd) with hseam₂
  have hZ : {z ∈ Z.graph.figure.1 | z.1 ∉ seam₁ ∧ z.1 ∉ seam₂} =
      (W.graph.figure.map (k₁₂ ∘ i₁)).1 ∪ (M.graph.figure.map (k₁₂ ∘ i₂)).1 ∪
        (N.graph.figure.map k₃).1 := by
    have e : {z ∈ Z.graph.figure.1 | z.1 ∉ seam₁ ∧ z.1 ∉ seam₂} =
        {z ∈ (WM.graph.figure.map k₁₂).1 | z.1 ∉ seam₁} ∪ (N.graph.figure.map k₃).1 := by
      ext z
      constructor
      · rintro ⟨hz, h1, h2⟩
        exact (hfk.subset ⟨hz, h2⟩).imp_left fun hz' => ⟨hz', h1⟩
      · rintro (⟨hz, h1⟩ | hz)
        · exact ⟨(hfk.ge (Or.inl hz)).1, h1, (hfk.ge (Or.inl hz)).2⟩
        · refine ⟨(hfk.ge (Or.inr hz)).1, ?_, (hfk.ge (Or.inr hz)).2⟩
          obtain ⟨z₀, -, rfl⟩ := hz
          rintro ⟨y, hy⟩
          obtain ⟨y', hy', -⟩ := (hk.eq_iff _ _).1 hy
          exact hseam₁₂ _ _ hy'
    have hpre : {z ∈ WM.graph.figure.1 | k₁₂ z.1 ∉ seam₁} =
        {z ∈ WM.graph.figure.1 | z.1 ∉ range (i₁ ∘ W.toBordismB.outEnd)} := by
      simp only [hseam₁, Function.comp_assoc k₁₂, range_comp k₁₂, hk.injective_left.mem_set_image]
    rw [e, sep_notMem_map, hpre, hfi, ← hmapW, ← hmapM]
    change (fun z => _) '' ((W.graph.figure.map i₁).1 ∪ _) ∪ _ = _
    rw [image_union]
    rfl
  obtain ⟨Z', j₁', j₂', hg', hs', hf', hsq', -⟩ := W.exists_isGluing MN
  obtain ⟨ψ, hψ, hψ₁, hψ₂⟩ := hg'.exists_isBordismEquiv hA
  obtain ⟨hTs, hT1, -⟩ := joined_graph_map hg' Z'.graph hs' hf' hsq' ψ hψ hψ₁ hψ₂
  set G := Z'.graph.map ψ hψ
  have hG : {z ∈ G.figure.1 | z.1 ∉ seam₁ ∧ z.1 ∉ seam₂} =
      (W.graph.figure.map (k₁₂ ∘ i₁)).1 ∪ (M.graph.figure.map (k₁₂ ∘ i₂)).1 ∪
        (N.graph.figure.map k₃).1 := by
    have e : {z ∈ G.figure.1 | z.1 ∉ seam₁ ∧ z.1 ∉ seam₂} =
        (W.graph.figure.map (k₁₂ ∘ i₁)).1 ∪
          {z ∈ (MN.graph.figure.map μ).1 | z.1 ∉ seam₂} := by
      ext z
      constructor
      · rintro ⟨hz, h1, h2⟩
        exact (hT1.subset ⟨hz, h1⟩).imp_right fun hz' => ⟨hz', h2⟩
      · rintro (hz | ⟨hz, h2⟩)
        · refine ⟨(hT1.ge (Or.inl hz)).1, (hT1.ge (Or.inl hz)).2, ?_⟩
          obtain ⟨z₀, -, rfl⟩ := hz
          rintro ⟨y, hy⟩
          exact hseam₁₂ _ _ (hk.injective_left hy).symm
        · exact ⟨(hT1.ge (Or.inr hz)).1, (hT1.ge (Or.inr hz)).2, h2⟩
    have hpre : {z ∈ MN.graph.figure.1 | μ z.1 ∉ seam₂} =
        {z ∈ MN.graph.figure.1 | z.1 ∉ range (l₂ ∘ M.toBordismB.outEnd)} := by
      rw [hseam₂, show k₁₂ ∘ WM.toBordismB.outEnd = μ ∘ (l₂ ∘ M.toBordismB.outEnd) from
        funext fun y => (hlseam y).symm]
      simp only [range_comp μ, hA.injective_right.mem_set_image]
    rw [e, sep_notMem_map, hpre, hfl, ← hmapl₂, ← hmapl₃]
    change _ ∪ (fun z => _) '' ((M.graph.figure.map l₂).1 ∪ _) = _
    rw [image_union, ← union_assoc]
    rfl
  have hfst : G.figure.1 = Z.graph.figure.1 := by
    set F := (k₁₂ ∘ i₁) ∘ W.toBordismB.outEnd '' (MarkedPoint.pt '' S.marks) ∪
      (k₁₂ ∘ WM.toBordismB.outEnd) '' (MarkedPoint.pt '' T.marks)
    have hoff : ∀ G' : CobordismGraph (S := R) (S' := U) Z.toBordismB,
        G'.support = Z.graph.support →
        {z ∈ G'.figure.1 | z.1 ∉ F} = {z ∈ G'.figure.1 | z.1 ∉ seam₁ ∧ z.1 ∉ seam₂} :=
      fun G' hG' => by
      ext z
      exact ⟨fun ⟨hz, hzF⟩ => ⟨hz,
          fun h0 => hzF (Or.inl (fst_mem_of_mem_range_seam hA G' (hG'.trans hsA) hz h0)),
          fun h0 => hzF (Or.inr (fst_mem_of_mem_range_seam hk G' (hG'.trans hsk) hz h0))⟩,
        fun ⟨hz, h1, h2⟩ => ⟨hz, fun hzF => hzF.elim (fun h0 => h1 (image_subset_range _ _ h0))
          fun h0 => h2 (image_subset_range _ _ h0)⟩⟩
    exact G.figure_fst_eq_of_finite Z.graph
      (((S.finite_marks.image _).image _).union ((T.finite_marks.image _).image _))
      (hTs.trans hsA.symm) (by rw [hoff G (hTs.trans hsA.symm), hoff _ rfl, hG, hZ])
  have hfA : {z ∈ Z.graph.figure.1 | z.1 ∉ seam₁} =
      (W.graph.figure.map (k₁₂ ∘ i₁)).1 ∪ (MN.graph.figure.map μ).1 := hfst ▸ hT1
  have hsqA : Z.graph.figure.2 =
      (W.graph.figure.map (k₁₂ ∘ i₁)).2 ∪ (MN.graph.figure.map μ).2 := by
    rw [hsqk]
    change (fun w => (k₁₂ ∘ w.1, w.2)) '' WM.graph.figure.2 ∪ _ =
      _ ∪ (fun w => (μ ∘ w.1, w.2)) '' MN.graph.figure.2
    rw [hsqi, hsql, image_union, image_union, union_assoc]
    have hW' := congrArg Prod.snd hmapW
    have hM' := (congrArg Prod.snd hmapM).trans (congrArg Prod.snd hmapl₂).symm
    have hN' := (congrArg Prod.snd hmapl₃).symm
    exact congrArg₂ _ hW' (congrArg₂ _ hM' hN')
  -- the class relative to the base points of the four surfaces
  set P : Set ↥(Z.graph.support)ᶜ := Z.graph.basePoints ∪
    Subtype.val ⁻¹' ((k₁₂ ∘ WM.toBordismB.outEnd) '' range T.base) ∪
      Subtype.val ⁻¹' (((k₁₂ ∘ i₁) ∘ W.toBordismB.outEnd) '' range S.base)
  have hP₂ : Z.graph.basePoints ∪
      Subtype.val ⁻¹' ((k₁₂ ∘ WM.toBordismB.outEnd) '' range T.base) ⊆ P :=
    subset_union_left
  have hP₁ : Z.graph.basePoints ∪
      Subtype.val ⁻¹' (((k₁₂ ∘ i₁) ∘ W.toBordismB.outEnd) '' range S.base) ⊆ P :=
    union_subset (subset_union_left.trans subset_union_left) subset_union_right
  obtain ⟨d, hd₁, hd₃⟩ := GluingExists.exists_class_of_finite hk hsk
    (WM.restrict_out.trans hpi) (P := P)
    ((((((finite_range R.base).image _).union ((finite_range U.base).image _)).preimage
      Subtype.val_injective.injOn).union
      (((finite_range T.base).image _).preimage Subtype.val_injective.injOn)).union
      (((finite_range S.base).image _).preimage Subtype.val_injective.injOn))
    (by
      rintro w ((⟨y, hy, e⟩ | ⟨y, hy, e⟩) | ⟨y, hy, e⟩) u hu
      · exact hP₂ (Or.inl (Or.inl
          ⟨y, hy, ((hk.apply_inEnd y).symm.trans (congrArg k₁₂ e)).trans hu.symm⟩))
      · exact hP₂ (Or.inr ⟨y, hy, (congrArg k₁₂ e).trans hu.symm⟩)
      · exact Or.inr ⟨y, hy, (congrArg k₁₂ e).trans hu.symm⟩)
    (by
      rintro z (⟨y, hy, e⟩ | ⟨y, hy, e⟩) u hu
      · exact hP₂ (Or.inr ⟨y, hy,
          (((hk.eq_iff _ _).2 ⟨y, rfl, rfl⟩).trans (congrArg k₃ e)).trans hu.symm⟩)
      · exact hP₂ (Or.inl (Or.inr
          ⟨y, hy, ((hk.apply_outEnd y).symm.trans (congrArg k₃ e)).trans hu.symm⟩)))
  have hdW := hpi₁.trans hd₁
  have hdM := hpi₂.trans hd₁
  have hdWM := hpi.trans hd₁
  -- the class of `Z`
  set κ := ContinuousMap.id ↥(Z.graph.support)ᶜ
  set d₂ := relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 κ hP₂ d
  set d₁ := relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 κ hP₁ d
  have hr₂ : relativeCohomology.IsPullbackOn ℤ _ 1 id d₂ d := ⟨κ, hP₂, fun _ => rfl, rfl⟩
  have hr₁ : relativeCohomology.IsPullbackOn ℤ _ 1 id d₁ d := ⟨κ, hP₁, fun _ => rfl, rfl⟩
  have hd₀ : d₂ = c₀ := by
    refine eq_of_isPullbackOn hk hsk subset_rfl ?_ hpk₁ ?_ hpk₃
    · refine hdWM.of_comp hr₂ (fun _ _ => rfl) hk.continuous_left
        (fun x hx h0 => hx ((apply_left_mem_iff hk x).1 (hsk.subset h0))) ?_
      rintro x (⟨y, hy, e⟩ | ⟨y, hy, e⟩)
      · exact Or.inl (Or.inl ⟨y, hy, (hk.apply_inEnd y).symm.trans (congrArg k₁₂ e)⟩)
      · exact Or.inr ⟨y, hy, congrArg k₁₂ e⟩
    · refine hd₃.of_comp hr₂ (fun _ _ => rfl) hk.continuous_right
        (fun x hx h0 => hx ((apply_right_mem_iff hk x).1 (hsk.subset h0))) ?_
      rintro x (⟨y, hy, e⟩ | ⟨y, hy, e⟩)
      · exact Or.inr ⟨y, hy, ((hk.eq_iff _ _).2 ⟨y, rfl, rfl⟩).trans (congrArg k₃ e)⟩
      · exact Or.inl (Or.inr ⟨y, hy, (hk.apply_outEnd y).symm.trans (congrArg k₃ e)⟩)
  have hdZ : relativeCohomology.IsPullbackOn ℤ _ 1 id Z.cohomologyClass d :=
    (hd₀.symm ▸ hpk).trans hr₂
  -- the class of the composite of the last two
  let ι : C(↥(MN.graph.support)ᶜ, ↥(Z.graph.support)ᶜ) :=
    ⟨fun x => ⟨μ x, fun h0 => x.2 ((apply_right_mem_iff hA _).1 (hsA.subset h0))⟩,
      (hA.continuous_right.comp continuous_subtype_val).subtype_mk _⟩
  have hι : MapsTo ι (MN.graph.basePoints ∪
      Subtype.val ⁻¹' ((l₂ ∘ M.toBordismB.outEnd) '' range T.base)) P := by
    rintro x ((⟨y, hy, e⟩ | ⟨y, hy, e⟩) | ⟨y, hy, e⟩)
    · exact Or.inr ⟨y, hy, ((hA.eq_iff _ _).2 ⟨y, rfl, rfl⟩).trans (congrArg μ e)⟩
    · exact hP₁ (Or.inl (Or.inr ⟨y, hy, (hA.apply_outEnd y).symm.trans (congrArg μ e)⟩))
    · exact hP₂ (Or.inr ⟨y, hy, (hlseam y).symm.trans (congrArg μ e)⟩)
  set e₀ := relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι hι d
  have hre : relativeCohomology.IsPullbackOn ℤ _ 1 μ e₀ d := ⟨ι, hι, fun _ => rfl, rfl⟩
  have he₀ : e₀ = c₂₃ := by
    refine eq_of_isPullbackOn hl hsl subset_rfl ?_ hpl₂ ?_ hpl₃
    · refine hdM.of_comp hre (fun x _ => hμ₂ x) hl.continuous_left
        (fun x hx h0 => hx ((apply_left_mem_iff hl x).1 (hsl.subset h0))) ?_
      rintro x (⟨y, hy, e⟩ | ⟨y, hy, e⟩)
      · exact Or.inl (Or.inl ⟨y, hy, (hl.apply_inEnd y).symm.trans (congrArg l₂ e)⟩)
      · exact Or.inr ⟨y, hy, congrArg l₂ e⟩
    · refine hd₃.of_comp hre (fun x _ => hμ₃ x) hl.continuous_right
        (fun x hx h0 => hx ((apply_right_mem_iff hl x).1 (hsl.subset h0))) ?_
      rintro x (⟨y, hy, e⟩ | ⟨y, hy, e⟩)
      · exact Or.inr ⟨y, hy, ((hl.eq_iff _ _).2 ⟨y, rfl, rfl⟩).trans (congrArg l₃ e)⟩
      · exact Or.inl (Or.inr ⟨y, hy, (hl.apply_outEnd y).symm.trans (congrArg l₃ e)⟩)
  have hdMN := (he₀.symm ▸ hpl).trans hre
  refine ⟨k₁₂ ∘ i₁, μ, hA, hsA, hfA, hsqA, ⟨d₁, ?_, ?_, ?_⟩, βS, hβS, ?_⟩
  · refine hdW.of_comp hr₁ (fun _ _ => rfl) hA.continuous_left
      (fun x hx h0 => hx ((apply_left_mem_iff hA x).1 (hsA.subset h0))) ?_
    rintro x (⟨y, hy, e⟩ | ⟨y, hy, e⟩)
    · exact Or.inl (Or.inl ⟨y, hy, (hA.apply_inEnd y).symm.trans (congrArg (k₁₂ ∘ i₁) e)⟩)
    · exact Or.inr ⟨y, hy, congrArg (k₁₂ ∘ i₁) e⟩
  · refine hdMN.of_comp hr₁ (fun _ _ => rfl) hA.continuous_right
      (fun x hx h0 => hx ((apply_right_mem_iff hA x).1 (hsA.subset h0))) ?_
    rintro x (⟨y, hy, e⟩ | ⟨y, hy, e⟩)
    · exact Or.inr ⟨y, hy, ((hA.eq_iff _ _).2 ⟨y, rfl, rfl⟩).trans (congrArg μ e)⟩
    · exact Or.inl (Or.inr ⟨y, hy, (hA.apply_outEnd y).symm.trans (congrArg μ e)⟩)
  · exact hdZ.of_comp hr₁ (fun _ _ => rfl) continuous_id (fun _ hx => hx) fun _ hx => Or.inl hx
  · obtain ⟨βR, hβR, hR⟩ := R.isLagrangian
    obtain ⟨βU, hβU, hU⟩ := U.isLagrangian
    have hS := S.isLagrangian
    have hT := T.isLagrangian
    rw [hwk, hwi, hwl, hi.pushLagrangian_eq, hl.pullLagrangian_eq, hβl'.eq (k := 1) hβk]
    have h := BordismB.maslovIndexB_exchange M.toBordismB hβS hβk
      (BordismB.isLagrangianB_pushLagrangian W.toBordismB hβR hβS hR)
      (hS.of_isCupPairing hβS) (hT.of_isCupPairing hβk)
      (BordismB.isLagrangianB_pullLagrangian N.toBordismB hβk hβU hU)
    linarith

end DecoratedCobordism

end CGP
