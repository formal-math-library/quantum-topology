import Canon.Lemmas.BordismPresentation.StringNet.Forest.Central
import Canon.Lemmas.BordismPresentation.StringNet.Forest.Node
import Canon.Lemmas.BordismPresentation.StringNet.Setting.Map

/-!
# The values of forests

In a piece of a disc with at most one vertex and no whole edge, every value of the graph is the
value of the picture of its legs keyed by their stops, with the vertex as node.

## Main results

* `BordismPresentation.StringNets.isForest_of_hasValue`: a value is the value of the picture.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- A value composed along legs, with the words spelled in another way. -/
theorem glueLines_castIso {A A' B B' D D' : List (C × Bool)} (eA : A = A') (eB : B = B')
    (eD : D = D') (a : 𝟙_ C ⟶ lineObj (A ++ B)) (b : 𝟙_ C ⟶ lineObj (oppositeLine B ++ D))
    (h₁ : A ++ B = A' ++ B') (h₂ : oppositeLine B ++ D = oppositeLine B' ++ D')
    (h : A ++ D = A' ++ D') :
    glueLines A B D a b ≫ castLine h =
      glueLines A' B' D' (a ≫ castLine h₁) (b ≫ castLine h₂) := by
  subst eA eB eD
  simp

variable {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S}
  {h : ℂ → S} {Q : Set ℂ} {s : ℂ → Stop}

omit [PivotalCategoryB C] [T2Space S] in
/-- The node of a piece goes to the side of a cut that holds it; the other side has none. -/
theorem isNode_cut (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) {n : ℂ}
    {b : ℝ} (hn : n ≠ 0) {L₁ : List (Leg C)}
    (H₁ : HasLegs G.toGraphData h (Q ∩ lowerSide n b) L₁)
    (hone : ∀ v w, G.vertex v ∈ h '' Q → G.vertex w ∈ h '' Q → v = w)
    {nl : List ((C × Bool) × PartKey)}
    {f : listObj lineLetter [] ⟶ listObj lineLetter (nl.map Prod.fst)}
    (hN : IsNode G.toGraphData h Q nl f) :
    (IsNode G.toGraphData h (Q ∩ lowerSide n b) nl f ∧
        IsNode G.toGraphData h (Q ∩ upperSide n b) [] (𝟙 _)) ∨
      (IsNode G.toGraphData h (Q ∩ lowerSide n b) [] (𝟙 _) ∧
        IsNode G.toGraphData h (Q ∩ upperSide n b) nl f) := by
  have hl := image_mono (f := h) (inter_subset_left : Q ∩ lowerSide n b ⊆ Q)
  have hu := image_mono (f := h) (inter_subset_left : Q ∩ upperSide n b ⊆ Q)
  cases hN with
  | empty hv => exact .inl ⟨.empty fun v hm => hv v (hl hm), .empty fun v hm => hv v (hu hm)⟩
  | vertex v hv =>
    obtain ⟨z, hz, hzv⟩ := hv
    have hv : G.vertex v ∈ h '' Q := ⟨z, hz, hzv⟩
    have off : ∀ {T : Set ℂ}, z ∉ T → ∀ w, G.vertex w ∉ h '' (Q ∩ T) := by
      intro T hzT w hw
      obtain rfl := hone v w hv (image_mono inter_subset_left hw)
      obtain ⟨y, hy, hyv⟩ := hw
      exact hzT (hd.injOn (hQ.subset hy.1) (hQ.subset hz) (hyv.trans hzv.symm) ▸ hy.2)
    rcases lt_trichotomy (conj n * z).re b with hlt | heq | hgt
    · exact .inl ⟨.vertex v ⟨z, ⟨hz, hlt.le⟩, hzv⟩, .empty (off (not_le.2 hlt))⟩
    · refine absurd hzv.symm (H₁.vertex_ne z ⟨subset_closure ⟨hz, heq.le⟩, fun hi => ?_⟩ v)
      have := interior_mono inter_subset_right hi
      rw [interior_lowerSide hn] at this
      exact (lt_irrefl b) (heq ▸ this)
    · exact .inr ⟨.empty (off (not_le.2 hgt)), .vertex v ⟨z, ⟨hz, hgt.le⟩, hzv⟩⟩

/-- **A value in a piece with at most one vertex and no whole edge is that of its keyed
picture.** -/
theorem isForest_of_hasValue (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h)
    (hs : IsStopMap G.toGraphData h s) {L : List (Leg C)} {c : 𝟙_ C ⟶ legsObj L}
    (hv : HasValue G.toGraphData h Q L c) :
    IsPiece Q → (∀ v w, G.vertex v ∈ h '' Q → G.vertex w ∈ h '' Q → v = w) →
    (∀ e, ¬ G.edge e '' Icc 0 1 ⊆ h '' Q) →
    ∀ ⦃nl : List ((C × Bool) × PartKey)⦄
      ⦃f : listObj lineLetter [] ⟶ listObj lineLetter (nl.map Prod.fst)⦄,
      IsNode G.toGraphData h Q nl f →
      linePairing.IsForest nl f (keyed (legStops s L) (L.map (markLeg s))) (L.map Leg.colour) c :=
          by
  induction hv with
  | empty hdis =>
    intro _ _ _ nl f hN
    cases hN with
    | empty _ => exact LetterPairing.IsForest.node
    | vertex v hv => exact absurd hv (disjoint_left.1 hdis (.inl ⟨v, rfl⟩))
  | @vertex Q L v m he hst =>
    intro hQ _ _ nl f hN
    have hvQ : G.vertex v ∈ h '' Q := ⟨m, interior_subset hst.1, hst.2.2.2.1.symm⟩
    cases hN with
    | empty hn => exact absurd hvQ (hn v)
    | vertex w hw =>
      obtain rfl := hst.2.2.2.2.2.1 w hw
      exact isForest_of_isStar hd hQ hs he hst
  | @strand Q e p m q φ χ hm hp hq hj hφ hφc hφI hχ hχc hχI hon hsub hdis =>
    intro hQ _ _ nl f hN
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    cases hN with
    | vertex w hw => exact absurd hw (disjoint_left.1 hdis ⟨w, rfl⟩)
    | empty _ =>
      exact isForest_of_strand hQ hs (hQ.frontier_subset hp) (hQ.frontier_subset hq)
        (by simpa using (hon 0 h0).1) (by simpa using (hon 1 h1).2)
        (fun z hz v hvz => disjoint_left.1 hdis ⟨v, rfl⟩ ⟨z, hz, hvz.symm⟩)
        ((hφ h0 h1 one_pos).trans_le (hj.le.trans (hχ h0 h1 one_pos).le)) (hφI h0) (hχI h1)
  | @rotate Q a L c _ ih =>
    intro hQ hone hwhole nl f hN
    have hperm : legStops s (L ++ [a]) = legStops s (a :: L) := by
      ext r
      simp [or_comm]
    have hF := ih hQ hone hwhole hN
    rw [List.map_cons] at hF
    have h2 := hF.turn (U := [(a.colour, stopKey (legStops s (a :: L)) (s a.point) a.colour.2)])
      (V := keyed (legStops s (a :: L)) (L.map (markLeg s)))
      (L' := (L ++ [a]).map Leg.colour) (by simp [Function.comp_def]) (by simp [Function.comp_def])
    refine h2.congr (by rw [hperm]; simp) rfl ?_
    simp only [castIso_refl, Iso.refl_hom, Category.comp_id]
    rw [rotateLine_eq a.colour (L.map Leg.colour) c rfl rfl, castLine_eq,
        LetterPairing.turn_castIso]
    · congr 1
      simp [Function.comp_def]
    · simp
  | @cut Q n b V X W L₁ L₂ c₁ c₂ h₁ h₂ hn hX hVW hasc hex hv₁ hv₂ ih₁ ih₂ =>
    intro hQ hone hwhole nl f hN
    have hQ₁ := hQ.inter_lowerSide n b
    have hQ₂ := hQ.inter_upperSide n b
    have H₁ := hasLegs_of_hasValue G hd hv₁ hQ₁
    have H₂ := hasLegs_of_hasValue G hd hv₂ hQ₂
    have H := hasLegs_of_cut G hd hQ h₁ h₂ hn hX hVW hex H₁ H₂
    have hsub₁ := image_mono (f := h) (inter_subset_left : Q ∩ lowerSide n b ⊆ Q)
    have hsub₂ := image_mono (f := h) (inter_subset_left : Q ∩ upperSide n b ⊆ Q)
    have ih₁' := ih₁ hQ₁ (fun v w hv hw => hone v w (hsub₁ hv) (hsub₁ hw))
      fun e he => hwhole e (he.trans hsub₁)
    have ih₂' := ih₂ hQ₂ (fun v w hv hw => hone v w (hsub₂ hv) (hsub₂ hw))
      fun e he => hwhole e (he.trans hsub₂)
    subst h₁ h₂
    set T := stopSet (V.map (markLeg s) ++ X.map (markLeg s) ++
      (revMarked (X.map (markLeg s)) ++ W.map (markLeg s))) with hT
    have hmarks₂ : ((X.map fun x => (⟨x.point, opposite x.colour⟩ : Leg C)).reverse ++ W).map
        (markLeg s) = revMarked (X.map (markLeg s)) ++ W.map (markLeg s) := by
      simp [Function.comp_def]
    have hTeq : T = legStops s (V ++ X) ∪
        legStops s ((X.map fun x => (⟨x.point, opposite x.colour⟩ : Leg C)).reverse ++ W) := by
      ext r
      simp only [hT, legStops, hmarks₂, List.map_append, stopSet, mem_union, mem_ofPred_eq,
        List.mem_append]
    have hTfin : T.Finite := stopSet_finite _
    -- points of the lower side are off the upper one
    have hdis₁ : Disjoint (interior (Q ∩ lowerSide n b)) (Q ∩ upperSide n b) :=
      disjoint_left.2 fun z hz hz' => by
        have := interior_mono inter_subset_right hz
        rw [interior_lowerSide hn, mem_ofPred_eq] at this
        exact absurd this (not_lt.2 (show b ≤ (conj n * z).re from hz'.2))
    have hdis₂ : Disjoint (interior (Q ∩ upperSide n b)) (Q ∩ lowerSide n b) :=
      disjoint_left.2 fun z hz hz' => by
        have := interior_mono inter_subset_right hz
        rw [interior_upperSide hn, mem_ofPred_eq] at this
        exact absurd this (not_lt.2 (show (conj n * z).re ≤ b from hz'.2))
    have k₁ : keyed (legStops s (V ++ X)) ((V ++ X).map (markLeg s)) =
        keyed T (V.map (markLeg s) ++ X.map (markLeg s)) := by
      rw [← List.map_append, keyed, keyed, List.map_map, List.map_map, hTeq]
      refine List.map_congr_left fun x hx => ?_
      exact Prod.ext rfl (H₁.stopKey_union hd hQ₁ hs hQ₂ H₂ hdis₁ hx)
    have k₂ : keyed (legStops s ((X.map fun x => (⟨x.point, opposite x.colour⟩ : Leg C)).reverse ++
          W)) (((X.map fun x => (⟨x.point, opposite x.colour⟩ : Leg C)).reverse ++ W).map
            (markLeg s)) =
        keyed T (revMarked (X.map (markLeg s)) ++ W.map (markLeg s)) := by
      rw [← hmarks₂, keyed, keyed, List.map_map, List.map_map, hTeq, union_comm]
      refine List.map_congr_left fun x hx => ?_
      exact Prod.ext rfl (H₂.stopKey_union hd hQ₂ hs hQ₁ H₁ hdis₂ hx)
    have hU : ((V.map (markLeg s) ++ X.map (markLeg s)).map Prod.snd).Nodup := by
      rw [← List.map_append]
      exact H₁.nodup_stops hd hQ₁ hs
    have hW : ((revMarked (X.map (markLeg s)) ++ W.map (markLeg s)).map Prod.snd).Nodup := by
      rw [← hmarks₂]
      exact H₂.nodup_stops hd hQ₂ hs
    have hl₁ : ∀ x ∈ V.map (markLeg s) ++ X.map (markLeg s), x.2 ∈ T := fun x hx =>
      List.mem_map_of_mem (List.mem_append_left _ hx)
    have hl₂ : ∀ x ∈ revMarked (X.map (markLeg s)) ++ W.map (markLeg s), x.2 ∈ T := fun x hx =>
      List.mem_map_of_mem (List.mem_append_right _ hx)
    -- legs at one stop on the two sides are opposite
    have hsign : ∀ x ∈ V.map (markLeg s) ++ X.map (markLeg s),
        ∀ y ∈ revMarked (X.map (markLeg s)) ++ W.map (markLeg s), x.2 = y.2 →
          x.1.2 = !y.1.2 := by
      rw [← List.map_append, ← hmarks₂]
      intro xm hxm ym hym hxy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hxm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hym
      have hxQ := hQ₁.frontier_subset (H₁.mem_frontier x hx)
      have hyQ := hQ₂.frontier_subset (H₂.mem_frontier y hy)
      obtain ⟨e, τ, -, hex', -, hsx, -⟩ := (H₁.isLegAt x hx).exists_stop hs (hQ₁.subset hxQ)
      obtain ⟨e', τ', -, hey, -, hsy, -⟩ := (H₂.isLegAt y hy).exists_stop hs (hQ₂.subset hyQ)
      simp only [hsx, hsy, Prod.mk.injEq] at hxy
      obtain ⟨e1, rfl⟩ := hxy
      obtain rfl := Fin.ext e1
      have hp : x.point = y.point :=
        hd.injOn (hQ₁.subset hxQ) (hQ₂.subset hyQ) (hex'.symm.trans hey)
      have hline : (conj n * x.point).re = b :=
        le_antisymm hxQ.2 (show b ≤ (conj n * x.point).re from hp ▸ hyQ.2)
      have hxX : x ∈ X :=
        (List.mem_append.1 hx).resolve_left fun h => hVW x (List.mem_append_left _ h) hline
      have hyX := (List.mem_append.1 hy).resolve_right fun h =>
        hVW y (List.mem_append_right _ h) (hp ▸ hline)
      obtain ⟨x', hx', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hyX)
      obtain rfl : x = x' := List.inj_on_of_nodup_map H₁.nodup hx (List.mem_append_right _ hx') hp
      simp
    -- every edge through the cut leaves the piece
    have hothers : ∀ x ∈ X.map (markLeg s),
        ∃ y ∈ V.map (markLeg s) ++ W.map (markLeg s), y.2.1 = x.2.1 := by
      intro xm hxm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hxm
      obtain ⟨e, τ, hτ, he, -, hsx, -⟩ := (H₁.isLegAt x (List.mem_append_right _ hx)).exists_stop hs
        (hQ.subset (interior_subset (hX x hx).1))
      by_contra hno
      push Not at hno
      refine hwhole e (H.image_subset_of_noStop hd hQ hs e (fun t _ hm => ?_) hτ
        ⟨x.point, interior_subset (hX x hx).1, he.symm⟩)
      obtain ⟨y, hy, hys⟩ := mem_legStops.1 hm
      refine hno (markLeg s y) (by rw [← List.map_append]; exact List.mem_map_of_mem hy) ?_
      simp [hys, hsx]
    have eV : (V.map (markLeg s)).map Prod.fst = V.map Leg.colour := by simp [Function.comp_def]
    have eX : (X.map (markLeg s)).map Prod.fst = X.map Leg.colour := by simp [Function.comp_def]
    have eW : (W.map (markLeg s)).map Prod.fst = W.map Leg.colour := by simp [Function.comp_def]
    have e₁ : (V ++ X).map Leg.colour =
        (V.map (markLeg s)).map Prod.fst ++ (X.map (markLeg s)).map Prod.fst := by
      rw [List.map_append, eV, eX]
    have e₂ : ((X.map fun x => (⟨x.point, opposite x.colour⟩ : Leg C)).reverse ++ W).map
        Leg.colour = oppositeLine ((X.map (markLeg s)).map Prod.fst) ++
          (W.map (markLeg s)).map Prod.fst := by
      rw [eX, eW]; simp [Function.comp_def]
    have hkey := isForest_glueLines (f := f) (U := V.map (markLeg s)) (X := X.map (markLeg s))
      (W := W.map (markLeg s)) hN.exists_inr hT hU hW hothers
      (a := c₁ ≫ castLine e₁) (b := c₂ ≫ castLine e₂) ?_ ?_
    rotate_left
    · rcases isNode_cut G hd hQ hn H₁ hone hN with ⟨hN₁, hN₂⟩ | ⟨hN₁, hN₂⟩
      · exact keys_disjoint hN.exists_inr ((ih₁' hN₁).congr k₁ e₁ rfl)
          ((ih₂' hN₂).congr k₂ e₂ rfl) hTfin hU hl₁ hW hl₂ hsign
      · exact fun k hk hk' => keys_disjoint hN.exists_inr ((ih₂' hN₂).congr k₂ e₂ rfl)
          ((ih₁' hN₁).congr k₁ e₁ rfl) hTfin hW hl₂ hU hl₁
          (fun x hx y hy e => by rw [hsign y hy x hx e.symm, Bool.not_not]) k hk' hk
    · rcases isNode_cut G hd hQ hn H₁ hone hN with ⟨hN₁, hN₂⟩ | ⟨hN₁, hN₂⟩
      · exact .inl ⟨(ih₁' hN₁).congr k₁ e₁ rfl, (ih₂' hN₂).congr k₂ e₂ rfl⟩
      · exact .inr ⟨(ih₁' hN₁).congr k₁ e₁ rfl, (ih₂' hN₂).congr k₂ e₂ rfl⟩
    refine hkey.congr (by simp [legStops]) (by rw [List.map_append, eV, eW]) ?_
    have key := glueLines_castIso eV eX eW (c₁ ≫ castLine e₁) (c₂ ≫ castLine e₂)
      (by rw [eV, eX]) (by rw [eX, eW]) (by rw [eV, eW])
    refine Eq.trans ?_ ((congrArg (· ≫ castLine (show V.map Leg.colour ++ W.map Leg.colour =
      (V ++ W).map Leg.colour from List.map_append.symm)) key).trans ?_)
    · simp [castLine, castIso]
    · simp [castLine]

end BordismPresentation.StringNets
