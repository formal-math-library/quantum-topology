import Canon.Lemmas.BordismPresentation.StringNet.Closed.CornerLoops
import Canon.Lemmas.BordismPresentation.StringNet.Forest.Insert
import Canon.Lemmas.BordismPresentation.StringNet.Forest.Uniqueness
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Reading
import Canon.Lemmas.BordismPresentation.StringNet.Value.Exists
import Canon.Lemmas.BordismPresentation.StringNet.Value.Legs

/-!
# A star with arcs that cut off corners

In a piece that holds one vertex and parts of edges that join neighbouring legs of its star, a
graph has as value the colour of the vertex with arcs inserted at these corners, whatever the
paths of the arcs.  A part of an edge between two legs that stays in the piece gives them one key
and the part at the vertex the key of the half-edge, so the picture of the legs is the node with
strands inserted.

## Main definitions and results

* `BordismPresentation.StringNets.cornerRow`: entries on sides with pairs in corners.
* `BordismPresentation.StringNets.isForest_cornerCups`: the value of the picture.
* `BordismPresentation.StringNets.hasValue_cornerLegs`: the value of the graph.
* `BordismPresentation.StringNets.isFaceValue_cornerValue`: the reading of a face with corner
  arcs.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s r w v u z q

section Row

variable {J : Type r} {β : Type w}

/-- The entries `m` of the sides `l` and then `j`, with the two entries `e`, `b` in every corner
after a side marked by `t`, the second entry of the last corner in front. -/
def cornerRow (t : J → Bool) (m e b : J → β) (l : List J) (j : J) : List β :=
  (bif t j then [b j] else []) ++
    (((l.flatMap fun i => m i :: bif t i then [e i, b i] else []) ++ [m j]) ++
      bif t j then [e j] else [])

/-- A row with a function applied to its entries. -/
theorem map_cornerRow {γ : Type z} (g : β → γ) (t : J → Bool) (m e b : J → β) (l : List J) (j : J) :
    (cornerRow t m e b l j).map g = cornerRow t (g ∘ m) (g ∘ e) (g ∘ b) l j := by
  cases h : t j <;> simp only [cornerRow, h, cond_true, cond_false, List.map_append, List.map_cons,
    List.map_nil, List.map_flatMap, Function.comp_apply] <;>
    congr 4 <;> funext i <;> cases t i <;> rfl

/-- An entry of a side is in the row. -/
theorem mem_cornerRow_side {t : J → Bool} {m e b : J → β} {l : List J} {j i : J}
    (hi : i ∈ l ++ [j]) : m i ∈ cornerRow t m e b l j := by
  simp only [List.mem_append, List.mem_singleton] at hi
  rcases hi with hi | rfl
  · simp only [cornerRow, List.mem_append, List.mem_flatMap]
    exact .inr (.inl (.inl ⟨i, hi, List.mem_cons_self⟩))
  · simp [cornerRow]

/-- The entries of a marked corner are in the row. -/
theorem mem_cornerRow_corner {t : J → Bool} {m e b : J → β} {l : List J} {j i : J}
    (hi : i ∈ l ++ [j]) (ht : t i = true) :
    e i ∈ cornerRow t m e b l j ∧ b i ∈ cornerRow t m e b l j := by
  simp only [List.mem_append, List.mem_singleton] at hi
  rcases hi with hi | rfl
  · simp only [cornerRow, List.mem_append, List.mem_flatMap]
    exact ⟨.inr (.inl (.inl ⟨i, hi, by simp [ht]⟩)), .inr (.inl (.inl ⟨i, hi, by simp [ht]⟩))⟩
  · simp [cornerRow, ht]

/-- The second entries of the marked corners form a part of the row. -/
theorem corners_subperm_cornerRow (t : J → Bool) (m e b : J → β) (l : List J) (j : J) :
    (((l ++ [j]).filter t).map b).Subperm (cornerRow t m e b l j) := by
  have key : ∀ l : List J, ((l.filter t).map b).Sublist
      (l.flatMap fun i => m i :: bif t i then [e i, b i] else []) := by
    intro l
    induction l with
    | nil => exact List.Sublist.refl _
    | cons i l ih =>
      cases h : t i
      · simpa [h] using ih.cons (m i)
      · simpa [h] using (ih.cons_cons (b i)).cons (e i) |>.cons (m i)
  cases h : t j
  · simpa [cornerRow, h, List.filter_append] using
      ((key l).trans (List.sublist_append_left _ [m j])).subperm
  · rw [List.filter_append, List.map_append]
    refine List.Subperm.trans ?_ (show (b j :: ((l.flatMap fun i =>
      m i :: bif t i then [e i, b i] else []) ++ [m j, e j])).Subperm _ from
        (List.Perm.of_eq (by simp [cornerRow, h])).subperm)
    simpa [h] using (List.perm_append_comm.subperm).trans
      (((key l).trans (List.sublist_append_left _ [m j, e j])).cons_cons (b j)).subperm

end Row

namespace LetterPairing

variable {ι : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : ι → C}
  {flip : ι → ι} {κ : Type z} {P : LetterPairing o flip} {nl : List (ι × κ)}
  {f : listObj o [] ⟶ listObj o (nl.map Prod.fst)}

/-- A strand round a picture. -/
theorem IsForest.pairAround {M : List (ι × κ)} {L L' : List ι}
    {c : listObj o [] ⟶ listObj o L} (hF : P.IsForest nl f M L c) (a : ι) {k : κ}
    (hk : k ∉ M.map Prod.snd) (h : [flip (flip a), flip a] = [a] ++ ([] ++ [flip a]))
    (h' : L' = [a] ++ (L ++ [flip a])) :
    P.IsForest nl f ((a, k) :: M ++ [(flip a, k)]) L'
      (P.unit (flip a) ≫ inWord [a] [flip a] h h' c) := by
  have hL := hF.letters_eq
  have h1 := hF.pair a k (L' := [flip a, a] ++ L) rfl rfl hk
  have h2 := h1.turn (U := [(flip a, k)]) (V := (a, k) :: M) (L' := L') (by simp [hL])
    (by simp [hL, h'])
  refine h2.congr rfl rfl ?_
  simp only [castIso_refl, Iso.refl_hom, Category.comp_id, List.map_cons, List.map_nil]
  have e := turn_unit (P := P) a (L₁ := [flip a, a]) (L₂ := [flip (flip a), flip a]) rfl rfl rfl h
    rfl
  simp only [inWord_whole, castIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id] at e
  rw [← inWord_exchange_values (A := [flip a, a]) (B := L) (L := [flip a, a] ++ L) (by simp)
      (by simp) rfl rfl (P.unit a) c,
    P.turn_comp (U := [flip a]) (V := [a]) (L := [flip a, a])
      (L' := [flip (flip a), flip a]) (T := [a]) (B := [flip a]) (lV := by simp)
      (lV' := by simp [hL]) (eA := by simp) (eB := by simp) (l := h) (l' := h') (h := rfl)
      (h' := h), e]

end LetterPairing

section Picture

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {J : Type r} {κ : Type z} {nl : List ((C × Bool) × κ)}
  {f : listObj lineLetter [] ⟶ listObj lineLetter (nl.map Prod.fst)}

/-- The picture of a word with strands inserted after some letters. -/
theorem isForest_insertArcs (A : C) (x : J → C × Bool) (t : J → Bool) (kx ka : J → κ) :
    ∀ (l : List J) {P S : List ((C × Bool) × κ)} {L L' : List (C × Bool)}
      {c : listObj lineLetter [] ⟶ listObj lineLetter L},
      linePairing.IsForest nl f (P ++ (l.map (fun i => (x i, kx i)) ++ S)) L c →
      ((l.filter t).map ka).Nodup →
      (∀ i ∈ l, t i = true → ka i ∉ (P ++ (l.map (fun i => (x i, kx i)) ++ S)).map Prod.snd) →
      ∀ (h : L = P.map Prod.fst ++ ((l.flatMap fun i => [x i]) ++ S.map Prod.fst))
        (h' : L' = P.map Prod.fst ++
          ((l.flatMap fun i => [x i] ++ cupLegs A (t i)) ++ S.map Prod.fst)),
        linePairing.IsForest nl f (P ++ ((l.flatMap fun i => (x i, kx i) ::
            bif t i then [((A, true), ka i), ((A, false), ka i)] else []) ++ S)) L'
          (c ≫ inWord (P.map Prod.fst) (S.map Prod.fst) h h' (insertArcs A x t l))
  | [], P, S, L, L', c, hF, _, _, h, h' => by
    refine hF.congr (by simp) (h.trans h'.symm) ?_
    exact congrArg (c ≫ ·) (inWord_id (P.map Prod.fst) (S.map Prod.fst) h h').symm
  | i :: l, P, S, L, L', c, hF, hn, hnew, h, h' => by
    cases ht : t i
    · have h1 := isForest_insertArcs A x t kx ka l (P := P ++ [(x i, kx i)]) (S := S) (L' := L')
        (hF.congr (l' := (P ++ [(x i, kx i)]) ++ (l.map (fun i => (x i, kx i)) ++ S)) (by simp) rfl
          (Category.comp_id c))
        (by simpa [ht] using hn)
        (fun i' hi' ht' => by simpa using hnew i' (List.mem_cons_of_mem _ hi') ht')
        (by simp [h]) (by simp [h', ht])
      refine h1.congr (by simp [ht]) rfl ?_
      simp only [castIso_refl, Iso.refl_hom, Category.comp_id]
      congr 1
      have e : ∀ b (hb : b = false), cornerArc A b =
          castLine (show [] = cupLegs A b by subst hb; rfl) := fun b hb => by subst hb; rfl
      simp only [insertArcs, blockLift, inWord_nest, e _ ht, castLine_eq, inWord_castIso,
        castIso_comp_inWord]
      exact eq_of_heq (inWord_heq _ _ (by simp) (by simp) (by simp [ht]) (by simp) _ _ _ _ _)
    · have hm : ka i ∉ (P ++ ((i :: l).map (fun i => (x i, kx i)) ++ S)).map Prod.snd :=
        hnew i List.mem_cons_self ht
      have h0 := (hF.congr (l' := (P ++ [(x i, kx i)]) ++ (l.map (fun i => (x i, kx i)) ++ S))
        (by simp) rfl (Category.comp_id c)).pairAt linePairing_isCyclic (A, false) (k := ka i)
          (L' := ((P ++ [(x i, kx i)]).map Prod.fst ++
            [(A, true), (A, false)]) ++ (l.map (fun i => (x i, kx i)) ++ S).map Prod.fst)
          (by simpa using hm) (by simp [h, ← List.map_eq_flatMap, Function.comp_def])
          (by simp [opposite])
      rw [List.filter_cons_of_pos ht, List.map_cons, List.nodup_cons] at hn
      have h1 := isForest_insertArcs A x t kx ka l
        (P := P ++ [(x i, kx i), ((A, true), ka i), ((A, false), ka i)]) (S := S) (L' := L')
        (h0.congr (by simp [opposite]) rfl (Category.comp_id _)) hn.2
        (fun i' hi' ht' => ?_) (by simp [← List.map_eq_flatMap, Function.comp_def])
        (by simp [h', ht])
      · refine h1.congr (by simp [ht]) rfl ?_
        simp only [castIso_refl, Iso.refl_hom, Category.comp_id, Category.assoc]
        congr 1
        have e : cornerArc A true = linePairing.unit (A, false) := (Category.comp_id _).symm
        simp only [insertArcs, blockLift, inWord_of_comp, inWord_nest]
        rw! [ht, e]
        refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
          (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _)) <;>
          simp [← List.map_eq_flatMap, Function.comp_def, cupLegs, optLeg]
      · have h2 := hnew i' (List.mem_cons_of_mem _ hi') ht'
        have h3 : ka i' ≠ ka i := fun e =>
          hn.1 (e ▸ List.mem_map_of_mem (List.mem_filter.2 ⟨hi', ht'⟩))
        simp at h2 ⊢
        tauto

/-- The picture with the strand round the outside, where there is one. -/
theorem isForest_outerArc (A : C) (k : κ) {M : List ((C × Bool) × κ)} {L : List (C × Bool)}
    {c : listObj lineLetter [] ⟶ listObj lineLetter L} (hF : linePairing.IsForest nl f M L c) :
    ∀ t : Bool, (t = true → k ∉ M.map Prod.snd) →
      linePairing.IsForest nl f ((bif t then [((A, false), k)] else []) ++
          (M ++ bif t then [((A, true), k)] else []))
        (optLeg (A, false) t ++ (L ++ optLeg (A, true) t))
        (outerArc A t ≫
          inWord (X := []) (optLeg (A, false) t) (optLeg (A, true) t) rfl rfl c)
  | true, hk => by
    have e : outerArc A true = linePairing.unit (A, true) := (Category.comp_id _).symm
    rw [e]
    exact hF.pairAround (A, false) (hk rfl) rfl rfl
  | false, _ => by
    refine hF.congr (by simp) (by simp) ?_
    refine Eq.trans ?_ (Category.id_comp _).symm
    simp [inWord_whole]

/-- **The picture of a node with strands that cut off corners.** -/
theorem isForest_cornerCups (A : C) (x : J → C × Bool) (t : J → Bool) (kx ka : J → κ)
    (l : List J) (j : J) {ψ : 𝟙_ C ⟶ lineObj ((l ++ [j]).map x)}
    (hF : linePairing.IsForest nl f ((l ++ [j]).map fun i => (x i, kx i)) ((l ++ [j]).map x) ψ)
    (hn : (((l ++ [j]).filter t).map ka).Nodup)
    (hnew : ∀ i ∈ l ++ [j], t i = true → ka i ∉ (l ++ [j]).map kx) :
    linePairing.IsForest nl f (cornerRow t (fun i => (x i, kx i)) (fun i => ((A, true), ka i))
        (fun i => ((A, false), ka i)) l j) _ (cornerCups A x t l j ψ) := by
  have hn' : ((l.filter t).map ka).Nodup :=
    hn.sublist ((List.sublist_append_left l [j]).filter t |>.map ka)
  have h1 := isForest_insertArcs A x t kx ka l (P := []) (S := [(x j, kx j)])
    (L' := (l.flatMap fun i => [x i] ++ cupLegs A (t i)) ++ [x j])
    (hF.congr (by simp) rfl (Category.comp_id ψ)) hn'
    (fun i hi ht => by simpa [Function.comp_def] using hnew i (List.mem_append_left _ hi) ht)
    (by simp [List.map_eq_flatMap]) rfl
  refine isForest_outerArc A (ka j) h1 (t j) fun ht hm => ?_
  simp only [List.nil_append, List.map_append, List.map_flatMap, List.mem_append,
    List.mem_flatMap, List.map_cons, List.map_nil, List.mem_singleton] at hm
  rcases hm with ⟨i, hi, hm⟩ | hm
  · cases ht' : t i <;> simp only [ht', cond_true, cond_false, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false, or_self] at hm
    · exact hnew j (List.mem_append_right _ List.mem_cons_self) ht
        (hm ▸ List.mem_map_of_mem (List.mem_append_left _ hi))
    · rcases hm with hm | hm
      · exact hnew j (List.mem_append_right _ List.mem_cons_self) ht
          (hm ▸ List.mem_map_of_mem (List.mem_append_left _ hi))
      · rw [List.filter_append, List.map_append, List.nodup_append] at hn
        exact hn.2.2 _ (List.mem_map_of_mem (List.mem_filter.2 ⟨hi, ht'⟩)) _
          (List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_singleton_self j, ht⟩)) hm.symm
  · exact hnew j (List.mem_append_right _ List.mem_cons_self) ht
      (hm ▸ List.mem_map_of_mem (List.mem_append_right _ List.mem_cons_self))

end Picture

section Legs

variable {C : Type u} {J : Type r}

/-- The legs of a star with arcs in some corners: one on every side, and the end and start of an
arc in every marked corner after it. -/
abbrev cornerLegs (A : C) (x : J → C × Bool) (t : J → Bool) (star stop start : J → ℂ)
    (l : List J) (j : J) : List (Leg C) :=
  cornerRow t (fun i => ⟨star i, x i⟩) (fun i => ⟨stop i, (A, true)⟩)
    (fun i => ⟨start i, (A, false)⟩) l j

/-- The colours of the legs of a star with arcs in some corners. -/
theorem map_colour_cornerLegs (A : C) (x : J → C × Bool) (t : J → Bool) (star stop start : J → ℂ)
    (l : List J) (j : J) :
    (cornerLegs A x t star stop start l j).map Leg.colour =
      optLeg (A, false) (t j) ++
        (((l.flatMap fun i => [x i] ++ cupLegs A (t i)) ++ [x j]) ++ optLeg (A, true) (t j)) := by
  rw [map_cornerRow]
  simp only [cornerRow, Function.comp_apply]
  congr 4
  funext i
  cases t i <;> rfl

end Legs

section Graph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S}
  {h : ℂ → S} {Q : Set ℂ} {sm : ℂ → Stop}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- No leg stops inside a part of an edge that stays in the piece. -/
theorem HasLegs.notMem_legStops_of_subset {G : GraphData C S} {L : List (Leg C)} (hQ : IsPiece Q)
    (hs : IsStopMap G h sm) (H : HasLegs G h Q L) {e : Fin G.numEdges} {τ₀ τ₁ τ : ℝ}
    (hsub : G.edge e '' Icc τ₀ τ₁ ⊆ h '' Q) (hτ : τ ∈ Ioo τ₀ τ₁) :
    ((e : ℕ), τ) ∉ legStops sm L := by
  intro hm
  obtain ⟨y, hy, hys⟩ := mem_legStops.1 hm
  obtain ⟨e', τ', -, -, -, hsy, hev⟩ :=
    (H.isLegAt y hy).exists_stop hs (hQ.subset (hQ.frontier_subset (H.mem_frontier y hy)))
  rw [hsy, Prod.mk.injEq] at hys
  obtain ⟨e1, rfl⟩ := hys
  obtain rfl := Fin.ext e1
  have hin : ∀ᶠ r in 𝓝[≠] τ', (r < τ' ↔ y.colour.2 = true) := by
    filter_upwards [hev, nhdsWithin_le_nhds (Icc_mem_nhds hτ.1 hτ.2)] with r hr hr'
    exact hr.1 (hsub ⟨r, hr', rfl⟩)
  obtain ⟨r₀, hr₀, h₀⟩ := ((hin.filter_mono (nhdsWithin_mono τ'
    (show Iio τ' ⊆ {τ'}ᶜ from fun r hr => ne_of_lt hr))).and
    (self_mem_nhdsWithin (s := Iio τ'))).exists
  obtain ⟨r₁, hr₁, h₁⟩ := ((hin.filter_mono (nhdsWithin_mono τ'
    (show Ioi τ' ⊆ {τ'}ᶜ from fun r hr => ne_of_gt hr))).and
    (self_mem_nhdsWithin (s := Ioi τ'))).exists
  exact lt_asymm (mem_Ioi.1 h₁) (hr₁.2 (hr₀.1 h₀))

variable [PivotalCategoryB C] [T2Space S]

/-- **The value of a star with arcs that cut off corners.** In a piece with the one vertex `v`
the half-edge `a i` runs inside to the leg on the side `i`, and for every side `i` marked by `t`
a part of an edge runs inside from `start i` to `stop i`.  The value on these legs is the colour
of the vertex with these corners cut off. -/
theorem hasValue_cornerLegs (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) {v : Fin G.numVertices}
    (hvQ : G.vertex v ∈ h '' Q) (hone : ∀ w, G.vertex w ∈ h '' Q → w = v)
    (hwhole : ∀ e, ¬ G.edge e '' Icc 0 1 ⊆ h '' Q) {J : Type r} (A : C) (x : J → C × Bool)
    (t : J → Bool) (l : List J) (j : J) (a : J → Fin G.numEdges × Bool)
    (star stop start : J → ℂ) (hhe : G.halfEdges v = (l ++ [j]).map a)
    (he : G.ends v = (l ++ [j]).map x)
    (hstar : ∀ i ∈ l ++ [j], ∃ τ ∈ Icc (0 : ℝ) 1, G.germ (a i) τ = h (star i) ∧
      G.germ (a i) '' Icc 0 τ ⊆ h '' Q)
    (harc : ∀ i ∈ l ++ [j], t i = true → ∃ e, ∃ τ₀ ∈ Icc (0 : ℝ) 1, ∃ τ₁ ∈ Icc (0 : ℝ) 1,
      τ₀ < τ₁ ∧ G.edge e τ₀ = h (start i) ∧ G.edge e τ₁ = h (stop i) ∧
        G.edge e '' Icc τ₀ τ₁ ⊆ h '' Q)
    (H : HasLegs G.toGraphData h Q (cornerLegs A x t star stop start l j)) :
    HasValue G.toGraphData h Q (cornerLegs A x t star stop start l j)
      (cornerCups A x t l j (G.vertexColour v ≫ castLine he) ≫
        castLine (map_colour_cornerLegs A x t star stop start l j).symm) := by
  set L := cornerLegs A x t star stop start l j with hL
  -- a value on these legs
  have hi : (interior Q).Nonempty := by
    obtain ⟨z, hz, hzv⟩ := hvQ
    exact ⟨z, by_contra fun hn => H.vertex_ne z ⟨subset_closure hz, hn⟩ v hzv.symm⟩
  obtain ⟨L₀, c₀, hv₀⟩ := exists_hasValue G hd hQ (isTransverse_of_hasLegs G hd hQ hi H)
  obtain ⟨c, ht⟩ := exists_turned ((hasLegs_of_hasValue G hd hv₀ hQ).isRotated G hi H) c₀
  have hv : HasValue G.toGraphData h Q L c := ht.hasValue hv₀
  obtain ⟨sm, hs⟩ := exists_isStopMap (h := h) G
  have hnone := fun {e : Fin G.numEdges} {τ₀ τ₁ τ : ℝ} =>
    H.notMem_legStops_of_subset (e := e) (τ₀ := τ₀) (τ₁ := τ₁) (τ := τ) hQ hs
  set T := legStops sm L with hT
  have hTfin : T.Finite := stopSet_finite _
  have hfr : ∀ y ∈ L, y.point ∈ unitSquare := fun y hy =>
    hQ.subset (hQ.frontier_subset (H.mem_frontier y hy))
  have hTI : ∀ p ∈ T, p.2 ∈ Ioo (0 : ℝ) 1 := by
    intro p hp
    obtain ⟨y, hy, rfl⟩ := mem_legStops.1 hp
    obtain ⟨e, τ, hτ, -, -, hsy, -⟩ := (H.isLegAt y hy).exists_stop hs (hfr y hy)
    rw [hsy]
    exact hτ
  -- the keys of the half-edges
  have hcol : ∀ i ∈ l ++ [j], (G.colour (a i).1, (a i).2) = x i :=
    List.map_inj_left.1 (by rw [← he, GraphData.ends, hhe, List.map_map]; rfl)
  have hkx : ∀ i ∈ l ++ [j], stopKey T (sm (star i)) (x i).2 =
      Sum.inr (((a i).1 : ℕ), (a i).2) := by
    intro i hi'
    have hmem : (⟨star i, x i⟩ : Leg C) ∈ L := mem_cornerRow_side hi'
    obtain ⟨τ, hτ, hg, hsub⟩ := hstar i hi'
    rw [← hcol i hi']
    generalize a i = ai at hg hsub
    obtain ⟨e, b⟩ := ai
    have hτc : cond b τ (1 - τ) ∈ Icc (0 : ℝ) 1 := by
      cases b
      · exact ⟨sub_nonneg.2 hτ.2, sub_le_self _ hτ.1⟩
      · exact hτ
    have hτi := mem_Ioo_of_edge_eq G hτc hg (H.vertex_ne _ (H.mem_frontier _ hmem))
    rw [hs _ (hfr _ hmem) e _ hτi hg]
    cases b <;> simp only [stopKey, cond_true, cond_false] at hτi ⊢
    · rw [if_neg]
      rintro ⟨r, hr, hrT⟩
      refine hnone (e := e) (τ₀ := 1 - τ) (τ₁ := 1) ?_ ⟨hr, (hTI _ hrT).2⟩ hrT
      rintro _ ⟨u, hu, rfl⟩
      exact hsub ⟨1 - u, ⟨sub_nonneg.2 hu.2, by linarith [hu.1]⟩, by simp [GraphData.germ]⟩
    · rw [if_neg]
      rintro ⟨r, hr, hrT⟩
      refine hnone (e := e) (τ₀ := 0) (τ₁ := τ) ?_ ⟨(hTI _ hrT).1, hr⟩ hrT
      rintro _ ⟨u, hu, rfl⟩
      exact hsub ⟨u, hu, rfl⟩
  -- the keys of the arcs
  have hka : ∀ i ∈ l ++ [j], t i = true →
      stopKey T (sm (stop i)) true = Sum.inl (sm (start i)) ∧
        stopKey T (sm (start i)) false = Sum.inl (sm (start i)) := by
    intro i hi' hti
    obtain ⟨hmem₁, hmem₀⟩ := mem_cornerRow_corner (t := t)
      (m := fun i => (⟨star i, x i⟩ : Leg C)) (e := fun i => ⟨stop i, (A, true)⟩)
      (b := fun i => ⟨start i, (A, false)⟩) hi' hti
    obtain ⟨e, τ₀, hτ₀, τ₁, hτ₁, hlt, h₀, h₁, hsub⟩ := harc i hi' hti
    have h₀' := hs _ (hfr _ hmem₀) e τ₀
      (mem_Ioo_of_edge_eq G hτ₀ h₀ (H.vertex_ne _ (H.mem_frontier _ hmem₀))) h₀
    have h₁' := hs _ (hfr _ hmem₁) e τ₁
      (mem_Ioo_of_edge_eq G hτ₁ h₁ (H.vertex_ne _ (H.mem_frontier _ hmem₁))) h₁
    dsimp only at h₀' h₁'
    have hT₀ : ((e : ℕ), τ₀) ∈ T := mem_legStops.2 ⟨_, hmem₀, h₀'⟩
    have hT₁ : ((e : ℕ), τ₁) ∈ T := mem_legStops.2 ⟨_, hmem₁, h₁'⟩
    have hgr : IsGreatest (stopsBefore T ((e : ℕ), τ₁)) τ₀ :=
      ⟨⟨hlt, hT₀⟩, fun r hr => not_lt.1 fun hr' => hnone hsub ⟨hr', hr.1⟩ hr.2⟩
    rw [h₀', h₁']
    simp only [stopKey]
    exact ⟨by rw [if_pos ⟨τ₀, hgr.1⟩, hgr.csSup_eq], by rw [if_pos ⟨τ₁, hlt, hT₁⟩]⟩
  -- the picture
  let kx : J → PartKey := fun i => Sum.inr (((a i).1 : ℕ), (a i).2)
  let ka : J → PartKey := fun i => Sum.inl (sm (start i))
  have hkey : keyed T (L.map (markLeg sm)) =
      cornerRow t (fun i => (x i, kx i)) (fun i => ((A, true), ka i))
        (fun i => ((A, false), ka i)) l j := by
    rw [hL, cornerLegs, map_cornerRow, keyed, map_cornerRow]
    simp only [cornerRow, Function.comp_apply, markLeg, kx, ka]
    have hj : j ∈ l ++ [j] := List.mem_append_right _ List.mem_cons_self
    congr 1
    · cases hti : t j
      · rfl
      · simp [(hka j hj hti).2]
    congr 1
    · rw [hkx j hj]
      congr 1
      refine List.flatMap_congr fun i hi' => ?_
      have hmem := List.mem_append_left [j] hi'
      cases hti : t i
      · simp [hkx i hmem]
      · simp [hkx i hmem, hka i hmem hti]
    · cases hti : t j
      · rfl
      · simp [(hka j hj hti).1]
  have hnd : (((l ++ [j]).filter t).map fun i => sm (start i)).Nodup := by
    obtain ⟨l', hp, hsl⟩ := corners_subperm_cornerRow t (fun i => sm (star i))
      (fun i => sm (stop i)) (fun i => sm (start i)) l j
    refine hp.nodup_iff.1 (hsl.nodup ?_)
    have := H.nodup_stops hd hQ hs
    rwa [hL, cornerLegs, map_cornerRow, map_cornerRow] at this
  have hN : IsNode G.toGraphData h Q (nodeLegs G.toGraphData v)
      (G.vertexColour v ≫ castLine (map_fst_nodeLegs G.toGraphData v).symm) := .vertex v hvQ
  have hnode : linePairing.IsForest (nodeLegs G.toGraphData v)
      (G.vertexColour v ≫ castLine (map_fst_nodeLegs G.toGraphData v).symm)
      ((l ++ [j]).map fun i => (x i, kx i)) ((l ++ [j]).map x)
      (G.vertexColour v ≫ castLine he) := by
    refine LetterPairing.IsForest.node.congr ?_ ((map_fst_nodeLegs G.toGraphData v).trans he) ?_
    · rw [nodeLegs, hhe, List.map_map]
      exact List.map_congr_left fun i hi' => Prod.ext (hcol i hi') rfl
    · simp [castLine, castIso]
  have hF := isForest_cornerCups A x t kx ka l j hnode
    (by simpa [ka, List.map_map, Function.comp_def] using hnd.map Sum.inl_injective)
    (fun i _ _ => by simp [kx, ka])
  have hG := isForest_of_hasValue G hd hs hv hQ
    (fun u w hu hw => (hone u hu).trans (hone w hw).symm) hwhole hN
  rw [← hT, hkey] at hG
  have hval : c = cornerCups A x t l j (G.vertexColour v ≫ castLine he) ≫
      castLine (map_colour_cornerLegs A x t star stop start l j).symm :=
    LetterPairing.IsForest.value_unique linePairing_isCyclic hC.isCentral hN.nodup_keys _ le_rfl
      hG (hF.congr rfl (map_colour_cornerLegs A x t star stop start l j).symm
        (by simp [castLine, castIso]))
  exact hval ▸ hv

omit [PivotalCategoryB C] [T2Space S] [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- Legs listed along the rim that are all the legs are a list of the legs. -/
theorem IsRimList.hasLegs {G : GraphData C S} {L : List (Leg C)} (hr : IsRimList L)
    (hfr : ∀ y ∈ L, y.point ∈ frontier unitSquare)
    (hat : ∀ y ∈ L, IsLegAt G h unitSquare y)
    (hex : ∀ z ∈ frontier unitSquare, h z ∈ G.support → ∃ y ∈ L, y.point = z)
    (hne : ∀ z ∈ frontier unitSquare, ∀ v, G.vertex v ≠ h z) :
    HasLegs G h unitSquare L := by
  have hnd : (L.map Leg.point).Nodup := List.pairwise_map.2
    (hr.imp fun {x y} hxy (e : x.point = y.point) => by rw [e] at hxy; exact hxy.asymm hxy)
  exact ⟨hfr, hat, hnd, fun z hz => hr.isCcwList.of_interior isPiece_unitSquare.convex
    (interior_unitSquare.symm ▸ squareCentre_mem) hz hfr hnd, hex, hne⟩

/-- **The reading of a face with corner arcs.** The legs listed along the rim are the sides of
the walk round `f`, with an arc round `p` in every corner at `p`. -/
theorem isFaceValue_cornerValue (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) {D V E F : Type q} [Finite D] {M : CombinatorialMapB D V E F}
    (o : _root_.StringNet.Orientation M) (base : F → D) (p : V) (A : C) (X : E → C) (f : F)
    {v : Fin G.numVertices} (hvQ : G.vertex v ∈ h '' unitSquare)
    (hone : ∀ w, G.vertex w ∈ h '' unitSquare → w = v)
    (hwhole : ∀ e, ¬ G.edge e '' Icc 0 1 ⊆ h '' unitSquare) (a : D → Fin G.numEdges × Bool)
    (star stop start : D → ℂ)
    (hhe : G.halfEdges v = (_root_.StringNet.walk M (base f)).map a)
    (he : G.ends v = (_root_.StringNet.walk M (base f)).map (dartLeg o X))
    {ψ : 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base X f}
    (hψ : HEq (G.vertexColour v) ψ)
    (hstar : ∀ d ∈ _root_.StringNet.walk M (base f), ∃ τ ∈ Icc (0 : ℝ) 1,
      G.germ (a d) τ = h (star d) ∧ G.germ (a d) '' Icc 0 τ ⊆ h '' unitSquare)
    (harc : ∀ d ∈ _root_.StringNet.walk M (base f), M.vert ((M.rot⁻¹ * M.flip) d) = p →
      ∃ e, ∃ τ₀ ∈ Icc (0 : ℝ) 1, ∃ τ₁ ∈ Icc (0 : ℝ) 1, τ₀ < τ₁ ∧ G.edge e τ₀ = h (start d) ∧
        G.edge e τ₁ = h (stop d) ∧ G.edge e '' Icc τ₀ τ₁ ⊆ h '' unitSquare)
    (H : HasLegs G.toGraphData h unitSquare (cornerLegs A (dartLeg o X)
      (fun d => startsAt (M := M) p ((M.rot⁻¹ * M.flip) d)) star stop start
      (List.iterate (M.rot⁻¹ * M.flip) (base f)
        (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f) - 1))
      ((⇑(M.rot⁻¹ * M.flip))^[Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f) - 1]
        (base f))))
    (hr : IsRimList (cornerLegs A (dartLeg o X)
      (fun d => startsAt (M := M) p ((M.rot⁻¹ * M.flip) d)) star stop start
      (List.iterate (M.rot⁻¹ * M.flip) (base f)
        (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f) - 1))
      ((⇑(M.rot⁻¹ * M.flip))^[Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f) - 1]
        (base f)))) :
    IsFaceValue G.toGraphData h _ (cornerValue o base p A X f ψ) := by
  rw [walk_eq_concat] at hhe he hstar harc
  have hv := hasValue_cornerLegs hC G hd isPiece_unitSquare hvQ hone hwhole A (dartLeg o X)
    (fun d => startsAt (M := M) p ((M.rot⁻¹ * M.flip) d)) _ _ a star stop start hhe he hstar
    (fun d hd' ht => harc d hd' (@of_decide_eq_true _ (Classical.propDecidable _) ht)) H
  refine ⟨_, hr, (map_colour_cornerLegs _ _ _ _ _ _ _ _).trans (flatMap_crossSide o base p A X f),
    ?_⟩
  convert hv using 1
  simp only [cornerValue, castLine, Category.assoc, eqToHom_trans]
  congr 2
  exact eq_of_heq ((comp_eqToHom_heq ψ _).trans (hψ.symm.trans (comp_eqToHom_heq _ _).symm))

end Graph

end BordismPresentation.StringNets
