import Canon.Lemmas.BordismPresentation.StringNet.Closed.CornerForest
import Canon.Lemmas.BordismPresentation.StringNet.Marked.DiscVertex

/-!
# A vertex with an edge from a marked point and arcs that cut off corners

In a piece with one vertex whose first half-edge leads to a marked point the value is the colour of
the vertex with arcs inserted at the corners.

## Main definitions and results

* `BordismPresentation.StringNets.arcLegs`: the legs.
* `BordismPresentation.StringNets.hasValue_markedCorner`: the value.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set
open _root_.BordismPresentation.StringNet

universe s r v u w

section Words

variable {ι : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : ι → C}

/-- Morphisms on the blocks of a list of values. -/
theorem blockLift_map {κ κ' : Type*} {a b : κ → List ι} (f : κ' → κ)
    (g : ∀ i, listObj o (a i) ⟶ listObj o (b i)) (l : List κ') :
    HEq (blockLift g (l.map f)) (blockLift (fun i => g (f i)) l) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have key : ∀ {P P' Q Q' : List ι} (hP : P = P') (hQ : Q = Q')
        {u : listObj o P ⟶ listObj o Q} {u' : listObj o P' ⟶ listObj o Q'} (hu : HEq u u'),
        HEq (inWord (o := o) (L' := b (f i) ++ P) [] P rfl rfl (g (f i)) ≫
            inWord (o := o) (L' := b (f i) ++ Q) (b (f i)) [] (by simp) (by simp) u)
          (inWord (o := o) (L' := b (f i) ++ P') [] P' rfl rfl (g (f i)) ≫
            inWord (o := o) (L' := b (f i) ++ Q') (b (f i)) [] (by simp) (by simp) u') := by
      rintro P _ Q _ rfl rfl u _ ⟨⟩
      rfl
    exact key (List.flatMap_map ..) (List.flatMap_map ..) ih

/-- A morphism after the first letter of a word. -/
theorem inWord_letter (i : ι) {X Y L L' : List ι} (g : listObj o X ⟶ listObj o Y)
    (h : L = [i] ++ (X ++ [])) (h' : L' = [i] ++ (Y ++ [])) (k : L = i :: X) (k' : i :: Y = L') :
    inWord [i] [] h h' g = (castIso o k).hom ≫ o i ◁ g ≫ (castIso o k').hom := by
  subst k k'
  simp [inWord, onLeft_nil, onRight_comp, onRight_castIso]
  simp [onRight]

end Words

section Arcs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {J : Type r} (A : C) (x : J → C × Bool) (t : J → Bool)

/-- Without an arc in the first corner the arcs are inserted after the first letter. -/
theorem insertArcs_cons {i : J} (hi : t i = false) (l : List J)
    (h : x i :: (l.flatMap fun i => [x i] ++ cupLegs A (t i)) =
      (i :: l).flatMap fun i => [x i] ++ cupLegs A (t i)) :
    insertArcs A x t (i :: l) = lineLetter (x i) ◁ insertArcs A x t l ≫ castLine h := by
  have key : ∀ {b : Bool} (hb : b = false) {P Q : List (C × Bool)} (g : lineObj P ⟶ lineObj Q)
      (h : x i :: Q = ([x i] ++ cupLegs A b) ++ Q),
      inWord (o := lineLetter) (L' := ([x i] ++ cupLegs A b) ++ P) [] P rfl rfl
          (inWord (o := lineLetter) (L := [x i]) (L' := [x i] ++ cupLegs A b) (X := []) [x i] []
              (by simp) (by simp) (cornerArc A b)) ≫
        inWord (o := lineLetter) (L' := ([x i] ++ cupLegs A b) ++ Q) ([x i] ++ cupLegs A b) []
          (by simp) (by simp) g =
      lineLetter (x i) ◁ g ≫ castLine h := by
    rintro _ rfl P Q g h
    change inWord (o := lineLetter) [] P _ _ (inWord (o := lineLetter) [x i] [] _ _ (𝟙 _)) ≫
      inWord (o := lineLetter) [x i] [] _ _ g = _
    rw [inWord_id, inWord_castIso, castIso_comp_inWord, inWord_letter (x i) g _ _ rfl h]
    simp
  exact key hi _ h

/-- Without an arc in the last corner all arcs are inserted between the letters. -/
theorem cornerCups_eq_insertArcs {l : List J} {j : J} (hj : t j = false)
    (ψ : 𝟙_ C ⟶ lineObj ((l ++ [j]).map x))
    (k : optLeg (A, false) (t j) ++ (((l.flatMap fun i => [x i] ++ cupLegs A (t i)) ++ [x j]) ++
      optLeg (A, true) (t j)) = (l ++ [j]).flatMap fun i => [x i] ++ cupLegs A (t i)) :
    cornerCups A x t l j ψ ≫ castLine k =
      ψ ≫ castLine List.map_eq_flatMap ≫ insertArcs A x t (l ++ [j]) := by
  have key := cornerCups_eq_closingArc A x t l j hj rfl (ψ ≫ castLine List.map_eq_flatMap) ψ
    (by simp [castLine]) (by simp) (by simp) k
  rw [← key]
  change 𝟙 (listObj lineLetter []) ≫ inWord (o := lineLetter) (X := []) [] [] _ _ _ ≫
    inWord (o := lineLetter) [] [] _ _ (insertArcs A x t (l ++ [j])) ≫
      inWord (o := lineLetter) _ [] _ _ (𝟙 (listObj lineLetter [])) = _
  rw [inWord_id, inWord_whole, inWord_whole]
  simp [castLine_eq]

/-- **Arcs in the corners of a vertex with a strand from a marked point** are arcs in the value of
which this strand is the source. -/
theorem cornerCups_bendDisc (y : Center C) {l : List J} {j : J} (hj : t j = false)
    {ψ : y.1 ⟶ lineObj ((l ++ [j]).map x)}
    {ψ' : 𝟙_ C ⟶ lineObj ((none :: l.map some ++ [some j]).map fun i => i.elim (y.1, false) x)}
    (hψ : HEq ψ' (bendDisc (some y) ψ)) :
    HEq (cornerCups A (fun i => i.elim (y.1, false) x) (fun i => i.elim false t)
        (none :: l.map some) (some j) ψ')
      (bendDisc (some y)
        (ψ ≫ castLine (List.map_eq_flatMap ..) ≫ insertArcs A x t (l ++ [j]))) := by
  have key : ∀ {P P' Q Q' R R' : List (C × Bool)} {f : y.1 ⟶ lineObj P}
      {f' : 𝟙_ C ⟶ lineObj P'} {g : lineObj Q ⟶ lineObj R} {g' : lineObj Q' ⟶ lineObj R'}
      (_ : P' = (y.1, false) :: P) (_ : Q' = (y.1, false) :: Q) (_ : R' = (y.1, false) :: R)
      (_ : HEq f' (bendDisc (some y) f)) (_ : HEq g' (lineLetter (y.1, false) ◁ g))
      (h : P' = Q') (k : P = Q),
      HEq (f' ≫ castLine h ≫ g') (bendDisc (some y) (f ≫ castLine k ≫ g)) := by
    rintro P _ Q _ R _ f f' g g' rfl rfl rfl hf hg h rfl
    obtain rfl := (eq_of_heq hf).symm
    obtain rfl := (eq_of_heq hg).symm
    refine heq_of_eq (Eq.trans ?_ (bendDisc_comp (some y) f (castLine rfl ≫ g)).symm)
    refine congrArg (CategoryStruct.comp (bendDisc (some y) f)) ?_
    change 𝟙 (lineObj ((y.1, false) :: P)) ≫ lineLetter (y.1, false) ◁ g =
      lineLetter (y.1, false) ◁ (𝟙 (lineObj P) ≫ g)
    rw [Category.id_comp, Category.id_comp]
  have e : (none :: l.map some ++ [some j] : List (Option J)) = none :: (l ++ [j]).map some := by
    simp
  have hm : ∀ {P P' Q Q' : List (C × Bool)} {g : lineObj P ⟶ lineObj Q}
      {g' : lineObj P' ⟶ lineObj Q'} (_ : P' = P) (_ : Q' = Q) (_ : HEq g' g),
      HEq (lineLetter (y.1, false) ◁ g') (lineLetter (y.1, false) ◁ g) := by
    rintro P _ Q _ g _ rfl rfl ⟨⟩
    rfl
  have h1 := cornerCups_eq_insertArcs A (fun i : Option J => i.elim (y.1, false) x)
    (fun i => i.elim false t) (l := none :: l.map some) (j := some j) hj ψ' (by simp [hj])
  refine ((comp_eqToHom_heq _ _).symm.trans (heq_of_eq h1)).trans
    (key (by simp) (by simp [List.flatMap_map]) (by simp [List.flatMap_map]) hψ ?_ _ _)
  refine (congr_arg_heq (insertArcs A (fun i : Option J => i.elim (y.1, false) x)
    (fun i => i.elim false t)) e).trans ?_
  rw [insertArcs_cons A _ _ rfl _ rfl]
  exact (comp_eqToHom_heq _ _).trans
    (hm (List.flatMap_map ..) (List.flatMap_map ..) (blockLift_map some _ _))

end Arcs

section Legs

variable {C : Type u} {J : Type r}

/-- The legs of a vertex in a polygon: one on every side, and the end and the start of an arc in
every marked corner after it. -/
def arcLegs (A : C) (x : J → C × Bool) (t : J → Bool) (star stop start : J → ℂ) (l : List J) :
    List (Leg C) :=
  l.flatMap fun i => ⟨star i, x i⟩ ::
    bif t i then [⟨stop i, (A, true)⟩, ⟨start i, (A, false)⟩] else []

/-- The colours of these legs. -/
theorem map_colour_arcLegs (A : C) (x : J → C × Bool) (t : J → Bool) (star stop start : J → ℂ)
    (l : List J) : (arcLegs A x t star stop start l).map Leg.colour =
      l.flatMap fun i => [x i] ++ cupLegs A (t i) := by
  rw [arcLegs, List.map_flatMap]
  exact List.flatMap_congr fun i _ => by cases t i <;> rfl

/-- The legs of a vertex with a strand from a marked point are legs of a star with arcs. -/
theorem cornerLegs_option (A : C) (a : C × Bool) (x : J → C × Bool) (t : J → Bool) (z : ℂ)
    (star stop start : J → ℂ) (l : List J) {j : J} (hj : t j = false) :
    cornerLegs A (fun i : Option J => i.elim a x) (fun i => i.elim false t)
        (fun i => i.elim z star) (fun i => i.elim z stop) (fun i => i.elim z start)
        (none :: l.map some) (some j) =
      ⟨z, a⟩ :: arcLegs A x t star stop start (l ++ [j]) := by
  simp [cornerLegs, cornerRow, arcLegs, hj, List.flatMap_map]

end Legs

open scoped Manifold

variable {C : Type u} {J : Type r} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S}
  {h : ℂ → S} {Q : Set ℂ}

/-- An edge with a leg leaves the piece. -/
theorem HasLegs.not_edge_subset [T2Space S] {G : ColouredGraph C σ U'} {L : List (Leg C)}
    (H : HasLegs G.toGraphData h Q L) (hQ : IsPiece Q) {y : Leg C} (hy : y ∈ L)
    {a : Fin G.numEdges × Bool} {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hg : G.germ a τ = h y.point) : ¬ G.edge a.1 '' Icc 0 1 ⊆ h '' Q := by
  intro hsub
  obtain ⟨sm, hs⟩ := exists_isStopMap (h := h) G
  have hfr := H.mem_frontier y hy
  have hτc : cond a.2 τ (1 - τ) ∈ Icc (0 : ℝ) 1 := by
    cases a.2
    · exact ⟨sub_nonneg.2 hτ.2, sub_le_self _ hτ.1⟩
    · exact hτ
  have hτi := mem_Ioo_of_edge_eq G hτc hg (H.vertex_ne _ hfr)
  exact H.notMem_legStops_of_subset hQ hs hsub hτi
    (mem_legStops.2 ⟨y, hy, hs _ (hQ.subset (hQ.frontier_subset hfr)) a.1 _ hτi hg⟩)

variable [PivotalCategoryB C] [T2Space S]

/-- **The value of a vertex with an edge from a marked point** and arcs that cut off corners. -/
theorem hasValue_markedCorner (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) {v : Fin G.numVertices}
    (hvQ : G.vertex v ∈ h '' Q) (hone : ∀ w, G.vertex w ∈ h '' Q → w = v) (A : C) (y : Center C)
    (x : J → C × Bool) (t : J → Bool) (l : List J) (j : J) (hj : t j = false)
    (a₀ : Fin G.numEdges × Bool) (a : J → Fin G.numEdges × Bool) (z : ℂ) (star stop start : J → ℂ)
    (hhe : G.halfEdges v = a₀ :: (l ++ [j]).map a)
    (he : G.ends v = (y.1, false) :: (l ++ [j]).map x)
    {ψ : y.1 ⟶ lineObj ((l ++ [j]).map x)}
    (hψ : G.vertexColour v ≫ castLine he = bendDisc (some y) ψ)
    (hleg : ∃ τ ∈ Icc (0 : ℝ) 1, G.germ a₀ τ = h z ∧ G.germ a₀ '' Icc 0 τ ⊆ h '' Q)
    (hstar : ∀ i ∈ l ++ [j], ∃ τ ∈ Icc (0 : ℝ) 1, G.germ (a i) τ = h (star i) ∧
      G.germ (a i) '' Icc 0 τ ⊆ h '' Q)
    (harc : ∀ i ∈ l ++ [j], t i = true → ∃ e, ∃ τ₀ ∈ Icc (0 : ℝ) 1, ∃ τ₁ ∈ Icc (0 : ℝ) 1,
      τ₀ < τ₁ ∧ G.edge e τ₀ = h (start i) ∧ G.edge e τ₁ = h (stop i) ∧
        G.edge e '' Icc τ₀ τ₁ ⊆ h '' Q)
    (H : HasLegs G.toGraphData h Q
      (⟨z, (y.1, false)⟩ :: arcLegs A x t star stop start (l ++ [j]))) :
    HasValue G.toGraphData h Q (⟨z, (y.1, false)⟩ :: arcLegs A x t star stop start (l ++ [j]))
      (bendDisc (some y) (ψ ≫ castLine (List.map_eq_flatMap ..) ≫ insertArcs A x t (l ++ [j])) ≫
        castLine (congrArg ((y.1, false) :: ·)
          (map_colour_arcLegs A x t star stop start (l ++ [j])).symm)) := by
  have hwhole : ∀ e, ¬ G.edge e '' Icc 0 1 ⊆ h '' Q := by
    intro e hsub
    have hv := hone (G.source e) (hsub ⟨0, by simp, G.edge_zero e⟩)
    have hm : (e, true) ∈ G.halfEdges v := (G.mem_halfEdges v (e, true)).2 hv
    rw [hhe, List.mem_cons, List.mem_map] at hm
    rcases hm with rfl | ⟨i, hi, hi'⟩
    · obtain ⟨τ, hτ, hg, -⟩ := hleg
      exact H.not_edge_subset hQ List.mem_cons_self hτ hg hsub
    · obtain ⟨τ, hτ, hg, -⟩ := hstar i hi
      exact H.not_edge_subset hQ (List.mem_cons_of_mem _
        (List.mem_flatMap.2 ⟨i, hi, List.mem_cons_self⟩)) hτ hg (by rw [hi']; exact hsub)
  have e : (none :: l.map some ++ [some j] : List (Option J)) = none :: (l ++ [j]).map some := by
    simp
  have he' : G.ends v =
      (none :: l.map some ++ [some j]).map fun i : Option J => i.elim (y.1, false) x := by
    rw [e, he, List.map_cons, List.map_map]
    rfl
  have hv := hasValue_cornerLegs hC G hd hQ hvQ hone hwhole A
    (fun i : Option J => i.elim (y.1, false) x) (fun i => i.elim false t) (none :: l.map some)
    (some j) (fun i => i.elim a₀ a) (fun i => i.elim z star) (fun i => i.elim z stop)
    (fun i => i.elim z start) (by rw [e, hhe, List.map_cons, List.map_map]; rfl) he' (by
      rw [e]
      rintro (_ | i) hi
      · exact hleg
      · exact hstar i (by simpa using hi)) (by
      rw [e]
      rintro (_ | i) hi ht
      · exact absurd ht Bool.false_ne_true
      · exact harc i (by simpa using hi) ht)
    ((cornerLegs_option A (y.1, false) x t z star stop start l hj).symm ▸ H)
  have key : ∀ {L L' : List (Leg C)} (_ : L = L') {c : 𝟙_ C ⟶ lineObj (L.map Leg.colour)}
      {c' : 𝟙_ C ⟶ lineObj (L'.map Leg.colour)} (_ : HEq c c'),
      HasValue G.toGraphData h Q L c → HasValue G.toGraphData h Q L' c' := by
    rintro L _ rfl c _ ⟨⟩ hc
    exact hc
  refine key (cornerLegs_option A (y.1, false) x t z star stop start l hj) ?_ hv
  refine (comp_eqToHom_heq _ _).trans (HEq.trans ?_ (comp_eqToHom_heq _ _).symm)
  exact cornerCups_bendDisc A x t y hj
    ((comp_eqToHom_heq _ _).trans ((comp_eqToHom_heq _ _).symm.trans (heq_of_eq hψ)))

end BordismPresentation.StringNets
