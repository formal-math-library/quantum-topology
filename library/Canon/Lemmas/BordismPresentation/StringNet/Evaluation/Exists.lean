import Canon.Lemmas.BordismPresentation.StringNet.Evaluation.Isotopy
import Canon.Lemmas.BordismPresentation.StringNet.Evaluation.Relations

/-!
# Existence of the evaluation

The value of a graph in a disc, found by straight cuts, satisfies the conditions of Kirillov's
Theorem 2.3 when the endomorphisms of the unit are central.

## Main results

* `BordismPresentation.StringNets.exists_isEvaluation`: the evaluation exists.
* `BordismPresentation.StringNet.hasEvaluation_iff`: its values are the values by cuts.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe s v u

/-- Legs with the same points and colours are the same. -/
theorem legs_ext {C : Type u} {L L' : List (Leg C)} (hp : L.map Leg.point = L'.map Leg.point)
    (hc : L.map Leg.colour = L'.map Leg.colour) : L = L' := by
  refine List.ext_getElem (by simpa using congrArg List.length hp) fun i hi hi' => ?_
  have h₁ := List.getElem_of_eq hp (i := i) (by simpa using hi)
  have h₂ := List.getElem_of_eq hc (i := i) (by simpa using hi)
  rw [List.getElem_map, List.getElem_map] at h₁ h₂
  exact congrArg₂ Leg.mk h₁ h₂

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {h g : ℂ → S}
  {Q : Set ℂ} {L : List (Leg C)} {p : List ℂ} {V : List (C × Bool)}

/-- A vertex with straight legs has as many colours as legs. -/
theorem IsCorolla.length_eq {G : ColouredGraph C σ U} {φ : 𝟙_ C ⟶ lineObj V}
    (H : G.IsCorolla g Q p φ) : p.length = V.length := by
  obtain ⟨v, m, hs, rfl, -⟩ := H
  simpa using hs.2.2.1

variable [PivotalCategoryB C] [T2Space S]

/-- The part of a graph in a disc with given legs has a value on them. -/
theorem exists_value (G : ColouredGraph C σ U) (hd : IsEmbeddedDisc σ univ h)
    (H : HasLegs G.toGraphData h unitSquare L) :
    ∃ c : 𝟙_ C ⟶ legsObj L, HasValue G.toGraphData h unitSquare L c := by
  have hi : (interior unitSquare).Nonempty := ⟨_, squareCentre_mem_interior⟩
  obtain ⟨L', c', hv⟩ := exists_hasValue G hd isPiece_unitSquare
    (isTransverse_of_hasLegs G hd isPiece_unitSquare hi H)
  obtain ⟨c, ht⟩ := exists_turned
    ((hasLegs_of_hasValue G hd hv isPiece_unitSquare).isRotated G hi H) c'
  exact ⟨c, ht.hasValue hv⟩

/-- Two graphs have one value in a piece with interior. -/
def HaveCommonValue (G G' : GraphData C S) (g : ℂ → S) (Q : Set ℂ) : Prop :=
  (interior Q).Nonempty ∧
    ∃ (L : List (Leg C)) (y : 𝟙_ C ⟶ legsObj L), HasValue G g Q L y ∧ HasValue G' g Q L y

/-- Graphs that agree outside a subdisc and have one value in it have the same values. -/
theorem hasValue_of_agreeOffSubdisc (hC : IsUnitCentral C) {G G' : ColouredGraph C σ univ}
    (hd : IsEmbeddedDisc σ univ h) (ha : G.AgreeOffSubdisc h g Q G')
    (hy : HaveCommonValue G.toGraphData G'.toGraphData g Q) {c : 𝟙_ C ⟶ legsObj L}
    (hc : HasValue G.toGraphData h unitSquare L c) : HasValue G'.toGraphData h unitSquare L c := by
  obtain ⟨hi, L', y, hy, hy'⟩ := hy
  exact hasValue_of_agreeOutside_piece hC G G' hd ha.1.1 ha.1.2.1 ha.1.2.2
    ⟨ha.2.1.1, ha.2.1.2.1, ha.2.1.2.2⟩ hi ha.2.2 hy hy' hc

variable {G G' : ColouredGraph C σ univ} {n : ℂ} {b : ℝ} {y w : List ℂ} {A B : List (C × Bool)}

omit [T2Space S] [PivotalCategoryB C] in
theorem IsCorolla.nonempty_interior {φ : 𝟙_ C ⟶ lineObj V} (H : G.IsCorolla g Q p φ) :
    (interior Q).Nonempty := by
  obtain ⟨v, m, hs, -⟩ := H
  exact ⟨m, hs.1⟩

/-- Two vertices joined by an edge and one vertex with their composition. -/
theorem haveCommonValue_compose (hg : IsEmbeddedDisc σ univ g) (hQ : IsPiece Q) {z : ℂ}
    {a : C × Bool} {φ : 𝟙_ C ⟶ lineObj (A ++ [a])} {ψ : 𝟙_ C ⟶ lineObj (oppositeLine [a] ++ B)}
    (hG : G.IsPair g Q n b y [z] w φ ψ) (hG' : G'.IsCorolla g Q (y ++ w) (glueLines A [a] B φ ψ)) :
    HaveCommonValue G.toGraphData G'.toGraphData g Q := by
  have hA : y.length = A.length := by simpa using IsCorolla.length_eq hG.1
  have hB : w.length = B.length := by simpa [add_comm] using IsCorolla.length_eq hG.2.1
  obtain ⟨A, rfl, rfl⟩ := exists_legs hA
  obtain ⟨B, rfl, rfl⟩ := exists_legs hB
  exact ⟨IsCorolla.nonempty_interior hG', A ++ B, _, IsPair.hasValue (X := [⟨z, a⟩]) hG
    (isCutLegs_of_isPair (x := ⟨z, a⟩) G hg hQ hG),
    IsCorolla.hasValue (IsCorolla.congr hG' (by simp) (by simp) rfl)⟩

/-- Two vertices joined by parallel edges and by one edge coloured by their product. -/
theorem haveCommonValue_parallel (hg : IsEmbeddedDisc σ univ g) (hQ : IsPiece Q) {x : List ℂ}
    {z : ℂ} {X : List (C × Bool)} {φ : 𝟙_ C ⟶ lineObj (A ++ X)} {ψ : 𝟙_ C ⟶ lineObj (oppositeLine X ++ B)}
    (hG : G.IsPair g Q n b y x w φ ψ)
    (hG' : G'.IsPair g Q n b y [z] w (joinLast A X φ) (joinFirst X B ψ)) :
    HaveCommonValue G.toGraphData G'.toGraphData g Q := by
  have hA : y.length = A.length := by simpa using IsCorolla.length_eq hG'.1
  have hB : w.length = B.length := by simpa [add_comm] using IsCorolla.length_eq hG'.2.1
  have hX : x.length = X.length := by simpa [hA] using IsCorolla.length_eq hG.1
  obtain ⟨A, rfl, rfl⟩ := exists_legs hA
  obtain ⟨B, rfl, rfl⟩ := exists_legs hB
  obtain ⟨X, rfl, rfl⟩ := exists_legs hX
  have hc := isCutLegs_of_isPair (x := ⟨z, (lineObj (X.map Leg.colour), true)⟩) G' hg hQ hG'
  have hc' : IsCutLegs Q n b A X B :=
    ⟨hc.ne_zero, fun x hx => ⟨hG.2.2.2.1 _ (List.mem_map_of_mem hx),
      re_eq_of_isPair hG hc.ne_zero (List.mem_map_of_mem hx)⟩, hc.off_line,
      by simpa only [List.pairwise_map] using hG.2.2.2.2, hc.order⟩
  refine ⟨(IsCorolla.nonempty_interior hG.1).mono (interior_mono inter_subset_left), A ++ B, _,
    IsPair.hasValue hG hc', ?_⟩
  rw [← glueLines_join]
  exact IsPair.hasValue (X := [⟨z, (lineObj (X.map Leg.colour), true)⟩]) hG' hc

omit [T2Space S] in
/-- A vertex with its half-edges listed from the next one. -/
theorem haveCommonValue_turn {z : ℂ} {a : C × Bool} {φ : 𝟙_ C ⟶ lineObj (a :: A)}
    (hG : G.IsCorolla g Q (z :: w) φ) (hG' : G'.IsCorolla g Q (w ++ [z]) (rotateLine a A φ)) :
    HaveCommonValue G.toGraphData G'.toGraphData g Q := by
  have hA : w.length = A.length := by simpa using IsCorolla.length_eq hG
  obtain ⟨A, rfl, rfl⟩ := exists_legs hA
  exact ⟨IsCorolla.nonempty_interior hG, A ++ [⟨z, a⟩], _,
    .rotate (a := ⟨z, a⟩) (IsCorolla.hasValue (L := ⟨z, a⟩ :: A) hG),
    IsCorolla.hasValue (IsCorolla.congr hG' (by simp) (by simp) rfl)⟩

/-- **Theorem 2.3 of Kirillov, existence**: the values by cuts are an evaluation. -/
theorem exists_isEvaluation (hC : IsUnitCentral C) (hd : IsEmbeddedDisc σ univ h) :
    ∃ E : ∀ {p : List ℂ} {V : List (C × Bool)}, GraphOn σ h p V → (𝟙_ C ⟶ lineObj V),
      IsEvaluation σ h E ∧ ∀ {L : List (Leg C)}
        (G : GraphOn σ h (L.map Leg.point) (L.map Leg.colour)),
        HasValue G.1.toGraphData h unitSquare L (E G) := by
  have hex : ∀ (p : List ℂ) (V : List (C × Bool)) (G : GraphOn σ h p V), ∃ c : 𝟙_ C ⟶ lineObj V,
      ∀ L (hV : V = L.map Leg.colour), L.map Leg.point = p →
        HasValue G.1.toGraphData h unitSquare L (c ≫ castLine hV) := by
    intro p V G
    obtain ⟨L, rfl, rfl, H⟩ := exists_hasLegs G.1 G.2
    obtain ⟨c, hc⟩ := exists_value G.1 hd H
    refine ⟨c, fun L' hV hp => ?_⟩
    obtain rfl := legs_ext hp hV.symm
    simpa using hc
  choose E hE using hex
  have hE' : ∀ {L : List (Leg C)} (G : GraphOn σ h (L.map Leg.point) (L.map Leg.colour)),
      HasValue G.1.toGraphData h unitSquare L (E _ _ G) := fun G => by
    simpa using hE _ _ G _ rfl rfl
  have key : ∀ {p : List ℂ} {V : List (C × Bool)} (G G' : GraphOn σ h p V),
      (∀ {L : List (Leg C)} {c : 𝟙_ C ⟶ legsObj L}, HasLegs G'.1.toGraphData h unitSquare L →
        HasValue G.1.toGraphData h unitSquare L c → HasValue G'.1.toGraphData h unitSquare L c) →
      E p V G = E p V G' := by
    intro p V G G' ht
    obtain ⟨L, rfl, rfl, H⟩ := exists_hasLegs G'.1 G'.2
    exact HasValue.eq hC G'.1 hd isPiece_unitSquare (ht H (hE' G)) (hE' G')
  refine ⟨fun {p V} G => E p V G, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hE'⟩
  · exact fun G G' φ hφ hd' hG hG' => key G G' fun H hv =>
      hasValue_of_carries hC G.1 G'.1 hd hφ hd' hG hG' H hv
  · intro p V G φ hG
    obtain ⟨L, rfl, rfl, H⟩ := exists_hasLegs G.1 G.2
    exact HasValue.eq hC G.1 hd isPiece_unitSquare (hE' G) (IsCorolla.hasValue hG)
  · intro p V G G' g Q n b y z w A a B φ ψ hA hG hG'
    exact key G G' fun _ => hasValue_of_agreeOffSubdisc hC hd hA (haveCommonValue_compose hA.1.1
      ⟨hA.2.1.1, hA.2.1.2.1, hA.2.1.2.2⟩ hG hG')
  · intro p V G G' g Q n b y x z w A X B φ ψ hA hG hG'
    exact key G G' fun _ => hasValue_of_agreeOffSubdisc hC hd hA (haveCommonValue_parallel hA.1.1
      ⟨hA.2.1.1, hA.2.1.2.1, hA.2.1.2.2⟩ hG hG')
  · intro p V G G' g Q y z X hA hG hv hs
    have hv₁ := IsCorolla.hasValue (L := [⟨y, (X, true)⟩, ⟨z, (X, false)⟩]) hG
    obtain ⟨v, m, hst, he, -⟩ := hG
    have hv₂ := hasValue_of_isStar_pair G.1 G'.1 hA.1.1 ⟨hA.2.1.1, hA.2.1.2.1, hA.2.1.2.2⟩ hA.2.2 he
      hst hv hs
    exact key G G' fun _ => hasValue_of_agreeOffSubdisc hC hd hA ⟨⟨m, hst.1⟩, _, _, hv₁, hv₂⟩
  · intro p V G G' g Q z w a A φ hA hG hG'
    exact key G G' fun _ => hasValue_of_agreeOffSubdisc hC hd hA (haveCommonValue_turn hG hG')
  · intro p V G G' g Q hA hG hG'
    exact key G G' fun _ => hasValue_of_agreeOffSubdisc hC hd hA
      ⟨IsCorolla.nonempty_interior hG, [], _, IsCorolla.hasValue (L := []) hG, .empty hG'⟩

/-- **The values of the evaluation are the values by cuts.** -/
theorem _root_.BordismPresentation.StringNet.hasEvaluation_iff (hC : IsUnitCentral C)
    {G : ColouredGraph C σ U} (hd : IsEmbeddedDisc σ univ h) {c : 𝟙_ C ⟶ legsObj L} :
    G.HasEvaluation h (L.map Leg.point) c ↔ HasValue G.toGraphData h unitSquare L c := by
  refine ⟨fun ⟨hG, H⟩ => ?_, fun hv => hv.hasEvaluation hd⟩
  obtain ⟨E, hE, hEv⟩ := exists_isEvaluation hC hd
  exact H E hE ▸ hEv ⟨G.ofSubset (subset_univ U), hG⟩

end BordismPresentation.StringNets
