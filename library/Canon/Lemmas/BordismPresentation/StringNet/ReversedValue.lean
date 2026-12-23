import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowStrand
import Canon.Lemmas.BordismPresentation.StringNet.Reversed

/-!
# The value of a coloured graph with all edges reversed

When all edges of a coloured graph are stored in the other direction, with dual colours, its value
in a piece of a disc is the old one on the dual letters.

## Main results

* `BordismPresentation.StringNets.hasValue_reverse`: the value of the reversed graph.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set
open _root_.BordismPresentation.StringNet
open scoped ComplexConjugate

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {D : C → C} {θ : ∀ X : C, (Xᘁ : C) ≅ D X} {S : Type s}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- The colours of the legs with the dual letters. -/
theorem map_colour_dualLeg (D : C → C) (L : List (Leg C)) :
    (L.map Leg.colour).map (dualLetter D) = (L.map (dualLeg D)).map Leg.colour := by
  simp [dualLeg]

/-- A value with the dual letters. -/
theorem relabelled_self {L K : List (C × Bool)} (h : L.map (dualLetter D) = K)
    (x : 𝟙_ C ⟶ lineObj L) : Relabelled (dualLetterIso θ) (L := []) (K := []) rfl h x
      (x ≫ (relabel (dualLetterIso θ) L).hom ≫ castLine h) :=
  ((Category.id_comp _).trans (Category.id_comp _)).symm

/-- A value with the dual letters, when the word of the value is written differently. -/
theorem relabelled_castLine {L L' K : List (C × Bool)} (e : L = L') (k : L.map (dualLetter D) = K)
    (h : L'.map (dualLetter D) = K) (x : 𝟙_ C ⟶ lineObj L) :
    Relabelled (dualLetterIso θ) (L := []) (K := []) rfl h (x ≫ castLine e)
      (x ≫ (relabel (dualLetterIso θ) L).hom ≫ castLine k) := by
  subst e
  simpa only [castLine, eqToHom_refl, Category.comp_id] using relabelled_self h x

/-- **The value of the graph with all edges reversed** is the old one on the dual letters. -/
theorem hasValue_reverse {G : GraphData C S} {h : ℂ → S} {Q : Set ℂ} {L : List (Leg C)}
    {c : 𝟙_ C ⟶ legsObj L} (H : HasValue G h Q L c) {c' : 𝟙_ C ⟶ legsObj (L.map (dualLeg D))}
    (hc : Relabelled (dualLetterIso θ) (L := []) (K := []) rfl (map_colour_dualLeg D L) c c') :
    HasValue (reverseData θ G) h Q (L.map (dualLeg D)) c' := by
  have hcast : ∀ {L L' : List (Leg C)} {x : 𝟙_ C ⟶ legsObj L} (e : L = L')
      (e₁ : L.map Leg.colour = L'.map Leg.colour) {Q : Set ℂ},
      HasValue (reverseData θ G) h Q L x → HasValue (reverseData θ G) h Q L' (x ≫ castLine e₁) := by
    intro L L' x e e₁ Q hx
    subst e
    simpa [castLine] using hx
  have hflip : ∀ {ψ : ℝ → ℝ}, StrictMonoOn ψ (Icc 0 1) → ContinuousOn ψ (Icc 0 1) →
      MapsTo ψ (Icc 0 1) (Icc 0 1) → StrictMonoOn (fun t => 1 - ψ (1 - t)) (Icc 0 1) ∧
        ContinuousOn (fun t => 1 - ψ (1 - t)) (Icc 0 1) ∧
          MapsTo (fun t => 1 - ψ (1 - t)) (Icc 0 1) (Icc 0 1) := by
    intro ψ h1 h2 h3
    have hI : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact ⟨fun t ht t' ht' hl => sub_lt_sub_left (h1 (hI ht') (hI ht) (sub_lt_sub_left hl 1)) 1,
      continuousOn_const.sub (h2.comp (by fun_prop) hI), fun t ht => hI (h3 (hI ht))⟩
  induction H with
  | @empty Q hd =>
    rw [hc.unique (Relabelled.castIso (e := dualLetterIso θ) rfl rfl)]
    exact HasValue.empty (by rwa [support_reverse])
  | @vertex Q L v m he hs =>
    have he' : (reverseData θ G).ends v = (L.map (dualLeg D)).map Leg.colour := by
      rw [← map_colour_dualLeg, ← he]
      exact (map_dualLetter_ends D G.colour (G.halfEdges v)).symm
    have hs' := isStar_reverse (θ := θ) hs
    rw [show L.map Leg.point = (L.map (dualLeg D)).map Leg.point by simp [dualLeg]] at hs'
    have key := HasValue.vertex (G := reverseData θ G) v m he' hs'
    rw [hc.unique (relabelled_castLine he ((map_dualLetter_ends D G.colour _).trans he') _ _)]
    refine Eq.mp (congrArg (HasValue (reverseData θ G) h Q _) ?_) key
    exact (Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
      (congrArg _ (eqToHom_trans _ _))))
  | @strand Q e p m q φ χ hm hp hq hj h1 h2 h3 h4 h5 h6 hon hsub hdis =>
    have hφ := hflip h1 h2 h3
    have hχ := hflip h4 h5 h6
    have key := HasValue.strand (G := reverseData θ G) (h := h) (Q := Q) e q m p
      (fun t => 1 - χ (1 - t)) (fun t => 1 - φ (1 - t)) hm hq hp (by simp [hj]) hχ.1 hχ.2.1 hχ.2.2
      hφ.1 hφ.2.1 hφ.2.2 (fun t ht => by
        obtain ⟨hp, hq⟩ := hon (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        rw [sub_sub_cancel, add_comm] at hp hq
        exact ⟨(congrArg (G.edge e) (sub_sub_cancel _ _)).trans hq,
          (congrArg (G.edge e) (sub_sub_cancel _ _)).trans hp⟩)
      (by rwa [support_reverse, segment_symm, segment_symm ℝ m p, union_comm]) hdis
    rw [turnOn_eq_cup] at hc
    rw [hc.unique (LetterPairing.relabelled_cup (e := dualLetterIso θ) (m := dualLetter D)
      (flip := opposite) (flip' := opposite) (fun _ => rfl) (relabelled_unit θ)
      [(G.colour e, false)])]
    exact hasValue_cup_swap (turnOn_eq_cup (D (G.colour e)) ▸ key)
  | @rotate Q a L c _ ih =>
    have key := HasValue.rotate (a := dualLeg D a) (L := L.map (dualLeg D))
      (ih (relabelled_self (map_colour_dualLeg D (a :: L)) c))
    refine Eq.mp ?_ (hcast (L' := (L ++ [a]).map (dualLeg D)) (by simp) (by simp) key)
    congr 1
    refine Relabelled.unique ?_ hc
    have hm := (relabelled_rotateLine θ a.colour (map_colour_dualLeg D L)
      (by rw [List.map_append, map_colour_dualLeg]; rfl) rfl
      (K := dualLetter D a.colour :: (L.map (dualLeg D)).map Leg.colour)
      (map_colour_dualLeg D (a :: L)) rfl
      (relabelled_self (K := dualLetter D a.colour :: (L.map (dualLeg D)).map Leg.colour)
        (map_colour_dualLeg D (a :: L)) c)).comp (h'' := map_colour_dualLeg D (L ++ [a]))
          (Relabelled.castIso (by simp) (by simp [dualLeg]))
    simp only [← castLine_eq, castLine, eqToHom_refl, Category.comp_id, Category.assoc,
      eqToHom_trans] at hm ⊢
    exact hm
  | @cut Q n b U X W L₁ L₂ c₁ c₂ e₁ e₂ hn hX hUW hord hex hv₁ hv₂ ih₁ ih₂ =>
    have hp : ∀ L : List (Leg C), (L.map (dualLeg D)).map Leg.point = L.map Leg.point := by
      simp [dualLeg]
    have key := HasValue.cut (G := reverseData θ G) (h := h) (Q := Q) n b (U := U.map (dualLeg D))
      (X := X.map (dualLeg D)) (W := W.map (dualLeg D)) (by simp [e₁]) (by simp [e₂, dualLeg])
      hn (List.forall_mem_map.2 hX) (by rw [← List.map_append]; exact List.forall_mem_map.2 hUW)
      (List.pairwise_map.2 hord) (by rw [hp, hp]; exact hex)
      (ih₁ (relabelled_self _ _)) (ih₂ (relabelled_self _ _))
    refine Eq.mp ?_ (hcast (L' := (U ++ W).map (dualLeg D)) (by simp) (by simp) key)
    congr 1
    refine Relabelled.unique ?_ hc
    have hm := (relabelled_glueLines θ (map_colour_dualLeg D U) (map_colour_dualLeg D X)
      (map_colour_dualLeg D W) (by rw [List.map_append, map_colour_dualLeg, map_colour_dualLeg]) rfl
      (K₁ := (L₁.map (dualLeg D)).map Leg.colour)
      (by simp only [e₁, ← map_colour_dualLeg, List.map_append]) (by simp [e₁])
      (K₂ := (L₂.map (dualLeg D)).map Leg.colour)
      (by simp [e₂, dualLeg, Function.comp_def]) (by simp [e₂, dualLeg, Function.comp_def])
      (relabelled_castLine (by simp [e₁]) (map_colour_dualLeg D L₁) _ c₁)
      (relabelled_castLine (by simp [e₂, Function.comp_def]) (map_colour_dualLeg D L₂) _ c₂)).comp
        (h'' := map_colour_dualLeg D (U ++ W)) (Relabelled.castIso (by simp) (by simp))
    simp only [← castLine_eq, castLine, Category.assoc, eqToHom_trans] at hm ⊢
    exact hm

end BordismPresentation.StringNets
