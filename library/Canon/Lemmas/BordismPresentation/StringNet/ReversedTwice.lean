import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.Recolour
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.SameGraph
import Canon.Lemmas.BordismPresentation.StringNet.ReversedAgree

/-!
# Graphs with all edges reversed twice

When all edges of a graph are reversed twice, their colours are replaced by isomorphic ones.

## Main definitions and results

* `BordismPresentation.StringNets.exists_dual_inverse`: duals that give old colours back.
* `BordismPresentation.StringNets.agreeOutside_reverse_reverse`: the graph reversed twice.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set
open _root_.BordismPresentation.StringNet
open _root_.StringNet (signedIso)
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {D D' : C → C} (θ : ∀ X : C, (Xᘁ : C) ≅ D X) (θ' : ∀ X : C, (Xᘁ : C) ≅ D' X)

/-- The dual of the dual, for two choices of the duals. -/
abbrev doubleDualIso (X : C) : X ≅ D' (D X) :=
  dualDualIso θ X ≪≫ θ' (D X)

/-- For colours with different duals there is a choice of the duals of the duals that gives the
colours back. -/
theorem exists_dual_inverse {P : Set C} (hP : InjOn D P) :
    ∃ (D' : C → C) (θ' : ∀ Y : C, (Yᘁ : C) ≅ D' Y), ∀ X ∈ P, ∃ h : X = D' (D X),
      doubleDualIso θ θ' X = eqToIso h := by
  have key : ∀ Y : C, ∃ (Z : C) (i : (Yᘁ : C) ≅ Z), ∀ X ∈ P, ∀ hX : D X = Y, ∃ h : X = Z,
      (dualDualIso θ X).hom ≫ eqToHom (congrArg (fun Y : C => (Yᘁ : C)) hX) ≫ i.hom =
        eqToHom h := by
    intro Y
    by_cases h : ∃ X ∈ P, D X = Y
    · obtain ⟨X, hX, rfl⟩ := h
      refine ⟨X, (dualDualIso θ X).symm, fun X' hX' h => ?_⟩
      obtain rfl := hP hX' hX h
      exact ⟨rfl, by simp⟩
    · exact ⟨_, Iso.refl _, fun X hX hY => absurd ⟨X, hX, hY⟩ h⟩
  choose D' θ' h using key
  refine ⟨D', θ', fun X hX => ?_⟩
  obtain ⟨e, he⟩ := h (D X) X hX rfl
  exact ⟨e, Iso.ext (by simpa using he)⟩

/-- A signed colour whose strand is reversed twice. -/
theorem dualLetterIso_comp : ∀ a : C × Bool, (dualLetterIso θ a).hom ≫
    (dualLetterIso θ' (dualLetter D a)).hom ≫ eqToHom (by
      rw [dualLetter, dualLetter, Bool.not_not] : lineLetter (dualLetter D' (dualLetter D a)) =
        lineLetter (D' (D a.1), a.2)) = (signedIso a.2 (doubleDualIso θ θ' a.1)).hom
  | (X, true) => by
    rw [eqToHom_refl, Category.comp_id]
    rfl
  | (X, false) => by
    rw [eqToHom_refl, Category.comp_id]
    change (θ X).hom ≫ (PivotalCategoryB.pivotalIso (D X)).hom ≫ ((θ' (D X)).inv)ᘁ =
      ((θ' (D X)).inv ≫ (dualDualIso θ X).inv)ᘁ
    have h : (θ X).hom ≫ (PivotalCategoryB.pivotalIso (D X)).hom = ((dualDualIso θ X).inv)ᘁ := by
      rw [← Iso.eq_comp_inv, ← dualDualIso_mate θ X, ← comp_rightAdjointMate_assoc, Iso.hom_inv_id,
        rightAdjointMate_id, Category.id_comp]
    rw [reassoc_of% h, comp_rightAdjointMate]

variable {n : ℕ} (col : Fin n → C)

/-- The words at a vertex when the edges are reversed twice. -/
theorem relabel_relabel : ∀ (H : List (Fin n × Bool)) (hl : ((H.map fun a => (col a.1, a.2)).map
      (dualLetter D)).map (dualLetter D') = H.map fun a => (D' (D (col a.1)), a.2)),
    (relabel (dualLetterIso θ) (H.map fun a => (col a.1, a.2))).hom ≫
      (relabel (dualLetterIso θ') ((H.map fun a => (col a.1, a.2)).map (dualLetter D))).hom ≫
        castLine hl = (endsIso (fun e => doubleDualIso θ θ' (col e)) H).hom
  | [], _ => (Category.id_comp _).trans (Category.id_comp _)
  | a :: H, hl => by
    have hc : ∀ {l l' : C × Bool} {A B : List (C × Bool)} (h : l = l') (h' : A = B)
        (h'' : l :: A = l' :: B), castLine h'' = eqToHom (congrArg lineLetter h) ⊗ₘ castLine h' := by
      rintro l _ A _ rfl rfl _
      exact (id_tensorHom_id _ _).symm
    have ha : dualLetter D' (dualLetter D (col a.1, a.2)) = (D' (D (col a.1)), a.2) :=
      Prod.ext rfl (Bool.not_not _)
    have ih := relabel_relabel H (List.cons.inj hl).2
    change ((dualLetterIso θ (col a.1, a.2)).hom ⊗ₘ (relabel (dualLetterIso θ) _).hom) ≫
      ((dualLetterIso θ' (dualLetter D (col a.1, a.2))).hom ⊗ₘ (relabel (dualLetterIso θ') _).hom) ≫
        castLine hl = (signedIso a.2 (doubleDualIso θ θ' (col a.1))).hom ⊗ₘ
          (endsIso (fun e => doubleDualIso θ θ' (col e)) H).hom
    rw [hc ha (List.cons.inj hl).2 hl, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ih, dualLetterIso_comp]

/-- The colour of a vertex when the edges are reversed twice. -/
theorem comp_relabel_relabel {H : List (Fin n × Bool)} {K K' : List (C × Bool)}
    (hK : (H.map fun a => (col a.1, a.2)).map (dualLetter D) = K)
    (hK' : K.map (dualLetter D') = K') (hl : (H.map fun a => (D' (D (col a.1)), a.2)) = K')
    (c : 𝟙_ C ⟶ lineObj (H.map fun a => (col a.1, a.2))) :
    (c ≫ (endsIso (fun e => doubleDualIso θ θ' (col e)) H).hom) ≫ castLine hl =
      (c ≫ (relabel (dualLetterIso θ) (H.map fun a => (col a.1, a.2))).hom ≫ castLine hK) ≫
        (relabel (dualLetterIso θ') K).hom ≫ castLine hK' := by
  subst hK hK'
  rw [← relabel_relabel θ θ' col H hl.symm]
  simp [castLine]

variable {S : Type s}

/-- **The graph with all edges reversed twice** is the graph with isomorphic colours. -/
theorem agreeOutside_reverse_reverse (G : GraphData C S) (K : Set S) :
    ({ G with
        colour := fun e => D' (D (G.colour e))
        vertexColour := fun v => G.vertexColour v ≫
          (endsIso (fun e => doubleDualIso θ θ' (G.colour e)) (G.halfEdges v)).hom } :
      GraphData C S).AgreeOutside (reverseData θ' (reverseData θ G)) K := by
  have he : ∀ e t, (reverseData θ' (reverseData θ G)).edge e t = G.edge e t := fun e t =>
    congrArg (G.edge e) (by ring)
  have hm : ∀ H : List (Fin G.numEdges × Bool),
      (H.map fun a => (a.1, !a.2)).map (fun a => (a.1, !a.2)) = H := fun H => by
    simp [Function.comp_def]
  have hh : ∀ v, (reverseData θ' (reverseData θ G)).halfEdges v = G.halfEdges v := fun v =>
    hm (G.halfEdges v)
  have hl : ∀ v, ((G.halfEdges v).map fun a => (D' (D (G.colour a.1)), a.2)) =
      (reverseData θ' (reverseData θ G)).ends v := fun v =>
    congrArg (List.map fun a => (D' (D (G.colour a.1)), a.2)) (hh v).symm
  have hc := fun v => comp_relabel_relabel θ θ' G.colour
    (map_dualLetter_ends D G.colour (G.halfEdges v))
    (map_dualLetter_ends D' (fun e => D (G.colour e)) ((reverseData θ G).halfEdges v)) (hl v)
    (G.vertexColour v)
  refine ⟨occursOutside_of_reparam _ _ K id id (fun _ => id) (fun _ => rfl) (fun e =>
    ⟨strictMonoOn_id, continuousOn_id, rfl, rfl, fun t _ => he e t⟩) fun v =>
      ⟨rfl, (hh v).trans (List.map_id _).symm, hl v, hc v⟩,
    occursOutside_of_reparam _ _ K id id (fun _ => id) (fun _ => rfl) (fun e =>
    ⟨strictMonoOn_id, continuousOn_id, rfl, rfl, fun t _ => (he e t).symm⟩) fun v =>
      ⟨rfl, (hh v).symm.trans (List.map_id _).symm, (hl v).symm,
        (Iso.comp_inv_eq (eqToIso (congrArg lineObj (hl v)))).2 (hc v).symm⟩⟩

end BordismPresentation.StringNets
