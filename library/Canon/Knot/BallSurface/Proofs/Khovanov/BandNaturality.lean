/-
Saddles along relabelled bands.
-/
import Canon.Bridge.Proofs.BarNatan.TriangleRows
import Canon.Bridge.Proofs.LevineZemke.SaddleRoundTrip

/-!
# Saddles along relabelled bands

A relabelling `M` of `D` with `C` and a band of `C` whose ends are the images of two different
edges of `D` carry the saddle of `D` along the band between those edges to the saddle of `C`.
On chains the two saddles commute with the relabellings.  So the chain map of a saddle between
frames is computed on any diagram relabelled to the code of the frame.

## Main results

* `FarFloer.HaydenSundberg.exists_saddle_relabelling`.
-/

noncomputable section

open Sum Function
open Canon (LinkDiagram VirtualTangleDiagram)
open Canon.LinkHomology

namespace FarFloer.HaydenSundberg

variable {R : Type*} [CommRing R] {D C : LinkDiagram}

/-- A relabelling keeps the outgoing slots. -/
theorem isOutgoing_relabelled (M : D.Relabelling C) (x : Fin D.numCrossings × Fin 4) :
    C.isOutgoing (Prod.map M.crossing id x) = D.isOutgoing x := by
  simp [LinkDiagram.isOutgoing, M.isPositive_eq]

/-- An outgoing slot at the place of a slot is that slot or the one across its edge. -/
theorem eq_or_eq_edge_of_samePlace {a c : Fin C.numCrossings × Fin 4}
    (h : C.SamePlace (.inl a) (.inl c)) : c = a ∨ c = C.edge a := by
  rcases h with h | ⟨z, hz, hz'⟩
  · exact .inl (Sum.inl_injective h).symm
  · obtain rfl := Sum.inl_injective hz
    exact .inr (by rw [Sum.inl_injective hz', C.edge_edge])

/-- A band whose ends are at two different outgoing slots is the band between these edges. -/
theorem exists_eq_betweenEdges (b : C.SaddleBand) {x u : Fin C.numCrossings × Fin 4}
    (hx : C.isOutgoing x = true) (hu : C.isOutgoing u = true) (ne : x ≠ u)
    (h₁ : b.IsEndPlace (.inl x)) (h₂ : b.IsEndPlace (.inl u)) :
    (∃ hf, b = .betweenEdges x u hx hu ne hf) ∨ ∃ hf, b = .betweenEdges u x hu hx ne.symm hf := by
  rw [b.isEndPlace_iff] at h₁ h₂
  have huniq : ∀ a, C.SamePlace (.inl a) (.inl x) → ¬ C.SamePlace (.inl a) (.inl u) := by
    intro a ha ha'
    have he : ∀ y, C.isOutgoing y = true → C.isOutgoing (C.edge y) = false := fun y hy =>
      (C.edge_outgoing y).trans (congrArg not hy)
    rcases eq_or_eq_edge_of_samePlace ha with rfl | rfl <;>
      rcases eq_or_eq_edge_of_samePlace ha' with h | h
    · exact ne h.symm
    · simp [h, he _ hx] at hu
    · subst h
      simp [he _ hu] at hx
    · exact ne h.symm
  have hno : ∀ (i : Fin C.numFreeCircles) y, ¬ C.SamePlace (.inr i) (.inl y) := fun i y h => by
    rcases h with h | ⟨z, -, h⟩ <;> exact absurd h Sum.inr_ne_inl
  cases b with
  | betweenEdges x' u' hx' hu' ne' hf =>
    simp only [LinkDiagram.SaddleBand.ends] at h₁ h₂
    have hout : ∀ {a y}, C.isOutgoing a = true → C.isOutgoing y = true →
        C.SamePlace (.inl a) (.inl y) → y = a := fun {a y} ha hy h =>
      (eq_or_eq_edge_of_samePlace h).resolve_right fun e => by
        rw [e] at hy
        have := (C.edge_outgoing a).trans (congrArg not ha)
        rw [show C.isOutgoing (C.edge a) = false from this] at hy
        exact Bool.false_ne_true hy
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact absurd h₂ (huniq _ h₁)
    · obtain rfl := hout hx' hx h₁
      obtain rfl := hout hu' hu h₂
      exact .inl ⟨hf, rfl⟩
    · obtain rfl := hout hu' hx h₁
      obtain rfl := hout hx' hu h₂
      exact .inr ⟨hf, rfl⟩
    · exact absurd h₂ (huniq _ h₁)
  | edgeCircle a i =>
    exact absurd (h₂.resolve_right (hno i u)) (huniq _ (h₁.resolve_right (hno i x)))
  | onEdge a => exact absurd (h₂.elim id id) (huniq _ (h₁.elim id id))
  | betweenCircles i j => exact absurd h₁ (not_or.2 ⟨hno i x, hno j x⟩)
  | onCircle i => exact absurd h₁ (not_or.2 ⟨hno i x, hno i x⟩)

variable (M : D.Relabelling C) {x u : Fin D.numCrossings × Fin 4} {hx : D.isOutgoing x = true}
  {hu : D.isOutgoing u = true} {ne : x ≠ u} {hf : D.CanBand x u}
  {x' u' : Fin C.numCrossings × Fin 4} {hx' : C.isOutgoing x' = true}
  {hu' : C.isOutgoing u' = true} {ne' : x' ≠ u'} {hf' : C.CanBand x' u'}
  (hxu : x' = Prod.map M.crossing id x ∧ u' = Prod.map M.crossing id u ∨
    x' = Prod.map M.crossing id u ∧ u' = Prod.map M.crossing id x)

include hxu in
/-- The edges after two corresponding bands correspond. -/
theorem map_edge_saddle (z : Fin D.numCrossings × Fin 4) :
    Prod.map M.crossing id (Equiv.swap x u (Equiv.swap (D.edge x) (D.edge u) (D.edge z))) =
      Equiv.swap x' u' (Equiv.swap (C.edge x') (C.edge u')
        (C.edge (Prod.map M.crossing id z))) := by
  have hinj : Injective (Prod.map M.crossing (id : Fin 4 → Fin 4)) :=
    M.crossing.injective.prodMap injective_id
  rw [hinj.map_swap, hinj.map_swap, M.edge_eq, M.edge_eq, M.edge_eq]
  rcases hxu with ⟨e, e'⟩ | ⟨e, e'⟩
  · subst e e'
    rfl
  · subst e e'
    rw [Equiv.swap_comm (Prod.map M.crossing id x),
      Equiv.swap_comm (C.edge (Prod.map M.crossing id x))]

/-- The relabelling of two saddles along corresponding bands. -/
def saddleRelabelling :
    (D.saddle (.betweenEdges x u hx hu ne hf)).Relabelling
      (C.saddle (.betweenEdges x' u' hx' hu' ne' hf')) where
  crossing := M.crossing
  circle := M.circle
  isPositive_eq := M.isPositive_eq
  edge_eq z := map_edge_saddle M hxu z

/-- **Saddles commute with relabellings.** -/
theorem saddleChains_comp_relabelChains
    (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (hC : (VirtualTangleDiagram.ofLinkDiagram C).IsPlanar)
    (hS : (VirtualTangleDiagram.ofLinkDiagram
      (D.saddle (.betweenEdges x u hx hu ne hf))).IsPlanar)
    (hS' : (VirtualTangleDiagram.ofLinkDiagram
      (C.saddle (.betweenEdges x' u' hx' hu' ne' hf'))).IsPlanar) :
    saddleChains R 0 0 (.betweenEdges x' u' hx' hu' ne' hf') ∘ₗ relabelChains R M =
      relabelChains R (saddleRelabelling M hxu) ∘ₗ
        saddleChains R 0 0 (.betweenEdges x u hx hu ne hf) := by
  set b : D.SaddleBand := .betweenEdges x u hx hu ne hf
  set b' : C.SaddleBand := .betweenEdges x' u' hx' hu' ne' hf'
  set N : (D.saddle b).Relabelling (C.saddle b') := saddleRelabelling M hxu with hN
  have hD₀ := isPlanar_of_ofLinkDiagram hD
  have hC₀ := isPlanar_of_ofLinkDiagram hC
  have hS₀ := isPlanar_of_ofLinkDiagram hS
  have hS₀' := isPlanar_of_ofLinkDiagram hS'
  refine linearMap_ext_pointDot (fun p => pointDot R (C.saddle b') (M.point p)) (fun p => ?_)
    (fun p => ?_) fun B => ?_
  · rw [LinearMap.comp_assoc, relabelChains_comp_pointDot M hD hC, ← LinearMap.comp_assoc]
    exact congrArg (· ∘ₗ relabelChains R M)
      (saddleChains_comp_pointDot b' hC₀ hS₀' (.inl (M.point p)))
  · rw [LinearMap.comp_assoc]
    refine (congrArg (relabelChains R N ∘ₗ ·)
      (saddleChains_comp_pointDot b hD₀ hS₀ (.inl p))).trans ?_
    rw [← LinearMap.comp_assoc]
    exact congrArg (· ∘ₗ saddleChains R 0 0 b) (relabelChains_comp_pointDot N hS hS' p)
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, relabelChains_onesChain, map_smul,
      saddleChains_onesChain b' hC₀ hS₀', saddleChains_onesChain b hD₀ hS₀]
    have hiff : markedCircle b'.ends.1 (B.image M.crossing) =
        markedCircle b'.ends.2 (B.image M.crossing) ↔
          markedCircle b.ends.1 B = markedCircle b.ends.2 B := by
      refine Iff.trans ?_ (markedCircle_relabelling_eq_iff M hD hC B (.inl x) (.inl u))
      rcases hxu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [Iff.rfl, eq_comm]
    have eN : relabelChains R N (onesChain R (D.saddle b) B) =
        (-1 : R) ^ inversionsOn M.crossing B •
          onesChain R (C.saddle b') (B.image M.crossing) :=
      relabelChains_onesChain N B
    split_ifs with h₁ h₂ h₂
    · have e₁ := LinearMap.congr_fun (relabelChains_comp_pointDot (R := R) N hS hS' (.inl x))
        (onesChain R (D.saddle b) B)
      have e₂ := LinearMap.congr_fun (relabelChains_comp_pointDot (R := R) N hS hS' (.inl u))
        (onesChain R (D.saddle b) B)
      simp only [LinearMap.comp_apply] at e₁ e₂
      refine Eq.trans ?_ ((map_add (relabelChains R N) _ _).trans (congrArg₂ (· + ·)
        (e₁.trans ((congrArg _ eN).trans (map_smul _ _ _)))
        (e₂.trans ((congrArg _ eN).trans (map_smul _ _ _))))).symm
      rw [← smul_add]
      refine congrArg _ ?_
      rcases hxu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, add_comm _ _]
    · exact absurd (hiff.1 h₁) h₂
    · exact absurd (hiff.2 h₂) h₁
    · exact eN.symm

/-- **The saddle of a band at relabelled edges.**  If the images of two different outgoing slots
are at the ends of a band, the saddles correspond by a relabelling with the same crossings, which
commutes with their chain maps. -/
theorem exists_saddle_relabelling (x u : Fin D.numCrossings × Fin 4)
    (hx : D.isOutgoing x = true) (hu : D.isOutgoing u = true) (ne : x ≠ u) (hf : D.CanBand x u)
    (b : C.SaddleBand) (h₁ : b.IsEndPlace (M.point (.inl x)))
    (h₂ : b.IsEndPlace (M.point (.inl u)))
    (hC : (VirtualTangleDiagram.ofLinkDiagram C).IsPlanar)
    (hS : (VirtualTangleDiagram.ofLinkDiagram (C.saddle b)).IsPlanar) :
    ∃ N : (D.saddle (.betweenEdges x u hx hu ne hf)).Relabelling (C.saddle b),
      (∀ c, N.crossing c = M.crossing c) ∧
        (∀ p, N.point p = b.point (M.point p)) ∧
        saddleChains R 0 0 b ∘ₗ relabelChains R M =
          relabelChains R N ∘ₗ saddleChains R 0 0 (.betweenEdges x u hx hu ne hf) := by
  have hne : Prod.map M.crossing id x ≠ Prod.map M.crossing id u :=
    (M.crossing.injective.prodMap injective_id).ne ne
  have hD := LinkDiagram.SlidTriangle.isPlanar_of_relabelling M hC
  rcases exists_eq_betweenEdges b ((isOutgoing_relabelled M x).trans hx)
      ((isOutgoing_relabelled M u).trans hu) hne h₁ h₂ with ⟨hf', rfl⟩ | ⟨hf', rfl⟩
  · exact ⟨saddleRelabelling M (.inl ⟨rfl, rfl⟩), fun _ => rfl, fun _ => rfl,
      saddleChains_comp_relabelChains M (.inl ⟨rfl, rfl⟩) hD hC
        (LinkDiagram.SlidTriangle.isPlanar_of_relabelling
          (saddleRelabelling M (.inl ⟨rfl, rfl⟩)) hS) hS⟩
  · exact ⟨saddleRelabelling M (.inr ⟨rfl, rfl⟩), fun _ => rfl, fun _ => rfl,
      saddleChains_comp_relabelChains M (.inr ⟨rfl, rfl⟩) hD hC
        (LinkDiagram.SlidTriangle.isPlanar_of_relabelling
          (saddleRelabelling M (.inr ⟨rfl, rfl⟩)) hS) hS⟩

end FarFloer.HaydenSundberg

end
