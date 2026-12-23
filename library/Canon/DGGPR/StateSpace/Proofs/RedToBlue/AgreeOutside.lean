import Canon.DGGPR.StateSpace.Proofs.Closed.RedToBlue
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.Kinds
import Canon.Lemmas.RibbonGraph.LegsOnCoupon

/-!
# Graphs with two kinds of red edges that agree outside a cube

Two graphs with red edges of two kinds agree outside a set in which there are no edges of the kind
`1`. So the cycles of this kind are the same, and they look the same when the labels of the two
graphs are read in different ways such that both become bichrome graphs.

## Main definitions

* `DGGPR.AgreeOutside`: closed graphs that agree outside a set.

## Main results

* `DGGPR.agreeOutside_of_isCubePicture`: graphs with a picture in a cube.
* `DGGPR.AgreeOutside.colourPart_eq`: the cycles of the kind `1` are the same.
* `DGGPR.AgreeOutside.relabel_edge`, `DGGPR.AgreeOutside.relabel_coupon`: they look the same.
-/

open CategoryTheory LatticeConjectures.Skein MonoidalCategory RibbonGraphB Set
open scoped ContDiff Manifold

universe v u

noncomputable section

/-- Graphs that agree near a coupon have the same edges attached to it. -/
theorem RibbonGraphB.Diagram.map_legs_eq_of_figure {K : Type u} [Category.{v} K]
    [MonoidalCategory K] [RightRigidCategory K] {A B : Boundary K} {D₀ D₁ : Diagram A B}
    {N : Set (ℝ × ℝ × ℝ)} (hN : ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × K, z.1 ∈ N →
      (z ∈ D₀.figure.1 ↔ z ∈ D₁.figure.1)) {c₀ : Fin D₀.graph.coupons} {c₁ : Fin D₁.graph.coupons}
    (h : unitSquare.domRestrict (D₀.plaque c₀) = unitSquare.domRestrict (D₁.plaque c₁))
    (hc : ∀ q ∈ unitSquare, D₁.plaque c₁ q ∈ N) (top : Bool) :
    (D₀.graph.legs c₀ top).map (fun b => (D₀.colouring.ribbon b.1, D₀.graph.upward b !top)) =
      (D₁.graph.legs c₁ top).map fun b => (D₁.colouring.ribbon b.1, D₁.graph.upward b !top) := by
  have hc₀ : ∀ q ∈ unitSquare, D₀.plaque c₀ q ∈ N := fun q hq => by
    rw [show D₀.plaque c₀ q = D₁.plaque c₁ q from congrFun h ⟨q, hq⟩]
    exact hc q hq
  refine Diagram.map_legs_eq_of_isSameCoupon (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (g := _root_.id)
    (ψ := _root_.id) (ψ' := _root_.id) (h ▸ IsSameCoupon.refl _) hc (injOn_id N) hc₀ (injOn_id N)
    (fun q _ => ⟨mdifferentiableAt_id, ?_⟩) (fun q _ => mdifferentiableAt_id)
    (fun z hz hzN _ => ⟨z, (hN z hzN).2 hz, hzN, rfl⟩)
    (fun z hz hzN _ => ⟨z, (hN z hzN).1 hz, hzN, rfl, rfl, rfl⟩) top
  rw [mfderiv_id]
  exact fun _ _ h => h

namespace DGGPR

open LabelColour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}

/-- A coupon with red edges of the kind `1` looks the same for two readings of the labels, when both
are bichrome. -/
theorem relabel_eq_of_isBichrome [Nontrivial C] {s₀ s₁ : C → Fin 2 → C} (hs₀ : ∀ X, s₀ X 1 = X)
    (hs₁ : ∀ X, s₁ X 1 = X)
    {D₀ D₁ : Diagram (Boundary.empty : Boundary (LabelColour (Fin 2) C)) Boundary.empty}
    (h₀ : IsBichrome i (relabelled s₀ D₀)) (h₁ : IsBichrome i (relabelled s₁ D₁))
    {c₀ : Fin D₀.graph.coupons} {c₁ : Fin D₁.graph.coupons}
    (hf : Arrow.mk (D₀.colouring.coupon c₀) = Arrow.mk (D₁.colouring.coupon c₁))
    (hl : ∀ top, (D₀.graph.legs c₀ top).map
      (fun b => (D₀.colouring.ribbon b.1, D₀.graph.upward b !top)) =
        (D₁.graph.legs c₁ top).map fun b => (D₁.colouring.ribbon b.1, D₁.graph.upward b !top))
    (hred : ∃ top, ∃ b ∈ D₁.graph.legs c₁ top, D₁.colouring.ribbon b.1 = red C 1) :
    (relabel s₀).mapArrow.obj (Arrow.mk (D₁.colouring.coupon c₁)) =
        (relabel s₁).mapArrow.obj (Arrow.mk (D₁.colouring.coupon c₁)) ∧
      ∀ top, ∀ b ∈ D₁.graph.legs c₁ top, (relabel s₀).obj (D₁.colouring.ribbon b.1) =
        (relabel s₁).obj (D₁.colouring.ribbon b.1) := by
  have hm₀ (top : Bool) : (D₀.graph.legs c₀ top).map
      (fun b => ((relabel s₀).obj (D₀.colouring.ribbon b.1), D₀.graph.upward b !top)) =
      (D₁.graph.legs c₁ top).map
        fun b => ((relabel s₀).obj (D₁.colouring.ribbon b.1), D₁.graph.upward b !top) := by
    have h := congrArg (List.map (Prod.map (relabel s₀).obj _root_.id)) (hl top)
    rw [List.map_map, List.map_map] at h
    exact h
  have ha₀ : Arrow.mk ((relabelled s₀ D₀).colouring.coupon c₀) =
      (relabel s₀).mapArrow.obj (Arrow.mk (D₁.colouring.coupon c₁)) :=
    (mapColouring_arrow (isStrictOnObjects_relabel s₀) D₀.colouring c₀).trans (congrArg _ hf)
  have ha₁ : Arrow.mk ((relabelled s₁ D₁).colouring.coupon c₁) =
      (relabel s₁).mapArrow.obj (Arrow.mk (D₁.colouring.coupon c₁)) :=
    mapColouring_arrow (isStrictOnObjects_relabel s₁) D₁.colouring c₁
  obtain ⟨top, b, hb, hr⟩ := hred
  have key : ∀ {l l' f}, IsCoupon (relabelled s₀ D₀) c₀ l l' f →
      IsCoupon (relabelled s₁ D₁) c₁ l l' f →
      (relabel s₀).mapArrow.obj (Arrow.mk (D₁.colouring.coupon c₁)) =
        (relabel s₁).mapArrow.obj (Arrow.mk (D₁.colouring.coupon c₁)) ∧
      ∀ top, ∀ b ∈ D₁.graph.legs c₁ top, (relabel s₀).obj (D₁.colouring.ribbon b.1) =
        (relabel s₁).obj (D₁.colouring.ribbon b.1) := fun {l l' f} h h' => by
    refine ⟨ha₀.symm.trans (h.2.2.trans (h'.2.2.symm.trans ha₁)), fun top b hb => ?_⟩
    cases top
    · exact congrArg Prod.fst (List.map_inj_left.1
        ((hm₀ false).symm.trans (h.1.trans h'.1.symm)) b hb)
    · exact congrArg Prod.fst (List.map_inj_left.1
        ((hm₀ true).symm.trans (h.2.1.trans h'.2.1.symm)) b hb)
  have hlen : ∀ {l l' l₁ l₁' f f'}, IsCoupon (relabelled s₀ D₀) c₀ l l' f →
      IsCoupon (relabelled s₁ D₁) c₁ l₁ l₁' f' → l.length = l₁.length := fun h h' => by
    have e := congrArg List.length (hl false)
    rw [List.length_map, List.length_map] at e
    rw [← h.1, ← h'.1, List.length_map, List.length_map]
    exact e
  rcases h₀.coupon c₀ with ⟨h, -⟩ | h | h
  · have hmem : (D₁.colouring.ribbon b.1, D₁.graph.upward b !top) ∈ (D₀.graph.legs c₀ top).map
        fun b => (D₀.colouring.ribbon b.1, D₀.graph.upward b !top) := by
      rw [hl top]
      exact List.mem_map_of_mem hb
    obtain ⟨b₀, hb₀, e⟩ := List.mem_map.1 hmem
    obtain ⟨V, hV⟩ := h top b₀ hb₀
    refine (red_ne_blue V ?_).elim
    rw [← hV, ← relabel_red hs₀, ← hr, ← (Prod.mk.inj e).1]
    rfl
  all_goals
    rcases h₁.coupon c₁ with ⟨h', -⟩ | h' | h'
    · obtain ⟨V, hV⟩ := h' top b hb
      refine (red_ne_blue V ?_).elim
      rw [← hV, ← relabel_red hs₁, ← hr]
      rfl
  · exact key h h'
  · exact absurd (hlen h h') (by simp)
  · exact absurd (hlen h h') (by simp)
  · exact key h h'

/-! ### Graphs that agree outside a set -/

section Agree

variable {G : Fin 2 → Diagram (Boundary.empty : Boundary (LabelColour (Fin 2) C)) Boundary.empty}

/-- The graphs `G a` agree outside the set `Q`. In `Q` there are no edges of the kind `1`, and each
coupon lies in `Q` or outside. -/
structure AgreeOutside (Q : Set (ℝ × ℝ × ℝ))
    (G : Fin 2 → Diagram (Boundary.empty : Boundary (LabelColour (Fin 2) C)) Boundary.empty) :
    Prop where
  edge a b : ∀ z ∈ (G a).figure.1, z.1 ∉ Q → z ∈ (G b).figure.1
  coupon a b : ∀ w ∈ (G a).figure.2, range w.1 ⊆ Q ∨ Disjoint (range w.1) Q ∧ w ∈ (G b).figure.2
  colour a : ∀ z ∈ (G a).figure.1, z.1 ∈ Q → z.2.2.2 ≠ red C 1

namespace AgreeOutside

variable {Q : Set (ℝ × ℝ × ℝ)} (h : AgreeOutside Q G)

include h

/-- The edges of the kind `1` and their coupons lie outside. -/
theorem notMem {a : Fin 2} {p : ℝ × ℝ × ℝ} (hp : p ∈ colourPart (G a) (red C 1)) : p ∉ Q := by
  obtain ⟨z, hz, hc, rfl | ⟨w, hw, hzw, hp⟩⟩ := hp
  · exact fun hq => h.colour a z hz hq hc
  · rcases h.coupon a a w hw with hw | ⟨hw, -⟩
    · exact (h.colour a z hz (hw hzw) hc).elim
    · exact disjoint_left.1 hw hp

/-- The edges of the kind `1` and their coupons are the same. -/
theorem colourPart_eq (a b : Fin 2) :
    colourPart (G a) (red C 1) = colourPart (G b) (red C 1) := by
  suffices H : ∀ a b, colourPart (G a) (red C 1) ⊆ colourPart (G b) (red C 1) from
    (H a b).antisymm (H b a)
  rintro a b p ⟨z, hz, hc, hp⟩
  have hzQ : z.1 ∉ Q := fun hq => h.colour a z hz hq hc
  refine ⟨z, h.edge a b z hz hzQ, hc, hp.imp_right fun ⟨w, hw, hzw, hp⟩ => ⟨w, ?_, hzw, hp⟩⟩
  exact ((h.coupon a b w hw).resolve_left fun hw => hzQ (hw hzw)).2

variable [Nontrivial C] {s₀ s₁ : C → Fin 2 → C} (hs₀ : ∀ X, s₀ X 1 = X) (hs₁ : ∀ X, s₁ X 1 = X)
  (h₀ : IsBichrome i (relabelled s₀ (G 0))) (h₁ : IsBichrome i (relabelled s₁ (G 1)))

include hs₀ hs₁ h₀ h₁

/-- A coupon with an edge of the kind `1` looks the same in both bichrome graphs. -/
theorem relabel_coupon {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow (LabelColour (Fin 2) C)}
    (hw : w ∈ (G 1).figure.2) {p : ℝ × ℝ × ℝ} (hp : p ∈ colourPart (G 1) (red C 1))
    (hpw : p ∈ range w.1) :
    (relabel s₀).mapArrow.obj w.2 = (relabel s₁).mapArrow.obj w.2 ∧
      range w.1 ⊆ colourPart (G 1) (red C 1) ∧
      ∀ z ∈ (G 1).figure.1, z.1 ∈ range w.1 →
        (relabel s₀).obj z.2.2.2 = (relabel s₁).obj z.2.2.2 := by
  obtain ⟨z, hz, hc, hzw⟩ : ∃ z ∈ (G 1).figure.1, z.2.2.2 = red C 1 ∧ z.1 ∈ range w.1 := by
    obtain ⟨z, hz, hc, rfl | ⟨w', hw', hzw, hp⟩⟩ := hp
    · exact ⟨z, hz, hc, hpw⟩
    · refine ⟨z, hz, hc, ?_⟩
      obtain ⟨c, rfl⟩ := hw
      obtain ⟨c', rfl⟩ := hw'
      obtain ⟨q, hq⟩ := hpw
      obtain ⟨q', hq'⟩ := hp
      obtain ⟨rfl, -⟩ := (G 1).plaque_injective c c' q q' q.2 q'.2 (hq.trans hq'.symm)
      exact hzw
  have hzQ : z.1 ∉ Q := h.notMem ⟨z, hz, hc, .inl rfl⟩
  obtain ⟨hwQ, hw₀⟩ := (h.coupon 1 0 w hw).resolve_left fun hw => hzQ (hw hzw)
  obtain ⟨c₁, rfl⟩ := hw
  obtain ⟨c₀, hc₀⟩ := hw₀
  have hleg : ∀ z ∈ (G 1).figure.1, z.1 ∈ range (unitSquare.domRestrict ((G 1).plaque c₁)) →
      ∃ top, ∃ b ∈ (G 1).graph.legs c₁ top, (G 1).colouring.ribbon b.1 = z.2.2.2 := by
    rintro _ ⟨r, s, hs, a, -, b, -, c, rfl⟩ ⟨q, hq⟩
    obtain ⟨e, top, hl, -⟩ := (G 1).strand_plaque r c₁ s q hs q.2 hq.symm
    exact ⟨top, _, hl, rfl⟩
  have key := relabel_eq_of_isBichrome hs₀ hs₁ h₀ h₁ (c₀ := c₀) (c₁ := c₁)
    (congrArg Prod.snd hc₀) (Diagram.map_legs_eq_of_figure (N := Qᶜ)
      (fun z hz => ⟨fun hz' => h.edge 0 1 z hz' hz, fun hz' => h.edge 1 0 z hz' hz⟩)
      (congrArg Prod.fst hc₀) fun q hq => disjoint_left.1 hwQ ⟨⟨q, hq⟩, rfl⟩)
    (by obtain ⟨top, b, hb, e⟩ := hleg z hz hzw; exact ⟨top, b, hb, e.trans hc⟩)
  refine ⟨key.1, fun p hp => ⟨z, hz, hc, .inr ⟨_, ⟨c₁, rfl⟩, hzw, hp⟩⟩, fun z hz hzw => ?_⟩
  obtain ⟨top, b, hb, e⟩ := hleg z hz hzw
  exact e ▸ key.2 top b hb

/-- An edge on the cycles of the kind `1` looks the same in both bichrome graphs. -/
theorem relabel_edge {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × LabelColour (Fin 2) C}
    (hz : z ∈ (G 1).figure.1) (hp : z.1 ∈ colourPart (G 1) (red C 1)) :
    (relabel s₀).obj z.2.2.2 = (relabel s₁).obj z.2.2.2 := by
  obtain ⟨z', hz', hc, e | ⟨w, hw, hzw, hp'⟩⟩ := id hp
  · obtain ⟨r, s, hs, a, -, b, -, c, rfl⟩ := hz
    obtain ⟨r', s', hs', a', -, b', -, c', rfl⟩ := hz'
    obtain ⟨rfl, -⟩ := (G 1).strand_injective _ _ _ _ hs' hs e
    rw [show (G 1).colouring.ribbon r' = red C 1 from hc, relabel_red hs₀, relabel_red hs₁]
  · exact (h.relabel_coupon hs₀ hs₁ h₀ h₁ hw hp hp').2.2 z hz hp'

/-- The cycles of the kind `0` have no point in common with those of the kind `1`. -/
theorem disjoint_colourPart {P : C} (hs₀' : ∀ X, s₀ X 0 = X) (hs₁' : ∀ X, s₁ X 0 = P) :
    Disjoint (colourPart (G 1) (red C 1)) (colourPart (G 0) (red C 0)) := by
  rw [disjoint_left]
  rintro p hp ⟨z, hz, hc, hz'⟩
  have hpQ := h.notMem hp
  have key : (relabel s₀).obj z.2.2.2 ≠ (relabel s₁).obj z.2.2.2 := fun e => by
    rw [hc, relabel_red hs₀', relabel_red_eq_blue hs₁'] at e
    exact DGGPR.red_ne_blue P e
  rcases hz' with rfl | ⟨w, hw, hzw, hpw⟩
  · exact key (h.relabel_edge hs₀ hs₁ h₀ h₁ (h.edge 0 1 z hz hpQ) hp)
  · obtain ⟨hd, hw⟩ := (h.coupon 0 1 w hw).resolve_left fun hw => hpQ (hw hpw)
    exact key ((h.relabel_coupon hs₀ hs₁ h₀ h₁ hw hp hpw).2.2 z
      (h.edge 0 1 z hz (disjoint_left.1 hd hzw)) hzw)

end AgreeOutside

/-- Closed graphs with one picture in a cube agree outside it. -/
theorem agreeOutside_of_isCubePicture [Nontrivial C]
    {X Y : FreeMonoidalCategory (LabelColour (Fin 2) C × Bool)}
    {E : Fin 2 → RibbonDiagramB (LabelColour (Fin 2) C) X Y}
    (hE : ∀ a, ∀ z ∈ (E a).figure.1, z.2.2.2 = red C 0 ∨ ∃ W : C, z.2.2.2 = blue W)
    {ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ}
    (hG : SurfaceDiagram.IsCubePicture ε (fun a => (E a).figure) fun a => (G a).toSurface) :
    AgreeOutside (surfacePt ⁻¹' (ε '' Icc 0 1)) G where
  edge a b z hz hzQ := by
    have h : (surfacePt z.1, z.2) ∈ ((G a).toSurface.figure.outside (ε '' Icc 0 1)).1 :=
      ⟨(G a).figure_toSurface ▸ ⟨z, hz, rfl⟩, hzQ⟩
    rw [hG.outside_eq a b] at h
    have h' := h.1
    rw [Diagram.figure_toSurface] at h'
    obtain ⟨z', hz', e⟩ := h'
    exact (show z' = z from congrArg (fun w => (spacePt w.1, w.2)) e) ▸ hz'
  coupon a b w hw := by
    have h : (fun q => surfacePt (w.1 q), w.2) ∈ (G a).toSurface.figure.2 :=
      (G a).figure_toSurface ▸ ⟨w, hw, rfl⟩
    by_cases hi : (range (fun q => surfacePt (w.1 q)) ∩ ε '' Icc 0 1).Nonempty
    · have h' : (fun q => surfacePt (w.1 q), w.2) ∈
          ((G a).toSurface.figure.inside (ε '' Icc 0 1)).2 := ⟨h, hi⟩
      rw [hG.inside_eq a] at h'
      obtain ⟨w', hw', e⟩ := h'
      left
      rintro _ ⟨q, rfl⟩
      exact ⟨w'.1 q, interior_subset (openCube_subset_interior_cube
        (RibbonDiagramB.mem_openCube_of_mem_figure_snd (E a) hw' q)),
        congrFun (congrArg Prod.fst e) q⟩
    · have hd : Disjoint (range fun q => surfacePt (w.1 q)) (ε '' Icc 0 1) :=
        disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hi)
      have h' : (fun q => surfacePt (w.1 q), w.2) ∈
          ((G a).toSurface.figure.outside (ε '' Icc 0 1)).2 := ⟨h, hd⟩
      rw [hG.outside_eq a b] at h'
      have h'' := h'.1
      rw [Diagram.figure_toSurface] at h''
      obtain ⟨w', hw', e⟩ := h''
      refine .inr ⟨?_, (show w' = w from congrArg (fun w => (spacePt ∘ w.1, w.2)) e) ▸ hw'⟩
      rw [disjoint_left] at hd ⊢
      rintro _ ⟨q, rfl⟩ hq
      exact hd ⟨q, rfl⟩ hq
  colour a z hz hzQ := by
    have h : (surfacePt z.1, z.2) ∈ ((G a).toSurface.figure.inside (ε '' Icc 0 1)).1 :=
      ⟨(G a).figure_toSurface ▸ ⟨z, hz, rfl⟩, hzQ⟩
    rw [hG.inside_eq a] at h
    obtain ⟨z', hz', e⟩ := h
    have e' : z'.2.2.2 = z.2.2.2 := congrArg (fun w => w.2.2.2) e
    rw [← e']
    rcases hE a z' hz' with h | ⟨W, h⟩ <;> rw [h]
    · exact LabelColour.red_injective.ne zero_ne_one
    · exact (LabelColour.red_ne_blue 1 W).symm

/-- The red cycles, when a kind is red or blue. -/
theorem redPart_relabelled [Nontrivial C] {J : Type}
    {D : Diagram (Boundary.empty : Boundary (LabelColour J C)) Boundary.empty}
    (hD : ∀ r, (∃ j, D.colouring.ribbon r = red C j) ∨ ∃ W, D.colouring.ribbon r = blue W)
    (s : C → J → C) : redPart (relabelled s D).figure =
      {p | ∃ j, (∀ X, s X j = X) ∧ p ∈ colourPart D (red C j)} := by
  rw [redPart, DefectTQFT.RT.Recolour.figure_diagram]
  ext p
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, hc, hp⟩
    have hp' : z.1 = p ∨ ∃ w ∈ D.figure.2, z.1 ∈ range w.1 ∧ p ∈ range w.1 := by
      refine hp.imp_right ?_
      rintro ⟨_, ⟨w, hw, rfl⟩, h⟩
      exact ⟨w, hw, h⟩
    have hz' := hz
    obtain ⟨r, _, _, _, _, _, _, _, rfl⟩ := hz'
    rcases hD r with ⟨j, hj⟩ | ⟨W, hW⟩
    · refine ⟨j, fun X => ?_, _, hz, hj, hp'⟩
      exact congrArg (fun c : BichromeColour C => c.obj ⟨X⟩)
        ((congrArg (relabel s).obj hj).symm.trans hc)
    · exact (DGGPR.red_ne_blue W (hc.symm.trans ((congrArg (relabel s).obj hW).trans
        (LabelColour.relabel_blue s W)))).elim
  · rintro ⟨j, hj, z, hz, hc, hp⟩
    refine ⟨_, ⟨z, hz, rfl⟩, (congrArg (relabel s).obj hc).trans (relabel_red hj), hp.imp_right ?_⟩
    rintro ⟨w, hw, h⟩
    exact ⟨_, ⟨w, hw, rfl⟩, h⟩

end Agree

end DGGPR

end
