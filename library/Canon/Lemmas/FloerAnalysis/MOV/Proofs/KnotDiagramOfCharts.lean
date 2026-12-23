/-
A placed diagram of a knot whose arcs have normal charts off the circles is a diagram of the knot.
-/
import Canon.Lemmas.FloerAnalysis.MOV.ProfileDisc
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SideDiagrams
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StagesAtKnot

/-!
# Diagrams of a knot from normal charts

A diagram with one basepoint is placed at the side of a node, and the two arcs of a knot have
normal charts over planes that miss the lower and the upper circles.  The discs under the arcs are
those of a diagram of the knot.

## Main results

* `FloerAnalysis.MOV.isKnotDiagramOf_of_normalCharts`.
-/

noncomputable section

open Set Filter Function Metric Topology Canon
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

variable {M : Canon.ClosedOrientedManifold 3}

/-- On a diagram with one basepoint any point off the circles may be the basepoint. -/
private theorem isPointedHeegaardDiagram_const {X : Type*} [TopologicalSpace X] [T2Space X]
    {g k : ℕ} {H₁ H₂ : Set X} {α β : Fin (g + k - 1) → Circle → X} {w : Fin k → X} (hk : k = 1)
    (h : Manifold3.IsPointedHeegaardDiagram g k H₁ H₂ α β w) {x : X}
    (hx : x ∈ (H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β)) :
    Manifold3.IsPointedHeegaardDiagram g k H₁ H₂ α β fun _ => x := by
  subst hk
  have key : ∀ {A : Set X}, x ∈ A → (∀ y ∈ A, ∃! i, w i ∈ connectedComponentIn A y) →
      ∀ y ∈ A, ∃! i : Fin 1, x ∈ connectedComponentIn A y := fun {A} hxA hA y hy => by
    obtain ⟨i, hi, -⟩ := hA y hy
    obtain ⟨j, hj, -⟩ := hA x hxA
    obtain rfl := Subsingleton.elim i j
    refine ⟨0, ?_, fun _ _ => Subsingleton.elim _ _⟩
    rw [connectedComponentIn_eq hi, ← connectedComponentIn_eq hj]
    exact mem_connectedComponentIn hxA
  exact { h with
    basepoint_injective := injective_of_subsingleton _
    basepoint_mem := fun _ => hx
    lower_component := key ⟨hx.1, fun h' => hx.2 (Or.inl h')⟩ h.lower_component
    upper_component := key ⟨hx.1, fun h' => hx.2 (Or.inr h')⟩ h.upper_component }

/-- **Diagrams from normal charts.**  The ends of the planes are the basepoints. -/
theorem isKnotDiagramOf_of_normalCharts {N : SplittingNode M} {L : Knot.Link (𝓡 3) M.carrier 1}
    {D : PointedDiagram} {x : D.Surface} {e : D.Surface → M.carrier}
    (h : IsKnotPlaced D {x} (L.toCircle 0) N.middle.lowSide e) (hx : x ∉ range D.w)
    {d : D.Surface → N.middle.surface.carrier} (hd : ∀ p, N.middle.collar (d p, 0) = e p)
    {τ₁ τ₂ : EuclideanSpace ℝ (Fin 2) → D.Surface} (hτ₁ : ∀ v, τ₁ v ∉ ⋃ i, range (D.lower i))
    (hτ₂ : ∀ v, τ₂ v ∉ ⋃ i, range (D.upper i))
    (hends : ∀ p ∈ range D.w ∪ {x}, ∃ s : ℝ, |s| = 1 ∧ τ₁ !₂[s, 0] = p ∧ τ₂ !₂[s, 0] = p)
    {η₁ η₂ : ℝ} {a₁ a₂ : Set M.carrier} {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin 3) → M.carrier}
    (h₁ : IsNormalChart N.middle.collar (closure N.middle.lowSide) (d ∘ τ₁) η₁ a₁ ψ₁)
    (h₂ : IsNormalChart N.middle.reverse.collar N.middle.lowSideᶜ (d ∘ τ₂) η₂ a₂ ψ₂)
    (hrange : range (L.toCircle 0) = a₁ ∪ a₂) :
    D.IsKnotDiagramOf (_root_.Manifold.Orientation.ofOther M.orientation) (fun _ => x) L := by
  have hU := N.middle.isOpen_lowSide
  have hc : HeegaardFloer.IsComplexHeegaardDiagram
      (_root_.Manifold.Orientation.ofOther M.orientation) D.genus D.k (closure N.middle.lowSide)
      N.middle.lowSideᶜ (fun i => e ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => e ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (e ∘ D.w) e :=
    (h.stage hU).isComplexHeegaardDiagram (isSide_lowSide N)
  have hcircle (γ : Fin D.d → Circle → D.Surface) :
      Manifold3.circleSet (fun i => e ∘ γ (Fin.cast D.genus_add_k_sub_one i)) =
        e '' ⋃ i, range (γ i) :=
    ((finCongr D.genus_add_k_sub_one).surjective.iUnion_comp fun i => range (e ∘ γ i)).trans
      (Manifold3.circleSet_comp e γ)
  have hcarrier : range (L.toCircle 0) = L.carrier :=
    (L.carrier_eq_iUnion_range_toCircle.trans (iSup_unique _)).symm
  have hmid : closure N.middle.lowSide ∩ N.middle.lowSideᶜ = frontier N.middle.lowSide :=
    Bridge.closure_lowSide_inter_compl N.middle
  have hinter := h.inter_eq
  rw [hcarrier] at hinter hrange
  have he := h.isEmbedding.injective
  have : Nonempty (Fin D.k) := ⟨⟨0, by have := h.k_eq_one; omega⟩⟩
  have : Subsingleton (Fin D.k) := by rw [h.k_eq_one]; infer_instance
  have hsub : ∀ {u : N.middle.surface.carrier × ℝ → M.carrier} {A a : Set M.carrier} {σ η ψ},
      IsNormalChart u A σ η a ψ → a ⊆ A := fun {u A a σ η ψ} h => by
    rw [← h.image_eq]
    exact image_subset_iff.2 fun q hq => (h.mem_iff q).2 (bounds_of_mem_arcProfile hq).2.2.2
  obtain ⟨D₁, h₁e, h₁s, h₁B, h₁K, h₁r⟩ := h₁.exists_arcDisc (B := N.middle.lowSideᶜ) (e := e)
    (hmid.trans (Bridge.frontier_closure_lowSide N.middle).symm) hd he
    (h.range_eq.trans (Bridge.frontier_closure_lowSide N.middle).symm) hτ₁ hrange (hsub h₂) (by
      rw [Bridge.frontier_closure_lowSide N.middle, hinter]
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨s, hs, rfl, -⟩ := hends p hp
      exact hd _ ▸ h₁.end_mem hs)
  obtain ⟨D₂, h₂e, h₂s, h₂B, h₂K, h₂r⟩ := h₂.exists_arcDisc (B := closure N.middle.lowSide)
    (e := e) (by rw [inter_comm, hmid, frontier_compl]) (fun p => by
      rw [← hd p]
      exact congrArg N.middle.collar (Prod.ext rfl neg_zero)) he
    (h.range_eq.trans (frontier_compl _).symm) hτ₂ (hrange.trans (union_comm _ _)) (hsub h₁) (by
      rw [frontier_compl, hinter]
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨s, hs, -, rfl⟩ := hends p hp
      have := h₂.end_mem hs
      rwa [← hd, show N.middle.collar (d (τ₂ !₂[s, 0]), 0) =
        N.middle.reverse.collar ((d ∘ τ₂) !₂[s, 0], 0)
        from congrArg N.middle.collar (Prod.ext rfl neg_zero.symm)])
  refine ⟨_, _, e, hc,
    { isPointed := ⟨hc.isPointed, isPointedHeegaardDiagram_const h.k_eq_one hc.isPointed ?_⟩
      crosses := fun i => ?_
      disjoint_basepoints := ?_
      carrier_inter := ?_
      lower_arcs := ?_
      upper_arcs := ?_ }⟩
  · rw [hcircle, hcircle, ← image_union, hmid]
    refine ⟨h.range_eq ▸ mem_range_self x, fun hx' => ?_⟩
    rcases (he.mem_set_image).1 hx' with hx' | hx' <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hx'
    · exact disjoint_left.1 (h.disjoint i).1 hi rfl
    · exact disjoint_left.1 (h.disjoint i).2 hi rfl
  · obtain ⟨s, hs, hs'⟩ := h.crossesOut i
    obtain ⟨t, ht, ht'⟩ := h.crossesIn x rfl
    obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hs'.and ht')
    simp only [L.toCircle_exp] at hs ht hsub
    exact ⟨s, t, ε, hε, hs, ht, fun u hu => ⟨fun h' => h' (hsub hu).1.2, (hsub hu).1.1,
      (hsub hu).2.2, fun h' => h' (hsub hu).2.1⟩⟩
  · rw [range_comp, range_comp, disjoint_image_iff he, range_const, disjoint_singleton_right]
    exact hx
  · rw [hmid, hinter, image_union, range_comp, range_comp, range_const]
  · refine ⟨fun _ => D₁, fun _ => ⟨h₁e, ?_⟩, fun i j hij => absurd (Subsingleton.elim i j) hij,
      fun _ => h₁B, fun _ => h₁K, h₁r.trans (iUnion_const (ι := Fin D.k) _).ge⟩
    rw [hcircle]
    exact h₁s
  · refine ⟨fun _ => D₂, fun _ => ⟨h₂e, ?_⟩, fun i j hij => absurd (Subsingleton.elim i j) hij,
      fun _ => h₂B, fun _ => h₂K, h₂r.trans (iUnion_const (ι := Fin D.k) _).ge⟩
    rw [hcircle]
    exact h₂s

end FloerAnalysis.MOV
