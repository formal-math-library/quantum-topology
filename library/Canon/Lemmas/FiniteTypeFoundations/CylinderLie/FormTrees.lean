/-
Trees in the slots of frames as values of cuts.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Forms
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.GlueCuts
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.ChordCabling
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.ChordMonomials
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.TreeBraids

/-!
# Trees in the slots of frames as values of cuts

Let linear maps on the Drinfeld–Kohno Lie algebras be given for the places of the leaves of
frames. Let them, on elements of trees, depend only on the places of the strands that carry legs,
be multiplied by a scalar when the signs of the places are made positive, and vanish where a leg
sits on a free leaf. Then the image of the element of a tree under cabling
and deleting strands has its values in the span of the values of cuts of coloured graphs.

## Main definitions

* `CylinderLie.LeafSite.colour`, `CylinderLie.LeafSite.positive`, `CylinderLie.LeafSite.restrict`.

## Main results

* `CylinderLie.cable_tree_mem_span_cutValue`: the values of cabled trees.
-/

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

open Jacobi Jacobi.Diagram ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra ChordRoot CutTree

variable {g n m k : ℕ}

/-- The place of a colour: a positive ring round the leg of a top or a bottom arc. -/
def LeafSite.colour : Fin g ⊕ Fin g → LeafSite g m :=
  Sum.elim (fun i => .top i true) fun i => .bottom i true

/-- The place with its sign made positive. -/
def LeafSite.positive : LeafSite g m → LeafSite g m
  | .bottom i _ => .bottom i true
  | .top i _ => .top i true
  | .pair b _ => .pair b true
  | .free t => .free t

open Classical in
/-- The place among some of the leaves, a partner outside them being deleted. -/
def LeafSite.restrict (f : Fin n → Fin m) : LeafSite g m → LeafSite g n
  | .bottom i σ => .bottom i σ
  | .top i σ => .top i σ
  | .pair b σ => if h : ∃ j, f j = b then .pair h.choose σ else .free 0
  | .free t => .free t

/-- Restricted places are consistent. -/
theorem IsFramePlaces.restrict {col : Fin m → LeafSite g m} (h : IsFramePlaces col)
    {f : Fin n → Fin m} (hf : Function.Injective f) :
    IsFramePlaces fun i => (col (f i)).restrict f := by
  intro a b σ e
  rcases hc : col (f a) with ⟨i, τ⟩ | ⟨i, τ⟩ | ⟨b₀, τ⟩ | t <;>
    simp only [hc, LeafSite.restrict, reduceCtorEq] at e
  split_ifs at e with hb
  obtain ⟨rfl, rfl⟩ := LeafSite.pair.inj e
  obtain ⟨hne, hb'⟩ := h _ _ _ hc
  have hch : f hb.choose = b₀ := hb.choose_spec
  refine ⟨fun e' => hne (by rw [← hch, e']), ?_⟩
  have ha : ∃ j, f j = f a := ⟨a, rfl⟩
  simp only [hch, hb', LeafSite.restrict, dif_pos ha, hf ha.choose_spec]

/-- The places of a cut are consistent. -/
theorem isFramePlaces_cutPlaces {L C : Type} {n : ℕ} (col : L → Fin g ⊕ Fin g)
    (eD : L ⊕ C × Bool ≃ Fin n) :
    IsFramePlaces (CutTree.cutPlaces (P := LeafSite g n) LeafSite.colour (fun a => .pair a true)
      col eD) := by
  intro a b σ hab
  obtain ⟨x, rfl⟩ := eD.surjective a
  rcases x with l | ⟨c, b'⟩
  · rcases hcl : col l with i | i <;>
      simp [CutTree.cutPlaces, hcl, LeafSite.colour] at hab
  · simp only [CutTree.cutPlaces, eD.symm_apply_apply, LeafSite.pair.injEq] at hab
    obtain ⟨rfl, rfl⟩ := hab
    refine ⟨fun h => by simpa using eD.injective h, ?_⟩
    simp [CutTree.cutPlaces]

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- **The values of cabled trees** lie in the span of the values of cuts of coloured graphs. -/
theorem cable_tree_mem_span_cutValue (hk : 0 < k)
    (φ : ∀ {n : ℕ}, (Fin n → LeafSite g n) → DrinfeldKohnoLieAlgebra ℚ n →ₗ[ℚ] W)
    (hrestrict : ∀ {m} (col : Fin m → LeafSite g m), IsFramePlaces col →
      ∀ (f : Fin (k + 2) → Fin m), Function.Injective f →
      ∀ D : Diagram (Fin k) (Fin (k + 2)), D.Connected → ¬ D.HasCycle → ∀ i,
        φ col (fromRoot (genFamily ℚ) (f i) (D.word ℚ f (Sum.inr i))) =
          φ (fun a => (col (f a)).restrict f)
            (fromRoot (genFamily ℚ) i (D.word ℚ id (Sum.inr i))))
    (hsign : ∀ col : Fin (k + 2) → LeafSite g (k + 2), IsFramePlaces col →
      ∀ D : Diagram (Fin k) (Fin (k + 2)), D.Connected → ¬ D.HasCycle → ∀ i, ∃ r : ℚ,
        φ col (fromRoot (genFamily ℚ) i (D.word ℚ id (Sum.inr i))) =
          r • φ (fun a => (col a).positive) (fromRoot (genFamily ℚ) i (D.word ℚ id (Sum.inr i))))
    (hfree : ∀ col : Fin (k + 2) → LeafSite g (k + 2), IsFramePlaces col →
      ∀ D : Diagram (Fin k) (Fin (k + 2)), D.Connected → ¬ D.HasCycle → ∀ i t,
        col i = .free t → φ col (fromRoot (genFamily ℚ) i (D.word ℚ id (Sum.inr i))) = 0)
    {x : DrinfeldKohnoLieAlgebra ℚ n} (hx : x ∈ treeElements ℚ n k) {π : Fin m → Fin n}
    {ψ : DrinfeldKohnoLieAlgebra ℚ n →ₗ⁅ℚ⁆ DrinfeldKohnoLieAlgebra ℚ m}
    (hψ : ∀ p q, p ≠ q →
      ψ (genFamily ℚ p q) = ∑ a ∈ strandsOver π p, ∑ b ∈ strandsOver π q, genFamily ℚ a b)
    (col : Fin m → LeafSite g m) (hcol : IsFramePlaces col) :
    φ col (ψ x) ∈
      Submodule.span ℚ {y | ∃ (m : ℕ) (G : Diagram (Fin k) (Fin m))
        (col : Fin m → Fin g ⊕ Fin g), G.Connected ∧ DiagramSpace.IsSubstantial Set.univ G col ∧
        IsCutValue (φ (n := k + 2)) LeafSite.colour (fun a => .pair a true) G col y} := by
  obtain ⟨D, c, i₀, hc, hD, hinj, rfl⟩ := hx
  refine Submodule.span_induction (p := fun x _ => φ col x ∈ Submodule.span ℚ _) ?_
    (by rw [map_zero]; exact zero_mem _) (fun _ _ _ _ hx hy => by rw [map_add]; exact add_mem hx hy)
    (fun r _ _ hx => by rw [map_smul]; exact Submodule.smul_mem _ r hx)
    (cable_word_mem_span hψ hc hD hinj i₀)
  rintro _ ⟨s, hs, -, rfl⟩
  rw [hrestrict col hcol s hs D hc hD i₀]
  -- make the signs positive
  set pl := fun a => (col (s a)).restrict s with hpl
  have hp : IsFramePlaces pl := hcol.restrict hs
  obtain ⟨r, hr'⟩ := hsign pl hp D hc hD i₀
  rw [hr']
  refine Submodule.smul_mem _ r (mem_span_cutValue _ _ _ hk hc hD (fun a => (pl a).positive)
    (fun a b e => (LeafSite.pair.inj e).1) (fun γ j e => ?_) (fun i j e => ?_)
    (fun i h₁ h₂ => ?_) i₀)
  · rcases γ with _ | _ <;> simp [LeafSite.colour] at e
  · rcases hi : pl i with ⟨i', σ⟩ | ⟨i', σ⟩ | ⟨b, σ⟩ | t <;>
      simp only [hi, LeafSite.positive, reduceCtorEq] at e
    obtain ⟨rfl, -⟩ := LeafSite.pair.inj e
    obtain ⟨hne, hb⟩ := hp _ _ _ hi
    exact ⟨hne, by rw [hb]; rfl⟩
  · rcases hi : pl i with ⟨i', σ⟩ | ⟨i', σ⟩ | ⟨b, σ⟩ | t
    · exact absurd (by rw [hi]; rfl) (h₁ (Sum.inr i'))
    · exact absurd (by rw [hi]; rfl) (h₁ (Sum.inl i'))
    · exact absurd (by rw [hi]; rfl) (h₂ b)
    · refine hfree _ (fun a b σ e => ?_) D hc hD i t (by rw [hi]; rfl)
      rcases ha : pl a with ⟨i', τ⟩ | ⟨i', τ⟩ | ⟨b', τ⟩ | t' <;>
        simp only [ha, LeafSite.positive, reduceCtorEq] at e
      obtain ⟨rfl, rfl⟩ := LeafSite.pair.inj e
      obtain ⟨hne, hb⟩ := hp _ _ _ ha
      exact ⟨hne, by rw [hb]; rfl⟩

end FiniteTypeFoundations.CylinderLie
