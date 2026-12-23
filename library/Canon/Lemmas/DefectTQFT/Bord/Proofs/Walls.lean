/-
Homeomorphisms of decorated bordisms are made piecewise linear on the walls.
-/
import Canon.Lemmas.DefectTQFT.Bord.Proofs.OpenWalls
import Canon.Lemmas.DefectTQFT.Bord.Proofs.WalledPages

/-!
# Homeomorphisms that are piecewise linear on the walls

A homeomorphism of decorated bordisms of dimension three that keeps the labels, and is piecewise
linear near the vertices and the ends, becomes piecewise linear on all walls after an isotopy that
keeps the labels.  The source is moved first along the lines, then on the walls near the lines, and
then on the rest of the walls.

## Main results

* `DefectTQFT.DefectBordism.exists_isotopy_isPLOn`
-/

open Set DecompositionSpace Manifold3.SmoothUniqueness Topology Filter
open scoped unitInterval

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c}

/-- A motion of the source that rests near a point keeps piecewise linearity there. -/
theorem IsPLAt.comp_slice {g : P.Space → Q.Space} {x : P.Space} (h : IsPLAt g x) {V : Set P.Space}
    (hV : IsOpen V) (hx : x ∈ V) (T : SupportedIsotopy P.Space Vᶜ) (t : I) :
    IsPLAt (fun x => g (T.slice t x)) x :=
  h.congr_of_eventuallyEq (by
    filter_upwards [hV.mem_nhds hx] with y hy
    rw [Function.comp_apply, Function.comp_apply, T.slice_of_notMem t (not_not.2 hy)])

/-- A map that is piecewise linear at a point is so on every set near it. -/
theorem IsPLAt.isPLOnAt {g : P.Space → Q.Space} {x : P.Space} (h : IsPLAt g x) (A : Set P.Space) :
    IsPLOnAt g A x := fun _ => by
  obtain ⟨u, hu, B, hB⟩ := h
  exact ⟨Subtype.val ⁻¹' u, continuous_subtype_val.continuousAt.preimage_mem_nhds hu, B,
    fun y hy => hB y.1 hy⟩

end StratifiedComplex

namespace DefectBordism

variable {D : DefectData.{u} 3} {M N : DefectObj D}

/-- **Walls.**  A homeomorphism that keeps labels and is piecewise linear at the points of a closed
set, which contains the ends, the vertices and what goes to these, becomes piecewise linear on the
walls by a motion of the target that keeps the labels and rests near the image of the closed set. -/
theorem exists_isotopy_isPLOn (W W' : DefectBordism M N) (g : W.complex.Space ≃ₜ W'.complex.Space)
    (hg : ∀ x, W'.complex.labelAt (g x) = W.complex.labelAt x) {F : Set W.complex.Space}
    (hF : IsClosed F)
    (hv : ∀ x, (W.complex.support x.1).card = 1 ∨ (W'.complex.support (g x).1).card = 1 → x ∈ F)
    (hE : ∀ x, (∀ v ∈ W.complex.support x.1, v ∈ W.endVertices) ∨
      (∀ v ∈ W'.complex.support (g x).1, v ∈ W'.endVertices) → x ∈ F)
    (hgF : ∀ x ∈ F, IsPLAt g x) :
    ∃ (V : Set W'.complex.Space) (Φ : SupportedIsotopy W'.complex.Space Vᶜ), IsOpen V ∧ g '' F ⊆ V ∧
      (∀ t y, W'.complex.labelAt (Φ.slice t y) = W'.complex.labelAt y) ∧
      IsPLOn (fun x => Φ.slice 1 (g x)) W.complex.walls := by
  have hl : ∀ {V : Set W.complex.Space} (T : SupportedIsotopy W.complex.Space Vᶜ),
      (∀ t x, W.complex.support (T.slice t x).1 = W.complex.support x.1) →
        ∀ t x, W.complex.labelAt (T.slice t x) = W.complex.labelAt x := fun T h t x => by
    rw [labelAt, labelAt, h]
  have hback : ∀ {V : Set W.complex.Space} (T : SupportedIsotopy W.complex.Space Vᶜ), F ⊆ V →
      ∀ x, T.slice 1 x ∈ F → x ∈ F := fun T h x hx => by
    have := T.slice_of_notMem 1 (not_not.2 (h hx))
    rwa [← (T.slice 1).injective this]
  obtain ⟨V₁, T₁, hV₁, hF₁, hs₁, h₁⟩ := exists_isotopy_isPLOnAt_lines W.frontier g.continuous
    g.injective hg hF (fun x _ => hv x) fun x hx => (hgF x hx).isPLOnAt _
  obtain ⟨V₂, T₂, hV₂, hF₂, hs₂, h₂⟩ := exists_isotopy_isPLOnAt_pages W.frontier
    ((T₁.slice 1).trans g) (fun x => (hg _).trans (hl T₁ hs₁ 1 x)) hF
    (fun x _ hx => hx.elim (fun h => hv x (Or.inl h)) fun h => hback T₁ hF₁ x (hv _ (Or.inr h)))
    (fun x hx => ((hgF x hx).comp_slice hV₁ (hF₁ hx) T₁ 1).isPLOnAt _) h₁
  obtain ⟨V₃, T₃, hV₃, hF₃, hl₃, h₃⟩ := exists_isotopy_isPLOn_walls W W'
    ((T₂.slice 1).trans ((T₁.slice 1).trans g))
    (fun x => (hg _).trans ((hl T₁ hs₁ 1 _).trans (hl T₂ hs₂ 1 x)))
    (hF.union (isClosed_lines W.frontier)) (fun x hx => hx.elim
      (fun hx => (((hgF x hx).comp_slice hV₁ (hF₁ hx) T₁ 1).comp_slice hV₂ (hF₂ hx) T₂ 1).isPLOnAt
        _)
      (h₂ x)) fun x ⟨y, hy, hy3⟩ hxA => by
    rw [mem_union, not_or] at hxA
    refine ⟨?_, ?_, ?_⟩
    · have h2 : y.1 = 2 := by
        have h1 : ¬ (y.1 : ℕ) ≤ 1 := fun h => hxA.2 ⟨y, hy, h⟩
        have h3 : (y.1 : ℕ) ≠ 3 := fun h => hy3 (Fin.ext h)
        have := y.1.isLt
        exact Fin.ext (by change (y.1 : ℕ) = 2; omega)
      obtain ⟨i, y⟩ := y
      obtain rfl : i = 2 := h2
      exact ⟨y, hy⟩
    · by_contra! h
      exact hxA.1 (hE x (Or.inl h))
    · by_contra! h
      exact hxA.1 (hback T₂ hF₂ x (hback T₁ hF₁ _ (hE _ (Or.inr h))))
  -- the three motions together, seen in the target
  let V : Set W.complex.Space := V₁ ∩ V₂ ∩ V₃
  have hsub : ∀ {U}, V ⊆ U → Uᶜ ⊆ Vᶜ := fun h => compl_subset_compl.2 h
  let T : SupportedIsotopy W.complex.Space Vᶜ :=
    ((supportedIsotopyMono T₃ (hsub inter_subset_right)).trans
      (supportedIsotopyMono T₂ (hsub fun _ h => h.1.2))).trans
      (supportedIsotopyMono T₁ (hsub fun _ h => h.1.1))
  have hT : ∀ t x, T.slice t x = T₁.slice t (T₂.slice t (T₃.slice t x)) := fun t x => by
    rw [SupportedIsotopy.trans_slice, SupportedIsotopy.trans_slice]
    rfl
  have hV : IsOpen V := (hV₁.inter hV₂).inter hV₃
  obtain ⟨Φ, hΦ⟩ := SupportedIsotopy.exists_extension g.isOpenEmbedding
    hV.isClosed_compl.isCompact T
  refine ⟨g '' V, supportedIsotopyMono Φ (image_compl_eq g.bijective).subset, g.isOpenMap _ hV,
    image_mono fun x hx => ⟨⟨hF₁ hx, hF₂ hx⟩, hF₃ (Or.inl hx)⟩, fun t y => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := g.surjective y
    change W'.complex.labelAt (Φ.slice t (g x)) = _
    rw [hΦ, hg, hg, hT, hl T₁ hs₁, hl T₂ hs₂, hl₃]
  · have h : (fun x => (supportedIsotopyMono Φ (image_compl_eq g.bijective).subset).slice 1 (g x)) =
        fun x => g (T₁.slice 1 (T₂.slice 1 (T₃.slice 1 x))) := funext fun x => by
      rw [← hT, ← hΦ]
      rfl
    rw [h]
    exact h₃

end DefectBordism

end DefectTQFT

end
