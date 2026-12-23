/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.FillingPaste
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.GluingBoundary
import Canon.Lemmas.HQFT.StateSum.Existence.Gluing

/-!
# Glued fillings and pasted systems

Fillings of two X-cobordisms with corresponding middle marks glue to a filling whose system is
their pasted system, with the pasted degrees.

## Main results

* `DefectTQFT.SurgeryHQFT.exists_filling_paste_of_gluing`: the glued filling.
-/

open CategoryTheory MonoidalCategory TensorCat AlgebraicTopology HQFT HQFT.StateSum DGGPR
open Set Function
open scoped Manifold ContDiff

universe w' v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {W₀ W₁ W : XCobordism.{0} X x 2}
  {f : W₀.xBase₁.XHomeomorph W₁.xBase₀} (D : XCobordism.Gluing W₀ W₁ W f)

include D

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)
  {a : Mark x W₀.xBase₀} {b : Mark x W₀.xBase₁} {c : Mark x W₁.xBase₀} {d : Mark x W₁.xBase₁}
  {a' : Mark x W.xBase₀} {d' : Mark x W.xBase₁}

/-- **Glued fillings paste.**  Fillings with the same order of the middle vertices and no further
common simplex there glue to a filling with the pasted system and the pasted degrees. -/
theorem exists_filling_paste_of_gluing (i : Mark.Iso f b c) (i₀ : Mark.Iso D.base₀ a a')
    (i₁ : Mark.Iso D.base₁ d d') (F₀ : Filling W₀ a b) (F₁ : Filling W₁ c d)
    (hord : ∀ u v, F₀.ι₁ u < F₀.ι₁ v ↔ F₁.ι₀ (i.e u) < F₁.ι₀ (i.e v))
    (hinter : ∀ s : Finset (Fin b.T.numVertices), s.image F₀.ι₁ ∈ F₀.T.faces →
      (s.image i.e).image F₁.ι₀ ∈ F₁.T.faces → s ∈ b.T.faces) :
    ∃ (F : Filling W a' d')
      (h : TetraSystem.CanPaste (fillingSystem F₀) (fillingSystem F₁)
        ⟨D.j₀, D.isClosedEmbedding₀.continuous⟩ ⟨D.j₁, D.isClosedEmbedding₁.continuous⟩
        ((𝓡∂ 3).boundary W.W))
      (hL : (fillingLabelling φ F₀).AgreeAcross (fillingLabelling φ F₁) D.j₀ D.j₁)
      (σ : Fin h.paste.card ≃ Fin (fillingSystem F).card),
      TetraSystem.IsReindex h.paste (fillingSystem F) σ ∧ (∀ t, (fillingLabelling φ F).deg (σ t) =
        ((fillingLabelling φ F₀).paste h (fillingLabelling φ F₁) hL).deg t) ∧
      ∃ (g₀ : Fin F₀.T.numVertices → Fin F.T.numVertices)
        (g₁ : Fin F₁.T.numVertices → Fin F.T.numVertices),
        TriangulationB.IsAmalgam F.T D.j₀ D.j₁ F₀.ι₁ (F₁.ι₀ ∘ i.e) g₀ g₁ ∧
          (∀ u v, {u, v} ∈ F₀.T.faces → F.deg φ (g₀ u) (g₀ v) = F₀.deg φ u v) ∧
          ∀ u v, {u, v} ∈ F₁.T.faces → F.deg φ (g₁ u) (g₁ v) = F₁.deg φ u v := by
  obtain ⟨F, g₀, g₁, hA, hι₀, hι₁, -⟩ := exists_filling_amalgam.{0, 0, 0, 0, 0, v'}
    (D.contMDiff₀.of_le (by simp))
    (D.contMDiff₁.of_le (by simp)) D.isClosedEmbedding₀.injective D.isClosedEmbedding₁.injective
    D.isPreserving₀ D.isPreserving₁
    (fun y => (Set.mem_union _ _ _).1 (D.range_union.symm ▸ Set.mem_univ y))
    D.range_inter.subset D.glue D.base₀ D.incl₀_comp D.base₁ D.incl₁_comp
    (fun w => (Path.refl (W₀.charMap w)).cast (D.charMap₀ w) rfl)
    (fun w => (Path.refl (W₁.charMap w)).cast (D.charMap₁ w) rfl)
    (fun p q l => refl_cast_intertwines D.charMap₀ _ l)
    (fun p q l => refl_cast_intertwines D.charMap₁ _ l)
    (fun m => ⟨(D.charMap₀ _).symm, refl_cast_trivial (D.charMap₀ _)⟩)
    (fun m => ⟨(D.charMap₁ _).symm, refl_cast_trivial (D.charMap₁ _)⟩)
    (fun m => ⟨congrArg W.charMap (D.glue m), (D.charMap₀ _).symm.trans
      ((congrArg W.charMap (D.glue m)).trans (D.charMap₁ _)), refl_cast_homotopic _ _ _ _⟩)
    i i₀ i₁ F₀ F₁ hord hinter
  -- the paths of the pieces
  have hv₀ : ∀ u, W.charMap (F.T.vertex (g₀ u)) = W₀.charMap (F₀.T.vertex u) := fun u =>
    (congrArg W.charMap (vertex_eq_apply (f := ⟨D.j₀, D.isClosedEmbedding₀.continuous⟩)
      hA.apply₀ hA.strictMono₀.injective u)).trans (D.charMap₀ _)
  have hv₁ : ∀ u, W.charMap (F.T.vertex (g₁ u)) = W₁.charMap (F₁.T.vertex u) := fun u =>
    (congrArg W.charMap (vertex_eq_apply (f := ⟨D.j₁, D.isClosedEmbedding₁.continuous⟩)
      hA.apply₁ hA.strictMono₁.injective u)).trans (D.charMap₁ _)
  have hmid : ∀ w, ∃ h : W₀.charMap (F₀.T.vertex (F₀.ι₁ w)) =
      W₁.charMap (F₁.T.vertex (F₁.ι₀ (i.e w))),
      ((F₁.path (F₁.ι₀ (i.e w))).cast h rfl).Homotopic (F₀.path (F₀.ι₁ w)) := fun w => by
    obtain ⟨l₁, p₁⟩ := F₀.path₁ w
    obtain ⟨l₂, p₂⟩ := i.path w
    obtain ⟨l₃, p₃⟩ := F₁.path₀ (i.e w)
    exact ⟨_, homotopic_cast_trans (homotopic_cast_trans p₃ p₂) (homotopic_cast_symm p₁)⟩
  have key : ∀ v, ∃ p : Path (W.charMap (F.T.vertex v)) x,
      (∀ u, g₀ u = v → ∃ h : W₀.charMap (F₀.T.vertex u) = W.charMap (F.T.vertex v),
        (p.cast h rfl).Homotopic (F₀.path u)) ∧
      ∀ u, g₁ u = v → ∃ h : W₁.charMap (F₁.T.vertex u) = W.charMap (F.T.vertex v),
        (p.cast h rfl).Homotopic (F₁.path u) := by
    intro v
    by_cases hv : ∃ u, g₀ u = v
    · obtain ⟨u, rfl⟩ := hv
      have hp : (((F₀.path u).cast (hv₀ u) rfl).cast (hv₀ u).symm rfl).Homotopic (F₀.path u) :=
        .refl _
      refine ⟨(F₀.path u).cast (hv₀ u) rfl, fun u' hu' => ?_, fun u' hu' => ?_⟩
      · obtain rfl := hA.strictMono₀.injective hu'
        exact ⟨(hv₀ u').symm, hp⟩
      · obtain ⟨w, rfl, rfl⟩ := hA.inter u u' hu'.symm
        obtain ⟨h, hq⟩ := hmid w
        exact ⟨_, homotopic_cast_trans hp (homotopic_cast_symm hq)⟩
    · obtain ⟨u, rfl⟩ := ((hA.cover v).resolve_left hv : v ∈ Set.range g₁)
      refine ⟨(F₁.path u).cast (hv₁ u) rfl, fun u' hu' => absurd ⟨u', hu'⟩ hv,
        fun u' hu' => ?_⟩
      obtain rfl := hA.strictMono₁.injective hu'
      exact ⟨(hv₁ u').symm, .refl _⟩
  choose P hP₀ hP₁ using key
  let Z : Filling W a' d' :=
    { F with
      path := P
      path₀ := fun v => by
        obtain ⟨v, rfl⟩ := i₀.e.surjective v
        obtain ⟨h₁, l₁⟩ := hP₀ (F.ι₀ (i₀.e v)) _ (hι₀ v).symm
        obtain ⟨h₂, l₂⟩ := F₀.path₀ v
        obtain ⟨h₃, l₃⟩ := i₀.path v
        exact ⟨_, homotopic_cast_trans (homotopic_cast_trans l₁ l₂) (homotopic_cast_symm l₃)⟩
      path₁ := fun v => by
        obtain ⟨v, rfl⟩ := i₁.e.surjective v
        obtain ⟨h₁, l₁⟩ := hP₁ (F.ι₁ (i₁.e v)) _ (hι₁ v).symm
        obtain ⟨h₂, l₂⟩ := F₁.path₁ v
        obtain ⟨h₃, l₃⟩ := i₁.path v
        exact ⟨_, homotopic_cast_trans (homotopic_cast_trans l₁ l₂) (homotopic_cast_symm l₃)⟩ }
  have hd₀ : ∀ u v, {u, v} ∈ F₀.T.faces → Z.deg φ (g₀ u) (g₀ v) = F₀.deg φ u v := fun u v h =>
    edgeDegree_map φ (f := ⟨D.j₀, D.isClosedEmbedding₀.continuous⟩)
      hA.strictMono₀.injective hA.mem₀ hA.apply₀ W.charMap W₀.charMap
      (fun m => (D.charMap₀ m).symm) F₀.path P (fun w => hP₀ _ w rfl) h
  have hd₁ : ∀ u v, {u, v} ∈ F₁.T.faces → Z.deg φ (g₁ u) (g₁ v) = F₁.deg φ u v := fun u v h =>
    edgeDegree_map φ (f := ⟨D.j₁, D.isClosedEmbedding₁.continuous⟩)
      hA.strictMono₁.injective hA.mem₁ hA.apply₁ W.charMap W₁.charMap
      (fun m => (D.charMap₁ m).symm) F₁.path P (fun w => hP₁ _ w rfl) h
  obtain ⟨h, hL, σ, hσ, hdeg⟩ := exists_paste_fillingSystem φ (F := Z)
    ⟨D.j₀, D.isClosedEmbedding₀.continuous⟩ ⟨D.j₁, D.isClosedEmbedding₁.continuous⟩ hA
    D.isClosedEmbedding₀.injective D.isClosedEmbedding₁.injective
    (fun p q e => gluing_meet D e) (fun p => gluing_mem₀ D) (fun q => gluing_mem₁ D)
    (fun s s' hs => F₀.isOfClass.sign_eq_of_injective F.isOfClass F₀.isFundamentalCycle
      F.isFundamentalCycle (D.contMDiff₀.of_le (by simp)) D.isClosedEmbedding₀.injective
      (fun y _ => (W₀.orientation.preservesAt_toOrientation_iff W.orientation y).2
        (D.isPreserving₀ y))
      (TriangulationB.toSingular_eq_comp hA.strictMono₀ hA.apply₀ s s' hs))
    (fun s s' hs => F₁.isOfClass.sign_eq_of_injective F.isOfClass F₁.isFundamentalCycle
      F.isFundamentalCycle (D.contMDiff₁.of_le (by simp)) D.isClosedEmbedding₁.injective
      (fun y _ => (W₁.orientation.preservesAt_toOrientation_iff W.orientation y).2
        (D.isPreserving₁ y))
      (TriangulationB.toSingular_eq_comp hA.strictMono₁ hA.apply₁ s s' hs))
    hd₀ hd₁
  exact ⟨Z, h, hL, σ, hσ, hdeg, g₀, g₁, hA, hd₀, hd₁⟩

end DefectTQFT.SurgeryHQFT

end
