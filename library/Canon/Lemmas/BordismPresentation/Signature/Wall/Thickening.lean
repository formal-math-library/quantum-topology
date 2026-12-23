/-
The boundary of a piece gluing, and a thickening of one of its halves.
-/
import Canon.Bordism.SignatureGluing.Piece
import Canon.Lemmas.Bordism.BoundingRestrict
import Canon.Lemmas.BordismPresentation.Signature.Wall.ThickeningRetraction
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Thickened halves of piece gluings

Let bounding manifolds `W` of `P` and `Y` of `P'` be glued along a piece `F` of their boundaries.
The boundary of the result is made of the closures of `P ∖ F` and of `P' ∖ F`, and each half has
arbitrarily thin open thickenings which deform onto it, keeping the other half and the boundary
inside themselves.

## Main results

* `BordismB.IsPieceGluing.symm`: the halves may be exchanged.
* `BordismB.IsPieceGluing.mem_boundary_left_iff`, `mem_boundary_right_iff`: the boundary of the
  glued manifold.
* `BordismB.IsPieceGluing.exists_thickening`: the thickened halves.
-/

open scoped Manifold ContDiff Topology
open Set Function BordismPresentation.Signature

noncomputable section

namespace BordismB.IsPieceGluing

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
  {A : Type} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I 1 A]
  {B : Type} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I 1 B]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
  {oA : Manifold.Orientation I A} {oB : Manifold.Orientation I B}
  {oX : Manifold.Orientation I X} {j₁ : A → X} {j₂ : B → X}

/-- A piece gluing may be read from the second half to the first. -/
theorem symm (h : IsPieceGluing I J c₁ c₂ oA oB oX j₁ j₂) :
    IsPieceGluing I J c₂ c₁ oB oA oX j₂ j₁ := by
  obtain ⟨⟨hc₁, hc₂⟩, ⟨hi₁, hi₂⟩, ⟨hu, he⟩, hl, hr, hb, hcol₁, hcol₂⟩ := h
  have hsw : seamBicollar c₂ c₁ j₂ j₁ =
      fun p : ℝ × F => seamBicollar c₁ c₂ j₁ j₂ (-p.1, p.2) := by
    funext ⟨s, y⟩
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · have h1 : ¬ (-s ≤ 0) := by linarith
      simp [seamBicollar, hs.le, h1]
    · have e : j₁ (c₁ (Manifold.halfLineMk 0, y)) = j₂ (c₂ (Manifold.halfLineMk 0, y)) :=
        (he _ _).2 ⟨y, rfl, rfl⟩
      simpa [seamBicollar] using e.symm
    · have h2 : -s ≤ 0 := by linarith
      simp [seamBicollar, not_le.2 hs, h2]
  refine ⟨⟨hc₂, hc₁⟩, ⟨hi₂, hi₁⟩, ⟨(Set.union_comm _ _).trans hu, fun b a => ?_⟩, hr, hl,
    fun y hy => ?_, hcol₂, hcol₁⟩
  · rw [eq_comm, he a b]
    exact ⟨fun ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩, fun ⟨y, h2, h1⟩ => ⟨y, h1, h2⟩⟩
  · let ρ : (ℝ × F) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod J, 𝓘(ℝ, ℝ).prod J⟯ (ℝ × F) :=
      (ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.prodCongr (Diffeomorph.refl J F ∞)
    have hρ : seamBicollar c₂ c₁ j₂ j₁ = seamBicollar c₁ c₂ j₁ j₂ ∘ ρ := hsw.trans rfl
    rw [hρ]
    refine IsLocalDiffeomorphAt.comp I X (ρ.isLocalDiffeomorph (0, y)) ?_
    rw [show ρ (0, y) = ((0 : ℝ), y) from Prod.ext neg_zero rfl]
    exact hb y hy

/-- An interior point of the piece is an interior point of the glued manifold. -/
theorem isInteriorPoint_seam (h : IsPieceGluing I J c₁ c₂ oA oB oX j₁ j₂) {y : F}
    (hy : y ∉ J.boundary F) : I.IsInteriorPoint (j₁ (c₁ (Manifold.halfLineMk 0, y))) := by
  have hi : (((0 : ℝ), y) : ℝ × F) ∈ (𝓘(ℝ, ℝ).prod J).interior (ℝ × F) := by
    rw [ModelWithCorners.interior_prod]
    exact ⟨BoundarylessManifold.isInteriorPoint,
      (J.isInteriorPoint_or_isBoundaryPoint y).resolve_right hy⟩
  have h1 := ((h.2.2.2.2.2.1 y hy).isInteriorPoint_iff (by simp)).1 hi
  simpa [seamBicollar] using h1

end General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P}
  {P' : Type} [TopologicalSpace P'] [ChartedSpace H P'] [IsManifold I ∞ P']
  {o' : Manifold.Orientation I P'}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
  {Z : Type} [TopologicalSpace Z] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H) Z]
  [IsManifold ((𝓡∂ 1).prod I) ∞ Z] {oZ : Manifold.Orientation ((𝓡∂ 1).prod I) Z}
  {W : Bounding I P o} {Y : Bounding I P' o'} {e : F → P} {e' : F → P'}
  {j : W.carrier → Z} {j' : Y.carrier → Z}

/-- The halves of a piece gluing of bounding manifolds meet in the piece. -/
theorem range_inter_range
    (hj : IsPieceGluing ((𝓡∂ 1).prod I) J (W.collar ∘ Prod.map id e) (Y.collar ∘ Prod.map id e')
      W.orientation Y.orientation oZ j j') :
    range j ∩ range j' = range fun y => j (W.collar (Manifold.halfLineMk 0, e y)) := by
  ext z
  constructor
  · rintro ⟨⟨a, rfl⟩, b, hb⟩
    obtain ⟨y, rfl, -⟩ := (hj.2.2.1.2 a b).1 hb.symm
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨mem_range_self _, _, ((hj.2.2.1.2 _ _).2 ⟨y, rfl, rfl⟩).symm⟩

/-- A point of the first half is a boundary point of the glued manifold exactly when it is a
boundary point of that half outside the piece or at the edge of the piece. -/
theorem mem_boundary_left_iff
    (hj : IsPieceGluing ((𝓡∂ 1).prod I) J (W.collar ∘ Prod.map id e) (Y.collar ∘ Prod.map id e')
      W.orientation Y.orientation oZ j j')
    (hfr : e '' J.boundary F ⊆ frontier (range e)) (a : W.carrier) :
    j a ∈ ((𝓡∂ 1).prod I).boundary Z ↔
      a ∈ W.collar '' ({Manifold.halfLineMk 0} ×ˢ closure (range e)ᶜ) := by
  have houter : ∀ x, x ∉ range e →
      j (W.collar (Manifold.halfLineMk 0, x)) ∈ ((𝓡∂ 1).prod I).boundary Z := by
    intro x hx
    have hna : W.collar (Manifold.halfLineMk 0, x) ∉
        (W.collar ∘ Prod.map id e) '' {p | p.1.1 0 = 0} := by
      rintro ⟨⟨t, y⟩, -, h⟩
      exact hx ⟨y, congrArg Prod.snd (W.injective_collar h)⟩
    refine ((hj.2.2.2.1 _ hna).1.isBoundaryPoint_iff (by simp)).1 ?_
    exact (W.collar_mem_boundary_iff _ _).2 (by simp)
  constructor
  · intro hb
    by_cases ha : a ∈ (W.collar ∘ Prod.map id e) '' {p | p.1.1 0 = 0}
    · obtain ⟨⟨t, y⟩, ht, rfl⟩ := ha
      obtain rfl : t = Manifold.halfLineMk 0 := Manifold.halfLine_ext (ht.trans (by simp))
      refine ⟨(Manifold.halfLineMk 0, e y), ⟨rfl, ?_⟩, rfl⟩
      have hy : y ∈ J.boundary F := by
        by_contra hy
        exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
          (hj.isInteriorPoint_seam hy) hb
      have h := hfr ⟨y, hy, rfl⟩
      rw [frontier_eq_closure_inter_closure] at h
      exact h.2
    · have h : a ∈ ((𝓡∂ 1).prod I).boundary W.carrier :=
        ((hj.2.2.2.1 a ha).1.isBoundaryPoint_iff (by simp)).2 hb
      rw [W.boundary_eq] at h
      obtain ⟨⟨t, x⟩, ht, rfl⟩ := h
      obtain rfl : t = Manifold.halfLineMk 0 := Manifold.halfLine_ext (ht.trans (by simp))
      exact ⟨(_, x), ⟨rfl, subset_closure fun ⟨y, hy⟩ => ha ⟨(_, y), ht, by simp [hy]⟩⟩, rfl⟩
  · rintro ⟨⟨t, x⟩, ⟨rfl, hx⟩, rfl⟩
    have hclosed : IsClosed ((fun x => j (W.collar (Manifold.halfLineMk 0, x))) ⁻¹'
        ((𝓡∂ 1).prod I).boundary Z) :=
      (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).preimage
        (hj.1.1.comp (W.isOpenEmbedding_collar.continuous.comp
          (continuous_const.prodMk continuous_id)))
    exact closure_minimal (fun x hx => houter x hx) hclosed hx

/-- A point of the second half is a boundary point of the glued manifold exactly when it is a
boundary point of that half outside the piece or at the edge of the piece. -/
theorem mem_boundary_right_iff
    (hj : IsPieceGluing ((𝓡∂ 1).prod I) J (W.collar ∘ Prod.map id e) (Y.collar ∘ Prod.map id e')
      W.orientation Y.orientation oZ j j')
    (hfr : e' '' J.boundary F ⊆ frontier (range e')) (b : Y.carrier) :
    j' b ∈ ((𝓡∂ 1).prod I).boundary Z ↔
      b ∈ Y.collar '' ({Manifold.halfLineMk 0} ×ˢ closure (range e')ᶜ) :=
  hj.symm.mem_boundary_left_iff hfr b

/-- The first half of a piece gluing of bounding manifolds has arbitrarily thin open thickenings
which deform onto it, keeping the second half and the boundary inside themselves, as soon as the
piece has an outward retraction in the boundary of the second half. -/
theorem exists_thickening [T2Space Z]
    (hj : IsPieceGluing ((𝓡∂ 1).prod I) J (W.collar ∘ Prod.map id e) (Y.collar ∘ Prod.map id e')
      W.orientation Y.orientation oZ j j')
    (hfr' : e' '' J.boundary F ⊆ frontier (range e'))
    (hN : HasOutwardRetraction (range e')) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Set Z, IsOpen A ∧ range j ⊆ A ∧
      A ⊆ range j ∪ j' '' (Y.collar '' {p | Manifold.halfLineCoord p.1 < ε}) ∧
      ∃ h : C(unitInterval × A, A), (∀ z, h (0, z) = z) ∧ (∀ z, (h (1, z) : Z) ∈ range j) ∧
        (∀ (t : unitInterval) (z : A), (z : Z) ∈ range j → h (t, z) = z) ∧
        (∀ (t : unitInterval) (z : A), (z : Z) ∈ range j' → (h (t, z) : Z) ∈ range j') ∧
        ∀ (t : unitInterval) (z : A), (z : Z) ∈ ((𝓡∂ 1).prod I).boundary Z →
          (h (t, z) : Z) ∈ ((𝓡∂ 1).prod I).boundary Z := by
  obtain ⟨N, hNo, hLN, r, h0, h1, hfix, hcl, -⟩ := hN
  have hmem : ∀ b, j' b ∈ range j ↔
      ∃ y ∈ range e', b = Y.collar (Manifold.halfLineMk 0, y) := by
    intro b
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨y, -, rfl⟩ := (hj.2.2.1.2 a b).1 ha
      exact ⟨_, mem_range_self y, rfl⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨_, (hj.2.2.1.2 _ _).2 ⟨y, rfl, rfl⟩⟩
  obtain ⟨hAo, h, hhfix, hval⟩ := exists_deformation_of_collar (K := range j)
    (hj.1.1.isClosedMap.isClosed_range) (hj.1.2.isClosedEmbedding hj.2.1.2) hj.2.2.1.1
    Y.isOpenEmbedding_collar hmem hNo hLN r hfix hε _ rfl
  refine ⟨_, hAo, subset_union_left, ?_, h, fun z => ?_, fun z => ?_, hhfix, fun t z hz => ?_,
    fun t z hz => ?_⟩
  · rintro z (hz | ⟨p, hp, rfl⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨_, ⟨p, hp.1, rfl⟩, rfl⟩
  all_goals by_cases hzK : (z : Z) ∈ range j
  · exact hhfix _ z hzK
  · obtain ⟨⟨s, x⟩, ⟨hs, hx⟩, hp⟩ := z.2.resolve_left hzK
    refine Subtype.ext ((hval 0 s ⟨x, hx⟩ z hs hp.symm).trans ?_)
    rw [h0, ← hp]
    simp
  · exact (hhfix _ z hzK).symm ▸ hzK
  · obtain ⟨⟨s, x⟩, ⟨hs, hx⟩, hp⟩ := z.2.resolve_left hzK
    rw [hval 1 s ⟨x, hx⟩ z hs hp.symm, hmem]
    exact ⟨_, h1 ⟨x, hx⟩, by simp⟩
  · exact (hhfix t z hzK).symm ▸ hz
  · obtain ⟨⟨s, x⟩, ⟨hs, hx⟩, hp⟩ := z.2.resolve_left hzK
    rw [hval t s ⟨x, hx⟩ z hs hp.symm]
    exact mem_range_self _
  · exact (hhfix t z hzK).symm ▸ hz
  · obtain ⟨⟨s, x⟩, ⟨hs, hx⟩, hp⟩ := z.2.resolve_left hzK
    rw [← hp] at hz
    obtain ⟨⟨s', x'⟩, ⟨rfl, hx'⟩, hs'⟩ := (hj.mem_boundary_right_iff hfr' _).1 hz
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Y.injective_collar hs')
    rw [hval t _ ⟨x', hx⟩ z hs hp.symm, hj.mem_boundary_right_iff hfr']
    exact ⟨_, ⟨by simp, hcl t ⟨x', hx⟩ hx'⟩, rfl⟩

end BordismB.IsPieceGluing
