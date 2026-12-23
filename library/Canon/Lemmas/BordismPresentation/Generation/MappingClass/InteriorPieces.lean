/-
Maps of one surface into another which are local diffeomorphisms inside.
-/
import Canon.Lemmas.Bordism.GluingOrientation
import Canon.Lemmas.Bordism.Oriented.TwoClassAssoc
import Canon.Lemmas.Surface.CrossOnce
import Canon.Surface.Curve

/-!
# Pieces of a surface

A piece is a continuous injection of one bordism into another which is a local diffeomorphism at
every interior point; the two maps into a gluing and isomorphisms are pieces, and pieces compose.
Simple closed curves and transversal crossings inside a piece are carried to such.

## Main definitions

* `BordismPresentation.Generation.IsInteriorPiece f`: the map `f` is a piece.

## Main results

* `BordismPresentation.Generation.isInteriorPiece_glueL`, `isInteriorPiece_glueR`: the pieces of
  a gluing.
* `BordismPresentation.Generation.IsInteriorPiece.comp`: pieces compose.
* `BordismPresentation.Generation.IsInteriorPiece.crossOnce`: crossings are carried.
-/

open Set Topology
open scoped Manifold ContDiff
open Manifold (halfLineMk halfLineCoord)

noncomputable section

namespace BordismPresentation.Generation

open BordismB

variable {m : ℕ} {M N P M' N' M'' N'' : ClosedOrientedManifold m}

/-- A point of a bordism is interior exactly when it is on neither end. -/
theorem isInteriorPoint_iff_notMem (S : BordismB M N) (w : S.carrier) :
    (𝓡∂ (m + 1)).IsInteriorPoint w ↔
      (∀ y, w ≠ S.inCollar (halfLineMk 0, y)) ∧ ∀ y, w ≠ S.outCollar (halfLineMk 0, y) := by
  have key : ∀ {K : ClosedOrientedManifold m} (c : EuclideanHalfSpace 1 × K.carrier → S.carrier),
      w ∈ c '' {p | p.1.1 0 = 0} ↔ ∃ y, w = c (halfLineMk 0, y) := fun c => by
    constructor
    · rintro ⟨⟨t, y⟩, ht, rfl⟩
      refine ⟨y, ?_⟩
      rw [← Manifold.halfLineMk_coord t]
      exact congrArg (fun s => c (halfLineMk s, y)) ht
    · rintro ⟨y, rfl⟩
      exact ⟨_, Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  rw [(𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint,
    show (𝓡∂ (m + 1)).IsBoundaryPoint w ↔ w ∈ (𝓡∂ (m + 1)).boundary S.carrier from Iff.rfl,
    S.boundary_eq, mem_union, key, key, not_or, not_exists, not_exists]

/-- A piece: a continuous injection which is a local diffeomorphism at interior points. -/
structure IsInteriorPiece (S : BordismB M N) (T : BordismB M' N') (f : S.carrier → T.carrier) :
    Prop where
  /-- It is continuous. -/
  continuous : Continuous f
  /-- It is injective. -/
  injective : Function.Injective f
  /-- It is a local diffeomorphism at interior points. -/
  isLocalDiffeomorphAt : ∀ w, (𝓡∂ (m + 1)).IsInteriorPoint w →
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ f w

/-- The first piece of a gluing is a piece. -/
theorem isInteriorPiece_glueL (S : BordismB M N) (S' : BordismB N P) :
    IsInteriorPiece S (glue S S') (glueL S S') where
  continuous := (isGluing_glueL_glueR S S').continuous_left
  injective := (isGluing_glueL_glueR S S').injective_left
  isLocalDiffeomorphAt w hw := (isGluing_glueL_glueR S S').isLocalDiffeomorphAt_left w
    fun ⟨⟨t, y⟩, ht, e⟩ => ((isInteriorPoint_iff_notMem S w).1 hw).2 y (by
      rw [← e, ← Manifold.halfLineMk_coord t]
      exact congrArg (fun s => S.outCollar (halfLineMk s, y)) ht)

/-- The second piece of a gluing is a piece. -/
theorem isInteriorPiece_glueR (S : BordismB M N) (S' : BordismB N P) :
    IsInteriorPiece S' (glue S S') (glueR S S') where
  continuous := (isGluing_glueL_glueR S S').continuous_right
  injective := (isGluing_glueL_glueR S S').injective_right
  isLocalDiffeomorphAt w hw := (isGluing_glueL_glueR S S').isLocalDiffeomorphAt_right w
    fun ⟨⟨t, y⟩, ht, e⟩ => ((isInteriorPoint_iff_notMem S' w).1 hw).1 y (by
      rw [← e, ← Manifold.halfLineMk_coord t]
      exact congrArg (fun s => S'.inCollar (halfLineMk s, y)) ht)

/-- An isomorphism is a piece. -/
theorem isInteriorPiece_collarDiffeo {S T : BordismB M N} (p : CollarDiffeo S T) :
    IsInteriorPiece S T p :=
  ⟨p.toDiffeomorph.continuous, p.toDiffeomorph.injective,
    fun w _ => p.toDiffeomorph.isLocalDiffeomorph w⟩

/-- A point which the second piece sends inside is on no outgoing end. -/
theorem notMem_outEnd_of_glueR (S : BordismB M N) (S' : BordismB N P) {w : S'.carrier}
    (h : (𝓡∂ (m + 1)).IsInteriorPoint (glueR S S' w)) (y : P.carrier) :
    w ≠ S'.outCollar (halfLineMk 0, y) := by
  obtain ⟨ε, hε, hc⟩ := (isGluing_glueL_glueR S S').exists_outCollar
  rintro rfl
  rw [hc _ ((Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε)] at h
  exact ((isInteriorPoint_iff_notMem _ _).1 h).2 y rfl

namespace IsInteriorPiece

variable {S : BordismB M N} {T : BordismB M' N'} {U : BordismB M'' N''}
  {f : S.carrier → T.carrier}

/-- A piece sends interior points inside. -/
theorem isInteriorPoint (hf : IsInteriorPiece S T f) {w : S.carrier}
    (hw : (𝓡∂ (m + 1)).IsInteriorPoint w) : (𝓡∂ (m + 1)).IsInteriorPoint (f w) :=
  ((hf.isLocalDiffeomorphAt w hw).isInteriorPoint_iff (by simp)).1 hw

/-- Pieces compose. -/
theorem comp {g : T.carrier → U.carrier} (hg : IsInteriorPiece T U g)
    (hf : IsInteriorPiece S T f) : IsInteriorPiece S U (g ∘ f) :=
  ⟨hg.continuous.comp hf.continuous, hg.injective.comp hf.injective, fun w hw =>
    (hf.isLocalDiffeomorphAt w hw).comp (K := 𝓡∂ (m + 1)) (P := U.carrier)
      (hg.isLocalDiffeomorphAt _ (hf.isInteriorPoint hw))⟩

/-- A piece carries simple closed curves to simple closed curves. -/
theorem isSimpleClosedCurve (hf : IsInteriorPiece S T f) {C : Set S.carrier}
    (hC : Surface.IsSimpleClosedCurve C) : Surface.IsSimpleClosedCurve (f '' C) := by
  obtain ⟨γ, hγ, rfl⟩ := hC
  exact ⟨f ∘ γ, ((hf.continuous.comp hγ.continuous).isClosedEmbedding
    (hf.injective.comp hγ.injective)).isEmbedding, range_comp f γ⟩

/-- A crossing inside a piece is a crossing of any sets which are these curves in the piece and
meet nowhere else. -/
theorem crossOnce (hf : IsInteriorPiece S T f) {a b : Set S.carrier} {a' b' : Set T.carrier}
    (h : Surface.CrossOnce a b) (hint : ∀ w ∈ a ∩ b, (𝓡∂ (m + 1)).IsInteriorPoint w)
    (ha : f ⁻¹' a' = a) (hb : f ⁻¹' b' = b) (hab : a' ∩ b' ⊆ range f) :
    Surface.CrossOnce a' b' := by
  obtain ⟨φ, hφ, hx, hφa, hφb, hsub⟩ :=
    h.exists_chart_subset ((𝓡∂ (m + 1)).isOpen_interior (n := ∞) (by simp)) hint
  refine ⟨f ∘ φ, IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hf.continuous.comp hφ.continuous) (hf.injective.comp hφ.injective) fun V hV => ?_,
    subset_antisymm ?_ ?_, ?_, ?_⟩
  · rw [image_comp, isOpen_iff_mem_nhds]
    rintro _ ⟨w, hw, rfl⟩
    have hwi : (𝓡∂ (m + 1)).IsInteriorPoint w := by
      obtain ⟨p, -, rfl⟩ := hw
      exact hsub ⟨p, rfl⟩
    exact Manifold.image_mem_nhds_of_isLocalDiffeomorphAt (hf.isLocalDiffeomorphAt w hwi)
      ((hφ.isOpenMap V hV).mem_nhds hw)
  · intro z hz
    obtain ⟨w, rfl⟩ := hab hz
    have hw : w ∈ a ∩ b := by rw [← ha, ← hb]; exact hz
    rw [hx] at hw
    exact congrArg f hw
  · rintro _ rfl
    have hw : φ (0, 0) ∈ a ∩ b := hx ▸ mem_singleton _
    rw [← ha, ← hb] at hw
    exact hw
  · rw [preimage_comp, ha, hφa]
  · rw [preimage_comp, hb, hφb]

end IsInteriorPiece

end BordismPresentation.Generation
