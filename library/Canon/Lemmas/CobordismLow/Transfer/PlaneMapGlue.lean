import Canon.Lemmas.CobordismLow.Transfer.Conjugate
import Canon.CobordismLow.Framed.Relabelling

/-!
# Moving and gluing isomorphisms over the plane

An isomorphism over the plane moves with a translation of the plane. Isomorphisms between
surfaces that cover two others over two open parts of the plane glue to one between the latter as
soon as they give the same positions over the overlap.

## Main results

* `CobordismLow.FramedSurface.PlaneMap.translate`: the moved isomorphism.
* `CobordismLow.FramedSurface.PlaneMap.exists_glue`: the glued isomorphism.
-/

open Set Topology Filter

noncomputable section

namespace CobordismLow.FramedSurface

variable {S T S₁ T₁ S₂ T₂ : FramedSurface}

/-- Maps over the plane with the same position at a point have the same value there. -/
theorem overPlane_congr {P P' : SurfaceSpace → Ambient} {q : SurfaceSpace} (h : P q = P' q) :
    overPlane P q = overPlane P' q := by
  simp [overPlane, h]

namespace PlaneMap

/-- An isomorphism over the plane between the translated surfaces. -/
def translate (P : PlaneMap S T) (a b : ℝ) : PlaneMap (S.translate a b) (T.translate a b) where
  pos q := P.pos (q - (a, (b, 0)))
  posInv q := P.posInv (q - (a, (b, 0)))
  isFramedMap := (P.isFramedMap.translate a b).congr fun q _ ↦ by
    simp [overPlane]
  isFramedMap_inv := (P.isFramedMap_inv.translate a b).congr fun q _ ↦ by
    simp [overPlane]
  left_inv q hq := by
    have h := P.left_inv (x := q - (a, (b, 0))) hq
    simp only [overPlane, Prod.ext_iff] at h ⊢
    refine ⟨trivial, trivial, ?_⟩
    have e : ((q.1, (q.2.1, P.pos (q - (a, (b, 0))))) : SurfaceSpace) - (a, (b, 0)) =
        ((q - (a, (b, 0))).1, ((q - (a, (b, 0))).2.1, P.pos (q - (a, (b, 0))))) := by
      simp
    rw [e, h.2.2]
    simp
  right_inv q hq := by
    have h := P.right_inv (x := q - (a, (b, 0))) hq
    simp only [overPlane, Prod.ext_iff] at h ⊢
    refine ⟨trivial, trivial, ?_⟩
    have e : ((q.1, (q.2.1, P.posInv (q - (a, (b, 0))))) : SurfaceSpace) - (a, (b, 0)) =
        ((q - (a, (b, 0))).1, ((q - (a, (b, 0))).2.1, P.posInv (q - (a, (b, 0))))) := by
      simp
    rw [e, h.2.2]
    simp

/-- The positions of a moved isomorphism. -/
theorem pos_translate (P : PlaneMap S T) (a b : ℝ) (q : SurfaceSpace) :
    (P.translate a b).pos q = P.pos (q - (a, (b, 0))) :=
  rfl

open scoped Classical in
/-- Isomorphisms over two open parts of the plane, equal over the overlap, glue. -/
theorem exists_glue {W₁ W₂ : Set (ℝ × ℝ)} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (hcov : ∀ x, x ∈ W₁ ∨ x ∈ W₂) (hS₁ : AgreeOn (heightTime ⁻¹' W₁) S S₁)
    (hS₂ : AgreeOn (heightTime ⁻¹' W₂) S S₂) (hT₁ : AgreeOn (heightTime ⁻¹' W₁) T T₁)
    (hT₂ : AgreeOn (heightTime ⁻¹' W₂) T T₂) (P₁ : PlaneMap S₁ T₁) (P₂ : PlaneMap S₂ T₂)
    (he : ∀ q ∈ S.carrier, heightTime q ∈ W₁ → heightTime q ∈ W₂ → P₁.pos q = P₂.pos q) :
    ∃ P : PlaneMap S T, (∀ q ∈ S.carrier, heightTime q ∈ W₁ → P.pos q = P₁.pos q) ∧
      ∀ q ∈ S.carrier, heightTime q ∈ W₂ → P.pos q = P₂.pos q := by
  set pos : SurfaceSpace → Ambient := fun q ↦
    if heightTime q ∈ W₁ then P₁.pos q else P₂.pos q with hpos
  set posInv : SurfaceSpace → Ambient := fun q ↦
    if heightTime q ∈ W₁ then P₁.posInv q else P₂.posInv q with hposInv
  have h₁ : ∀ q, heightTime q ∈ W₁ → overPlane pos q = overPlane P₁.pos q := fun q hq ↦
    overPlane_congr (by simp [hpos, hq])
  have h₂ : ∀ q ∈ S.carrier, heightTime q ∈ W₂ → overPlane pos q = overPlane P₂.pos q := by
    intro q hq hq₂
    refine overPlane_congr ?_
    by_cases hq₁ : heightTime q ∈ W₁
    · simp [hpos, hq₁, he q hq hq₁ hq₂]
    · simp [hpos, hq₁]
  have h₁' : ∀ q, heightTime q ∈ W₁ → overPlane posInv q = overPlane P₁.posInv q := fun q hq ↦
    overPlane_congr (by simp [hposInv, hq])
  have h₂' : ∀ q ∈ T.carrier, heightTime q ∈ W₂ →
      overPlane posInv q = overPlane P₂.posInv q := by
    intro q hq hq₂
    by_cases hq₁ : heightTime q ∈ W₁
    · rw [h₁' q hq₁]
      have hqT := (hT₁ q hq₁).1.1 hq
      set p := overPlane P₁.posInv q with hp
      have hp₁ : p ∈ S₁.carrier := P₁.isFramedMap_inv.mapsTo hqT
      have hpS : p ∈ S.carrier := (hS₁ p hq₁).1.2 hp₁
      have hqp : overPlane P₂.pos p = q := by
        rw [← overPlane_congr (he p hpS hq₁ hq₂)]
        exact P₁.right_inv hqT
      rw [← hqp]
      exact (P₂.left_inv ((hS₂ p hq₂).1.1 hpS)).symm
    · exact overPlane_congr (by simp [hposInv, hq₁])
  have hf : IsFramedMap (overPlane pos) S T := isFramedMap_of_local fun p hp ↦ by
    rcases hcov (heightTime p) with h | h
    · exact ⟨_, _, S₁, T₁, _, hW₁.preimage continuous_heightTime, h, hS₁, h, hT₁,
        fun q hq ↦ h₁ q hq.2, P₁.isFramedMap⟩
    · exact ⟨_, _, S₂, T₂, _, hW₂.preimage continuous_heightTime, h, hS₂, h, hT₂,
        fun q hq ↦ h₂ q hq.1 hq.2, P₂.isFramedMap⟩
  have hg : IsFramedMap (overPlane posInv) T S := isFramedMap_of_local fun p hp ↦ by
    rcases hcov (heightTime p) with h | h
    · exact ⟨_, _, T₁, S₁, _, hW₁.preimage continuous_heightTime, h, hT₁, h, hS₁,
        fun q hq ↦ h₁' q hq.2, P₁.isFramedMap_inv⟩
    · exact ⟨_, _, T₂, S₂, _, hW₂.preimage continuous_heightTime, h, hT₂, h, hS₂,
        fun q hq ↦ h₂' q hq.1 hq.2, P₂.isFramedMap_inv⟩
  refine ⟨⟨pos, posInv, hf, hg, fun q hq ↦ ?_, fun q hq ↦ ?_⟩,
    fun q _ hq ↦ by simp [hpos, hq], fun q hq hq₂ ↦ ?_⟩
  · rcases hcov (heightTime q) with h | h
    · rw [h₁ q h, h₁' (overPlane P₁.pos q) h]
      exact P₁.left_inv ((hS₁ q h).1.1 hq)
    · rw [h₂' _ (hf.mapsTo hq) h, h₂ q hq h]
      exact P₂.left_inv ((hS₂ q h).1.1 hq)
  · rcases hcov (heightTime q) with h | h
    · rw [h₁' q h, h₁ (overPlane P₁.posInv q) h]
      exact P₁.right_inv ((hT₁ q h).1.1 hq)
    · rw [h₂ _ (hg.mapsTo hq) h, h₂' q hq h]
      exact P₂.right_inv ((hT₂ q h).1.1 hq)
  · exact congrArg (fun r : SurfaceSpace ↦ r.2.2) (h₂ q hq hq₂)

end PlaneMap

end CobordismLow.FramedSurface
