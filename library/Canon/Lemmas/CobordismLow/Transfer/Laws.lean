import Canon.Lemmas.CobordismLow.Transfer.Relabelling

/-!
# Identity and composite transfers

Every 2-bordism is its own transfer along identities, transfers compose along with
the relabellings, and a transfer depends on the relabellings only through their maps on the two
bordisms.

## Main results

* `CobordismLow.FramedTwoBordism.IsTransfer.refl`, `trans`, `congr`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

open FramedSurface

namespace FramedSurface.PlaneMap

variable {S T U : FramedSurface}

/-- The identity isomorphism over the plane. -/
protected def refl (S : FramedSurface) : PlaneMap S S where
  pos q := q.2.2
  posInv q := q.2.2
  isFramedMap := isFramedMap_id S
  isFramedMap_inv := isFramedMap_id S
  left_inv _ _ := rfl
  right_inv _ _ := rfl

/-- The composite of two isomorphisms over the plane. -/
protected def trans (P : PlaneMap S T) (Q : PlaneMap T U) : PlaneMap S U where
  pos q := Q.pos (q.1, (q.2.1, P.pos q))
  posInv q := P.posInv (q.1, (q.2.1, Q.posInv q))
  isFramedMap := Q.isFramedMap.comp P.isFramedMap
  isFramedMap_inv := P.isFramedMap_inv.comp Q.isFramedMap_inv
  left_inv := P.left_inv.comp Q.left_inv P.isFramedMap.mapsTo
  right_inv := Q.right_inv.comp P.right_inv Q.isFramedMap_inv.mapsTo

end FramedSurface.PlaneMap

namespace FramedTwoBordism

open FramedBordism

variable {X X' X'' Y Y' Y'' : FramedPoints} {e g : X.Bijection X'} {e' g' : Y.Bijection Y'}
  {f : X'.Bijection X''} {f' : Y'.Bijection Y''} {M N : FramedBordism X Y}
  {M' N' : FramedBordism X' Y'} {M'' N'' : FramedBordism X'' Y''}
  {r : Relabelling e e' M M'} {r' : Relabelling e e' N N'}
  {S : FramedTwoBordism M N} {T : FramedTwoBordism M' N'} {U : FramedTwoBordism M'' N''}

/-- Near the four sides the points of a 2-bordism are those of its boundary. -/
theorem exists_mem_ends (S : FramedTwoBordism M N) : ∃ R, ∃ δ > 0,
    ∀ q ∈ S.toSurface.carrier, (q.2.1 < δ → q.2.2 ∈ X.carrier) ∧
      (R < q.2.1 → q.2.2 ∈ Y.carrier) ∧ (q.1 < -R → q ∈ M.toSurface.carrier) ∧
        (R < q.1 → q ∈ N.toSurface.carrier) := by
  obtain ⟨a, ha⟩ := S.exists_bottom
  obtain ⟨b, hb⟩ := S.exists_top
  obtain ⟨δ, hδ, hl⟩ := S.exists_left
  obtain ⟨R, hR⟩ := S.exists_right
  refine ⟨max R (max (-a) b), δ, hδ, fun q hq ↦ ⟨fun h ↦ (hl q h).1.1 hq,
    fun h ↦ (hR q ((le_max_left _ _).trans_lt h)).1.1 hq, fun h ↦ (ha q ?_).1.1 hq,
    fun h ↦ (hb q (((le_max_right _ _).trans (le_max_right _ _)).trans_lt h)).1.1 hq⟩⟩
  change q.1 < a
  linarith [le_max_left (-a) b, le_max_right R (max (-a) b)]

/-- A 2-bordism is its own transfer along the identities. -/
theorem IsTransfer.refl (S : FramedTwoBordism M N) :
    IsTransfer (Relabelling.refl M) (Relabelling.refl N) S S :=
  ⟨PlaneMap.refl _, 0, 1, one_pos, fun _ _ ↦
    ⟨fun _ ↦ (FramedPoints.Bijection.toFun_refl _).symm,
      fun _ ↦ (FramedPoints.Bijection.toFun_refl _).symm, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩

/-- Transfers compose along the composite relabellings. -/
theorem IsTransfer.trans {s : Relabelling f f' M' M''} {s' : Relabelling f f' N' N''}
    (h : IsTransfer r r' S T) (h' : IsTransfer s s' T U) :
    IsTransfer (r.trans s) (r'.trans s') S U := by
  obtain ⟨P, R, δ, hδ, hP⟩ := h
  obtain ⟨Q, R₂, δ₂, hδ₂, hQ⟩ := h'
  obtain ⟨R₃, δ₃, hδ₃, hS⟩ := S.exists_mem_ends
  refine ⟨P.trans Q, max R (max R₂ R₃), min δ (min δ₂ δ₃), lt_min hδ (lt_min hδ₂ hδ₃),
    fun q hq ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hP q hq
  obtain ⟨m₁, m₂, -⟩ := hS q hq
  obtain ⟨k₁, k₂, k₃, k₄⟩ := hQ _ (P.isFramedMap.mapsTo hq)
  have i₁ : R ≤ max R (max R₂ R₃) := le_max_left _ _
  have i₂ : R₂ ≤ max R (max R₂ R₃) := (le_max_left _ _).trans (le_max_right _ _)
  have i₃ : R₃ ≤ max R (max R₂ R₃) := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · simp only [lt_min_iff] at h
    refine (k₁ h.2.1).trans ?_
    change f.toFun (P.pos q) = _
    rw [FramedPoints.Bijection.toFun_trans _ _ (m₁ h.2.2), h₁ h.1]
  · refine (k₂ (show R₂ < q.2.1 by linarith)).trans ?_
    change f'.toFun (P.pos q) = _
    rw [FramedPoints.Bijection.toFun_trans _ _ (m₂ (by linarith)), h₂ (by linarith)]
  · refine (k₃ (show q.1 < -R₂ by linarith)).trans ?_
    change s.pos (q.2.1, P.pos q) = _
    rw [h₃ (by linarith)]
    rfl
  · refine (k₄ (show R₂ < q.1 by linarith)).trans ?_
    change s'.pos (q.2.1, P.pos q) = _
    rw [h₄ (by linarith)]
    rfl

/-- A transfer depends only on the maps of the two relabellings on the bordisms. -/
theorem IsTransfer.congr {s : Relabelling g g' M M'} {s' : Relabelling g g' N N'}
    (h : IsTransfer r r' S T) (hr : EqOn r.toFun s.toFun M.toSurface.carrier)
    (hr' : EqOn r'.toFun s'.toFun N.toSurface.carrier) : IsTransfer s s' S T := by
  obtain ⟨rfl, rfl⟩ := Relabelling.eq_of_eqOn hr
  obtain ⟨P, R, δ, hδ, hP⟩ := h
  obtain ⟨R', δ', -, hS⟩ := S.exists_mem_ends
  refine ⟨P, max R R', δ, hδ, fun q hq ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hP q hq
  obtain ⟨-, -, m₃, m₄⟩ := hS q hq
  have i₁ : R ≤ max R R' := le_max_left _ _
  have i₂ : R' ≤ max R R' := le_max_right _ _
  exact ⟨h₁, fun h ↦ h₂ (by linarith),
    fun h ↦ (h₃ (by linarith)).trans (congrArg (·.2.2) (hr (m₃ (by linarith)))),
    fun h ↦ (h₄ (by linarith)).trans (congrArg (·.2.2) (hr' (m₄ (by linarith))))⟩

end FramedTwoBordism

end CobordismLow
