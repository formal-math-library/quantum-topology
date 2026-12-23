/-
The lower end of a system in the cylinder.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Map
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.FlagTriangulation.Numbering
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.PatternFlags
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.VertexLayerSystem

/-!
# The lower end

The lower end of the cylinder of the flags is the flag complex of the pattern, every flag with
corner, middle and centre in this order.  Layers keep it.  A motion of the surface, run backwards
along the height, moves it to the end of the motion and leaves the upper end alone, so that the
free faces below are the triangles of an ordered triangulation read backwards.

## Main definitions

* `FieldTheoryResults.Orbifold.IsBottom T K face`: the flag complex is the lower end of `T`.
* `FieldTheoryResults.Orbifold.pushCylinder`: a motion run backwards along the height.

## Main results

* `FieldTheoryResults.Orbifold.SurfacePattern.isBottom_flagCylinder`: the lower end of the cylinder of the
  flags.
* `FieldTheoryResults.Orbifold.SurfacePattern.isBottom_vertexLayer`: layers keep the lower end.
* `FieldTheoryResults.Orbifold.IsBottom.range_eq`: the lower faces of a numbered complex.
-/

open Set Function DefectTQFT
open scoped Manifold unitInterval

noncomputable section

namespace FieldTheoryResults.Orbifold

open SurfacePattern (cylinderDiffeomorph_level)

variable {S : BordismB.ClosedOrientedManifold 2} {F : Type}

/-- A flag complex is the lower end of a system in the cylinder: its triangles are different free
faces at height zero, in the order of the colours and with the opposite signs, and the only ones
there. -/
structure IsBottom (T : TetraSystem (BordismB.cylinder S).carrier
    ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier)) (K : FlagComplex S.carrier F)
    (face : F → Fin T.card × Fin 4) : Prop where
  /-- The faces of the flags are different. -/
  injective : Injective face
  /-- They are free. -/
  mate_eq_none : ∀ f, T.mate (face f) = none
  /-- They are the triangles at height zero. -/
  cell_apply : ∀ f q, T.cell (face f).1 (stdSimplex.map (face f).2.succAbove q) =
    cylinderLevel S (⟨0, left_mem_Icc.2 zero_le_one⟩, K.tri f q)
  /-- The dual strand enters by them when the flag is positive. -/
  outgoing_eq : ∀ f, T.outgoing (face f) = !K.positive f
  /-- All free faces at height zero are among them. -/
  exists_of_height : ∀ a, T.mate a = none →
    (∀ q, ((BordismB.cylinderDiffeomorph S
      (T.cell a.1 (stdSimplex.map a.2.succAbove q))).1 : ℝ) = 0) → ∃ f, face f = a

/-- The lower face of the piece over a flag is that flag. -/
theorem map_flagPiece_succAbove (j : Fin 6) (q : stdSimplex ℝ (Fin 3)) :
    stdSimplex.map (pieceLabel (flagPiece j)) (stdSimplex.map (Fin.succAbove 0) q) =
      stdSimplex.map (flagLabel j) q := by
  rw [stdSimplex.map_comp_apply]
  exact congrArg (fun g => stdSimplex.map g q) (funext fun c => by simp [flagLabel])

/-- The lower end faces of the prism are those of the flags. -/
theorem exists_flagPiece : ∀ (j : Fin 10) (l : Fin 4), isEndFace (j, l) = true →
    (j = 0 ∧ l = 3) ∨ ∃ j', flagPiece j' = j ∧ l = 0 := by
  decide

/-- The labels of a flag are below. -/
theorem three_le_flagLabel : ∀ (j : Fin 6) (c : Fin 3), 3 ≤ (flagLabel j c : ℕ) := by
  decide

namespace SurfacePattern

variable (P : SurfacePattern S)

/-- The lower face over a flag. -/
def flagBottomFace (f : Fin P.card × Fin 6) : Fin P.flagCylinder.card × Fin 4 :=
  (finProdFinEquiv (f.1, flagPiece f.2), 0)

/-- **The flags are the lower end of their cylinder.** -/
theorem isBottom_flagCylinder : IsBottom P.flagCylinder P.flagComplex P.flagBottomFace where
  injective f g h := by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (finProdFinEquiv.injective (congrArg Prod.fst h))
    exact Prod.ext h₁ ((show Injective flagPiece by decide) h₂)
  mate_eq_none f := P.mate_flagCylinder_eq_none_iff.2
    ((show ∀ j, isEndFace (flagPiece j, 0) = true by decide) f.2)
  cell_apply f q := by
    show P.flagCell (finProdFinEquiv (f.1, flagPiece f.2)) (stdSimplex.map (Fin.succAbove 0) q) = _
    simp only [flagCell, ContinuousMap.comp_apply, Equiv.symm_apply_apply, ContinuousMap.coe_mk,
      map_flagPiece_succAbove]
    refine congrArg (cylinderLevel S) (Prod.ext (Subtype.ext ?_) rfl)
    show prismHeight (stdSimplex.map (flagLabel f.2) q) = 0
    rw [← map_flagPiece_succAbove, prismHeight_map]
    refine Finset.sum_eq_zero fun b _ => ?_
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨c, rfl⟩
    · rw [show stdSimplex.map (Fin.succAbove 0) q (0 : Fin 4) = 0 from coord_face_self 0 q,
        ite_self]
    · exact if_neg (not_lt.2 (three_le_flagLabel f.2 c))
  outgoing_eq f := by
    show ((P.flagSign (finProdFinEquiv (f.1, flagPiece f.2))) == DualModel.isUpper 0) =
      !(P.positive f.1 == pieceAgrees (flagPiece f.2))
    simp [flagSign, isUpper_eq]
  exists_of_height a ha h0 := by
    obtain ⟨t, l⟩ := a
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective t
    rcases exists_flagPiece j l (P.mate_flagCylinder_eq_none_iff.1 ha) with
      ⟨rfl, rfl⟩ | ⟨j', rfl, rfl⟩
    · have h := h0 stdSimplex.barycenter
      have e := P.isTop_flagCylinder.cell_apply i stdSimplex.barycenter
      simp only [SurfacePattern.flagTopFace] at e
      rw [e, cylinderDiffeomorph_level] at h
      exact absurd h one_ne_zero
    · exact ⟨(i, j'), rfl⟩

variable {x : S.carrier} {T : TetraSystem (BordismB.cylinder S).carrier
    ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier)}
  {face : Fin P.card → Fin T.card × Fin 4} {after : Bool} {K : FlagComplex S.carrier F}
  {low : F → Fin T.card × Fin 4}

/-- An old face as a face round a layer. -/
def layerOldFace (x : S.carrier) (a : Fin T.card × Fin 4) :
    Fin (T.card + Fintype.card (P.CornersAt x)) × Fin 4 :=
  (P.layerIndex x (.inl a.1), a.2)

/-- **Layers keep the lower end.** -/
theorem isBottom_vertexLayer (hT : P.IsTop T face) (hB : IsBottom T K low) :
    IsBottom (P.vertexLayer x after hT) K fun f => P.layerOldFace x (low f) where
  injective f g h := hB.injective (Prod.ext
    (Sum.inl.inj ((P.layerIndex x).injective (congrArg Prod.fst h))) (congrArg (fun a => a.2) h))
  mate_eq_none f := by
    show P.layerMate x face after (P.layerIndex x (.inl (low f).1, (low f).2).1, _) = none
    rw [P.layerMate_index]
    have hn : T.mate ((low f).1, (low f).2) = none := hB.mate_eq_none f
    have hno : ¬∃ c : P.CornersAt x, face c.1.1 = ((low f).1, (low f).2) := by
      rintro ⟨c, hc⟩
      have h := hT.cell_apply c.1.1 stdSimplex.barycenter
      rw [hc, hB.cell_apply] at h
      exact zero_ne_one (congrArg (fun z : Icc (0 : ℝ) 1 × S.carrier => (z.1 : ℝ))
        (bijective_cylinderLevel.injective h))
    simp only [layerMateSum, hn]
    rw [dif_neg hno]
    rfl
  cell_apply f q := by
    show P.layerCell x after _ _ = _
    simp only [layerOldFace, layerCell, Equiv.symm_apply_apply, Sum.elim_inl,
      ContinuousMap.comp_apply, hB.cell_apply]
    refine (BordismB.cylinderDiffeomorph S).injective ?_
    show BordismB.cylinderDiffeomorph S (P.shrink x _) =
      BordismB.cylinderDiffeomorph S (cylinderLevel S _)
    obtain ⟨g₁, g₂⟩ := P.cylinderDiffeomorph_shrink x
      (cylinderLevel S (⟨0, left_mem_Icc.2 zero_le_one⟩, K.tri f q))
    rw [cylinderDiffeomorph_level] at g₁ g₂
    rw [cylinderDiffeomorph_level]
    exact Prod.ext (Subtype.ext (g₁.trans (zero_mul _))) g₂
  outgoing_eq f := by
    show (P.layerSign x after (P.layerIndex x (.inl (low f).1)) == DualModel.isUpper _) = _
    simp only [layerSign, Equiv.symm_apply_apply, Sum.elim_inl]
    exact hB.outgoing_eq f
  exists_of_height a ha h0 := by
    obtain ⟨t, l⟩ := a
    obtain ⟨u, rfl⟩ := (P.layerIndex x).surjective t
    have ha' : P.layerMate x face after (P.layerIndex x (u, l).1, (u, l).2) = none := ha
    rw [P.layerMate_index, Option.map_eq_none_iff] at ha'
    rcases P.layerMateSum_eq_none ha' with ⟨b, hu, hb, -⟩ | ⟨c, hc⟩
    · obtain rfl : u = .inl b := hu
      refine (hB.exists_of_height (b, l) hb fun q => ?_).imp fun f hf => by rw [hf]; rfl
      have h := h0 q
      change ((BordismB.cylinderDiffeomorph S (P.layerCell x after _ _)).1 : ℝ) = 0 at h
      simp only [layerCell, Equiv.symm_apply_apply, Sum.elim_inl, ContinuousMap.comp_apply,
        (P.cylinderDiffeomorph_shrink x _).1] at h
      exact (mul_eq_zero.1 h).resolve_right (lt_of_lt_of_le one_half_pos (P.roof_mem x _).1).ne'
    · simp only [Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      have h := h0 stdSimplex.barycenter
      have e := (P.isTop_vertexLayer hT (x := x) (after := after)).cell_apply c.1.1
        stdSimplex.barycenter
      rw [P.layerTopFace_corner] at e
      rw [e, cylinderDiffeomorph_level] at h
      exact absurd h one_ne_zero

end SurfacePattern

section Push

variable (H : C(I × S.carrier, S.carrier)) (hH : ∀ t, Bijective fun x => H (t, x))

/-- A motion run backwards along the height of the cylinder. -/
def pushCylinder : (BordismB.cylinder S).carrier ≃ₜ (BordismB.cylinder S).carrier :=
  let f : I × S.carrier → I × S.carrier := fun z => (z.1, H (σ z.1, z.2))
  have hf : Bijective f := by
    refine ⟨fun z w h => ?_, fun z => ?_⟩
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      obtain ⟨s, x⟩ := z
      obtain ⟨s', y⟩ := w
      obtain rfl : s = s' := h₁
      exact Prod.ext rfl ((hH _).injective h₂)
    · obtain ⟨x, hx⟩ := (hH (σ z.1)).surjective z.2
      exact ⟨(z.1, x), Prod.ext rfl hx⟩
  ((BordismB.cylinderDiffeomorph S).toHomeomorph.trans
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
      (continuous_fst.prodMk (H.continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))))).trans
    (BordismB.cylinderDiffeomorph S).toHomeomorph.symm

/-- The push at a given height. -/
theorem pushCylinder_level (s : I) (x : S.carrier) :
    pushCylinder H hH (cylinderLevel S (s, x)) = cylinderLevel S (s, H (σ s, x)) := by
  show (BordismB.cylinderDiffeomorph S).toHomeomorph.symm _ = _
  refine congrArg (cylinderLevel S) ?_
  show (fun z : I × S.carrier => (z.1, H (σ z.1, z.2)))
      (BordismB.cylinderDiffeomorph S (cylinderLevel S (s, x))) = _
  rw [cylinderDiffeomorph_level]

/-- The push keeps the boundary. -/
theorem pushCylinder_image_boundary :
    pushCylinder H hH '' (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier =
      (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier := by
  ext z
  obtain ⟨w, rfl⟩ := (pushCylinder H hH).surjective z
  obtain ⟨⟨s, x⟩, rfl⟩ := bijective_cylinderLevel.surjective w
  rw [(pushCylinder H hH).injective.mem_set_image, pushCylinder_level,
    cylinderLevel_mem_boundary_iff, cylinderLevel_mem_boundary_iff]

variable {T : TetraSystem (BordismB.cylinder S).carrier
    ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier)}

/-- A push keeps heights. -/
theorem height_pushCylinder (w : (BordismB.cylinder S).carrier) :
    (BordismB.cylinderDiffeomorph S (pushCylinder H hH w)).1 =
      (BordismB.cylinderDiffeomorph S w).1 := by
  obtain ⟨⟨s, x⟩, rfl⟩ := bijective_cylinderLevel.surjective w
  rw [pushCylinder_level, cylinderDiffeomorph_level, cylinderDiffeomorph_level]

/-- The push of a motion from the identity keeps the upper end. -/
theorem SurfacePattern.IsTop.map_push (h0 : ∀ x, H (0, x) = x) {P : SurfacePattern S}
    {face : Fin P.card → Fin T.card × Fin 4} (hT : P.IsTop T face) :
    P.IsTop (T.map (pushCylinder H hH) (pushCylinder_image_boundary H hH)) face where
  isGlued x x' h := hT.isGlued x x' ((pushCylinder H hH).injective h)
  injective := hT.injective
  mate_eq_none := hT.mate_eq_none
  cell_apply i q := by
    show pushCylinder H hH (T.cell _ _) = _
    rw [hT.cell_apply, pushCylinder_level,
      show σ (⟨1, right_mem_Icc.2 zero_le_one⟩ : I) = 0 from unitInterval.symm_one, h0]
  outgoing_eq := hT.outgoing_eq
  eq_face_or a ha := (hT.eq_face_or a ha).imp_right fun h q =>
    (congrArg Subtype.val (height_pushCylinder H hH _)).trans (h q)

/-- The push moves the lower end to the end of the motion. -/
theorem IsBottom.map_push {K : FlagComplex S.carrier F} {low : F → Fin T.card × Fin 4}
    (h : S.carrier ≃ₜ S.carrier) (h1 : ∀ x, H (1, x) = h x) (hB : IsBottom T K low) :
    IsBottom (T.map (pushCylinder H hH) (pushCylinder_image_boundary H hH)) (K.map h) low where
  injective := hB.injective
  mate_eq_none := hB.mate_eq_none
  cell_apply f q := by
    show pushCylinder H hH (T.cell _ _) = _
    rw [hB.cell_apply, pushCylinder_level,
      show σ (⟨0, left_mem_Icc.2 zero_le_one⟩ : I) = 1 from unitInterval.symm_zero, h1]
    rfl
  outgoing_eq := hB.outgoing_eq
  exists_of_height a ha hq := hB.exists_of_height a ha fun q =>
    (congrArg Subtype.val (height_pushCylinder H hH _)).symm.trans (hq q)

end Push

/-- **The lower faces are the triangles of the numbered complex read backwards.** -/
theorem IsBottom.range_eq [Finite F] {T : TetraSystem (BordismB.cylinder S).carrier
      ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier)} {K : FlagComplex S.carrier F}
    {low : F → Fin T.card × Fin 4} (hB : IsBottom T K low) (N : K.VertexNumbering) :
    range (fun f q => T.cell (low f).1 (stdSimplex.map (low f).2.succAbove q)) =
      range fun (s : N.triangulation.Simplex 2) q =>
        cylinderLevel S (⟨0, left_mem_Icc.2 zero_le_one⟩,
          s.toSingular (stdSimplex.map Fin.rev q)) := by
  rw [← N.simplexEquiv.surjective.range_comp]
  refine congrArg range (funext fun f => funext fun q => ?_)
  show _ = cylinderLevel S (_, (N.flagSimplex f).toSingular (stdSimplex.map Fin.rev q))
  rw [hB.cell_apply, N.flagSimplex_toSingular, stdSimplex.map_comp_apply,
    Fin.rev_involutive.comp_self, stdSimplex.map_id_apply]

end FieldTheoryResults.Orbifold
