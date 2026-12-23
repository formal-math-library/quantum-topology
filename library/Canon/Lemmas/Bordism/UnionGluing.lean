/-
The disjoint union with a 3-manifold with boundary as the gluing of a bordism.
-/
import Canon.Bordism.Extended
import Canon.Bordism.Monoidal
import Canon.Lemmas.Bordism.CircleReduction
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.Relabel
import Canon.Lemmas.CGP.CylinderLagrangian
import Canon.Lemmas.LinearAlgebra.MaslovVanishing
import Canon.Lemmas.FurtherNotions.CylinderAction.MovedLink
import Canon.Lemmas.Skein.ImageClass

/-!
# Disjoint unions as gluings

Let `V` be a bordism whose incoming end has no points.  For every bordism `U` the disjoint union
`U ⊔ V` is the gluing of `U` and the disjoint union of `V` with the cylinder over the outgoing end
of `U`.  So adding `V` is the action of one bordism, which does not depend on `U`.

## Main results

* `BordismB.ExtendedBordismB.IsGluing.exists_of_diffeomorph`: in a gluing a 3-manifold with boundary
  is replaced by a diffeomorphic one.
* `BordismB.ExtendedBordismB.exists_isGluing_sum_right`,
  `BordismB.ExtendedBordismB.exists_isGluing_sum_left`: adding a 3-manifold on either side.
-/

open scoped Manifold ContDiff
open AlgebraicTopology Function Manifold FurtherNotions.CylinderAction Set

noncomputable section

namespace BordismB

variable {m : ℕ} {E E' F M M' N : ClosedOrientedManifold m}

/-- A gluing stays one when its first piece is replaced by a diffeomorphic one and the ends are
read through the diffeomorphisms of the ends. -/
theorem IsGluing.of_diffeomorph_left {W₁ : BordismB E' M'} {W₂ : BordismB M' N} {X : BordismB E' N}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂)
    {U : BordismB E M} (φ : W₁.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ U.carrier)
    (hφ : W₁.orientation.Preserves U.orientation φ) (f : E.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ E'.carrier)
    (hf : E.orientation.Preserves E'.orientation f) (g : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M'.carrier)
    (hg : M.orientation.Preserves M'.orientation g)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × E.carrier, q.1.1 0 < ε →
      φ (W₁.inCollar (q.1, f q.2)) = U.inCollar q)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × M.carrier, q.1.1 0 < ε →
      φ (W₁.outCollar (q.1, g q.2)) = U.outCollar q) :
    IsGluing U (W₂.relabelIn g hg) (X.relabelIn f hf) (j₁ ∘ φ.symm) j₂ := by
  obtain ⟨ε, hε, hout⟩ := hout
  refine (IsGluing.relabelOut_left_iff g hg).1 <| (h.relabelIn f hf).of_equiv_source
    (W₁' := U.relabelOut g hg) φ hφ hin ⟨ε, hε, fun q hq => ?_⟩ (Diffeomorph.refl _ _ _)
    (Manifold.Orientation.Preserves.id _) ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩
  refine Eq.trans ?_ (hout (q.1, g.symm q.2) hq)
  exact congrArg (fun y => φ (W₁.outCollar (q.1, y))) (g.apply_symm_apply q.2).symm

/-- A closed manifold is its disjoint union with a manifold without points. -/
def toSumEmpty (M F : ClosedOrientedManifold m) [IsEmpty F.carrier] :
    M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (M.sum F).carrier :=
  (Diffeomorph.sumEmpty (𝓡 m) M.carrier ∞).symm

theorem preserves_toSumEmpty (M F : ClosedOrientedManifold m) [IsEmpty F.carrier] :
    M.orientation.Preserves (M.sum F).orientation (toSumEmpty M F) :=
  preserves_symm (A := M) (B := M.sum F) (Diffeomorph.sumEmpty (𝓡 m) M.carrier ∞)
    (Orientation.preserves_sumEmpty M.orientation F.orientation)

/-- A closed manifold is the disjoint union of a manifold without points and itself. -/
def toEmptySum (F M : ClosedOrientedManifold m) [IsEmpty F.carrier] :
    M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (F.sum M).carrier :=
  (Diffeomorph.emptySum (𝓡 m) M.carrier F.carrier ∞).symm

theorem preserves_toEmptySum (F M : ClosedOrientedManifold m) [IsEmpty F.carrier] :
    M.orientation.Preserves (F.sum M).orientation (toEmptySum F M) :=
  preserves_symm (A := M) (B := F.sum M) (Diffeomorph.emptySum (𝓡 m) M.carrier F.carrier ∞)
    (Orientation.preserves_emptySum M.orientation F.orientation)

theorem isEmpty_cylinder [IsEmpty F.carrier] : IsEmpty (cylinder F).carrier :=
  ⟨fun w => isEmptyElim (cylinderDiffeomorph F w).2⟩

/-- **A disjoint union as a gluing of its first part.**  If the incoming end of `V` has no points,
then `U ⊔ V` is a gluing of `U` and the cylinder over the outgoing end of `U` together with `V`. -/
theorem exists_isGluing_sum_right [IsEmpty F.carrier] (U : BordismB E M) (V : BordismB F N)
    {L : Set U.carrier} (hL : ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × M.carrier,
      halfLineCoord q.1 < ε → U.outCollar q ∉ L) (L' : Set V.carrier) :
    ∃ (j₁ : U.carrier → (U.sum V).carrier)
      (j₂ : ((cylinder M).sum V).carrier → (U.sum V).carrier),
      IsGluing U (((cylinder M).sum V).relabelIn (toSumEmpty M F) (preserves_toSumEmpty M F))
        ((U.sum V).relabelIn (toSumEmpty E F) (preserves_toSumEmpty E F)) j₁ j₂ ∧
      j₁ '' L ∪ j₂ '' (Sum.inr '' L') = Sum.inl '' L ∪ Sum.inr '' L' := by
  obtain ⟨ε, hε, hL⟩ := hL
  obtain ⟨j₁, j₂, hj, hjL⟩ := exists_isGluing_cylinder_of_product U (L := L) (C := ∅)
    ⟨ε, hε, fun q hq => iff_of_false (hL q hq) id⟩
  obtain ⟨i₁, i₂, hi, hiL⟩ := exists_isGluing_cylinder_keep V (L := L')
    ⟨1, one_pos, fun q => isEmptyElim q.2⟩
  have := isEmpty_cylinder (F := F)
  refine ⟨_, _, (hj.sum hi).of_diffeomorph_left (Diffeomorph.sumEmpty (𝓡∂ (m + 1)) U.carrier ∞)
    (Orientation.preserves_sumEmpty U.orientation (cylinder F).orientation) (toSumEmpty E F)
    (preserves_toSumEmpty E F) (toSumEmpty M F) (preserves_toSumEmpty M F)
    ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩, congrArg₂ (· ∪ ·) ?_ ?_⟩
  · exact (image_image Sum.inl j₁ L).symm.trans (congrArg _ (by simpa using hjL))
  · exact ((image_image _ Sum.inr L').trans (image_image Sum.inr i₂ L').symm).trans
      (congrArg _ hiL)

/-- **A disjoint union as a gluing of its second part.** -/
theorem exists_isGluing_sum_left [IsEmpty E.carrier] (U : BordismB E M) (V : BordismB F N)
    (L : Set U.carrier) {L' : Set V.carrier}
    (hL : ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × N.carrier,
      halfLineCoord q.1 < ε → V.outCollar q ∉ L') :
    ∃ (j₁ : V.carrier → (U.sum V).carrier)
      (j₂ : (U.sum (cylinder N)).carrier → (U.sum V).carrier),
      IsGluing V ((U.sum (cylinder N)).relabelIn (toEmptySum E N) (preserves_toEmptySum E N))
        ((U.sum V).relabelIn (toEmptySum E F) (preserves_toEmptySum E F)) j₁ j₂ ∧
      j₁ '' L' ∪ j₂ '' (Sum.inl '' L) = Sum.inl '' L ∪ Sum.inr '' L' := by
  obtain ⟨ε, hε, hL⟩ := hL
  obtain ⟨j₁, j₂, hj, hjL⟩ := exists_isGluing_cylinder_of_product V (L := L') (C := ∅)
    ⟨ε, hε, fun q hq => iff_of_false (hL q hq) id⟩
  obtain ⟨i₁, i₂, hi, hiL⟩ := exists_isGluing_cylinder_keep U (L := L)
    ⟨1, one_pos, fun q => isEmptyElim q.2⟩
  have := isEmpty_cylinder (F := E)
  refine ⟨_, _, (hi.sum hj).of_diffeomorph_left
    (Diffeomorph.emptySum (𝓡∂ (m + 1)) V.carrier (cylinder E).carrier ∞)
    (Orientation.preserves_emptySum V.orientation (cylinder E).orientation) (toEmptySum E F)
    (preserves_toEmptySum E F) (toEmptySum E N) (preserves_toEmptySum E N)
    ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩,
    (union_comm _ _).trans (congrArg₂ (· ∪ ·) ?_ ?_)⟩
  · exact ((image_image _ Sum.inl L).trans (image_image Sum.inl i₂ L).symm).trans
      (congrArg _ hiL)
  · exact (image_image Sum.inr j₁ L').symm.trans (congrArg _ (by simpa using hjL))

namespace ExtendedBordismB

variable {R R' S S' : ExtendedSurface}

/-- A gluing of a 3-manifold with boundary stays one when the 3-manifold is replaced by one which is
diffeomorphic to it near and inside the boundary. -/
theorem IsGluing.exists_of_diffeomorph [IsEmpty R.surface.carrier] [IsEmpty R'.surface.carrier]
    {U : ExtendedBordismB R S} {U' : ExtendedBordismB R' S} {N : ExtendedBordismB S S'}
    {X : ExtendedBordismB R S'} {j₁ : U.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : N.toBordismB.carrier → X.toBordismB.carrier} (h : U.IsGluing N X j₁ j₂)
    (φ : U.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ U'.toBordismB.carrier)
    (hφ : U.toBordismB.orientation.Preserves U'.toBordismB.orientation φ)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, q.1.1 0 < ε →
      φ (U.toBordismB.outCollar q) = U'.toBordismB.outCollar q) (hw : U'.weight = U.weight) :
    ∃ (e : R'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ R.surface.carrier)
      (he : R'.surface.orientation.Preserves R.surface.orientation e),
      U'.IsGluing N ⟨X.toBordismB.relabelIn e he, X.weight⟩ (j₁ ∘ φ.symm) j₂ := by
  let e : R'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ R.surface.carrier :=
    ⟨Equiv.equivOfIsEmpty _ _, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  have he : R'.surface.orientation.Preserves R.surface.orientation e := fun x => isEmptyElim x
  obtain ⟨hg, β, hβ, hX⟩ := h
  have hin : ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × R'.surface.carrier, q.1.1 0 < ε →
      φ (U.toBordismB.inCollar (q.1, e q.2)) = U'.toBordismB.inCollar q :=
    ⟨1, one_pos, fun q => isEmptyElim q.2⟩
  refine ⟨e, he, hg.of_diffeomorph_left φ hφ e he (Diffeomorph.refl _ _ _)
    (Manifold.Orientation.Preserves.id _) hin hout, β, hβ, ?_⟩
  have hpush : U.toBordismB.pushLagrangian R.lagrangian =
      U'.toBordismB.pushLagrangian R'.lagrangian := by
    refine Eq.trans ?_ (CGP.IsBordismEquiv.pushLagrangian_eq (W := U.toBordismB.relabelIn e he)
      ⟨hφ, hin, hout⟩ R'.lagrangian)
    refine Eq.trans ?_ (map_comap_map_inEnd_relabelIn _ e he R'.lagrangian).symm
    have := subsingleton_singularCohomology_of_isEmpty (R := ℝ) (A := ℝ)
      (X := R.surface.carrier) 1
    exact congrArg (fun L : Submodule ℝ (singularCohomologyB ℝ R.surface.carrier ℝ 1) =>
      (L.comap _).map _) (Subsingleton.elim _ _)
  show X.weight = U'.weight + N.weight - _
  rw [hX, hw, hpush]

/-- **Adding a 3-manifold on the right.**  For a 3-manifold `V` with boundary `S'` and a framed link
`L'` in it there is an extended bordism `W` from `S` to `S ⊔ S'` with a framed link which acts on
the extended bordisms `U` to `S` by `U ↦ U ⊔ V`. -/
theorem exists_isGluing_sum_right [IsEmpty R'.surface.carrier] (V : ExtendedBordismB R' S')
    (L' : Skein.FramedLink (𝓡∂ (2 + 1)) V.toBordismB.carrier) :
    ∃ (W : ExtendedBordismB S (S.sum S'))
      (K : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier),
      ∀ (R : ExtendedSurface) (U : ExtendedBordismB R S)
        (L : Skein.FramedLink (𝓡∂ (2 + 1)) U.toBordismB.carrier),
        ∃ (j₁ : U.toBordismB.carrier → (U.sum V).toBordismB.carrier)
          (j₂ : W.toBordismB.carrier → (U.sum V).toBordismB.carrier),
          U.IsGluing W ⟨(U.sum V).toBordismB.relabelIn (toSumEmpty R.surface R'.surface)
            (preserves_toSumEmpty _ _), (U.sum V).weight⟩ j₁ j₂ ∧
          j₁ '' (L : Set U.toBordismB.carrier) ∪ j₂ '' (K : Set W.toBordismB.carrier) =
            Sum.inl '' (L : Set U.toBordismB.carrier) ∪
              Sum.inr '' (L' : Set V.toBordismB.carrier) := by
  let W : BordismB S.surface (S.sum S').surface := ((BordismB.cylinder S.surface).sum
    V.toBordismB).relabelIn (toSumEmpty S.surface R'.surface) (preserves_toSumEmpty _ _)
  have hpull : W.pullLagrangian (S.sum S').lagrangian ≤ S.lagrangian := by
    refine (map_comap_map_outEnd_relabelIn _ _ (preserves_toSumEmpty _ _) _).le.trans ?_
    rintro _ ⟨c, hc, rfl⟩
    have h := (map_comap_map_outEnd_sum _ _ S.lagrangian S'.lagrangian).le hc
    rw [map_comap_map_outEnd_cylinder] at h
    exact h.1
  obtain ⟨β, hβ, hL⟩ := S.isLagrangian
  refine ⟨⟨W, V.weight⟩, ⟨_, Skein.FramedLink.exists_bands_image_of_preserves ContMDiff.inr
    Sum.inr_injective (Orientation.preserves_inr (BordismB.cylinder S.surface).orientation
      V.toBordismB.orientation) L'⟩, fun R U L => ?_⟩
  obtain ⟨j₁, j₂, h, hj⟩ := BordismB.exists_isGluing_sum_right U.toBordismB V.toBordismB
    (exists_forall_outCollar_notMem L) (L' : Set V.toBordismB.carrier)
  refine ⟨j₁, j₂, ⟨h, β, hβ, ?_⟩, hj⟩
  show U.weight + V.weight = U.weight + V.weight - _
  rw [LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem β hL.1
    fun x _ y hy hxy => by simpa using S.lagrangian.sub_mem (hpull hxy) hy, sub_zero]

/-- **Adding a 3-manifold on the left.**  For a 3-manifold `U` with boundary `S` and a framed link
`L` in it there is an extended bordism `W` from `S'` to `S ⊔ S'` with a framed link which acts on
the extended bordisms `V` to `S'` by `V ↦ U ⊔ V`. -/
theorem exists_isGluing_sum_left [IsEmpty R.surface.carrier] (U : ExtendedBordismB R S)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) U.toBordismB.carrier) :
    ∃ (W : ExtendedBordismB S' (S.sum S'))
      (K : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier),
      ∀ (R' : ExtendedSurface) (V : ExtendedBordismB R' S')
        (L' : Skein.FramedLink (𝓡∂ (2 + 1)) V.toBordismB.carrier),
        ∃ (j₁ : V.toBordismB.carrier → (U.sum V).toBordismB.carrier)
          (j₂ : W.toBordismB.carrier → (U.sum V).toBordismB.carrier),
          V.IsGluing W ⟨(U.sum V).toBordismB.relabelIn (toEmptySum R.surface R'.surface)
            (preserves_toEmptySum _ _), (U.sum V).weight⟩ j₁ j₂ ∧
          j₁ '' (L' : Set V.toBordismB.carrier) ∪ j₂ '' (K : Set W.toBordismB.carrier) =
            Sum.inl '' (L : Set U.toBordismB.carrier) ∪
              Sum.inr '' (L' : Set V.toBordismB.carrier) := by
  let W : BordismB S'.surface (S.sum S').surface := (U.toBordismB.sum
    (BordismB.cylinder S'.surface)).relabelIn (toEmptySum R.surface S'.surface)
      (preserves_toEmptySum _ _)
  have hpull : W.pullLagrangian (S.sum S').lagrangian ≤ S'.lagrangian := by
    refine (map_comap_map_outEnd_relabelIn _ _ (preserves_toEmptySum _ _) _).le.trans ?_
    rintro _ ⟨c, hc, rfl⟩
    have h := (map_comap_map_outEnd_sum _ _ S.lagrangian S'.lagrangian).le hc
    rw [map_comap_map_outEnd_cylinder] at h
    exact h.2
  obtain ⟨β, hβ, hL⟩ := S'.isLagrangian
  refine ⟨⟨W, U.weight⟩, ⟨_, Skein.FramedLink.exists_bands_image_of_preserves ContMDiff.inl
    Sum.inl_injective (Orientation.preserves_inl U.toBordismB.orientation
      (BordismB.cylinder S'.surface).orientation) L⟩, fun R' V L' => ?_⟩
  obtain ⟨j₁, j₂, h, hj⟩ := BordismB.exists_isGluing_sum_left U.toBordismB V.toBordismB
    (L : Set U.toBordismB.carrier) (exists_forall_outCollar_notMem L')
  refine ⟨j₁, j₂, ⟨h, β, hβ, ?_⟩, hj⟩
  show U.weight + V.weight = V.weight + U.weight - _
  rw [LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem β hL.1
    fun x _ y hy hxy => by simpa using S'.lagrangian.sub_mem (hpull hxy) hy, sub_zero, add_comm]

end ExtendedBordismB

end BordismB
