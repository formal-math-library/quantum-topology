/-
Tests of the glue of two bordisms.
-/
import Canon.Bordism.Glue
import Canon.Bordism.Category
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.GluingAssoc
import Canon.Lemmas.Bordism.GluingClosed
import Canon.Lemmas.Bordism.GluingCongr
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Bordism.Monoidal
import Canon.Lemmas.Bordism.DisjointUnion
import Canon.Lemmas.Bordism.Dual
import Canon.Lemmas.Bordism.CollarSpeed
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Bordism.Witnesses.Interval
import Canon.Bordism.Witnesses.TwoIntervals

/-!
# Tests of the glue of two bordisms

The glue of two composable bordisms is a gluing of them in the sense of `BordismB.IsGluing`, by
its two maps, and every other gluing is equivalent to it; in the bordism category it represents
the composite.  It has the topology of the union, and the smooth structure that the two collars fix:
with a faster collar the same maps are no gluing, although the glue is equivalent.  Up to equivalence it is associative, has the cylinders as units and respects
equivalence of the pieces.  Examples: two intervals glued end to end are an interval, and are
connected; two crossed pairs of intervals are a straight pair and not a crossed one; two spheres
glued along the empty manifold are two spheres, not one.
-/

namespace BordismB.GlueSanity

open Set Function CategoryTheory

open scoped Manifold ContDiff

variable {m : ℕ} {M N P Q : ClosedOrientedManifold m}

/-! ### The characterisation -/

/-- The glue is a gluing, by the two maps of the pieces. -/
theorem isGluing (W₁ : BordismB M N) (W₂ : BordismB N P) :
    IsGluing W₁ W₂ (glue W₁ W₂) (glueInl W₁ W₂) (glueInr W₁ W₂) :=
  isGluing_glue W₁ W₂

/-- Every gluing of two bordisms is equivalent to their glue. -/
theorem equiv_glue_of_isGluing {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    (h : IsGluing W₁ W₂ X j₁ j₂) : X.Equiv (glue W₁ W₂) :=
  h.equiv (isGluing_glue W₁ W₂)

/-- The glue represents the composite in the bordism category, the first bordism first. -/
theorem mk_glue (W₁ : BordismB M N) (W₂ : BordismB N P) :
    (Hom.mk W₁ ≫ Hom.mk W₂ : M ⟶ P) = Hom.mk (glue W₁ W₂) :=
  Hom.mk_comp_mk W₁ W₂

/-- The incoming end is that of the first piece, collar included. -/
theorem exists_inCollar (W₁ : BordismB M N) (W₂ : BordismB N P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      glueInl W₁ W₂ (W₁.inCollar p) = (glue W₁ W₂).inCollar p :=
  (isGluing_glue W₁ W₂).exists_inCollar

/-- The outgoing end is that of the second piece, collar included. -/
theorem exists_outCollar (W₁ : BordismB M N) (W₂ : BordismB N P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < ε →
      glueInr W₁ W₂ (W₂.outCollar p) = (glue W₁ W₂).outCollar p :=
  (isGluing_glue W₁ W₂).exists_outCollar

/-- The two pieces are identified at corresponding points of the common boundary. -/
theorem seam (W₁ : BordismB M N) (W₂ : BordismB N P) (y : N.carrier) :
    glueInl W₁ W₂ (W₁.outCollar (Manifold.halfLineMk 0, y)) =
      glueInr W₁ W₂ (W₂.inCollar (Manifold.halfLineMk 0, y)) :=
  ((isGluing_glue W₁ W₂).eq_iff _ _).2 ⟨y, rfl, rfl⟩

/-- The common boundary becomes interior. -/
theorem isInteriorPoint_seam (W₁ : BordismB M N) (W₂ : BordismB N P) (y : N.carrier) :
    (𝓡∂ (m + 1)).IsInteriorPoint
      (M := (glue W₁ W₂).carrier)
      (glueInl W₁ W₂ (W₁.outCollar (Manifold.halfLineMk 0, y))) :=
  isInteriorPoint_seam_of_bicollar
    ((isGluing_glue W₁ W₂).isLocalDiffeomorphAt_bicollar y)

/-- The glue has the topology of the union: a map from it is continuous exactly when it is
continuous on both pieces. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] (W₁ : BordismB M N) (W₂ : BordismB N P)
    (f : (glue W₁ W₂).carrier → X) :
    Continuous f ↔ Continuous (fun w => f (glueInl W₁ W₂ w)) ∧
      Continuous fun w => f (glueInr W₁ W₂ w) :=
  GluedSpace.continuous_iff

/-- The two collars of the common boundary fit together to a smooth map of `ℝ × N` into the glue,
a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_bicollar (W₁ : BordismB M N) (W₂ : BordismB N P)
    (p : ℝ × N.carrier) :
    IsLocalDiffeomorphAt (M := ℝ × N.carrier) (N := (glue W₁ W₂).carrier)
      (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ (bicollar W₁ W₂ (glueInl W₁ W₂) (glueInr W₁ W₂)) p :=
  isLocalDiffeomorphAt_bicollar_glue W₁ W₂ p

/-- The smooth structure is that of the given collars: if the outgoing collar of the first piece
is run at double speed, the same union is no gluing any more, as the two collars meet with a
kink. -/
theorem not_isGluing_fastOut (W₁ : BordismB M N) (W₂ : BordismB N P) (y : N.carrier) :
    ¬ IsGluing W₁.fastOut W₂ (glue W₁ W₂) (glueInl W₁ W₂) (glueInr W₁ W₂) := fun h =>
  not_isLocalDiffeomorphAt_bicollar_fastOut
    ((isGluing_glue W₁ W₂).isLocalDiffeomorphAt_bicollar y) (h.isLocalDiffeomorphAt_bicollar y)

/-- Another speed of the collar gives an equivalent glue. -/
theorem glue_fastOut_equiv (W₁ : BordismB M N) (W₂ : BordismB N P) :
    (glue W₁.fastOut W₂).Equiv (glue W₁ W₂) :=
  (isGluing_glue W₁.fastOut W₂).equiv_of_equiv (isGluing_glue W₁ W₂) W₁.fastOut_equiv
    (Equiv.refl W₂)

/-- A glue with a point in its first piece has a point. -/
theorem nonempty_of_left (W₁ : BordismB M N) (W₂ : BordismB N P) [h : Nonempty W₁.carrier] :
    Nonempty (glue W₁ W₂).carrier :=
  h.map (glueInl W₁ W₂)

/-- Its orientation is the only one extending those of the pieces. -/
theorem orientation_unique (W₁ : BordismB M N) (W₂ : BordismB N P)
    {o : Manifold.Orientation (𝓡∂ (m + 1)) (glue W₁ W₂).carrier}
    (h₁ : ∀ w, w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} →
      W₁.orientation.PreservesAt o (glueInl W₁ W₂) w)
    (h₂ : ∀ w, w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} →
      W₂.orientation.PreservesAt o (glueInr W₁ W₂) w) : o = (glue W₁ W₂).orientation :=
  eq_glueOrientation W₁ W₂ h₁ h₂

/-! ### Category laws on representatives -/

/-- A cylinder glued in front changes nothing. -/
theorem glue_cylinder_left (W : BordismB M N) : (glue (cylinder M) W).Equiv W :=
  (isGluing_glue (cylinder M) W).equiv_of_cylinder_left

/-- A cylinder glued behind changes nothing. -/
theorem glue_cylinder_right (W : BordismB M N) : (glue W (cylinder N)).Equiv W :=
  (isGluing_glue W (cylinder N)).equiv_of_cylinder_right

/-- The two ways to glue three bordisms agree up to equivalence. -/
theorem glue_assoc (W₁ : BordismB M N) (W₂ : BordismB N P) (W₃ : BordismB P Q) :
    (glue (glue W₁ W₂) W₃).Equiv (glue W₁ (glue W₂ W₃)) :=
  equiv_glue_of_isGluing
    ((isGluing_glue W₁ W₂).assoc (isGluing_glue W₂ W₃) (isGluing_glue (glue W₁ W₂) W₃))

/-- Equivalent pieces have equivalent glues. -/
theorem glue_congr {W₁ W₁' : BordismB M N} {W₂ W₂' : BordismB N P} (e₁ : W₁.Equiv W₁')
    (e₂ : W₂.Equiv W₂') : (glue W₁ W₂).Equiv (glue W₁' W₂') :=
  (isGluing_glue W₁ W₂).equiv_of_equiv (isGluing_glue W₁' W₂') e₁ e₂

/-! ### Cylinders of diffeomorphisms -/

/-- The cylinders of two diffeomorphisms glue to the cylinder of their composite. -/
theorem glue_ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier)
    (hg : N.orientation.Preserves P.orientation g)
    (h : M.orientation.Preserves P.orientation (f.trans g)) :
    (glue (ofDiffeo f hf) (ofDiffeo g hg)).Equiv (ofDiffeo (f.trans g) h) :=
  Hom.mk_eq_mk_iff.1 ((mk_glue _ _).symm.trans (Hom.mk_ofDiffeo_comp_mk_ofDiffeo_eq f hf g hg h))

/-- The cylinder of a diffeomorphism, glued to that of the inverse, is a cylinder. -/
theorem glue_ofDiffeo_symm (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f)
    (hf' : N.orientation.Preserves M.orientation f.symm) :
    (glue (ofDiffeo f hf) (ofDiffeo f.symm hf')).Equiv (cylinder M) :=
  Hom.mk_eq_mk_iff.1
    (((mk_glue _ _).symm.trans (Hom.mk_ofDiffeo_comp_mk_ofDiffeo_symm f hf hf')).trans
      rfl)

open MonoidalCategory in
/-- Gluing commutes with disjoint unions. -/
theorem glue_sum {M' N' P' : ClosedOrientedManifold m} (W₁ : BordismB M N) (W₂ : BordismB N P)
    (W₁' : BordismB M' N') (W₂' : BordismB N' P') :
    (glue (W₁.sum W₁') (W₂.sum W₂')).Equiv ((glue W₁ W₂).sum (glue W₁' W₂')) := by
  refine Hom.mk_eq_mk_iff.1 ((mk_glue _ _).symm.trans ?_)
  have h := tensorHom_comp_tensorHom (C := ClosedOrientedManifold m) (X₁ := M) (Y₁ := N) (Z₁ := P)
    (X₂ := M') (Y₂ := N') (Z₂ := P') (Hom.mk W₁) (Hom.mk W₁') (Hom.mk W₂) (Hom.mk W₂')
  exact h.trans (by rw [mk_glue, mk_glue]; rfl)

/-- The exchange of two summands, glued to the exchange back, is a cylinder. -/
theorem glue_swap_swap (M N : ClosedOrientedManifold m) :
    (glue (ofDiffeo (ClosedOrientedManifold.sumComm M N)
        (ClosedOrientedManifold.preserves_sumComm M N))
      (ofDiffeo (ClosedOrientedManifold.sumComm N M)
        (ClosedOrientedManifold.preserves_sumComm N M))).Equiv (cylinder (M.sum N)) :=
  glue_ofDiffeo_symm (ClosedOrientedManifold.sumComm M N) _
    (ClosedOrientedManifold.preserves_sumComm N M)

/-! ### Examples -/

/-- The interval is equivalent to the cylinder over the point. -/
theorem interval_equiv_cylinder : interval.Equiv (cylinder point) := by
  have : Subsingleton point.carrier := inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  refine equiv_cylinder_of_diffeomorph interval
    { toFun := fun z => (z, (0 : EuclideanSpace ℝ (Fin 0)))
      invFun := fun p => p.1
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      contMDiff_toFun := contMDiff_id.prodMk contMDiff_const
      contMDiff_invFun := contMDiff_fst } (fun p => ?_) (fun p => ?_)
  · exact Prod.ext rfl (Subsingleton.elim _ _)
  · exact Prod.ext rfl (Subsingleton.elim _ _)

/-- Two intervals glued end to end are an interval. -/
theorem glue_interval_interval : (glue interval interval).Equiv interval :=
  (glue_congr interval_equiv_cylinder (Equiv.refl interval)).trans (glue_cylinder_left interval)

/-- Two intervals glued end to end are connected. -/
theorem connectedSpace_glue_interval_interval :
    ConnectedSpace (glue interval interval).carrier := by
  obtain ⟨ψ, -⟩ := glue_interval_interval
  have : ConnectedSpace interval.carrier :=
    isConnected_iff_connectedSpace.1 (isConnected_Icc (zero_le_one' ℝ))
  exact ψ.symm.toHomeomorph.surjective.connectedSpace ψ.symm.continuous

/-- Two crossed pairs of intervals glued end to end are not a crossed pair. -/
theorem not_glue_crossed_crossed_equiv_crossed :
    ¬ (glue crossedIntervals crossedIntervals).Equiv crossedIntervals := by
  intro h
  have hc : (Hom.mk crossedIntervals ≫ Hom.mk crossedIntervals : twoPoints ⟶ twoPoints) =
      Hom.mk crossedIntervals := (mk_glue _ _).trans (Hom.mk_eq_mk h)
  have hid : (Hom.mk twoIntervals : twoPoints ⟶ twoPoints) = 𝟙 twoPoints :=
    Hom.mk_eq_mk ((interval_equiv_cylinder.sum interval_equiv_cylinder).trans
      (cylinder_sum_equiv point point))
  have hx : crossedIntervals.Equiv (twoIntervals.relabelOut
      (ClosedOrientedManifold.sumComm point point)
      (ClosedOrientedManifold.preserves_sumComm point point)) :=
    Equiv.of_forall (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
      (fun p => rfl) (fun p => rfl)
  have hof : (Hom.mk crossedIntervals : twoPoints ⟶ twoPoints) =
      Hom.mk (ofDiffeo (ClosedOrientedManifold.sumComm point point)
        (ClosedOrientedManifold.preserves_sumComm point point)) :=
    Hom.mk_eq_mk (hx.trans (((interval_equiv_cylinder.sum interval_equiv_cylinder).trans
      (cylinder_sum_equiv point point)).relabelOut _ _))
  have hsq : (Hom.mk crossedIntervals ≫ Hom.mk crossedIntervals : twoPoints ⟶ twoPoints) =
      𝟙 twoPoints := by
    rw [hof]
    exact Hom.mk_ofDiffeo_comp_mk_ofDiffeo_symm (ClosedOrientedManifold.sumComm point point)
      (ClosedOrientedManifold.preserves_sumComm point point)
      (ClosedOrientedManifold.preserves_sumComm point point)
  exact not_equiv_twoIntervals_crossedIntervals
    (Hom.mk_eq_mk_iff.1 (hid.trans (hsq.symm.trans hc)))

/-- Two nonempty bordisms glued along an empty manifold are not connected. -/
theorem not_connectedSpace_of_isEmpty [IsEmpty N.carrier] (W₁ : BordismB M N)
    (W₂ : BordismB N P) [Nonempty W₁.carrier] [Nonempty W₂.carrier] :
    ¬ ConnectedSpace (glue W₁ W₂).carrier :=
  (isGluing_glue W₁ W₂).not_connectedSpace

/-- Two spheres glued along the empty manifold are not a sphere. -/
theorem not_glue_sphere_sphere_equiv (m : ℕ) :
    ¬ (glue (sphere m) (sphere m)).Equiv (sphere m) := by
  intro h
  obtain ⟨j₁, j₂, hj⟩ := (Hom.mk_comp_mk_eq_mk_iff (W₁ := sphere m) (W₂ := sphere m)
    (X := sphere m)).1 ((mk_glue _ _).trans (Hom.mk_eq_mk h))
  exact not_isGluing_sphere m j₁ j₂ hj

/-- The glue carries an orientation of its own, not the reversed one. -/
theorem not_preservesAt_reverse (W₁ : BordismB M N) (W₂ : BordismB N P) (w : W₁.carrier)
    (hw : w ∉ W₁.outCollar '' {p | p.1.1 0 = 0}) :
    ¬ W₁.orientation.PreservesAt (glue W₁ W₂).reverse.orientation (glueInl W₁ W₂) w :=
  ((isGluing_glue W₁ W₂).preservesAt_left w hw).not_neg

end BordismB.GlueSanity
