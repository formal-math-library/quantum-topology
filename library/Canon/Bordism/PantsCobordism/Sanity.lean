/-
Tests for the pair of pants cobordism.
-/
import Canon.Bordism.PantsCobordism
import Canon.Bordism.SumDiffeomorph
import Canon.Lemmas.Bordism.Dagger
import Canon.Lemmas.Bordism.MorseChart
import Canon.Lemmas.Bordism.PantsAssoc
import Canon.Lemmas.Bordism.PantsComm
import Canon.Lemmas.Bordism.PantsFrobenius
import Canon.Lemmas.Bordism.PantsPlacement
import Canon.Lemmas.Bordism.PlanarInversion
import Canon.Lemmas.Bordism.Reverse
import Canon.Lemmas.Manifold.SeamDiffeomorph
import Canon.Lemmas.Topology.UnitInterval

/-!
# Tests for `Canon.Bordism.PantsCobordism`

The model.  The pair of pants of the library, fixed by holes of radius `1 / 12` about `-1 / 4`
and `1 / 4` with radial collars, has the model with holes of radius `1 / 4` about `-1 / 2` and
`1 / 2`, and so has every bordism with that standard model, through another map: the standard
map itself is not a model.  In a model the points `0`, `3 / 4` and `1` belong to the image and
`-1 / 2`, `1 / 2` and `2` do not; the bordism is homeomorphic to the disc with two holes and
connected; its boundary goes onto the unit circle and the circles of the two holes; the point
`1` of the first incoming circle goes to `-1 / 4`, that of the second to `3 / 4`, and that of
the outgoing circle to `1`, and the point `i` goes to `-1 / 2 + i / 4`, to `1 / 2 + i / 4` and to
`i`; with the collar coordinate, which points into the surface, in the first place, the
collar of the incoming circles goes to the plane preserving orientation and that of the outgoing
circle reversing it, so that for the boundary orientation the identifications of the inner
circles reverse orientation and that of the outer circle preserves it; the mirror image of a
model does not preserve orientation.

The class.  A bordism with the model exists, so the pair of pants cobordism is the class of a
bordism with the model.  Every bordism with the model represents it, so the bordism that the
definition picks does not matter, and the bordisms that represent it are exactly those that have
the model.  Two bordisms with the model differ by an orientation-preserving
diffeomorphism which commutes with the maps to the plane, hence with the identifications of the
boundary circles, and a bordism that receives such a diffeomorphism from one with the model
represents the same class: the class is the one of the source, bordisms up to diffeomorphisms
compatible with the boundary identifications, and the collars play no part.  The cobordism is
the class of the pair of pants of the library, and of the disc with two holes built explicitly on
a subset of the plane.

Other morphisms from two circles to one circle are different: the disjoint union of a cylinder
and a cap, and the pair of pants followed by a handle.

The relations: the pair of pants cobordism is a commutative and associative product on the
circle with the disc as unit.

The upside-down pair of pants.  The reverse of a bordism with the model is a bordism from one
circle to two whose orientation the map to the plane reverses, so that the mirror image of the
model embeds it in the plane; the unit circle is its incoming circle, through `z ↦ z`, and the
circles of the holes are its first and second outgoing circle, through `z ↦ -1 / 2 + z / 4` and
`z ↦ 1 / 2 + z / 4`.  Its class is that of the reversed pair of pants of the library, and it
satisfies the Frobenius relation with the pair of pants cobordism.
-/

namespace BordismB.PantsCobordismSanity

open scoped Manifold ContDiff
open Set Metric

variable {W W' : BordismB (circle.sum circle) circle} {ι : W.carrier → ℂ} {ι' : W'.carrier → ℂ}

/-! ### The model -/

/-- The pair of pants of the library has the model with holes of radius `1 / 4`. -/
theorem exists_isModel_pants :
    ∃ ι : pants.carrier → ℂ, pantsCobordism.IsModel pants ι :=
  exists_isPlanarEmbedding_pants_quarter

/-- Every bordism with the standard model of the library, holes of radius `1 / 12` about `-1 / 4`
and `1 / 4` and radial collars, has the model with holes of radius `1 / 4`. -/
theorem exists_isModel_of_isStandardPants (h : IsStandardPants W ι) :
    ∃ ι' : W.carrier → ℂ, pantsCobordism.IsModel W ι' :=
  h.exists_isPlanarEmbedding_quarter

/-- The map of the standard model of the library is not a model with holes of radius `1 / 4`:
its image contains the point `-1 / 2`. -/
theorem not_isModel_of_isStandardPants (h : IsStandardPants W ι) :
    ¬ pantsCobordism.IsModel W ι := by
  intro h'
  have h1 : (-1 / 2 : ℂ) ∈ range ι := by
    rw [h.2.1]
    norm_num [mem_ofPred_eq]
  rw [h'.2.1] at h1
  norm_num [mem_sdiff, mem_closedBall, mem_ball, dist_eq_norm] at h1

/-- Points of the pair of pants: in a model, the origin, the point `3 / 4` of the circle of the
second hole and the point `1` of the unit circle belong to the image; the centres `-1 / 2` and
`1 / 2` of the holes and the point `2` do not. -/
theorem mem_range_of_isModel (h : pantsCobordism.IsModel W ι) :
    (0 : ℂ) ∈ range ι ∧ (3 / 4 : ℂ) ∈ range ι ∧ (1 : ℂ) ∈ range ι ∧ (-1 / 2 : ℂ) ∉ range ι ∧
      (1 / 2 : ℂ) ∉ range ι ∧ (2 : ℂ) ∉ range ι := by
  rw [h.2.1]
  norm_num [mem_sdiff, mem_closedBall, mem_ball, dist_eq_norm]

/-- A bordism with the model is homeomorphic to the closed unit disc with the open discs of
radius `1 / 4` about `-1 / 2` and `1 / 2` removed. -/
theorem nonempty_homeomorph_of_isModel (h : pantsCobordism.IsModel W ι) :
    Nonempty (W.carrier ≃ₜ
      ↥(closedBall (0 : ℂ) 1 \ (ball (-1 / 2) (1 / 4) ∪ ball (1 / 2) (1 / 4)))) :=
  ⟨h.1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr h.2.1)⟩

/-- A bordism with the model is connected. -/
theorem connectedSpace_of_isModel (h : pantsCobordism.IsModel W ι) :
    ConnectedSpace W.carrier := by
  obtain ⟨ψ, -⟩ := equiv_pants_of_isPlanarEmbedding_quarter h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  have := connectedSpace_pants
  exact ψ.symm.surjective.connectedSpace ψ.symm.continuous

/-- The boundary of the pair of pants consists of three circles: a model carries the boundary of
the bordism onto the union of the unit circle and the circles of radius `1 / 4` about `-1 / 2`
and `1 / 2`. -/
theorem image_boundary_of_isModel (h : pantsCobordism.IsModel W ι) :
    ι '' (𝓡∂ 2).boundary W.carrier =
      sphere 0 1 ∪ (sphere (-1 / 2) (1 / 4) ∪ sphere (1 / 2) (1 / 4)) := by
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by simp [Manifold.halfLineMk]
  have hn : ∀ z : Circle, ‖(z : ℂ) / 4‖ = 1 / 4 := fun z => by
    rw [norm_div, Circle.norm_coe]
    norm_num
  have hc : ∀ (c w : ℂ), ‖w - c‖ = 1 / 4 → ∃ z : Circle, c + (z : ℂ) / 4 = w := fun c w hw => by
    refine ⟨⟨4 * (w - c), ?_⟩, ?_⟩
    · rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
        norm_mul, hw]
      norm_num
    · change c + 4 * (w - c) / 4 = w
      ring
  rw [W.boundary_eq]
  ext w
  constructor
  · rintro ⟨x, ⟨⟨t, z | z⟩, hp, rfl⟩ | ⟨⟨t, z⟩, hp, rfl⟩, rfl⟩
    · rw [Manifold.eq_halfLineMk_zero_prod hp, h.2.2.1 z]
      refine Or.inr (Or.inl ?_)
      rw [mem_sphere_iff_norm, add_sub_cancel_left]
      exact hn z
    · rw [Manifold.eq_halfLineMk_zero_prod hp, h.2.2.2.1 z]
      refine Or.inr (Or.inr ?_)
      rw [mem_sphere_iff_norm, add_sub_cancel_left]
      exact hn z
    · rw [Manifold.eq_halfLineMk_zero_prod hp, h.2.2.2.2 z]
      refine Or.inl ?_
      rw [mem_sphere_zero_iff_norm]
      exact Circle.norm_coe z
  · rintro (hw | hw | hw)
    · refine ⟨W.outCollar (Manifold.halfLineMk 0, (⟨w, hw⟩ : Circle)),
        Or.inr ⟨_, h0, rfl⟩, h.2.2.2.2 _⟩
    · obtain ⟨z, rfl⟩ := hc (-1 / 2) w (mem_sphere_iff_norm.1 hw)
      exact ⟨W.inCollar (Manifold.halfLineMk 0, Sum.inl z), Or.inl ⟨_, h0, rfl⟩, h.2.2.1 z⟩
    · obtain ⟨z, rfl⟩ := hc (1 / 2) w (mem_sphere_iff_norm.1 hw)
      exact ⟨W.inCollar (Manifold.halfLineMk 0, Sum.inr z), Or.inl ⟨_, h0, rfl⟩, h.2.2.2.1 z⟩

/-- The three ends at the point `1`: in a model, the point `1` of the first incoming circle goes
to `-1 / 4`, on the circle about `-1 / 2`, the point `1` of the second incoming circle goes to
`3 / 4`, on the circle about `1 / 2`, and the point `1` of the outgoing circle goes to `1`. -/
theorem collar_one_of_isModel (h : pantsCobordism.IsModel W ι) :
    ι (W.inCollar (Manifold.halfLineMk 0, Sum.inl (1 : Circle))) = -1 / 4 ∧
      ι (W.inCollar (Manifold.halfLineMk 0, Sum.inr (1 : Circle))) = 3 / 4 ∧
      ι (W.outCollar (Manifold.halfLineMk 0, (1 : Circle))) = 1 := by
  refine ⟨(h.2.2.1 1).trans ?_, (h.2.2.2.1 1).trans ?_, (h.2.2.2.2 1).trans ?_⟩ <;>
    norm_num

/-- The three ends at the point `i`: in a model, the point `i` of the first incoming circle goes
to `-1 / 2 + i / 4`, that of the second to `1 / 2 + i / 4`, and that of the outgoing circle to
`i`: the circles are traced in the direction of the unit circle. -/
theorem collar_I_of_isModel (h : pantsCobordism.IsModel W ι) (z : Circle)
    (hz : (z : ℂ) = Complex.I) :
    ι (W.inCollar (Manifold.halfLineMk 0, Sum.inl z)) = -1 / 2 + Complex.I / 4 ∧
      ι (W.inCollar (Manifold.halfLineMk 0, Sum.inr z)) = 1 / 2 + Complex.I / 4 ∧
      ι (W.outCollar (Manifold.halfLineMk 0, z)) = Complex.I :=
  ⟨hz ▸ h.2.2.1 z, hz ▸ h.2.2.2.1 z, hz ▸ h.2.2.2.2 z⟩

/-- The orientations of the three boundary circles.  With the collar coordinate, which points
into the surface, in the first place, a model carries the collar of the two incoming circles to
the plane preserving orientation and the collar of the outgoing circle reversing it.  So, for
the boundary orientation of the pair of pants, outward normal first, the identifications of the
circles of the two holes reverse orientation and that of the unit circle preserves it. -/
theorem inCollar_preserves_outCollar_reverses_inward_normal_first_of_isModel
    (h : pantsCobordism.IsModel W ι) :
    (halfLine.prod (circle.sum circle).orientation).Preserves PlanarDomain.planeOrientation
        (ι ∘ W.inCollar) ∧
      (halfLine.prod circle.orientation).Reverses PlanarDomain.planeOrientation
        (ι ∘ W.outCollar) := by
  refine ⟨fun p => ?_, fun p => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (h.1.2.2.2 _) (W.preserves_inCollar p)
      ((h.1.2.1 _).mdifferentiableAt (by simp))
      (W.isLocalDiffeomorph_inCollar.mdifferentiable (by simp) p)
  · exact Manifold.Orientation.PreservesAt.comp
      ((Manifold.Orientation.preserves_neg_neg_iff.2 h.1.preserves) _) (W.reverses_outCollar p)
      ((h.1.2.1 _).mdifferentiableAt (by simp))
      (W.isLocalDiffeomorph_outCollar.mdifferentiable (by simp) p)

/-- The orientation of the pair of pants is that of the plane: the mirror image of a model, the
model followed by complex conjugation, does not embed the bordism in the plane preserving
orientation. -/
theorem not_isPlanarEmbedding_conj_of_isModel (h : pantsCobordism.IsModel W ι) :
    ¬ W.IsPlanarEmbedding fun x => (starRingEnd ℂ) (ι x) := by
  intro h'
  let x : W.carrier := W.outCollar (Manifold.halfLineMk 0, (1 : Circle))
  have h1 : W.orientation.PreservesAt (-PlanarDomain.planeOrientation)
      ((fun w : ℂ => (starRingEnd ℂ) w) ∘ ι) x :=
    Manifold.Orientation.PreservesAt.comp (PlanarDomain.preservesAt_neg_conj (ι x))
      (h.1.2.2.2 x) Complex.conjCLE.differentiableAt.mdifferentiableAt
      ((h.1.2.1 x).mdifferentiableAt (by simp))
  exact (h'.2.2.2 x).not_neg h1

/-! ### The class -/

/-- The pair of pants cobordism is the class of a bordism with the model: a bordism with the
model exists, so the definition picks one. -/
theorem exists_isModel_mk_eq_pantsCobordism :
    ∃ (W : BordismB (circle.sum circle) circle) (ι : W.carrier → ℂ),
      pantsCobordism.IsModel W ι ∧ Hom.mk W = pantsCobordism := by
  obtain ⟨ι, h⟩ := exists_isModel_pants
  have hex : ∃ (W : BordismB (circle.sum circle) circle) (ι : W.carrier → ℂ),
      pantsCobordism.IsModel W ι := ⟨pants, ι, h⟩
  obtain ⟨ι₀, h₀⟩ := Classical.choose_spec hex
  exact ⟨_, ι₀, h₀, by rw [pantsCobordism, dif_pos hex]⟩

/-- Every bordism with the model represents the pair of pants cobordism: the bordism that the
definition picks does not matter, nor do the collars. -/
theorem mk_eq_pantsCobordism (h : pantsCobordism.IsModel W ι) : Hom.mk W = pantsCobordism := by
  obtain ⟨W₀, ι₀, h₀, hW₀⟩ := exists_isModel_mk_eq_pantsCobordism
  rw [← hW₀]
  refine Hom.mk_eq_mk (h.1.equiv_of_boundary h₀.1 (h.2.1.trans h₀.2.1.symm) ?_
    fun z => (h.2.2.2.2 z).trans (h₀.2.2.2.2 z).symm)
  rintro (z | z)
  · exact (h.2.2.1 z).trans (h₀.2.2.1 z).symm
  · exact (h.2.2.2.1 z).trans (h₀.2.2.2.1 z).symm

/-- The bordisms that represent the pair of pants cobordism are exactly the bordisms with the
model. -/
theorem mk_eq_pantsCobordism_iff :
    Hom.mk W = pantsCobordism ↔ ∃ ι : W.carrier → ℂ, pantsCobordism.IsModel W ι := by
  refine ⟨fun h => ?_, fun ⟨ι, h⟩ => mk_eq_pantsCobordism h⟩
  obtain ⟨W₀, ι₀, h₀, hW₀⟩ := exists_isModel_mk_eq_pantsCobordism
  obtain ⟨ψ, hψ, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩ := Hom.mk_eq_mk_iff.1 (h.trans hW₀.symm)
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by simp [Manifold.halfLineMk]
  refine ⟨ι₀ ∘ ψ, h₀.1.comp_diffeomorph ψ hψ, ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩
  · exact (ψ.surjective.range_comp ι₀).trans h₀.2.1
  · exact (congrArg ι₀ (hin (Manifold.halfLineMk 0, Sum.inl z) (h0.trans_lt hε))).trans
      (h₀.2.2.1 z)
  · exact (congrArg ι₀ (hin (Manifold.halfLineMk 0, Sum.inr z) (h0.trans_lt hε))).trans
      (h₀.2.2.2.1 z)
  · exact (congrArg ι₀ (hout (Manifold.halfLineMk 0, z) (h0.trans_lt hδ))).trans (h₀.2.2.2.2 z)

/-- The pair of pants cobordism is the class of the pair of pants of the library. -/
theorem pantsCobordism_eq_mk_pants : pantsCobordism = Hom.mk pants := by
  obtain ⟨ι, h⟩ := exists_isModel_pants
  exact (mk_eq_pantsCobordism h).symm

/-- The closed unit disc of the plane with the open discs of radius `1 / 12` about `-1 / 4` and
`1 / 4` removed, a bordism built by hand on a subset of the plane, represents the pair of pants
cobordism. -/
theorem mk_planarPants_eq_pantsCobordism : Hom.mk planarPants = pantsCobordism := by
  have h : IsStandardPants planarPants planarPantsVal :=
    ⟨⟨injective_planarPantsVal, contMDiff_planarPantsVal, contMDiffAt_of_planarPantsVal_comp,
      preserves_planarPantsVal⟩, range_planarPantsVal, planarPantsVal_inCollar_inl,
      planarPantsVal_inCollar_inr, planarPantsVal_outCollar⟩
  obtain ⟨ι', h'⟩ := exists_isModel_of_isStandardPants h
  exact mk_eq_pantsCobordism h'

/-- Two bordisms with the model differ by an orientation-preserving diffeomorphism which
commutes with the maps to the plane, hence with the identifications of the three boundary
circles. -/
theorem exists_diffeomorph_of_isModel (h : pantsCobordism.IsModel W ι)
    (h' : pantsCobordism.IsModel W' ι') :
    ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ W'.carrier,
      W.orientation.Preserves W'.orientation ψ ∧ ∀ x, ι' (ψ x) = ι x :=
  h.1.exists_diffeomorph h'.1 (h.2.1.trans h'.2.1.symm)

/-- The class is taken up to orientation-preserving diffeomorphisms compatible with the
boundary identifications: a bordism that receives, from a bordism with the model, an
orientation-preserving diffeomorphism which carries incoming end to incoming end and outgoing
end to outgoing end represents the pair of pants cobordism, whatever its collars. -/
theorem mk_eq_pantsCobordism_of_diffeomorph (h : pantsCobordism.IsModel W ι)
    (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ W'.carrier)
    (hψ : W.orientation.Preserves W'.orientation ψ)
    (hin : ∀ x, ψ (W.inCollar (Manifold.halfLineMk 0, x)) =
      W'.inCollar (Manifold.halfLineMk 0, x))
    (hout : ∀ y, ψ (W.outCollar (Manifold.halfLineMk 0, y)) =
      W'.outCollar (Manifold.halfLineMk 0, y)) : Hom.mk W' = pantsCobordism :=
  (Hom.mk_eq_mk (equiv_of_boundary ψ hψ hin hout)).symm.trans (mk_eq_pantsCobordism h)

/-! ### Other morphisms from two circles to one circle -/

section NonExamples

open CategoryTheory MonoidalCategory

/-- The disjoint union of a cylinder and a cap, a bordism from two circles to one circle, does
not represent the pair of pants cobordism: it is not connected. -/
theorem mk_cylinder_sum_cap_ne_pantsCobordism :
    Hom.mk (((cylinder circle).sum cap).relabelOut (ClosedOrientedManifold.sumEmpty circle)
      (ClosedOrientedManifold.preserves_sumEmpty circle)) ≠ pantsCobordism := by
  intro h
  obtain ⟨ι, hι⟩ := mk_eq_pantsCobordism_iff.1 h
  have hc : ConnectedSpace ((cylinder circle).carrier ⊕ cap.carrier) :=
    connectedSpace_of_isModel hι
  have h1 : Nonempty (cylinder circle).carrier :=
    ⟨(cylinder circle).inCollar (Manifold.halfLineMk 0, (1 : Circle))⟩
  have h2 : Nonempty cap.carrier := ⟨cap.inCollar (Manifold.halfLineMk 0, (1 : Circle))⟩
  exact not_connectedSpace_sum _ _ hc

/-- The pair of pants cobordism followed by a handle, the reversed pair of pants followed by the
pair of pants, is not the pair of pants cobordism. -/
theorem pantsCobordism_comp_handle_ne :
    ((pantsCobordism : circle ⊗ circle ⟶ circle) ≫
        ((Hom.mk copants : circle ⟶ circle ⊗ circle) ≫
          (Hom.mk pants : circle ⊗ circle ⟶ circle) : circle ⟶ circle) :
        circle ⊗ circle ⟶ circle) ≠
      pantsCobordism := by
  rw [pantsCobordism_eq_mk_pants]
  exact mk_pants_comp_handle_ne

end NonExamples

/-! ### The relations -/

section Relations

open CategoryTheory MonoidalCategory

/-- Commutativity: the braiding of two circles followed by the pair of pants cobordism is the
pair of pants cobordism. -/
theorem braiding_hom_comp_pantsCobordism :
    (β_ circle circle).hom ≫ (pantsCobordism : circle ⊗ circle ⟶ circle) = pantsCobordism := by
  rw [pantsCobordism_eq_mk_pants]
  exact braiding_hom_comp_mk_pants

/-- The unit law: the disc on the first leg, followed by the pair of pants cobordism, is the
left unit isomorphism of the circle, the class of a cylinder. -/
theorem mk_disc_whiskerRight_comp_pantsCobordism :
    ((Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ▷ circle) ≫
      (pantsCobordism : circle ⊗ circle ⟶ circle) = (λ_ circle).hom := by
  rw [pantsCobordism_eq_mk_pants]
  exact mk_disc_whiskerRight_comp_mk_pants

/-- Associativity: multiplying the first two of three circles and then the result with the
third is, up to the associativity isomorphism, multiplying the last two and then the first with
the result. -/
theorem pantsCobordism_whiskerRight_comp_pantsCobordism :
    ((pantsCobordism : circle ⊗ circle ⟶ circle) ▷ circle) ≫
        (pantsCobordism : circle ⊗ circle ⟶ circle) =
      (α_ circle circle circle).hom ≫ (circle ◁ (pantsCobordism : circle ⊗ circle ⟶ circle)) ≫
        (pantsCobordism : circle ⊗ circle ⟶ circle) := by
  rw [pantsCobordism_eq_mk_pants]
  exact mk_pants_whiskerRight_comp_mk_pants

end Relations

/-! ### The upside-down pair of pants -/

section Reverse

open CategoryTheory MonoidalCategory

/-- The upside-down pair of pants: the reverse of a bordism with the model is a bordism from one
circle to two whose orientation the map to the plane reverses; the unit circle is its incoming
circle, through `z ↦ z`, and the circles of the two holes are its first and its second outgoing
circle, through `z ↦ -1 / 2 + z / 4` and `z ↦ 1 / 2 + z / 4`. -/
theorem reverse_of_isModel (h : pantsCobordism.IsModel W ι) :
    W.reverse.orientation.Reverses PlanarDomain.planeOrientation ι ∧
      (∀ z : Circle, ι (W.reverse.inCollar (Manifold.halfLineMk 0, z)) = z) ∧
      (∀ z : Circle,
        ι (W.reverse.outCollar (Manifold.halfLineMk 0, Sum.inl z)) = -1 / 2 + z / 4) ∧
      ∀ z : Circle, ι (W.reverse.outCollar (Manifold.halfLineMk 0, Sum.inr z)) = 1 / 2 + z / 4 :=
  ⟨Manifold.Orientation.preserves_neg_neg_iff.2 h.1.preserves, h.2.2.2.2, h.2.2.1, h.2.2.2.1⟩

/-- The upside-down pair of pants is the pair of pants with the reversed orientation: the mirror
image of a model embeds the reversed bordism in the plane preserving orientation. -/
theorem isPlanarEmbedding_conj_reverse_of_isModel (h : pantsCobordism.IsModel W ι) :
    W.reverse.IsPlanarEmbedding fun x => (starRingEnd ℂ) (ι x) :=
  h.1.reverse_conj

/-- The reverse of a bordism with the model represents the class of the reversed pair of pants
of the library. -/
theorem mk_reverse_eq_mk_copants (h : pantsCobordism.IsModel W ι) :
    Hom.mk W.reverse = Hom.mk copants :=
  Hom.mk_eq_mk
    (equiv_pants_of_isPlanarEmbedding_quarter h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).reverse

/-- The Frobenius relation: the pair of pants cobordism followed by the upside-down pair of
pants is the upside-down pair of pants on the second of two circles followed, up to the
associativity isomorphism, by the pair of pants cobordism on the first two of the three
resulting circles. -/
theorem pantsCobordism_comp_mk_reverse (h : pantsCobordism.IsModel W ι) :
    (pantsCobordism : circle ⊗ circle ⟶ circle) ≫
        (Hom.mk W.reverse : circle ⟶ circle ⊗ circle) =
      (circle ◁ (Hom.mk W.reverse : circle ⟶ circle ⊗ circle)) ≫
        (α_ circle circle circle).inv ≫ ((pantsCobordism : circle ⊗ circle ⟶ circle) ▷ circle) := by
  rw [pantsCobordism_eq_mk_pants, mk_reverse_eq_mk_copants h]
  exact mk_pants_comp_mk_copants

end Reverse

end BordismB.PantsCobordismSanity
