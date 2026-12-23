/-
Tests for the disc and the pair of pants.
-/
import Canon.Bordism.TwoDim
import Canon.Bordism.Cylinder
import Canon.Bordism.SumDiffeomorph
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.Bordism.DisjointUnion
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Dagger
import Canon.Lemmas.Bordism.Generation
import Canon.Lemmas.Bordism.PantsAssoc
import Canon.Lemmas.Bordism.PantsComm
import Canon.Lemmas.Bordism.PantsFrobenius
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Topology.UnitInterval
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Tests for `Canon.Bordism.TwoDim`

The disc: it has the standard disc model, and every bordism with this model is equivalent to it,
so the bordism that the definition picks does not matter up to equivalence; the closed unit disc
of the plane, built by hand, is one; the disc is homeomorphic to the closed unit disc, hence
contractible and connected; its boundary is the unit circle, traced once counterclockwise by the
end of the collar; the disjoint union of a disc and a sphere, another bordism from the empty
manifold to the circle, is not equivalent to the disc.

The pair of pants: the same tests, with the closed unit disc with two holes; the disjoint union
of a cylinder and a cap, another bordism from two circles to one circle, is not equivalent to
the pair of pants.

The cap and the reversed pair of pants: they are the disc and the pair of pants with the
opposite orientation and with the roles of the ends exchanged, connected, and not equivalent to
the disjoint unions of a cap and a sphere, and of a cylinder and a disc.  They have the standard
models read backwards: the reverse of the cap is a standard disc and the reverse of the reversed
pair of pants is a standard pair of pants, under maps that reverse their orientations and carry
their collars to the radial collars; every bordism whose reverse has the model is equivalent to
them.  In every standard model of the disc, the end of the incoming collar of the cap traces
the unit circle from the point `1`; in every standard model of the pair of pants, the unit
circle is the incoming end of the reversed pair of pants and the circles of the holes about
`-1 / 4` and `1 / 4` are its first and its second outgoing end.

The relations: in the symmetric monoidal category of closed oriented one-manifolds and classes
of bordisms, the pair of pants is an associative and commutative product on the circle with the
disc as unit, the reversed pair of pants is a coassociative and cocommutative coproduct with the
cap as counit, and the two satisfy the Frobenius relation.

Generation: every morphism of that category is obtained from the disc, the cap, the pair of
pants, the reversed pair of pants and the classes of the mapping cylinders of
orientation-preserving diffeomorphisms by composing and tensoring.
-/

namespace BordismB.TwoDimSanity

open scoped Manifold ContDiff
open Set

/-! ### Planar embeddings -/

/-- A planar embedding is a homeomorphism onto its image. -/
theorem nonempty_homeomorph_range {M N : ClosedOrientedManifold 1} {W : BordismB M N}
    {ι : W.carrier → ℂ} (h : W.IsPlanarEmbedding ι) : Nonempty (W.carrier ≃ₜ range ι) :=
  ⟨h.isEmbedding.toHomeomorph⟩

/-- Two bordisms with planar embeddings that have the same image and the same collars are
equivalent. -/
theorem equiv_of_isPlanarEmbedding {M N : ClosedOrientedManifold 1} {W W' : BordismB M N}
    {ι : W.carrier → ℂ} {ι' : W'.carrier → ℂ} (h : W.IsPlanarEmbedding ι)
    (h' : W'.IsPlanarEmbedding ι') (hrange : range ι = range ι')
    (hin : ∀ p, ι (W.inCollar p) = ι' (W'.inCollar p))
    (hout : ∀ p, ι (W.outCollar p) = ι' (W'.outCollar p)) : W.Equiv W' :=
  h.equiv h' hrange hin hout

/-! ### The disc -/

/-- The disc has the standard disc model. -/
theorem exists_isStandardDisc_disc : ∃ ι : disc.carrier → ℂ, IsStandardDisc disc ι :=
  disc_spec

/-- Every bordism with the standard disc model is equivalent to the disc. -/
theorem equiv_disc_of_isStandardDisc {W : BordismB (ClosedOrientedManifold.empty 1) circle}
    {ι : W.carrier → ℂ} (h : IsStandardDisc W ι) : W.Equiv disc :=
  h.equiv_disc

/-- The closed unit disc of the plane, with its inclusion, is a standard disc. -/
theorem isStandardDisc_planarDisc : IsStandardDisc planarDisc planarDiscVal :=
  ⟨⟨injective_planarDiscVal, contMDiff_planarDiscVal, contMDiffAt_of_planarDiscVal_comp,
    preserves_planarDiscVal⟩, range_planarDiscVal, planarDiscVal_outCollar⟩

/-- The closed unit disc of the plane is equivalent to the disc. -/
theorem planarDisc_equiv_disc : planarDisc.Equiv disc :=
  isStandardDisc_planarDisc.equiv_disc

/-- The hand-built disc is a model of the notion: the closed unit disc of the plane, with its
inclusion and its radial collar running inwards from the unit circle, is a standard disc, and it
is equivalent to the disc. -/
theorem isStandardDisc_planarDisc_and_equiv :
    IsStandardDisc planarDisc planarDiscVal ∧ planarDisc.Equiv disc :=
  ⟨isStandardDisc_planarDisc, planarDisc_equiv_disc⟩

/-- The disc is homeomorphic to the closed unit disc of the plane. -/
theorem nonempty_homeomorph_disc : Nonempty (disc.carrier ≃ₜ Metric.closedBall (0 : ℂ) 1) := by
  obtain ⟨ι, h⟩ := disc_spec
  exact ⟨h.1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr h.2.1)⟩

/-- The disc is contractible. -/
theorem contractibleSpace_disc : ContractibleSpace disc.carrier := by
  obtain ⟨e⟩ := nonempty_homeomorph_disc
  have := Metric.contractibleSpace_closedBall (x := (0 : ℂ)) zero_le_one
  exact e.contractibleSpace

/-- The disc is connected. -/
theorem connectedSpace_disc : ConnectedSpace disc.carrier :=
  BordismB.connectedSpace_disc

/-- The end of the collar of the disc traces the unit circle once: in a standard model, the
point at height `0` over `w` is `w`. -/
theorem exists_disc_outCollar_zero : ∃ ι : disc.carrier → ℂ, IsStandardDisc disc ι ∧
    ∀ w : Circle, ι (disc.outCollar (Manifold.halfLineMk 0, w)) = w := by
  obtain ⟨ι, h⟩ := disc_spec
  refine ⟨ι, h, fun w => (h.2.2 (Manifold.halfLineMk 0, w)).trans ?_⟩
  simp [Manifold.halfLineMk]

/-- In a standard model, the boundary of the disc is the unit circle. -/
theorem exists_image_boundary_disc : ∃ ι : disc.carrier → ℂ, IsStandardDisc disc ι ∧
    ι '' (𝓡∂ 2).boundary disc.carrier = Metric.sphere 0 1 := by
  obtain ⟨ι, h⟩ := disc_spec
  refine ⟨ι, h, ?_⟩
  have hin : disc.inCollar '' {p | p.1.1 0 = 0} = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro _ ⟨p, -⟩
    exact isEmptyElim p.2
  rw [disc.boundary_eq, hin, Set.empty_union, Set.image_image]
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp0 : p.1.1 0 = 0 := hp
    have hval := h.2.2 p
    rw [hp0] at hval
    change ι (disc.outCollar p) ∈ Metric.sphere 0 1
    rw [hval]
    have hn := Circle.norm_coe (show Circle from p.2)
    simpa using hn
  · intro hz
    let w : Circle := ⟨z, hz⟩
    refine ⟨(Manifold.halfLineMk 0, w), ?_, (h.2.2 (Manifold.halfLineMk 0, w)).trans ?_⟩
    · simp [Manifold.halfLineMk]
    · simp [Manifold.halfLineMk, w]

/-- The disjoint union of a disc and a sphere, a bordism from the empty manifold to the circle,
is not equivalent to the disc. -/
theorem not_equiv_disc_sum_sphere :
    ¬ (((disc.sum (sphere 1)).relabelOut (ClosedOrientedManifold.sumEmpty circle)
      (ClosedOrientedManifold.preserves_sumEmpty circle)).relabelIn
        (ClosedOrientedManifold.sumEmpty (ClosedOrientedManifold.empty 1)).symm
        (fun x => isEmptyElim x)).Equiv disc := by
  rintro ⟨ψ, -⟩
  have := BordismB.connectedSpace_disc
  have hc : ConnectedSpace (disc.carrier ⊕ (sphere 1).carrier) :=
    ψ.symm.surjective.connectedSpace ψ.symm.continuous
  have h1 : Nonempty disc.carrier := inferInstance
  exact not_connectedSpace_sum _ _ hc

/-! ### The cap -/

/-- The cap is the disc with the opposite orientation. -/
theorem cap_orientation : cap.orientation = -disc.orientation :=
  rfl

/-- The incoming collar of the cap is the outgoing collar of the disc. -/
theorem cap_inCollar : cap.inCollar = disc.outCollar :=
  rfl

/-- The cap is connected. -/
theorem connectedSpace_cap : ConnectedSpace cap.carrier :=
  BordismB.connectedSpace_cap

/-- The standard model of the disc reverses the orientation of the cap. -/
theorem exists_reverses_cap : ∃ ι : cap.carrier → ℂ,
    cap.orientation.Reverses PlanarDomain.planeOrientation ι ∧
      range ι = Metric.closedBall 0 1 := by
  obtain ⟨ι, h⟩ := disc_spec
  exact ⟨ι, Manifold.Orientation.preserves_neg_neg_iff.2 h.1.preserves, h.2.1⟩

/-- The cap in the planar model of the disc.  Every standard model of the disc reverses the
orientation of the cap, and the end of the incoming collar of the cap traces the unit circle
once, from the point `1`: the point at height `0` over `w` is `w`. -/
theorem cap_inCollar_zero_of_isStandardDisc {ι : disc.carrier → ℂ} (h : IsStandardDisc disc ι) :
    cap.orientation.Reverses PlanarDomain.planeOrientation ι ∧
      ∀ w : Circle, ι (cap.inCollar (Manifold.halfLineMk 0, w)) = w := by
  refine ⟨Manifold.Orientation.preserves_neg_neg_iff.2 h.1.preserves,
    fun w => (h.2.2 (Manifold.halfLineMk 0, w)).trans ?_⟩
  simp [Manifold.halfLineMk]

/-- The cap is the reverse of the disc: the two definitions pick the same bordism with the
standard disc model. -/
theorem cap_eq_reverse_disc : cap = disc.reverse :=
  rfl

/-- The cap has the standard disc model read backwards: for some map `ι` the reverse of the cap
is a standard disc, `ι` reverses the orientation of the cap, and the incoming collar of the cap
is the radial collar of the unit disc, the point at height `t` over `w` going to
`(1 - arctan t / π) w`. -/
theorem exists_isStandardDisc_reverse_cap : ∃ ι : cap.carrier → ℂ,
    IsStandardDisc cap.reverse ι ∧ cap.orientation.Reverses PlanarDomain.planeOrientation ι ∧
      ∀ p : EuclideanHalfSpace 1 × Circle,
        ι (cap.inCollar p) = ((1 - Real.arctan (p.1.1 0) / Real.pi : ℝ) : ℂ) * (p.2 : ℂ) := by
  obtain ⟨ι, h⟩ := disc_spec
  refine ⟨ι, ?_, Manifold.Orientation.preserves_neg_neg_iff.2 h.1.preserves, h.2.2⟩
  have e : cap.reverse.orientation = disc.orientation :=
    Manifold.Orientation.neg_neg _
  exact ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, e ▸ h.1.preserves⟩, h.2.1, h.2.2⟩

/-- A bordism from the circle to the empty manifold whose reverse is a standard disc is
equivalent to the cap: which bordism with the model the definition picks does not matter up to
equivalence. -/
theorem equiv_cap_of_isStandardDisc_reverse
    {W : BordismB circle (ClosedOrientedManifold.empty 1)} {ι : W.carrier → ℂ}
    (h : IsStandardDisc W.reverse ι) : W.Equiv cap :=
  reverse_equiv_reverse_iff.1 ((reverse_reverse disc).symm ▸ h.equiv_disc)

/-- The disjoint union of a cap and a sphere, a bordism from the circle to the empty manifold,
is not equivalent to the cap. -/
theorem not_equiv_cap_sum_sphere :
    ¬ (((cap.sum (sphere 1)).relabelIn (ClosedOrientedManifold.sumEmpty circle).symm
      (preserves_symm (ClosedOrientedManifold.sumEmpty circle)
        (ClosedOrientedManifold.preserves_sumEmpty circle))).relabelOut
        (ClosedOrientedManifold.sumEmpty (ClosedOrientedManifold.empty 1))
        (ClosedOrientedManifold.preserves_sumEmpty (ClosedOrientedManifold.empty 1))).Equiv
      cap := by
  rintro ⟨ψ, -⟩
  have := BordismB.connectedSpace_cap
  have hc : ConnectedSpace (cap.carrier ⊕ (sphere 1).carrier) :=
    ψ.symm.surjective.connectedSpace ψ.symm.continuous
  have h1 : Nonempty cap.carrier := inferInstance
  exact not_connectedSpace_sum _ _ hc

/-! ### The pair of pants -/

/-- The pair of pants has the standard pair of pants model. -/
theorem exists_isStandardPants_pants : ∃ ι : pants.carrier → ℂ, IsStandardPants pants ι :=
  pants_spec

/-- Every bordism with the standard pair of pants model is equivalent to the pair of pants. -/
theorem equiv_pants_of_isStandardPants {W : BordismB (circle.sum circle) circle}
    {ι : W.carrier → ℂ} (h : IsStandardPants W ι) : W.Equiv pants :=
  h.equiv_pants

/-- The closed unit disc of the plane with two holes, with its inclusion, is a standard pair of
pants. -/
theorem isStandardPants_planarPants : IsStandardPants planarPants planarPantsVal :=
  ⟨⟨injective_planarPantsVal, contMDiff_planarPantsVal, contMDiffAt_of_planarPantsVal_comp,
    preserves_planarPantsVal⟩, range_planarPantsVal, planarPantsVal_inCollar_inl,
    planarPantsVal_inCollar_inr, planarPantsVal_outCollar⟩

/-- The closed unit disc of the plane with two holes is equivalent to the pair of pants. -/
theorem planarPants_equiv_pants : planarPants.Equiv pants :=
  isStandardPants_planarPants.equiv_pants

/-- The hand-built pair of pants is a model of the notion: the closed unit disc of the plane with
two holes, with its inclusion and its radial collars, is a standard pair of pants, and it is
equivalent to the pair of pants. -/
theorem isStandardPants_planarPants_and_equiv :
    IsStandardPants planarPants planarPantsVal ∧ planarPants.Equiv pants :=
  ⟨isStandardPants_planarPants, planarPants_equiv_pants⟩

/-- The pair of pants is homeomorphic to the closed unit disc of the plane with the open discs
of radius `1 / 12` about `-1 / 4` and `1 / 4` removed. -/
theorem nonempty_homeomorph_pants : Nonempty
    (pants.carrier ≃ₜ {z : ℂ | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + 1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖}) := by
  obtain ⟨ι, h⟩ := pants_spec
  exact ⟨h.1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr h.2.1)⟩

/-- The pair of pants is connected. -/
theorem connectedSpace_pants : ConnectedSpace pants.carrier :=
  BordismB.connectedSpace_pants

/-- The ends of the collars of the pair of pants trace the three boundary circles once: in a
standard model, the points at height `0` over `w` are `-1 / 4 + w / 12` on the first incoming
circle, `1 / 4 + w / 12` on the second, and `w` on the outgoing circle. -/
theorem exists_pants_collar_zero : ∃ ι : pants.carrier → ℂ, IsStandardPants pants ι ∧
    (∀ w : Circle, ι (pants.inCollar (Manifold.halfLineMk 0, Sum.inl w)) = -1 / 4 + w / 12) ∧
    (∀ w : Circle, ι (pants.inCollar (Manifold.halfLineMk 0, Sum.inr w)) = 1 / 4 + w / 12) ∧
    ∀ w : Circle, ι (pants.outCollar (Manifold.halfLineMk 0, w)) = w := by
  obtain ⟨ι, h⟩ := pants_spec
  refine ⟨ι, h, fun w => (h.2.2.1 (Manifold.halfLineMk 0, w)).trans ?_,
    fun w => (h.2.2.2.1 (Manifold.halfLineMk 0, w)).trans ?_,
    fun w => (h.2.2.2.2 (Manifold.halfLineMk 0, w)).trans ?_⟩
  · simp [Manifold.halfLineMk, div_eq_inv_mul]
  · simp [Manifold.halfLineMk, div_eq_inv_mul]
  · simp [Manifold.halfLineMk]

/-- The disjoint union of a cylinder and a cap, a bordism from two circles to one circle, is not
equivalent to the pair of pants. -/
theorem not_equiv_cylinder_sum_cap :
    ¬ (((cylinder circle).sum cap).relabelOut (ClosedOrientedManifold.sumEmpty circle)
      (ClosedOrientedManifold.preserves_sumEmpty circle)).Equiv pants := by
  rintro ⟨ψ, -⟩
  have := BordismB.connectedSpace_pants
  have hc : ConnectedSpace ((cylinder circle).carrier ⊕ cap.carrier) :=
    ψ.symm.surjective.connectedSpace ψ.symm.continuous
  have h1 : Nonempty (cylinder circle).carrier :=
    ⟨(cylinder circle).inCollar (Manifold.halfLineMk 0, (1 : Circle))⟩
  have h2 : Nonempty cap.carrier := ⟨cap.inCollar (Manifold.halfLineMk 0, (1 : Circle))⟩
  exact not_connectedSpace_sum _ _ hc

/-! ### The reversed pair of pants -/

/-- The reversed pair of pants is the pair of pants with the opposite orientation. -/
theorem copants_orientation : copants.orientation = -pants.orientation :=
  rfl

/-- The incoming collar of the reversed pair of pants is the outgoing collar of the pair of
pants. -/
theorem copants_inCollar : copants.inCollar = pants.outCollar :=
  rfl

/-- The outgoing collar of the reversed pair of pants is the incoming collar of the pair of
pants. -/
theorem copants_outCollar : copants.outCollar = pants.inCollar :=
  rfl

/-- The reversed pair of pants is connected. -/
theorem connectedSpace_copants : ConnectedSpace copants.carrier :=
  BordismB.connectedSpace_copants

/-- The reversed pair of pants in the planar model of the pair of pants.  Every standard model
of the pair of pants reverses the orientation of the reversed pair of pants; the unit circle is
its incoming end, and the circles of the holes about `-1 / 4` and `1 / 4` are its first and its
second outgoing end, in this order, all with the radial collars of the pair of pants. -/
theorem copants_collar_of_isStandardPants {ι : pants.carrier → ℂ} (h : IsStandardPants pants ι) :
    copants.orientation.Reverses PlanarDomain.planeOrientation ι ∧
      (∀ p : EuclideanHalfSpace 1 × Circle, ι (copants.inCollar p) =
        ((1 - Real.arctan (p.1.1 0) / Real.pi : ℝ) : ℂ) * (p.2 : ℂ)) ∧
      (∀ p : EuclideanHalfSpace 1 × Circle, ι (copants.outCollar (p.1, Sum.inl p.2)) =
        -1 / 4 + (((1 + Real.arctan (p.1.1 0) / Real.pi) / 12 : ℝ) : ℂ) * (p.2 : ℂ)) ∧
      ∀ p : EuclideanHalfSpace 1 × Circle, ι (copants.outCollar (p.1, Sum.inr p.2)) =
        1 / 4 + (((1 + Real.arctan (p.1.1 0) / Real.pi) / 12 : ℝ) : ℂ) * (p.2 : ℂ) :=
  ⟨Manifold.Orientation.preserves_neg_neg_iff.2 h.1.preserves, h.2.2.2.2, h.2.2.1, h.2.2.2.1⟩

/-- The reversed pair of pants is the reverse of the pair of pants: the two definitions pick the
same bordism with the standard pair of pants model. -/
theorem copants_eq_reverse_pants : copants = pants.reverse :=
  rfl

/-- The reversed pair of pants has the standard pair of pants model read backwards: for some map
`ι` the reverse of the reversed pair of pants is a standard pair of pants, `ι` reverses the
orientation of the reversed pair of pants, its incoming collar is the radial collar of the unit
circle, the point at height `t` over `w` going to `(1 - arctan t / π) w`, and its outgoing
collars are the radial collars of the holes about `-1 / 4` and `1 / 4`, in this order. -/
theorem exists_isStandardPants_reverse_copants : ∃ ι : copants.carrier → ℂ,
    IsStandardPants copants.reverse ι ∧
      copants.orientation.Reverses PlanarDomain.planeOrientation ι ∧
      (∀ p : EuclideanHalfSpace 1 × Circle, ι (copants.inCollar p) =
        ((1 - Real.arctan (p.1.1 0) / Real.pi : ℝ) : ℂ) * (p.2 : ℂ)) ∧
      (∀ p : EuclideanHalfSpace 1 × Circle, ι (copants.outCollar (p.1, Sum.inl p.2)) =
        -1 / 4 + (((1 + Real.arctan (p.1.1 0) / Real.pi) / 12 : ℝ) : ℂ) * (p.2 : ℂ)) ∧
      ∀ p : EuclideanHalfSpace 1 × Circle, ι (copants.outCollar (p.1, Sum.inr p.2)) =
        1 / 4 + (((1 + Real.arctan (p.1.1 0) / Real.pi) / 12 : ℝ) : ℂ) * (p.2 : ℂ) := by
  obtain ⟨ι, h⟩ := pants_spec
  refine ⟨ι, ?_, Manifold.Orientation.preserves_neg_neg_iff.2 h.1.preserves, h.2.2.2.2,
    h.2.2.1, h.2.2.2.1⟩
  have e : copants.reverse.orientation = pants.orientation :=
    Manifold.Orientation.neg_neg _
  exact ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, e ▸ h.1.preserves⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- A bordism from one circle to two circles whose reverse is a standard pair of pants is
equivalent to the reversed pair of pants: which bordism with the model the definition picks
does not matter up to equivalence. -/
theorem equiv_copants_of_isStandardPants_reverse {W : BordismB circle (circle.sum circle)}
    {ι : W.carrier → ℂ} (h : IsStandardPants W.reverse ι) : W.Equiv copants :=
  reverse_equiv_reverse_iff.1 ((reverse_reverse pants).symm ▸ h.equiv_pants)

/-- The disjoint union of a cylinder and a disc, a bordism from one circle to two circles, is
not equivalent to the reversed pair of pants. -/
theorem not_equiv_cylinder_sum_disc :
    ¬ (((cylinder circle).sum disc).relabelIn (ClosedOrientedManifold.sumEmpty circle).symm
      (preserves_symm (ClosedOrientedManifold.sumEmpty circle)
        (ClosedOrientedManifold.preserves_sumEmpty circle))).Equiv copants := by
  rintro ⟨ψ, -⟩
  have := BordismB.connectedSpace_copants
  have hc : ConnectedSpace ((cylinder circle).carrier ⊕ disc.carrier) :=
    ψ.symm.surjective.connectedSpace ψ.symm.continuous
  have h1 : Nonempty (cylinder circle).carrier :=
    ⟨(cylinder circle).inCollar (Manifold.halfLineMk 0, (1 : Circle))⟩
  have h2 : Nonempty disc.carrier := ⟨disc.outCollar (Manifold.halfLineMk 0, (1 : Circle))⟩
  exact not_connectedSpace_sum _ _ hc

/-! ### The relations between the disc, the pair of pants and their reverses -/

section Relations

open CategoryTheory MonoidalCategory

/-- The left unit law: the disc glued to the first leg of the pair of pants is the cylinder, the
left unit isomorphism of the circle in the bordism category. -/
theorem mk_disc_whiskerRight_comp_mk_pants :
    ((Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ▷ circle) ≫
      (Hom.mk pants : circle ⊗ circle ⟶ circle) = (λ_ circle).hom :=
  BordismB.mk_disc_whiskerRight_comp_mk_pants

/-- The right unit law: the disc glued to the second leg of the pair of pants is the cylinder,
the right unit isomorphism of the circle in the bordism category. -/
theorem whiskerLeft_mk_disc_comp_mk_pants :
    (circle ◁ (Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle)) ≫
      (Hom.mk pants : circle ⊗ circle ⟶ circle) = (ρ_ circle).hom :=
  BordismB.whiskerLeft_mk_disc_comp_mk_pants

/-- Associativity: gluing a pair of pants to the first leg of a pair of pants gives the same
class as gluing it to the second leg. -/
theorem mk_pants_whiskerRight_comp_mk_pants :
    ((Hom.mk pants : circle ⊗ circle ⟶ circle) ▷ circle) ≫
        (Hom.mk pants : circle ⊗ circle ⟶ circle) =
      (α_ circle circle circle).hom ≫ (circle ◁ (Hom.mk pants : circle ⊗ circle ⟶ circle)) ≫
        (Hom.mk pants : circle ⊗ circle ⟶ circle) :=
  BordismB.mk_pants_whiskerRight_comp_mk_pants

/-- Commutativity: exchanging the two legs of the pair of pants does not change its class. -/
theorem braiding_hom_comp_mk_pants :
    (β_ circle circle).hom ≫ (Hom.mk pants : circle ⊗ circle ⟶ circle) = Hom.mk pants :=
  BordismB.braiding_hom_comp_mk_pants

/-- The left counit law: the cap glued to the first outgoing circle of the reversed pair of
pants is the cylinder. -/
theorem mk_copants_comp_mk_cap_whiskerRight :
    ((Hom.mk copants : circle ⟶ circle ⊗ circle) ≫
        (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)) ▷ circle :
      circle ⟶ 𝟙_ (ClosedOrientedManifold 1) ⊗ circle) = (λ_ circle).inv :=
  BordismB.mk_copants_comp_mk_cap_whiskerRight

/-- The right counit law: the cap glued to the second outgoing circle of the reversed pair of
pants is the cylinder. -/
theorem mk_copants_comp_whiskerLeft_mk_cap :
    ((Hom.mk copants : circle ⟶ circle ⊗ circle) ≫
        circle ◁ (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)) :
      circle ⟶ circle ⊗ 𝟙_ (ClosedOrientedManifold 1)) = (ρ_ circle).inv :=
  BordismB.mk_copants_comp_whiskerLeft_mk_cap

/-- Coassociativity: gluing a reversed pair of pants to the second outgoing circle of a reversed
pair of pants gives the same class as gluing it to the first. -/
theorem mk_copants_comp_whiskerLeft_mk_copants :
    ((Hom.mk copants : circle ⟶ circle ⊗ circle) ≫
        circle ◁ (Hom.mk copants : circle ⟶ circle ⊗ circle) :
      circle ⟶ circle ⊗ (circle ⊗ circle)) =
      (Hom.mk copants : circle ⟶ circle ⊗ circle) ≫
        ((Hom.mk copants : circle ⟶ circle ⊗ circle) ▷ circle) ≫ (α_ circle circle circle).hom :=
  Hom.reverse_comp_whiskerLeft_reverse BordismB.mk_pants_whiskerRight_comp_mk_pants

/-- Cocommutativity: exchanging the two outgoing circles of the reversed pair of pants does not
change its class. -/
theorem mk_copants_comp_braiding_hom :
    ((Hom.mk copants : circle ⟶ circle ⊗ circle) ≫ (β_ circle circle).hom :
      circle ⟶ circle ⊗ circle) = Hom.mk copants :=
  BordismB.mk_copants_comp_braiding_hom

/-- The Frobenius relation: the pair of pants followed by the reversed pair of pants is the
reversed pair of pants on the second of two circles followed by the pair of pants on the first
two of the three resulting circles. -/
theorem mk_pants_comp_mk_copants :
    (Hom.mk pants : circle ⊗ circle ⟶ circle) ≫ (Hom.mk copants : circle ⟶ circle ⊗ circle) =
      (circle ◁ (Hom.mk copants : circle ⟶ circle ⊗ circle)) ≫ (α_ circle circle circle).inv ≫
        ((Hom.mk pants : circle ⊗ circle ⟶ circle) ▷ circle) :=
  BordismB.mk_pants_comp_mk_copants

/-- The Frobenius relation, on the other side: the pair of pants followed by the reversed pair
of pants is the reversed pair of pants on the first of two circles followed by the pair of pants
on the last two of the three resulting circles. -/
theorem mk_pants_comp_mk_copants_eq_whiskerRight :
    (Hom.mk pants : circle ⊗ circle ⟶ circle) ≫ (Hom.mk copants : circle ⟶ circle ⊗ circle) =
      ((Hom.mk copants : circle ⟶ circle ⊗ circle) ▷ circle) ≫ (α_ circle circle circle).hom ≫
        (circle ◁ (Hom.mk pants : circle ⊗ circle ⟶ circle)) :=
  BordismB.mk_pants_comp_mk_copants_eq_whiskerRight

end Relations

/-! ### Generation -/

section Generation

open CategoryTheory MonoidalCategory

/-- Generation: the morphisms of the bordism category of dimension two are obtained from the
disc, the cap, the pair of pants, the reversed pair of pants and the classes of the mapping
cylinders of orientation-preserving diffeomorphisms, among them the identities and the
braidings, by composing and tensoring.  That is, a property of morphisms that holds for these
and is stable under composition and tensor product holds for every morphism. -/
theorem hom_induction (P : ∀ ⦃X Y : ClosedOrientedManifold 1⦄, (X ⟶ Y) → Prop)
    (hcomp : ∀ ⦃X Y Z : ClosedOrientedManifold 1⦄ (f : X ⟶ Y) (g : Y ⟶ Z),
      P f → P g → P (f ≫ g))
    (htensor : ∀ ⦃X Y X' Y' : ClosedOrientedManifold 1⦄ (f : X ⟶ Y) (g : X' ⟶ Y'),
      P f → P g → P (f ⊗ₘ g))
    (hdiffeo : ∀ ⦃X Y : ClosedOrientedManifold 1⦄ (f : X.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Y.carrier)
      (hf : X.orientation.Preserves Y.orientation f), P (Hom.mk (ofDiffeo f hf) : X ⟶ Y))
    (hdisc : P (Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle))
    (hcap : P (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)))
    (hpants : P (Hom.mk pants : circle ⊗ circle ⟶ circle))
    (hcopants : P (Hom.mk copants : circle ⟶ circle ⊗ circle))
    ⦃X Y : ClosedOrientedManifold 1⦄ (f : X ⟶ Y) : P f := by
  obtain ⟨W, rfl⟩ := Hom.exists_rep f
  induction generated W with
  | equiv e _ ih => exact Hom.mk_eq_mk_iff.2 e ▸ ih
  | glue hX _ _ ih₁ ih₂ => exact Hom.mk_comp_mk_eq_of_isGluing hX ▸ hcomp _ _ ih₁ ih₂
  | sum _ _ ih ih' => exact htensor _ _ ih ih'
  | ofDiffeo f hf => exact hdiffeo f hf
  | disc => exact hdisc
  | cap => exact hcap
  | pants => exact hpants
  | copants => exact hcopants

end Generation

end BordismB.TwoDimSanity
