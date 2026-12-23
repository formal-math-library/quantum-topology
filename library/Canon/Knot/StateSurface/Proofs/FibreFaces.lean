/-
The faces of the state graph of a code whose reduced graph is a tree, read by the push-off of
the surface.
-/
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.TwoEdgeCut
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Flow

/-!
# Faces read by the push-off of a state surface with tree reduced graph

A colour of the sides of the state circles which changes at each circle and is kept along each
band stands for one side of an oriented state surface.  A loop of the surface pushed to that side
reads, in the faces of the state graph, the word of the bands that it passes.  If every band is the
only kind of band between the two parts into which it cuts the circles, which is so when the reduced
state graph is a tree, these words make all the products of two faces of one region: whenever an
action of a group is compatible with the bands of one colour, such a product fixes the base point.

The proof goes down the regions in the order given by the colour: along the boundary of a face
one leaves a circle by a band of some class and comes back to it by a band of the same class, so
all bands of a region are decided by the regions behind them.

## Main result

* `SkeinStructure.StateSurface.IsTreeCode.smul_eq_of_leftFace_eq`
-/

noncomputable section

namespace SkeinStructure.StateSurface

open Canon

/-- A planar adequate code in which every band cuts the circles into two parts joined only by
bands parallel to it, as when the reduced state graph is a tree. -/
structure IsTreeCode (D : Canon.UnorientedDiagram) : Prop where
  /-- The code is planar. -/
  isPlanar : D.IsPlanar
  /-- No band joins a circle to itself. -/
  isAAdequate : D.IsAAdequate
  /-- Every band is a cut of the circles, up to parallel bands. -/
  exists_cut : ∀ z, ∃ φ : Fin D.numCrossings × Fin 4 → Bool,
    (∀ x y, D.circleAt x = D.circleAt y → φ x = φ y) ∧ φ z ≠ φ (D.arcPartner true z) ∧
    ∀ w, φ w ≠ φ (D.arcPartner true w) →
      s(D.circleAt w, D.circleAt (D.arcPartner true w)) =
        s(D.circleAt z, D.circleAt (D.arcPartner true z))

variable {D : Canon.UnorientedDiagram}

/-- The step along a face: to the other end of the edge and back round the crossing. -/
def faceNext (x : Fin D.numCrossings × Fin 4) : Fin D.numCrossings × Fin 4 :=
  ((D.edge x).1, (D.edge x).2 - 1)

/-- A step of a face and a turn is an edge. -/
theorem turn_faceNext (x : Fin D.numCrossings × Fin 4) : D.turn (faceNext x) = D.edge x := by
  simp [UnorientedDiagram.turn, faceNext]

/-- A step of a face goes from a slot to one with the same face on the left. -/
theorem leftFace_faceNext (S : Finset (Fin D.numCrossings)) (x : Fin D.numCrossings × Fin 4) :
    D.leftFace S (faceNext x) = D.leftFace S x := by
  rw [UnorientedDiagram.leftFace, turn_faceNext, UnorientedDiagram.leftFace_eq_edge]

/-- Along a face one stays on a side until a band is met, and then goes to the far end of it. -/
theorem faceNext_eq (x : Fin D.numCrossings × Fin 4) :
    faceNext x = if D.FacesBand (D.nextSlot x)
      then D.arcPartner false (D.arcPartner true (D.nextSlot x)) else D.nextSlot x := by
  rw [faceNext, UnorientedDiagram.nextSlot_apply]
  generalize D.edge x = y
  obtain ⟨c, s⟩ := y
  fin_cases s <;>
    simp [UnorientedDiagram.FacesBand, UnorientedDiagram.arcPartner_false_apply,
      UnorientedDiagram.arcPartner_true_apply]
  rfl

/-- The slot across a band, facing it. -/
def acrossBand (x : Fin D.numCrossings × Fin 4) : Fin D.numCrossings × Fin 4 :=
  D.arcPartner false (D.arcPartner true x)

/-- Across a band one faces it again. -/
theorem facesBand_acrossBand {x : Fin D.numCrossings × Fin 4} (hx : D.FacesBand x) :
    D.FacesBand (acrossBand x) := by
  rw [acrossBand, UnorientedDiagram.facesBand_arcPartner, UnorientedDiagram.facesBand_bandPartner]
  exact not_not.2 hx

/-- Crossing a band twice returns to the start. -/
theorem acrossBand_acrossBand (x : Fin D.numCrossings × Fin 4) :
    acrossBand (acrossBand x) = x := by
  obtain ⟨c, s⟩ := x
  fin_cases s <;>
    simp [acrossBand, UnorientedDiagram.arcPartner_false_apply,
      UnorientedDiagram.arcPartner_true_apply]

/-- The slot across a band is on the circle of its band partner. -/
theorem circleAt_acrossBand (x : Fin D.numCrossings × Fin 4) :
    D.circleAt (acrossBand x) = D.circleAt (D.arcPartner true x) :=
  UnorientedDiagram.circleAt_arcPartner _

/-- The band partner lies on the side behind the slot across the band. -/
theorem side_bandPartner_eq (x : Fin D.numCrossings × Fin 4) :
    D.side (D.arcPartner true x) = D.side (D.edge (acrossBand x)) := by
  rw [← UnorientedDiagram.side_arcPartner, acrossBand, D.arcPartner_arcPartner]

/-- The two slots facing one band have one region on the left. -/
theorem leftFace_empty_acrossBand {x : Fin D.numCrossings × Fin 4} (hx : D.FacesBand x) :
    D.leftFace ∅ (acrossBand x) = D.leftFace ∅ x := by
  obtain ⟨c, s⟩ := x
  have h := UnorientedDiagram.leftFace_eq_of_notMem (S := (∅ : Finset (Fin D.numCrossings)))
    (c := c) (Finset.notMem_empty c)
  rcases hx with rfl | rfl
  · rw [h]; congr 1
    simp [acrossBand, UnorientedDiagram.arcPartner_false_apply,
      UnorientedDiagram.arcPartner_true_apply]
  · rw [← h]; congr 1
    simp [acrossBand, UnorientedDiagram.arcPartner_false_apply,
      UnorientedDiagram.arcPartner_true_apply]

/-- A side has one region on the left. -/
theorem leftFace_empty_eq_of_side_eq {x y : Fin D.numCrossings × Fin 4}
    (h : D.side x = D.side y) : D.leftFace ∅ x = D.leftFace ∅ y :=
  UnorientedDiagram.leftFace_eq_of_side_eq h fun _ _ _ => Finset.notMem_empty _

/-- Two bands between the same two circles are on the same side of each of them. -/
theorem side_eq_of_parallel (hD : D.IsPlanar) (hA : D.IsAAdequate)
    {p q : Fin D.numCrossings × Fin 4} (hp : D.FacesBand p) (hq : D.FacesBand q)
    (h : D.circleAt p = D.circleAt q) (h' : D.circleAt (acrossBand p) = D.circleAt (acrossBand q)) :
    D.side q = D.side p := by
  refine ((UnorientedDiagram.circleAt_eq_iff.1 h).resolve_right fun he => ?_)
  obtain ⟨ψ, hψ⟩ := hD.exists_sidePotential (D.side p)
  have hne : D.circleAt (acrossBand p) ≠ D.circleAt p := by
    rw [circleAt_acrossBand]; exact hA.circleAt_ne p
  have hoff : ∀ z, D.circleAt z = D.circleAt (acrossBand p) →
      ψ (D.leftFace ∅ z) = ψ (Quotient.mk _ z) := fun z hz => by
    have := hψ z
    rw [if_neg fun hs => hne (hz ▸ UnorientedDiagram.circleAt_eq_of_side_eq hs),
      if_neg fun hs => hne (by
        rw [← hz, ← UnorientedDiagram.circleAt_edge z]
        exact UnorientedDiagram.circleAt_eq_of_side_eq hs)] at this
    linarith
  have hjump := hψ p
  rw [if_pos rfl, if_neg (UnorientedDiagram.side_edge_ne p)] at hjump
  have hback : D.leftFace ∅ q = Quotient.mk _ p := by
    rw [leftFace_empty_eq_of_side_eq he, UnorientedDiagram.leftFace_eq_edge, D.edge_edge]
  rcases UnorientedDiagram.circleAt_eq_iff.1 h' with hs | hs
  · have := leftFace_empty_eq_of_side_eq hs
    rw [leftFace_empty_acrossBand hq, leftFace_empty_acrossBand hp, hback] at this
    rw [this] at hjump
    linarith
  · have := hoff (acrossBand p) rfl
    rw [leftFace_empty_acrossBand hp, ← congrArg ψ (show D.leftFace ∅ (acrossBand q) =
      Quotient.mk _ (acrossBand p) by
        rw [leftFace_empty_eq_of_side_eq hs, UnorientedDiagram.leftFace_eq_edge, D.edge_edge]),
      leftFace_empty_acrossBand hq, hback] at this
    linarith

/-- Along a face from a slot whose side meets a band next, one comes back to the circle of that
side by a band between the same two circles, facing it on that side. -/
theorem IsTreeCode.exists_return (hC : IsTreeCode D) {x : Fin D.numCrossings × Fin 4}
    (hx : D.FacesBand (D.nextSlot x)) :
    ∃ w, D.FacesBand w ∧ D.side w = D.side x ∧
      D.leftFace Finset.univ w = D.leftFace Finset.univ x ∧
      D.side (D.arcPartner true w) = D.side (D.arcPartner true (D.nextSlot x)) := by
  obtain ⟨φ, hφ, hne, hcut⟩ := hC.exists_cut (D.nextSlot x)
  have hf0 : φ x = φ (D.nextSlot x) :=
    hφ _ _ (UnorientedDiagram.circleAt_eq_of_side_eq (UnorientedDiagram.side_nextSlot x).symm)
  have hf1 : φ (faceNext x) = φ (D.arcPartner true (D.nextSlot x)) := by
    rw [faceNext_eq, if_pos hx]
    exact hφ _ _ (UnorientedDiagram.circleAt_arcPartner _)
  have hinj : Function.Injective (faceNext (D := D)) := fun a b h => by
    refine D.edge.injective ?_
    rw [← turn_faceNext, ← turn_faceNext, h]
  obtain ⟨k, hk, hper⟩ := Function.mem_periodicPts.1
    (hinj.mem_periodicPts (x := faceNext x))
  -- the cut changes back somewhere along the face
  have hstep : ∃ i, φ (faceNext^[i] (faceNext x)) ≠ φ x ∧
      φ (faceNext (faceNext^[i] (faceNext x))) = φ x := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ i, φ (faceNext^[i] (faceNext x)) ≠ φ x := fun i => by
      induction i with
      | zero => rw [Function.iterate_zero_apply, hf0, hf1]; exact hne.symm
      | succ i ih => rw [Function.iterate_succ_apply']; exact hcon i ih
    refine hall (k - 1) (congrArg φ (hinj ?_))
    rw [← Function.iterate_succ_apply' faceNext (k - 1), show (k - 1).succ = k by omega]
    exact hper
  obtain ⟨i, hi, hi'⟩ := hstep
  set u := faceNext^[i] (faceNext x) with hu
  have hleft : D.leftFace Finset.univ (faceNext u) = D.leftFace Finset.univ x := by
    rw [leftFace_faceNext, hu]
    clear_value u
    clear hu hi hi' hper
    induction i with
    | zero => exact leftFace_faceNext _ _
    | succ i ih => rw [Function.iterate_succ_apply', leftFace_faceNext, ih]
  have hband : D.FacesBand (D.nextSlot u) := by
    by_contra hn
    rw [faceNext_eq, if_neg hn] at hi'
    exact hi ((hφ _ _ (UnorientedDiagram.circleAt_eq_of_side_eq
      (UnorientedDiagram.side_nextSlot u))).symm.trans hi')
  have hw : faceNext u = acrossBand (D.nextSlot u) := by rw [faceNext_eq, if_pos hband]; rfl
  have hu' : φ u = φ (D.nextSlot u) :=
    hφ _ _ (UnorientedDiagram.circleAt_eq_of_side_eq (UnorientedDiagram.side_nextSlot u).symm)
  have hw' : φ (acrossBand (D.nextSlot u)) = φ (D.arcPartner true (D.nextSlot u)) :=
    hφ _ _ (circleAt_acrossBand _)
  have hchange : φ (D.nextSlot u) ≠ φ (D.arcPartner true (D.nextSlot u)) := by
    rw [← hu', ← hw', ← hw, hi']
    exact hi
  rw [hw] at hleft hi'
  -- the band leads back from the second circle to the first
  rcases Sym2.eq_iff.1 (hcut _ hchange) with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact absurd (hu'.trans ((hφ _ _ h1).trans hf0.symm)) hi
  have hside : D.side (acrossBand (D.nextSlot u)) = D.side (D.nextSlot x) :=
    side_eq_of_parallel hC.isPlanar hC.isAAdequate hx (facesBand_acrossBand hband)
      (by rw [circleAt_acrossBand, h2])
      (by rw [circleAt_acrossBand, acrossBand_acrossBand, h1])
  have hside' : D.side (D.nextSlot u) = D.side (acrossBand (D.nextSlot x)) :=
    side_eq_of_parallel hC.isPlanar hC.isAAdequate (facesBand_acrossBand hx) hband
      (by rw [circleAt_acrossBand, h1])
      (by rw [acrossBand_acrossBand, circleAt_acrossBand, h2])
  refine ⟨_, facesBand_acrossBand hband, hside.trans (UnorientedDiagram.side_nextSlot x),
    hleft, ?_⟩
  rw [side_bandPartner_eq, acrossBand_acrossBand, side_bandPartner_eq]
  exact UnorientedDiagram.side_edge_congr hside'

/-- What passes along faces and across bands passes through a whole region. -/
theorem regionInduction {P : Fin D.numCrossings × Fin 4 → Prop}
    {u v : Fin D.numCrossings × Fin 4}
    (hu : P u) (hnext : ∀ a, P a → P (faceNext a))
    (hacross : ∀ a, D.FacesBand a → P a → P (acrossBand a))
    (h : D.leftFace ∅ u = D.leftFace ∅ v) : P v := by
  classical
  let back : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4 := fun w => (w.1, w.2 - 1)
  have hback : ∀ a, back (D.turn a) = a := fun a => by simp [back, UnorientedDiagram.turn]
  have hinj : Function.Injective (faceNext (D := D)) := fun a b h => by
    refine D.edge.injective ?_
    rw [← turn_faceNext, ← turn_faceNext, h]
  have hnext' : ∀ a, P (faceNext a) → P a := fun a ha => by
    obtain ⟨m, hm, hper⟩ := Function.mem_periodicPts.1 (hinj.mem_periodicPts (x := a))
    have : ∀ i, P (faceNext^[i + 1] a) := fun i => by
      induction i with
      | zero => simpa using ha
      | succ i ih => rw [Function.iterate_succ_apply']; exact hnext _ ih
    simpa [show m - 1 + 1 = m by omega, hper.eq] using this (m - 1)
  have hrel : ∀ a b, (D.turn (D.edge a) = b ∨
      ∃ c ∉ (∅ : Finset (Fin D.numCrossings)), a = (c, 0) ∧ b = (c, 2)) →
      (P (back a) ↔ P (back b)) := by
    rintro a b (rfl | ⟨c, -, rfl, rfl⟩)
    · rw [hback]
      have : faceNext (D.edge a) = back a := by simp [faceNext, back, D.edge_edge]
      exact ⟨fun h => hnext' _ (this ▸ h), fun h => this ▸ hnext _ h⟩
    · have e1 : back (c, (0 : Fin 4)) = (c, 3) := rfl
      have e2 : back (c, (2 : Fin 4)) = (c, 1) := by simp [back]
      have e3 : acrossBand (c, (3 : Fin 4)) = (c, 1) := by
        simp [acrossBand, UnorientedDiagram.arcPartner_false_apply,
          UnorientedDiagram.arcPartner_true_apply]
      rw [e1, e2]
      exact ⟨fun h => e3 ▸ hacross _ (.inr rfl) h, fun h => by
        have := hacross _ (.inl rfl) h
        rwa [← e3, acrossBand_acrossBand] at this⟩
  have hiff : P (back (D.turn u)) ↔ P (back (D.turn v)) := by
    have hr : Relation.EqvGen _ (D.turn u) (D.turn v) := Quotient.exact h
    generalize D.turn u = a, D.turn v = b at hr
    induction hr with
    | rel a b hab => exact hrel a b hab
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  rw [hback, hback] at hiff
  exact hiff.1 hu

/-- A colour of the sides increases from behind a circle of the colour `true` to its front. -/
theorem exists_height (hD : D.IsPlanar) {k : Fin D.numCrossings × Fin 4 → Bool}
    (hs : ∀ x, k (D.nextSlot x) = k x) (hk : ∀ x, k (D.edge x) = !k x) :
    ∃ h : D.GluedFace ∅ → ℝ,
      ∀ x, k x = true → h (D.leftFace ∅ x) = h (Quotient.mk _ x) + 1 := by
  classical
  choose ψ hψ using fun O => hD.exists_sidePotential O
  let σ : D.Side → Bool := Quotient.lift k fun x y hxy =>
    UnorientedDiagram.apply_eq_of_side_eq (F := k) (Quotient.sound hxy) fun z _ => hs z
  have : Fintype D.Side := Fintype.ofFinite _
  refine ⟨fun R => ∑ O ∈ Finset.univ.filter fun O => σ O = true, ψ O R, fun x hx => ?_⟩
  have h1 : σ (D.side x) = true := hx
  have h2 : ¬ σ (D.side (D.edge x)) = true := by
    show ¬ k (D.edge x) = true
    simp [hk, hx]
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  simp only [hψ, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ,
    true_and, if_pos h1, if_neg h2, sub_zero]

/-- If a group acts compatibly with the bands of the colour `true`, the product of two faces of
one region fixes the base point.  A loop of the surface pushed to that side reads such a product,
so all the loops between faces of one region come from the surface. -/
theorem IsTreeCode.smul_eq_of_leftFace_eq (hC : IsTreeCode D) (hc : D.IsConnected)
    {k : Fin D.numCrossings × Fin 4 → Bool} (hk : ∀ x, k (D.edge x) = !k x)
    (hb : ∀ x, k (D.arcPartner true x) = k x) (hs : ∀ x, k (D.nextSlot x) = k x)
    {G X : Type*} [Group G] [MulAction G X] (F : D.GluedFace Finset.univ → G) (C : D.Side → X)
    (hband : ∀ x, k x = true → F (D.leftFace Finset.univ x) • C (D.side x) =
      F (D.leftFace Finset.univ (D.arcPartner true x)) • C (D.side (D.arcPartner true x)))
    {x₀ : Fin D.numCrossings × Fin 4} (hx₀ : k x₀ = true)
    {x y : Fin D.numCrossings × Fin 4} (hxy : D.leftFace ∅ x = D.leftFace ∅ y) :
    (F (D.leftFace Finset.univ y) * (F (D.leftFace Finset.univ x))⁻¹) •
      (F (D.leftFace Finset.univ x₀) • C (D.side x₀)) =
      F (D.leftFace Finset.univ x₀) • C (D.side x₀) := by
  classical
  obtain ⟨h, hh⟩ := exists_height hC.isPlanar hs hk
  let Y : Fin D.numCrossings × Fin 4 → X := fun x =>
    F (D.leftFace Finset.univ x) • C (D.side x)
  let V : Fin D.numCrossings × Fin 4 → X := fun x => if k x then Y x else Y (D.edge x)
  let K : Fin D.numCrossings × Fin 4 → X := fun x =>
    (F (D.leftFace Finset.univ x))⁻¹ • V x
  have hKpos : ∀ x, k x = true → K x = C (D.side x) := fun x hx => by
    simp [K, V, Y, hx, inv_smul_smul]
  have harc : ∀ x, k (D.arcPartner false x) = !k x := fun x => by
    rw [← UnorientedDiagram.nextSlot_edge, hs, hk]
  have hacross : ∀ x, k (acrossBand x) = !k x := fun x => by
    rw [acrossBand, harc, hb]
  -- on a side of the colour `false` the value is that of the region behind it
  have hbehind : ∀ a, k a = false → h (D.leftFace ∅ a) < h (D.leftFace ∅ (D.edge a)) :=
      fun a ha => by
    have := hh (D.edge a) (by simp [hk, ha])
    rw [← UnorientedDiagram.leftFace_eq_edge] at this
    linarith
  -- `V` is constant on each region
  have key : ∀ u v, D.leftFace ∅ u = D.leftFace ∅ v → V u = V v := by
    let hof : Fin D.numCrossings × Fin 4 → ℝ := fun u => h (D.leftFace ∅ u)
    have hwf : WellFounded fun a b => hof b < hof a :=
      have : IsTrans _ fun a b => hof b < hof a := ⟨fun _ _ _ p q => lt_trans q p⟩
      have : Std.Irrefl fun a b => hof b < hof a := ⟨fun _ => lt_irrefl _⟩
      Finite.wellFounded_of_trans_of_irrefl _
    intro u
    induction u using hwf.induction with
    | _ u ih =>
      intro v hv
      -- two slots on sides of the colour `true` in a region further on
      have hfar : ∀ a b, k a = false → D.leftFace ∅ a = D.leftFace ∅ u →
          D.leftFace ∅ (D.edge a) = D.leftFace ∅ b → k b = true → Y (D.edge a) = Y b :=
        fun a b ha hau hab hkb => by
          have := ih (D.edge a) (by simpa [hof, ← hau] using hbehind a ha) b hab
          simpa [V, hk, ha, hkb] using this
      have hnext : ∀ a, D.leftFace ∅ a = D.leftFace ∅ u → V (faceNext a) = V a := by
        intro a hau
        by_cases hf : D.FacesBand (D.nextSlot a)
        · rw [faceNext_eq, if_pos hf]
          show V (acrossBand (D.nextSlot a)) = V a
          have hqu : D.leftFace ∅ (acrossBand (D.nextSlot a)) = D.leftFace ∅ u := by
            rw [leftFace_empty_acrossBand hf,
              leftFace_empty_eq_of_side_eq (UnorientedDiagram.side_nextSlot a), hau]
          cases ha : k a
          · have hy : k (acrossBand (D.nextSlot a)) = true := by simp [hacross, hs, ha]
            simp only [V, ha, hy, Bool.false_eq_true, if_false, if_true]
            refine (hband _ hy).trans (hfar a _ ha hau ?_ (by rw [hb, hy])).symm
            refine leftFace_empty_eq_of_side_eq ?_
            rw [side_bandPartner_eq, acrossBand_acrossBand]
            exact UnorientedDiagram.side_edge_congr (UnorientedDiagram.side_nextSlot a).symm
          · obtain ⟨w, -, hws, hwl, hwb⟩ := hC.exists_return hf
            have hkw : k w = true := by
              rw [UnorientedDiagram.apply_eq_of_side_eq (F := k) hws fun z _ => hs z, ha]
            have hy : k (acrossBand (D.nextSlot a)) = false := by simp [hacross, hs, ha]
            simp only [V, ha, hy, Bool.false_eq_true, if_false, if_true]
            rw [show Y a = Y w by simp only [Y, hws, hwl],
              show Y w = Y (D.arcPartner true w) from hband w hkw]
            refine hfar _ _ hy hqu (leftFace_empty_eq_of_side_eq ?_) (by rw [hb, hkw])
            rw [hwb, side_bandPartner_eq]
        · rw [faceNext_eq, if_neg hf]
          have hl := UnorientedDiagram.leftFace_nextSlot (S := Finset.univ) a fun h => hf h.1
          cases ha : k a
          · have hn : k (D.nextSlot a) = false := by rw [hs, ha]
            simp only [V, ha, hn, Bool.false_eq_true, if_false]
            exact (hfar a _ ha hau (leftFace_empty_eq_of_side_eq (UnorientedDiagram.side_edge_congr
              (UnorientedDiagram.side_nextSlot a).symm)) (by simp [hk, hn])).symm
          · have hn : k (D.nextSlot a) = true := by rw [hs, ha]
            simp only [V, Y, ha, hn, if_true, UnorientedDiagram.side_nextSlot, hl]
      have hcross : ∀ a, D.leftFace ∅ a = D.leftFace ∅ u → D.FacesBand a → k a = true →
          V (acrossBand a) = V a := fun a hau haf hka => by
        have hy : k (acrossBand a) = false := by simp [hacross, hka]
        simp only [V, hka, hy, Bool.false_eq_true, if_false, if_true]
        refine (hfar _ _ hy ((leftFace_empty_acrossBand haf).trans hau) ?_ (by rw [hb, hka])).trans
          (hband a hka).symm
        exact (leftFace_empty_eq_of_side_eq (side_bandPartner_eq a)).symm
      have := regionInduction (P := fun a => D.leftFace ∅ a = D.leftFace ∅ u → V a = V u)
        (u := u) (fun _ => rfl) (fun a ih' hau => by
          rw [leftFace_faceNext] at hau
          rw [hnext a hau, ih' hau])
        (fun a haf ih' hau => by
          rw [leftFace_empty_acrossBand haf] at hau
          rw [← ih' hau]
          cases hka : k a
          · have := hcross (acrossBand a) ((leftFace_empty_acrossBand haf).trans hau)
              (facesBand_acrossBand haf) (by simp [hacross, hka])
            rw [acrossBand_acrossBand] at this
            exact this.symm
          · exact hcross a hau haf hka) hv
      exact (this hv.symm).symm
  have hall : ∀ u, V u = V x₀ := by
    have hedge : ∀ u, V (D.edge u) = V u := fun u => by
      cases hu : k u <;> simp [V, hk, hu, D.edge_edge]
    have hturn : ∀ u, V (D.turn u) = V u := fun u => by
      have h1 := key (faceNext (D.edge (D.turn u))) (D.edge (D.turn u)) (leftFace_faceNext _ _)
      rw [hedge] at h1
      rw [← h1]
      congr 1
      exact D.turn_injective (by rw [turn_faceNext, D.edge_edge])
    have hrel : ∀ a b, generatedSetoid D.edge D.turn a b → V b = V a := fun a b hr => by
      induction hr with
      | rel a b hab => rcases hab with rfl | rfl; exacts [hedge a, hturn a]
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih₁ ih₂ => exact ih₂.trans ih₁
    exact fun u => hrel x₀ u (UnorientedDiagram.IsConnected.rel hc x₀ u)
  -- the point of each region
  have hKnext : ∀ a, K (faceNext a) = K a := fun a => by
    simp only [K, leftFace_faceNext, hall]
  have hKcross : ∀ a, D.FacesBand a → k a = true → K (acrossBand a) = K a :=
      fun a haf hka => by
    obtain ⟨p, rfl⟩ : ∃ p, D.nextSlot p = a := ⟨_, D.nextSlot.apply_symm_apply a⟩
    have hp : k p = true := (hs p).symm.trans hka
    have h1 : K (acrossBand (D.nextSlot p)) = K p := by
      rw [← hKnext p, faceNext_eq, if_pos haf]; rfl
    rw [h1, hKpos p hp, hKpos _ hka, UnorientedDiagram.side_nextSlot]
  have hK : K x = K y := by
    refine (regionInduction (P := fun a => K a = K x) (u := x) rfl
      (fun a ha => by rw [hKnext, ha]) (fun a haf ha => ?_) hxy).symm
    rw [← ha]
    cases hka : k a
    · have := hKcross (acrossBand a) (facesBand_acrossBand haf) (by simp [hacross, hka])
      rw [acrossBand_acrossBand] at this
      exact this.symm
    · exact hKcross a haf hka
  simp only [K, hall] at hK
  have hV : V x₀ = F (D.leftFace Finset.univ x₀) • C (D.side x₀) := by simp [V, Y, hx₀]
  rw [← hV, mul_smul, hK, smul_inv_smul]

end SkeinStructure.StateSurface

end
