/-
The components of cobordisms placed into the holes of an arc diagram.
-/
import Canon.Lemmas.BarNatan.Assembly.CurveMaps
import Canon.Lemmas.BarNatan.PlanarMapComp

/-!
# The components of a planar composition

Cobordisms in the holes of a planar arc diagram are joined along the seams.  So the components of
the composed cobordism are those of the cobordisms in the holes and the curtains and cylinders over
the curves of the diagram, identified along the seams.

## Main definitions and results

* `BarNatan.Cobordism.Component`: the components of a cobordism that meet its boundary.
* `BarNatan.Cobordism.low`, `BarNatan.Cobordism.high`: the components of the curves at its ends.
* `BarNatan.ArcDiagram.isGlued_map`: the components of a planar composition.
* `BarNatan.ArcDiagram.weight_map_eq_sum`: their weights.
-/

namespace BarNatan

namespace Cobordism

variable {k : ℕ} {O O' : Smoothing k} (C : Cobordism O O')

/-- The components of a cobordism that meet its boundary. -/
abbrev Component : Type := Quotient C.rel

/-- The component of a curve of the bottom. -/
def low : O.Curve → C.Component :=
  Curves.lift (Sum.elim (fun q => Quotient.mk C.rel (Sum.inl q)) fun y => y.1.elim0)
    (fun l => Quotient.mk C.rel (Sum.inr (Sum.inl l))) (by
      rintro (q | y)
      · exact Quotient.sound (C.rel.symm (C.rel_pair q))
      · exact y.1.elim0)

/-- The component of a curve of the top. -/
def high : O'.Curve → C.Component :=
  Curves.lift (Sum.elim (fun q => Quotient.mk C.rel (Sum.inl q)) fun y => y.1.elim0)
    (fun l => Quotient.mk C.rel (Sum.inr (Sum.inr l))) (by
      rintro (q | y)
      · exact Quotient.sound (C.rel.symm (C.rel_pair' q))
      · exact y.1.elim0)

variable {P P' : Smoothing k} (φ : O.Iso P) (ψ : O'.Iso P')

/-- Renaming the loops of the ends of a cobordism keeps its components. -/
def renamedComponent : C.Component ≃ (C.transport φ ψ).Component :=
  Quotient.congr (portEquiv φ ψ) fun x y => by
    change _ ↔ C.rel.r ((portEquiv φ ψ).symm _) ((portEquiv φ ψ).symm _)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem low_renamed (c : O.Curve) :
    (C.transport φ ψ).low (φ.curve c) = C.renamedComponent φ ψ (C.low c) := by
  rcases c.exists_rep with ⟨q, rfl⟩ | ⟨l, rfl⟩ <;> rfl

theorem high_renamed (c : O'.Curve) :
    (C.transport φ ψ).high (ψ.curve c) = C.renamedComponent φ ψ (C.high c) := by
  rcases c.exists_rep with ⟨q, rfl⟩ | ⟨l, rfl⟩ <;> rfl

end Cobordism

namespace ArcDiagram

variable {k : ℕ} {ι : Type} {ks : ι → ℕ} [Fintype ι] [DecidableEq ι] (D : ArcDiagram ι ks k)
  {O O' : ∀ i, Smoothing (ks i)} (C : ∀ i, Cobordism (O i) (O' i))

/-- The components of a planar composition contain all places of the composed surface. -/
noncomputable def placeComponent : (D.map C).Component ≃ Quotient (D.mapGlue C) :=
  Equiv.ofBijective (Quotient.map (D.outPort O O') fun _ _ h => h)
    ⟨fun x y => Quotient.inductionOn₂ x y fun _ _ h =>
      Quotient.sound (Quotient.exact (s := D.mapGlue C) h),
      fun v => Quotient.inductionOn v fun v => by
        obtain ⟨x, hx⟩ := D.exists_mapGlue_outPort C v
        exact ⟨Quotient.mk _ x, Quotient.sound ((D.mapGlue C).symm hx)⟩⟩

/-- The component of a planar composition that contains a component of a cobordism in a hole. -/
noncomputable def holeComponent (y : Σ i, (C i).Component) : (D.map C).Component :=
  (D.placeComponent C).symm (Quotient.map (D.holePort O O' y.1)
    (fun _ _ h => Relation.EqvGen.rel _ _ (Or.inl ⟨y.1, _, _, rfl, rfl, h⟩)) y.2)

theorem holeComponent_eq_iff (i : ι) (p : Port (O i) (O' i)) (x) :
    D.holeComponent C ⟨i, Quotient.mk _ p⟩ = Quotient.mk _ x ↔
      (D.mapGlue C).r (D.outPort O O' x) (D.holePort O O' i p) := by
  rw [holeComponent, Equiv.symm_apply_eq]
  exact ⟨fun h => (D.mapGlue C).symm (Quotient.exact h), fun h =>
    Quotient.sound ((D.mapGlue C).symm h)⟩

variable (hD : D.IsDrawable)

theorem placeComponent_low (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    D.placeComponent C ((D.map C).low ((D.smoothingJoint hD O).curveAt z)) =
      Quotient.mk _ (D.seamVertex O O' z) := by
  rcases (D.smoothingJoint hD O).curveAt_cases z with ⟨q | y, hz, h⟩ | ⟨γ, hz, h⟩
  · rw [h]
    exact Quotient.sound ((D.mapGlue C).symm (D.mapGlue_seamVertex_of_curveSetoid C hz))
  · exact y.1.elim0
  · rw [h]
    exact Quotient.sound (Relation.EqvGen.rel _ _
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨γ, z, hz, rfl, rfl⟩)))))))

theorem placeComponent_high (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    D.placeComponent C ((D.map C).high ((D.smoothingJoint hD O').curveAt z)) =
      Quotient.mk _ (D.seamVertex O O' z) := by
  rcases (D.smoothingJoint hD O').curveAt_cases z with ⟨q | y, hz, h⟩ | ⟨γ, hz, h⟩
  · rw [h]
    exact Quotient.sound ((D.mapGlue C).symm (D.mapGlue_seamVertex_of_curveSetoid' C hz))
  · exact y.1.elim0
  · rw [h]
    exact Quotient.sound (Relation.EqvGen.rel _ _
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨γ, z, hz, rfl, rfl⟩))))))))

theorem high_outer (c : Curves D.pair (Fin D.loops)) :
    (D.map C).high ((D.smoothingJoint hD O').outer c) =
      (D.map C).low ((D.smoothingJoint hD O).outer c) := by
  refine (D.placeComponent C).injective ?_
  rcases c.exists_rep with ⟨x, rfl⟩ | ⟨l, rfl⟩
  · exact (D.placeComponent_high C hD (Sum.inl x)).trans
      (D.placeComponent_low C hD (Sum.inl x)).symm
  · exact Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
      (Or.inr (Or.inr (Or.inl ⟨l, rfl, rfl⟩)))))

theorem low_inner (i : ι) (c : (O i).Curve) :
    (D.map C).low ((D.smoothingJoint hD O).inner ⟨i, c⟩) = D.holeComponent C ⟨i, (C i).low c⟩ := by
  refine ((D.placeComponent C).symm_apply_eq.2 ?_).symm
  rcases Smoothing.Curve.exists_rep c with ⟨q, rfl⟩ | ⟨l, rfl⟩
  · exact (D.placeComponent_low C hD (Sum.inr ⟨i, Sum.inl q⟩)).symm
  · exact Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, l, rfl, rfl⟩))))))

theorem high_inner (i : ι) (c : (O' i).Curve) :
    (D.map C).high ((D.smoothingJoint hD O').inner ⟨i, c⟩) =
      D.holeComponent C ⟨i, (C i).high c⟩ := by
  refine ((D.placeComponent C).symm_apply_eq.2 ?_).symm
  rcases Smoothing.Curve.exists_rep c with ⟨q, rfl⟩ | ⟨l, rfl⟩
  · exact (D.placeComponent_high C hD (Sum.inr ⟨i, Sum.inl q⟩)).symm
  · exact Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, l, rfl, rfl⟩)))))))

/-- **The components of a planar composition** are those of the cobordisms in the holes and of the
curves of the diagram, identified along the seams. -/
theorem isGlued_map : IsGlued (fun x : Σ i, Fin (ks i) => Curves.thru (Sum.inr x))
    (fun x => ⟨x.1, Quotient.mk _ (Sum.inl x.2)⟩)
    (fun c => (D.map C).low ((D.smoothingJoint hD O).outer c)) (D.holeComponent C) := by
  refine ⟨fun x => ?_, fun v => ?_, fun {S} f' g' h => ?_⟩
  · exact (congrArg (D.map C).low ((D.smoothingJoint hD O).isGlued.seam x)).trans
      (D.low_inner C hD _ _)
  · have key : ∀ c, (∃ x, (D.map C).low ((D.smoothingJoint hD O).outer x) = (D.map C).low c) ∨
        ∃ y, D.holeComponent C y = (D.map C).low c := fun c => by
      rcases (D.smoothingJoint hD O).isGlued.cover c with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact Or.inl ⟨x, rfl⟩
      · exact Or.inr ⟨_, (D.low_inner C hD y.1 y.2).symm⟩
    induction v using Quotient.inductionOn with
    | _ x =>
      rcases x with q | l | l
      · exact key ((D.smoothing O).endCurve q)
      · exact key (Curves.closed l)
      · rcases (D.smoothingJoint hD O').isGlued.cover (Curves.closed l) with ⟨c, h⟩ | ⟨y, h⟩
        · exact Or.inl ⟨c, (D.high_outer C hD c).symm.trans (congrArg (D.map C).high h)⟩
        · exact Or.inr ⟨_, (D.high_inner C hD y.1 y.2).symm.trans (congrArg (D.map C).high h)⟩
  · obtain ⟨r, r1, r2⟩ := (D.smoothingJoint hD O).isGlued.desc f'
      (fun y => g' ⟨y.1, (C y.1).low y.2⟩) h
    obtain ⟨r', r1', r2'⟩ := (D.smoothingJoint hD O').isGlued.desc f'
      (fun y => g' ⟨y.1, (C y.1).high y.2⟩) h
    have hq : ∀ q, r ((D.smoothing O).endCurve q) = f' (Curves.thru (Sum.inl q)) := fun q =>
      (congrArg r ((D.smoothingJoint hD O).curveAt_inc (Sum.inl q)).symm).trans
        (r1 (Curves.thru (Sum.inl q)))
    have hq' : ∀ q, r' ((D.smoothing O').endCurve q) = f' (Curves.thru (Sum.inl q)) := fun q =>
      (congrArg r' ((D.smoothingJoint hD O').curveAt_inc (Sum.inl q)).symm).trans
        (r1' (Curves.thru (Sum.inl q)))
    let F : D.MapVertex O O' → S := Sum.elim
      (Sum.elim (fun q => f' (Curves.thru (Sum.inl q)))
        (Sum.elim (fun l => r (Curves.closed l)) fun l => r' (Curves.closed l)))
      fun y => g' ⟨y.1, Quotient.mk _ y.2⟩
    have hend : ∀ x, F (D.endVertex O O' x) = f' (Curves.thru x) := by
      rintro (q | x)
      · rfl
      · exact (h x).symm
    have hF : ∀ z, F (D.seamVertex O O' z) = r ((D.smoothingJoint hD O).curveAt z) := by
      rintro (x | ⟨i, p | y⟩)
      · exact (hend x).trans (r1 (Curves.thru x)).symm
      · exact (r2 ⟨i, (O i).endCurve p⟩).symm
      · exact y.1.elim0
    have hF' : ∀ z, F (D.seamVertex O O' z) = r' ((D.smoothingJoint hD O').curveAt z) := by
      rintro (x | ⟨i, p | y⟩)
      · exact (hend x).trans (r1' (Curves.thru x)).symm
      · exact (r2' ⟨i, (O' i).endCurve p⟩).symm
      · exact y.1.elim0
    have key : ∀ u v, D.mapAdj C u v → F u = F v := by
      rintro _ _ (⟨i, p, p', rfl, rfl, h⟩ | ⟨x, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨i, l, rfl, rfl⟩ |
        ⟨i, l, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ |
        ⟨q, rfl, rfl⟩)
      · exact congrArg (fun x => g' ⟨i, x⟩) (Quotient.sound h)
      · rw [hend, hend, Curves.thru_apply]
      · exact (r1 (Curves.closed l)).trans (r1' (Curves.closed l)).symm
      · exact r2 ⟨i, Curves.closed l⟩
      · exact r2' ⟨i, Curves.closed l⟩
      · rw [hF, (D.smoothingJoint hD O).curveAt_of_mk_eq hz]
        rfl
      · rw [hF', (D.smoothingJoint hD O').curveAt_of_mk_eq hz]
        rfl
      · exact (hq q).symm.trans ((congrArg r (Curves.thru_apply
          (a := (D.smoothing O).toArcDiagram.pair) (Sum.inl q)).symm).trans (hq _))
      · exact (hq' q).symm.trans ((congrArg r' (Curves.thru_apply
          (a := (D.smoothing O').toArcDiagram.pair) (Sum.inl q)).symm).trans (hq' _))
    let G : (D.map C).Component → S := Quotient.lift (fun x => F (D.outPort O O' x)) fun _ _ h =>
      Relation.EqvGen.eq_of_forall_eq F key h
    refine ⟨G, fun c => Eq.trans ?_ (r1 c), fun ⟨i, x⟩ => ?_⟩
    · rcases Smoothing.Curve.exists_rep ((D.smoothingJoint hD O).outer c) with ⟨q, h⟩ | ⟨l, h⟩
      · exact (congrArg (fun c => G ((D.map C).low c)) h.symm).trans ((hq q).symm.trans
          (congrArg r h))
      · exact (congrArg (fun c => G ((D.map C).low c)) h.symm).trans (congrArg r h)
    · induction x using Quotient.inductionOn with
      | _ p =>
        obtain ⟨x, hx⟩ := Quotient.exists_rep (D.holeComponent C ⟨i, Quotient.mk _ p⟩)
        exact (congrArg G hx.symm).trans (Relation.EqvGen.eq_of_forall_eq F key
          ((D.holeComponent_eq_iff C i p x).1 hx.symm))

include hD in
/-- **The weights of the components of a planar composition** are the sums of the weights of the
components of the cobordisms in the holes. -/
theorem weight_map_eq_sum (x : Port (D.smoothing O) (D.smoothing O')) :
    open Classical in (D.map C).weight x = ∑ i, (C i).weightIn
      (Finset.univ.filter fun p => D.holeComponent C ⟨i, Quotient.mk _ p⟩ = Quotient.mk _ x) := by
  classical
  obtain ⟨t, ht⟩ := hD.exists_isCheckerboard fun i => (O i).even
  refine (D.weight_map t ht (hD.smoothing_pair O) (hD.smoothing_pair O') C x).trans
    (Finset.sum_congr rfl fun i _ => Cobordism.weightIn_congr _ fun p => ?_)
  rw [Finset.mem_filter, Finset.mem_filter, holeComponent_eq_iff, mem_mapCls]

end ArcDiagram

end BarNatan
