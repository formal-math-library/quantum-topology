/-
The cobordisms that exchanges of tangle diagrams in a small disk perform.
-/
import Canon.Lemmas.BarNatan.Assembly.Unique.Agree

/-!
# The cobordisms of exchanges

A cobordism between smoothings of the tangle diagrams in the small disk of an exchange gives one
between smoothings of the records before and after it, which is a product outside the disk.  Its
components are those of the cobordism in the disk and the curves of the two smoothings, identified
along the parts that the exchange keeps.

## Main definitions and results

* `BarNatan.Exchange.surface`: the cobordism between smoothings of the records.
* `BarNatan.Exchange.exists_desc`: its components.
* `BarNatan.Exchange.weight_surface`: their weights.
-/

namespace BarNatan

open ArcDiagram

namespace Cobordism

variable {k : ℕ} (O : Smoothing k)

theorem high_id (c : O.Curve) : (Cobordism.id O).high c = (Cobordism.id O).low c := by
  rcases Smoothing.Curve.exists_rep c with ⟨q, rfl⟩ | ⟨l, rfl⟩
  · rfl
  · exact Quotient.sound ((id_rel_inr_iff O _ _).2 rfl)

/-- The curve over which a component of the product cobordism lies. -/
def idCurve : (Cobordism.id O).Component → O.Curve :=
  Quotient.lift (Sum.elim O.endCurve (Sum.elim Curves.closed Curves.closed)) fun x y h => by
    rcases x with i | l <;> rcases y with j | m
    · rcases (id_rel_inl_iff O i j).1 h with rfl | rfl
      · rfl
      · exact (Curves.thru_apply (a := O.toArcDiagram.pair) (Sum.inl i)).symm
    · change idLabel O (Sum.inl i) = idLabel O (Sum.inr m) at h
      rcases m with m | m <;> simp [idLabel] at h
    · change idLabel O (Sum.inr l) = idLabel O (Sum.inl j) at h
      rcases l with l | l <;> simp [idLabel] at h
    · have h' := (id_rel_inr_iff O l m).1 h
      rcases l with l | l <;> rcases m with m | m <;> exact congrArg Curves.closed h'

theorem idCurve_low (c : O.Curve) : idCurve O ((Cobordism.id O).low c) = c := by
  rcases Smoothing.Curve.exists_rep c with ⟨q, rfl⟩ | ⟨l, rfl⟩ <;> rfl

theorem weightIn_id (A : Finset (Port O O)) : (Cobordism.id O).weightIn A = 0 :=
  sum_partWeight_id O A

end Cobordism

variable {s₀ s : List Bool} {L L' : OrientedTangleDiagram s₀} {X Y : OrientedTangleDiagram s}

/-- The states of tangle diagrams in the holes of a diagram. -/
def activeState {d : ℕ} {ss : Fin d → List Bool} {T : ∀ j, OrientedTangleDiagram (ss j)}
    (β : L.State) (w : ∀ j, (T j).State) : ∀ i, (withActive L T i).State :=
  Fin.cases β w

namespace Exchange

variable (E : Exchange L L' X Y) {β : L.State} {β' : L'.State} {w : ∀ j, (E.context.piece j).State}
  {a : X.State} {a' : Y.State} (h : ∀ x, a (E.before.cross x) = activeState β w x.1 x.2)
  (h' : ∀ x, a' (E.after.cross x) = activeState β' w x.1 x.2)
  (C : Cobordism (L.smoothing β) (L'.smoothing β'))

/-- The cobordism `C` in the small disk, and product cobordisms in the other holes. -/
def activeCobordism (w : ∀ j, (E.context.piece j).State) :
    ∀ i, Cobordism ((withActive L E.context.piece i).smoothing (activeState β w i))
      ((withActive L' E.context.piece i).smoothing (activeState β' w i)) :=
  Fin.cases C fun j => Cobordism.id ((E.context.piece j).smoothing (w j))

/-- The cobordism between smoothings of the records before and after an exchange that a cobordism
between smoothings of the tangle diagrams in the small disk gives. -/
noncomputable def surface : Cobordism (X.smoothing a) (Y.smoothing a') :=
  E.before.surface E.after h h' (E.activeCobordism C w)

/-- The component that contains a component of the cobordism in the small disk. -/
noncomputable def diskComponent (y : C.Component) : (E.surface h h' C).Component :=
  E.before.holeComponent E.after h h' (E.activeCobordism C w) ⟨0, y⟩

theorem low_disk (c : L.Strand) : (E.surface h h' C).low (X.stateCurve a (E.before.inner ⟨0, c⟩)) =
    E.diskComponent h h' C (C.low (L.stateCurve β c)) :=
  E.before.low_inner E.after h h' (E.activeCobordism C w) 0 c

theorem high_disk (c : L'.Strand) :
    (E.surface h h' C).high (Y.stateCurve a' (E.after.inner ⟨0, c⟩)) =
      E.diskComponent h h' C (C.high (L'.stateCurve β' c)) :=
  E.before.high_inner E.after h h' (E.activeCobordism C w) 0 c

variable {E} in
/-- Curves that have a part in common outside the disk lie on one component. -/
theorem low_eq_high_of_keeps {u v} (hk : E.Keeps u v) :
    (E.surface h h' C).low (X.stateCurve a u) = (E.surface h h' C).high (Y.stateCurve a' v) := by
  obtain ⟨o, rfl, rfl⟩ := hk
  induction o using Quot.ind with
  | _ o =>
    rcases o with c | ⟨j, c⟩
    · exact (E.before.high_outer E.after h h' (E.activeCobordism C w) c).symm
    · refine (E.before.low_inner E.after h h' (E.activeCobordism C w) j.succ c).trans
        (Eq.trans ?_ (E.before.high_inner E.after h h' (E.activeCobordism C w) j.succ c).symm)
      exact congrArg (fun y => E.before.holeComponent E.after h h' (E.activeCobordism C w)
        ⟨j.succ, y⟩) (Cobordism.high_id _ _).symm

/-- **The components of the cobordism of an exchange** are those of the cobordism in the small disk
and the curves of the two smoothings, identified along the parts that the exchange keeps. -/
theorem exists_desc {Z : Type} (φ : (X.smoothing a).Curve → Z) (ψ : (Y.smoothing a').Curve → Z)
    (χ : C.Component → Z)
    (hk : ∀ o, φ (X.stateCurve a (E.before.rest o)) = ψ (Y.stateCurve a' (E.after.rest o)))
    (h1 : ∀ c, φ (X.stateCurve a (E.before.inner ⟨0, c⟩)) = χ (C.low (L.stateCurve β c)))
    (h2 : ∀ c, ψ (Y.stateCurve a' (E.after.inner ⟨0, c⟩)) = χ (C.high (L'.stateCurve β' c))) :
    ∃ r : (E.surface h h' C).Component → Z, (∀ c, r ((E.surface h h' C).low c) = φ c) ∧
      (∀ c, r ((E.surface h h' C).high c) = ψ c) ∧ ∀ y, r (E.diskComponent h h' C y) = χ y := by
  let κ : ∀ j, ((E.context.piece j).smoothing (w j)).Curve → Z := fun j c =>
    φ ((E.before.stateIso h).curve ((OrientedPlanarArcCode.Assembly.partJoint E.context.arcs
      (activeState β w)).inner ⟨j.succ, c⟩))
  have hκ : ∀ j c, κ j ((E.context.piece j).stateCurve (w j) c) =
      φ (X.stateCurve a (E.before.inner ⟨j.succ, c⟩)) := fun j c =>
    congrArg φ (E.before.stateIso_inner h j.succ c)
  obtain ⟨r, r1, r2⟩ := (E.before.isGlued_surface E.after h h' (E.activeCobordism C w)).desc
    (fun c => φ (X.stateCurve a (E.before.outer c)))
    (fun y => Fin.cases (motive := fun i => (E.activeCobordism C w i).Component → Z) χ
      (fun j y => κ j (Cobordism.idCurve _ y)) y.1 y.2) fun ⟨i, q⟩ => by
    refine (congrArg (fun c => φ (X.stateCurve a c)) (E.before.isGlued.seam ⟨i, q⟩)).trans ?_
    cases i using Fin.cases with
    | zero => exact (h1 _).trans (congrArg (fun c => χ (C.low c)) (L.stateCurve_end β q))
    | succ j =>
      exact (hκ j _).symm.trans (congrArg (κ j) ((E.context.piece j).stateCurve_end (w j) q))
  refine ⟨r, fun c => ?_, fun c => ?_, fun y => r2 ⟨0, y⟩⟩
  · obtain ⟨c, rfl⟩ := X.stateCurve_surjective a c
    rcases E.before.isGlued.cover c with ⟨c, rfl⟩ | ⟨⟨i, c⟩, rfl⟩
    · exact r1 c
    · refine (congrArg r (E.before.low_inner E.after h h' (E.activeCobordism C w) i c)).trans
        ((r2 _).trans ?_)
      cases i using Fin.cases with
      | zero => exact (h1 c).symm
      | succ j => exact (congrArg (κ j) (Cobordism.idCurve_low _ _)).trans (hκ j c)
  · obtain ⟨c, rfl⟩ := Y.stateCurve_surjective a' c
    rcases E.after.isGlued.cover c with ⟨c, rfl⟩ | ⟨⟨i, c⟩, rfl⟩
    · exact (congrArg r (E.before.high_outer E.after h h' (E.activeCobordism C w) c)).trans
        ((r1 c).trans (hk (Quot.mk _ (Sum.inl c))))
    · refine (congrArg r (E.before.high_inner E.after h h' (E.activeCobordism C w) i c)).trans
        ((r2 _).trans ?_)
      cases i using Fin.cases with
      | zero => exact (h2 c).symm
      | succ j =>
        refine (congrArg (fun y => κ j (Cobordism.idCurve _ y)) (Cobordism.high_id _ _)).trans ?_
        exact (congrArg (κ j) (Cobordism.idCurve_low _ _)).trans ((hκ j c).trans
          (hk (Quot.mk _ (Sum.inr ⟨j, c⟩))))

/-- The weights of the components of the cobordism of an exchange are those in the small disk. -/
theorem weight_surface (x : Port (X.smoothing a) (Y.smoothing a')) :
    open Classical in (E.surface h h' C).weight x = C.weightIn
      (Finset.univ.filter fun p => E.diskComponent h h' C (Quotient.mk _ p) = Quotient.mk _ x) := by
  classical
  refine (E.before.weight_surface E.after h h' (E.activeCobordism C w) x).trans
    ((Fin.sum_univ_succ _).trans ((congrArg (_ + ·) (Finset.sum_eq_zero fun j _ => ?_)).trans
      (add_zero _)))
  exact Cobordism.weightIn_id _ _

theorem closed_surface : (E.surface h h' C).closed = C.closed := by
  refine (Fin.sum_univ_succ fun i => (E.activeCobordism C w i).closed).trans
    ((congrArg (_ + ·) (Finset.sum_eq_zero fun j _ => ?_)).trans (add_zero _))
  rfl

end Exchange

end BarNatan
