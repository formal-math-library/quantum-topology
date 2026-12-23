/-
A link diagram in a hole of a planar arc diagram.
-/
import Canon.Lemmas.BarNatan.Union.OfCurves

/-!
# Link diagrams in the holes of arc diagrams

A link diagram in a hole without marked points lies in one region of the rest of the diagram.  When
this region is named as the outer one, the record of the whole diagram is the union of the record of
the link diagram and of the record with an empty hole.

## Main definitions and results

* `BarNatan.OrientedTangleDiagram.withBase`: the record with another region as the outer one.
* `BarNatan.OrientedPlanarArcCode.Assembly.exists_union`: the record is a union.
-/

namespace BarNatan

open Set

/-- The record of a link diagram with the region `r` as the outer one. -/
def OrientedTangleDiagram.withBase (X : OrientedTangleDiagram []) (r : Fin X.regions) :
    OrientedTangleDiagram [] where
  __ := X
  base o := o.elim r fun c => X.base (some c)
  isRegions := ⟨X.isRegions.1, X.isRegions.2.1, ⟨fun q => q.elim0, X.isRegions.2.2.1.2⟩,
    X.isRegions.2.2.2⟩

/-- The empty link diagram has no curves. -/
instance : IsEmpty (OrientedTangleDiagram.circles 0 Fin.elim0).Strand :=
  ⟨fun c => by
    rcases c.exists_rep with ⟨q | c, -⟩ | ⟨l, -⟩
    exacts [q.elim0, c.1.elim0, l.elim0]⟩

namespace OrientedPlanarArcCode.Assembly

variable {d : ℕ} {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [] ss) []}
  {T : ∀ j, OrientedTangleDiagram (ss j)} {X P W : OrientedTangleDiagram []}

theorem exists_union (A₀ : D.Assembly (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) P)
    (A : D.Assembly (withActive X T) W) :
    ∃ u : OrientedTangleDiagram.Union X (P.withBase (A₀.innerRegion ⟨0, (0 : Fin 1)⟩))
        (W.withBase (A.innerRegion ⟨0, X.base none⟩)),
      (∀ c, u.crossing (.inl c) = A.cross ⟨0, c⟩) ∧ W.base none = u.regionRight (P.base none) ∧
        (∀ c, u.strand c = A.inner ⟨0, c⟩) ∧
        (∀ c, u.swap.strand (A₀.outer c) = A.outer c) ∧
        ∀ (j : Fin d) c, u.swap.strand (A₀.inner ⟨j.succ, c⟩) = A.inner ⟨j.succ, c⟩ := by
  let X₀ : OrientedTangleDiagram [] := .circles 0 Fin.elim0
  -- the crossings
  let N (i) : Fin (withActive X T i).numCrossings → Fin X.numCrossings ⊕ Fin P.numCrossings :=
    Fin.cases Sum.inl (fun j c => .inr (A₀.cross ⟨j.succ, c⟩)) i
  let N' (i) : Fin (withActive X₀ T i).numCrossings → Fin W.numCrossings :=
    Fin.cases (fun c : Fin 0 => c.elim0) (fun j c => A.cross ⟨j.succ, c⟩) i
  let F : Fin X.numCrossings ⊕ Fin P.numCrossings → Fin W.numCrossings :=
    Sum.elim (fun c => A.cross ⟨0, c⟩) fun c => N' _ (A₀.cross.symm c).2
  have hF : ∀ (j : Fin d) c, F (.inr (A₀.cross ⟨j.succ, c⟩)) = A.cross ⟨j.succ, c⟩ := fun j c =>
    congrArg (fun y : Σ i, Fin (withActive X₀ T i).numCrossings => N' y.1 y.2)
      (A₀.cross.symm_apply_apply ⟨j.succ, c⟩)
  let F' : Fin W.numCrossings → Fin X.numCrossings ⊕ Fin P.numCrossings :=
    fun c => N _ (A.cross.symm c).2
  have hF' : ∀ x, F' (A.cross x) = N x.1 x.2 := fun x =>
    congrArg (fun y : Σ i, Fin (withActive X T i).numCrossings => N y.1 y.2)
      (A.cross.symm_apply_apply x)
  let e : Fin X.numCrossings ⊕ Fin P.numCrossings ≃ Fin W.numCrossings :=
    { toFun := F
      invFun := F'
      left_inv := by
        rintro (c | c)
        · exact hF' ⟨0, c⟩
        · obtain ⟨⟨i, c⟩, rfl⟩ := A₀.cross.surjective c
          induction i using Fin.cases with
          | zero => exact Fin.elim0 c
          | succ j => exact (congrArg F' (hF j c)).trans (hF' ⟨j.succ, c⟩)
      right_inv := fun c => by
        obtain ⟨⟨i, c⟩, rfl⟩ := A.cross.surjective c
        refine (congrArg F (hF' ⟨i, c⟩)).trans ?_
        induction i using Fin.cases with
        | zero => rfl
        | succ j => exact hF j c }
  -- the curves
  obtain ⟨f, f1, f2⟩ := A₀.isGlued.desc A.outer
    (fun x => Fin.cases (motive := fun i => (withActive X₀ T i).Strand → W.Strand)
      (fun c => isEmptyElim (α := X₀.Strand) c) (fun j c => A.inner ⟨j.succ, c⟩) x.1 x.2)
    fun ⟨i, q⟩ => by
      induction i using Fin.cases with
      | zero => exact Fin.elim0 q
      | succ j => exact A.isGlued.seam ⟨j.succ, q⟩
  obtain ⟨k, k1, k2⟩ := A.isGlued.desc (fun c => .inr (A₀.outer c))
    (fun x => Fin.cases (motive := fun i => (withActive X T i).Strand → X.Strand ⊕ P.Strand)
      Sum.inl (fun j c => .inr (A₀.inner ⟨j.succ, c⟩)) x.1 x.2)
    fun ⟨i, q⟩ => by
      induction i using Fin.cases with
      | zero => exact Fin.elim0 q
      | succ j => exact congrArg Sum.inr (A₀.isGlued.seam ⟨j.succ, q⟩)
  have hf : Function.Bijective (Sum.elim (fun c => A.inner ⟨0, c⟩) f) := by
    refine Function.bijective_iff_has_inverse.2 ⟨k, ?_, fun c => ?_⟩
    · rintro (c | c)
      · exact k2 ⟨0, c⟩
      · rcases A₀.isGlued.cover c with ⟨x, rfl⟩ | ⟨⟨i, x⟩, rfl⟩
        · exact (congrArg k (f1 x)).trans (k1 x)
        · induction i using Fin.cases with
          | zero => exact isEmptyElim (α := X₀.Strand) x
          | succ j => exact (congrArg k (f2 ⟨j.succ, x⟩)).trans (k2 ⟨j.succ, x⟩)
    · rcases A.isGlued.cover c with ⟨x, rfl⟩ | ⟨⟨i, x⟩, rfl⟩
      · exact (congrArg _ (k1 x)).trans (f1 x)
      · refine (congrArg _ (k2 ⟨i, x⟩)).trans ?_
        induction i using Fin.cases with
        | zero => rfl
        | succ j => exact f2 ⟨j.succ, x⟩
  -- the regions
  obtain ⟨g, g1, g2⟩ := A₀.isGlued_region.desc A.outerRegion
    (fun x => Fin.cases (motive := fun i => Fin (withActive X₀ T i).regions → Fin W.regions)
      (fun _ => A.innerRegion ⟨0, X.base none⟩) (fun j a => A.innerRegion ⟨j.succ, a⟩) x.1 x.2)
    fun ⟨i, q⟩ => by
      induction i using Fin.cases with
      | zero =>
        rcases q with _ | q
        · exact A.isGlued_region.seam ⟨0, none⟩
        · exact Fin.elim0 q
      | succ j => exact A.isGlued_region.seam ⟨j.succ, q⟩
  obtain ⟨h, h1, h2⟩ := A.isGlued_region.desc A₀.outerRegion
    (fun x => Fin.cases (motive := fun i => Fin (withActive X T i).regions → Fin P.regions)
      (fun _ => A₀.innerRegion ⟨0, (0 : Fin 1)⟩) (fun j a => A₀.innerRegion ⟨j.succ, a⟩) x.1 x.2)
    fun ⟨i, q⟩ => by
      induction i using Fin.cases with
      | zero =>
        rcases q with _ | q
        · exact A₀.isGlued_region.seam ⟨0, none⟩
        · exact Fin.elim0 q
      | succ j => exact A₀.isGlued_region.seam ⟨j.succ, q⟩
  obtain ⟨h', h1', h2'⟩ := A.isGlued_region.desc (fun _ => X.base none)
    (fun x => Fin.cases (motive := fun i => Fin (withActive X T i).regions → Fin X.regions)
      (fun a => a) (fun _ _ => X.base none) x.1 x.2)
    fun ⟨i, q⟩ => by
      induction i using Fin.cases with
      | zero =>
        rcases q with _ | q
        · rfl
        · exact Fin.elim0 q
      | succ j => rfl
  have hg : ∀ b, h (g b) = b ∧ h' (g b) = X.base none := fun b => by
    rcases A₀.isGlued_region.cover b with ⟨x, rfl⟩ | ⟨⟨i, x⟩, rfl⟩
    · exact ⟨(congrArg h (g1 x)).trans (h1 x), (congrArg h' (g1 x)).trans (h1' x)⟩
    · induction i using Fin.cases with
      | zero =>
        obtain rfl : x = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact ⟨(congrArg h (g2 ⟨0, _⟩)).trans (h2 ⟨0, _⟩),
          (congrArg h' (g2 ⟨0, _⟩)).trans (h2' ⟨0, _⟩)⟩
      | succ j => exact ⟨(congrArg h (g2 ⟨j.succ, x⟩)).trans (h2 ⟨j.succ, x⟩),
          (congrArg h' (g2 ⟨j.succ, x⟩)).trans (h2' ⟨j.succ, x⟩)⟩
  -- the ends of the curves
  have hP : ∀ {p : ArcEnd (Fin P.numCrossings) (fun _ => 4) 0 → Prop},
      (∀ (j : Fin d) c q, p (Sum.inr ⟨A₀.cross ⟨j.succ, c⟩, q⟩)) → ∀ x, p x := fun {p} hp x => by
    rcases x with q | ⟨c, q⟩
    · exact q.elim0
    · obtain ⟨⟨i, c⟩, rfl⟩ := A₀.cross.surjective c
      induction i using Fin.cases with
      | zero => exact Fin.elim0 c
      | succ j => exact hp j c q
  have he : ∀ (j : Fin d) c q, crossingPoint (e ∘ Sum.inr)
      (Sum.inr ⟨A₀.cross ⟨j.succ, c⟩, q⟩) = Sum.inr ⟨A.cross ⟨j.succ, c⟩, q⟩ := fun j c q =>
    congrArg (fun c : Fin W.numCrossings => (Sum.inr ⟨c, q⟩ :
      ArcEnd (Fin W.numCrossings) (fun _ => 4) 0)) (hF j c)
  have hx : ∀ x : ArcEnd (Fin X.numCrossings) (fun _ => 4) 0, A.inner ⟨0, Curves.thru x⟩ =
      Curves.thru (crossingPoint (e ∘ Sum.inl) x) := fun x => by
    rcases x with q | ⟨c, p⟩
    exacts [q.elim0, A.inner_dart 0 c p]
  have hx' : ∀ x : ArcEnd (Fin P.numCrossings) (fun _ => 4) 0, f (Curves.thru x) =
      Curves.thru (crossingPoint (e ∘ Sum.inr) x) := hP fun j c q => by
    rw [he, ← A₀.inner_dart, f2 ⟨j.succ, _⟩]
    exact A.inner_dart j.succ c q
  have ho : ∀ c, W.oddOver (e (.inr c)) = P.oddOver c := fun c => by
    obtain ⟨⟨i, c⟩, rfl⟩ := A₀.cross.surjective c
    induction i using Fin.cases with
    | zero => exact Fin.elim0 c
    | succ j => exact (congrArg W.oddOver (hF j c)).trans ((A.oddOver_cross ⟨j.succ, c⟩).trans
        (A₀.oddOver_cross ⟨j.succ, c⟩).symm)
  have ht : ∀ x : ArcEnd (Fin X.numCrossings) (fun _ => 4) 0,
      W.start (crossingPoint (e ∘ Sum.inl) x) = X.start x := fun x => by
    rcases x with q | ⟨c, p⟩
    exacts [q.elim0, A.start_cross ⟨0, c⟩ p]
  have ht' : ∀ x : ArcEnd (Fin P.numCrossings) (fun _ => 4) 0,
      W.start (crossingPoint (e ∘ Sum.inr) x) = P.start x := hP fun j c q => by
    rw [he, A₀.start_cross]
    exact A.start_cross ⟨j.succ, c⟩ q
  obtain ⟨u, hu, hr, hl, hs⟩ := OrientedTangleDiagram.exists_union_of_strand
    (X := X) (Y := P.withBase (A₀.innerRegion ⟨0, (0 : Fin 1)⟩))
    (Z := W.withBase (A.innerRegion ⟨0, X.base none⟩)) e
    (f := fun c => A.inner ⟨0, c⟩) (f' := f) hf (g := fun a => A.innerRegion ⟨0, a⟩) (g' := g)
    hx hx' (fun c => A.oddOver_cross ⟨0, c⟩) ho ht ht'
    (fun a b hab => (h2' ⟨0, a⟩).symm.trans ((congrArg h' hab).trans (h2' ⟨0, b⟩)))
    (fun a b hab => (hg a).1.symm.trans ((congrArg h hab).trans (hg b).1))
    (fun a b => ⟨fun hab => ⟨(h2' ⟨0, a⟩).symm.trans ((congrArg h' hab).trans (hg b).2),
      (hg b).1.symm.trans ((congrArg h hab.symm).trans (h2 ⟨0, a⟩))⟩, fun ⟨ha, hb⟩ => by
        subst ha
        exact (g2 ⟨0, (0 : Fin 1)⟩).symm.trans (congrArg g hb.symm)⟩)
    (fun c => by
      rcases A.isGlued_region.cover c with ⟨x, rfl⟩ | ⟨⟨i, x⟩, rfl⟩
      · exact .inr ⟨_, g1 x⟩
      · induction i using Fin.cases with
        | zero => exact .inl ⟨x, rfl⟩
        | succ j => exact .inr ⟨_, g2 ⟨j.succ, x⟩⟩)
    rfl (A.rightLeft_inner 0) (fun c => by
      show W.rightLeft (f c) = (P.rightLeft c).map g g
      rcases A₀.isGlued.cover c with ⟨x, rfl⟩ | ⟨⟨i, x⟩, rfl⟩
      · rw [f1, A.rightLeft_outer, A₀.rightLeft_outer]
        exact Prod.ext (g1 _).symm (g1 _).symm
      · induction i using Fin.cases with
        | zero => exact isEmptyElim (α := X₀.Strand) x
        | succ j =>
          rw [f2 ⟨j.succ, x⟩, A₀.rightLeft_inner]
          exact (A.rightLeft_inner j.succ x).trans
            (Prod.ext (g2 ⟨j.succ, _⟩).symm (g2 ⟨j.succ, _⟩).symm))
  refine ⟨u, fun c => congrArg (fun e => e (Sum.inl c)) hu, ?_, hl, fun c => (hs _).trans (f1 c),
    fun j c => (hs _).trans (f2 ⟨j.succ, c⟩)⟩
  rw [hr, A.base_none, A₀.base_none]
  exact (g1 _).symm

end OrientedPlanarArcCode.Assembly

end BarNatan
