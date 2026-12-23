import Canon.HigherFusion.Ribbon.Proofs.IntervalTransport
import Canon.HigherFusion.Ribbon.Proofs.MoveLabels
import Canon.Lemmas.TangleGeneral.VertexHomotopy

/-!
# Tangles with fixed separated intervals

A level of the tangles labelled by frames of their normal planes is equivalent to its part with
any one separated family of intervals: the intervals of a family shrink inside themselves to
separated ones, and a move of the coordinates carries these to the given ones.

## Main definitions

* `HigherFusion.fixedIntervals`: the part of a level over a constant family of intervals.

## Main results

* `HigherFusion.isWeakEquivalence_fixedIntervals_ι`
-/

open CategoryTheory Opposite Simplicial HigherBord HigherTangle
open TangleGeneral.Generation TangleGeneral.Labels

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace HigherFusion

section

variable {r e n l m : ℕ} {P : Type} [TopologicalSpace P]
  {a : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
  {k : Fin (e + n) → ℕ}

/-- Boxes of intervals inside others lie inside their boxes. -/
theorem boxFamily_subset_of_within {d : ℕ} {k : Fin d → ℕ} {I J : ∀ i, IntSimplex (k i) l}
    (h : ∀ i, IntervalsWithin (I i) (J i)) : boxFamily J ⊆ boxFamily I :=
  fun q hq i => ⟨((h i 0 q.2).1).trans_lt (hq i).1, (hq i).2.trans_le ((h i _ q.2).2)⟩

/-- The labelled family cut down to intervals inside its own. -/
def labelledWithin (σ : LabelledSimplex a k l) (J : ∀ i, IntSimplex (k i) l)
    (hJ : ∀ i, IntervalsWithin (σ.I i) (J i)) : LabelledSimplex a k l :=
  labelledCut σ J (boxFamily_subset_of_within hJ) fun i j x hx _ h1 h2 =>
    σ.cut_submersive i j x hx ((hJ i j x.2.2).1.trans h1) (h2.trans (hJ i j x.2.2).2)

/-- Cutting to intervals inside commutes with restriction of the parameter. -/
theorem labelledWithin_spatial (f : Fin (m + 1) → Fin (l + 1)) (σ : LabelledSimplex a k l)
    (J : ∀ i, IntSimplex (k i) l) (hJ : ∀ i, IntervalsWithin (σ.I i) (J i))
    (J' : ∀ i, IntSimplex (k i) m) (hJ' : ∀ i, IntervalsWithin ((σ.spatial f).I i) (J' i))
    (h : (fun i => (J i).spatial f) = J') :
    (labelledWithin σ J hJ).spatial f = labelledWithin (σ.spatial f) J' hJ' := by
  subst h
  exact LabelledSimplex.ext_label (PBordSimplex.ext rfl rfl) fun _ _ _ => σ.label_congr rfl

/-- Cutting to its own intervals changes no family. -/
theorem labelledWithin_of_eq (σ : LabelledSimplex a k l) (J : ∀ i, IntSimplex (k i) l)
    (hJ : ∀ i, IntervalsWithin (σ.I i) (J i)) (h : J = σ.I) : labelledWithin σ J hJ = σ := by
  subst h
  exact LabelledSimplex.ext_label (PBordSimplex.ext rfl (Set.inter_eq_left.2 σ.subset_box))
    fun _ _ _ => σ.label_congr rfl

/-- Cutting depends on the intervals alone. -/
theorem labelledWithin_congr (σ : LabelledSimplex a k l) {J J' : ∀ i, IntSimplex (k i) l}
    (h : J = J') (hJ : ∀ i, IntervalsWithin (σ.I i) (J i))
    (hJ' : ∀ i, IntervalsWithin (σ.I i) (J' i)) :
    labelledWithin σ J hJ = labelledWithin σ J' hJ' := by
  subst h
  rfl

variable (a) in
/-- The part of a level of labelled tangles with one constant family of intervals. -/
def fixedIntervals (K : (Fin (e + n) → SimplexCategory)ᵒᵖ)
    (v : ∀ i, IntSimplex (K.unop i).len 0) : ((Labelled a).obj K).Subcomplex where
  obj _ := {σ | σ.I = fun i => (v i).spatial fun _ => 0}
  map f := fun _ hσ => funext fun i =>
    (congrArg (fun J => (J i).spatial f.unop.toOrderHom) hσ).trans
      ((IntSimplex.spatial_comp _ _ _).symm)

end

variable {k n l m : ℕ} {K : (Fin (k + n) → SimplexCategory)ᵒᵖ}

/-- The intervals shrunk towards separated ones by weights of the vertices. -/
def shrinkPath {d : ℕ} {N : Fin d → ℕ} (c : Fin (l + 1) → ℝ) (I : ∀ i, IntSimplex (N i) l)
    (i : Fin d) : IntSimplex (N i) l :=
  IntSimplex.conv c (I i) (shrunkFamily (I i))

/-- They stay inside. -/
theorem within_shrinkPath {d : ℕ} {N : Fin d → ℕ} (c : Fin (l + 1) → ℝ)
    (I : ∀ i, IntSimplex (N i) l) (i : Fin d) : IntervalsWithin (I i) (shrinkPath c I i) :=
  (intervalsWithin_refl _).conv (intervalsWithin_shrunkFamily _) c

/-- A family cut down to small separated intervals and moved to intervals `J`. -/
def toIntervals {N : Fin (k + n) → ℕ} (σ : LabelledSimplex (normalPlane k n) N l)
    (S : ∀ i, IntSimplex (N i) l) (hS : ∀ i, IntervalsWithin (σ.I i) (S i))
    (hS' : ∀ i, IsSeparatedFamily (S i)) (J : ∀ i, IntSimplex (N i) l)
    (hJ : ∀ i, IsSeparatedFamily (J i)) : LabelledSimplex (normalPlane k n) N l :=
  moveLabelled (transportMove J S hJ hS') (labelledWithin σ S hS)

/-- The intervals of the result. -/
theorem toIntervals_I {N : Fin (k + n) → ℕ} (σ : LabelledSimplex (normalPlane k n) N l)
    (S : ∀ i, IntSimplex (N i) l) (hS : ∀ i, IntervalsWithin (σ.I i) (S i))
    (hS' : ∀ i, IsSeparatedFamily (S i)) (J : ∀ i, IntSimplex (N i) l)
    (hJ : ∀ i, IsSeparatedFamily (J i)) : (toIntervals σ S hS hS' J hJ).I = J :=
  intervals_transportMove J S hJ hS'

/-- The passage depends on the intervals alone. -/
theorem toIntervals_congr {N : Fin (k + n) → ℕ} (σ : LabelledSimplex (normalPlane k n) N l)
    {S S' : ∀ i, IntSimplex (N i) l} (h : S = S') {J J' : ∀ i, IntSimplex (N i) l} (h' : J = J')
    (hS : ∀ i, IntervalsWithin (σ.I i) (S i)) (hS₁ : ∀ i, IsSeparatedFamily (S i))
    (hJ : ∀ i, IsSeparatedFamily (J i)) (hS' : ∀ i, IntervalsWithin (σ.I i) (S' i))
    (hS₁' : ∀ i, IsSeparatedFamily (S' i)) (hJ' : ∀ i, IsSeparatedFamily (J' i)) :
    toIntervals σ S hS hS₁ J hJ = toIntervals σ S' hS' hS₁' J' hJ' := by
  subst h h'
  rfl

/-- Towards the intervals themselves nothing is moved. -/
theorem toIntervals_self {N : Fin (k + n) → ℕ} (σ : LabelledSimplex (normalPlane k n) N l)
    (S : ∀ i, IntSimplex (N i) l) (hS : ∀ i, IntervalsWithin (σ.I i) (S i))
    (hS' : ∀ i, IsSeparatedFamily (S i)) (J : ∀ i, IntSimplex (N i) l) (h : J = S)
    (hJ : ∀ i, IsSeparatedFamily (J i)) :
    toIntervals σ S hS hS' J hJ = labelledWithin σ S hS :=
  moveLabelled_of_forall_eq _ (transportMove_self J S h hJ hS') _

/-- The passage commutes with restriction of the parameter. -/
theorem toIntervals_spatial {N : Fin (k + n) → ℕ} (f : Fin (m + 1) → Fin (l + 1))
    (σ : LabelledSimplex (normalPlane k n) N l)
    (S : ∀ i, IntSimplex (N i) l) (hS : ∀ i, IntervalsWithin (σ.I i) (S i))
    (hS' : ∀ i, IsSeparatedFamily (S i)) (J : ∀ i, IntSimplex (N i) l)
    (hJ : ∀ i, IsSeparatedFamily (J i)) :
    (toIntervals σ S hS hS' J hJ).spatial f =
      toIntervals (σ.spatial f) (fun i => (S i).spatial f) (fun i j _ => hS i j _)
        (fun i => (hS' i).spatial f) (fun i => (J i).spatial f) fun i => (hJ i).spatial f := by
  refine (moveLabelled_spatial _ f _).trans ?_
  rw [transportMove_spatial, labelledWithin_spatial f σ S hS (fun i => (S i).spatial f)
    (fun i j x => hS i j (ExtSimplex.map f x)) rfl]
  rfl

variable (v : ∀ i, IntSimplex (K.unop i).len 0)

/-- The constant family at given intervals. -/
abbrev constIntervals (l : ℕ) (i : Fin (k + n)) : IntSimplex (K.unop i).len l :=
  (v i).spatial fun _ : Fin (l + 1) => 0

variable {v}

/-- A family cut down to its shrunk intervals. -/
def shrunkLabelled {N : Fin (k + n) → ℕ} (σ : LabelledSimplex (normalPlane k n) N l) :
    LabelledSimplex (normalPlane k n) N l :=
  labelledWithin σ (fun i => shrunkFamily (σ.I i)) fun _ => intervalsWithin_shrunkFamily _

/-- Shrinking commutes with restriction of the parameter. -/
theorem shrunkLabelled_spatial {N : Fin (k + n) → ℕ} (f : Fin (m + 1) → Fin (l + 1))
    (σ : LabelledSimplex (normalPlane k n) N l) :
    (shrunkLabelled σ).spatial f = shrunkLabelled (σ.spatial f) :=
  labelledWithin_spatial f σ _ _ _ _ (funext fun _ => (shrunkFamily_spatial f _).symm)

/-- A family shrunk and moved to constant intervals. -/
def shrunkMoved {N : Fin (k + n) → ℕ} (w : ∀ i, IntSimplex (N i) 0)
    (hw : ∀ i, IsSeparatedFamily (w i)) (σ : LabelledSimplex (normalPlane k n) N l) :
    LabelledSimplex (normalPlane k n) N l :=
  toIntervals σ (fun i => shrunkFamily (σ.I i)) (fun _ => intervalsWithin_shrunkFamily _)
    (fun _ => isSeparatedFamily_shrunkFamily _) (fun i => (w i).spatial fun _ => 0) fun i =>
      (hw i).spatial _

/-- Shrinking and moving commutes with restriction of the parameter. -/
theorem shrunkMoved_spatial {N : Fin (k + n) → ℕ} (w : ∀ i, IntSimplex (N i) 0)
    (hw : ∀ i, IsSeparatedFamily (w i)) (f : Fin (m + 1) → Fin (l + 1))
    (σ : LabelledSimplex (normalPlane k n) N l) :
    (shrunkMoved w hw σ).spatial f = shrunkMoved w hw (σ.spatial f) :=
  (toIntervals_spatial f σ _ _ _ _ _).trans (toIntervals_congr _
    (funext fun _ => (shrunkFamily_spatial f _).symm)
    (funext fun _ => (IntSimplex.spatial_comp _ _ _).symm) _ _ _ _ _ _)

/-- Shrinking and moving to the given intervals, on a level. -/
def shrinkToIntervals (hv : ∀ i, IsSeparatedFamily (v i)) :
    (Labelled (normalPlane k n)).obj K ⟶ (Labelled (normalPlane k n)).obj K where
  app L := TypeCat.ofHom (shrunkMoved v hv)
  naturality L L' f := by
    ext σ : 3
    exact (shrunkMoved_spatial v hv f.unop.toOrderHom σ).symm

/-- The inverse of the inclusion. -/
def toFixedIntervals (hv : ∀ i, IsSeparatedFamily (v i)) :
    (Labelled (normalPlane k n)).obj K ⟶ fixedIntervals (normalPlane k n) K v :=
  SSet.Subcomplex.lift (shrinkToIntervals hv)
    (by
      rintro L _ ⟨σ, rfl⟩
      exact toIntervals_I σ (fun i => shrunkFamily (σ.I i))
        (fun i => intervalsWithin_shrunkFamily _) (fun _ => isSeparatedFamily_shrunkFamily _) _
          fun i => (hv i).spatial _)

/-- Cutting to smaller intervals is homotopic to the identity. -/
theorem mk_labelledWithin_eq_id {X : SSet.{0}} (f : X ⟶ (Labelled (normalPlane k n)).obj K)
    (g : X ⟶ (Labelled (normalPlane k n)).obj K)
    (hg : ∀ L (x : X.obj L), g.app L x = labelledWithin (f.app L x)
      (fun i => shrunkFamily ((f.app L x).I i)) fun i => intervalsWithin_shrunkFamily _) :
    HigherCat.HomotopyClass.mk g = HigherCat.HomotopyClass.mk f := by
  refine (TangleGeneral.mk_eq_of_vertexValues (fun L c x => labelledWithin (f.app L x)
    (shrinkPath c (f.app L x).I) (within_shrinkPath c _)) ?_ (fun L x => ?_) fun L x => ?_).symm
  · intro L L' φ c x
    have h := NatTrans.naturality_apply f φ x
    refine Eq.trans (labelledWithin_spatial φ.unop.toOrderHom (f.app L x) _ _
      (shrinkPath (c ∘ φ.unop.toOrderHom) ((f.app L x).spatial φ.unop.toOrderHom).I)
      (within_shrinkPath _ _) (funext fun i => ?_)) ?_
    · refine (IntSimplex.conv_spatial _ _ _ _).trans ?_
      rw [← shrunkFamily_spatial]
      rfl
    · rw [h]
      rfl
  · exact labelledWithin_of_eq _ _ _ (funext fun _ => IntSimplex.conv_eq_left (fun _ => rfl) _ _)
  · exact (labelledWithin_congr _ (funext fun _ => IntSimplex.conv_eq_right (fun _ => rfl) _ _)
      _ _).trans (hg L x).symm

/-- The inclusion of the tangles with fixed separated intervals is a weak equivalence. -/
theorem isWeakEquivalence_fixedIntervals_ι (hv : ∀ i, IsSeparatedFamily (v i)) :
    HigherCat.IsWeakEquivalence (fixedIntervals (normalPlane k n) K v).ι := by
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _ (toFixedIntervals hv) ?_ ?_
  · refine (TangleGeneral.mk_eq_of_vertexValues
      (X := (fixedIntervals (normalPlane k n) K v : SSet.{0}))
      (Y := (fixedIntervals (normalPlane k n) K v : SSet.{0})) (fun L c σ =>
      ⟨toIntervals σ.1 (shrinkPath c σ.1.I) (within_shrinkPath c _)
        (fun i => IsSeparatedFamily.conv ?_ (isSeparatedFamily_shrunkFamily _) c)
        (constIntervals v L.unop.len) fun i => (hv i).spatial _, ?_⟩)
      ?_ (fun L σ => ?_) fun L σ => ?_).symm
    · have h : σ.1.I = constIntervals v L.unop.len := σ.2
      rw [h]
      exact (hv i).spatial _
    · exact toIntervals_I σ.1 _ _ _ _ fun i => (hv i).spatial _
    · intro L L' φ c σ
      refine Subtype.ext ((toIntervals_spatial φ.unop.toOrderHom σ.1 _ _ _ _ _).trans ?_)
      refine toIntervals_congr _ (funext fun i => ?_)
        (funext fun _ => (IntSimplex.spatial_comp _ _ _).symm) _ _ _ _ _ _
      refine (IntSimplex.conv_spatial _ _ _ _).trans ?_
      rw [← shrunkFamily_spatial]
      rfl
    · have hI : σ.1.I = constIntervals v L.unop.len := σ.2
      have hs : shrinkPath (fun _ => (0 : ℝ)) σ.1.I = σ.1.I :=
        funext fun _ => IntSimplex.conv_eq_left (fun _ => rfl) _ _
      refine Subtype.ext ((toIntervals_self _ _ _ _ _ (hs.trans hI).symm _).trans ?_)
      exact labelledWithin_of_eq _ _ _ hs
    · refine Subtype.ext ?_
      change toIntervals σ.1 _ _ _ _ _ = shrunkMoved v hv σ.1
      exact toIntervals_congr σ.1
        (funext fun _ => IntSimplex.conv_eq_right (fun _ => rfl) _ _) rfl _ _ _ _ _ _
  · let sh : (Labelled (normalPlane k n)).obj K ⟶ (Labelled (normalPlane k n)).obj K :=
      { app := fun L => TypeCat.ofHom shrunkLabelled
        naturality := fun L L' f => by
          ext σ : 3
          exact (shrunkLabelled_spatial f.unop.toOrderHom σ).symm }
    have h₁ : HigherCat.HomotopyClass.mk sh = HigherCat.HomotopyClass.mk (𝟙 _) :=
      mk_labelledWithin_eq_id (𝟙 _) sh fun _ _ => rfl
    refine Eq.trans ?_ h₁
    refine TangleGeneral.mk_eq_of_vertexValues (X := (Labelled (normalPlane k n)).obj K)
      (Y := (Labelled (normalPlane k n)).obj K)
      (fun L c (σ : LabelledSimplex (normalPlane k n) _ L.unop.len) =>
      toIntervals σ (fun i => shrunkFamily (σ.I i)) (fun i => intervalsWithin_shrunkFamily _)
        (fun _ => isSeparatedFamily_shrunkFamily _)
        (fun i => IntSimplex.conv c (constIntervals v L.unop.len i) (shrunkFamily (σ.I i)))
        fun i => IsSeparatedFamily.conv ((hv i).spatial _) (isSeparatedFamily_shrunkFamily _) c)
      ?_ (fun L σ => ?_) fun L σ => ?_
    · intro L L' φ c σ
      refine (toIntervals_spatial φ.unop.toOrderHom σ _ _ _ _ _).trans ?_
      refine toIntervals_congr _ (funext fun i => (shrunkFamily_spatial _ _).symm)
        (funext fun i => ?_) _ _ _ _ _ _
      refine (IntSimplex.conv_spatial _ _ _ _).trans ?_
      rw [← shrunkFamily_spatial, ← IntSimplex.spatial_comp]
      rfl
    · change toIntervals σ _ _ _ _ _ = shrunkMoved v hv σ
      exact toIntervals_congr σ rfl
        (funext fun _ => IntSimplex.conv_eq_left (fun _ => rfl) _ _) _ _ _ _ _ _
    · exact toIntervals_self σ _ _ _ _
        (funext fun _ => IntSimplex.conv_eq_right (fun _ => rfl) _ _) _

end HigherFusion

end
