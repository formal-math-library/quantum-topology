import Canon.HigherFusion.Ribbon.OrientedTangle
import Canon.HigherFusion.Ribbon.Proofs.FrameLabels
import Canon.TangleGeneral.Continuous.Proofs.Descent

/-!
# Oriented framed tangles as tangles labelled by frames

The trivialisation of the normal bundle of an oriented framed tangle is a frame of its normal
planes, so the space of oriented framed tangles is the space of tangles labelled by frames.  In
particular it presents a monoidal higher category with duals.

## Main definitions

* `HigherFusion.OrientedTangSimplex.toLabelled`, `HigherFusion.OrientedTangSimplex.ofLabelled`:
  the two readings of a family.
* `HigherFusion.orientedTangIso`: the isomorphism with the space of labelled tangles.

## Main results

* `HigherFusion.exists_completion_orientedTang`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Labels

noncomputable section

namespace HigherFusion

/-- The coordinates of a vector of space. -/
def spaceCoords : TangleSpace 2 1 →L[ℝ] (Fin 3 → ℝ) :=
  (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) (Fin 3 → ℝ)).comp
    ((euclid 0 3).symm : TangleSpace 2 1 →L[ℝ] (Fin 0 → ℝ) × (Fin 3 → ℝ))

/-- The vector of space with given coordinates. -/
def spaceVector : (Fin 3 → ℝ) →L[ℝ] TangleSpace 2 1 :=
  ((euclid 0 3 : (Fin 0 → ℝ) × (Fin 3 → ℝ) →L[ℝ] TangleSpace 2 1)).comp
    (ContinuousLinearMap.inr ℝ (Fin 0 → ℝ) (Fin 3 → ℝ))

/-- The vector with the coordinates of a vector is that vector. -/
theorem spaceVector_spaceCoords (v : TangleSpace 2 1) : spaceVector (spaceCoords v) = v := by
  have h : ((0 : Fin 0 → ℝ), spaceCoords v) = (euclid 0 3).symm v :=
    Prod.ext (Subsingleton.elim _ _) rfl
  exact (congrArg (euclid 0 3) h).trans ((euclid 0 3).apply_symm_apply v)

/-- The coordinates of the vector with given coordinates. -/
theorem spaceCoords_spaceVector (u : Fin 3 → ℝ) : spaceCoords (spaceVector u) = u :=
  congrArg Prod.snd ((euclid 0 3).symm_apply_apply (0, u))

/-- A trivialisation read on space. -/
def frameOfNormal (ν : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :
    TangleSpace 2 1 →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
    (ν.comp spaceCoords)

/-- A frame read on coordinates. -/
def normalOfFrame (L : TangleSpace 2 1 →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ((EuclideanSpace.equiv (Fin 2) ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ))).comp
    (L.comp spaceVector)

/-- The frame of the trivialisation of a frame. -/
theorem frameOfNormal_normalOfFrame (L : TangleSpace 2 1 →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    frameOfNormal (normalOfFrame L) = L :=
  ContinuousLinearMap.ext fun v =>
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm_apply_apply _).trans
      (congrArg L (spaceVector_spaceCoords v))

/-- The trivialisation of the frame of a trivialisation. -/
theorem normalOfFrame_frameOfNormal (ν : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :
    normalOfFrame (frameOfNormal ν) = ν :=
  ContinuousLinearMap.ext fun u =>
    ((EuclideanSpace.equiv (Fin 2) ℝ).apply_symm_apply _).trans
      (congrArg ν (spaceCoords_spaceVector u))

/-- The point of a family under a point of its fibres. -/
def totalPoint {l : ℕ} (q : TangleSpace 2 1 × ExtSimplex l) : Total 0 3 l :=
  (fun i => q.1 (Sum.inl i), fun j => q.1 (Sum.inr j), q.2)

/-- The point of the fibres under a point of a family. -/
def fibrePoint {l : ℕ} (x : Total 0 3 l) : TangleSpace 2 1 × ExtSimplex l :=
  (euclid 0 3 (x.1, x.2.1), x.2.2)

/-- The point under the point of the fibres is the point. -/
theorem totalPoint_fibrePoint {l : ℕ} (x : Total 0 3 l) : totalPoint (fibrePoint x) = x := rfl

/-- The point of the fibres under the point of a family is that point. -/
theorem fibrePoint_totalPoint {l : ℕ} (q : TangleSpace 2 1 × ExtSimplex l) :
    fibrePoint (totalPoint q) = q := by
  refine Prod.ext ?_ rfl
  ext (i | i)
  · exact i.elim0
  · rfl

/-- The point of the fibres depends continuously on the point. -/
theorem continuous_fibrePoint {l : ℕ} : Continuous (fibrePoint (l := l)) :=
  ((euclid 0 3).continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
    (continuous_snd.comp continuous_snd)

/-- The tangent space of a fibre consists of the vertical tangent vectors of the family. -/
theorem mem_tangentSpace_fibre_iff {k : Fin 3 → ℕ} {l : ℕ} (B : PBordSimplex 0 1 3 k l)
    {q : TangleSpace 2 1 × ExtSimplex l} (hq : totalPoint q ∈ B.M) (v : TangleSpace 2 1) :
    v ∈ tangentSpace (fibre B.M q.2) q.1 ↔
      ((0, spaceCoords v, 0) : Ambient 0 3 l) ∈
        tangentSpace (Total.toAmbient '' B.M) (totalPoint q).toAmbient := by
  have h := HigherTangle.Bridge.tangentSpace_fibre_bord B hq
  have hp : euclid 0 3 ((totalPoint q).1, (totalPoint q).2.1) = q.1 :=
    congrArg Prod.fst (fibrePoint_totalPoint q)
  rw [hp] at h
  change v ∈ tangentSpace (fibre B.M (totalPoint q).2.2) q.1 ↔ _
  rw [h, verticalPlane, Submodule.mem_map_equiv]
  have e : (euclid 0 3).toLinearEquiv.symm v = ((0 : Fin 0 → ℝ), spaceCoords v) :=
    Prod.ext (Subsingleton.elim _ _) rfl
  rw [e]
  exact Iff.rfl

namespace OrientedTangSimplex

variable {k k' : Fin 3 → ℕ} {l m : ℕ}

/-- A family of oriented framed tangles, labelled by the frames of its trivialisation. -/
def toLabelled (σ : OrientedTangSimplex k l) : LabelledSimplex (normalPlane 2 1) k l where
  toPBordSimplex := σ.toPBordSimplex
  isSubmanifold s x hx :=
    TangleGeneral.Continuous.exists_isLocalEquationAt_fibre (c := 2) σ.toPBordSimplex hx
  label := ⟨fun q => ⟨frameOfNormal (σ.normal (totalPoint q.1)),
      injective_adjoint_of_surjective fun w => by
        obtain ⟨u, hu⟩ := σ.surjective_normal (totalPoint q.1) q.2
            (EuclideanSpace.equiv (Fin 2) ℝ w)
        refine ⟨spaceVector u, ?_⟩
        change (EuclideanSpace.equiv (Fin 2) ℝ).symm
          (σ.normal (totalPoint q.1) (spaceCoords (spaceVector u))) = w
        rw [spaceCoords_spaceVector, hu, ContinuousLinearEquiv.symm_apply_apply]⟩, by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const.clm_comp ((σ.continuousOn_normal.comp_continuous
      (by unfold totalPoint; fun_prop) fun q => q.2).clm_comp continuous_const))⟩
  toSubmodule_label q := by
    rw [toSubmodule_normalPlane, StableFraming.gaussPlane_self]
    refine congrArg Submodule.orthogonal (Submodule.ext fun v => ?_)
    rw [mem_tangentSpace_fibre_iff σ.toPBordSimplex q.2,
      ← σ.normal_eq_zero_iff (totalPoint q.1) q.2]
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.map_eq_zero_iff

open scoped Classical in
/-- A family of tangles labelled by frames, as oriented framed tangles. -/
def ofLabelled (σ : LabelledSimplex (normalPlane 2 1) k l) : OrientedTangSimplex k l where
  toPBordSimplex := σ.toPBordSimplex
  normal x := if h : x ∈ σ.M then normalOfFrame (σ.label ⟨fibrePoint x, h⟩).1 else 0
  normal_eq_zero x hx := dif_neg hx
  continuousOn_normal := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (f := fun x : σ.M => normalOfFrame (σ.label ⟨fibrePoint x.1, x.2⟩).1)
      ?_ fun x => Eq.symm ((Set.domRestrict_apply _ _ x).trans (dif_pos x.2))
    exact continuous_const.clm_comp (((continuous_subtype_val.comp (σ.label.continuous.comp
      ((continuous_fibrePoint.comp continuous_subtype_val).subtype_mk fun x => x.2)))).clm_comp
        continuous_const)
  surjective_normal x hx w := by
    rw [dif_pos hx]
    obtain ⟨v, hv⟩ := surjective_frame (σ.label ⟨fibrePoint x, hx⟩)
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm w)
    refine ⟨spaceCoords v, ?_⟩
    change EuclideanSpace.equiv (Fin 2) ℝ
      ((σ.label ⟨fibrePoint x, hx⟩).1 (spaceVector (spaceCoords v))) = w
    rw [spaceVector_spaceCoords, hv, ContinuousLinearEquiv.apply_symm_apply]
  normal_eq_zero_iff x hx v := by
    rw [dif_pos hx]
    have h := SetLike.ext_iff.1 (ker_label σ ⟨fibrePoint x, hx⟩) (spaceVector v)
    rw [mem_tangentSpace_fibre_iff σ.toPBordSimplex (q := fibrePoint x) hx, spaceCoords_spaceVector]
        at h
    exact (EuclideanSpace.equiv (Fin 2) ℝ).map_eq_zero_iff.trans h

/-- Reading frames back gives the trivialisation. -/
theorem ofLabelled_toLabelled (σ : OrientedTangSimplex k l) : ofLabelled σ.toLabelled = σ :=
  ext_normal rfl fun x hx => by
    refine (dif_pos hx).trans ?_
    exact (normalOfFrame_frameOfNormal _).trans rfl

/-- Reading trivialisations back gives the frames. -/
theorem toLabelled_ofLabelled (σ : LabelledSimplex (normalPlane 2 1) k l) :
    (ofLabelled σ).toLabelled = σ :=
  LabelledSimplex.ext_label rfl fun q hq hq' => Subtype.ext <| by
    change frameOfNormal ((ofLabelled σ).normal (totalPoint q)) = _
    rw [show (ofLabelled σ).normal (totalPoint q) = _ from dif_pos hq',
      frameOfNormal_normalOfFrame]
    exact congrArg Subtype.val (σ.label_congr (fibrePoint_totalPoint q))

/-- Frames commute with pullback along the parameters. -/
theorem toLabelled_spatial (f : Fin (m + 1) → Fin (l + 1)) (σ : OrientedTangSimplex k l) :
    (σ.spatial f).toLabelled = σ.toLabelled.spatial f :=
  LabelledSimplex.ext_label rfl fun q hq _ => Subtype.ext <|
    congrArg frameOfNormal (spatial_normal f σ (x := totalPoint q) hq)

/-- Frames commute with selection of intervals. -/
theorem toLabelled_reindex (g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1))
    (σ : OrientedTangSimplex k l) : (σ.reindex g).toLabelled = σ.toLabelled.reindex g :=
  LabelledSimplex.ext_label rfl fun q hq _ => Subtype.ext <|
    congrArg frameOfNormal (reindex_normal g σ (x := totalPoint q) hq)

/-- Oriented framed tangles and tangles labelled by frames are in bijection. -/
def labelledEquiv : OrientedTangSimplex k l ≃ LabelledSimplex (normalPlane 2 1) k l :=
  ⟨toLabelled, ofLabelled, ofLabelled_toLabelled, toLabelled_ofLabelled⟩

end OrientedTangSimplex

/-- The space of oriented framed tangles is the space of tangles labelled by frames. -/
def orientedTangIso : OrientedTang ≅ Labelled (normalPlane 2 1) :=
  NatIso.ofComponents (fun K => NatIso.ofComponents
      (fun L => Equiv.toIso OrientedTangSimplex.labelledEquiv) fun {L L'} f => by
        ext σ : 3
        exact OrientedTangSimplex.toLabelled_spatial f.unop.toOrderHom σ)
    fun {K K'} g => by
      ext L σ : 4
      exact OrientedTangSimplex.toLabelled_reindex (fun i => (g.unop i).toOrderHom) σ

open HigherCat in
/-- **Oriented framed tangles present a monoidal higher category with duals**, their inner
completion. -/
theorem exists_completion_orientedTang :
    ∃ (T₀ T : NUpleSimplicialSpace.{0} 3) (i : OrientedTang ⟶ T₀) (c : T₀ ⟶ T),
      (∀ K, IsWeakEquivalence (i.app K)) ∧ (∀ K, SSet.KanComplex (T₀.obj K)) ∧
        IsNFoldSegal T₀ ∧ IsJConnected 1 T₀ ∧
          Canon.MultiSimplicialSpace.IsInnerCompletion (k := 2) (n := 1) c ∧
          IsDwyerKanEquivalence c ∧ IsKMonoidal 2 0 T ∧ HasAdjoints T := by
  obtain ⟨T₀, T, i, c, hi, hK, hS, hC, h⟩ := exists_completion_normalFrames (k := 2) (n := 1)
  exact ⟨T₀, T, orientedTangIso.hom ≫ i, c,
    fun K => (isWeakEquivalence_of_isIso (orientedTangIso.hom.app K)).comp (hi K), hK, hS,
    hC 1 rfl, h⟩

end HigherFusion

end
