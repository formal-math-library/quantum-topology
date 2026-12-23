import Canon.CobordismProgram.Collapse.Proofs.ClassValue
import Canon.CobordismProgram.Collapse.Proofs.Colours
import Canon.CobordismLow.Structured.Proofs.Opens.Fields
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Squash

/-!
# Bordisms as closed submanifolds

A family of bordisms over a simplex with classes of frames and vectors, in `q` heights and `d`
times, is a family of submanifolds over the box of its grid, with coloured values.  Pulled back
along the squash of the time axes into a window inside the box it becomes a family of closed
submanifolds of `ℝ^(d + q)` confined from the coordinate `d` on.

## Main definitions

* `CobordismProgram.Collapse.coordEquiv d q`: the first `d` coordinates are times, the others
  heights.
* `CobordismProgram.Collapse.boxMember`: the member over the box.
* `CobordismProgram.Collapse.windowMember`: the member pulled back from a window.

## Main results

* `CobordismProgram.Collapse.isFamilyOn_boxMember`: the members over the box form a family.
* `CobordismProgram.Collapse.isMember_windowMember`: the windowed members form a confined family.
* `CobordismProgram.Collapse.windowMember_reindex`: reindexing recolours and reparametrises.
* `CobordismProgram.Collapse.windowMember_succ`: one more height stabilises.
-/

open CategoryTheory Set Filter Canon Canon.Bordism CobordismProgram.Submanifolds
  CobordismProgram.Stages
open CobordismLow.Opens (value basePoint)
open scoped Topology ContDiff

noncomputable section

namespace CobordismProgram.Collapse

variable {d m : ℕ} {k : Fin d → ℕ} {a : SimplexCategory}

/-- Colours move as labels do. -/
theorem colourImage_eq_toCanonGamma {m' : ℕ} (α : @Quiver.Hom HigherCat.SegalGamma _ m m')
    (j : Fin m) :
    colourImage α j = (HigherCat.Bridge.toCanonGamma.map α).toFun j := by
  show _ = finSuccEquiv m' (α.hom.toFun j.succ)
  unfold colourImage
  split_ifs with h
  · exact ((congrArg _ h).trans finSuccEquiv_zero).symm
  · exact ((congrArg _ (Fin.succ_pred _ h).symm).trans (finSuccEquiv_succ _)).symm

/-- The label of a point of a labelled family. -/
def label {l : ℕ} (σ : BordismFamily d m k l) (p : σ.total) : Fin m :=
  (mem_iUnion.1 p.2).choose

/-- A point lies in the part of its label. -/
theorem mem_part_label {l : ℕ} (σ : BordismFamily d m k l) (p : σ.total) :
    p.1 ∈ σ.part (label σ p) :=
  (mem_iUnion.1 p.2).choose_spec

/-- The label is the only part in which a point lies. -/
theorem label_eq_of_mem {l : ℕ} (σ : BordismFamily d m k l) {p : σ.total} {β : Fin m}
    (h : p.1 ∈ σ.part β) : label σ p = β :=
  by_contra fun hne ↦ Set.disjoint_left.1 (σ.disjoint hne) (mem_part_label σ p) h

/-- The label is locally constant. -/
theorem continuous_label (σ : BordismFamily d m k a.len) : Continuous (label σ) := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun p ↦ ?_)
  filter_upwards [continuous_subtype_val.continuousAt.eventually
    (σ.isOpenPullback_part (label σ p) p.1 (mem_part_label σ p)).2] with r hr
  exact label_eq_of_mem σ (hr.2 (by rw [TopologicalSimplex.map_id]; exact r.2))

section Coordinates

variable (d : ℕ) (q : ℕ)

/-- The coordinates of `ℝ^(d + q)` as heights and times. -/
def coordEquiv : EuclideanSpace ℝ (Fin (d + q)) ≃L[ℝ] (Fin q → ℝ) × (Fin d → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w ↦ (fun j ↦ w (Fin.natAdd d j), fun i ↦ w (Fin.castAdd q i))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun v ↦ WithLp.toLp 2 (Fin.append v.2 v.1)
      left_inv := fun w ↦ by
        ext i
        induction i using Fin.addCases <;> simp
      right_inv := fun v ↦ Prod.ext (funext fun j ↦ by simp) (funext fun i ↦ by simp) }

/-- The point of the ambient space with given coordinates. -/
def ofCoords : EuclideanSpace ℝ (Fin (d + q)) →L[ℝ] Ambient d :=
  (inclLinear d q).comp (coordEquiv d q : EuclideanSpace ℝ (Fin (d + q)) →L[ℝ] _)

/-- The coordinates of a point of the ambient space with heights in the first `q`. -/
def toCoords : Ambient d →L[ℝ] EuclideanSpace ℝ (Fin (d + q)) :=
  ((coordEquiv d q).symm : _ →L[ℝ] EuclideanSpace ℝ (Fin (d + q))).comp (projLinear d q)

/-- The inclusion in coordinates is the inverse of splitting them. -/
theorem toCoords_inclLinear (v : (Fin q → ℝ) × (Fin d → ℝ)) :
    toCoords d q (inclLinear d q v) = (coordEquiv d q).symm v := by
  simp [toCoords, projLinear_inclLinear]

/-- The diagonal map scaling the times. -/
def scaleTimes (c : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin (d + q)) →L[ℝ] EuclideanSpace ℝ (Fin (d + q)) :=
  ((coordEquiv d q).symm : _ →L[ℝ] EuclideanSpace ℝ (Fin (d + q))).comp
    (((ContinuousLinearMap.fst ℝ (Fin q → ℝ) (Fin d → ℝ)).prod
      (ContinuousLinearMap.pi fun i ↦ c i • (ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.snd ℝ (Fin q → ℝ) (Fin d → ℝ)))).comp
      (coordEquiv d q : EuclideanSpace ℝ (Fin (d + q)) →L[ℝ] _))

/-- Scaling multiplies the times and keeps the heights. -/
theorem scaleTimes_apply (c : Fin d → ℝ) (w : EuclideanSpace ℝ (Fin (d + q))) :
    scaleTimes d q c w = (coordEquiv d q).symm
      ((coordEquiv d q w).1, fun i ↦ c i * (coordEquiv d q w).2 i) :=
  rfl

/-- Scalings by inverse factors cancel. -/
theorem scaleTimes_scaleTimes {c c' : Fin d → ℝ} (h : ∀ i, c i * c' i = 1)
    (w : EuclideanSpace ℝ (Fin (d + q))) : scaleTimes d q c (scaleTimes d q c' w) = w := by
  simp [scaleTimes_apply, ← mul_assoc, h]

/-- Scaling by nonzero factors, as an equivalence. -/
def scaleTimesEquiv {c : Fin d → ℝ} (hc : ∀ i, c i ≠ 0) :
    EuclideanSpace ℝ (Fin (d + q)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + q)) :=
  ContinuousLinearEquiv.equivOfInverse (scaleTimes d q c) (scaleTimes d q c⁻¹)
    (scaleTimes_scaleTimes d q fun i ↦ inv_mul_cancel₀ (hc i))
    (scaleTimes_scaleTimes d q fun i ↦ mul_inv_cancel₀ (hc i))

/-- A further height coordinate of a point of `ℝ^(d + q)` is zero. -/
theorem coordEquiv_inclSucc (x : EuclideanSpace ℝ (Fin (d + q))) :
    coordEquiv d (q + 1) (inclSucc (d + q) x) =
      (Fin.snoc (coordEquiv d q x).1 0, (coordEquiv d q x).2) := by
  refine Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ inclSucc_castSucc x (Fin.castAdd q i))
  induction j using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    exact inclSucc_last x
  | cast j =>
    simp only [Fin.snoc_castSucc]
    exact inclSucc_castSucc x (Fin.natAdd d j)

/-- A further height `0` does not move a point. -/
theorem inclLinear_snoc (v : (Fin q → ℝ) × (Fin d → ℝ)) :
    inclLinear d (q + 1) (Fin.snoc v.1 0, v.2) = inclLinear d q v := by
  refine Prod.ext (funext fun j ↦ ?_) rfl
  rcases lt_trichotomy j q with h | rfl | h
  · simp [inclLinear, h, h.le, Fin.snoc]
  · simp [inclLinear, Fin.snoc]
  · simp [inclLinear, h.not_gt, h.not_ge]

/-- A point read with one more coordinate is the same point. -/
theorem ofCoords_inclSucc (x : EuclideanSpace ℝ (Fin (d + q))) :
    ofCoords d (q + 1) (inclSucc (d + q) x) = ofCoords d q x := by
  show inclLinear d (q + 1) (coordEquiv d (q + 1) (inclSucc (d + q) x)) = _
  rw [coordEquiv_inclSucc, inclLinear_snoc]
  rfl

/-- Coordinates with one more height add a zero. -/
theorem toCoords_succ_inclLinear (v : (Fin q → ℝ) × (Fin d → ℝ)) :
    toCoords d (q + 1) (inclLinear d q v) = inclSucc (d + q) (toCoords d q (inclLinear d q v)) := by
  rw [← inclLinear_snoc, toCoords_inclLinear, inclLinear_snoc, toCoords_inclLinear,
    ContinuousLinearEquiv.symm_apply_eq, coordEquiv_inclSucc,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Scaling commutes with one more height. -/
theorem scaleTimes_inclSucc (c : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin (d + q))) :
    scaleTimes d (q + 1) c (inclSucc (d + q) x) = inclSucc (d + q) (scaleTimes d q c x) := by
  rw [scaleTimes_apply, scaleTimes_apply, ContinuousLinearEquiv.symm_apply_eq,
    coordEquiv_inclSucc, coordEquiv_inclSucc, ContinuousLinearEquiv.apply_symm_apply]

variable {d q} {P : Type} [TopologicalSpace P] (A B : Fin d → C(P, ℝ))

/-- The times squashed into the window between `A` and `B`, heights kept. -/
def windowMap (p : EuclideanSpace ℝ (Fin (d + q)) × P) : EuclideanSpace ℝ (Fin (d + q)) :=
  (coordEquiv d q).symm ((coordEquiv d q p.1).1, fun i ↦ (A i p.2 + B i p.2) / 2 +
    (B i p.2 - A i p.2) / 2 * squashCoord 1 ((coordEquiv d q p.1).2 i))

/-- The derivatives of the squash in the times. -/
def windowFactor (p : EuclideanSpace ℝ (Fin (d + q)) × P) (i : Fin d) : ℝ :=
  (B i p.2 - A i p.2) / 2 * deriv (squashCoord 1) ((coordEquiv d q p.1).2 i)

/-- The factors of a window with ordered ends are positive. -/
theorem windowFactor_pos (h : ∀ i s, A i s < B i s)
    (p : EuclideanSpace ℝ (Fin (d + q)) × P) (i : Fin d) : 0 < windowFactor A B p i :=
  mul_pos (half_pos (sub_pos.2 (h i p.2))) (deriv_squashCoord_pos _ _)

/-- Pulling back from the window is smooth along the fibres. -/
theorem isSmoothAlongFibres_windowMap : IsSmoothAlongFibres (windowMap (q := q) A B) univ := by
  let φ : (((Fin d → ℝ) × (Fin d → ℝ)) × EuclideanSpace ℝ (Fin (d + q))) →
      EuclideanSpace ℝ (Fin (d + q)) := fun z ↦ (coordEquiv d q).symm
    ((coordEquiv d q z.2).1, fun i ↦ z.1.1 i + z.1.2 i * squashCoord 1 ((coordEquiv d q z.2).2 i))
  have hsquash : ContDiff ℝ ∞ fun x : ℝ ↦ squashCoord 1 x :=
    contDiff_squashCoord.comp (contDiff_const.prodMk contDiff_id)
  have hφ : ContDiff ℝ ∞ φ := by
    refine (coordEquiv d q).symm.contDiff.comp ?_
    refine ((coordEquiv d q).contDiff.comp contDiff_snd).fst.prodMk (contDiff_pi.2 fun i ↦ ?_)
    refine ((contDiff_apply ℝ ℝ i).comp contDiff_fst.fst).add
      (((contDiff_apply ℝ ℝ i).comp contDiff_fst.snd).mul (hsquash.comp ?_))
    exact (contDiff_apply ℝ ℝ i).comp ((coordEquiv d q).contDiff.comp contDiff_snd).snd
  have hpar : IsSmoothAlongFibres (fun p : EuclideanSpace ℝ (Fin (d + q)) × P ↦
      ((fun i ↦ (A i p.2 + B i p.2) / 2, fun i ↦ (B i p.2 - A i p.2) / 2) :
        (Fin d → ℝ) × (Fin d → ℝ))) univ := by
    have h := isSmoothAlongFibres_param (E := EuclideanSpace ℝ (Fin (d + q))) (O := univ)
      (c := fun s : P ↦ ((fun i ↦ (A i s + B i s) / 2, fun i ↦ (B i s - A i s) / 2) :
        (Fin d → ℝ) × (Fin d → ℝ))) (by fun_prop)
    rwa [univ_prod_univ] at h
  have hpair : IsSmoothAlongFibres (fun p : EuclideanSpace ℝ (Fin (d + q)) × P ↦
      (((fun i ↦ (A i p.2 + B i p.2) / 2, fun i ↦ (B i p.2 - A i p.2) / 2), p.1) :
        ((Fin d → ℝ) × (Fin d → ℝ)) × EuclideanSpace ℝ (Fin (d + q)))) univ :=
    isSmoothAlongFibres_iff_forall.2 fun j ↦ (hpar.contDiffAlongFibres j).prodMk
      ((IsSmoothAlongFibres.of_contDiff (g := fun e ↦ e) contDiff_id).contDiffAlongFibres j)
  exact (IsSmoothAlongFibres.of_contDiff (U := univ) hφ).comp hpair isOpen_univ isOpen_univ
    (mapsTo_univ _ _)

/-- Along the fibres its derivative scales by the factors. -/
theorem fibreDeriv_windowMap (p : EuclideanSpace ℝ (Fin (d + q)) × P) :
    fibreDeriv (windowMap A B) p = scaleTimes d q (windowFactor A B p) := by
  refine HasFDerivAt.fderiv ?_
  refine ((coordEquiv d q).symm.hasFDerivAt.comp p.1 ?_)
  refine HasFDerivAt.comp (g := fun z : (Fin q → ℝ) × (Fin d → ℝ) ↦ (z.1, fun i ↦
    (A i p.2 + B i p.2) / 2 + (B i p.2 - A i p.2) / 2 * squashCoord 1 (z.2 i)))
    p.1 ?_ (coordEquiv d q).hasFDerivAt
  refine hasFDerivAt_fst.prodMk (hasFDerivAt_pi.2 fun i ↦ ?_)
  have h := (((hasDerivAt_squashCoord 1 ((coordEquiv d q p.1).2 i)).differentiableAt.hasDerivAt
    ).const_mul ((B i p.2 - A i p.2) / 2)).const_add ((A i p.2 + B i p.2) / 2)
  exact HasDerivAt.comp_hasFDerivAt (f := fun z : (Fin q → ℝ) × (Fin d → ℝ) ↦ z.2 i)
    (coordEquiv d q p.1) h ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ (Fin q → ℝ) (Fin d → ℝ))).hasFDerivAt

/-- The squash commutes with adding a height. -/
theorem windowMap_inclSucc (x : EuclideanSpace ℝ (Fin (d + q))) (s : P) :
    windowMap (q := q + 1) A B (inclSucc (d + q) x, s) =
      inclSucc (d + q) (windowMap A B (x, s)) := by
  refine (coordEquiv d (q + 1)).injective ?_
  simp only [windowMap, ContinuousLinearEquiv.apply_symm_apply, coordEquiv_inclSucc]

/-- The squash lands strictly inside the window. -/
theorem windowMap_mem_Ioo (h : ∀ i s, A i s < B i s) (p : EuclideanSpace ℝ (Fin (d + q)) × P)
    (i : Fin d) : (ofCoords d q (windowMap A B p)).2 i ∈ Ioo (A i p.2) (B i p.2) := by
  have hval : (ofCoords d q (windowMap A B p)).2 i = (A i p.2 + B i p.2) / 2 +
      (B i p.2 - A i p.2) / 2 * squashCoord 1 ((coordEquiv d q p.1).2 i) := by
    simp [ofCoords, inclLinear, windowMap]
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (abs_squashCoord_one_lt ((coordEquiv d q p.1).2 i))
  have hp := sub_pos.2 (h i p.2)
  rw [hval]
  constructor <;> nlinarith

end Coordinates

section Bordism

variable {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}
  (σ : StructuredFamily (fieldStructure (structureClassType d (Frames θ))) m k a) (q : ℕ)

/-- One number of heights for a simplex: all points have heights in the first `q` coordinates,
where they form a fibrewise submanifold. -/
def HasHeights : Prop :=
  (∀ p ∈ σ.family.total, ∀ j, q ≤ j → p.1.1 j = 0) ∧
    IsFibrewiseSubmanifold d (inclPoint q ⁻¹' σ.family.total)

/-- Every simplex fits into enough heights. -/
theorem exists_forall_hasHeights : ∃ N, ∀ q, N ≤ q → HasHeights σ q :=
  σ.family.isBordismFamily_total.exists_chart_le

/-- The coloured value of a point. -/
def pointValue (p : σ.family.total) : (kind (colours θ m) (d + q) :
    FieldKind (EuclideanSpace ℝ (Fin (d + q)))).Value :=
  ((((classValue θ (toCoords d q) (value σ p)).1, label σ.family p) : X × Fin m),
    (classValue θ (toCoords d q) (value σ p)).2)

open Classical in
/-- The member over the box. -/
def boxMember (s : TopologicalSimplex a.len) :
    Member (kind (colours θ m) (d + q)) := fun w ↦
  if h : (ofCoords d q w, s) ∈ σ.family.total then some (pointValue σ q ⟨_, h⟩) else none

/-- The member in the box consists of the points of the family. -/
theorem mem_carrier_boxMember {s : TopologicalSimplex a.len}
    {w : EuclideanSpace ℝ (Fin (d + q))} :
    w ∈ carrier (boxMember σ q s) ↔ (ofCoords d q w, s) ∈ σ.family.total := by
  by_cases h : (ofCoords d q w, s) ∈ σ.family.total <;> simp [carrier, boxMember, h]

/-- The coordinates over the box. -/
def boxDomain : Set (EuclideanSpace ℝ (Fin (d + q)) × TopologicalSimplex a.len) :=
  {p | timeParam (ofCoords d q p.1, p.2) ∈ σ.family.intervals.box}

/-- Reading coordinates as points of the ambient family is continuous. -/
theorem continuous_ofCoordsPoint : Continuous fun p : EuclideanSpace ℝ (Fin (d + q)) ×
    TopologicalSimplex a.len ↦ ((ofCoords d q p.1, p.2) : Point d a.len) :=
  ((ofCoords d q).continuous.comp continuous_fst).prodMk continuous_snd

/-- The domain of the member in the box is open. -/
theorem isOpen_boxDomain : IsOpen (boxDomain σ q) :=
  σ.family.intervals.isOpen_box.preimage (continuous_timeParam.comp (continuous_ofCoordsPoint q))

variable {σ q}

/-- The members over the box form a family. -/
theorem isFamilyOn_boxMember (hq : HasHeights σ q) :
    IsFamilyOn (kind (colours θ m) (d + q)) d (boxDomain σ q) (boxMember σ q) := by
  let ι : (Fin q → ℝ) × (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (d + q)) :=
    (coordEquiv d q).symm
  let r : EuclideanSpace ℝ (Fin (d + q)) →L[ℝ] (Fin q → ℝ) × (Fin d → ℝ) := coordEquiv d q
  have hr : ∀ v, r (ι v) = v := (coordEquiv d q).apply_symm_apply
  have hbox : familyGraph (boxMember σ q) ⊆ boxDomain σ q := fun p hp ↦
    σ.family.isBordismFamily_total.mem_box _ ((mem_carrier_boxMember σ q).1 hp)
  have hcar : ∀ s, carrier (boxMember σ q s) =
      ι '' {v | (v, s) ∈ inclPoint q ⁻¹' σ.family.total} := fun s ↦ by
    ext w
    rw [mem_carrier_boxMember, show ι = ((coordEquiv d q).symm : _ →L[ℝ] _) from rfl,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.image_eq_preimage_symm,
      ContinuousLinearEquiv.symm_symm, mem_preimage, mem_ofPred_eq, mem_preimage, inclPoint_eq]
    rfl
  have hgraph : familyGraph (boxMember σ q) =
      Prod.map ι id '' (inclPoint q ⁻¹' σ.family.total) := by
    ext ⟨w, s⟩
    show w ∈ carrier (boxMember σ q s) ↔ _
    rw [hcar]
    exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨(v, s), hv, Prod.ext h rfl⟩,
      fun ⟨⟨v, t⟩, hv, h⟩ ↦ by obtain ⟨h₁, rfl⟩ := Prod.mk.inj h; exact ⟨v, hv, h₁⟩⟩
  refine ⟨?_, fun p hp hW ↦ ?_, ?_, fun p _ ↦ ?_⟩
  · rw [inter_eq_left.2 hbox, hgraph]
    exact hq.2.image_of_retraction ι r hr
  · exact (mem_carrier_boxMember σ q).2 (σ.family.isBordismFamily_total.isClosed _
      (map_mem_closure (f := fun p : EuclideanSpace ℝ (Fin (d + q)) × TopologicalSimplex a.len ↦
        ((ofCoords d q p.1, p.2) : Point d a.len)) (continuous_ofCoordsPoint q) hp
        fun x hx ↦ (mem_carrier_boxMember σ q).1 hx.1) hW)
  · let f : ↥(familyGraph (boxMember σ q) ∩ boxDomain σ q) → σ.family.total := fun p ↦
      ⟨(ofCoords d q p.1.1, p.1.2), (mem_carrier_boxMember σ q).1 p.2.1⟩
    have hf : Continuous f :=
      ((continuous_ofCoordsPoint q).comp continuous_subtype_val).subtype_mk _
    have hv : Continuous (pointValue σ q) := by
      have h := (classValue θ (toCoords d q)).continuous.comp
        (σ.str : TangentField (structureClassType d (Frames θ)) σ.family.total).continuous_value
      exact (h.fst.prodMk (continuous_label σ.family)).prodMk h.snd
    refine (hv.comp hf).congr fun p ↦ Option.some_injective _ ?_
    rw [some_fieldValue, boxMember, dif_pos ((mem_carrier_boxMember σ q).1 p.2.1)]
    rfl
  · obtain ⟨⟨w, s⟩, hp⟩ := p
    have hp' : (ofCoords d q w, s) ∈ σ.family.total := (mem_carrier_boxMember σ q).1 hp
    have hval : fieldValue (boxMember σ q) ⟨(w, s), hp⟩ = pointValue σ q ⟨_, hp'⟩ :=
      Option.some_injective _ (by rw [some_fieldValue, boxMember, dif_pos hp'])
    set W := verticalTangent σ.family.total (ofCoords d q w, s)
    have hW : W = (Submodule.span ℝ (tangentConeAt ℝ
        {v | (v, s) ∈ inclPoint q ⁻¹' σ.family.total} (coordEquiv d q w))).map
          (inclLinear d q).toLinearMap := by
      have h := verticalTangent_inclPoint hq.1 (coordEquiv d q w, s)
      rwa [inclPoint_eq] at h
    have hinj : InjOn (toCoords d q) W := by
      rw [hW]
      rintro _ ⟨u, -, rfl⟩ _ ⟨u', -, rfl⟩ h
      change toCoords d q (inclLinear d q u) = toCoords d q (inclLinear d q u') at h
      rw [toCoords_inclLinear, toCoords_inclLinear] at h
      exact congrArg _ ((coordEquiv d q).symm.injective h)
    have hspan : tangentSpan (carrier (boxMember σ q s)) w = W.map (toCoords d q).toLinearMap := by
      rw [hcar s]
      conv_lhs => rw [show w = ι (coordEquiv d q w) from ((coordEquiv d q).symm_apply_apply w).symm]
      rw [tangentSpan_image hr, hW, ← Submodule.map_comp]
      exact congrArg (fun L ↦ Submodule.map L _)
        (LinearMap.ext fun v ↦ (toCoords_inclLinear d q v).symm)
    show IsThetaValue (colours θ m) _ _
    rw [hval, hspan]
    exact isThetaValue_classValue _
      ((σ.str : TangentField (structureClassType d (Frames θ)) σ.family.total).isAdmissible
        ⟨_, hp'⟩) hinj

variable (σ q)

/-- The member pulled back from the window between `A` and `B`. -/
def windowMember (A B : Fin d → C(TopologicalSimplex a.len, ℝ)) (s : TopologicalSimplex a.len) :
    Member (kind (colours θ m) (d + q)) := fun w ↦
  (boxMember σ q s (windowMap A B (w, s))).map ((kind _ _).map
    (scaleTimes d q (windowFactor A B (w, s))⁻¹))

/-- The member of the window is the preimage of the family. -/
theorem mem_carrier_windowMember {A B : Fin d → C(TopologicalSimplex a.len, ℝ)}
    {s : TopologicalSimplex a.len} {w : EuclideanSpace ℝ (Fin (d + q))} :
    w ∈ carrier (windowMember σ q A B s) ↔
      (ofCoords d q (windowMap A B (w, s)), s) ∈ σ.family.total := by
  rw [← mem_carrier_boxMember]
  simp [carrier, windowMember]

variable {σ q}

/-- The windowed members form a family of closed submanifolds confined from `d` on. -/
theorem isMember_windowMember (hq : HasHeights σ q)
    {A B : Fin d → C(TopologicalSimplex a.len, ℝ)} (hAB : ∀ i s, A i s < B i s)
    (hA : ∀ i s, (σ.family.intervals i).lo 0 s ≤ A i s)
    (hB : ∀ i s, B i s ≤ (σ.family.intervals i).hi (Fin.last _) s) :
    (confinedClass (kind (colours θ m) (d + q)) d d).IsMember
      (windowMember σ q A B) := by
  refine ⟨IsFamily.of_isFamilyOn (fun _ ↦ subset_univ _) fun _ _ _ ↦
    ⟨univ, isOpen_univ, trivial, ?_⟩, fun s₀ R ↦ ?_⟩
  · have hne : ∀ p : EuclideanSpace ℝ (Fin (d + q)) × TopologicalSimplex a.len, ∀ i,
        windowFactor A B p i ≠ 0 := fun p i ↦ (windowFactor_pos A B hAB p i).ne'
    have hd : ∀ p : EuclideanSpace ℝ (Fin (d + q)) × TopologicalSimplex a.len,
        fibreDeriv (windowMap A B) p = scaleTimesEquiv d q (hne p) := fibreDeriv_windowMap A B
    refine (isFamilyOn_boxMember hq).pullback (isOpen_boxDomain σ q) isOpen_univ continuous_id
      (isSmoothAlongFibres_windowMap A B) (fun p _ ↦ ?_) (fun p _ i ↦ ?_) fun p _ ↦ ?_
    · rw [hd]
      exact (scaleTimesEquiv d q (hne p)).bijective
    · exact Ioo_subset_Ioo (hA i p.2) (hB i p.2) (windowMap_mem_Ioo A B hAB p i)
    · rw [pullValue, hd, ContinuousLinearMap.inverse_equiv]
      rfl
  · have hb := Bornology.forall_isBounded_image_eval_iff.2 σ.family.isBordismFamily_total.bounded
    choose C hC using fun j : ℕ ↦ isBounded_iff_forall_norm_le.1 (hb j)
    refine ⟨∑ j : Fin q, |C j|, Eventually.of_forall fun s w hw _ i hi ↦ ?_⟩
    induction i using Fin.addCases with
    | left i => exact absurd hi (not_le.2 i.2)
    | right j =>
      have hp := (mem_carrier_windowMember σ q).1 hw
      refine le_trans ?_ ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun j : Fin q ↦ |C j|) (fun j _ ↦ abs_nonneg (C j))
          (Finset.mem_univ j)))
      have h := hC j _ ⟨_, ⟨_, hp, rfl⟩, rfl⟩
      have key : (ofCoords d q (windowMap A B (w, s))).1 j = w (Fin.natAdd d j) := by
        simp [ofCoords, inclLinear, windowMap]
        rfl
      rw [Real.norm_eq_abs] at h
      exact key ▸ h

/-- A point of the total space has the tangent vectors with heights in the first `q`. -/
theorem verticalTangent_le_range (hq : HasHeights σ q) {p : Point d a.len}
    (hp : p ∈ σ.family.total) :
    verticalTangent σ.family.total p ≤ LinearMap.range (inclLinear d q).toLinearMap := by
  obtain ⟨v, rfl⟩ := exists_inclPoint (hq.1 p hp)
  rw [verticalTangent_inclPoint hq.1]
  exact LinearMap.map_le_range

variable (σ q)

/-- Reindexing recolours the windowed members and pulls them back along the parameters. -/
theorem windowMember_reindex {b : SimplexCategory} {m' : ℕ} {k' : Fin d → ℕ}
    (τ : StructuredFamily (fieldStructure (structureClassType d (Frames θ))) m k b)
    (α : @Quiver.Hom HigherCat.SegalGamma _ m m') (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (f : a ⟶ b)
    {A B : Fin d → C(TopologicalSimplex b.len, ℝ)}
    (hAB : ∀ i s, A i (TopologicalSimplex.map f s) < B i (TopologicalSimplex.map f s))
    (hA : ∀ i s, ((τ.family.intervals.reindex g f) i).lo 0 s ≤ A i (TopologicalSimplex.map f s))
    (hB : ∀ i s, B i (TopologicalSimplex.map f s) ≤
      ((τ.family.intervals.reindex g f) i).hi (Fin.last _) s)
    (s : TopologicalSimplex a.len) :
    windowMember (StructuredFamily.reindex τ (HigherCat.Bridge.toCanonGamma.map α).toFun g f) q
        (fun i ↦ (A i).comp (TopologicalSimplex.map f))
        (fun i ↦ (B i).comp (TopologicalSimplex.map f))
        s =
      recolour θ α (windowMember τ q A B (TopologicalSimplex.map f s)) := by
  funext w
  have hw : windowMap (fun i ↦ (A i).comp (TopologicalSimplex.map f))
      (fun i ↦ (B i).comp (TopologicalSimplex.map f)) (w, s) =
      windowMap A B (w, TopologicalSimplex.map f s) := rfl
  have hbox : timeParam ((ofCoords d q (windowMap A B (w, TopologicalSimplex.map f s)), s) :
      Point d a.len) ∈ (τ.family.intervals.reindex g f).box := fun i ↦ by
    have h := windowMap_mem_Ioo (fun i ↦ (A i).comp (TopologicalSimplex.map f))
      (fun i ↦ (B i).comp (TopologicalSimplex.map f)) hAB (w, s) i
    exact Ioo_subset_Ioo (hA i s) (hB i s) (hw ▸ h)
  show (boxMember _ q s (windowMap _ _ (w, s))).map _ =
    ((boxMember τ q (TopologicalSimplex.map f s) _).map _).bind (changeBase (colourMap α))
  rw [hw]
  generalize windowMap A B (w, TopologicalSimplex.map f s) = u at hbox ⊢
  set τ' := StructuredFamily.reindex τ (HigherCat.Bridge.toCanonGamma.map α).toFun g f
  by_cases h : (ofCoords d q u, TopologicalSimplex.map f s) ∈ τ.family.total
  · have hb := mem_part_label τ.family ⟨_, h⟩
    rcases hc : colourImage α (label τ.family ⟨_, h⟩) with _ | β'
    · have h' : (ofCoords d q u, s) ∉ τ'.family.total := by
        rintro h'
        obtain ⟨β', -, β, hβ, hp⟩ := mem_iUnion.1 h'
        rw [← label_eq_of_mem τ.family (p := ⟨_, h⟩) hp, ← colourImage_eq_toCanonGamma, hc] at hβ
        simp at hβ
      rw [boxMember, boxMember, dif_neg h', dif_pos h]
      show none = ((colourImage α (label τ.family _)).map _).map _
      rw [hc]
      rfl
    · have h'' : ((ofCoords d q u, s) : Point d a.len) ∈ τ'.family.part β' :=
        ⟨hbox, _, (colourImage_eq_toCanonGamma α _).symm.trans hc, hb⟩
      have h' : (ofCoords d q u, s) ∈ τ'.family.total := mem_iUnion.2 ⟨β', h''⟩
      rw [boxMember, boxMember, dif_pos h', dif_pos h]
      show some _ = ((colourImage α (label τ.family _)).map _).map _
      rw [hc]
      refine congrArg some (Prod.ext (Prod.ext rfl ?_) rfl)
      exact label_eq_of_mem τ'.family h''
  · have h' : (ofCoords d q u, s) ∉ τ'.family.total := fun h' ↦ by
      obtain ⟨β', -, β, -, hp⟩ := mem_iUnion.1 h'
      exact h (mem_iUnion.2 ⟨β, hp⟩)
    rw [boxMember, boxMember, dif_neg h', dif_neg h]
    rfl

variable {σ q}

/-- One more height stabilises the windowed members. -/
theorem windowMember_succ (hq : HasHeights σ q) (A B : Fin d → C(TopologicalSimplex a.len, ℝ))
    (s : TopologicalSimplex a.len) :
    windowMember σ (q + 1) A B s = stabilise (colours θ m) (d + q) (windowMember σ q A B s) := by
  funext w
  by_cases hw : inclSucc (d + q) (projSucc (d + q) w) = w
  · obtain ⟨x, rfl⟩ : ∃ x, inclSucc (d + q) x = w := ⟨_, hw⟩
    rw [stabilise, pushMember_apply_incl projSucc_inclSucc]
    show (boxMember σ (q + 1) s (windowMap A B (inclSucc (d + q) x, s))).map _ =
      ((boxMember σ q s (windowMap A B (x, s))).map _).map _
    have hfac : windowFactor (q := q + 1) A B (inclSucc (d + q) x, s) =
        windowFactor A B (x, s) := funext fun i ↦ by
      simp only [windowFactor, coordEquiv_inclSucc]
    rw [windowMap_inclSucc, hfac]
    generalize windowMap A B (x, s) = u
    by_cases h : (ofCoords d q u, s) ∈ σ.family.total
    · have h' : (ofCoords d (q + 1) (inclSucc (d + q) u), s) ∈ σ.family.total := by
        rwa [ofCoords_inclSucc]
      rw [boxMember, boxMember, dif_pos h', dif_pos h]
      have hp : (⟨_, h'⟩ : σ.family.total) = ⟨_, h⟩ :=
        Subtype.ext (Prod.ext (ofCoords_inclSucc d q u) rfl)
      rw [hp]
      have hval : (classValue θ (toCoords d (q + 1)) (value σ ⟨_, h⟩)) =
          ((classValue θ (toCoords d q) (value σ ⟨_, h⟩)).1, fun j ↦
            inclSucc (d + q) ((classValue θ (toCoords d q) (value σ ⟨_, h⟩)).2 j)) := by
        have ha := (σ.str : TangentField (structureClassType d (Frames θ))
          σ.family.total).isAdmissible ⟨_, h⟩
        change (structureClassType d (Frames θ)).IsAdmissible _ (value σ ⟨_, h⟩) at ha
        generalize value σ ⟨_, h⟩ = c at ha ⊢
        induction c using Quotient.inductionOn with | _ z =>
        refine Prod.ext rfl (funext fun j ↦ ?_)
        show ∑ i, frameCoord z.1 i j • toCoords d (q + 1) (z.2 i) =
          inclSucc (d + q) (∑ i, frameCoord z.1 i j • toCoords d q (z.2 i))
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        obtain ⟨v, hv⟩ := verticalTangent_le_range hq h
          ((ha z.1 z.2 rfl).2 ▸ Submodule.subset_span (mem_range_self i))
        rw [map_smul, ← hv]
        exact congrArg _ (toCoords_succ_inclLinear d q v)
      simp only [pointValue, hval]
      exact congrArg some (Prod.ext rfl (funext fun j ↦ scaleTimes_inclSucc d q _ _))
    · have h' : (ofCoords d (q + 1) (inclSucc (d + q) u), s) ∉ σ.family.total := by
        rwa [ofCoords_inclSucc]
      rw [boxMember, boxMember, dif_neg h', dif_neg h]
      rfl
  · rw [stabilise, pushMember, if_neg hw]
    refine eq_none_of_notMem fun hmem ↦ hw ?_
    have h := hq.1 _ ((mem_carrier_windowMember σ (q + 1)).1 hmem) q le_rfl
    ext i
    induction i using Fin.lastCases with
    | last =>
      rw [inclSucc_last, ← h]
      simp [ofCoords, inclLinear, windowMap]
      rfl
    | cast i => simp [projSucc]

end Bordism

end CobordismProgram.Collapse
