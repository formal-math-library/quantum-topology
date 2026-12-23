import Canon.CobordismSingularities.Proofs.Excision.CollarFactor
import Canon.CobordismSingularities.Proofs.Excision.SplitCoords
import Canon.CobordismSingularities.Structured.Proofs.Collar.FrameWalls
import Canon.CobordismSingularities.Structured.Proofs.Excision.LinkDataOfDatum
import Canon.CobordismSingularities.Structured.Proofs.Extend.WallFacts
import Canon.Lemmas.CobordismSingularities.Structured.ProductStrata
import Canon.Lemmas.CobordismSingularities.Structured.ProductTopCollar

/-!
# The walls of a smoothing

A smoothing of the fibres over a family of frames moves, over every parameter, the vectors of the
strata of the fibre.  Put past the radial coordinate of the greatest codimension, a moved vector is
the offset of the wall from the boundary of a product: so a smoothing gives walls of the link
read through every frame over the base point, linear along the link, in the coordinates of the
link and of the strata, and keeping the corners of the fibre.

## Main definitions

* `CobordismSingularities.Collar.smoothWalls S s`: the walls of a smoothing at a parameter.

## Main results

* `CobordismSingularities.Collar.exists_mem_span_iff`: the vectors of a link read through a frame.
* `CobordismSingularities.Collar.isWalls_smoothWalls`: they are walls.
* `CobordismSingularities.Collar.apply_radialCoord_smoothWalls_iff`: they keep corners.
* `CobordismSingularities.Collar.nested_smoothWalls`: their differences over the strata of the
  fibre are in the coordinates of the deeper links.
-/

open CategoryTheory Bundle Set Canon.Bordism
open HigherBord (extendZero ExtSimplex shiftInf)
open CobordismSingularities.Extend (wallImage wallImage_image mem_walls_iff mem_wallSource_iff
  exists_mem_link_of_mem_strata wallFun_proj isRegularLink_of_isLinkFibre mk_repr_symm_repr)
open CobordismSingularities.Structured.Excision (ofShape Walls Rep StratumRep IsWalls rotWalls
  rotBox isLinkData_ofShape compWalls boxComb isVecAt_of_mem_fibreLink exists_mem_fibreLink)
open CobordismSingularities.Excision (mem_range_linkBody)

noncomputable section

namespace CobordismSingularities.Collar

open StructuredSingularityDatum

variable {n k l : ℕ}

/-- The walls of a smoothing at a parameter: to a point and vector of a stratum of the fibre,
without components in the looped directions, the moved ones past the new radial coordinate. -/
def smoothWalls (S : SmoothingGraph k l) (s : ExtSimplex l) : Walls n :=
  fun j ↦ {x | ∃ h : j < k + 1, (∀ d : Fin n, (d : ℕ) < k → x.1.2.2 d = 0) ∧
    ∃ p : PointVector, ((s, (x.1.1, x.1.2.1)), p) ∈ S ⟨j, h⟩ ∧
      x.2 = (shiftInf 0 p.1, shiftInf 0 p.2)}

/-- Walls of a restricted smoothing. -/
theorem smoothWalls_spatial {l' : ℕ} (S : SmoothingGraph k l)
    (f : Fin (l' + 1) → Fin (l + 1)) (s : ExtSimplex l') :
    smoothWalls (n := n) (S.spatial f) s = smoothWalls S (ExtSimplex.map f s) :=
  rfl

/-- The walls of a smoothing are the same in every frame. -/
theorem rotWalls_smoothWalls (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)
    (S : SmoothingGraph k l) (s : ExtSimplex l) :
    rotWalls g (smoothWalls S s) = smoothWalls (n := n) S s := by
  have e : ∀ (a : Fin n → ℝ) (d : Fin n), (d : ℕ) < k → rotBox g⁻¹ a d = a d := fun a d hd ↦
    Structured.Excision.rotBox_of_lt _ _ (hd.trans (Nat.lt_succ_self k))
  funext j
  ext x
  exact exists_congr fun h ↦ and_congr_left' ⟨fun ha d hd ↦ (e _ d hd).symm.trans (ha d hd),
    fun ha d hd ↦ (e _ d hd).trans (ha d hd)⟩

variable {X : StructuredSingularityDatum n (k + 1)} {β : C(ExtSimplex l, X.TopFrame)}
  {S : SmoothingGraph k l}

/-- **The vectors of a link read through a frame** are those of the stratum at the label, with
any components in the directions of the box. -/
theorem exists_mem_span_iff (f : (ofShape X.toStructuredShape).Frame (Fin.last k).succ)
    (j : Fin (k + 1)) (e : ℕ → ℝ) (U : Ambient n) :
    (∃ r, (e, r) ∈ (ofShape X.toStructuredShape).link (Fin.last k) f j ∧
        U ∈ Submodule.span ℝ (range r.vec)) ↔
      (f.proj, (e, U.1)) ∈ X.toStructuredShape.linkVectors (Fin.last k) j ∧
        ∀ d : Fin n, (d : ℕ) < k → U.2 d = 0 := by
  have hY := isLinkData_ofShape X
  have hf := X.isLink (Fin.last k) f
  obtain ⟨R, M, hM⟩ := hY.exists_double (Fin.last k) f j
  constructor
  · rintro ⟨r, hr, hU⟩
    obtain ⟨x, hx, -, hxe⟩ := (hM.exists_link_iff e).1 ⟨r, hr⟩
    refine ⟨?_, ((hM.mem_span_iff e r hr x hx hxe U).1 hU).2⟩
    obtain ⟨r', σ, -, hσ⟩ := hf.1 j
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hU
    have hsplit : ∑ d, c d • r.vec d = ∑ q : Fin (n - (j : ℕ)),
        c (q.castLE (Nat.sub_le _ _)) • r.vec (q.castLE (Nat.sub_le _ _)) :=
      (Fintype.sum_of_injective (Fin.castLE (Nat.sub_le n (j : ℕ))) (Fin.castLE_injective _)
        (fun q ↦ c (q.castLE (Nat.sub_le _ _)) • r.vec (q.castLE (Nat.sub_le _ _)))
        (fun d ↦ c d • r.vec d) (fun d hd ↦ by
          rw [show r.vec d = 0 from hr.1 d (le_of_not_gt fun hlt ↦ hd ⟨⟨d, hlt⟩, rfl⟩),
            smul_zero])
        fun _ ↦ rfl).symm
    obtain ⟨b, v, -, hlink⟩ := hr.2.2 fun q ↦ c (q.castLE (Nat.sub_le _ _))
    rw [hsplit]
    exact ⟨_, hlink, rfl⟩
  · rintro ⟨⟨zE, hE, he⟩, hlow⟩
    have hp : zE.1.2.2.proj = f.proj := congrArg Prod.fst he
    obtain ⟨v, hv⟩ := mk_repr_symm_repr (X := X.toStructuredShape) (i := Fin.last k) (α := f) hp
    have hz : ((((zE.1.1.1, (sliceTime n k, ExtSimplex.vertex 0)),
        (zE.1.1.2, linkDirection n k zE.1.2.1 v)), zE.2) :
          (X.toStructuredShape.truncate k (Nat.le_succ k)).Graph j 0) ∈
        X.toStructuredShape.frameCylinder (Fin.last k) f j :=
      ⟨Collar.sliceTime_mem_box _ _, fun d hd ↦ if_neg hd.ne, _, v, rfl, by
        show ((zE.1.1, (zE.1.2.1, _)), zE.2) ∈ X.link (Fin.last k) j
        rw [← hv]
        exact hE⟩
    obtain ⟨r, hr⟩ := exists_mem_fibreLink hf hz
    have he1 : zE.1.1 = (e, U.1) := congrArg Prod.snd he
    have he0 : zE.1.1.1 = e := congrArg Prod.fst he1
    rw [he0] at hr hz
    refine ⟨r, hr, ?_⟩
    obtain ⟨x, hx, -, hxe⟩ := (hM.exists_link_iff e).1 ⟨r, hr⟩
    refine (hM.mem_span_iff e r hr x hx hxe U).2 ⟨?_, hlow⟩
    obtain ⟨r', σ, -, hσ⟩ := hf.1 j
    have hvec := isVecAt_of_mem_fibreLink (X := X.toStructuredShape) (i := Fin.last k) (α := f)
      (j := j) hr
    obtain ⟨w, -, hw⟩ := (hvec.mem_iff (hσ 0).2.2 _ _).1 hz
    have hmem : (zE.1.1.2, linkDirection n k zE.1.2.1 v) ∈ Submodule.span ℝ (range r.vec) :=
      hw ▸ Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (mem_range_self _))
    obtain ⟨u, hu, huv⟩ := ((hM.mem_span_iff e r hr x hx hxe _).1 hmem).1
    exact ⟨u, hu, (congrArg Prod.snd he1).symm.trans huv⟩

section Smoothing

variable (hS : X.IsSmoothing β S)

include hS in
/-- The moved vectors of one point are linear in the vector. -/
theorem exists_linearMap_smoothing (j : Fin (k + 1)) (s : ExtSimplex l) (e : ℕ → ℝ) :
    ∃ (pt : ℕ → ℝ) (L : (ℕ → ℝ) →ₗ[ℝ] ℕ → ℝ),
      ∀ u p, ((s, (e, u)), p) ∈ S j → p = (pt, L u) := by
  obtain ⟨σ, hσ, -, -, -, hσs⟩ := hS.1 j
  obtain ⟨U, -, hsU, r, r', Ψ, -, hr⟩ := hσs s
  let res : (ℕ → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun v i ↦ v i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let put : (Fin r' → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
    { toFun := extendZero r'
      map_add' := fun u v ↦ funext fun p ↦ by by_cases hp : p < r' <;> simp [extendZero, hp]
      map_smul' := fun a v ↦ funext fun p ↦ by by_cases hp : p < r' <;> simp [extendZero, hp] }
  refine ⟨put (Ψ s (res e)),
    put.comp ((fderiv ℝ (Ψ s) (res e)).toLinearMap.comp res), fun u p hp ↦ ?_⟩
  rw [hσ] at hp
  obtain ⟨q, hq, he⟩ := hp
  obtain rfl : q = (s, (e, u)) := congrArg Prod.fst he
  obtain ⟨a, w, ha, hσp⟩ := hr _ hq hsU
  obtain rfl : σ (s, (e, u)) = p := congrArg Prod.snd he
  have hres : ∀ v : Fin r → ℝ, res (extendZero r v) = v := fun v ↦ funext fun i ↦ by
    simp [res, extendZero]
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha
  rw [hσp]
  simp only [LinearMap.comp_apply, hres]
  rfl

include hS in
/-- A moved vector is that of one vector. -/
theorem smoothing_unique {j : Fin (k + 1)} {q : ExtSimplex l × PointVector} {p p' : PointVector}
    (h : (q, p) ∈ S j) (h' : (q, p') ∈ S j) : p = p' := by
  obtain ⟨σ, hσ, -⟩ := hS.1 j
  rw [hσ] at h h'
  obtain ⟨a, -, ha⟩ := h
  obtain ⟨b, -, hb⟩ := h'
  have hab : a = b := (congrArg Prod.fst ha :).trans (congrArg Prod.fst hb :).symm
  exact (congrArg Prod.snd ha :).symm.trans (hab ▸ congrArg Prod.snd hb)

include hS in
/-- The vectors with moved images are those of the strata at the base points. -/
theorem exists_mem_smoothing_iff (j : Fin (k + 1)) (s : ExtSimplex l) (q : PointVector) :
    (∃ p, ((s, q), p) ∈ S j) ↔
      ((β s).proj, q) ∈ X.toStructuredShape.linkVectors (Fin.last k) j := by
  obtain ⟨σ, hσ, -⟩ := hS.1 j
  constructor
  · rintro ⟨p, hp⟩
    rw [hσ] at hp
    obtain ⟨a, ha, he⟩ := hp
    obtain rfl : a = (s, q) := congrArg Prod.fst he
    exact ha
  · intro h
    refine ⟨σ (s, q), ?_⟩
    rw [hσ]
    exact ⟨(s, q), h, rfl⟩

include hS in
/-- A moved vector lies in the stratum of the moved fibres. -/
theorem exists_mem_smoothedCylinder {j : Fin (k + 1)} {s : ExtSimplex l} {e p : PointVector}
    (h : ((s, e), p) ∈ S j) :
    ∃ z ∈ X.smoothedCylinder β S j, z.1.1.1 = p.1 ∧ z.1.2.1 = p.2 ∧ z.1.1.2.2 = s := by
  obtain ⟨zE, hE, hpr, hEe⟩ := hS.exists_link_of_mem X h
  obtain ⟨t, ht, htbox⟩ := exists_time_linkIntervalsOver n k l
  obtain ⟨v, hv⟩ := mk_repr_symm_repr (X := X.toStructuredShape) (i := Fin.last k) (α := β s) hpr
  refine ⟨(((p.1, t, s), (p.2, linkDirection n k zE.1.2.1 v)), zE.2),
    ⟨htbox s, ht, e, h, _, v, rfl, ?_⟩, rfl, rfl, rfl⟩
  show ((e, (zE.1.2.1, _)), zE.2) ∈ X.link (Fin.last k) j
  rw [← hv, ← hEe]
  exact hE

include hS in
/-- Moved vectors lie in the coordinates of their stratum, with radial coordinates not
negative. -/
theorem coords_of_mem_smoothing {j : Fin (k + 1)} {s : ExtSimplex l} {e p : PointVector}
    (h : ((s, e), p) ∈ S j) :
    (∀ q ∉ stratumCoords k j, p.1 q = 0 ∧ p.2 q = 0) ∧ ∀ q < k - (j : ℕ), 0 ≤ p.1 q := by
  obtain ⟨z, hz, h₁, h₂, -⟩ := exists_mem_smoothedCylinder hS h
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rw [← h₁, ← h₂]
    exact hS.isTuple_cylinder.2.1 j 0 z hz q hq
  · obtain ⟨r, σ, -, hσ⟩ := hS.isTuple_cylinder.1 j
    obtain ⟨-, -, F, -, -, hG⟩ := hσ 0
    change X.smoothedCylinder β S j = _ at hG
    rw [hG] at hz
    obtain ⟨w, rfl⟩ := hz
    rw [← h₁]
    show 0 ≤ extendZero r w.1.1.1 q
    unfold extendZero
    split
    · exact w.2.2 ⟨q, _⟩ hq
    · exact le_rfl

include hS in
/-- **The walls of a smoothing are walls** of the link read through a frame over the base
point. -/
theorem isWalls_smoothWalls (s : ExtSimplex l) {f : (ofShape X.toStructuredShape).Frame
      (Fin.last k).succ} (hf : f.proj = (β s).proj) :
    IsWalls (Fin.last k) (wallsRep f (smoothWalls S s)) where
  unique j := fun ⟨⟨e, U⟩, o⟩ ⟨h, _, p, hp, ho⟩ ⟨⟨e', U'⟩, o'⟩ ⟨_, _, p', hp', ho'⟩ he ↦ by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain rfl := smoothing_unique hS hp hp'
    exact ho.trans ho'.symm
  injective j := fun ⟨⟨e, U⟩, o⟩ ⟨h, _, p, hp, ho⟩ ⟨⟨e', U'⟩, o'⟩ ⟨_, _, p', hp', ho'⟩ he hb ↦ by
    obtain rfl : p = p' := by
      have h₁ := ho.symm.trans ((he :).trans ho')
      refine Prod.ext (funext fun q ↦ ?_) (funext fun q ↦ ?_)
      · exact congrFun (congrArg Prod.fst h₁) (q + 1)
      · exact congrFun (congrArg Prod.snd h₁) (q + 1)
    obtain ⟨rfl, h₂⟩ := Prod.mk.inj (hS.eq_of_mem X hp hp')
    exact Prod.ext rfl (Prod.ext h₂ hb)
  domain j e U := by
    rw [exists_mem_span_iff]
    show (∃ o, ((e, U), o) ∈ smoothWalls S s j) ↔ (f.proj, (e, U.1)) ∈ _ ∧ _
    rw [hf, ← exists_mem_smoothing_iff hS]
    constructor
    · rintro ⟨o, h, hlow, p, hp, -⟩
      exact ⟨⟨p, hp⟩, hlow⟩
    · rintro ⟨⟨p, hp⟩, hlow⟩
      exact ⟨_, j.isLt, hlow, p, hp, rfl⟩
  empty j hj := eq_empty_of_forall_notMem fun x ⟨h, _⟩ ↦ by
    simp only [Fin.val_last] at hj
    omega
  add_mem j := fun e U U' pt V V' ⟨h, hlow, p, hp, ho⟩ ⟨_, hlow', p', hp', ho'⟩ ↦ by
    refine ⟨h, fun d hd ↦ ?_, (p.1, p.2 + p'.2), ?_, ?_⟩
    · show U.2 d + U'.2 d = 0
      rw [hlow d hd, hlow' d hd, add_zero]
    · obtain ⟨q, hq⟩ := (exists_mem_smoothing_iff hS ⟨j, h⟩ s (e, U.1 + U'.1)).2 (by
        simpa using (isRegularLink_of_isLinkFibre (i := Fin.last k) X.length_le
          (X.isLink (Fin.last k)) ⟨j, h⟩).smul_add _ _ _ _
            ((exists_mem_smoothing_iff hS ⟨j, h⟩ s (e, U.1)).1 ⟨p, hp⟩)
            ((exists_mem_smoothing_iff hS ⟨j, h⟩ s (e, U'.1)).1 ⟨p', hp'⟩) 1 1)
      obtain ⟨c, L, hL⟩ := exists_linearMap_smoothing hS ⟨j, h⟩ s e
      have hq' := hL _ _ hq
      rw [hL _ _ hp, hL _ _ hp']
      rw [hq'] at hq
      simpa [map_add] using hq
    · obtain ⟨ho₁, ho₂⟩ := Prod.mk.inj ho
      obtain ⟨-, ho₂'⟩ := Prod.mk.inj ho'
      rw [ho₁, ho₂, ho₂']
      refine Prod.ext rfl (funext fun q ↦ ?_)
      cases q <;> simp [shiftInf]
  smul_mem j := fun e U pt V b ⟨h, hlow, p, hp, ho⟩ ↦ by
    refine ⟨h, fun d hd ↦ ?_, (p.1, b • p.2), ?_, ?_⟩
    · show b * U.2 d = 0
      rw [hlow d hd, mul_zero]
    · obtain ⟨q, hq⟩ := (exists_mem_smoothing_iff hS ⟨j, h⟩ s (e, b • U.1)).2 (by
        simpa using (isRegularLink_of_isLinkFibre (i := Fin.last k) X.length_le
          (X.isLink (Fin.last k)) ⟨j, h⟩).smul_add _ _ _ _
            ((exists_mem_smoothing_iff hS ⟨j, h⟩ s (e, U.1)).1 ⟨p, hp⟩)
            ((exists_mem_smoothing_iff hS ⟨j, h⟩ s (e, U.1)).1 ⟨p, hp⟩) b 0)
      obtain ⟨c, L, hL⟩ := exists_linearMap_smoothing hS ⟨j, h⟩ s e
      have hq' := hL _ _ hq
      rw [hL _ _ hp]
      rw [hq'] at hq
      simpa using hq
    · obtain ⟨ho₁, ho₂⟩ := Prod.mk.inj ho
      rw [ho₁, ho₂]
      refine Prod.ext rfl (funext fun q ↦ ?_)
      cases q <;> simp [shiftInf]
  point_eq j := fun e U U' pt pt' V V' ⟨h, _, p, hp, ho⟩ ⟨_, _, p', hp', ho'⟩ ↦ by
    obtain ⟨c, L, hL⟩ := exists_linearMap_smoothing hS ⟨j, h⟩ s e
    rw [(Prod.mk.inj ho).1, (Prod.mk.inj ho').1, hL _ _ hp, hL _ _ hp']
  support j := fun ⟨w, o⟩ ⟨h, _, p, hp, ho⟩ q hq ↦ by
    simp only [Fin.val_last] at hq
    rw [ho]
    cases q with
    | zero => exact ⟨rfl, rfl⟩
    | succ q =>
      by_cases hb : ∃ c, bodySlot k c = q
      · obtain ⟨c, rfl⟩ := hb
        exact (hS.1 _).apply_bodySlot hp c
      · exfalso
        rw [CobordismSingularities.Excision.range_linkCoord] at hq
        obtain ⟨c, hc⟩ := not_not.1 hq
        cases c with
        | zero => simp [wallCoord] at hc
        | succ c => exact hb ⟨c, Nat.succ_injective hc⟩

include hS in
/-- Moved walls lie in the coordinates of their strata. -/
theorem support_smoothWalls (s : ExtSimplex l) (j : ℕ) :
    ∀ x ∈ smoothWalls (n := n) S s j, ∀ q ∉ stratumCoords (k + 1) j,
      x.2.1 q = 0 ∧ x.2.2 q = 0 := by
  rintro x ⟨h, -, p, hp, ho⟩ q hq
  rw [ho]
  cases q with
  | zero => exact ⟨rfl, rfl⟩
  | succ q =>
    exact (coords_of_mem_smoothing hS hp).1 q fun hq' ↦
      hq ((succ_mem_stratumCoords_iff (Nat.lt_succ_iff.1 h)).2 hq')

include hS in
/-- Moved walls have radial coordinates not negative. -/
theorem nonneg_smoothWalls (s : ExtSimplex l) (j : ℕ) :
    ∀ x ∈ smoothWalls (n := n) S s j, ∀ q < k + 1 - j, 0 ≤ x.2.1 q := by
  rintro x ⟨h, -, p, hp, ho⟩ q hq
  rw [ho]
  cases q with
  | zero => exact le_rfl
  | succ q => exact (coords_of_mem_smoothing hS hp).2 q (show q < k - j by omega)

include hS in
/-- Radial vectors are not moved. -/
theorem radial_smoothWalls (s : ExtSimplex l) (j : ℕ) (e pt V : ℕ → ℝ) (a : Fin n → ℝ)
    (hw : ((e, (0, a)), (pt, V)) ∈ smoothWalls (n := n) S s j) : V = 0 := by
  obtain ⟨h, -, p, hp, ho⟩ := hw
  obtain ⟨c, L, hL⟩ := exists_linearMap_smoothing hS ⟨j, h⟩ s e
  rw [(Prod.mk.inj ho).2, show p.2 = L 0 from congrArg Prod.snd (hL _ _ hp), map_zero]
  exact funext fun q ↦ by cases q <;> rfl

/-- The fibre at the base point of a frame, read through it, as a tuple of the shorter datum. -/
def fibreTuple (f : X.TopFrame) :
    (X.toStructuredShape.truncate k (Nat.le_succ k)).Tuple 1
      (fun d ↦ (morphismIndex n k d).len) 0 :=
  ⟨(linkIntervals n k, fun j _ ↦ X.toStructuredShape.frameCylinder (Fin.last k) f j,
    fun i j _ ↦ X.toStructuredShape.frameWalls (Fin.last k) f i j),
    (X.isLink (Fin.last k) f).isTuple (X.isDatumShape.truncate _)⟩

/-- The vectors of a stratum of a fibre read through a frame are those of the fibre. -/
theorem linkVectors_of_mem_frameCylinder {f : X.TopFrame} {j : Fin (k + 1)}
    {z : (X.toStructuredShape.truncate k (Nat.le_succ k)).Graph j 0}
    (hz : z ∈ X.toStructuredShape.frameCylinder (Fin.last k) f j) :
    (f.proj, (z.1.1.1, z.1.2.1)) ∈ X.toStructuredShape.linkVectors (Fin.last k) j := by
  obtain ⟨-, -, b, v, -, h⟩ := hz
  exact ⟨_, h, rfl⟩

/-- The links of the shorter datum are regular. -/
theorem isRegularLink_below (i : Fin k) (j : Fin ((i : ℕ) + 1)) :
    Extend.IsRegularLink (X.toStructuredShape.truncate k (Nat.le_succ k)) i j :=
  isRegularLink_of_isLinkFibre (X := X.below.toStructuredShape)
    (i.isLt.trans_le X.below.length_le) (X.below.isLink i) j

/-- Where the radial coordinate of a wall inside a fibre is zero the point is one of the wall, and
a vector there is a radial one plus one of the wall. -/
theorem exists_linkWall_of_apply_eq_zero {i : Fin k} {j : Fin ((i : ℕ) + 1)}
    {f : X.TopFrame} {e u : ℕ → ℝ}
    (h : (f.proj, (e, u)) ∈
      X.toStructuredShape.linkVectors (Fin.last k) (j.castLE (Nat.succ_le_succ i.isLt.le)))
    (h0 : e (radialCoord k i) = 0) :
    ∃ (eS e' : PointVector) (b : ℝ) (u' : ℕ → ℝ),
      (f.proj, eS) ∈ X.toStructuredShape.linkVectors (Fin.last k) i.succ ∧
      (((f.proj, eS), e'), (e, u')) ∈ X.linkWall (Fin.last k) i j ∧
      (f.proj, (e, u')) ∈
        X.toStructuredShape.linkVectors (Fin.last k) (j.castLE (Nat.succ_le_succ i.isLt.le)) ∧
      Pi.single (radialCoord k i) b + u' = u := by
  obtain ⟨zE₀, hE₀, he⟩ := h
  obtain ⟨v, hv⟩ := mk_repr_symm_repr (X := X.toStructuredShape) (i := Fin.last k) (α := f)
    (congrArg Prod.fst he :)
  obtain ⟨ε, -, hpos, hε⟩ := (fibreTuple f).2.2.2.2.1 i j 0
  have he1 : zE₀.1.1 = (e, u) := congrArg Prod.snd he
  let z : (X.toStructuredShape.truncate k (Nat.le_succ k)).Graph
      (j.castLE (Nat.succ_le_succ i.isLt.le)) 0 :=
    (((e, (sliceTime n k, ExtSimplex.vertex 0)), (u, linkDirection n k zE₀.1.2.1 v)), zE₀.2)
  have hz : z ∈ X.toStructuredShape.frameCylinder (Fin.last k) f _ :=
    ⟨Collar.sliceTime_mem_box _ _, fun d hd ↦ if_neg hd.ne, _, v, rfl, by
      show (((e, u), (zE₀.1.2.1, _)), zE₀.2) ∈ X.link (Fin.last k) _
      rw [← he1, ← hv]
      exact hE₀⟩
  obtain ⟨zS, hzS, zE, hE, pv, hpv, a, b, -, -, h₁, h₂, -⟩ :=
    (hε z (h0.trans_lt (hpos _ hz.1))).1 hz
  obtain ⟨hq, rfl⟩ := mem_walls_iff.1 hpv
  have hpv0 := (wallFun_proj hq).2.2.1
  have hpt : e = Pi.single (radialCoord k i) a +
      (Extend.wallFun (fibreTuple f) i j 0 (zS.1, zE.1.1)).1 := congrArg Prod.fst h₁
  have ha : a = 0 := by simpa [hpv0, h0] using (congrFun hpt (radialCoord k i)).symm
  rw [ha, Pi.single_zero, zero_add] at hpt
  obtain ⟨⟨z', hz', hze⟩, -⟩ := (wallImage_image (isRegularLink_below i j)).subset ⟨_, hq, rfl⟩
  have hv' : z'.1.1.1 = e := (congrArg (fun y : FamilyVector n 0 ↦ y.1.1) hze :).trans hpt.symm
  have hu' : z'.1.2.1 = (Extend.wallFun (fibreTuple f) i j 0 (zS.1, zE.1.1)).2 :=
    congrArg (fun y : FamilyVector n 0 ↦ y.2.1) hze
  have hLV := linkVectors_of_mem_frameCylinder hz'
  rw [hv', hu'] at hLV
  obtain ⟨-, -, hwall⟩ := hpv
  refine ⟨_, zE.1.1, b, _, linkVectors_of_mem_frameCylinder hzS, ?_, hLV,
    (congrArg Prod.fst h₂).symm⟩
  rw [hpt]
  exact hwall

/-- The walls inside a fibre have radial coordinate zero. -/
theorem linkWall_apply_radialCoord {i : Fin k} {j : Fin ((i : ℕ) + 1)} (f : X.TopFrame)
    {eS e' p : PointVector} (h : (((f.proj, eS), e'), p) ∈ X.linkWall (Fin.last k) i j) :
    p.1 (radialCoord k i) = 0 := by
  have hmem : ((((((eS.1, (sliceTime n k, ExtSimplex.vertex 0)), (eS.2, 0)) :
      FamilyVector n 0), e'), p) : WallGraph n 0) ∈ (fibreTuple f).walls i j 0 :=
    ⟨Collar.sliceTime_mem_box _ _, fun d hd ↦ ⟨if_neg hd.ne, rfl⟩, h⟩
  obtain ⟨hq, rfl⟩ := mem_walls_iff.1 hmem
  exact (wallFun_proj hq).2.2.1

include hS in
/-- The moved walls inside a fibre lie over the moved stratum. -/
theorem smoothed_linkWall {i : Fin k} {j : Fin ((i : ℕ) + 1)} {s : ExtSimplex l}
    {eS pS e' e p : PointVector} (hpS : ((s, eS), pS) ∈ S i.succ)
    (hw : ((((β s).proj, eS), e'), e) ∈ X.linkWall (Fin.last k) i j)
    (hp : ((s, e), p) ∈ S (j.castLE (Nat.succ_le_succ i.isLt.le))) :
    (stratumCoords k ((i : ℕ) + 1)).indicator p.1 = pS.1 ∧
      (stratumCoords k ((i : ℕ) + 1)).indicator p.2 = pS.2 ∧
      p.1 (radialCoord k i) = 0 ∧ p.2 (radialCoord k i) = 0 := by
  obtain ⟨ι, hW, -, -, hproj, -⟩ := hS.isTuple_cylinder.2.2.1 i j 0
  obtain ⟨t, ht, htbox⟩ := exists_time_linkIntervalsOver n k l
  have hmem : ((((((pS.1, (t, s)), (pS.2, 0)) : FamilyVector n l), e'), p) : WallGraph n l) ∈
      X.smoothedWalls β S i j := ⟨htbox s, fun d hd ↦ ⟨ht d hd, rfl⟩, eS, e, hpS, hw, hp⟩
  obtain ⟨q, hq, he⟩ := (Set.ext_iff.1 hW _).1 hmem
  obtain rfl : q = ((((pS.1, (t, s)), (pS.2, 0)) : FamilyVector n l), e') := congrArg Prod.fst he
  obtain rfl : ι _ = p := congrArg Prod.snd he
  exact hproj _ hq

include hS in
/-- **Moving keeps corners.** -/
theorem apply_radialCoord_smoothWalls_iff (s : ExtSimplex l) (i : Fin k) (j : ℕ)
    (hji : j ≤ (i : ℕ)) :
    ∀ x ∈ smoothWalls (n := n) S s j,
      x.1.1 (radialCoord k i) = 0 ↔ x.2.1 (radialCoord (k + 1) i) = 0 := by
  rintro ⟨⟨e, U⟩, o⟩ ⟨h, -, p, hp, ho⟩
  change o = _ at ho
  subst ho
  have hr : radialCoord (k + 1) i = radialCoord k i + 1 := by
    have := i.isLt
    simp only [radialCoord]
    omega
  show e (radialCoord k i) = 0 ↔ shiftInf 0 p.1 (radialCoord (k + 1) i) = 0
  rw [hr]
  show _ ↔ p.1 (radialCoord k i) = 0
  obtain ⟨j', rfl⟩ : ∃ j' : Fin ((i : ℕ) + 1), (j' : ℕ) = j := ⟨⟨j, by omega⟩, rfl⟩
  change ((s, (e, U.1)), p) ∈ S (j'.castLE (Nat.succ_le_succ i.isLt.le)) at hp
  obtain ⟨c, L, hL⟩ := exists_linearMap_smoothing hS (j'.castLE (Nat.succ_le_succ i.isLt.le)) s e
  have hLV := (exists_mem_smoothing_iff hS _ _ _).1 ⟨p, hp⟩
  obtain rfl := hL _ _ hp
  constructor
  · intro h0
    obtain ⟨eS, e', b, u', hS₁, hw, hu', -⟩ := exists_linkWall_of_apply_eq_zero hLV h0
    obtain ⟨pS, hpS⟩ := (exists_mem_smoothing_iff hS _ _ _).2 hS₁
    obtain ⟨p₁, hp₁⟩ := (exists_mem_smoothing_iff hS _ _ _).2 hu'
    have := (smoothed_linkWall hS hpS hw hp₁).2.2.1
    rwa [hL _ _ hp₁] at this
  · intro h0
    obtain ⟨q, hq⟩ := (exists_mem_smoothing_iff hS _ _ _).2
      ((isRegularLink_of_isLinkFibre (i := Fin.last k) X.length_le (X.isLink (Fin.last k))
        (j'.castLE (Nat.succ_le_succ i.isLt.le))).zero_mem hLV)
    obtain ⟨z, hz, hz₁, hz₂, hzs⟩ := exists_mem_smoothedCylinder hS hq
    have hq0 : q = (c, 0) := by rw [hL _ _ hq, map_zero]
    let P : (X.toStructuredShape.truncate k (Nat.le_succ k)).Tuple 1
        (fun d ↦ (morphismIndex n k d).len) l :=
      ⟨(linkIntervalsOver n k l, fun j _ ↦ X.smoothedCylinder β S j,
        fun i j _ ↦ X.smoothedWalls β S i j), hS.isTuple_cylinder⟩
    obtain ⟨zS, hzS, e'', -, hsrc, himg⟩ := exists_mem_link_of_mem_strata (p := P) (i := i)
      (j := j') (β := 0) hz (by rw [hz₁, hq0]; exact h0) (by rw [hz₂, hq0]; rfl)
    obtain ⟨-, -, eS, e₁, -, hw, hp₁⟩ := (mem_walls_iff (p := P)).2 ⟨hsrc, rfl⟩
    have hs : zS.1.1.2.2 = s :=
      (congrArg (fun y : FamilyVector n l ↦ y.1.2.2) himg :).trans hzs
    have himg : Extend.wallFun P i j' 0 (zS.1, e'') = q := Prod.ext
      ((congrArg (fun y : FamilyVector n l ↦ y.1.1) himg :).trans hz₁)
      ((congrArg (fun y : FamilyVector n l ↦ y.2.1) himg :).trans hz₂)
    rw [himg] at hp₁
    simp only [hs] at hw hp₁
    obtain rfl : e₁ = (e, 0) := hS.eq_of_mem X hp₁ hq
    exact linkWall_apply_radialCoord (β s) hw

include hS in
/-- **Over a stratum of the fibre the differences of moved walls lie in the coordinates of the
deeper links.** -/
theorem nested_smoothWalls (s : ExtSimplex l) {f : (ofShape X.toStructuredShape).Frame
      (Fin.last k).succ} (hf : f.proj = (β s).proj) (i : Fin k) (e : ℕ → ℝ)
    (r : StratumRep (ofShape X.toStructuredShape)
      (i.succ.castLE (Nat.succ_le_succ (Fin.last k).isLt.le)))
    (hr : (e, r) ∈ (ofShape X.toStructuredShape).link (Fin.last k) f i.succ) (j : ℕ) :
    ∀ x ∈ compWalls (smoothWalls S s) e r j, ∀ q ∉ range (linkCoord (k + 1) i),
      x.2.1 q = 0 ∧ x.2.2 q = 0 := by
  rintro x ⟨p, u, pt₀, V₀, pt₁, V₁, hrw, ⟨h₀, -, p₀, hp₀, ho₀⟩, ⟨h₁, -, p₁, hp₁, ho₁⟩, hx⟩ q hq
  rw [hr.2.1] at hrw
  obtain ⟨-, i', j'', hi', rfl, hwall⟩ := hrw
  obtain rfl : i' = i := Fin.ext (by simpa using hi')
  simp only [Prod.fst_add] at hp₁
  rw [add_comm u] at hp₁
  rw [hf] at hwall
  obtain ⟨hc₁, hc₂, hr₁, hr₂⟩ := smoothed_linkWall hS hp₀ hwall hp₁
  obtain ⟨e₀, e₀'⟩ := Prod.mk.inj ho₀
  obtain ⟨e₁, e₁'⟩ := Prod.mk.inj ho₁
  rw [hx, e₀, e₀', e₁, e₁']
  cases q with
  | zero => simp [shiftInf]
  | succ q =>
    show p₁.1 q - p₀.1 q = 0 ∧ p₁.2 q - p₀.2 q = 0
    rw [← hc₁, ← hc₂]
    classical
    by_cases hm : q ∈ stratumCoords k ((i' : ℕ) + 1)
    · simp [Set.indicator_of_mem hm]
    · have hqr : q = radialCoord k i' := by
        by_contra hne
        refine hq ?_
        have hik := i'.isLt
        by_cases hqk : q < k
        · have : k - ((i' : ℕ) + 1) < q := by
            refine lt_of_le_of_ne (not_lt.1 fun h ↦ hm (Or.inl h)) (Ne.symm hne)
          exact ⟨q - (k - i'), by rw [linkCoord_of_lt (by omega)]; omega⟩
        · obtain ⟨b, hb⟩ := mem_range_linkBody.2 fun hd ↦ hm (Or.inr ⟨not_lt.1 hqk, hd⟩)
          exact ⟨i' + b, by
            rw [linkCoord_of_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hb]; omega⟩
      simp [hqr, hr₁, hr₂, Set.indicator_of_notMem (hqr ▸ hm)]

end Smoothing

end CobordismSingularities.Collar
