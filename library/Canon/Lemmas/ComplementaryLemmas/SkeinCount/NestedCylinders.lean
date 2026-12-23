/-
Two concentric cylinders in ℂ³ as a brane with two components.
-/
import Canon.Lemmas.Supplements.SkeinCount.PiercedCylinder
import Canon.Lemmas.Manifold.InducedMetric
import Canon.Lemmas.FurtherProofs.SkeinCount.ChainCycle
import Canon.Lemmas.SkeinCount.Cylinder.Band

/-!
# A brane with two components

The cylinders `|z₁| = 1` and `|z₁| = 2`, with `z₂` and `z₃` real, form a brane with two components.
The four-space `{z₁ = 0}` may be added any number of times to the part of the chain that belongs to
each of them, `k` times to the first and `l` times to the second.  Then the disc `z ↦ (z, 0, 0)`,
with its boundary on the first component, has the linking numbers `k` and `l` with the two.

## Main definitions and results

* `ComplementaryLemmas.NestedCylinders.nested`: the brane.
* `ComplementaryLemmas.NestedCylinders.linked k l`: the same with the four-space.
* `ComplementaryLemmas.NestedCylinders.linkingNumber_disc`: the linking numbers of the disc.
-/

noncomputable section

open Set Module Topology
open SkeinsOnBranes SkeinsOnBranes.Cylinder
open SkeinsOnBranes.Flat (symplectic form form_mulI_field field field_ne_zero mulI real)
open SkeinCount.Flat (Part boundary_part partOrientation)
open Canon.Models.CayleyDisc
open Supplements.PiercedCylinder
open scoped Manifold ContDiff

namespace ComplementaryLemmas.NestedCylinders

/-- The two cylinders. -/
def two : space ⊕ space → (Fin 3 → ℂ) :=
  Sum.elim (cylinderMap 1) (cylinderMap 2)

theorem contMDiff_two : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) ∞ two :=
  (contMDiff_cylinderMap 1).sumElim (contMDiff_cylinderMap 2)

/-- The radius of the component of a point. -/
def radius (m : space ⊕ space) : ℝ :=
  Sum.elim (fun _ => 1) (fun _ => 2) m

theorem radius_pos (m : space ⊕ space) : 0 < radius m := by
  rcases m with x | x <;> simp [radius]

theorem mfderiv_two (m : space ⊕ space) (v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) two m v =
      fderiv ℝ (cylinderFun (radius m)) (Sum.elim id id m : space) v := by
  rcases m with x | x
  · exact (DFunLike.congr_fun (Manifold.mfderiv_comp_inl two x) v).symm.trans
      (mfderiv_cylinderMap 1 x v)
  · exact (DFunLike.congr_fun (Manifold.mfderiv_comp_inr two x) v).symm.trans
      (mfderiv_cylinderMap 2 x v)

theorem norm_two (m : space ⊕ space) : ‖two m 0‖ = radius m := by
  rcases m with x | x
  · exact ((range_cylinderMap one_pos).subset (mem_range_self x)).1
  · exact ((range_cylinderMap two_pos).subset (mem_range_self x)).1

theorem isClosedEmbedding_cylinderMap {ρ : ℝ} (hρ : 0 < ρ) : IsClosedEmbedding (cylinderMap ρ) := by
  have h0 (Y : Type) [TopologicalSpace Y] [T2Space Y] :
      IsClosedEmbedding fun y : Y => ((0 : ℝ), y) :=
    Function.LeftInverse.isClosedEmbedding (f := Prod.snd) (fun _ => rfl) continuous_snd
      (Continuous.prodMk_right (0 : ℝ))
  exact (h0 _).of_comp_iff.1
    ((isClosedEmbedding_family (fun _ => ρ) continuous_const fun _ => hρ).comp (h0 space))

theorem two_injective : Function.Injective two := by
  intro m m' h
  have h0 := (norm_two m).symm.trans ((congrArg (fun z : Fin 3 → ℂ => ‖z 0‖) h).trans (norm_two m'))
  rcases m with x | x <;> rcases m' with y | y
  · exact congrArg _ ((isClosedEmbedding_cylinderMap one_pos).injective h)
  · norm_num [radius] at h0
  · norm_num [radius] at h0
  · exact congrArg _ ((isClosedEmbedding_cylinderMap two_pos).injective h)

theorem isClosedEmbedding_two : IsClosedEmbedding two :=
  (isClosedEmbedding_cylinderMap one_pos).sumElim (isClosedEmbedding_cylinderMap two_pos)
    two_injective

theorem isLagrangian_two : symplectic.IsLagrangianEmbedding (𝓡 3) two := by
  refine ⟨⟨isClosedEmbedding_two.isEmbedding, contMDiff_two, fun m v w h => ?_⟩,
    Flat.isLagrangian.2.1, fun m v w => ?_⟩
  · exact fderiv_cylinderFun_injective (radius_pos m).ne' (Sum.elim id id m : space).2
      ((mfderiv_two m v).symm.trans (h.trans (mfderiv_two m w)))
  · exact (congrArg₂ (fun a b => form ![a, b]) (mfderiv_two m v) (mfderiv_two m w)).trans
      (form_cylinderFun (radius_pos m) (Sum.elim id id m : space).2 v w)

/-- One flap for each cylinder. -/
def twoFlap (e : ℝ) : Chain → (Fin 3 → ℂ) :=
  Sum.elim (fun v => flapFun 1 e v.1.val) fun v => flapFun 2 e v.1.val

theorem contMDiff_flap (ρ e : ℝ) :
    ContMDiff (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) ∞ fun v : halfDomain => flapFun ρ e v.1.val := fun v =>
  ((contDiffAt_flapFun_prod (fun _ => ρ) contDiff_const e 0 v.2).comp _
    (contDiffAt_const.prodMk contDiffAt_id)).contMDiffAt.comp v
      (((𝓡∂ 4).contMDiff.comp contMDiff_subtype_val) v)

theorem contMDiff_twoFlap (e : ℝ) : ContMDiff (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) ∞ (twoFlap e) :=
  (contMDiff_flap 1 e).sumElim (contMDiff_flap 2 e)

theorem isProperMap_flap {ρ e : ℝ} (hρ : 0 < ρ) (he : e * e = 1) :
    IsProperMap fun v : halfDomain => flapFun ρ e v.1.val := by
  refine isProperMap_of_comp_of_inj (contMDiff_flap ρ e).continuous
    (Continuous.prodMk_right (0 : ℝ)) ?_ (Prod.mk_right_injective 0)
  exact (isClosedEmbedding_flap (fun _ => ρ) contDiff_const (fun _ => hρ) he).isProperMap.comp
    (Function.LeftInverse.isClosedEmbedding (f := Prod.snd) (fun _ => rfl) continuous_snd
      (Continuous.prodMk_right (0 : ℝ))).isProperMap

theorem isProperMap_twoFlap {e : ℝ} (he : e * e = 1) : IsProperMap (twoFlap e) :=
  isProperMap_sumElim (isProperMap_flap one_pos he) (isProperMap_flap two_pos he)

theorem twoFlap_boundaryParam (e : ℝ) (m : space ⊕ space) :
    twoFlap e (boundaryParam m) = two m := by
  rcases m with x | x <;>
    simp [twoFlap, two, boundaryParam, flapFun, edge, Flat.edge_val, base_edgeLinear, cylinderMap,
      Flat.edgeLinear_apply]

theorem norm_twoFlap (e : ℝ) (w : Chain) :
    ‖twoFlap e w 0‖ = Sum.elim (fun _ => 1) (fun _ => 2) w := by
  have key {ρ : ℝ} (hρ : 0 < ρ) (v : halfDomain) : ‖flapFun ρ e v.1.val 0‖ = ρ := by
    rw [(flapFun_apply ρ e v.1.val).1]
    exact ((mem_range_cylinderFun hρ _).1 ⟨base v.1.val, v.2, rfl⟩).1
  rcases w with v | v
  exacts [key one_pos v, key two_pos v]

/-- The flaps meet the cylinders in their edges only. -/
theorem exists_of_twoFlap_eq {e : ℝ} (he : e ≠ 0) {w : Chain} {m : space ⊕ space}
    (h : twoFlap e w = two m) : w ∈ range boundaryParam := by
  have h0 : (twoFlap e w 2).im = 0 := by
    rw [h]
    rcases m with x | x
    · exact ((range_cylinderMap one_pos).subset (mem_range_self x)).2.2
    · exact ((range_cylinderMap two_pos).subset (mem_range_self x)).2.2
  have key (ρ : ℝ) (v : halfDomain) (hv : (flapFun ρ e v.1.val 2).im = 0) : v ∈ range edge := by
    rw [range_edge]
    refine (isBoundaryPoint_iff v).2 ?_
    rw [(flapFun_apply ρ e v.1.val).2.2] at hv
    simpa [he] using hv
  rcases w with v | v
  · obtain ⟨x, rfl⟩ := key 1 v h0
    exact ⟨Sum.inl x, rfl⟩
  · obtain ⟨x, rfl⟩ := key 2 v h0
    exact ⟨Sum.inr x, rfl⟩

theorem mfderiv_twoFlap (e : ℝ) (m : space ⊕ space) (ν : EuclideanSpace ℝ (Fin 4)) :
    mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (twoFlap e) (boundaryParam m) ν =
      fderiv ℝ (cylinderFun (radius m)) (Sum.elim id id m : space) (base ν) +
        (e * ν 0) • mulI (real field) := by
  have key (ρ : ℝ) (x : space) := (mfderiv_flap ρ e (edge x) ν).trans
    (congrArg (fun y => fderiv ℝ (cylinderFun ρ) y (base ν) + (e * ν 0) • mulI (real field))
      (base_edgeLinear x.1))
  rcases m with x | x
  · exact (DFunLike.congr_fun (Manifold.mfderiv_comp_inl (twoFlap e) (edge x)) ν).symm.trans
      (key 1 x)
  · exact (DFunLike.congr_fun (Manifold.mfderiv_comp_inr (twoFlap e) (edge x)) ν).symm.trans
      (key 2 x)

/-- The four flaps start along the covectors of the field and their negatives. -/
theorem exists_covector (m : (space ⊕ space) ⊕ (space ⊕ space)) (ν : EuclideanSpace ℝ (Fin 4))
    (hν : Manifold.IsOutwardPointing (𝓡∂ 4) (Sum.map boundaryParam boundaryParam m) ν) :
    ∃ r : ℝ, 0 < r ∧ ∀ w : EuclideanSpace ℝ (Fin 3),
      form ![mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) two (Sum.elim id id m) w,
        -mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (Sum.elim (twoFlap 1) (twoFlap (-1)))
          (Sum.map boundaryParam boundaryParam m) ν] =
      Sum.elim (fun _ => 1) (fun _ => -1) m * r * inner ℝ field w := by
  have hν0 := ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 hν).2
  have key (e : ℝ) (m : space ⊕ space) (w : EuclideanSpace ℝ (Fin 3)) :
      form ![fderiv ℝ (cylinderFun (radius m)) (Sum.elim id id m : space) w,
        -(fderiv ℝ (cylinderFun (radius m)) (Sum.elim id id m : space) (base ν) +
          (e * ν 0) • mulI (real field))] = e * -ν 0 * inner ℝ field w := by
    have hm := (Sum.elim id id m : space).2
    have h (a b c : Fin 3 → ℂ) (t : ℝ) :
        form ![a, t • b + c] = t * form ![a, b] + form ![a, c] := by
      have h (v : Fin 3 → ℂ) : (![a, v] : Fin 2 → Fin 3 → ℂ) = Function.update ![a, 0] 1 v := by
        ext i; fin_cases i <;> rfl
      rw [h, form.map_update_add, form.map_update_smul, ← h, ← h, smul_eq_mul]
    rw [neg_add_rev, ← neg_smul, ← map_neg, h, form_mulI_field, form_cylinderFun (radius_pos m) hm,
      fderiv_cylinderFun_two _ hm]
    simp [field, EuclideanSpace.inner_single_left]
  refine ⟨-ν 0, neg_pos.2 hν0, fun w => ?_⟩
  rcases m with m | m
  · exact (congrArg₂ (fun a b : Fin 3 → ℂ => form ![a, -b]) (mfderiv_two m w)
      ((DFunLike.congr_fun (Manifold.mfderiv_comp_inl (I := 𝓡∂ 4) (I₂ := 𝓘(ℝ, Fin 3 → ℂ))
        (Sum.elim (twoFlap 1) (twoFlap (-1))) (boundaryParam m)) ν).symm.trans
          (mfderiv_twoFlap 1 m ν))).trans (key 1 m w)
  · exact (congrArg₂ (fun a b : Fin 3 → ℂ => form ![a, -b]) (mfderiv_two m w)
      ((DFunLike.congr_fun (Manifold.mfderiv_comp_inr (I := 𝓡∂ 4) (I₂ := 𝓘(ℝ, Fin 3 → ℂ))
        (Sum.elim (twoFlap 1) (twoFlap (-1))) (boundaryParam m)) ν).symm.trans
          (mfderiv_twoFlap (-1) m ν))).trans (key (-1) m w)

/-- The Euclidean metric on the two copies of the punctured space. -/
theorem exists_metric : ∃ g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun m : space ⊕ space => TangentSpace (𝓡 3) m), ∀ m (v w : EuclideanSpace ℝ (Fin 3)),
      g.inner m v w = inner ℝ v w := by
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ (Sum.elim Subtype.val Subtype.val : space ⊕ space →
      EuclideanSpace ℝ (Fin 3)) := contMDiff_subtype_val.sumElim contMDiff_subtype_val
  have hd (m : space ⊕ space) (v : EuclideanSpace ℝ (Fin 3)) :
      mfderiv (𝓡 3) (𝓡 3) (Sum.elim Subtype.val Subtype.val : space ⊕ space →
        EuclideanSpace ℝ (Fin 3)) m v = v := by
    have key (x : space) :
        mfderiv (𝓡 3) (𝓡 3) (Subtype.val : space → EuclideanSpace ℝ (Fin 3)) x v = v := by
      rw [Manifold.mfderiv_opens_subtype_val]
      rfl
    rcases m with x | x
    · exact (DFunLike.congr_fun (Manifold.mfderiv_comp_inl
        (Sum.elim Subtype.val Subtype.val) x) v).symm.trans (key x)
    · exact (DFunLike.congr_fun (Manifold.mfderiv_comp_inr
        (Sum.elim Subtype.val Subtype.val) x) v).symm.trans (key x)
  obtain ⟨g, hg⟩ := Manifold.exists_inducedMetric (β := innerSL ℝ)
    (fun v w : EuclideanSpace ℝ (Fin 3) => real_inner_comm w v)
    (fun v hv => real_inner_self_pos.2 hv) hf fun m v w h => (hd m v).symm.trans (h.trans (hd m w))
  exact ⟨g, fun m v w => (hg m v w).trans (congrArg₂
    (fun a b : EuclideanSpace ℝ (Fin 3) => inner ℝ a b) (hd m v) (hd m w))⟩

/-- The field along the third coordinate is smooth. -/
theorem contMDiff_field : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun m : space ⊕ space =>
    (⟨m, field⟩ : TangentBundle (𝓡 3) (space ⊕ space)) := by
  have h : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x : space =>
      (⟨x, field⟩ : TangentBundle (𝓡 3) space) :=
    standing.contMDiff_vectorField.comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
  have hl := (ContMDiff.inl (I := 𝓡 3) (n := ∞) (M := space) (M' := space)).contMDiff_tangentMap
    (m := ∞) le_rfl |>.comp h
  have hr := (ContMDiff.inr (I := 𝓡 3) (n := ∞) (M := space) (M' := space)).contMDiff_tangentMap
    (m := ∞) le_rfl |>.comp h
  refine (hl.sumElim hr).congr fun m => ?_
  rcases m with x | x
  · exact congrArg (Bundle.TotalSpace.mk (F := EuclideanSpace ℝ (Fin 3)) (Sum.inl x))
      (DFunLike.congr_fun (mfderiv_sumInl (I := 𝓡 3) (M' := space) (q := x)
        (p := Sum.inl x)) field).symm
  · exact congrArg (Bundle.TotalSpace.mk (F := EuclideanSpace ℝ (Fin 3)) (Sum.inr x))
      (DFunLike.congr_fun (mfderiv_sumInr (I := 𝓡 3) (M := space) (q' := x)) field).symm

/-- The four flaps meet the cylinders in their edges only. -/
theorem mem_range_of_eq {w : Chain ⊕ Chain} {m : space ⊕ space}
    (h : Sum.elim (twoFlap 1) (twoFlap (-1)) w = two m) :
    w ∈ range (Sum.map boundaryParam boundaryParam) := by
  rcases w with w | w
  · obtain ⟨x, rfl⟩ := exists_of_twoFlap_eq one_ne_zero h
    exact ⟨Sum.inl x, rfl⟩
  · obtain ⟨x, rfl⟩ := exists_of_twoFlap_eq (by norm_num) h
    exact ⟨Sum.inr x, rfl⟩

/-- The two cylinders are the components of the brane. -/
def copy (b : Bool) : ConnectedComponents (space ⊕ space) :=
  (bif b then Sum.inl (Classical.arbitrary space) else Sum.inr (Classical.arbitrary space) :
    space ⊕ space)

theorem copy_isLeft (m : space ⊕ space) : copy m.isLeft = m := by
  rcases m with x | x
  · exact ConnectedComponents.coe_eq_coe'.2 ((isPreconnected_range continuous_inl
      ).subset_connectedComponent (mem_range_self x) (mem_range_self _))
  · exact ConnectedComponents.coe_eq_coe'.2 ((isPreconnected_range continuous_inr
      ).subset_connectedComponent (mem_range_self x) (mem_range_self _))

theorem copy_true_ne : copy true ≠ copy false := fun h => by
  obtain ⟨_, h⟩ := isClopen_range_inl.connectedComponent_subset
    (mem_range_self (Classical.arbitrary space)) (ConnectedComponents.coe_eq_coe'.1 h.symm)
  cases h

/-- The cylinder to which a flap belongs. -/
def chainCopy : LocallyConstant (Chain ⊕ Chain) (ConnectedComponents (space ⊕ space)) :=
  LocallyConstant.map copy ⟨fun w => (Sum.elim id id w).isLeft,
    (IsLocallyConstant.iff_continuous _).2
      (continuous_sum_dom.2 ⟨continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩,
        continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩⟩)⟩

/-- **Two concentric cylinders** as one brane, constant in time. -/
def nested : RadialBraneFamily (fun _ : ℝ => symplectic) (𝓡 3) (space ⊕ space) where
  contDiffAt_form := symplectic.contDiffAt_localTwoForm
  ambientOrientation := Flat.ambient
  isPositive_ambientOrientation := standing.isPositive_ambientOrientation
  map _ := two
  contMDiff_map := contMDiff_two.comp contMDiff_snd
  isClosedEmbedding_map := IsClosedEmbedding.id.prodMap isClosedEmbedding_two
  isLagrangian _ := isLagrangian_two
  orientation := orientation.sum orientation
  metric _ := exists_metric.choose
  contMDiff_metric := exists_metric.choose.contMDiff.comp contMDiff_snd
  vectorField _ _ := field
  contMDiff_vectorField := contMDiff_field.comp contMDiff_snd
  transverse_vectorField _ _ h := absurd h field_ne_zero
  Chain := Chain ⊕ Chain
  chainOrientation := chainOrientation.sum chainOrientation
  chainWeight := LocallyConstant.const _ 1
  chainMap _ := Sum.elim (twoFlap 1) (twoFlap (-1))
  contMDiff_chainMap := ((contMDiff_twoFlap 1).sumElim (contMDiff_twoFlap (-1))).comp contMDiff_snd
  isProperMap_chainMap := isProperMap_id.prodMap
    (isProperMap_sumElim (isProperMap_twoFlap (by norm_num)) (isProperMap_twoFlap (by norm_num)))
  boundaryParam := Sum.map boundaryParam boundaryParam
  boundaryOrientation := (orientation.sum orientation).sum (orientation.sum orientation)
  preserves_inl := Manifold.Orientation.preserves_inl _ _
  preserves_inr := Manifold.Orientation.preserves_inr _ _
  contMDiff_boundaryParam := contMDiff_boundaryParam.sumMap contMDiff_boundaryParam
  isBoundary := isBoundary_boundaryParam.sumMap isBoundary_boundaryParam
  chainWeight_boundaryParam _ := rfl
  chainMap_boundaryParam := by rintro _ (m | m) <;> exact twoFlap_boundaryParam _ m
  startsAlongCovectors _ m ν hν := (exists_covector m ν hν).imp fun r h => ⟨h.1, fun w =>
    (h.2 w).trans (congrArg _ (exists_metric.choose_spec _ field w).symm)⟩
  isTransverse _ w hw m h := absurd (mem_range_of_eq h) hw
  eventually_vectorField_eq_zero _ _ := .of_forall fun w hw m h => absurd (mem_range_of_eq h) hw
  chainMap_notMem _ w hw := fun ⟨m, h⟩ => hw (mem_range_of_eq h.symm)
  chainComponent := chainCopy
  chainComponent_boundaryParam := by
    rintro ((x | x) | (x | x))
    exacts [copy_isLeft (.inl x), copy_isLeft (.inr x), copy_isLeft (.inl x), copy_isLeft (.inr x)]

/-! ### The four-space through the disc -/

theorem axis_notMem_two (v : Part) : axis v ∉ range two := by
  rintro ⟨m, h⟩
  have h0 := norm_two m
  rw [h, show axis v 0 = 0 from rfl, norm_zero] at h0
  exact (radius_pos m).ne h0

/-- **The two cylinders with the four-space `{z₁ = 0}`** added `k` times to the chain of the first
and `l` times to that of the second. -/
def linked (k l : ℤ) : RadialBraneFamily (fun _ : ℝ => symplectic) (𝓡 3) (space ⊕ space) :=
  withPart (withPart nested boundary_part partOrientation k (Sum.inl (Classical.arbitrary space))
    contMDiff_axis isProperMap_axis fun _ => axis_notMem_two) boundary_part partOrientation l
    (Sum.inr (Classical.arbitrary space)) contMDiff_axis isProperMap_axis fun _ => axis_notMem_two

/-- The point of the four-space on the disc at `q`. -/
abbrev centreAt (q : ℝ × ℝ) : Part :=
  axisPoint (offset q)

/-- The disc meets the chain in its middle only, once in each copy of the four-space. -/
theorem eq_middle_of_eq {k l : ℤ} {q : ℝ × ℝ} {s : ℝ} {p : Surface}
    {w : ((Chain ⊕ Chain) ⊕ Part) ⊕ Part} (hp : p ∈ (𝓡∂ 2).interior Surface)
    (h : (discAt q).toFun p = (linked k l).chainMap s w) :
    p = Disc.middle ∧ (w = Sum.inl (Sum.inr (centreAt q)) ∨ w = Sum.inr (centreAt q)) := by
  have hv (v : Part) (h : (discAt q).toFun p = axis v) : p = Disc.middle ∧ v = centreAt q := by
    have h' : ![val p, (q.1 : ℂ), (q.2 : ℂ)] = axis v := (discAt_apply q p).symm.trans h
    have h0 : val p = 0 := congrFun h' 0
    rw [h0] at h'
    exact ⟨val_injective (h0.trans Disc.val_middle.symm), (axisPoint_axis v).symm.trans
      (congrArg axisPoint h'.symm)⟩
  have hf (e : ℝ) (w : Chain) : (discAt q).toFun p ≠ twoFlap e w := fun h => by
    have h1 : ‖val p‖ = _ := (congrArg norm (congrFun ((discAt_apply q p).symm.trans h) 0)).trans
      (norm_twoFlap e w)
    have h2 := Cylinder.norm_lt hp
    rcases w with v | v <;> norm_num [h1] at h2
  rcases w with ((w | w) | v) | v
  · exact absurd h (hf 1 w)
  · exact absurd h (hf (-1) w)
  · exact (hv v h).imp_right fun h => Or.inl (congrArg (Sum.inl ∘ Sum.inr) h)
  · exact (hv v h).imp_right fun h => Or.inr (congrArg Sum.inr h)

/-- The disc crosses the four-space in the positive sense. -/
theorem sign_axis (q : ℝ × ℝ) : Manifold.intersectionSign Disc.orientation partOrientation
    Flat.ambient (discAt q).toFun axis Disc.middle (centreAt q) = 1 :=
  (Manifold.intersectionSign_sumElim_inr _ chainOrientation _ _ _ (standing.chainMap 0) _ _ _).symm
    |>.trans (sign_middle 0 q 0)

/-- Both crossings of the disc with the chain are positive. -/
theorem sign_middle (k l : ℤ) (q : ℝ × ℝ) (s : ℝ) {w : ((Chain ⊕ Chain) ⊕ Part) ⊕ Part}
    (hw : w = Sum.inl (Sum.inr (centreAt q)) ∨ w = Sum.inr (centreAt q)) :
    Manifold.intersectionSign Disc.orientation (linked k l).chainOrientation Flat.ambient
      (discAt q).toFun ((linked k l).chainMap s) Disc.middle w = 1 := by
  rcases hw with rfl | rfl
  · exact (Manifold.intersectionSign_sumElim_inl _ _ _ _ _ _ _ _ _).trans
      ((Manifold.intersectionSign_sumElim_inr _ _ _ _ _ _ _ _ _).trans (sign_axis q))
  · exact (Manifold.intersectionSign_sumElim_inr _ _ _ _ _ _ _ _ _).trans (sign_axis q)

/-- The disc is transverse to the brane. -/
theorem isTransverse_disc (k l : ℤ) (q : ℝ × ℝ) (s : ℝ) :
    (discAt q).IsTransverse (linked k l).toBraneFamily s := by
  obtain ⟨h0, h1, -⟩ := isTransverse_discAt q s
  refine NodalMap.isTransverseOff_of_radial ⟨fun p hp => ?_,
    fun p hp => ⟨(h1 p hp).1.1, fun m _ => ?_⟩, fun p hp => ⟨?_, fun w hw => ?_⟩⟩
  · obtain ⟨x, hx⟩ := h0 hp
    exact ⟨Sum.inl x, hx⟩
  · obtain ⟨x, hx⟩ := h0 hp.1
    have h2 : mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (cylinderMap 1) x field = real field :=
      (mfderiv_cylinderMap 1 x field).trans (fderiv_cylinderFun_axis 1 x.2)
    have h3 : mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) two m field = real field :=
      (mfderiv_two m field).trans (fderiv_cylinderFun_axis _ (Sum.elim id id m : space).2)
    exact (congrArg (fun v : Fin 3 → ℂ => LinearIndependent ℝ ![(discAt q).partialDeriv p 1, v])
      (h2.trans h3.symm)).mp ((h1 p hp).2 x hx)
  · rintro ⟨m, hm⟩
    have h2 : radius m = ‖val p‖ := (norm_two m).symm.trans
      (congrArg norm (congrFun (hm.trans (discAt_apply q p)) 0))
    have h3 := Cylinder.norm_lt hp.1
    rcases m with x | x <;> norm_num [← h2, radius] at h3
  · obtain ⟨rfl, h⟩ := eq_middle_of_eq hp.1 hw
    exact (Manifold.intersectionSign_ne_zero_iff.1
      ((sign_middle k l q s h).trans_ne one_ne_zero)).2.2

/-- Against `J ξ` the form is the inner product with `ξ`. -/
theorem symplectic_dual (m : space ⊕ space) (w : TangentSpace (𝓡 3) m) :
    symplectic.toFun (two m) ![mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) two m w,
      Flat.complexStructure (two m) (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) two m field)] =
      exists_metric.choose.inner m field w := by
  have hm := (Sum.elim id id m : space).2
  refine (congrArg₂ (fun a b : Fin 3 → ℂ => form ![a, mulI b]) (mfderiv_two m w)
    ((mfderiv_two m field).trans (fderiv_cylinderFun_axis _ hm))).trans ?_
  refine ((form_mulI_field _).trans (fderiv_cylinderFun_two _ hm w)).trans ?_
  refine Eq.trans ?_ (exists_metric.choose_spec m field w).symm
  exact ((EuclideanSpace.inner_single_left (2 : Fin 3) (1 : ℝ) _).trans (by simp)).symm

/-- The disc leaves the chain at its boundary. -/
theorem leavesChain_disc (k l : ℤ) (q : ℝ × ℝ) (s : ℝ) :
    (discAt q).LeavesChain (linked k l).toBraneFamily s :=
  (isTransverse_disc k l q s).leavesChain_of_dual Flat.isTamed symplectic_dual fun p hp =>
    (partialDeriv_discAt q p 0).trans ((isHolomorphicAlongBoundary p hp).trans
      (congrArg mulI (partialDeriv_discAt q p 1).symm))

/-- **The linking numbers** of the disc with the two cylinders are `k` and `l`. -/
theorem linkingNumber_disc (k l : ℤ) (q : ℝ × ℝ) (s : ℝ) :
    (discAt q).linkingNumber (linked k l) s =
      Finsupp.single (copy true) k + Finsupp.single (copy false) l := by
  classical
  let a : Surface × (((Chain ⊕ Chain) ⊕ Part) ⊕ Part) :=
    (Disc.middle, Sum.inl (Sum.inr (centreAt q)))
  let b : Surface × (((Chain ⊕ Chain) ⊕ Part) ⊕ Part) := (Disc.middle, Sum.inr (centreAt q))
  have hab : a ≠ b := fun h => Sum.inl_ne_inr (congrArg Prod.snd h)
  have hm : (Disc.middle : Surface) ∈ (𝓡∂ 2).interior Surface := Disc.middle_mem_interior
  refine (leavesChain_disc k l q s).linkingNumber_eq.trans ((finsum_eq_sum_of_support_subset
    (α := (discAt q).carrier × (linked k l).Chain) (s := {a, b}) _ fun x hx => ?_).trans
      ((Finset.sum_pair hab).trans (congrArg₂ _ ?_ ?_)))
  · obtain ⟨p, w⟩ := x
    by_contra hne
    refine hx ?_
    by_cases hp : p ∈ (𝓡∂ 2).interior Surface
    · refine (if_pos hp).trans ?_
      rw [Manifold.intersectionSign_of_ne, mul_zero, Finsupp.single_zero]
      intro h
      obtain ⟨rfl, rfl | rfl⟩ := eq_middle_of_eq hp h
      exacts [hne (Finset.mem_insert_self a {b}),
        hne (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))]
    · exact if_neg hp
  · refine (if_pos hm).trans (congrArg (Finsupp.single _) ?_)
    exact (congrArg (k * ·) (sign_middle k l q s (Or.inl rfl))).trans (mul_one k)
  · refine (if_pos hm).trans (congrArg (Finsupp.single _) ?_)
    exact (congrArg (l * ·) (sign_middle k l q s (Or.inr rfl))).trans (mul_one l)

/-! ### The scheme of one disc -/

theorem exists_isCurveAt (k l : ℤ) :
    ∃ A : (linked k l).RelativeClass, (discAt 0).IsCurveAt (linked k l).toBraneFamily A 0 := by
  obtain ⟨⟨v, hv⟩, -⟩ := isCurveAt_discAt 0 0
  have h (x : Fin 3 → ℂ) (hx : x ∈ range (standing.map 0)) : x ∈ range ((linked k l).map 0) := by
    obtain ⟨y, rfl⟩ := hx
    exact ⟨Sum.inl y, rfl⟩
  exact ⟨_, ⟨{ v.toNodalMap with
      mapsTo_boundary := fun _ hp => h _ (v.mapsTo_boundary hp)
      mapsTo_elliptic := fun p hp => h _ (v.mapsTo_elliptic p hp)
      isStable := v.isStable }, hv⟩, Disc.fundamentalClass,
    fun p hp => h _ (mem_standing_discAt 0 0 hp),
    fun ψ h₀ hc hi hm hh => Disc.fundamentalClass_restrict ψ h₀ hc hi hm hh, rfl⟩

/-- The class of the disc. -/
def discClass (k l : ℤ) : (linked k l).RelativeClass :=
  (exists_isCurveAt k l).choose

/-- The disc `z ↦ (z, 0, 0)`, which is holomorphic for the only parameter. -/
abbrev disc (k l : ℤ) : CurveFamily (linked k l) (discClass k l) where
  Label := Unit
  curve _ := discAt 0
  eq_of_isomorphic _ _ _ := rfl
  hasCurveTopology := hasCurveTopology_of_discreteTopology _
  Param := Unit
  pathConnected := inferInstance
  time _ := 0
  continuous_time := continuous_const
  moduli _ := univ
  isCurveAt _ := ⟨0, (exists_isCurveAt k l).choose_spec⟩
  isCurveAt_time _ _ _ := (exists_isCurveAt k l).choose_spec

/-- The boundary of the disc with a framing along the third coordinate, on the first cylinder. -/
def band (i : Fin 1) (z : ℝ × ℝ) : space ⊕ space :=
  Sum.inl (bandAt 0 i z)

theorem mfderiv_band (i : Fin 1) (z : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (band i) z =
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (bandAt 0 i) z :=
  Manifold.mfderiv_inl_comp (bandAt 0 i) z

theorem isBandFamily_band : Skein.IsBandFamily (𝓡 3) band := by
  obtain ⟨h1, h2, h3, h4, -⟩ := isBandFamily_bandAt 0
  refine ⟨fun i => ContMDiff.inl.comp (h1 i), fun i s t => congrArg Sum.inl (h2 i s t),
    fun i s t ht => ?_, fun i j s t s' t' ht ht' h => h4 i j s t s' t' ht ht' (Sum.inl_injective h),
    fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
  rw [mfderiv_band]
  exact h3 i s t ht

/-- The band is the framed boundary of the disc. -/
theorem isBoundaryBand_band (k l : ℤ) (s : ℝ) :
    (discAt 0).IsBoundaryBand (linked k l).toBraneFamily s band := by
  obtain ⟨-, γ, h1, h2, h3⟩ := isBoundaryBand_bandAt 0 s
  refine ⟨isBandFamily_band, γ, h1, h2, fun i θ => ⟨(h3 i θ).1, ?_⟩⟩
  rw [mfderiv_band]
  exact (h3 i θ).2

end ComplementaryLemmas.NestedCylinders
