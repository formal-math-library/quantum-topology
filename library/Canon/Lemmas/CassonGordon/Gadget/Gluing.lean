/-
The gadget of a centre: the legs glued along its arms.
-/
import Canon.Lemmas.CassonGordon.Gadget.Centre
import Canon.Lemmas.Manifold.OpenGluingDesc
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.SigmaManifold
import Canon.Lemmas.CassonGordon.Model.EquivariantGluing
import Canon.Lemmas.CassonGordon.Uniqueness.GluedCopies
import Mathlib.Algebra.Group.Action.Sigma

/-!
# Gadgets exist

The three legs, induced along their characters, are glued to a centre along the arms.  The
translates of the bounded parts of an arm are closed, so the glued space is Hausdorff; the arms
keep the orientation of `ℂ²`, so it is oriented.

## Main results

* `CassonGordon.Centre.exists_gadget`.
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

variable {G : Type} [CommGroup G]

namespace Leg

variable (L : Leg G)

/-- The rotations keep the orientation of `ℂ²`. -/
theorem preserves_rot (h : Multiplicative (ZMod L.order)) :
    (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) (L.rot h) := by
  obtain ⟨s, hs⟩ := Circle.exp_surjective (ZMod.toCircle h.toAdd)
  let A : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (Manifold3.realRot (Circle.exp (s / 2))
      (Circle.exp (s / 2) ^ L.weight)).toContinuousLinearEquiv
  have hA : (L.rot h).toContinuousLinearEquiv = A.trans A := by
    refine ContinuousLinearEquiv.ext (funext fun v => ?_)
    obtain ⟨z, rfl⟩ := Knot.CassonGordon.SquareSurface.pairEquiv.surjective v
    show L.rot h (Knot.CassonGordon.SquareSurface.pairEquiv z) =
      Manifold3.realRot _ _ (Manifold3.realRot _ _ _)
    rw [rot_pairEquiv, Knot.CassonGordon.SquareSurface.realRot_pairEquiv,
      Knot.CassonGordon.SquareSurface.realRot_pairEquiv, ← mul_assoc, ← mul_assoc,
      ← Circle.coe_mul, ← Circle.coe_mul, ← mul_zpow, ← Circle.exp_add, add_halves, hs,
      Circle.coe_zpow]
  refine Orientation.euclidean_preserves_of_det_pos (L.rot h).toContinuousLinearEquiv ?_
  rw [hA, show ((A.trans A).toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] _) =
    A.toLinearEquiv.toLinearMap ∘ₗ A.toLinearEquiv.toLinearMap from rfl, LinearMap.det_comp]
  exact mul_self_pos.2 A.toLinearEquiv.isUnit_det'.ne_zero

/-- The class maps are local diffeomorphisms. -/
theorem isLocalDiffeomorph_inducedClass (g : G) :
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (inducedClass L.char g (Y := L.Plane)) := by
  intro v
  exact IsLocalDiffeomorphAt.comp (𝓡 4) L.Space
    (IsLocalDiffeomorphAt.of_comp_left (q := (Sheets.proj : Sheets G L.Plane → L.Plane))
      (f := Induced.mk L.char g) (Induced.isOpenEmbedding_mk g).continuous.continuousAt
      (Sheets.isLocalDiffeomorph_proj _) ((Diffeomorph.refl (𝓡 4) L.Plane ∞).isLocalDiffeomorph _))
    (isLocalDiffeomorph_inducedProj (φ := L.char) L.contMDiff_smul (Induced.mk L.char g v))

/-- The space of a leg is σ-compact. -/
theorem sigmaCompactSpace_space [Finite G] : SigmaCompactSpace L.Space := by
  have : LocallyCompactSpace L.Plane := inferInstance
  have : SigmaCompactSpace L.Plane := sigmaCompactSpace_of_locallyCompact_secondCountable
  refine isSigmaCompact_univ_iff.1 ?_
  rw [show (univ : Set L.Space) = ⋃ g : G, range (inducedClass L.char g) from
    (eq_univ_of_forall fun q => by
      obtain ⟨g, y, rfl⟩ := exists_inducedClass_eq q
      exact mem_iUnion.2 ⟨g, y, rfl⟩).symm]
  exact isSigmaCompact_iUnion _ fun g => isSigmaCompact_range (inducedClass L.char g).continuous

end Leg

namespace Centre

variable {L : Fin 3 → Leg G} {C : Type} [TopologicalSpace C]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) C] [IsManifold (𝓡 4) ∞ C] [MulAction G C]
  (K : Centre L C)

/-- The gluing map on a leg: the translate of the arm. -/
private def glueMap : (Σ i, (L i).Space) → C := fun q =>
  let e := exists_inducedClass_eq q.2
  e.choose • K.arm q.1 (e.choose_spec.choose : EuclideanSpace ℝ (Fin 4))

/-- The gluing map on a class over the region. -/
private theorem glueMap_class (i : Fin 3) (g : G) (v : (L i).Plane)
    (hv : (v : EuclideanSpace ℝ (Fin 4)) ∈ Leg.region) :
    K.glueMap ⟨i, inducedClass (L i).char g v⟩ = g • K.arm i v := by
  have e := (exists_inducedClass_eq (inducedClass (L i).char g v)).choose_spec.choose_spec
  obtain ⟨h, h1, h2⟩ := inducedClass_eq_iff.1 e
  calc K.glueMap ⟨i, inducedClass (L i).char g v⟩
      = (g * ((L i).char h)⁻¹) • K.arm i ((h • v : (L i).Plane) : EuclideanSpace ℝ (Fin 4)) :=
        (congrArg₂ (fun (a : G) (w : (L i).Plane) =>
          a • K.arm i (w : EuclideanSpace ℝ (Fin 4))) h1 h2).symm
    _ = g • K.arm i v := by
      rw [Leg.coe_smul, K.arm_rot i h _ hv, ← mul_smul, inv_mul_cancel_right]

/-- The points over the regions. -/
private def overRegion (_K : Centre L C) : Set (Σ i, (L i).Space) :=
  {q | ∃ g v, inducedClass (L q.1).char g v = q.2 ∧
    (v : EuclideanSpace ℝ (Fin 4)) ∈ Leg.region}

/-- A class over the regions comes from the region. -/
private theorem class_mem_overRegion_iff (i : Fin 3) (g : G) (v : (L i).Plane) :
    (⟨i, inducedClass (L i).char g v⟩ : Σ i, (L i).Space) ∈ K.overRegion ↔
      (v : EuclideanSpace ℝ (Fin 4)) ∈ Leg.region := by
  refine ⟨fun ⟨g', v', e, hv'⟩ => ?_, fun hv => ⟨g, v, rfl, hv⟩⟩
  obtain ⟨h, -, h2⟩ := inducedClass_eq_iff.1 e.symm
  rw [← h2, Leg.coe_smul]
  exact ((L i).rot_mem_region_iff h).2 hv'

/-- **The gadget of a centre exists**: a Hausdorff manifold, σ-compact when the centre is and the
group is finite, with the structure of a gadget. -/
theorem exists_gadget [T2Space C] [ContinuousConstSMul G C] :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) W) (_ : IsManifold (𝓡 4) ∞ W)
      (_ : MulAction G W) (_ : ContinuousConstSMul G W),
      ([Finite G] → [SigmaCompactSpace C] → SigmaCompactSpace W) ∧ Nonempty (Gadget K W) := by
  have hmfd : ∀ i, IsManifold (𝓡 4) ∞ (L i).Space := fun i => (L i).isManifold_space
  obtain ⟨csB, imB, hsig⟩ := Manifold.exists_sigma (fun i => (L i).Space)
    (fun _ => EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))
    fun _ _ => ContinuousLinearEquiv.refl ℝ _
  -- the inclusions of the legs
  have hmk : ∀ i, IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (Sigma.mk (β := fun i => (L i).Space) i) :=
    fun i q => by
    have : Nonempty (L i).Space := ⟨q⟩
    refine ⟨{ toPartialEquiv :=
                Set.InjOn.toPartialEquiv (Sigma.mk (β := fun i => (L i).Space) i) univ
                  sigma_mk_injective.injOn
              open_source := isOpen_univ
              open_target := isOpenMap_sigmaMk _ isOpen_univ
              contMDiffOn_toFun := (hsig i).1.contMDiffOn
              contMDiffOn_invFun := ?_ }, mem_univ q, fun _ _ => rfl⟩
    rintro _ ⟨y, -, rfl⟩
    obtain ⟨f, hf, hf'⟩ := (hsig i).2 y
    refine ((hf.congr_of_eventuallyEq ?_).contMDiffWithinAt)
    filter_upwards [(IsOpenEmbedding.sigmaMk (σ := fun i => (L i).Space) (i := i)).isOpenMap.image_mem_nhds
      (x := y) univ_mem] with z hz
    obtain ⟨w, -, rfl⟩ := hz
    rw [hf']
    exact ((sigma_mk_injective (β := fun i => (L i).Space) (i := i)).injOn).leftInvOn_invFunOn
      (mem_univ w)
  have hclass : ∀ i g, IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞
      (fun v : (L i).Plane => (⟨i, inducedClass (L i).char g v⟩ : Σ i, (L i).Space)) :=
    fun i g v => IsLocalDiffeomorphAt.comp (𝓡 4) _ ((L i).isLocalDiffeomorph_inducedClass g v)
      (hmk i _)
  have hcover : ∀ q : Σ i, (L i).Space, ∃ i g v, (⟨i, inducedClass (L i).char g v⟩ :
      Σ i, (L i).Space) = q := fun ⟨i, q⟩ => by
    obtain ⟨g, v, rfl⟩ := exists_inducedClass_eq q
    exact ⟨i, g, v, rfl⟩
  have hU : IsOpen K.overRegion := by
    have e : K.overRegion = ⋃ i, ⋃ g, (fun v : (L i).Plane =>
        (⟨i, inducedClass (L i).char g v⟩ : Σ i, (L i).Space)) ''
          (Subtype.val ⁻¹' Leg.region) := by
      ext q
      obtain ⟨i, g, v, rfl⟩ := hcover q
      rw [K.class_mem_overRegion_iff]
      refine ⟨fun hv => mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨g, v, hv, rfl⟩⟩, fun h => ?_⟩
      obtain ⟨j, h⟩ := mem_iUnion.1 h
      obtain ⟨g', h⟩ := mem_iUnion.1 h
      obtain ⟨w, hw, e⟩ := h
      exact (K.class_mem_overRegion_iff i g v).1 (e ▸ (K.class_mem_overRegion_iff j g' w).2 hw)
    rw [e]
    exact isOpen_iUnion fun i => isOpen_iUnion fun g =>
      (hclass i g).isOpenMap _ (Leg.isOpen_region.preimage continuous_subtype_val)
  have hsmulC : ∀ g : G, IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (g • · : C → C) := fun g =>
    (({ Homeomorph.smul g with
        contMDiff_toFun := K.contMDiff_smul g
        contMDiff_invFun := K.contMDiff_smul g⁻¹ } : C ≃ₘ⟮𝓡 4, 𝓡 4⟯ C)).isLocalDiffeomorph
  have hσ : ∀ x ∈ K.overRegion, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ K.glueMap x := by
    intro x hx
    obtain ⟨i, g, v, rfl⟩ := hcover x
    have hv := (K.class_mem_overRegion_iff i g v).1 hx
    refine isLocalDiffeomorphAt_of_comp_right (ψ := K.glueMap) (j := fun v : (L i).Plane =>
      (⟨i, inducedClass (L i).char g v⟩ : Σ i, (L i).Space)) (hclass i g v) ?_
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp (𝓡 4) C
      (IsLocalDiffeomorphAt.comp (𝓡 4) C
        (isLocalDiffeomorph_subtype_val (L i).points v)
        (K.isLocalDiffeomorphAt_arm i v hv)) (hsmulC g _)) ?_
    filter_upwards [(Leg.isOpen_region.preimage continuous_subtype_val).mem_nhds hv] with w hw
    exact (K.glueMap_class i g w hw).symm
  have hinj : InjOn K.glueMap K.overRegion := by
    intro x hx y hy e
    obtain ⟨i, g, v, rfl⟩ := hcover x
    obtain ⟨j, g', w, rfl⟩ := hcover y
    have hv := (K.class_mem_overRegion_iff i g v).1 hx
    have hw := (K.class_mem_overRegion_iff j g' w).1 hy
    rw [K.glueMap_class i g v hv, K.glueMap_class j g' w hw] at e
    obtain ⟨rfl, h, h1, h2⟩ := K.exists_rot_of_smul_arm_eq (g'⁻¹ * g) i j v hv w hw
      (by rw [mul_smul, e, inv_smul_smul])
    refine congrArg (Sigma.mk i) (inducedClass_eq_iff.2 ⟨h⁻¹, ?_, ?_⟩)
    · rw [map_inv, inv_inv, h1, mul_inv_cancel_left]
    · rw [inv_smul_eq_iff]
      exact Subtype.ext h2.symm
  have : Nonempty (Σ i, (L i).Space) :=
    ⟨⟨0, inducedClass (L 0).char 1 ⟨Knot.CassonGordon.SquareSurface.pairEquiv (1, 0),
      Or.inl fun e => by simpa [Leg.fst] using congrArg Leg.fst e⟩⟩⟩
  obtain ⟨D, hDU, hDV, hDσ, hD⟩ := OpenGluing.exists_of_isLocalDiffeomorphAt (n := ∞)
    ⟨K.overRegion, hU⟩ K.glueMap hinj hσ
  have hmemU : ∀ {x}, x ∈ D.U ↔ x ∈ K.overRegion := fun {x} => by rw [hDU]; rfl
  have : IsManifold (𝓡 4) ∞ D.Space := OpenGluing.isManifold hD
  -- separation
  have : T2Space (Σ i, (L i).Space) := inferInstance
  have hT2 : T2Space D.Space := D.t2Space fun x y hx hy => by
    obtain ⟨i, g, v, rfl⟩ := hcover x
    set c := max 2 (‖Leg.snd (v : EuclideanSpace ℝ (Fin 4))‖ + 1)
    let S : Set (L i).Plane :=
      {u | ‖Leg.fst (u : EuclideanSpace ℝ (Fin 4))‖ < c ∧
        ‖Leg.snd (u : EuclideanSpace ℝ (Fin 4))‖ < c}
    have hS : IsOpen S :=
      (isOpen_lt (Leg.contDiff_fst.continuous.comp continuous_subtype_val).norm
        continuous_const).inter
        (isOpen_lt (Leg.contDiff_snd.continuous.comp continuous_subtype_val).norm
          continuous_const)
    refine ⟨⋃ a : G, (fun u : (L i).Plane =>
        (⟨i, inducedClass (L i).char a u⟩ : Σ i, (L i).Space)) '' S, _,
      isOpen_iUnion fun a => (hclass i a).isOpenMap _ hS, (K.isClosed_arm i c).isOpen_compl,
      mem_iUnion.2 ⟨g, v, ⟨?_, ?_⟩, rfl⟩, fun hy' => hy ?_, fun x' hx' hx'U hC => hC ?_⟩
    · refine lt_of_le_of_lt (not_lt.1 fun h => hx (hmemU.2 ((K.class_mem_overRegion_iff i g v).2 h)))
        ((show (1 : ℝ) < 2 by norm_num).trans_le (le_max_left _ _))
    · exact (lt_add_one _).trans_le (le_max_right _ _)
    · obtain ⟨a, w, ⟨hw, -⟩, rfl⟩ := by simpa only [mem_iUnion, mem_image] using hy'
      show _ ∈ (D.V : Set C)
      rw [hDV]
      exact ⟨⟨i, inducedClass (L i).char a ⟨w, (L i).mem_points_of_mem_region hw⟩⟩,
        (K.class_mem_overRegion_iff i a _).2 hw, K.glueMap_class i a _ hw⟩
    · obtain ⟨a, u, ⟨hu1, hu2⟩, rfl⟩ := by simpa only [mem_iUnion, mem_image] using hx'
      have hu := (K.class_mem_overRegion_iff i a u).1 (hmemU.1 hx'U)
      rw [hDσ, K.glueMap_class i a u hu]
      exact mem_iUnion.2 ⟨a, u, ⟨hu, hu1.le, hu2.le⟩, rfl⟩
  -- the action
  have : ContinuousConstSMul G (Σ i, (L i).Space) :=
    ⟨fun a => continuous_sigma fun i => continuous_sigmaMk.comp (continuous_const_smul a)⟩
  have hcls : ∀ (a g : G) i (v : (L i).Plane),
      a • (⟨i, inducedClass (L i).char g v⟩ : Σ i, (L i).Space) =
        ⟨i, inducedClass (L i).char (a * g) v⟩ := fun _ _ _ _ => rfl
  have heq : IsEquivariantGluing G D := by
    refine ⟨fun a x hx => ?_, fun a x hx => ?_⟩ <;> obtain ⟨i, g, v, rfl⟩ := hcover x <;>
      have hv := (K.class_mem_overRegion_iff i g v).1 (hmemU.1 hx)
    · rw [hcls]
      exact hmemU.2 ((K.class_mem_overRegion_iff i _ v).2 hv)
    · rw [hcls, hDσ, K.glueMap_class i _ v hv, K.glueMap_class i g v hv, mul_smul]
  let act : MulAction G D.Space := gluedAction heq
  have hdesc : ∀ (a : G), ∀ x ∈ D.U, D.inl (a • x) = D.inr (a • D.σ x) := fun a x hx =>
    D.inl_eq_inr_iff.2 ⟨heq.smul_mem a x hx, heq.σ_smul a x hx⟩
  have hsmB : ∀ a : G, ContMDiff (𝓡 4) (𝓡 4) ∞ (a • · : (Σ i, (L i).Space) → Σ i, (L i).Space) :=
    fun a x => by
    obtain ⟨i, g, v, rfl⟩ := hcover x
    refine ((hclass i g v).contMDiffAt_comp_iff).1 ?_
    exact ((hclass i (a * g) v).contMDiffAt).congr_of_eventuallyEq
      (Eventually.of_forall fun w => hcls a g i w)
  have hsm : ∀ a : G, ContMDiff (𝓡 4) (𝓡 4) ∞ (a • · : D.Space → D.Space) := fun a =>
    OpenGluing.contMDiff_desc hD (hdesc a) ((OpenGluing.contMDiff_inl hD).comp (hsmB a))
      ((OpenGluing.contMDiff_inr hD).comp (K.contMDiff_smul a))
  -- the orientation of the legs
  let ωP : ∀ i, Manifold.Orientation (𝓡 4) (L i).Plane := fun i =>
    (Manifold.Orientation.euclidean 4).restrictOpens (L i).points
  have hωrot : ∀ i h, (ωP i).Preserves (ωP i) (h • · : (L i).Plane → (L i).Plane) := fun i h v => by
    refine Orientation.PreservesAt.of_comp_left (g := Subtype.val)
      (Orientation.restrictOpens_preserves _ _ _) ?_
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      (((L i).contMDiff_smul h).mdifferentiableAt (by simp))
    exact ((L i).preserves_rot h _).comp
      (Orientation.restrictOpens_preserves _ _ v)
      (((L i).rot h).toContinuousLinearEquiv.contDiff.contMDiff.mdifferentiableAt (n := (∞ : ℕ∞ω))
        (by simp))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  have hq : ∀ i, IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞
      ((fun q => (⟨i, q⟩ : Σ i, (L i).Space)) ∘ inducedProj (L i).char (Y := (L i).Plane)) :=
    fun i q => IsLocalDiffeomorphAt.comp (𝓡 4) _
      (isLocalDiffeomorph_inducedProj (L i).contMDiff_smul q) (hmk i _)
  have hproj : ∀ i, ∀ p : Induced (L i).char (L i).Plane,
      Bijective (mfderiv (𝓡 4) (𝓡 4) (Induced.proj : Induced (L i).char (L i).Plane → _) p) :=
    fun i p => ((Sheets.isLocalDiffeomorph_proj (ι := G) (N := (L i).Plane) (I := 𝓡 4) (n := ∞))
      p).bijective_mfderiv (by simp)
  have hprojd : ∀ i, ContMDiff (𝓡 4) (𝓡 4) 1
      (Induced.proj : Induced (L i).char (L i).Plane → (L i).Plane) := fun i =>
    (Sheets.isLocalDiffeomorph_proj (ι := G) (N := (L i).Plane) (I := 𝓡 4) (n := ∞)).contMDiff.of_le
      (by simp)
  let ωI : ∀ i, Manifold.Orientation (𝓡 4) (Induced (L i).char (L i).Plane) := fun i =>
    (ωP i).comap _ (hprojd i) (hproj i)
  obtain ⟨oB, hoB⟩ : ∃ oB : Manifold.Orientation (𝓡 4) (Σ i, (L i).Space), ∀ i g,
      (ωP i).Preserves oB fun v : (L i).Plane => ⟨i, inducedClass (L i).char g v⟩ := by
    have hloc : ∀ i, ∀ p : Induced (L i).char (L i).Plane, (ωP i).PreservesAt (ωI i)
        (Induced.mk (L i).char (Induced.index p)) (Induced.proj p) := fun i p =>
      Orientation.PreservesAt.of_comp_left (g := Induced.proj)
        (Orientation.preserves_comap _ _ _ _ _) (Orientation.preservesAt_id _ _)
        ((hprojd i).mdifferentiableAt one_ne_zero)
        ((Sheets.contMDiff_mk (N := (L i).Plane) (I := 𝓡 4) (n := ∞) _).mdifferentiableAt (by simp))
    let qi : ∀ i, Induced (L i).char (L i).Plane → Σ i, (L i).Space := fun i p =>
      ⟨i, inducedProj (L i).char p⟩
    have hinv : ∀ i (p p' : Induced (L i).char (L i).Plane), qi i p = qi i p' →
        ∀ w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
          (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)))),
        CarriesOrientation (E := EuclideanSpace ℝ (Fin 4)) (E' := EuclideanSpace ℝ (Fin 4))
          ((ωI i).toFun p) w (mfderiv (𝓡 4) (𝓡 4) (qi i) p) →
        CarriesOrientation (E := EuclideanSpace ℝ (Fin 4)) (E' := EuclideanSpace ℝ (Fin 4))
          ((ωI i).toFun p') w (mfderiv (𝓡 4) (𝓡 4) (qi i) p') := by
      intro i p p' e w hw
      obtain ⟨h, rfl⟩ : ∃ h : Multiplicative (ZMod (L i).order), h • p = p' :=
        Quotient.eq''.1 (eq_of_heq (Sigma.mk.inj_iff.1 e).2).symm
      have hd : ContMDiff (𝓡 4) (𝓡 4) ∞ (h • · : Induced (L i).char (L i).Plane → _) :=
        contMDiff_smul_induced (L i).contMDiff_smul h
      refine Orientation.carriesOrientation_mfderiv_of_eventually_comp_eq (q := qi i)
        (φ := (h • ·)) (Eventually.of_forall fun z => congrArg (Sigma.mk i)
          (Quotient.eq''.2 ⟨h, rfl⟩)) (hd.mdifferentiableAt (by simp))
        ((hq i).contMDiff.mdifferentiableAt (by simp)) ?_ hw
      refine Orientation.PreservesAt.of_comp_left (g := Induced.proj)
        (Orientation.preserves_comap _ _ _ _ _) ?_
        ((hprojd i).mdifferentiableAt one_ne_zero) (hd.mdifferentiableAt (by simp))
      exact ((hωrot i h _).comp (Orientation.preserves_comap _ _ (hprojd i) (hproj i) p)
        (((L i).contMDiff_smul h).mdifferentiableAt (by simp))
        ((hprojd i).mdifferentiableAt one_ne_zero)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => rfl)
    have hex : ∀ q : Σ i, (L i).Space, ∃ w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)))),
        ∀ i (p : Induced (L i).char (L i).Plane), qi i p = q →
          CarriesOrientation (E := EuclideanSpace ℝ (Fin 4)) (E' := EuclideanSpace ℝ (Fin 4))
          ((ωI i).toFun p) w (mfderiv (𝓡 4) (𝓡 4) (qi i) p) := by
      rintro ⟨i, q⟩
      obtain ⟨p₀, rfl⟩ := Quotient.mk_surjective q
      refine ⟨_root_.Orientation.congr (LinearEquiv.ofBijective
        (mfderiv (𝓡 4) (𝓡 4) (qi i) p₀).toLinearMap ((hq i p₀).bijective_mfderiv (by simp)))
          ((ωI i).toFun p₀), fun j p e => ?_⟩
      obtain rfl := congrArg Sigma.fst e
      exact hinv _ p₀ p e.symm _ ⟨_, fun _ => rfl, rfl⟩
    choose τ hτ using hex
    let oB : Manifold.Orientation (𝓡 4) (Σ i, (L i).Space) :=
      { toFun := τ
        locally_const := fun q => by
          obtain ⟨i, q⟩ := q
          obtain ⟨p₀, rfl⟩ := Quotient.mk_surjective q
          exact Orientation.eventually_map_tangentCoordChange_of_congr (ωI i) (f := qi i)
            ((hq i).contMDiff.of_le (by simp) p₀)
            (fun U hU => (hq i).isOpenMap.image_mem_nhds hU) τ
            (Eventually.of_forall fun p => hτ _ i p rfl) }
    refine ⟨oB, fun i g v => ?_⟩
    exact Orientation.PreservesAt.comp (g := qi i) (f := Induced.mk (L i).char g)
      (o' := ωI i) (hτ _ i _ rfl) (hloc i (Induced.mk (L i).char g v))
      ((hq i).contMDiff.mdifferentiableAt (by simp))
      ((Sheets.contMDiff_mk (N := (L i).Plane) (I := 𝓡 4) (n := ∞) g).mdifferentiableAt (by simp))
  have hσo : ∀ x ∈ D.U, oB.PreservesAt K.orientation D.σ x := fun x hx => by
    obtain ⟨i, g, v, rfl⟩ := hcover x
    have hv := (K.class_mem_overRegion_iff i g v).1 (hmemU.1 hx)
    refine Orientation.PreservesAt.of_comp_right (j := fun v : (L i).Plane =>
      (⟨i, inducedClass (L i).char g v⟩ : Σ i, (L i).Space)) (hoB i g v) ?_
      ((hD.1 _ hx).mdifferentiableAt (by simp)) ((hclass i g v).contMDiffAt.mdifferentiableAt (by simp))
    refine (((K.preserves_smul g _).comp (f := K.arm i ∘ Subtype.val)
      ((K.preservesAt_arm i v hv).comp (Orientation.restrictOpens_preserves _ _ v) ?_ ?_)
      ((K.contMDiff_smul g).mdifferentiableAt (by simp)) ?_)).congr_of_eventuallyEq ?_
    · exact (K.isLocalDiffeomorphAt_arm i v hv).contMDiffAt.mdifferentiableAt (by simp)
    · exact (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
    · exact ((K.isLocalDiffeomorphAt_arm i v hv).contMDiffAt.comp v
        contMDiff_subtype_val.contMDiffAt).mdifferentiableAt (by simp)
    · filter_upwards [(Leg.isOpen_region.preimage continuous_subtype_val).mem_nhds hv] with w hw
      rw [hDσ]
      exact (K.glueMap_class i g w hw).symm
  have hD1 : D.IsSmooth (𝓡 4) 1 :=
    ⟨fun x hx => (hD.1 x hx).of_le (by simp), fun y hy => (hD.2 y hy).of_le (by simp)⟩
  obtain ⟨oW, hl, hr⟩ := OpenGluing.exists_orientation hD1 oB K.orientation hσo
  refine ⟨D.Space, inferInstance, hT2, inferInstance, inferInstance, act,
    ⟨fun a => continuous_gluedSMul heq a⟩, fun {_} {_} => ?_, ⟨
    { centre := D.inr
      leg := fun i q => D.inl ⟨i, q⟩
      isOpenEmbedding_centre := D.isOpenEmbedding_inr
      isOpenEmbedding_leg := fun i => D.isOpenEmbedding_inl.comp IsOpenEmbedding.sigmaMk
      isLocalDiffeomorph_centre := fun x => OpenGluing.isLocalDiffeomorphAt_inr hD x
      isLocalDiffeomorph_leg := fun i g v => IsLocalDiffeomorphAt.comp (𝓡 4) _ (hclass i g v)
        (OpenGluing.isLocalDiffeomorphAt_inl hD _)
      centre_smul := fun a x => (gluedSMul_inr heq a x).symm
      leg_smul := fun i a q => rfl
      exists_eq := fun p => by
        obtain ⟨⟨i, q⟩ | x, rfl⟩ := D.surjective_proj p
        exacts [Or.inr ⟨i, q, rfl⟩, Or.inl ⟨x, rfl⟩]
      disjoint_leg := fun i j hij => disjoint_left.2 fun _ ⟨q, hq⟩ ⟨q', hq'⟩ =>
        hij (congrArg Sigma.fst (D.inl_injective (hq.trans hq'.symm)))
      leg_eq_centre_iff := fun i g v x => by
        rw [D.inl_eq_inr_iff, hmemU, K.class_mem_overRegion_iff, hDσ]
        exact and_congr_right fun hv => by rw [K.glueMap_class i g v hv]
      contMDiff_smul := hsm
      free := fun a p hp => by
        by_contra ha
        refine gluedSMul_ne heq (g := a) (fun q e => ?_) (fun x e => ha (K.free a x e)) p hp
        obtain ⟨i, g, v, rfl⟩ := hcover q
        exact ha (eq_one_of_smul_inducedQuotient (eq_of_heq (Sigma.mk.inj_iff.1 e).2))
      orientation := oW
      preserves_smul := fun a => OpenGluing.preserves_desc hD1 hl hr (hdesc a)
        (((OpenGluing.contMDiff_inl hD).comp (hsmB a)).of_le (by simp))
        (((OpenGluing.contMDiff_inr hD).comp (K.contMDiff_smul a)).of_le (by simp))
        (fun x => ?_) (fun x => (hr _).comp (K.preserves_smul a x)
          ((OpenGluing.contMDiff_inr hD).mdifferentiableAt (by simp))
          ((K.contMDiff_smul a).mdifferentiableAt (by simp)))
      preserves_centre := hr
      preserves_leg := fun i g v => (hl _).comp (hoB i g v)
        ((OpenGluing.contMDiff_inl hD).mdifferentiableAt (by simp))
        ((hclass i g v).contMDiffAt.mdifferentiableAt (by simp)) }⟩⟩
  · have : ∀ i, SigmaCompactSpace (L i).Space := fun i => (L i).sigmaCompactSpace_space
    refine isSigmaCompact_univ_iff.1 ?_
    rw [← D.surjective_proj.range_eq]
    exact isSigmaCompact_range D.continuous_proj
  · obtain ⟨i, g, v, rfl⟩ := hcover x
    refine Orientation.PreservesAt.of_comp_right (j := fun v : (L i).Plane =>
      (⟨i, inducedClass (L i).char g v⟩ : Σ i, (L i).Space)) (hoB i g v) ?_
      (((OpenGluing.contMDiff_inl hD).comp (hsmB a)).mdifferentiableAt (by simp))
      ((hclass i g v).contMDiffAt.mdifferentiableAt (by simp))
    exact ((hl _).comp (hoB i (a * g) v)
      ((OpenGluing.contMDiff_inl hD).mdifferentiableAt (by simp))
      ((hclass i (a * g) v).contMDiffAt.mdifferentiableAt (by simp))).congr_of_eventuallyEq
        (Eventually.of_forall fun w => congrArg D.inl (hcls a g i w).symm)

end Centre

end CassonGordon

end
