/-
The principal bundle of the oriented frames of a vector bundle.
-/
import Canon.Lemmas.LinearAlgebra.Orientation.Congr
import Canon.Lemmas.Topology.PrincipalBundle
import Canon.Lemmas.Topology.VectorBundleSum
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Oriented frames of a vector bundle

Let `w` be orientations of the fibres of a real vector bundle. The linear isomorphisms of a fixed
oriented vector space `F` with the fibres that respect the orientations form a space on which the
oriented automorphisms of `F` act. When the orientations `w` are given near every point by a
continuous frame, it is a principal bundle.

## Main definitions and results

* `HigherBord.OrientedFrame`: the oriented frames, as a space with an action.
* `HigherBord.HasOrientedFrames`: near every point there is a continuous oriented frame.
* `HigherBord.OrientedFrame.isPrincipalBundle_proj`: the principal bundle.
-/

open Bundle Module Set Topology

noncomputable section

namespace HigherBord

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An invertible operator as a linear isomorphism. -/
abbrev unitEquiv (g : (F →L[ℝ] F)ˣ) : F ≃ₗ[ℝ] F :=
  (ContinuousLinearEquiv.ofUnit g).toLinearEquiv

/-- The automorphisms of a normed space that carry an orientation to itself. -/
def orientedAutomorphisms (o₀ : Orientation ℝ F (Fin (finrank ℝ F))) : Subgroup (F →L[ℝ] F)ˣ where
  carrier := {g | Orientation.congr (unitEquiv g) o₀ = o₀}
  one_mem' := by
    have : unitEquiv (1 : (F →L[ℝ] F)ˣ) = LinearEquiv.refl ℝ F := rfl
    rw [mem_ofPred_eq, this, Orientation.congr_refl_apply]
  mul_mem' {g h} hg hh := by
    have : unitEquiv (g * h) = (unitEquiv h).trans (unitEquiv g) := rfl
    rw [mem_ofPred_eq, this, Orientation.congr_trans_apply, hh, hg]
  inv_mem' {g} hg := by
    have : unitEquiv g⁻¹ = (unitEquiv g).symm := rfl
    rw [mem_ofPred_eq, this, ← Orientation.congr_symm, Equiv.symm_apply_eq]
    exact hg.symm

/-- In positive dimension a linear isomorphism carries any orientation to any other. -/
theorem exists_congr_eq {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] (h : finrank ℝ V = finrank ℝ W)
    (h0 : finrank ℝ V ≠ 0) (v : Orientation ℝ V (Fin (finrank ℝ V)))
    (w : Orientation ℝ W (Fin (finrank ℝ W))) : ∃ K : V ≃ₗ[ℝ] W, Orientation.congr K v = w := by
  have : NeZero (finrank ℝ V) := ⟨h0⟩
  have : NeZero (finrank ℝ W) := ⟨h ▸ h0⟩
  let b := v.someBasis (Fintype.card_fin _)
  let c := w.someBasis (Fintype.card_fin _)
  refine ⟨b.equiv c (finCongr h), ?_⟩
  have hb : b.orientation = v := v.someBasis_orientation (Fintype.card_fin _)
  have hc : c.orientation = w := w.someBasis_orientation (Fintype.card_fin _)
  rw [← hb, ← hc, Orientation.congr_basis_orientation]
  congr 1
  ext i
  simp

variable {B : Type*} {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]

/-- An oriented frame: a linear isomorphism of `F` with a fibre that carries the orientation `o₀` to
the given one. -/
structure OrientedFrame (F' : Type*) (o₀ : Orientation ℝ F (Fin (finrank ℝ F)))
    (w : ∀ b, Orientation ℝ (V b) (Fin (finrank ℝ (V b)))) where
  /-- The point of the base. -/
  proj : B
  /-- The isomorphism. -/
  equiv : F ≃ₗ[ℝ] V proj
  congr_eq : Orientation.congr equiv o₀ = w proj

namespace OrientedFrame

variable {F' : Type*} {o₀ : Orientation ℝ F (Fin (finrank ℝ F))}
  {w : ∀ b, Orientation ℝ (V b) (Fin (finrank ℝ (V b)))}

/-- The automorphisms of `F` act on the frames. -/
instance : MulAction (orientedAutomorphisms o₀) (OrientedFrame F' o₀ w) where
  smul g T := ⟨T.proj, (unitEquiv g.1).symm.trans T.equiv, by
    rw [Orientation.congr_trans_apply, ← T.congr_eq]
    exact congrArg _ (g⁻¹).2⟩
  one_smul T := rfl
  mul_smul g h T := rfl

/-- Frames with the same values are equal. -/
theorem ext_totalSpace {S T : OrientedFrame F' o₀ w}
    (h : ∀ v, (⟨S.proj, S.equiv v⟩ : TotalSpace F' V) = ⟨T.proj, T.equiv v⟩) : S = T := by
  obtain ⟨b, S, hS⟩ := S
  obtain ⟨b', T, hT⟩ := T
  obtain rfl : b = b' := congrArg TotalSpace.proj (h 0)
  obtain rfl : S = T := LinearEquiv.ext fun v => TotalSpace.mk_inj.1 (h v)
  rfl

variable [TopologicalSpace (TotalSpace F' V)]

/-- Frames are close when their values are. -/
instance : TopologicalSpace (OrientedFrame F' o₀ w) :=
  .induced (fun T v => (⟨T.proj, T.equiv v⟩ : TotalSpace F' V)) inferInstance

/-- A map to the frames is continuous when its values are. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : Z → OrientedFrame F' o₀ w} :
    Continuous f ↔
      ∀ v, Continuous fun z => (⟨(f z).proj, (f z).equiv v⟩ : TotalSpace F' V) :=
  continuous_induced_rng.trans continuous_pi_iff

variable [∀ b, TopologicalSpace (V b)] [TopologicalSpace B] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [FiberBundle F' V]

omit [NormedSpace ℝ F'] in
/-- The point under a frame depends continuously on it. -/
theorem continuous_proj : Continuous (proj : OrientedFrame F' o₀ w → B) :=
  (FiberBundle.continuous_proj F' V).comp (continuous_iff.1 continuous_id 0)

end OrientedFrame

section HasOrientedFrames

variable [TopologicalSpace B] (F' : Type*) [TopologicalSpace (TotalSpace F' V)]

/-- The orientations `w` are those of continuous frames, near every point. -/
def HasOrientedFrames (o₀ : Orientation ℝ F (Fin (finrank ℝ F)))
    (w : ∀ b, Orientation ℝ (V b) (Fin (finrank ℝ (V b)))) : Prop :=
  ∀ b₀ : B, ∃ (U : Set B) (S : ∀ b, F ≃ₗ[ℝ] V b), IsOpen U ∧ b₀ ∈ U ∧
    (∀ b, Orientation.congr (S b) o₀ = w b) ∧
      ∀ v, ContinuousOn (fun b => (⟨b, S b v⟩ : TotalSpace F' V)) U

variable {F'} {o₀ : Orientation ℝ F (Fin (finrank ℝ F))}
  {w : ∀ b, Orientation ℝ (V b) (Fin (finrank ℝ (V b)))}

/-- Frames that have the right orientation only near the given point are enough. -/
theorem HasOrientedFrames.of_local
    (h : ∀ b₀ : B, ∃ (U : Set B) (S : ∀ b, F ≃ₗ[ℝ] V b), IsOpen U ∧ b₀ ∈ U ∧
      (∀ b ∈ U, Orientation.congr (S b) o₀ = w b) ∧
        ∀ v, ContinuousOn (fun b => (⟨b, S b v⟩ : TotalSpace F' V)) U) :
    HasOrientedFrames F' o₀ w := by
  classical
  choose U S hU hbU hSw hS using h
  refine fun b₀ => ⟨U b₀, fun b => if b ∈ U b₀ then S b₀ b else S b b, hU b₀, hbU b₀, fun b => ?_,
    fun v => (hS b₀ v).congr fun b hb => by simp only [if_pos hb]⟩
  dsimp only
  split_ifs with hb
  exacts [hSw b₀ b hb, hSw b b (hbU b)]

/-- The orientations `w` of the fibres vary continuously: near every point a continuous frame
carries one orientation of the model fibre to them. -/
def IsContinuousOrientation (F' : Type*) [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [TopologicalSpace (TotalSpace F' V)]
    (w : ∀ b, Orientation ℝ (V b) (Fin (finrank ℝ (V b)))) : Prop :=
  ∀ b₀ : B, ∃ (o : Orientation ℝ F' (Fin (finrank ℝ F'))) (U : Set B) (S : ∀ b, F' ≃ₗ[ℝ] V b),
    IsOpen U ∧ b₀ ∈ U ∧ (∀ b ∈ U, Orientation.congr (S b) o = w b) ∧
      ∀ v, ContinuousOn (fun b => (⟨b, S b v⟩ : TotalSpace F' V)) U

/-- In positive dimension the orientations are those of continuous frames for any given orientation
of the space of coordinates. -/
theorem IsContinuousOrientation.hasOrientedFrames {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] [FiniteDimensional ℝ F]
    [TopologicalSpace (TotalSpace F' V)] (h : IsContinuousOrientation F' w)
    (hF : finrank ℝ F = finrank ℝ F') (h0 : finrank ℝ F ≠ 0) : HasOrientedFrames F' o₀ w :=
  .of_local fun b₀ => by
    obtain ⟨o, U, S, hU, hb₀, hSw, hS⟩ := h b₀
    obtain ⟨K, hK⟩ := exists_congr_eq hF h0 o₀ o
    exact ⟨U, fun b => K.trans (S b), hU, hb₀, fun b hb => by
      rw [Orientation.congr_trans_apply, hK, hSw b hb], fun v => hS (K v)⟩

end HasOrientedFrames

section Coordinates

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace B]
  [TopologicalSpace (TotalSpace F' V)] [∀ b, TopologicalSpace (V b)] [FiberBundle F' V]
  [VectorBundle ℝ F' V] [FiniteDimensional ℝ F]

/-- **Coordinates in a continuous frame are continuous.** -/
theorem continuousOn_coordinates {U : Set B} (hU : IsOpen U) {S : ∀ b, F ≃ₗ[ℝ] V b}
    (hS : ∀ v, ContinuousOn (fun b => (⟨b, S b v⟩ : TotalSpace F' V)) U) :
    ContinuousOn (fun ξ : TotalSpace F' V => (S ξ.proj).symm ξ.2) {ξ | ξ.proj ∈ U} := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  intro ξ₀ hξ₀
  let e := trivializationAt F' V ξ₀.proj
  let W : Set B := U ∩ e.baseSet
  have hW : IsOpen W := hU.inter e.open_baseSet
  have hξW : ξ₀.proj ∈ W := ⟨hξ₀, FiberBundle.mem_baseSet_trivializationAt' _⟩
  let L₀ : F ≃ₗ[ℝ] F' := (S ξ₀.proj).trans (e.linearEquivAt ℝ ξ₀.proj hξW.2)
  have : FiniteDimensional ℝ F' := L₀.finiteDimensional
  let J : F' ≃L[ℝ] F := L₀.symm.toContinuousLinearEquiv
  let r : W → (F →L[ℝ] F)ˣ := fun b => ContinuousLinearEquiv.toUnit
    (((S b.1).trans ((e.linearEquivAt ℝ b.1 b.2.2).trans J.toLinearEquiv)).toContinuousLinearEquiv)
  have hr : Continuous r := by
    refine Units.isOpenEmbedding_val.isInducing.continuous_iff.2
      (continuous_clm_apply.2 fun v => ?_)
    have h1 : Continuous fun b : W => (e (⟨b.1, S b.1 v⟩ : TotalSpace F' V)).2 :=
      continuous_snd.comp (e.continuousOn.comp_continuous ((hS v).comp_continuous
        continuous_subtype_val fun b => b.2.1) fun b => e.mem_source.2 b.2.2)
    exact J.continuous.comp h1
  have hZ : IsOpen {ξ : TotalSpace F' V | ξ.proj ∈ W} :=
    hW.preimage (FiberBundle.continuous_proj F' V)
  let g : {ξ : TotalSpace F' V | ξ.proj ∈ W} → F := fun ξ =>
    ((r ⟨ξ.1.proj, ξ.2⟩)⁻¹ : (F →L[ℝ] F)ˣ).1 (J (e ξ.1).2)
  have hg : Continuous g := by
    have h1 : Continuous fun ξ : {ξ : TotalSpace F' V | ξ.proj ∈ W} => (⟨ξ.1.proj, ξ.2⟩ : W) :=
      ((FiberBundle.continuous_proj F' V).comp continuous_subtype_val).subtype_mk _
    have h2 : Continuous fun ξ : {ξ : TotalSpace F' V | ξ.proj ∈ W} => (e ξ.1).2 :=
      continuous_snd.comp (e.continuousOn.comp_continuous continuous_subtype_val
        fun ξ => e.mem_source.2 ξ.2.2)
    exact (Units.continuous_val.comp (hr.comp h1).inv).clm_apply (J.continuous.comp h2)
  have hgS : ∀ ξ, g ξ = (S ξ.1.proj).symm ξ.1.2 := fun ξ => by
    change (S ξ.1.proj).symm ((e.linearEquivAt ℝ ξ.1.proj ξ.2.2).symm (J.symm (J (e ξ.1).2))) = _
    rw [J.symm_apply_apply]
    exact congrArg _ ((e.linearEquivAt ℝ ξ.1.proj ξ.2.2).symm_apply_apply ξ.1.2)
  refine ContinuousAt.continuousWithinAt
    ((hZ.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨ξ₀, hξW⟩)).1 ?_)
  exact hg.continuousAt.congr (Filter.Eventually.of_forall hgS)

variable {o₀ : Orientation ℝ F (Fin (finrank ℝ F))}
  {w : ∀ b, Orientation ℝ (V b) (Fin (finrank ℝ (V b)))}

/-- The value of a frame at a vector depends continuously on both. -/
theorem OrientedFrame.continuous_eval :
    Continuous fun z : OrientedFrame F' o₀ w × F =>
      (⟨z.1.proj, z.1.equiv z.2⟩ : TotalSpace F' V) := by
  let c := finBasis ℝ F
  refine (continuous_totalSpace_sum_smul (F := F') (E := V) Finset.univ
    (f := fun z : OrientedFrame F' o₀ w × F => z.1.proj) (continuous_proj.comp continuous_fst)
    (c := fun i z => c.coord i z.2) (v := fun i z => z.1.equiv (c i))
    (fun i _ => (LinearMap.continuous_of_finiteDimensional _).comp continuous_snd)
    fun i _ => (continuous_iff.1 continuous_id (c i)).comp continuous_fst).congr fun z =>
      congrArg (TotalSpace.mk z.1.proj) ?_
  conv_rhs => rw [← c.sum_repr z.2, map_sum]
  simp

/-- The automorphisms act continuously on the frames. -/
instance OrientedFrame.instContinuousSMul :
    ContinuousSMul (orientedAutomorphisms o₀) (OrientedFrame F' o₀ w) where
  continuous_smul := continuous_iff.2 fun _ => continuous_eval.comp (continuous_snd.prodMk
    ((Units.continuous_val.comp (continuous_subtype_val.comp continuous_fst.inv)).clm_apply
      continuous_const))

/-- **A continuous family of frames keeps its orientation**: the parameters at which the frame has
the given orientation are an open and closed set. -/
theorem IsContinuousOrientation.isClopen_setOf_congr_eq (h : IsContinuousOrientation F' w)
    {Z : Type*} [TopologicalSpace Z] {x : Z → B} {T : ∀ z, F ≃ₗ[ℝ] V (x z)}
    (hT : ∀ v, Continuous fun z => (⟨x z, T z v⟩ : TotalSpace F' V))
    (o₀ : Orientation ℝ F (Fin (finrank ℝ F))) :
    IsClopen {z | Orientation.congr (T z) o₀ = w (x z)} := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hx : Continuous x := (FiberBundle.continuous_proj F' V).comp (hT 0)
  suffices key : ∀ z₀, ∀ᶠ z in 𝓝 z₀, Orientation.congr (T z) o₀ = w (x z) ↔
      Orientation.congr (T z₀) o₀ = w (x z₀) from
    ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z₀ hz₀ => (key z₀).mono fun z hz h1 =>
      hz₀ (hz.1 h1)), isOpen_iff_mem_nhds.2 fun z₀ hz₀ => (key z₀).mono fun z hz => hz.2 hz₀⟩
  intro z₀
  obtain ⟨o, U, S, hU, hxU, hSw, hS⟩ := h (x z₀)
  have : FiniteDimensional ℝ F' := ((T z₀).trans (S (x z₀)).symm).finiteDimensional
  let A : Z → F ≃ₗ[ℝ] F := fun z =>
    ((T z).trans (S (x z)).symm).trans ((T z₀).trans (S (x z₀)).symm).symm
  have hA : ContinuousAt (fun z => LinearMap.det (A z : F →ₗ[ℝ] F)) z₀ := by
    have h1 : ContinuousOn (fun z => ((A z).toContinuousLinearEquiv : F →L[ℝ] F))
        (x ⁻¹' U) := continuousOn_clm_apply.2 fun v =>
      (LinearMap.continuous_of_finiteDimensional
        (((T z₀).trans (S (x z₀)).symm).symm : F' →ₗ[ℝ] F)).comp_continuousOn
        ((continuousOn_coordinates hU hS).comp (hT v).continuousOn fun z hz => hz)
    exact (ContinuousLinearMap.continuous_det.comp_continuousOn h1).continuousAt
      ((hU.preimage hx).mem_nhds hxU)
  have hA0 : 0 < LinearMap.det (A z₀ : F →ₗ[ℝ] F) := by
    have : A z₀ = LinearEquiv.refl ℝ F := LinearEquiv.self_trans_symm _
    rw [this]
    simp
  filter_upwards [hA.eventually (lt_mem_nhds hA0), (hU.preimage hx).mem_nhds hxU] with z hz hzU
  rw [← Orientation.map_eq_iff_det_pos o₀ (A z) (Fintype.card_fin _), ← Orientation.congr_self,
    Orientation.congr_trans_apply, ← Orientation.congr_symm, Equiv.symm_apply_eq,
    Orientation.congr_trans_apply, Orientation.congr_trans_apply, ← Orientation.congr_symm,
    ← Orientation.congr_symm] at hz
  rw [← hSw _ hzU, ← hSw _ hxU, ← Equiv.symm_apply_eq, ← Equiv.symm_apply_eq, hz]

/-- Orientations are pulled back along a continuous map of vector bundles that is an isomorphism on
the fibres. -/
theorem IsContinuousOrientation.pullback [FiniteDimensional ℝ F'] {X F₂ : Type*} {E : X → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [TopologicalSpace X] [TopologicalSpace (TotalSpace F₂ E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F₂ E] [VectorBundle ℝ F₂ E] {u : ∀ x, Orientation ℝ (E x) (Fin (finrank ℝ (E x)))}
    (hu : IsContinuousOrientation F₂ u) {f : B → X} {L : ∀ b, V b ≃ₗ[ℝ] E (f b)}
    (hL : Continuous fun ξ : TotalSpace F' V =>
      (⟨f ξ.proj, L ξ.proj ξ.2⟩ : TotalSpace F₂ E)) :
    IsContinuousOrientation F' fun b => Orientation.congr (L b).symm (u (f b)) := fun b₀ => by
  classical
  let e := trivializationAt F' V b₀
  have hb₀ : b₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' b₀
  let S : ∀ b, F' ≃ₗ[ℝ] V b := fun b =>
    if hb : b ∈ e.baseSet then (e.linearEquivAt ℝ b hb).symm
    else ((trivializationAt F' V b).linearEquivAt ℝ b
      (FiberBundle.mem_baseSet_trivializationAt' b)).symm
  have hS : ∀ v, ContinuousOn (fun b => (⟨b, S b v⟩ : TotalSpace F' V)) e.baseSet := fun v =>
    (e.continuousOn_symm.comp (continuous_id.prodMk (continuous_const (y := v))).continuousOn
      fun b hb => ⟨hb, mem_univ _⟩).congr fun b hb => by
        simp only [S, dif_pos hb]
        rfl
  let o := Orientation.congr ((S b₀).trans (L b₀)).symm (u (f b₀))
  have h1 := hu.isClopen_setOf_congr_eq (x := fun z : e.baseSet => f z.1)
    (T := fun z => (S z.1).trans (L z.1)) (fun v => hL.comp ((hS v).comp_continuous
      continuous_subtype_val fun z => z.2)) o
  refine ⟨o, _, S, e.open_baseSet.isOpenMap_subtype_val _ h1.isOpen, ⟨⟨b₀, hb₀⟩, ?_, rfl⟩, ?_,
    fun v => (hS v).mono (by rintro _ ⟨z, -, rfl⟩; exact z.2)⟩
  · exact Orientation.congr_apply_symm_apply _ _
  · rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [← Orientation.congr_symm, Equiv.eq_symm_apply, ← Orientation.congr_trans_apply]
    exact hz

/-- The trivialisation of the bundle of oriented frames by a continuous frame. -/
def OrientedFrame.trivialization {U : Set B} (hU : IsOpen U) {S : ∀ b, F ≃ₗ[ℝ] V b}
    (hSw : ∀ b, Orientation.congr (S b) o₀ = w b)
    (hS : ∀ v, ContinuousOn (fun b => (⟨b, S b v⟩ : TotalSpace F' V)) U) :
    Trivialization (orientedAutomorphisms o₀) (proj : OrientedFrame F' o₀ w → B) where
  toFun T := (T.proj, ⟨ContinuousLinearEquiv.toUnit
    (T.equiv.trans (S T.proj).symm).toContinuousLinearEquiv, by
      change Orientation.congr (T.equiv.trans (S T.proj).symm) o₀ = o₀
      rw [Orientation.congr_trans_apply, T.congr_eq, ← hSw, ← Orientation.congr_trans_apply,
        LinearEquiv.self_trans_symm, Orientation.congr_refl_apply]⟩)
  invFun q := ⟨q.1, (unitEquiv q.2.1).trans (S q.1), by
    rw [Orientation.congr_trans_apply, ← hSw]
    exact congrArg _ q.2.2⟩
  source := {T | T.proj ∈ U}
  target := U ×ˢ univ
  map_source' T hT := ⟨hT, mem_univ _⟩
  map_target' q hq := hq.1
  left_inv' T hT := by
    obtain ⟨b, T, h⟩ := T
    congr 1
    ext v
    exact (S b).apply_symm_apply _
  right_inv' q hq := Prod.ext rfl (Subtype.ext (Units.ext (ContinuousLinearMap.ext fun v =>
    (S q.1).symm_apply_apply _)))
  open_source := hU.preimage continuous_proj
  open_target := hU.prod isOpen_univ
  continuousOn_toFun := by
    have : CompleteSpace F := FiniteDimensional.complete ℝ F
    refine continuous_proj.continuousOn.prodMk (IsInducing.subtypeVal.continuousOn_iff.2
      (Units.isOpenEmbedding_val.isInducing.continuousOn_iff.2 (continuousOn_clm_apply.2
        fun v => ?_)))
    exact (continuousOn_coordinates hU hS).comp
      (continuous_iff.1 continuous_id v).continuousOn fun T hT => hT
  continuousOn_invFun := by
    refine (IsInducing.mk rfl).continuousOn_iff.2 (continuousOn_pi.2 fun v => ?_)
    let s : U → OrientedFrame F' o₀ w := fun b => ⟨b.1, S b.1, hSw b.1⟩
    have hs : Continuous s := continuous_iff.2 fun v' =>
      (hS v').comp_continuous continuous_subtype_val fun b => b.2
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have h1 : Continuous fun q : ↥(U ×ˢ (univ : Set (orientedAutomorphisms o₀))) =>
        (s ⟨q.1.1, q.2.1⟩, (q.1.2.1 : (F →L[ℝ] F)ˣ).1 v) :=
      (hs.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).prodMk
        ((Units.continuous_val.comp (continuous_subtype_val.comp
          (continuous_snd.comp continuous_subtype_val))).clm_apply continuous_const)
    exact continuous_eval.comp h1
  baseSet := U
  open_baseSet := hU
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- **The oriented frames of a vector bundle form a principal bundle.** -/
theorem OrientedFrame.isPrincipalBundle_proj (h : HasOrientedFrames F' o₀ w) :
    IsPrincipalBundle (orientedAutomorphisms o₀) (proj : OrientedFrame F' o₀ w → B) := fun b₀ => by
  obtain ⟨U, S, hU, hb₀, hSw, hS⟩ := h b₀
  exact ⟨trivialization hU hSw hS, hb₀, fun T hT g => ⟨hT, rfl⟩⟩

end Coordinates

end HigherBord
