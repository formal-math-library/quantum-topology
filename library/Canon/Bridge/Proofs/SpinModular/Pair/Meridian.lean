import Canon.Bridge.Proofs.SpinModular.Pair.Bundle
import Canon.Bridge.Proofs.SpinModular.Pair.LoopReversal
import Canon.Bridge.Proofs.SpinModular.Pair.MeridianBundle
import Canon.Bridge.Proofs.SpinModular.Pair.Substitution
import Canon.Other.Proofs.Lemmas.Category.Modular.Encircling
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Compact
import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Blend
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Reverse
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.DiscBundleFraming
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Encircling.Diagram

/-!
# The Kirby colour on a meridian

In a modular category a meridian in the Kirby colour, framed along a strand of simple colour,
multiplies the value by the dimension of the category if the colour is the unit and kills it
otherwise.

## Main results

* `Canon.RibbonValue.kirbyLoop_rep`
* `Canon.RibbonValue.valueWithLoops_meridian`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Real
open scoped Manifold ContDiff

namespace Canon.RibbonValue

open Skein Skein.RibbonLevel
open Skein.Encircled (side side_mul_self lane linesPicture isDrawing_linesPicture)
open CylinderProfile (point)

universe w v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C] [HasScalarEnd_o k (𝟙_ C)]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Fintype (SimpleClass C)]

open scoped Classical in
omit [HasScalarEnd_o k (𝟙_ C)] in
/-- Round a simple object the loop in the Kirby colour is the dimension of the category if the
object is the unit and zero otherwise. -/
theorem kirbyLoop_rep [HasScalarEnd_o k (𝟙_ C)] (t : SimpleClass C) :
    kirbyLoop k t.rep =
      (if Nonempty (t.rep ≅ 𝟙_ C) then sphericalDim k C else 0) • 𝟙 t.rep := by
  split_ifs with h
  · obtain ⟨e⟩ := h
    rw [← cancel_mono e.hom, ← kirbyLoop_naturality e.hom, kirbyLoop_unit]
    simp
  · rw [zero_smul]
    exact kirbyLoop_rep_eq_zero t (not_nonempty_iff.1 h)

/-- The half turn of space round a horizontal axis is a local diffeomorphism. -/
theorem isLocalDiffeomorph_halfTurn : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (halfTurn.toFun 1) := by
  have hs : ∀ F : ℝ → E3 → E3, ContDiff ℝ ∞ (uncurry F) → ContMDiff (𝓡 3) (𝓡 3) ∞ (F 1) :=
    fun F hF => (hF.comp (contDiff_const.prodMk contDiff_id)).contMDiff
  exact (⟨⟨_, _, halfTurn.left_inv 1, halfTurn.right_inv 1⟩, hs _ halfTurn.smooth,
    hs _ halfTurn.smooth_inv⟩ : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3).isLocalDiffeomorph

/-- The half turn about a horizontal axis preserves the orientation of space. -/
theorem preservesOrientationAt_halfTurn (x : E3) :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3)
      (halfTurn.toFun 1) x := by
  have hd (v : E3) : differential (𝓡 3) (𝓡 3) (halfTurn.toFun 1) x v = !₂[v 0, -v 1, -v 2] := by
    rw [← fderiv_halfTurn x v, ← mfderiv_eq_fderiv]; rfl
  refine (preservesOrientation_self_iff_det_pos _ (euclideanOrientation 3)).2 ?_
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, hd]

open scoped Classical in
/-- A graph in whose cube the circles round one strand of colour `t` are drawn. -/
private theorem sum_mul_value_encircled (t : SimpleClass C) {T : ClosedGraph C}
    (h : T.1.IsDiscBundle 2 [(t.rep, true)])
    (hu : ∀ a, ∀ u ∈ T.1.domain a, T.1.curve a u ∈ bundleCylinder 2 →
      ∃ b : ℝ, |b| = 1 ∧ ((T.1.band a u).2 : E3) = b • EuclideanSpace.single 0 1)
    (G : SimpleClass C → ClosedGraph C)
    (hout : ∀ U, (RibbonPicture.ofGraph (G U).1).restrict modelBoxᶜ =
      (RibbonPicture.ofGraph T.bundleCharted.1).restrict modelBoxᶜ)
    (hin : ∀ U, IsDrawing ((RibbonPicture.ofGraph (G U).1).restrict closedBox)
      (SlicedTangle.encircling true [(t.rep, true)] U.rep))
    (hrows : ∀ U, ∀ a b : ℝ, -(4 / 3) ≤ a → b ≤ 4 / 3 → b ≤ -1 ∨ 1 ≤ a →
      IsStraightRow (RibbonPicture.ofGraph (G U).1) [(t.rep, true)]
        (lane [(t.rep, true)].length) a b) :
    ∑ U : SimpleClass C, qdim k U.rep * value k (G U) =
      (if Nonempty (t.rep ≅ 𝟙_ C) then sphericalDim k C else 0) * value k T := by
  set D : k := if Nonempty (t.rep ≅ 𝟙_ C) then sphericalDim k C else 0
  set s : List (TangleEnd C) := [(t.rep, true)]
  let dd : Option (SimpleClass C) → SlicedTangle C (CouponColour C) s s
    | none => SlicedTangle.id s
    | some U => SlicedTangle.encircling true s U.rep
  let GG : Option (SimpleClass C) → ClosedGraph C
    | none => T.bundleCharted
    | some U => G U
  let a : Option (SimpleClass C) → k
    | none => -D
    | some U => qdim k U.rep
  have hloop : kirbyLoop k (endsObject (_root_.id : C → C) s) =
      D • 𝟙 (endsObject (_root_.id : C → C) s) := by
    let e : endsObject (_root_.id : C → C) s ≅ t.rep := ρ_ t.rep
    rw [← cancel_mono e.hom, ← kirbyLoop_naturality e.hom, kirbyLoop_rep, Linear.comp_smul,
      Linear.smul_comp, Category.comp_id, Category.id_comp]
  have heval : ∑ U : SimpleClass C,
      a (some U) • (dd (some U)).eval _root_.id (fun _ _ f => f) =
        D • (SlicedTangle.id s : SlicedTangle C (CouponColour C) s s).eval _root_.id
          (fun _ _ f => f) := by
    rw [SlicedTangle.eval_id, ← hloop]
    simp only [a, dd, SlicedTangle.eval_encircling, overUnder]
    rfl
  have hC : (RibbonPicture.ofGraph T.bundleCharted.1).restrict closedBox = linesPicture s := by
    rw [ClosedEmbeddedRibbonGraph.ofGraph_bundleCharted]
    exact h.restrict_chartPicture hu
  have hrowC : ∀ a b : ℝ, -(4 / 3) ≤ a → b ≤ 4 / 3 →
      IsStraightRow (RibbonPicture.ofGraph T.bundleCharted.1) s (lane s.length) a b :=
    fun a b ha hb => by
      rw [ClosedEmbeddedRibbonGraph.ofGraph_bundleCharted]
      exact h.isStraightRow_chartPicture hu ha hb
  have hco : ∀ x, (RibbonPicture.ofGraph (GG x).1).restrict closedBoxᶜ =
      (RibbonPicture.ofGraph T.bundleCharted.1).restrict closedBoxᶜ := by
    rintro (_ | U)
    exacts [rfl, restrict_closedBox_compl_congr (hout U)]
  have key := sum_mul_value_eq_zero_of_substitution (k := k) GG a dd
    (fun x y => (hco x).trans (hco y).symm)
    (by rintro (_ | U); exacts [hC ▸ isDrawing_linesPicture s, hin U])
    (δ := 1 / 3) (by norm_num) (x := lane s.length) (x' := lane s.length)
    (by
      rw [show -(1 + 1 / 3 : ℝ) = -(4 / 3) by norm_num, show (1 + 1 / 3 : ℝ) = 4 / 3 by norm_num]
      rintro (_ | U)
      · exact ⟨hrowC _ _ le_rfl (by norm_num), hrowC _ _ (by norm_num) le_rfl⟩
      · exact ⟨hrows U _ _ le_rfl (by norm_num) (.inl le_rfl),
          hrows U _ _ (by norm_num) le_rfl (.inr le_rfl)⟩)
    (by
      rw [Fintype.sum_option, heval]
      show (-D) • _ + D • _ = 0
      rw [neg_smul]
      exact neg_add_cancel _)
  rw [Fintype.sum_option] at key
  simp only [GG, a] at key
  rw [← value_eq_of_isIsotopic (k := k) T.isIsotopic_bundleCharted] at key
  linear_combination key

open scoped Classical in
/-- The meridian that runs with positive linking round a strand run upwards. -/
private theorem valueWithLoops_meridian_upwards (R : ClosedGraph C) (a : R.1.Strand)
    (t : SimpleClass C) (hcol : R.1.strandColour a = t.rep)
    (K : SpatialFramedLink) (hK : K.numComponents = 1) {φ : E3 → E3}
    (hφ : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) (hinj : Injective φ)
    (ho : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) φ)
    (haxis : ∀ x, φ x ∈ R.1.image ↔ x 0 = 0 ∧ x 1 = 0)
    {s : ℝ → ℝ} (hs : StrictMono s) (hsc : Continuous s)
    (hsd : ∀ z, s z ∈ R.1.domain a) (hrun : ∀ z, φ !₂[0, 0, z] = R.1.curve a (s z))
    (hcurve : ∀ i t, K.curve i t = φ (point true (2 * π * t) 0)) {c : ℝ} (hc : c ≠ 0)
    (hfield : ∀ i t, K.framing i t =
      fderiv ℝ φ (point true (2 * π * t) 0) (c • EuclideanSpace.single 2 1))
    (hd : Disjoint K.toFramedLink.image R.1.image) :
    valueWithLoops k R K.toFramedLink (fun s : SimpleClass C => s.rep)
        (fun _ s => qdim k s.rep) =
      (if Nonempty (t.rep ≅ 𝟙_ C) then sphericalDim k C else 0) * value k R := by
  obtain ⟨R', K', hd', hK', hB, hfr, hcirc, hiso, hloops⟩ :=
    exists_meridian_bundle R a true K hK hφ hinj ho haxis hs hsc hsd hrun hcurve hc hfield hd
  obtain ⟨T, him, hcar, hB', hu, hunion⟩ := ClosedEmbeddedRibbonGraph.exists_unitFramed R' hB
  rw [hcol] at hB'
  have hdT : Disjoint K'.toFramedLink.image T.1.image := him ▸ hd'
  have key : ∀ U : SimpleClass C, ∃ S : ClosedGraph C,
      (withLoops R K.toFramedLink (fun _ => U.rep) hd).IsIsotopic S ∧
      (RibbonPicture.ofGraph S.1).restrict modelBoxᶜ =
        (RibbonPicture.ofGraph T.bundleCharted.1).restrict modelBoxᶜ ∧
      IsDrawing ((RibbonPicture.ofGraph S.1).restrict closedBox)
        (SlicedTangle.encircling true [(t.rep, true)] U.rep) ∧
      ∀ a b : ℝ, -(4 / 3) ≤ a → b ≤ 4 / 3 → b ≤ -1 ∨ 1 ≤ a →
        IsStraightRow (RibbonPicture.ofGraph S.1) [(t.rep, true)]
          (lane [(t.rep, true)].length) a b := fun U => by
    obtain ⟨S, hS, hout, hin, hrow⟩ := exists_encircled_drawing_of_framingNumber true T hB' hu K'
      hK' hfr hcirc U.rep hdT
    refine ⟨S, ?_, hout, hin, hrow⟩
    exact (hloops U.rep).trans _ _ _ ((hunion (K'.toFramedLink.toRibbonGraph fun _ => U.rep)
      (hd'.symm.mono_right (FramedLink.image_toRibbonGraph _ _).le)
      (hdT.symm.mono_right (FramedLink.image_toRibbonGraph _ _).le)).2.trans _ _ _ hS)
  choose S hS hout hin hrow using key
  have : Subsingleton (Fin K.numComponents) := by rw [hK]; infer_instance
  let i₀ : Fin K.numComponents := ⟨0, by omega⟩
  have hsum : valueWithLoops k R K.toFramedLink (fun s : SimpleClass C => s.rep)
      (fun _ s => qdim k s.rep) = ∑ U : SimpleClass C,
        qdim k U.rep * value k (withLoops R K.toFramedLink (fun _ => U.rep) hd) := by
    rw [valueWithLoops_of_disjoint hd]
    have : Unique (Fin K.toFramedLink.numComponents) :=
      { default := i₀, uniq := fun i => Subsingleton.elim (α := Fin K.numComponents) i i₀ }
    refine Fintype.sum_equiv (Equiv.funUnique _ _) _ _ fun f => ?_
    rw [Fintype.prod_unique]
    refine congrArg (fun c => _ * value k (withLoops R K.toFramedLink c hd)) ?_
    exact funext fun i => congrArg (fun j => (f j).rep) (Unique.eq_default i)
  rw [hsum, value_eq_of_isIsotopic (k := k)
    (hiso.trans _ _ _ (isIsotopic_of_isCarriedBy_motion .refl hcar)),
    ← sum_mul_value_encircled t hB' hu S hout hin hrow]
  exact Finset.sum_congr rfl fun U _ => by rw [value_eq_of_isIsotopic (k := k) (hS U)]

omit [IsModularCategory k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasScalarEnd_o k (𝟙_ C)] [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]
  [Fintype (SimpleClass C)] in
/-- The flat circles of the two directions are carried onto one another by running backwards. -/
private theorem point_neg (o : Bool) (t : ℝ) :
    point o (2 * π * -t) 0 = point (!o) (2 * π * t) 0 := by
  rw [show 2 * π * -t = -(2 * π * t) by ring]
  ext i
  fin_cases i <;> cases o <;> simp [point, side]

open scoped Classical in
/-- **The Kirby colour on a meridian.** Beside a graph of loops, a meridian framed along a strand of
simple colour, run either way and in the Kirby colour, gives the dimension of the category times
the value if the colour is the unit and zero otherwise. -/
theorem valueWithLoops_meridian (R : ClosedGraph C) (hE : R.1.numEdges = 0)
    (hP : R.1.numCoupons = 0) (a : R.1.Strand)
    (t : SimpleClass C) (hcol : R.1.strandColour a = t.rep) (o : Bool)
    (K : SpatialFramedLink) (hK : K.numComponents = 1) {φ : E3 → E3}
    (hφ : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) (hinj : Injective φ)
    (ho : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) φ)
    (haxis : ∀ x, φ x ∈ R.1.image ↔ x 0 = 0 ∧ x 1 = 0)
    {s : ℝ → ℝ} (hs : StrictMono s ∨ StrictAnti s) (hsc : Continuous s)
    (hsd : ∀ z, s z ∈ R.1.domain a) (hrun : ∀ z, φ !₂[0, 0, z] = R.1.curve a (s z))
    (hcurve : ∀ i t, K.curve i t = φ (point o (2 * π * t) 0)) {c : ℝ} (hc : c ≠ 0)
    (hfield : ∀ i t, K.framing i t =
      fderiv ℝ φ (point o (2 * π * t) 0) (c • EuclideanSpace.single 2 1))
    (hd : Disjoint K.toFramedLink.image R.1.image) :
    valueWithLoops k R K.toFramedLink (fun s : SimpleClass C => s.rep)
        (fun _ s => qdim k s.rep) =
      (if Nonempty (t.rep ≅ 𝟙_ C) then sphericalDim k C else 0) * value k R := by
  -- run the axis upwards
  wlog hmono : StrictMono s generalizing φ s o c
  · have hanti : StrictAnti s := hs.resolve_left hmono
    have hF : ∀ x, (halfTurn.toFun 1 x : E3) = !₂[x 0, -x 1, -x 2] := halfTurn_apply
    have hl : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (φ ∘ halfTurn.toFun 1) x := fun x =>
      (isLocalDiffeomorph_halfTurn x).comp (K := 𝓡 3) (P := E3) (hφ _)
    refine this (!o) (φ := φ ∘ halfTurn.toFun 1) hl (hinj.comp (halfTurn.injective_at 1))
      (ho.comp (fun x => preservesOrientationAt_halfTurn x)
        (fun x => (hφ x).mdifferentiableAt (by simp))
        (isLocalDiffeomorph_halfTurn.contMDiff.mdifferentiable (by simp)))
      (fun x => by rw [Function.comp_apply, hF, haxis]; simp)
      (s := fun z => s (-z)) (.inl fun x y h => hanti (neg_lt_neg h))
      (hsc.comp continuous_neg) (fun z => hsd _) (fun z => ?_) (fun i u => ?_)
      (c := -c) (neg_ne_zero.2 hc) (fun i u => ?_) (fun x y h => hanti (neg_lt_neg h))
    · rw [Function.comp_apply, hF, ← hrun (-z)]
      congr 1
      ext j; fin_cases j <;> simp
    · rw [Function.comp_apply, hF, hcurve]
      congr 1
      ext j; fin_cases j <;> cases o <;> simp [point, side]
    · have hq : halfTurn.toFun 1 (point (!o) (2 * π * u) 0) = point o (2 * π * u) 0 := by
        rw [hF]
        ext j; fin_cases j <;> cases o <;> simp [point, side]
      rw [fderiv_comp _ ((hφ _).mdifferentiableAt (by simp)).differentiableAt
        ((halfTurn.smooth_at 1).differentiable (by simp) _), hfield, hq]
      show _ = fderiv ℝ φ _ (fderiv ℝ (halfTurn.toFun 1) _ _)
      rw [fderiv_halfTurn]
      congr 1
      ext j; fin_cases j <;> simp
  -- run the circle with positive linking
  cases o
  · let K' := K.reverseComponents fun _ => true
    have hd' : Disjoint K'.toFramedLink.image R.1.image := by
      rw [K'.toFramedLink_image_eq]
      exact (K.toLink.image_reverseComponents_eq _).symm ▸ K.toFramedLink_image_eq ▸ hd
    rw [← valueWithLoops_reverse R hE hP K (fun _ => true) hd hd']
    refine valueWithLoops_meridian_upwards R a t hcol K' hK hφ hinj ho haxis hmono hsc hsd hrun
      (fun i u => ?_) hc (fun i u => ?_) hd'
    · change Fin K.numComponents at i
      show (if true then K.curve i (-u) else K.curve i u) = _
      rw [if_pos rfl, hcurve, point_neg]
      rfl
    · change Fin K.numComponents at i
      show (if true then K.framing i (-u) else K.framing i u) = _
      rw [if_pos rfl, hfield, point_neg]
      rfl
  · exact valueWithLoops_meridian_upwards R a t hcol K hK hφ hinj ho haxis hmono hsc hsd hrun hcurve
      hc hfield hd

end Canon.RibbonValue

end
