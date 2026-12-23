/-
The product of the forms of a collapsing subgraph in coordinates along the boundary.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Chart
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Lift
import Canon.Lemmas.FieldTheory.BVBFV.Faces.WedgeList

/-!
# Collapsing points in boundary coordinates

In the chart of `M` at a boundary point the configurations near a collapse are `p + t z_a`, with
`p` on the boundary hyperplane and relative positions `z_a`, the first one `(1, 0)`.  The product
of the forms of a subgraph, pulled back to `(t, p, z)`, extends continuously to `t = 0`.

## Main definitions

* `BVBFV.FaceGraph k' m P`: the forms and edges of a collapsing subgraph.
* `BVBFV.FaceGraph.modelForm`: its factors in the coordinates `(t, p, z)`.

## Main results

* `BVBFV.FaceGraph.actualForm_eq`: the factors at moving points are pull-backs of those factors.
* `BVBFV.FaceGraph.continuousOn_product`: the product is continuous up to `t = 0`.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k' m : ℕ}

/-- Pulling back forms is continuous in the form and the linear map together. -/
theorem continuousOn_compContinuousLinearMap {X E E' : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {q : ℕ}
    {s : Set X} {a : X → E [⋀^Fin q]→L[ℝ] ℝ} {A : X → E' →L[ℝ] E} (ha : ContinuousOn a s)
    (hA : ContinuousOn A s) : ContinuousOn (fun x => (a x).compContinuousLinearMap (A x)) s :=
  Manifold.contDiff_alternating_compContinuousLinearMap.continuous.comp_continuousOn (ha.prodMk hA)

/-- A point of a collapsing subgraph. -/
abbrev FacePoint (k' m : ℕ) : Type :=
  Fin (k' + 1) ⊕ Fin m

/-- The space of a base point with relative positions. -/
abbrev FaceSpace (n k' m : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n) × ConfigurationVector n k' m

/-- The relative position of a point. -/
def pointPosition : FacePoint k' m → ConfigurationVector n k' m → EuclideanSpace ℝ (Fin (n + 1))
  | Sum.inl v, z => boundaryRelative z v
  | Sum.inr b, z => horizontalLift n (z.2 b)

theorem contDiff_pointPosition (a : FacePoint k' m) {r : WithTop ℕ∞} :
    ContDiff ℝ r (pointPosition (n := n) a) := by
  rcases a with v | b
  · obtain rfl | ⟨v, rfl⟩ := v.eq_zero_or_eq_succ
    · rw [show pointPosition (Sum.inl (0 : Fin (k' + 1))) = fun _ : ConfigurationVector n k' m =>
        EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) from rfl]
      exact contDiff_const
    · rw [show pointPosition (Sum.inl v.succ) = fun z : ConfigurationVector n k' m => z.1 v from rfl]
      exact (contDiff_apply ℝ (EuclideanSpace ℝ (Fin (n + 1))) v).comp contDiff_fst
  · exact (horizontalLift n).contDiff.comp
      ((contDiff_apply ℝ (EuclideanSpace ℝ (Fin n)) b).comp contDiff_snd)

/-- A point in the coordinates of the collapse. -/
def masterPoint (a : FacePoint k' m) (x : ℝ × FaceSpace n k' m) : EuclideanSpace ℝ (Fin (n + 1)) :=
  horizontalLift n x.2.1 + x.1 • pointPosition a x.2.2

/-- The boundary coordinates of a boundary point of the collapse. -/
def boundaryPosition (b : Fin m) (x : ℝ × FaceSpace n k' m) : EuclideanSpace ℝ (Fin n) :=
  x.2.1 + x.1 • x.2.2.2 b

/-- A pair of points of the collapse in nearby coordinates. -/
def masterPair (a b : FacePoint k' m) (x : ℝ × FaceSpace n k' m) : NearbyPair n :=
  (x.2.1 + x.1 • horizontalPart (pointPosition a x.2.2), x.1,
    pointPosition a x.2.2 0 • EuclideanSpace.single 0 1, 1,
    pointPosition b x.2.2 - pointPosition a x.2.2)

theorem masterPoint_inr (b : Fin m) (x : ℝ × FaceSpace n k' m) :
    masterPoint (Sum.inr b) x = horizontalLift n (boundaryPosition b x) := by
  simp [masterPoint, boundaryPosition, pointPosition]

theorem contDiff_masterPoint (a : FacePoint k' m) {r : WithTop ℕ∞} :
    ContDiff ℝ r (masterPoint (n := n) a) :=
  ((horizontalLift n).contDiff.comp (contDiff_fst.comp contDiff_snd)).add
    (contDiff_fst.smul ((contDiff_pointPosition a).comp (contDiff_snd.comp contDiff_snd)))

theorem contDiff_boundaryPosition (b : Fin m) {r : WithTop ℕ∞} :
    ContDiff ℝ r (boundaryPosition (n := n) (k' := k') b) :=
  (contDiff_fst.comp contDiff_snd).add (contDiff_fst.smul
    ((contDiff_apply ℝ (EuclideanSpace ℝ (Fin n)) b).comp
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))

theorem contDiff_masterPair (a b : FacePoint k' m) {r : WithTop ℕ∞} :
    ContDiff ℝ r (masterPair (n := n) a b) := by
  have hp : ∀ c, ContDiff ℝ r fun x : ℝ × FaceSpace n k' m => pointPosition c x.2.2 := fun c =>
    (contDiff_pointPosition c).comp (contDiff_snd.comp contDiff_snd)
  exact ((contDiff_fst.comp contDiff_snd).add (contDiff_fst.smul
    ((horizontalProj n).contDiff.comp (hp a)))).prodMk (contDiff_fst.prodMk
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).contDiff.comp (hp a)).smul
        contDiff_const).prodMk (contDiff_const.prodMk ((hp b).sub (hp a)))))

theorem nearbyPairMap_masterPair (a b : FacePoint k' m) (x : ℝ × FaceSpace n k' m) :
    nearbyPairMap (masterPair a b x) = (masterPoint a x, masterPoint b x) := by
  have key : ∀ u : EuclideanSpace ℝ (Fin (n + 1)),
      horizontalLift n (horizontalPart u) + u 0 • EuclideanSpace.single 0 1 = u := fun u => by
    ext l; refine Fin.cases ?_ (fun i => ?_) l <;> simp [horizontalPart, Fin.succ_ne_zero]
  have hh : ∀ p : EuclideanSpace ℝ (Fin n),
      WithLp.toLp 2 (Fin.cons 0 fun i => p i) = horizontalLift n p := fun p => by
    ext l; refine Fin.cases ?_ (fun i => ?_) l <;> simp
  simp only [nearbyPairMap, masterPair, hh, map_add, map_smul, masterPoint, one_smul]
  refine Prod.ext ?_ ?_
  · conv_rhs => rw [← key (pointPosition a x.2.2)]
    module
  · conv_rhs => rw [show pointPosition b x.2.2 = horizontalLift n
      (horizontalPart (pointPosition a x.2.2)) + pointPosition a x.2.2 0 •
        EuclideanSpace.single 0 1 + (pointPosition b x.2.2 - pointPosition a x.2.2) by
      rw [key]; abel]
    module

variable (P : PolarisedManifold n) (y₀ : P.N)

/-- A form on the boundary in the coordinates near `y₀`. -/
def paramForm {q : ℕ} (α : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ)
    (p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ :=
  (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from α (boundaryParam P y₀ p))
    |>.compContinuousLinearMap
      (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) (boundaryParam P y₀) p)

theorem contDiffOn_paramForm {q : ℕ} {α : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ}
    (hα : Manifold.IsSmoothForm (𝓡 n) α) :
    ContDiffOn ℝ ∞ (paramForm P y₀ α) (boundaryCoordRange P y₀) := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  set e := extChartAt (𝓡 n) (boundaryParam P y₀ p)
  have hβ := contMDiffAt_boundaryParam (P := P) hp
  have hg : ContDiffAt ℝ ∞ (e ∘ boundaryParam P y₀) p :=
    contMDiffAt_iff_contDiffAt.1 (contMDiffAt_extChartAt.comp p hβ)
  have hs : ∀ᶠ p' in 𝓝 p, boundaryParam P y₀ p' ∈ e.source :=
    hβ.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds _)
  have heq : paramForm P y₀ α =ᶠ[𝓝 p] fun p' =>
      (Manifold.formInChartB (𝓡 n) (boundaryParam P y₀ p) α
        ((e ∘ boundaryParam P y₀) p')).compContinuousLinearMap
          (fderiv ℝ (e ∘ boundaryParam P y₀) p') := by
    filter_upwards [hs.eventually_nhds, (hg.of_le (m := 1) (by simp)).eventually (by simp)]
      with p' hp' hd
    exact comp_mfderiv_eq α (hd.differentiableAt one_ne_zero)
      (hp'.mono fun w hw => e.map_source hw)
      (hp'.mono fun w hw => (e.left_inv hw).symm)
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  have ht : e.target ∈ 𝓝 ((e ∘ boundaryParam P y₀) p) := extChartAt_target_mem_nhds _
  exact Manifold.contDiff_alternating_compContinuousLinearMap.contDiffAt.comp p
    ((((hα _).contDiffAt ht).comp p hg).prodMk (hg.fderiv_right (by simp)))

variable (k' m) in
/-- The forms at the points of a collapsing subgraph and the propagators on its edges. -/
structure FaceGraph where
  /-- The degrees of the forms at the bulk points. -/
  coeffDeg : Fin (k' + 1) → ℕ
  /-- The forms at the bulk points. -/
  coeff : ∀ v, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (coeffDeg v)]→L[ℝ] ℝ
  /-- They are smooth. -/
  smooth_coeff : ∀ v, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (coeff v)
  /-- The degrees of the forms at the boundary points. -/
  fieldDeg : Fin m → ℕ
  /-- The forms at the boundary points. -/
  field : ∀ b, (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin (fieldDeg b)]→L[ℝ] ℝ
  /-- They are smooth. -/
  smooth_field : ∀ b, Manifold.IsSmoothForm (𝓡 n) (field b)
  /-- The number of edges. -/
  edgeCount : ℕ
  /-- The two ends of an edge. -/
  ends : Fin edgeCount → FacePoint k' m × FacePoint k' m
  /-- No edge is a loop. -/
  edge_ne : ∀ e, (ends e).1 ≠ (ends e).2
  /-- One end of each edge is a bulk point. -/
  edge_bulk : ∀ e b b', ends e ≠ (Sum.inr b, Sum.inr b')
  /-- The degrees of the forms on the edges. -/
  edgeDeg : Fin edgeCount → ℕ
  /-- The forms on the edges: propagators or variations of them. -/
  eta : ∀ e, P.PairForm (edgeDeg e)
  /-- They are smooth on the two-point space. -/
  smooth_eta : ∀ e, IsSmoothOnTwoPoints P (eta e)

namespace FaceGraph

variable {P y₀} (Γ : FaceGraph k' m P)
  (F : ∀ e, NearbyPair n → NearbyPair n [⋀^Fin (Γ.edgeDeg e)]→L[ℝ] ℝ)

/-- The factors: one for each point and one for each edge. -/
abbrev Index : Type :=
  Fin (k' + 1) ⊕ Fin m ⊕ Fin Γ.edgeCount

/-- An extension of each form on an edge in nearby coordinates at `incl y₀`. -/
def IsExtension (y₀ : P.N) : Prop :=
  ∀ e, IsNearbyExtension P (P.incl y₀) (Γ.eta e) (F e)

/-- The factors in order. -/
def indexList : List Γ.Index :=
  ((List.finRange (k' + 1)).map Sum.inl ++ (List.finRange m).map fun b => Sum.inr (Sum.inl b)) ++
    (List.finRange Γ.edgeCount).map fun e => Sum.inr (Sum.inr e)

/-- The degree of a factor. -/
def degree : Γ.Index → ℕ
  | Sum.inl v => Γ.coeffDeg v
  | Sum.inr (Sum.inl b) => Γ.fieldDeg b
  | Sum.inr (Sum.inr e) => Γ.edgeDeg e

variable (y₀) in
/-- A factor in the coordinates of the collapse. -/
def modelForm : (j : Γ.Index) → ℝ × FaceSpace n k' m →
    (ℝ × FaceSpace n k' m) [⋀^Fin (Γ.degree j)]→L[ℝ] ℝ
  | Sum.inl v, x => (Manifold.formInChartB (𝓡∂ (n + 1)) (P.incl y₀) (Γ.coeff v)
      (masterPoint (Sum.inl v) x)).compContinuousLinearMap (fderiv ℝ (masterPoint (Sum.inl v)) x)
  | Sum.inr (Sum.inl b), x => (paramForm P y₀ (Γ.field b)
      (boundaryPosition b x)).compContinuousLinearMap (fderiv ℝ (boundaryPosition b) x)
  | Sum.inr (Sum.inr e), x => nearbyPull (F e) (masterPair (Γ.ends e).1 (Γ.ends e).2) x

variable (y₀) in
/-- The product of the factors in the coordinates of the collapse. -/
def product (d : ℕ) (x : ℝ × FaceSpace n k' m) : (ℝ × FaceSpace n k' m) [⋀^Fin d]→L[ℝ] ℝ :=
  wedgeForm d (Γ.indexList.map fun j => ⟨Γ.degree j, Γ.modelForm y₀ F j x⟩)

/-- Relative positions in the closed half space with the ends of edges apart. -/
def admissible : Set (ConfigurationVector n k' m) :=
  {z | (∀ a, 0 ≤ pointPosition a z 0) ∧
    ∀ e, pointPosition (Γ.ends e).1 z ≠ pointPosition (Γ.ends e).2 z}

variable (y₀) in
/-- The coordinates of collapses in the chart. -/
def region : Set (ℝ × FaceSpace n k' m) :=
  {x | 0 ≤ x.1 ∧ x.2.2 ∈ Γ.admissible ∧
    ∀ a, masterPoint a x ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).target}

theorem boundaryPosition_mem {x : ℝ × FaceSpace n k' m} (hx : x ∈ Γ.region y₀) (b : Fin m) :
    boundaryPosition b x ∈ boundaryCoordRange P y₀ := by
  rw [boundaryCoordRange, mem_preimage, ← masterPoint_inr]
  exact hx.2.2 _

theorem masterPair_mem {x : ℝ × FaceSpace n k' m} (hx : x ∈ Γ.region y₀) (e : Fin Γ.edgeCount) :
    masterPair (Γ.ends e).1 (Γ.ends e).2 x ∈ nearbyPairDomain P (P.incl y₀) := by
  have hm := nearbyPairMap_masterPair (Γ.ends e).1 (Γ.ends e).2 x
  refine ⟨hx.1, zero_le_one, sub_ne_zero.2 (hx.2.1.2 e).symm, ?_, ?_, Or.inr one_pos, ?_, ?_⟩
  · simpa [masterPair] using hx.2.1.1 (Γ.ends e).1
  · simpa [masterPair] using hx.2.1.1 (Γ.ends e).2
  · rw [hm]; exact hx.2.2 _
  · rw [hm]; exact hx.2.2 _

variable {F}

/-- **The product is continuous up to scale zero.** -/
theorem continuousOn_product (hF : Γ.IsExtension F y₀) (d : ℕ) :
    ContinuousOn (Γ.product y₀ F d) (Γ.region y₀) := by
  refine contDiffOn_zero.1 (contDiffOn_wedgeForm Γ.degree (fun j => Γ.modelForm y₀ F j)
    Γ.indexList fun j hj => contDiffOn_zero.2 ?_)
  rcases j with v | b | e
  · exact continuousOn_compContinuousLinearMap
      ((Γ.smooth_coeff v (P.incl y₀)).continuousOn.comp
        (contDiff_masterPoint (r := 1) (Sum.inl v)).continuous.continuousOn fun x hx => hx.2.2 _)
      ((contDiff_masterPoint (r := 1) (Sum.inl v)).continuous_fderiv one_ne_zero).continuousOn
  · exact continuousOn_compContinuousLinearMap
      ((contDiffOn_paramForm P y₀ (Γ.smooth_field b)).continuousOn.comp
        (contDiff_boundaryPosition (r := 1) b).continuous.continuousOn
        fun x hx => Γ.boundaryPosition_mem hx b)
      ((contDiff_boundaryPosition (r := 1) b).continuous_fderiv one_ne_zero).continuousOn
  · exact fun x hx => continuousWithinAt_nearbyPull (hF e) (contDiff_masterPair _ _).contDiffAt
      (fun x hx => Γ.masterPair_mem hx e) (Γ.masterPair_mem hx e)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (f : Fin (k' + 1) → W → P.M) (g : Fin m → W → P.N)

/-- A moving point of the subgraph. -/
def movingPoint : FacePoint k' m → W → P.M
  | Sum.inl v => f v
  | Sum.inr b => fun w => P.incl (g b w)

/-- A factor at moving points. -/
def actualForm : (j : Γ.Index) → W → W [⋀^Fin (Γ.degree j)]→L[ℝ] ℝ
  | Sum.inl v, w =>
      (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (Γ.coeffDeg v)]→L[ℝ] ℝ from Γ.coeff v (f v w))
        |>.compContinuousLinearMap (show W →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
          mfderiv 𝓘(ℝ, W) (𝓡∂ (n + 1)) (f v) w)
  | Sum.inr (Sum.inl b), w =>
      (show EuclideanSpace ℝ (Fin n) [⋀^Fin (Γ.fieldDeg b)]→L[ℝ] ℝ from Γ.field b (g b w))
        |>.compContinuousLinearMap (show W →L[ℝ] EuclideanSpace ℝ (Fin n) from
          mfderiv 𝓘(ℝ, W) (𝓡 n) (g b) w)
  | Sum.inr (Sum.inr e), w =>
      (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
          [⋀^Fin (Γ.edgeDeg e)]→L[ℝ] ℝ
        from Γ.eta e (movingPoint f g (Γ.ends e).1 w, movingPoint f g (Γ.ends e).2 w))
        |>.compContinuousLinearMap
          ((show W →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
              mfderiv 𝓘(ℝ, W) (𝓡∂ (n + 1)) (movingPoint f g (Γ.ends e).1) w).prod
            (show W →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
              mfderiv 𝓘(ℝ, W) (𝓡∂ (n + 1)) (movingPoint f g (Γ.ends e).2) w))

/-- **The factors at moving points are pull-backs of the factors in the coordinates of the
collapse.** -/
theorem actualForm_eq (hF : Γ.IsExtension F y₀) {Ξ : W → ℝ × FaceSpace n k' m}
    {w : W} (hΞ : DifferentiableAt ℝ Ξ w) (hw : Ξ w ∈ Γ.region y₀) (ht : 0 < (Ξ w).1)
    (hpt : ∀ a, ∀ᶠ w' in 𝓝 w,
      masterPoint a (Ξ w') ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).target ∧
      movingPoint f g a w' =
        (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).symm (masterPoint a (Ξ w')))
    (j : Γ.Index) :
    Γ.actualForm f g j w =
      (Γ.modelForm y₀ F j (Ξ w)).compContinuousLinearMap (fderiv ℝ Ξ w) := by
  have hd : ∀ a, DifferentiableAt ℝ (masterPoint a ∘ Ξ) w := fun a =>
    ((contDiff_masterPoint (r := 1) a).differentiable one_ne_zero _).comp w hΞ
  rcases j with v | b | e
  · refine (comp_mfderiv_eq (Γ.coeff v) (hd (Sum.inl v)) ((hpt (Sum.inl v)).mono fun _ h => h.1)
      ((hpt (Sum.inl v)).mono fun _ h => h.2)).trans ?_
    rw [fderiv_comp w ((contDiff_masterPoint (r := 1) _).differentiable one_ne_zero _) hΞ]
    rfl
  · have hb : g b =ᶠ[𝓝 w] boundaryParam P y₀ ∘ (boundaryPosition b ∘ Ξ) := by
      filter_upwards [hpt (Sum.inr b)] with w' h
      rw [masterPoint_inr] at h
      refine P.isBoundary.2.1.injective (h.2.trans (incl_boundaryParam h.1).symm)
    have h1 : DifferentiableAt ℝ (boundaryPosition b ∘ Ξ) w :=
      ((contDiff_boundaryPosition (r := 1) b).differentiable one_ne_zero _).comp w hΞ
    have h2 := ((contMDiffAt_boundaryParam (Γ.boundaryPosition_mem hw b)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp w h1.hasFDerivAt.hasMFDerivAt
    have h3 := (h2.congr_of_eventuallyEq hb).mfderiv
    simp only [actualForm, modelForm]
    rw [h3, fderiv_comp w ((contDiff_boundaryPosition (r := 1) _).differentiable one_ne_zero _) hΞ,
      show g b w = boundaryParam P y₀ (boundaryPosition b (Ξ w)) from hb.self_of_nhds]
    rfl
  · set a := (Γ.ends e).1
    set a' := (Γ.ends e).2
    refine (comp_prod_mfderiv_eq (Γ.eta e) (hd a) ((hpt a).mono fun _ h => h.1)
      ((hpt a).mono fun _ h => h.2) (hd a') ((hpt a').mono fun _ h => h.1)
      ((hpt a').mono fun _ h => h.2)).trans ?_
    have hC : DifferentiableAt ℝ (masterPair (n := n) a a') (Ξ w) :=
      (contDiff_masterPair (r := 1) _ _).differentiable one_ne_zero _
    have hm : nearbyPairMap ∘ (masterPair a a' ∘ Ξ) =
        fun w' => (masterPoint a (Ξ w'), masterPoint a' (Ξ w')) :=
      funext fun w' => nearbyPairMap_masterPair a a' (Ξ w')
    show _ = (nearbyPull (F e) (masterPair a a') (Ξ w)).compContinuousLinearMap (fderiv ℝ Ξ w)
    rw [← nearbyPull_comp _ _ hC hΞ, nearbyPull_eq_of_pos (hF e) (hC.comp w hΞ)
      (Γ.masterPair_mem hw e) ht one_pos, hm,
      show nearbyPairMap ((masterPair a a' ∘ Ξ) w) =
        ((masterPoint a ∘ Ξ) w, (masterPoint a' ∘ Ξ) w) from
          nearbyPairMap_masterPair a a' (Ξ w)]
    exact congrArg _ ((hd a).fderiv_prodMk (hd a')).symm

end FaceGraph

end BVBFV
