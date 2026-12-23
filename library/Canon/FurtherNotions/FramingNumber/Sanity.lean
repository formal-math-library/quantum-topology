import Canon.Lemmas.Bordism.P1.ExchangeFilling
import Canon.Lemmas.Bordism.P1.TwistDefect
import Canon.Lemmas.BordismPresentation.Signature.Unique
import Canon.Lemmas.ComparisonTheorems.FramingNumber.CollapsedBundleExists
import Canon.Lemmas.ComparisonTheorems.FramingNumber.CollarCurvature
import Canon.Lemmas.ComparisonTheorems.FramingNumber.FundamentalValue
import Canon.Lemmas.ComparisonTheorems.FramingNumber.PontryaginPeriods
import Canon.Lemmas.ComparisonTheorems.FramingNumber.RelativeClass
import Canon.Lemmas.Kirby.ProjectivePlaneSignature
import Canon.Lemmas.Manifold.Pontryagin.CollarCoframe
import Canon.Lemmas.Manifold.Pontryagin.EmptyFilling
import Canon.Lemmas.Manifold.Pontryagin.PlaneData
import Canon.Lemmas.Manifold.SignatureNeg
import Canon.Lemmas.RelativeCohomology.BundlePullback
import Canon.Manifold.Models.QuaternionFramingNumber
import Canon.FurtherNotions.FramingNumber
import Canon.FurtherNotions.FramingNumber.BoundaryParallelConnection

/-!
# Tests for the Hirzebruch defect of a framing

* A compact oriented four-manifold with smoothly framed boundary has exactly one relative first
  Pontryagin class and exactly one relative Pontryagin number
  (`existsUnique_isRelativePontryaginClass`, `existsUnique_isRelativePontryaginNumber`).
* The relative class restricts to the first Pontryagin class of the tangent bundle, and is this
  class if the boundary is empty (`isFirstPontryaginClass_forget`,
  `isRelativePontryaginClass_iff_of_isEmpty`).
* The number is the integral of the Pontryagin form of every connection for which the frame is
  parallel near the boundary (`integral_pontryaginForm`).
* Over the four-ball the quaternion framing of the three-sphere has relative Pontryagin number two
  and Hirzebruch defect two, and no others; so its relative class is not zero
  (`isRelativePontryaginNumber_fourBall`, `isHirzebruchDefect_fourBall`,
  `not_isRelativePontryaginClass_zero`).
* The complex projective plane bounds the manifold without points: the number is three, the
  signature one and the defect zero (`exists_projectivePlane`).
* The opposite orientation changes the signs (`isRelativePontryaginNumber_reverse`,
  `isHirzebruchDefect_reverse`).
* The defect is the Pontryagin number `Manifold.IsFramingNumber` of the framing, and the defect
  `BordismB.IsHirzebruchDefect` of its p₁-structure (`isFramingNumber_of_isHirzebruchDefect`,
  `isHirzebruchDefect_ofFraming`).
-/

noncomputable section

namespace ComparisonTheorems.FramingNumber

open AlgebraicTopology Manifold Bundle Module
open scoped ContDiff

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {W : BordismB.Bounding (𝓡 3) M o}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

namespace HirzebruchDefectSanity

/-- There is at most one relative class, whatever `τ` is. -/
theorem isRelativePontryaginClass_unique
    {c c' : relativeCohomology ℤ W.carrier ℤ (((𝓡∂ 1).prod (𝓡 3)).boundary W.carrier) 4}
    (h : IsRelativePontryaginClass W τ c) (h' : IsRelativePontryaginClass W τ c') : c = c' := by
  obtain ⟨X, e, he, rfl⟩ := h
  obtain ⟨Y, e', he', rfl⟩ := h'
  rw [relativeClass_unique he he']

/-- The tangent bundle of a four-manifold with smoothly framed boundary has exactly one relative
first Pontryagin class. -/
theorem existsUnique_isRelativePontryaginClass (hτ : IsFraming o τ)
    (hsmooth : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) Set.univ) (W : BordismB.Bounding (𝓡 3) M o) :
    ∃! c, IsRelativePontryaginClass W τ c := by
  obtain ⟨X⟩ := nonempty_collapsedTangentBundle W hτ hsmooth
  obtain ⟨e, he, -⟩ := existsUnique_relativeClass X
  exact ⟨_, ⟨X, e, he, rfl⟩, fun c hc => isRelativePontryaginClass_unique hc ⟨X, e, he, rfl⟩⟩

/-- The class of `W` relative to the boundary restricts to the first Pontryagin class of the tangent
bundle of `W`. -/
theorem isFirstPontryaginClass_forget [Nonempty W.carrier]
    {c : relativeCohomology ℤ W.carrier ℤ (((𝓡∂ 1).prod (𝓡 3)).boundary W.carrier) 4}
    (h : IsRelativePontryaginClass W τ c) :
    IsFirstPontryaginClass BoundingModel (TangentSpace boundingCorners : W.carrier → Type)
      (relativeCohomology.forget ℤ W.carrier ℤ _ 4 c) := by
  obtain ⟨X, e, he, rfl⟩ := h
  obtain ⟨p, hp, -⟩ := existsUnique_isFirstPontryaginClass (B := W.carrier) (F := BoundingModel)
    (E := (TangentSpace boundingCorners : W.carrier → Type))
  have h := (relativeCohomology.forget_map ℤ ℤ 4 (collapse W)
    (fun _ hx => KTheory.collapseIncl_of_mem hx) e).trans (hp.eq_map X.bundleMap (by simp) he).symm
  exact h ▸ hp

/-- **If the boundary is empty the relative class is the first Pontryagin class of the tangent
bundle.** -/
theorem isRelativePontryaginClass_iff_of_isEmpty [IsEmpty M] [Nonempty W.carrier]
    {c : relativeCohomology ℤ W.carrier ℤ (((𝓡∂ 1).prod (𝓡 3)).boundary W.carrier) 4} :
    IsRelativePontryaginClass W τ c ↔
      IsFirstPontryaginClass BoundingModel (TangentSpace boundingCorners : W.carrier → Type)
        (relativeCohomology.forget ℤ W.carrier ℤ _ 4 c) := by
  refine ⟨isFirstPontryaginClass_forget, fun h => ?_⟩
  obtain ⟨c', hc', -⟩ := existsUnique_isRelativePontryaginClass (o := o) (τ := τ)
    ⟨continuous_of_const fun q => isEmptyElim q.1, fun p => isEmptyElim p⟩
    ⟨fun {p} => isEmptyElim p, fun {p} => isEmptyElim p, fun _ p => isEmptyElim p⟩ W
  have hb : boundingCorners.boundary W.carrier = ∅ := by
    rw [W.boundary_eq]
    exact Set.image_eq_empty.2 (Set.eq_empty_of_forall_notMem fun p _ => isEmptyElim p.2)
  rwa [relativeCohomology.forget_injective_of_eq_empty ℤ ℤ hb 4
    (h.unique (isFirstPontryaginClass_forget hc'))]

/-- Every bounding manifold with a smooth framing has exactly one relative Pontryagin number. -/
theorem existsUnique_isRelativePontryaginNumber (hτ : IsFraming o τ)
    (hsmooth : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) Set.univ) (W : BordismB.Bounding (𝓡 3) M o) :
    ∃! n, IsRelativePontryaginNumber W τ n := by
  obtain ⟨c, hc, hcu⟩ := existsUnique_isRelativePontryaginClass hτ hsmooth W
  obtain ⟨z, hz⟩ : ∃ z : singularChain W.carrier 4, IsFundamentalCycle W.orientation z := by
    obtain ⟨z, hz⟩ := W.exists_isFundamentalCycle
    revert z
    rw [finrank_euclideanSpace_fin]
    exact fun z hz => ⟨z, hz⟩
  refine ⟨_, ⟨c, z, hz, hc, rfl⟩, ?_⟩
  rintro _ ⟨c', z', hz', hc', rfl⟩
  rw [hcu c' hc']
  exact evalChain_eq_of_isFundamentalCycle W hz' hz c

/-- The integral of the Pontryagin form of a connection for which the frame is parallel near the
boundary is the relative Pontryagin number. -/
theorem integral_pontryaginForm [T2Space M] [MeasurableSpace BoundingModel]
    [BorelSpace BoundingModel] (hτ : IsFraming o τ)
    (hsmooth : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) Set.univ)
    (D : BoundaryParallelConnection W hsmooth) {n : ℤ} (h : IsRelativePontryaginNumber W τ n) :
    integral boundingCorners W.orientation (Manifold.pontryaginForm D.toCovariantDerivative) =
      n := by
  obtain ⟨c, z, hz, ⟨X, e, he, rfl⟩, rfl⟩ := h
  obtain ⟨h1, h2⟩ := representsClass_pontryaginForm hτ hsmooth D.contMDiff D.isParallel X he
  obtain ⟨K, hK, hKi, hK0⟩ := exists_isCompact_pontryaginForm_eq_zero D.contMDiff hsmooth
    D.isParallel
  refine integral_eq_evalChain W h1 (fun x hx => ?_) h2 hz
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h =>
    Set.disjoint_left.1 (boundingCorners.disjoint_interior_boundary) (hKi h) hx] with y hy
  exact hK0 y hy

/-- **The quaternion framing of the three-sphere has relative Pontryagin number two over the
four-ball**, and no other. -/
theorem isRelativePontryaginNumber_fourBall {n : ℤ} :
    IsRelativePontryaginNumber BordismB.Bounding.fourBall quatFrame n ↔ n = 2 := by
  let _ : MeasurableSpace BoundingModel := borel BoundingModel
  have : BorelSpace BoundingModel := ⟨rfl⟩
  obtain ⟨m, hm, hu⟩ := existsUnique_isRelativePontryaginNumber isFraming_quatFrame
    isLocalFrameOn_quatFrame BordismB.Bounding.fourBall
  obtain ⟨cov, hcov, hpar⟩ := exists_connection_isParallelNearBoundary
    BordismB.Bounding.fourBall isLocalFrameOn_quatFrame
  have h := (integral_pontryaginForm isFraming_quatFrame isLocalFrameOn_quatFrame
    ⟨cov, hcov, hpar⟩ hm).symm.trans
    (integral_pontryaginForm_fourBall_quatFrame hcov hpar)
  obtain rfl : m = 2 := by exact_mod_cast h
  exact ⟨hu n, fun h => h ▸ hm⟩

/-- The quaternion framing has Hirzebruch defect two, as the signature of the four-ball is zero. -/
theorem isHirzebruchDefect_fourBall {h : ℤ} :
    IsHirzebruchDefect BordismB.Bounding.fourBall quatFrame h ↔ h = 2 := by
  constructor
  · rintro ⟨n, s, hn, hs, rfl⟩
    rw [isRelativePontryaginNumber_fourBall.1 hn,
      BordismB.Bounding.isSignature_unique _ hs BordismB.Bounding.isSignature_fourBall]
    rfl
  · rintro rfl
    exact ⟨2, 0, isRelativePontryaginNumber_fourBall.2 rfl, BordismB.Bounding.isSignature_fourBall,
      rfl⟩

/-- **The complex projective plane bounds the manifold without points**, with relative Pontryagin
number three and signature one, so that the defect is zero. -/
theorem exists_projectivePlane [IsEmpty M] [T2Space M] (o : Manifold.Orientation (𝓡 3) M)
    (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) :
    ∃ W : BordismB.Bounding (𝓡 3) M o, (∀ n, IsRelativePontryaginNumber W τ n ↔ n = 3) ∧
      (∀ s, IsSignature 1 W.orientation s ↔ s = 1) ∧ ∀ h, IsHirzebruchDefect W τ h ↔ h = 0 := by
  let _ : MeasurableSpace BoundingModel := borel BoundingModel
  have : BorelSpace BoundingModel := ⟨rfl⟩
  obtain ⟨W, cov, hs, hcov, hpar, hi⟩ := exists_bounding_of_isEmpty o τ
    { carrier := Kirby.ProjectivePlane, orientation := Kirby.ProjectivePlane.orientation }
    PlaneProjection.tangentData Kirby.ProjectivePlane.isSignature_orientation
  have hτ : IsFraming o τ := ⟨continuous_of_const fun q => isEmptyElim q.1, fun p => isEmptyElim p⟩
  have hsmooth : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) Set.univ :=
    ⟨fun {p} => isEmptyElim p, fun {p} => isEmptyElim p, fun _ p => isEmptyElim p⟩
  obtain ⟨m, hm, hu⟩ := existsUnique_isRelativePontryaginNumber hτ hsmooth W
  have h := (integral_pontryaginForm hτ hsmooth ⟨cov, hcov, hpar⟩ hm).symm.trans
    (hi.trans PlaneProjection.integral_tangentData_form)
  obtain rfl : m = 3 := by exact_mod_cast h
  refine ⟨W, fun n => ⟨hu n, fun h => h ▸ hm⟩,
    fun s => ⟨fun h => W.isSignature_unique h hs, fun h => h ▸ hs⟩, fun h => ⟨?_, ?_⟩⟩
  · rintro ⟨n, s, hn, hs', rfl⟩
    rw [hu n hn, W.isSignature_unique hs' hs]
    rfl
  · rintro rfl
    exact ⟨3, 1, hm, hs, rfl⟩

/-- The relative Pontryagin class of the four-ball and the quaternion framing is not zero. -/
theorem not_isRelativePontryaginClass_zero :
    ¬ IsRelativePontryaginClass BordismB.Bounding.fourBall quatFrame 0 := by
  intro h
  obtain ⟨n, ⟨c, z, hz, hc, rfl⟩, -⟩ := existsUnique_isRelativePontryaginNumber isFraming_quatFrame
    isLocalFrameOn_quatFrame BordismB.Bounding.fourBall
  have h0 := isRelativePontryaginNumber_fourBall.1 ⟨0, z, hz, h, map_zero _⟩
  norm_num at h0

/-- **The Hirzebruch defect is the Pontryagin number of the framing**, whatever the manifold with
which it is computed. -/
theorem isFramingNumber_of_isHirzebruchDefect [T2Space M] (hτ : IsFraming o τ)
    (hsmooth : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) Set.univ) {h : ℤ}
    (hh : IsHirzebruchDefect W τ h) : IsFramingNumber o τ h := by
  let _ : MeasurableSpace BoundingModel := borel BoundingModel
  have : BorelSpace BoundingModel := ⟨rfl⟩
  obtain ⟨n, s, hn, hs, rfl⟩ := hh
  obtain ⟨cov, hcov, hpar⟩ := exists_connection_isParallelNearBoundary W hsmooth
  refine ⟨hτ, hsmooth, W, s, cov, hs, hcov, hpar, ?_⟩
  rw [integral_pontryaginForm hτ hsmooth ⟨cov, hcov, hpar⟩ hn]
  push_cast
  rfl

/-- The defect of a framing is the defect of its p₁-structure. -/
theorem isHirzebruchDefect_ofFraming [T2Space M] (hτ : IsFraming o τ)
    (hsmooth : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) Set.univ) {h : ℤ}
    (hh : IsHirzebruchDefect W τ h) : BordismB.IsHirzebruchDefect (P1Lift.ofFraming hτ) h :=
  have : CompactSpace M := W.compactSpace_boundary
  BordismB.isHirzebruchDefect_ofFraming (isFramingNumber_of_isHirzebruchDefect hτ hsmooth hh)

/-- The opposite orientation of a vector bundle. -/
def oppositeOrientation {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [Nontrivial F]
    {E : B → Type} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    (u : VectorBundleOrientation F E) : VectorBundleOrientation F E where
  orientation b := -u.orientation b
  exists_trivialization b := by
    obtain ⟨e, he, hb, β, hβ⟩ := u.exists_trivialization b
    refine ⟨e, he, hb, β.unitsSMul (Function.update 1 ⟨0, finrank_pos⟩ (-1)), fun b' hb' => ?_⟩
    rw [Basis.orientation_neg_single, ← hβ b' hb']
    exact _root_.Orientation.map_neg _ _

/-- If the framing is replaced by its negative, the frame on the boundary keeps its first vector,
and the other three change their signs. -/
theorem boundaryFrame_neg (p : M) (i : Fin 4) :
    boundaryFrame W (fun q => (LinearEquiv.neg ℝ).trans (τ q)) p i =
      (if i = 0 then (1 : ℝ) else -1) • boundaryFrame W τ p i := by
  have h : collarFrame (fun q => (LinearEquiv.neg ℝ).trans (τ q)) (halfLineMk 0, p) i =
      (if i = 0 then (1 : ℝ) else -1) • collarFrame τ (halfLineMk 0, p) i := by
    induction i using Fin.cases with
    | zero => simp [collarFrame]
    | succ i =>
      rw [if_neg (Fin.succ_ne_zero i), neg_one_smul]
      exact Prod.ext neg_zero.symm (map_neg (τ p) _)
  exact (congrArg (mfderiv ((𝓡∂ 1).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3)) W.collar (halfLineMk 0, p))
    h).trans (map_smul _ _ _)

/-- The collapsed tangent bundle of the reversed manifold. -/
def reverse (X : CollapsedTangentBundle W τ) :
    CollapsedTangentBundle W.reverse (fun q => (LinearEquiv.neg ℝ).trans (τ q)) where
  toVectorBundleOfRank := X.toVectorBundleOfRank
  orientation := oppositeOrientation X.orientation
  fiberEquiv := X.fiberEquiv
  continuous_fiberEquiv := X.continuous_fiberEquiv
  fiberEquiv_boundaryFrame := by
    suffices ∀ (p q : M) (i : Fin 4), TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) _ (X.fiberEquiv _
        (boundaryFrame W (fun q => (LinearEquiv.neg ℝ).trans (τ q)) p i)) =
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) _ (X.fiberEquiv _
        (boundaryFrame W (fun q => (LinearEquiv.neg ℝ).trans (τ q)) q i)) from this
    intro p q i
    rw [boundaryFrame_neg, boundaryFrame_neg, map_smul, map_smul]
    exact congrArg (fun v : TotalSpace (EuclideanSpace ℝ (Fin 4)) X.E =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) v.proj ((if i = 0 then (1 : ℝ) else -1) • v.2))
      (X.fiberEquiv_boundaryFrame p q i)
  map_orientation := by
    suffices ∀ x : W.carrier, _root_.Orientation.reindex ℝ _ (finCongr (by simp))
        (_root_.Orientation.map (Fin (finrank ℝ Manifold.BoundingModel)) (X.fiberEquiv x)
          (-W.orientation.toFun x)) = -X.orientation.orientation (collapse W x) from this
    intro x
    rw [_root_.Orientation.map_neg, _root_.Orientation.reindex_neg, X.map_orientation]

/-- **The opposite manifold.** -/
theorem isRelativePontryaginNumber_reverse {n : ℤ} (h : IsRelativePontryaginNumber W τ n) :
    IsRelativePontryaginNumber W.reverse (fun q => (LinearEquiv.neg ℝ).trans (τ q)) (-n) := by
  obtain ⟨c, z, hz, ⟨X, e, he, hc⟩, rfl⟩ := h
  refine ⟨c, -z, hz.neg, ⟨reverse X, e, he, hc⟩, ?_⟩
  clear hc
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact (relativeCohomology.evalChain_mk ..).trans ((map_neg _ _).trans
    (congrArg Neg.neg (relativeCohomology.evalChain_mk ..).symm))

/-- **The Hirzebruch defect changes sign with the orientation.** -/
theorem isHirzebruchDefect_reverse {h : ℤ} (hh : IsHirzebruchDefect W τ h) :
    IsHirzebruchDefect W.reverse (fun q => (LinearEquiv.neg ℝ).trans (τ q)) (-h) := by
  obtain ⟨n, s, hn, hs, rfl⟩ := hh
  exact ⟨-n, -s, isRelativePontryaginNumber_reverse hn, hs.neg_orientation, by ring⟩

end HirzebruchDefectSanity

end ComparisonTheorems.FramingNumber

end
