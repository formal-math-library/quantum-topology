/-
The symmetric product of an open piece of a surface as an open piece of the symmetric product.
-/
import Canon.Lemmas.FloerApplications.Sutured.OpenSubsetReps
import Canon.Lemmas.FloerApplications.Transfer.Intertwines
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.Representatives
import Canon.Lemmas.FloerAnalysis.Stab.MapPoints
import Canon.Lemmas.HeegaardFloer.CurveFamily
import Canon.Lemmas.HeegaardFloer.ModuliTransport

/-!
# Open pieces of a surface

A diffeomorphism onto an open set that is defined everywhere is a diffeomorphism of manifolds; it
pulls tamed paths back to tamed paths when it is holomorphic, and carrying paths along a partial
diffeomorphism is continuous.  The tuples of points of an open piece of a surface form, in this
way, an open piece of the symmetric product, and curve families in the piece are curve families
of it, with the traces of their tori.

## Main definitions and results

* `FarFloer.Sutured.targetDiffeo`: the diffeomorphism onto the open set.
* `FarFloer.Sutured.isTamedPath_of_intertwines`: tamed paths are pulled back.
* `FarFloer.Sutured.continuousOn_pushPath`: carrying paths is continuous.
* `FarFloer.Sutured.piecePoints`: tuples of points of the piece.
* `FarFloer.Sutured.pieceCurves`, `FarFloer.Sutured.isCurveFamily_pieceCurves`: the families.
* `FarFloer.Sutured.image_torus_piecePoints`: their tori.
-/

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Sutured

open HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.Orientation
  SymmetricProductSpace HeegaardFloer.CurveFamily

section Opens

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E E' : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {M M' : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace M'] [ChartedSpace E' M']

/-- Differentiability to every order into an open subset is differentiability into the space. -/
theorem contMDiffWithinAt_opens_iff {n : WithTop ℕ∞} (U : Opens M') (f : M → U) (s : Set M)
    (x : M) : ContMDiffWithinAt 𝓘(𝕜, E) 𝓘(𝕜, E') n (Subtype.val ∘ f) s x ↔
      ContMDiffWithinAt 𝓘(𝕜, E) 𝓘(𝕜, E') n f s x :=
  ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..

end Opens

section Manifold

variable {d : ℕ} {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X']
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X']
  (Φ : OpenPartialHomeomorph X X') (hs : Φ.source = univ)
  (hd : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ Φ Φ.source)
  (hd' : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ Φ.symm Φ.target)

/-- A diffeomorphism onto an open set that is defined everywhere, onto that set. -/
def targetDiffeo :
    X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ (⟨Φ.target, Φ.open_target⟩ : Opens X') where
  toFun x := ⟨Φ x, Φ.map_source (hs ▸ mem_univ x)⟩
  invFun y := Φ.symm y
  left_inv x := Φ.left_inv (hs ▸ mem_univ x)
  right_inv y := Subtype.ext (Φ.right_inv y.2)
  contMDiff_toFun := fun x =>
    (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ x).1
      (hd.contMDiffAt (Φ.open_source.mem_nhds (hs ▸ mem_univ x))).contMDiffWithinAt
  contMDiff_invFun := hd'.comp_contMDiff contMDiff_subtype_val fun y => y.2

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- The derivative of the diffeomorphism onto the set. -/
theorem mfderiv_targetDiffeo (x : X) :
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (targetDiffeo Φ hs hd hd') x =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ x := by
  have h := mfderiv_comp x
    ((contMDiff_subtype_val (U := (⟨Φ.target, Φ.open_target⟩ : Opens X')) (n := ∞)
      (targetDiffeo Φ hs hd hd' x)).mdifferentiableAt (by simp))
    ((targetDiffeo Φ hs hd hd').contMDiff.mdifferentiable (by simp) x)
  rw [mfderiv_opens_val, show (Subtype.val ∘ targetDiffeo Φ hs hd hd') = Φ from rfl] at h
  exact h.symm

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- Intertwined paths stay so for the diffeomorphism onto the set. -/
theorem intertwines_targetDiffeo {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'} (h : Transfer.IntertwinesOn Φ J J') :
    Intertwines (targetDiffeo Φ hs hd hd') J (restrictPath _ J') := fun s p v => by
  rw [mfderiv_targetDiffeo]
  exact h s p (hs ▸ mem_univ p) v

/-- **Tamed paths are pulled back** by a holomorphic diffeomorphism onto an open set. -/
theorem isTamedPath_of_intertwines {Tα Tβ : Set X'} {Tα₀ Tβ₀ : Set X}
    (hc : MDifferentiableOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) Φ Φ.source)
    (hα : MapsTo Φ Tα₀ Tα) (hβ : MapsTo Φ Tβ₀ Tβ) {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'} (h : Transfer.IntertwinesOn Φ J J')
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hJ' : IsTamedPath Tα Tβ J')
    (hs : Φ.source = univ) (hd : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ Φ Φ.source)
    (hd' : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ Φ.symm Φ.target) :
    IsTamedPath Tα₀ Tβ₀ J := by
  refine ⟨hJ, fun x => ?_⟩
  have hx : x ∈ Φ.source := hs ▸ mem_univ x
  obtain ⟨β, hβf, hpos, hla, hlb⟩ := hJ'.2 (Φ x)
  have hΦ : Φ.MDifferentiable 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) :=
    ⟨hd.mdifferentiableOn (by simp), hd'.mdifferentiableOn (by simp)⟩
  let L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ x
  have hL : Function.Injective L := hΦ.mfderiv_injective hx
  have hI : ∀ v : Fin d → ℂ, L (Complex.I • v) = Complex.I • L v := fun v =>
    mfderiv_real_smul_I (hc.mdifferentiableAt (Φ.open_source.mem_nhds hx)) v
  have hne : ∀ {v : Fin d → ℂ}, v ≠ 0 → L v ≠ 0 := fun hv h0 =>
    hv (hL (h0.trans (map_zero L).symm))
  have htan : ∀ {T₀ : Set X} {T : Set X'}, MapsTo Φ T₀ T → ∀ v ∈ tangentVectors T₀ x,
      L v ∈ tangentVectors T (Φ x) := by
    rintro T₀ T hT v ⟨c, hcs, hcT, hc0, rfl⟩
    subst hc0
    have hΦs : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ Φ :=
      contMDiffOn_univ.1 (hs ▸ hd)
    refine ⟨Φ ∘ c, hΦs.comp hcs, range_subset_iff.2 fun t => hT (hcT (mem_range_self t)), rfl, ?_⟩
    exact DFunLike.congr_fun (mfderiv_comp 0 ((hΦs (c 0)).mdifferentiableAt (by simp))
      ((hcs 0).mdifferentiableAt (by simp))) (1 : ℝ)
  refine ⟨β.bilinearComp L L, ⟨fun v w => hβf.skew _ _, fun v w => ?_, fun v hv => ?_⟩,
    fun s hs' v hv => ?_, fun hxT v hv w hw => hla (hα hxT) _ (htan hα v hv) _ (htan hα w hw),
    fun hxT v hv w hw => hlb (hβ hxT) _ (htan hβ v hv) _ (htan hβ w hw)⟩
  · show β (L (Complex.I • v)) (L (Complex.I • w)) = β (L v) (L w)
    rw [hI, hI, hβf.map_smul_I]
  · show 0 < β (L v) (L (Complex.I • v))
    rw [hI]
    exact hβf.pos _ (hne hv)
  · show 0 < β (L v) (L (J s x v))
    refine lt_of_lt_of_eq (hpos s hs' _ (hne hv)) ?_
    exact congrArg (β (L v)) (h s x hx v).symm

/-- **Carrying paths along a partial diffeomorphism is continuous** on almost complex paths whose
images are the fixed one on an open set that covers with the image. -/
theorem continuousOn_pushPath {c : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'}
    {N : Set X'} (hN : IsOpen N) (hcov : ∀ y, y ∈ Φ.target ∨ y ∈ N)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    (h𝒥 : ∀ J ∈ 𝒥, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hfix : ∀ J ∈ 𝒥, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ N, Stab.pushPath Φ c J s y = c s y)
    (hd : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ Φ Φ.source)
    (hd' : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ Φ.symm Φ.target) :
    ContinuousOn (Stab.pushPath Φ c) 𝒥 := fun J hJ =>
  Stab.tendsto_pushPath (Φ := Φ) hd hd' hN hcov (eventually_nhdsWithin_of_forall h𝒥) (h𝒥 J hJ)
    (eventually_nhdsWithin_of_forall hfix) (hfix J hJ) nhdsWithin_le_nhds

end Manifold

section Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  (U : Opens S) [hU : Nonempty U] {d : ℕ}

/-- The tuples of points of the piece as tuples of points of the surface. -/
abbrev piecePoints (d : ℕ) :
    OpenPartialHomeomorph (SymmetricProductSpace U d) (SymmetricProductSpace S d) :=
  Stab.mapPoints d (U.openPartialHomeomorphSubtypeCoe hU)

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The map of tuples is defined everywhere. -/
theorem piecePoints_source : (piecePoints U d).source = univ :=
  eq_univ_of_forall fun _ _ _ => mem_univ _

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- Its image consists of the tuples of points in the piece. -/
theorem piecePoints_target :
    (piecePoints U d).target = {s | ∀ x ∈ points s, x ∈ U} := by
  ext s
  exact forall₂_congr fun x _ => by simp

omit [RiemannSurface S] [Nonempty S] in
/-- The inclusion of the piece and its inverse are holomorphic. -/
theorem contMDiffOn_pieceInclusion :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (U.openPartialHomeomorphSubtypeCoe hU)
        (U.openPartialHomeomorphSubtypeCoe hU).source ∧
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (U.openPartialHomeomorphSubtypeCoe hU).symm
        (U.openPartialHomeomorphSubtypeCoe hU).target := by
  set e := U.openPartialHomeomorphSubtypeCoe hU
  refine ⟨contMDiff_subtype_val.contMDiffOn, fun z hz => ?_⟩
  exact (contMDiffWithinAt_opens_iff U e.symm _ z).1
    ((contMDiffWithinAt_id (x := z)).congr (fun q hq => e.right_inv hq) (e.right_inv hz))

/-- The map of tuples is a diffeomorphism onto its image and is holomorphic. -/
theorem piecePoints_smooth :
    ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (piecePoints U d) (piecePoints U d).source ∧
      ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (piecePoints U d).symm
        (piecePoints U d).target ∧
      MDifferentiableOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (piecePoints U d)
        (piecePoints U d).source ∧
      MDifferentiableOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (piecePoints U d).symm
        (piecePoints U d).target := by
  obtain ⟨he, hes⟩ := contMDiffOn_pieceInclusion U
  exact ⟨Stab.contMDiffOn_mapPoints_real he hes, Stab.contMDiffOn_mapPoints_symm_real he hes,
    (Stab.contMDiffOn_mapPoints he hes).mdifferentiableOn (by simp),
    (Stab.contMDiffOn_mapPoints_symm he hes).mdifferentiableOn (by simp)⟩

variable {U} {c : Fin d → Circle → S} (hcU : ∀ k z, c k z ∈ U)

/-- Curves in the piece, as curves of it. -/
abbrev pieceCurves : Fin d → Circle → U := fun k z => ⟨c k z, hcU k z⟩

omit [RiemannSurface S] [Nonempty S] hU in
/-- The velocity in the piece is that in the surface. -/
theorem velocity_pieceCurves (k : Fin d) (t : Circle) :
    velocity (pieceCurves hcU k) t = velocity (c k) t := by
  simp [velocity, pieceCurves, Opens.chartAt_eq]

omit [RiemannSurface S] [Nonempty S] hU in
/-- **The families stay curve families.** -/
theorem isCurveFamily_pieceCurves (hc : IsCurveFamily c) : IsCurveFamily (pieceCurves hcU) where
  injective k _ _ h := hc.injective k (congrArg Subtype.val h)
  disjoint i j hij := disjoint_left.2 fun p ⟨s, hs⟩ ⟨t, ht⟩ =>
    disjoint_left.1 (hc.disjoint hij) ⟨s, congrArg Subtype.val hs⟩ ⟨t, congrArg Subtype.val ht⟩
  contMDiff k θ :=
    (contMDiffWithinAt_opens_iff U _ _ θ).1 (hc.contMDiff k θ)
  velocity_ne_zero k s := by
    rw [velocity_pieceCurves]
    exact hc.velocity_ne_zero k s

omit [RiemannSurface S] [Nonempty S] hU in
/-- Crossing families cross in the piece. -/
theorem crosses_pieceCurves {b : Fin d → Circle → S} (hbU : ∀ k z, b k z ∈ U)
    (h : Crosses c b) : Crosses (pieceCurves hcU) (pieceCurves hbU) := fun i j s t e => by
  rw [velocity_pieceCurves, velocity_pieceCurves]
  exact h i j s t (congrArg Subtype.val e)

omit [RiemannSurface S] [Nonempty S] hU in
/-- Smooth curves are smooth in the piece. -/
theorem contMDiff_pieceCurves (hc : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞
    fun θ : ℝ => c k (Circle.exp θ)) (k : Fin d) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => pieceCurves hcU k (Circle.exp θ) := fun θ =>
  (ContMDiffWithinAt.subtypeVal_comp_iff U _ _ θ).1 (hc k θ)

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The image of a tuple lies in the torus when the tuple does. -/
theorem mem_torus_piecePoints_iff (x : SymmetricProductSpace U d) :
    piecePoints U d x ∈ torus (range ∘ c) ↔ x ∈ torus (range ∘ pieceCurves hcU) := by
  constructor
  · rintro ⟨p, hp, he⟩
    choose z hz using hp
    refine ⟨fun k => pieceCurves hcU k (z k), fun k => mem_range_self _, ?_⟩
    obtain ⟨q, rfl⟩ := SymmetricProductSpace.mk_surjective x
    have he' : SymmetricProductSpace.mk p = SymmetricProductSpace.mk fun k => (q k : S) :=
      he.trans (map_mk _ q)
    obtain ⟨σ, hσ⟩ := (mk_eq_mk_iff _ _).1 he'
    exact (mk_eq_mk_iff _ _).2 ⟨σ, funext fun k => Subtype.ext
      ((congrFun hσ k).trans (hz _).symm)⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨fun k => (p k : S), fun k => ?_, (map_mk _ p).symm⟩
    obtain ⟨z, hz⟩ := hp k
    exact ⟨z, congrArg Subtype.val hz⟩

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- **The tori in the piece** are the traces of the tori. -/
theorem image_torus_piecePoints
    {W : Opens (SymmetricProductSpace S d)} (Δ : SymmetricProductSpace U d ≃ W)
    (hΔ : ∀ x, (Δ x : SymmetricProductSpace S d) = piecePoints U d x) :
    Δ '' torus (range ∘ pieceCurves hcU) = ((↑) : W → SymmetricProductSpace S d) ⁻¹'
      torus (range ∘ c) := by
  ext y
  obtain ⟨x, rfl⟩ := Δ.surjective y
  rw [Δ.injective.mem_set_image, mem_preimage, hΔ, mem_torus_piecePoints_iff hcU]

end Surface

end FarFloer.Sutured
