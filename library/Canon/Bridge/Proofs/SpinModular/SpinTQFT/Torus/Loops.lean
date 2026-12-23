/-
Straight loops of the three torus with constant framings.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Torus.Fermion
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Torus.Homology
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.CurveAvoidance
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.SliceLink

/-!
# Straight loops of the three torus

In a closed oriented manifold parametrised by three circles, the loops that run once along the
third circle and once or not at all along each of the other two, framed along the first, are
images of one loop by the shears of the three torus, so the fermion on each has the value of the
empty link divided by `r - 1`.  Countably many smooth curves are avoided by a translate of each.

## Main definitions

* `Canon.ThreeTorus.shear`: the shears.
* `Canon.ThreeTorus.straightBand`: the framed straight loops.

## Main results

* `Canon.ThreeTorus.exists_straightLink`
* `Canon.ThreeTorus.exists_translation`
* `Canon.ThreeTorus.sub_one_mul_apply_straightLink`
-/

noncomputable section

open Set Function Real Polynomial Module Canon.Skein.Torus
open scoped Manifold ContDiff

namespace Canon.ThreeTorus

open SectorTrace (Coords productModel cover)

/-- A circle taken or left. -/
def pick (a : Bool) (z : Circle) : Circle := if a then z else 1

theorem contMDiff_pick (a : Bool) : ContMDiff (𝓡 1) (𝓡 1) ∞ (pick a) := by
  cases a
  · exact contMDiff_const
  · exact contMDiff_id

/-- An angle taken or left. -/
def pickCLM (a : Bool) : ℝ →L[ℝ] ℝ := if a then ContinuousLinearMap.id ℝ ℝ else 0

theorem pick_exp (a : Bool) (t : ℝ) : pick a (Circle.exp t) = Circle.exp (pickCLM a t) := by
  cases a <;> simp [pick, pickCLM]

/-- The shear that takes the first axis to the straight loop through `p` with the turns `a`, `b`
and one, and the third axis to the first. -/
def shear (a b : Bool) (p : Circle × Circle) :
    (Torus × Circle) ≃ₘ⟮productModel, productModel⟯ (Torus × Circle) where
  toFun x := ((p.1 * pick a x.1.1 * x.2, p.2 * pick b x.1.1 * x.1.2), x.1.1)
  invFun y := ((y.2, (p.2 * pick b y.2)⁻¹ * y.1.2), (p.1 * pick a y.2)⁻¹ * y.1.1)
  left_inv x := by simp [mul_assoc, mul_comm, mul_left_comm]
  right_inv y := by simp [mul_assoc, mul_comm, mul_left_comm]
  contMDiff_toFun :=
    have h1 := contMDiff_fst.comp (contMDiff_fst (I := (𝓡 1).prod (𝓡 1)) (M := Torus) (J := 𝓡 1)
      (N := Circle) (n := ∞))
    ((((contMDiff_const.mul ((contMDiff_pick a).comp h1))).mul contMDiff_snd).prodMk
      ((contMDiff_const.mul ((contMDiff_pick b).comp h1)).mul
        (contMDiff_snd.comp contMDiff_fst))).prodMk h1
  contMDiff_invFun :=
    ((contMDiff_snd.prodMk ((contMDiff_const.mul ((contMDiff_pick b).comp contMDiff_snd)).inv.mul
      (contMDiff_snd.comp contMDiff_fst)))).prodMk
        ((contMDiff_const.mul ((contMDiff_pick a).comp contMDiff_snd)).inv.mul
          (contMDiff_fst.comp contMDiff_fst))

/-- The linear part of a shear. -/
def shearCLM (a b : Bool) : Coords →L[ℝ] Coords :=
  let x₁ : Coords →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let x₂ : Coords →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  ((((pickCLM a).comp x₁ + ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)).prod
    ((pickCLM b).comp x₁ + x₂)).prod x₁

variable {M : ClosedOrientedManifold 3}
  (e : (Torus × Circle) ≃ₘ⟮productModel, 𝓡 3⟯ M.carrier)

/-- The framed points of a sheared parametrisation in the coordinates of the parametrisation. -/
theorem framedPoint_shear (a b : Bool) {p : Circle × Circle} {q₀ : ℝ × ℝ}
    (hp : p = (Circle.exp q₀.1, Circle.exp q₀.2)) (q ξ : Coords) :
    SectorTrace.framedPoint (𝓡 3) ((shear a b p).trans e) q ξ =
      SectorTrace.framedPoint (𝓡 3) e ((q₀, 0) + shearCLM a b q) (shearCLM a b ξ) := by
  have hc : (shear a b p).trans e ∘ cover =
      ((e : Torus × Circle → M.carrier) ∘ cover) ∘ fun q : Coords => (q₀, 0) + shearCLM a b q :=
    funext fun q => by
      refine congrArg e ?_
      show ((p.1 * pick a (1 * Circle.exp q.1.1) * Circle.exp q.2,
        p.2 * pick b (1 * Circle.exp q.1.1) * (1 * Circle.exp q.1.2)), 1 * Circle.exp q.1.1) = _
      simp only [cover, angleMap, one_mul, pick_exp, hp, shearCLM, Prod.mk_add_mk, zero_add,
        ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.fst_one, Prod.snd_one,
        Prod.fst_add, Prod.snd_add, Circle.exp_add, mul_assoc]
  have hd : HasMFDerivAt 𝓘(ℝ, Coords) 𝓘(ℝ, Coords)
      (fun q : Coords => (q₀, 0) + shearCLM a b q) q (shearCLM a b) :=
    ((shearCLM a b).hasFDerivAt.const_add _).hasMFDerivAt
  rw [SectorTrace.framedPoint, hc, tangentMap_comp_at _
    ((e.contMDiff.comp SectorTrace.contMDiff_cover).mdifferentiableAt (by simp))
    hd.mdifferentiableAt, SectorTrace.framedPoint]
  refine congrArg (tangentMap 𝓘(ℝ, Coords) (𝓡 3) ((e : Torus × Circle → M.carrier) ∘ cover))
    (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
  show mfderiv 𝓘(ℝ, Coords) 𝓘(ℝ, Coords) (fun q : Coords => (q₀, 0) + shearCLM a b q) q ξ = _
  rw [hd.mfderiv]
  rfl

/-- The straight loop through `p` with the turns `a`, `b` and one, framed along the first axis. -/
def straightBand (a b : Bool) (p : Circle × Circle) (t : ℝ) : TangentBundle (𝓡 3) M.carrier :=
  SectorTrace.framedPoint (𝓡 3) ((shear a b p).trans e) ((2 * π * t, 0), 0) ((0, 0), 1)

theorem proj_straightBand (a b : Bool) (p : Circle × Circle) (t : ℝ) :
    (straightBand e a b p t).proj = e (lineLoop a b true (p, 1) (Circle.exp (2 * π * t))) := by
  refine congrArg e ?_
  show ((p.1 * pick a (1 * Circle.exp (2 * π * t)) * Circle.exp 0,
    p.2 * pick b (1 * Circle.exp (2 * π * t)) * (1 * Circle.exp 0)),
      1 * Circle.exp (2 * π * t)) = _
  cases a <;> cases b <;> simp [pick, lineLoop, line]

/-- The straight loops are framed knots. -/
theorem exists_straightLink (a b : Bool) (p : Circle × Circle) :
    ∃ (L : FramedLink (𝓡 3) M.carrier) (h : L.numComponents = 1),
      ∀ t, L.band (Fin.cast h.symm 0) t = straightBand e a b p t := by
  set g := (shear a b p).trans e
  have hb := SectorTrace.isFramedLinkBand_framedPoint (J := 𝓡 3) g.contMDiff g.injective
    (fun x => ((g.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective)
    ![(((0, 0), 0) : Coords), ((0, 0), π)] ![(((0, 0), 1) : Coords), ((0, 0), 1)] (fun k h => by
      have h' : ((0 : ℤ) : ℝ) * π = ((1 + 2 * k : ℤ) : ℝ) * π := by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
        push_cast
        linear_combination h
      have := Int.cast_inj.1 (mul_right_cancel₀ pi_ne_zero h')
      omega)
    fun i => by
      rw [LinearIndependent.pair_iff]
      intro s u h
      fin_cases i <;> simp [SectorTrace.direction, Prod.ext_iff] at h <;>
        exact ⟨h.1, h.2⟩
  refine ⟨⟨1, fun _ t => SectorTrace.framedPoint (𝓡 3) g
      ((![(((0, 0), 0) : Coords), ((0, 0), π)] : Fin 2 → Coords) 0 +
        t • SectorTrace.direction 0) (![(((0, 0), 1) : Coords), ((0, 0), 1)] 0), ?_⟩, rfl,
    fun t => ?_⟩
  · exact ⟨fun _ => hb.smooth 0, fun _ => hb.periodic 0,
      fun i j s t h => ⟨Subsingleton.elim i j, (hb.injective 0 0 s t h).2⟩,
      fun _ t => hb.independent 0 t⟩
  · show SectorTrace.framedPoint (𝓡 3) g _ _ = _
    simp [straightBand, SectorTrace.direction, mul_comm t, g]

/-- **The fermion on a straight loop.** -/
theorem sub_one_mul_apply_straightLink {r : ℕ} {c : ℂˣ} (hc : SpinModular.IsSpinRoot r c)
    [ConnectedSpace M.carrier]
    (Φ : SkeinModule M.orientation ℂ c →ₗ[ℂ] ℂ)
    (hΦ : ∀ (K : FramedLink (𝓡 3) M.carrier) v, M.IsPairValue (2 * r) c K v →
      v = Φ (SkeinModule.mk M.orientation ℂ c K))
    (a b : Bool) (p : Circle × Circle) (L : FramedLink (𝓡 3) M.carrier)
    (h : L.numComponents = 1) (hL : ∀ t, L.band (Fin.cast h.symm 0) t = straightBand e a b p t) :
    ((r - 1 : ℕ) : ℂ) *
        Φ (SkeinModule.threadEach M.orientation c L fun _ => SpinModular.fermionColour r) =
      Φ (SkeinModule.mk M.orientation ℂ c (FramedLink.emptyLink _ _)) := by
  set g := (shear a b p).trans e
  let ψ := FlatTorus.torusDiffeomorph
  let d : (FlatTorus.orientedTorus.carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ M.carrier :=
    (ψ.prodCongr (Diffeomorph.refl (𝓡 1) Circle ∞)).trans g
  have hκ : differential 𝓘(ℝ) (𝓡 1) Circle.exp 0 (1 : ℝ) ≠ 0 := fun h0 => by
    rw [TQFT.differential_circleExp] at h0
    exact one_ne_zero ((TQFT.circleVelocityEquiv _).injective (h0.trans (map_zero _).symm))
  refine SpinModular.sub_one_mul_apply_threadEach_fermion (T := FlatTorus.orientedTorus) hc ψ M d Φ
    hΦ (Circle.exp 0) hκ L h fun t => (hL t).trans ?_
  have hψ : MDifferentiableAt (𝓡 2) ((𝓡 1).prod (𝓡 1)) ψ
      (ψ.symm (Circle.exp (2 * π * t), 1)) := ψ.contMDiff.mdifferentiableAt (by simp)
  rw [show (d : FlatTorus.orientedTorus.carrier × Circle → M.carrier) =
      (g : Torus × Circle → M.carrier) ∘ Prod.map ψ (id : Circle → Circle) from rfl,
    tangentMap_comp_at _ (g.contMDiff.mdifferentiableAt (by simp))
      ((ψ.contMDiff.prodMap contMDiff_id).mdifferentiableAt (n := ∞) (by simp)),
    SimpleClosedCurve.tangentMap_prodMap_id hψ, ψ.apply_symm_apply, straightBand,
    SectorTrace.framedPoint_eq g.contMDiff]
  refine congrArg (tangentMap productModel (𝓡 3) g) (Bundle.TotalSpace.ext ?_ (heq_of_eq ?_))
  · show ((1 * Circle.exp (2 * π * t), 1 * Circle.exp 0), Circle.exp 0) = _
    simp
  · refine (SectorTrace.differential_cover _ _).trans (Prod.ext ?_ rfl)
    show differential 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1) _ ((0 : ℝ), (0 : ℝ)) = _
    exact (map_zero (differential 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1) _)).trans
      (map_zero (mfderiv (𝓡 2) ((𝓡 1).prod (𝓡 1)) ψ _)).symm

/-- Countably many smooth curves miss a point of the product of two circles. -/
theorem exists_notMem_range_circlePair {ι : Type*} [Countable ι] {c : ι → ℝ → Circle × Circle}
    (hc : ∀ j, ContMDiff 𝓘(ℝ) ((𝓡 1).prod (𝓡 1)) ∞ (c j)) : ∃ x, ∀ j t, c j t ≠ x := by
  classical
  let d : ι → ℝ → FlatTorus.Space 2 := fun j => FlatTorus.torusDiffeomorph.symm ∘ c j
  have hd : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (d j) := fun j =>
    FlatTorus.torusDiffeomorph.symm.contMDiff.comp (hc j)
  set φ := chartAt (EuclideanSpace ℝ (Fin 2)) (FlatTorus.torusDiffeomorph.symm (1, 1))
  let f : ι → ℝ → EuclideanSpace ℝ (Fin 2) := fun j t => φ (d j t)
  let S : ι → Set ℝ := fun j => d j ⁻¹' φ.source
  have hdim : dimH (⋃ j, f j '' S j) < finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [dimH_iUnion]
    refine lt_of_le_of_lt (iSup_le fun j => ?_)
      (show (1 : ENNReal) < finrank ℝ (EuclideanSpace ℝ (Fin 2)) by simp)
    refine (dimH_image_le_of_locally_lipschitzOn fun t ht => ?_).trans
      ((dimH_mono (subset_univ _)).trans (Real.dimH_univ_eq_finrank ℝ).le) |>.trans (by simp)
    have hf : ContDiffAt ℝ 1 (f j) t :=
      (contMDiffAt_iff_contDiffAt.1 ((contMDiffOn_chart.contMDiffAt
        (φ.open_source.mem_nhds ht)).comp t (hd j t))).of_le (by simp)
    obtain ⟨C, u, hu, hC⟩ := hf.exists_lipschitzOnWith
    exact ⟨C, u, mem_nhdsWithin_of_mem_nhds hu, hC⟩
  obtain ⟨y, hy, hyt⟩ := (dense_compl_of_dimH_lt_finrank hdim).exists_mem_open φ.open_target
    ⟨_, φ.map_source (mem_chart_source _ _)⟩
  refine ⟨FlatTorus.torusDiffeomorph (φ.symm y), fun j t e => hy (mem_iUnion.2 ⟨j, t, ?_, ?_⟩)⟩
  · show d j t ∈ φ.source
    simp only [d, comp_apply, e, Diffeomorph.symm_apply_apply]
    exact φ.map_target hyt
  · show φ (d j t) = y
    simp only [d, comp_apply, e, Diffeomorph.symm_apply_apply]
    exact φ.right_inv hyt

/-- A translate of a straight loop misses countably many smooth curves. -/
theorem exists_translation (a b : Bool) {ι : Type*} [Countable ι] {k : ι → ℝ → M.carrier}
    (hk : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j)) :
    ∃ p, ∀ j s t, k j s ≠ (straightBand e a b p t).proj := by
  let π₀ : Torus × Circle → Circle × Circle := fun x =>
    ((pick a x.2)⁻¹ * x.1.1, (pick b x.2)⁻¹ * x.1.2)
  have hπ : ContMDiff productModel ((𝓡 1).prod (𝓡 1)) ∞ π₀ :=
    (((contMDiff_pick a).comp contMDiff_snd).inv.mul (contMDiff_fst.comp contMDiff_fst)).prodMk
      (((contMDiff_pick b).comp contMDiff_snd).inv.mul (contMDiff_snd.comp contMDiff_fst))
  obtain ⟨p, hp⟩ := exists_notMem_range_circlePair (c := fun j => π₀ ∘ e.symm ∘ k j)
    fun j => hπ.comp (e.symm.contMDiff.comp (hk j))
  refine ⟨p, fun j s t h => hp j s ?_⟩
  show π₀ (e.symm (k j s)) = p
  rw [h, proj_straightBand, e.symm_apply_apply]
  cases a <;> cases b <;> simp [π₀, pick, lineLoop, line]

end Canon.ThreeTorus

end
