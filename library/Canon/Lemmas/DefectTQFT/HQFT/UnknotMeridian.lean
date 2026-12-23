/-
A loop around the closed braid on one strand, seen in the result of a surgery on it.
-/
import Canon.Braid.Closure
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Meridians of the unknot in the results of its surgeries

* `DefectTQFT.UnknotMeridian.exists_isSurgeryMap`: every framing of the closed braid on one
  strand has a surgery, in which the picture plane off the strand maps continuously.
* `DefectTQFT.UnknotMeridian.mk_eq_one`: the image of a loop under a map homotopic to a constant
  one has trivial class.
-/

open scoped Manifold ContDiff unitInterval

noncomputable section

namespace DefectTQFT.UnknotMeridian

/-- The point of the 3-sphere at the point `z` of the picture plane of a braid on one strand, at
angle `0`. -/
def pagePoint (z : ℂ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Knot.stereoInv (Braid.ClosedBraid.cyl (Braid.ClosedBraid.pagePos 1 z) 0)

theorem continuous_pagePoint : Continuous pagePoint := by
  refine Knot.continuous_stereoInv.comp ?_
  unfold Braid.ClosedBraid.cyl Braid.ClosedBraid.pagePos
  fun_prop

/-- Left of the axis the picture plane meets the closed braid in the slot `0` alone. -/
theorem pagePoint_mem_complement {z : ℂ} (hz : z ≠ 0) (hre : z.re < 1) :
    pagePoint z ∈ Knot.unknot.toSphere.complement := by
  rw [Knot.Link.mem_complement]
  intro i t h
  rw [Knot.Link.toSphere_apply] at h
  have h' := Knot.stereoInv_injective h
  have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h'
  have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h'
  have h2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) h'
  simp [Knot.unknot, Knot.unknotCurve, Braid.ClosedBraid.cyl, Braid.ClosedBraid.pagePos] at h0 h1 h2
  have hsq := Real.cos_sq_add_sin_sq t
  rw [h0, h1] at hsq
  refine hz (Complex.ext ?_ h2)
  have : z.re * (2 - z.re) = 0 := by linarith
  rcases mul_eq_zero.1 this with h3 | h3
  · simpa using h3
  · linarith

/-- The closed braid on one strand has a surgery with each framing `a`, and the surgery map is
continuous on the picture plane left of the axis, off the strand. -/
theorem exists_isSurgeryMap (a : ℤ) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (f : Fin 1 → Fin 1) (T : Knot.Tube Knot.unknot.toSphere)
      (f₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
      Braid.IsClosedBraidFrom ([] : List (Fin (1 - 1) × Bool)) f Knot.unknot ∧
      (∀ c, (T.corePair c).sphereLinkingNumber 0 1 = a) ∧
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o f₀ ∧
      ContinuousOn (f₀ ∘ pagePoint) {z : ℂ | z ≠ 0 ∧ z.re < 1} := by
  obtain ⟨T, hT, hlk⟩ :=
    Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq Knot.unknot.toSphere fun _ => a
  obtain ⟨r, s, hdet⟩ := Manifold3.exists_det_eq_one_of_isCoprime
    (p := (0 : Fin 1 → ℤ)) (q := 1) fun _ => isCoprime_one_right
  obtain ⟨o, hs⟩ := Manifold3.exists_isOrientedDehnSurgery (Manifold.sphereOrientation 3) T hT hdet
  obtain ⟨f₀, hf₀⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ T 0 1 o).1 hs
  obtain ⟨f, hf⟩ := Braid.ClosedBraid.isClosedBraid_nil_unknot
  exact ⟨_, inferInstance, inferInstance, inferInstance, o, f, T, f₀, hf, hlk, hf₀,
    hf₀.continuousOn.comp continuous_pagePoint.continuousOn fun z hz =>
      pagePoint_mem_complement hz.1 hz.2⟩

universe v u

/-- A map homotopic to a constant one sends loops to loops of trivial class. -/
theorem mk_eq_one {X : Type v} [TopologicalSpace X] {x : X} {M : Type u} [TopologicalSpace M]
    {g : C(M, X)} (hg : g.Homotopic (ContinuousMap.const M x)) (γ : C(I, M)) (hγ : γ 0 = γ 1)
    (p : Path x x) (hp : ∀ s, p s = g (γ s)) : FundamentalGroup.Concat.mk p = 1 := by
  obtain ⟨H⟩ := hg
  have : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let F : C(I × I, X) := ⟨fun z => H (z.1, γ z.2), by fun_prop⟩
  have hF0 : F (0, 0) = x := (H.apply_zero _).trans ((hp 0).symm.trans p.source)
  let α : Path x x :=
    { toFun := fun t => F (t, 0)
      continuous_toFun := by fun_prop
      source' := hF0
      target' := H.apply_one _ }
  let top : Path ((1 : I), (0 : I)) (1, 1) :=
    { toFun := fun s => (1, s), continuous_toFun := by fun_prop, source' := rfl, target' := rfl }
  let left : Path ((0 : I), (0 : I)) (1, 0) :=
    { toFun := fun t => (t, 0), continuous_toFun := by fun_prop, source' := rfl, target' := rfl }
  let right : Path ((0 : I), (1 : I)) (1, 1) :=
    { toFun := fun t => (t, 1), continuous_toFun := by fun_prop, source' := rfl, target' := rfl }
  let bottom : Path ((0 : I), (0 : I)) (0, 1) :=
    { toFun := fun s => (0, s), continuous_toFun := by fun_prop, source' := rfl, target' := rfl }
  have hh := (SimplyConnectedSpace.paths_homotopic bottom ((left.trans top).trans right.symm)).map F
  rw [Path.map_trans, Path.map_trans] at hh
  have hF1 : F (0, 1) = x := (H.apply_zero _).trans ((hp 1).symm.trans p.target)
  have hh' : p.Homotopic ((α.trans (Path.refl x)).trans α.symm) := by
    have h10 : F (1, 0) = x := H.apply_one _
    have h11 : F (1, 1) = x := H.apply_one _
    have hcast : ∀ {a b a' b' : X} {q q' : Path a b} (ha : a' = a) (hb : b' = b),
        q.Homotopic q' → (q.cast ha hb).Homotopic (q'.cast ha hb) := by
      rintro a b _ _ q q' rfl rfl hq
      exact hq
    refine Eq.mp (congrArg₂ Path.Homotopic ?_ ?_) (hcast hF0.symm hF1.symm hh)
    · ext s; exact (H.apply_zero _).trans (hp s).symm
    · ext s
      simp only [Path.cast_coe, Path.trans_apply, Path.symm_apply, Path.map_coe, Function.comp]
      split_ifs
      · rfl
      · exact H.apply_one _
      · show H (_, γ 1) = H (_, γ 0)
        rw [hγ]
        rfl
  have h1 : FundamentalGroup.Concat.mk p =
      FundamentalGroup.Concat.mk ((α.trans (Path.refl x)).trans α.symm) :=
    congrArg (fun q => MulOpposite.op (FundamentalGroup.fromPath q)) (Quotient.sound hh')
  rw [h1, ← FundamentalGroup.Concat.mk_mul_mk, ← FundamentalGroup.Concat.mk_mul_mk,
    ← FundamentalGroup.Concat.one_eq_mk_refl, mul_one, ← FundamentalGroup.Concat.inv_mk,
    mul_inv_cancel]

end DefectTQFT.UnknotMeridian

end
