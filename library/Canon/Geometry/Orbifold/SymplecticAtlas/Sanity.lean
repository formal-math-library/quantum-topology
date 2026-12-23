/-
Tests for symplectic orbifold atlases.
-/
import Canon.Geometry.Orbifold.SymplecticAtlas
import Canon.Geometry.Orbifold.Topological.Sanity
import Canon.Lemmas.Analysis.AbsPow
import Canon.Lemmas.Geometry.Orbifold.SymplecticManifold
import Canon.Lemmas.Manifold.DifferentialForm.OpensSheaf
import Canon.Lemmas.Topology.HyperbolicOrbitSpace
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalHomeomorph

/-!
# Tests for symplectic orbifold atlases

The cone `ℂ / μ_k` with `dx ∧ dy` is a symplectic orbifold with a nontrivial group, the plane one
with a group that acts trivially, and every symplectic manifold is one with trivial groups, such as
the sphere, where charts meet that do not contain one another. Dimension one carries none, nor does
the orbit space of the punctured plane under `(x, y) ↦ (2x, y/2)`, which is not Hausdorff; no chart
group contains a reflection or an area-preserving map that is not smooth; every atlas has charts
over all points and non-degenerate forms, which agree under changes of coordinates and at the common
points of charts that overlap.
-/

namespace SymplecticAtlasSanity

open TopologicalOrbifoldSanity TopologicalOrbifold TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] rotationAction rotationTopAction

/-- The area form `dx ∧ dy` of the plane. -/
def planeArea : Plane [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((EuclideanSpace.proj (0 : Fin 2)).smulRight
      (ContinuousAlternatingMap.ofSubsingleton ℝ Plane ℝ (0 : Fin 1) (EuclideanSpace.proj 1)))

theorem planeArea_apply (v w : Plane) : planeArea ![v, w] = v 0 * w 1 - w 0 * v 1 := by
  simp [planeArea, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ,
    Fin.removeNth_apply]
  ring

/-- The inverse chart of the open plane has the identity as derivative. -/
theorem mfderiv_extChartAt_symm_top (x : (⊤ : Opens Plane)) (y : Plane) :
    mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (extChartAt 𝓘(ℝ, Plane) x).symm y =
      ContinuousLinearMap.id ℝ Plane := by
  have hy : ∀ z : Plane, z ∈ (extChartAt 𝓘(ℝ, Plane) x).target := fun z => by
    simp [TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq, OpenPartialHomeomorph.subtypeRestr_def]
  have hval : ∀ z : Plane, ((extChartAt 𝓘(ℝ, Plane) x).symm z).1 = z := fun z =>
    (extChartAt 𝓘(ℝ, Plane) x).right_inv (hy z)
  have hd : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (extChartAt 𝓘(ℝ, Plane) x).symm y := by
    refine ((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt ?_).mdifferentiableAt (by simp)
    exact Filter.mem_of_superset Filter.univ_mem fun z _ => hy z
  have h := mfderiv_comp y
    ((contMDiff_subtype_val (n := ∞) (U := (⊤ : Opens Plane))).mdifferentiableAt (by simp)) hd
  rw [show Subtype.val ∘ (extChartAt 𝓘(ℝ, Plane) x).symm = id from funext hval, mfderiv_id,
    Manifold.mfderiv_opens_subtype_val] at h
  exact (ContinuousLinearMap.id_comp _).symm.trans h.symm

/-- The area form on the open plane, as a symplectic form. -/
def planeForm : SymplecticForm (𝓡 2) (⊤ : Opens Plane) where
  toFun _ := planeArea
  contDiffWithinAt x := by
    have h : Manifold.localTwoForm (𝓡 2) (⊤ : Opens Plane) (fun _ => planeArea) x =
        fun _ => planeArea := by
      funext y
      ext v
      simp only [Manifold.localTwoForm, modelWithCornersSelf_coe, Set.range_id,
        mfderivWithin_univ, mfderiv_extChartAt_symm_top]
      rfl
    rw [h]
    exact contDiffWithinAt_const
  closed x := by
    have h : Manifold.localTwoForm (𝓡 2) (⊤ : Opens Plane) (fun _ => planeArea) x =
        fun _ => planeArea := by
      funext y
      ext v
      simp only [Manifold.localTwoForm, modelWithCornersSelf_coe, Set.range_id,
        mfderivWithin_univ, mfderiv_extChartAt_symm_top]
      rfl
    rw [h]
    simp only [extDerivWithin, fderivWithin_const_apply]
    rw [← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]
  nondegenerate _ (v : Plane) hv := by
    have h0 := (planeArea_apply v (EuclideanSpace.single 1 1)).symm.trans (hv _)
    have h1 := (planeArea_apply v (EuclideanSpace.single 0 1)).symm.trans (hv _)
    simp at h0 h1
    refine (PiLp.ext fun i => ?_ : v = (0 : Plane))
    fin_cases i <;> simp [h0, h1]

/-- A rotation as a linear map of the plane. -/
def rotationMap (k : ℕ) (ζ : rootsOfUnity k ℂ) : Plane →L[ℝ] Plane :=
  (TopologicalOrbifoldSanity.planeEquiv.toContinuousLinearEquiv : ℂ →L[ℝ] Plane).comp
    ((ContinuousLinearMap.mul ℝ ℂ ((ζ : ℂˣ) : ℂ)).comp
      (TopologicalOrbifoldSanity.planeEquiv.symm.toContinuousLinearEquiv : Plane →L[ℝ] ℂ))

theorem contMDiff_rotation (k : ℕ) (ζ : rootsOfUnity k ℂ) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ fun v : (⊤ : Opens Plane) => ζ • v :=
  fun v => (ContMDiffAt.subtypeVal_comp_iff _ _ v).1
    (((rotationMap k ζ).contMDiff.comp contMDiff_subtype_val) v)

theorem mfderiv_rotation (k : ℕ) (ζ : rootsOfUnity k ℂ) (v : (⊤ : Opens Plane)) :
    mfderiv (𝓡 2) (𝓡 2) (fun v : (⊤ : Opens Plane) => ζ • v) v = rotationMap k ζ := by
  have h := mfderiv_comp v
    ((contMDiff_subtype_val (n := ∞) (U := (⊤ : Opens Plane))).mdifferentiableAt (by simp))
    ((contMDiff_rotation k ζ).mdifferentiableAt (by simp))
  rw [show (Subtype.val ∘ fun v : (⊤ : Opens Plane) => ζ • v) =
      rotationMap k ζ ∘ Subtype.val from rfl,
    mfderiv_comp v (rotationMap k ζ).mdifferentiableAt
      ((contMDiff_subtype_val (n := ∞) (U := (⊤ : Opens Plane))).mdifferentiableAt (by simp)),
    ContinuousLinearMap.mfderiv_eq, Manifold.mfderiv_opens_subtype_val, Manifold.mfderiv_opens_subtype_val] at h
  exact ((ContinuousLinearMap.id_comp _).symm.trans h.symm).trans
    (ContinuousLinearMap.comp_id _)

theorem planeArea_rotation (k : ℕ) [NeZero k] (ζ : rootsOfUnity k ℂ) (v w : Plane) :
    planeArea ![rotationMap k ζ v, rotationMap k ζ w] = planeArea ![v, w] := by
  obtain ⟨a, rfl⟩ := TopologicalOrbifoldSanity.planeEquiv.surjective v
  obtain ⟨b, rfl⟩ := TopologicalOrbifoldSanity.planeEquiv.surjective w
  have hn : Complex.normSq ((ζ : ℂˣ) : ℂ) = 1 := by
    have hu : ((ζ : ℂˣ) : ℂ) ^ k = 1 := by
      have := (mem_rootsOfUnity k (ζ : ℂˣ)).1 ζ.2
      rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
    rw [Complex.normSq_eq_norm_sq, Complex.norm_eq_one_of_pow_eq_one hu (NeZero.ne k), one_pow]
  rw [Complex.normSq_apply] at hn
  simp only [planeArea_apply, rotationMap]
  simp [TopologicalOrbifoldSanity.planeEquiv]
  linear_combination (a.re * b.im - b.re * a.im) * hn

/-- One chart that covers a Hausdorff space, with a form that its group preserves. -/
def singleAtlas {X : Type} [TopologicalSpace X] [T2Space X] (c : Chart 2 X) (hc : c.domain = ⊤)
    (σ : SymplecticForm (𝓡 2) c.cover)
    (hsmul : ∀ γ : c.Γ, ContMDiff (𝓡 2) (𝓡 2) ∞ fun v : c.cover => γ • v)
    (hσ : ∀ γ : c.Γ, Manifold.pullback (𝓡 2) (𝓡 2) (fun v : c.cover => γ • v) σ.toFun = σ.toFun) :
    SymplecticOrbifoldAtlas 2 X where
  t2Space := inferInstance
  charts := {c}
  exists_mem_domain _ := ⟨c, rfl, hc ▸ trivial⟩
  form d hd := (show d = c from hd) ▸ σ
  contMDiff_smul := by
    rintro d rfl γ
    exact hsmul γ
  pullback_smul := by
    rintro d rfl γ
    exact hσ γ
  compatible := by
    rintro d rfl d' rfl x hx -
    have h : ContMDiff (𝓡 2) (𝓡 2) ∞ (id : d'.cover → d'.cover) ∧
        (∀ v : d'.cover, Function.Bijective (mfderiv (𝓡 2) (𝓡 2) (id : d'.cover → d'.cover) v)) ∧
        Manifold.pullback (𝓡 2) (𝓡 2) (id : d'.cover → d'.cover) σ.toFun = σ.toFun := by
      refine ⟨contMDiff_id, fun v => ?_, ?_⟩
      · rw [mfderiv_id]
        exact Function.bijective_id
      · funext u
        ext z
        rw [Manifold.pullback_apply, mfderiv_id]
        rfl
    exact ⟨d', rfl, hx, Transition.refl _, Transition.refl _, h, h⟩

/-- The cone `ℂ / μ_k` with the area form is a symplectic orbifold. -/
def coneAtlas (k : ℕ) [NeZero k] : SymplecticOrbifoldAtlas 2 (ConeSpace k) :=
  haveI := continuousConstSMul_rotationTop k
  haveI : T2Space (ConeSpace k) := t2Space_quotient (rootsOfUnity k ℂ) 2
  singleAtlas (cone k) rfl planeForm (contMDiff_rotation k) fun γ => by
    funext v
    ext z
    rw [show z = ![z 0, z 1] from funext fun i => by fin_cases i <;> rfl, Manifold.pullback_apply]
    show planeArea _ = planeArea _
    refine Eq.trans (congrArg planeArea (funext fun i => ?_)) (planeArea_rotation k γ (z 0) (z 1))
    have := DFunLike.congr_fun (mfderiv_rotation k γ v) (![z 0, z 1] i)
    refine this.trans ?_
    fin_cases i <;> rfl

/-- There are symplectic orbifolds with a chart whose group is nontrivial. -/
theorem exists_nontrivial_group :
    ∃ (A : SymplecticOrbifoldAtlas 2 (ConeSpace 3)), ∃ c ∈ A.charts, Nat.card c.Γ = 3 :=
  ⟨coneAtlas 3, cone 3, rfl, card_cone 3⟩

/-- The plane as a chart with a group of order two that acts trivially. -/
def ineffectiveChart : Chart 2 Plane :=
  letI : MulAction (Multiplicative (ZMod 2)) (⊤ : Opens Plane) := trivialAction _ _
  { domain := ⊤
    Γ := Multiplicative (ZMod 2)
    cover := ⊤
    continuousConstSMul := ⟨fun _ => continuous_id⟩
    φ :=
      { toFun := Quotient.mk _
        invFun := Quotient.lift id fun _ _ ⟨_, h⟩ => h.symm
        left_inv := fun _ => rfl
        right_inv := Quotient.ind fun _ => rfl
        continuous_toFun := continuous_quotient_mk'
        continuous_invFun := continuous_id.quotient_lift _ } }

/-- The groups need not act effectively: the plane with a group of order two that acts trivially is
a symplectic orbifold. -/
theorem exists_trivial_smul :
    ∃ (A : SymplecticOrbifoldAtlas 2 Plane), ∃ c ∈ A.charts,
      Nat.card c.Γ = 2 ∧ ∀ (γ : c.Γ) (v : c.cover), γ • v = v := by
  refine ⟨singleAtlas ineffectiveChart rfl planeForm (fun _ => contMDiff_id) fun γ => ?_,
    ineffectiveChart, rfl, ?_, fun _ _ => rfl⟩
  · funext v
    ext z
    rw [Manifold.pullback_apply, show (fun v : ineffectiveChart.cover => γ • v) = id from rfl,
      mfderiv_id]
    rfl
  · exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 2)

/-- A Hausdorff manifold with a smooth, closed and non-degenerate two-form is a symplectic orbifold
with trivial groups, on whose charts the forms are those that the two-form induces. -/
theorem exists_of_manifold :
    ∀ {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 2]→L[ℝ] ℝ},
      Manifold.IsSmoothForm (𝓡 n) η → Manifold.extDeriv (𝓡 n) η = 0 →
      (∀ x (v : TangentSpace (𝓡 n) x), (∀ w, η x ![v, w] = 0) → v = 0) →
      ∃ A : SymplecticOrbifoldAtlas n M, ∀ c (hc : c ∈ A.charts), Subsingleton c.Γ ∧
        (A.form c hc).toFun = Manifold.pullback (𝓡 n) (𝓡 n) c.proj η := by
  intro n M _ _ _ _ η hs hc hn
  refine ⟨SymplecticOrbifoldAtlas.ofManifold hs hc hn, ?_⟩
  rintro _ ⟨e, he, rfl⟩
  exact ⟨(inferInstance : Subsingleton Unit),
    (SymplecticOrbifoldAtlas.exists_form hs hc hn ⟨e, he, rfl⟩).choose_spec⟩

/-- The sphere is a symplectic orbifold, and the complements of two opposite points can be domains
of its charts: charts that meet need not be contained in one another. -/
theorem exists_sphere_charts :
    ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∃ A : SymplecticOrbifoldAtlas 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        (∃ c ∈ A.charts, (c.domain : Set _) = {p}ᶜ) ∧
          ∃ c ∈ A.charts, (c.domain : Set _) = {-p}ᶜ := fun p =>
  let ⟨A, _, h⟩ := SymplecticOrbifoldAtlas.exists_sphere p
  ⟨A, h⟩

/-- In dimension one a nonempty space carries no symplectic orbifold structure. -/
theorem isEmpty_dim_one {X : Type} [TopologicalSpace X] [Nonempty X] :
    IsEmpty (SymplecticOrbifoldAtlas 1 X) := by
  refine ⟨fun A => ?_⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨c, hc, hx⟩ := A.exists_mem_domain x
  obtain ⟨v, -⟩ := (range_proj c).ge hx
  have h := (A.form c hc).nondegenerate v (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) fun w => by
    refine ((A.form c hc).toFun v).toAlternatingMap.map_linearDependent _ fun hli => ?_
    have : Module.Finite ℝ (TangentSpace (𝓡 1) v) :=
      inferInstanceAs (Module.Finite ℝ (EuclideanSpace ℝ (Fin 1)))
    have hle : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) := hli.fintype_card_le_finrank
    simp at hle
  exact absurd (show (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = (0 : EuclideanSpace ℝ (Fin 1))
    from h) (by simp)

/-- The orbit space of the punctured plane under the powers of the area-preserving map
`(x, y) ↦ (2x, y/2)` is locally a symplectic plane but not Hausdorff, so no symplectic orbifold. -/
theorem isEmpty_hyperbolicOrbitSpace : IsEmpty (SymplecticOrbifoldAtlas 2 HyperbolicOrbitSpace) :=
  ⟨fun A => HyperbolicOrbitSpace.not_t2Space A.t2Space⟩

/-- The groups act smoothly: the involution `(x, y) ↦ (-x, |x|³ - y)` of the plane preserves area
and is in no chart group, as it is differentiable twice and not three times. -/
theorem smul_ne_abs_cube {X : Type} [TopologicalSpace X] (A : SymplecticOrbifoldAtlas 2 X)
    {c : Chart 2 X} (hc : c ∈ A.charts) (hU : c.cover = ⊤) (γ : c.Γ) :
    ¬ ∀ v : c.cover, (γ • v).1 = !₂[-v.1 0, |v.1 0| ^ 3 - v.1 1] := by
  intro h
  let ι : ℝ → c.cover := fun t => ⟨EuclideanSpace.single 0 t, hU ▸ trivial⟩
  have hι : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ ι := fun t =>
    (ContMDiffAt.subtypeVal_comp_iff _ _ t).1
      ((ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).contMDiff.congr
        (fun t => PiLp.ext fun i => by fin_cases i <;> simp [ι]) t)
  have h1 : ContDiff ℝ ∞ fun t : ℝ => (γ • ι t).1 1 :=
    (contDiff_piLp_apply 2).comp
      (contMDiff_subtype_val.comp ((A.contMDiff_smul c hc γ).comp hι)).contDiff
  refine Real.not_contDiffAt_pow_mul_abs_pow 0 1 (h1.contDiffAt.congr_of_eventuallyEq ?_)
  exact Filter.Eventually.of_forall fun t => by simp [h, ι]

/-- Every element of a chart group preserves the symplectic form, so near a point that it fixes it
is no reflection. -/
theorem mfderiv_smul_ne_reflection {X : Type} [TopologicalSpace X]
    (A : SymplecticOrbifoldAtlas 2 X) {c : Chart 2 X} (hc : c ∈ A.charts) (γ : c.Γ) (v : c.cover)
    (hv : γ • v = v) (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hL : L = mfderiv (𝓡 2) (𝓡 2) (fun w : c.cover => γ • w) v) :
    ¬ (L (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 ∧
      L (EuclideanSpace.single 1 1) = -EuclideanSpace.single 1 1) := by
  rintro ⟨hL0, hL1⟩
  let α : Plane [⋀^Fin 2]→L[ℝ] ℝ := (A.form c hc).toFun v
  let e : Fin 2 → Plane := fun i => EuclideanSpace.single i (1 : ℝ)
  let M : Plane →ₗ[ℝ] ℝ := α.toAlternatingMap.toMultilinearMap.toLinearMap ![e 0, e 0] 1
  have hM : ∀ x : Plane, M x = α ![e 0, x] := fun x => by
    show α (Function.update ![e 0, e 0] 1 x) = _
    congr 1
    funext i
    fin_cases i <;> simp
  have h0 : α ![e 0, e 1] = 0 := by
    have h := DFunLike.congr_fun (congrFun (A.pullback_smul c hc γ) v) ![e 0, e 1]
    unfold Manifold.pullback at h
    simp only [← hL] at h
    have h2 : (L : Plane → Plane) ∘ ![e 0, e 1] = ![e 0, -(e 1)] := by
      funext i
      fin_cases i
      · exact hL0
      · exact hL1
    have h1 : α ((L : Plane → Plane) ∘ ![e 0, e 1]) = α ![e 0, e 1] :=
      (congrArg (fun y : c.cover => ((A.form c hc).toFun y : Plane [⋀^Fin 2]→L[ℝ] ℝ)
        ((L : Plane → Plane) ∘ ![e 0, e 1])) hv).symm.trans h
    rw [h2, ← hM, ← hM, map_neg] at h1
    rw [← hM]
    linarith
  have h1 := (A.form c hc).nondegenerate v (e 0) fun (w : Plane) => by
    show α ![e 0, w] = 0
    have hw : w = w 0 • e 0 + w 1 • e 1 := by
      refine PiLp.ext fun j => ?_
      fin_cases j <;> simp [e]
    have h00 : α ![e 0, e 0] = 0 :=
      α.toAlternatingMap.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
    rw [hw, ← hM, map_add, map_smul, map_smul, hM, hM, h00, h0, smul_zero, smul_zero, add_zero]
  exact absurd (show e 0 = (0 : Plane) from h1) (by simp [e])

/-- Charts with trivial groups that differ by a change of coordinates have forms that correspond
under it: the atlas gives the space one form, not one to each chart. -/
theorem pullback_coordinateChange :
    ∀ {X : Type} [TopologicalSpace X] (A : SymplecticOrbifoldAtlas 2 X) {c d : Chart 2 X}
      (hc : c ∈ A.charts) (hd : d ∈ A.charts), Subsingleton c.Γ → Subsingleton d.Γ →
      ∀ L : c.cover → d.cover, MDifferentiable (𝓡 2) (𝓡 2) L →
        (∀ u, d.proj (L u) = c.proj u) →
          Manifold.pullback (𝓡 2) (𝓡 2) L (A.form d hd).toFun = (A.form c hc).toFun := by
  intro X _ A c d hc hd _ _ L hL hproj
  have hinj : ∀ {a : Chart 2 X}, Subsingleton a.Γ → ∀ {x y : a.cover},
      a.proj x = a.proj y → x = y := fun {a} _ {x y} h => by
    obtain ⟨g, hg⟩ := (proj_eq_proj_iff a x y).1 h
    rw [Subsingleton.elim g 1, one_smul] at hg
    exact hg
  funext v
  obtain ⟨e, he, hxe, s, t, ⟨hs, hsb, hse⟩, ht, -, hte⟩ := A.compatible c hc d hd (c.proj v)
    (proj_mem_domain c v) (hproj v ▸ proj_mem_domain d (L v))
  obtain ⟨u, hu⟩ := (range_proj e).ge hxe
  have hsu : s.lift u = v := hinj inferInstance ((s.proj_lift u).trans hu)
  have hLt : t.lift = L ∘ s.lift := funext fun w => hinj inferInstance
    ((t.proj_lift w).trans ((s.proj_lift w).symm.trans (hproj _).symm))
  subst hsu
  ext z
  have hz : ∀ i, ∃ y, mfderiv (𝓡 2) (𝓡 2) s.lift u y = z i := fun i => (hsb u).2 (z i)
  choose y hy using hz
  have key := congrArg (fun η : Plane [⋀^Fin 2]→L[ℝ] ℝ => η y) (congrFun (hte.trans hse.symm) u)
  rw [hLt] at key
  have h2 : ∀ i, mfderiv (𝓡 2) (𝓡 2) (L ∘ s.lift) u (y i) =
      mfderiv (𝓡 2) (𝓡 2) L (s.lift u) (z i) := fun i =>
    (DFunLike.congr_fun (mfderiv_comp u (hL _) (hs.mdifferentiable (by simp) u)) (y i)).trans
      (congrArg (mfderiv (𝓡 2) (𝓡 2) L (s.lift u)) (hy i))
  exact ((congrArg ((A.form d hd).toFun (L (s.lift u))) (funext fun i => (h2 i).symm)).trans
    key).trans (congrArg ((A.form c hc).toFun (s.lift u)) (funext hy))

/-- Two charts of an atlas of the plane that are open subsets of it have the same form at every
common point, also when neither contains the other. -/
theorem form_eq_of_mem_inter (A : SymplecticOrbifoldAtlas 2 Plane) {c d : Chart 2 Plane}
    (hc : c ∈ A.charts) (hd : d ∈ A.charts) (hpc : ∀ u, c.proj u = u.1) (hpd : ∀ u, d.proj u = u.1)
    (x : Plane) (hxc : x ∈ c.cover) (hxd : x ∈ d.cover) (a b : Plane) :
    (A.form c hc).toFun ⟨x, hxc⟩ ![a, b] = (A.form d hd).toFun ⟨x, hxd⟩ ![a, b] := by
  have hdom : ∀ {c : Chart 2 Plane}, (∀ u, c.proj u = u.1) → x ∈ c.cover → x ∈ c.domain :=
    fun {c} hp hx => by simpa only [hp] using proj_mem_domain c ⟨x, hx⟩
  obtain ⟨e, he, hxe, s, t, ⟨hs, hsb, hse⟩, ht, -, hte⟩ :=
    A.compatible c hc d hd x (hdom hpc hxc) (hdom hpd hxd)
  obtain ⟨u, hu⟩ := (range_proj e).ge hxe
  let D : Plane →L[ℝ] Plane := mfderiv (𝓡 2) (𝓡 2) e.proj u
  have key : ∀ {c : Chart 2 Plane} (hc : c ∈ A.charts) (s : e.Transition c),
      (∀ u, c.proj u = u.1) → ContMDiff (𝓡 2) (𝓡 2) ∞ s.lift →
      Manifold.pullback (𝓡 2) (𝓡 2) s.lift (A.form c hc).toFun = (A.form e he).toFun →
      (∀ p : Plane, mfderiv (𝓡 2) (𝓡 2) s.lift u p = D p) ∧ ∀ (hx : x ∈ c.cover) (p q : Plane),
        (A.form c hc).toFun ⟨x, hx⟩ ![D p, D q] = (A.form e he).toFun u ![p, q] := by
    intro c hc s hp hs hse
    have hD : ∀ p : Plane, mfderiv (𝓡 2) (𝓡 2) s.lift u p = D p := fun p => by
      have h := mfderiv_comp u (contMDiff_subtype_val (n := ∞).mdifferentiableAt (by simp))
        (hs.mdifferentiableAt (x := u) (by simp))
      rw [Manifold.mfderiv_opens_subtype_val, show Subtype.val ∘ s.lift = e.proj from
        funext fun w => (hp _).symm.trans (s.proj_lift w)] at h
      exact (DFunLike.congr_fun h p).symm
    refine ⟨hD, fun hx p q => ?_⟩
    have hsu : s.lift u = ⟨x, hx⟩ := Subtype.ext ((hp _).symm.trans ((s.proj_lift u).trans hu))
    have h2 : (![D p, D q] : Fin 2 → Plane) =
        fun i => mfderiv (𝓡 2) (𝓡 2) s.lift u ((![p, q] : Fin 2 → Plane) i) := by
      funext i
      fin_cases i
      exacts [(hD p).symm, (hD q).symm]
    exact (congrArg (fun y : c.cover => ((A.form c hc).toFun y : Plane [⋀^Fin 2]→L[ℝ] ℝ)
      ![D p, D q]) hsu.symm).trans
        ((congrArg ((A.form c hc).toFun (s.lift u) : Plane [⋀^Fin 2]→L[ℝ] ℝ) h2).trans
          (congrArg (fun η : Plane [⋀^Fin 2]→L[ℝ] ℝ => η ![p, q]) (congrFun hse u)))
  have hs' := key hc s hpc hs hse
  obtain ⟨p, rfl⟩ : ∃ p, D p = a := ((hsb u).2 a).imp fun p hp => (hs'.1 p).symm.trans hp
  obtain ⟨q, rfl⟩ : ∃ q, D q = b := ((hsb u).2 b).imp fun q hq => (hs'.1 q).symm.trans hq
  exact (hs'.2 hxc p q).trans ((key hd t hpd ht hte).2 hxd p q).symm

/-- Changes of coordinates between charts with trivial groups are smooth: the atlas gives the space
a smooth structure. -/
theorem contMDiff_coordinateChange {X : Type} [TopologicalSpace X] (A : SymplecticOrbifoldAtlas 2 X)
    {c d : Chart 2 X} (hc : c ∈ A.charts) (hd : d ∈ A.charts) (_ : Subsingleton c.Γ)
    (_ : Subsingleton d.Γ) (L : c.cover → d.cover) (hL : ∀ u, d.proj (L u) = c.proj u) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ L := by
  have hinj : ∀ {a : Chart 2 X}, Subsingleton a.Γ → ∀ {x y : a.cover},
      a.proj x = a.proj y → x = y := fun {a} _ {x y} h => by
    obtain ⟨g, hg⟩ := (proj_eq_proj_iff a x y).1 h
    rw [Subsingleton.elim g 1, one_smul] at hg
    exact hg
  intro v
  obtain ⟨e, he, hxe, s, t, ⟨hs, hsb, -⟩, ht, -⟩ := A.compatible c hc d hd (c.proj v)
    (proj_mem_domain c v) (hL v ▸ proj_mem_domain d (L v))
  obtain ⟨u, hu⟩ := (range_proj e).ge hxe
  obtain rfl : s.lift u = v := hinj inferInstance ((s.proj_lift u).trans hu)
  have hLt : t.lift = L ∘ s.lift := funext fun w => hinj inferInstance
    ((t.proj_lift w).trans ((s.proj_lift w).symm.trans (hL _).symm))
  exact (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    (BoundarylessManifold.isInteriorPoint (I := 𝓡 2)) (.of_forall hs)
    (hsb u)).contMDiffAt_comp_iff.1 (hLt ▸ ht u)

end

end SymplecticAtlasSanity
