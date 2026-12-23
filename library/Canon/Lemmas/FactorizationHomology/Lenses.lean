/-
The plane less infinitely many lenses.
-/
import Canon.FactorizationHomology.Surface
import Canon.Lemmas.FactorizationHomology.OrthantModels
import Canon.Lemmas.FactorizationHomology.PlaneCoordinates
import Canon.Lemmas.Topology.GoodCoverLoops
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The plane less infinitely many lenses

The union of the open upper half-plane and the region below the graph of the sine is the plane
less one closed lens for every negative arch of the sine. It is a union of two planes, and it has
no finite good cover: such a cover carries all loops into a compact set, while there are loops
round lenses as far away as we like.

## Main results

* `FactorizationHomology.lensCompl`: the union of the two regions.
* `FactorizationHomology.exists_two_plane_cover_lensCompl`: it is the union of two planes.
* `FactorizationHomology.Surface.lenses`: the same open subset of the plane as a surface.
* `FactorizationHomology.not_exists_finite_good_cover_lensCompl`: it has no finite cover by open
  sets homeomorphic to `ℝ²` or the half-plane all of whose non-empty finite intersections are too.
-/

universe u

open Set Topology unitInterval

noncomputable section

namespace FactorizationHomology

/-- The union of the open upper half-plane and the region below the graph of the sine. -/
def lensCompl : Set (ℝ × ℝ) :=
  {p | 0 < p.2 ∨ p.2 < Real.sin p.1}

/-- The union of the two regions is open. -/
theorem isOpen_lensCompl : IsOpen lensCompl :=
  (isOpen_lt continuous_const continuous_snd).union
    (isOpen_lt continuous_snd (Real.continuous_sin.comp continuous_fst))

/-- A homeomorphic image of the plane or the closed half-plane is simply connected. -/
theorem isSimplyConnected_of_nonempty_homeomorph {X : Type*} [TopologicalSpace X] (S : Set X)
    (h : Nonempty (S ≃ₜ EuclideanSpace ℝ (Fin 2)) ∨ Nonempty (S ≃ₜ EuclideanHalfSpace 2)) :
    IsSimplyConnected S := by
  have : ContractibleSpace S := by
    rcases h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact e.contractibleSpace
    · have : ContractibleSpace (EuclideanHalfSpace 2) :=
        ((convex_halfSpace_ge (f := fun y : EuclideanSpace ℝ (Fin 2) => y 0)
          ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0).contractibleSpace ⟨0, le_refl (0 : ℝ)⟩ :)
      exact e.contractibleSpace
  change SimplyConnectedSpace S
  infer_instance

/-- A point on the circle of radius `π` about a lowest point of the sine on the axis is off all
lenses. -/
theorem mem_lensCompl_of_sq_add_sq_eq (n : ℤ) {x y : ℝ}
    (h : (x - (-(Real.pi / 2) + n * (2 * Real.pi))) ^ 2 + y ^ 2 = Real.pi ^ 2) :
    (x, y) ∈ lensCompl := by
  by_contra hmem
  simp only [lensCompl, mem_ofPred_eq, not_or, not_lt] at hmem
  obtain ⟨h0, hsin⟩ := hmem
  set d := x - (-(Real.pi / 2) + n * (2 * Real.pi)) with hd
  have hsd : Real.sin x = -Real.cos d := by
    have : x = (d - Real.pi / 2) + n * (2 * Real.pi) := by rw [hd]; ring
    rw [this, Real.sin_add_int_mul_two_pi, Real.sin_sub_pi_div_two]
  have hy : y ^ 2 ≤ 1 := by
    have := Real.neg_one_le_sin x
    nlinarith
  have hπ := Real.two_le_pi
  have hd2 : (Real.pi / 2) ^ 2 < d ^ 2 := by nlinarith
  have hdπ : |d| ≤ Real.pi := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg y]) Real.pi_pos.le
  have hdl : Real.pi / 2 < |d| := by
    rw [← sq_abs d] at hd2
    exact lt_of_pow_lt_pow_left₀ 2 (abs_nonneg d) hd2
  have hcos : Real.cos d < 0 := by
    rw [← Real.cos_abs]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt hdl (by linarith)
  linarith [h0, hsin]

/-- The lowest points of the sine on the axis lie in lenses. -/
theorem notMem_lensCompl (n : ℤ) :
    ((-(Real.pi / 2) + n * (2 * Real.pi), 0) : ℝ × ℝ) ∉ lensCompl := by
  simp [lensCompl, Real.sin_add_int_mul_two_pi]

/-- The region above the graph of a continuous function is a plane. -/
noncomputable def shearAbove (g : C(ℝ, ℝ)) : {p : ℝ × ℝ // g p.1 < p.2} ≃ₜ ℝ × ℝ where
  toFun p := (p.1.1, Real.log (p.1.2 - g p.1.1))
  invFun q := ⟨(q.1, g q.1 + Real.exp q.2), lt_add_of_pos_right _ (Real.exp_pos _)⟩
  left_inv p := Subtype.ext (Prod.ext rfl (by
    change g p.1.1 + Real.exp (Real.log (p.1.2 - g p.1.1)) = p.1.2
    rw [Real.exp_log (sub_pos.2 p.2)]
    ring))
  right_inv q := by simp [Real.log_exp]
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
    (Continuous.log (by fun_prop) fun p => (sub_pos.2 p.2).ne')
  continuous_invFun := by fun_prop

/-- The plane less the lenses is the union of two open subsets homeomorphic to the plane: the upper
half-plane and the region below the graph of the sine. -/
theorem exists_two_plane_cover_lensCompl :
    ∃ U : Fin 2 → TopologicalSpace.Opens lensCompl, (⨆ i, U i) = ⊤ ∧
      ∀ i, Nonempty ((U i : Set lensCompl) ≃ₜ EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨![⟨{p | 0 < p.1.2}, isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)⟩,
      ⟨{p | p.1.2 < Real.sin p.1.1}, isOpen_lt (continuous_snd.comp continuous_subtype_val)
        (Real.continuous_sin.comp (continuous_fst.comp continuous_subtype_val))⟩],
    top_unique fun p _ => TopologicalSpace.Opens.mem_iSup.2 ?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · rcases p.2 with hp | hp
    exacts [⟨0, hp⟩, ⟨1, hp⟩]
  · let c : {p : lensCompl // (0 : ℝ) < p.1.2} ≃ₜ
        {p : ℝ × ℝ // (ContinuousMap.const ℝ (0 : ℝ)) p.1 < p.2} :=
      { toFun := fun p => ⟨p.1.1, p.2⟩
        invFun := fun p => ⟨⟨p.1, Or.inl p.2⟩, p.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact ⟨(c.trans (shearAbove _)).trans euclideanTwoHomeo.symm⟩
  · let c : {p : lensCompl // p.1.2 < Real.sin p.1.1} ≃ₜ
        {p : ℝ × ℝ // (⟨fun x => -Real.sin x, by fun_prop⟩ : C(ℝ, ℝ)) p.1 < p.2} :=
      { toFun := fun p => ⟨(p.1.1.1, -p.1.1.2), neg_lt_neg p.2⟩
        invFun := fun p => ⟨⟨(p.1.1, -p.1.2), Or.inr (neg_lt.1 p.2)⟩, neg_lt.1 p.2⟩
        left_inv := fun p => by ext <;> simp
        right_inv := fun p => by ext <;> simp }
    exact ⟨(c.trans (shearAbove _)).trans euclideanTwoHomeo.symm⟩

/-- **No finite good cover.** The plane less the lenses has no finite cover by open sets
homeomorphic to the plane or the half-plane, all of whose non-empty finite intersections are
homeomorphic to one of the two. -/
theorem not_exists_finite_good_cover_lensCompl :
    ¬ ∃ (m : ℕ) (U : Fin m → TopologicalSpace.Opens lensCompl), (⨆ i, U i) = ⊤ ∧
      ∀ t : Finset (Fin m), t.Nonempty → (⋂ i ∈ t, (U i : Set lensCompl)).Nonempty →
        Nonempty ((⋂ i ∈ t, (U i : Set lensCompl) : Set lensCompl) ≃ₜ
            EuclideanSpace ℝ (Fin 2)) ∨
          Nonempty ((⋂ i ∈ t, (U i : Set lensCompl) : Set lensCompl) ≃ₜ EuclideanHalfSpace 2) := by
  rintro ⟨m, U, hU, hint⟩
  have hpiece : ∀ t : Finset (Fin m), t.Nonempty → (⋂ i ∈ t, (U i : Set lensCompl)).Nonempty →
      IsSimplyConnected (⋂ i ∈ t, (U i : Set lensCompl)) := fun t ht hne =>
    isSimplyConnected_of_nonempty_homeomorph _ (hint t ht hne)
  obtain ⟨K, hK, hloops⟩ := Topology.exists_isCompact_forall_map_homotopic_refl
    (fun i => (U i : Set lensCompl)) (fun i => (U i).isOpen)
    (eq_univ_of_forall fun x => mem_iUnion.2 (TopologicalSpace.Opens.mem_iSup.1
      (hU ▸ TopologicalSpace.Opens.mem_top x : x ∈ ⨆ i, U i)))
    (fun i hi => by
      simpa using hpiece {i} (Finset.singleton_nonempty i) (by simpa using hi))
    (fun i j hij => by
      have h := hpiece {i, j} (Finset.insert_nonempty _ _) (by simpa using hij)
      simpa using h.isPathConnected)
  obtain ⟨R, hR⟩ : ∃ R, ∀ p ∈ K, p.1.1 ≤ R :=
    (hK.image (continuous_fst.comp continuous_subtype_val)).bddAbove.imp
      fun R hR p hp => hR (mem_image_of_mem _ hp)
  obtain ⟨n, hn⟩ := exists_int_gt ((R + 1 + Real.pi + Real.pi / 2) / (2 * Real.pi))
  rw [div_lt_iff₀ (by positivity)] at hn
  set a : ℝ := -(Real.pi / 2) + n * (2 * Real.pi) with ha
  let lam : lensCompl → ℝ := fun p => max 0 (min 1 (p.1.1 - (a - Real.pi - 1)))
  let g : lensCompl → ℂ := fun p =>
    lam p • ((p.1.1 : ℂ) - a + p.1.2 * Complex.I) + (1 - lam p) • (-1 : ℂ)
  have hg : ∀ p, g p ≠ 0 := by
    intro p hp
    have hre : lam p * (p.1.1 - a) - (1 - lam p) = 0 := by
      have := congrArg Complex.re hp
      simp [g] at this
      linarith
    have him : lam p * p.1.2 = 0 := by
      have := congrArg Complex.im hp
      simpa [g] using this
    rcases le_or_gt (a - Real.pi) p.1.1 with h | h
    · have h1 : lam p = 1 := by
        simp only [lam]
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      rw [h1] at hre him
      exact notMem_lensCompl n ((show p.1 = (a, 0) from
        Prod.ext (by linarith) (by simpa using him)) ▸ p.2)
    · have h0 : 0 ≤ lam p := le_max_left _ _
      have h1 : lam p ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have := mul_nonpos_of_nonneg_of_nonpos h0 (show p.1.1 - a + 1 ≤ 0 by
        linarith [Real.two_le_pi])
      nlinarith [Real.two_le_pi]
  have hgc : Continuous g := by fun_prop
  let f : C(lensCompl, {z : ℂ // z ≠ 0}) := ⟨fun p => ⟨g p, hg p⟩, hgc.subtype_mk _⟩
  have hfK : ∀ p ∈ K, f p = ⟨-1, by norm_num⟩ := by
    intro p hp
    refine Subtype.ext ?_
    have hl : lam p = 0 := by
      simp only [lam]
      exact max_eq_left ((min_le_right _ _).trans (by linarith [hR p hp]))
    simp [f, g, hl]
  -- the loop round the lens
  let c : I → lensCompl := fun t =>
    ⟨(a + Real.pi * Real.cos (2 * Real.pi * t), Real.pi * Real.sin (2 * Real.pi * t)),
      mem_lensCompl_of_sq_add_sq_eq n (by
        rw [← ha]
        linear_combination Real.pi ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * (t : ℝ)))⟩
  have hc : Continuous c := by fun_prop
  let q : Path (c 0) (c 0) :=
    { toFun := c
      continuous_toFun := hc
      source' := rfl
      target' := Subtype.ext (by simp [c]) }
  obtain ⟨hhom⟩ := hloops f ⟨-1, by norm_num⟩ hfK (c 0) q
  -- its image winds once
  have hcov := Complex.isCoveringMap_exp
  let L : I → ℂ := fun t => Real.log Real.pi + (2 * Real.pi * t : ℝ) * Complex.I
  have hL : ∀ t, (⟨Complex.exp (L t), Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) = f (c t) := by
    intro t
    refine Subtype.ext ?_
    have hl : lam (c t) = 1 := by
      simp only [lam, c]
      have := Real.neg_one_le_cos (2 * Real.pi * t)
      rw [min_eq_left (by nlinarith [Real.pi_pos]), max_eq_right zero_le_one]
    change Complex.exp (L t) = g (c t)
    simp only [g, hl, L, Complex.exp_add, Complex.exp_mul_I, one_smul, sub_self, zero_smul,
      add_zero]
    rw [← Complex.ofReal_exp, Real.exp_log Real.pi_pos, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [c]
    push_cast
    ring
  have hLc : Continuous L := by fun_prop
  have h₀ : (q.map f.continuous).toContinuousMap 0 =
      (fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : {z : ℂ // z ≠ 0})) (L 0) :=
    (hL 0).symm
  have key := IsCoveringMap.liftPath_apply_one_eq_of_homotopicRel hcov (γ₀ := (q.map f.continuous).toContinuousMap)
    (γ₁ := (Path.refl (f (c 0))).toContinuousMap) ⟨hhom⟩ (L 0) h₀ (hL 0).symm
  have e₀ : (L : I → ℂ) = hcov.liftPath (q.map f.continuous).toContinuousMap (L 0) h₀ :=
    (hcov.eq_liftPath_iff h₀).2 ⟨hLc, funext hL, rfl⟩
  have e₁ : hcov.liftPath (Path.refl (f (c 0))).toContinuousMap (L 0) (hL 0).symm =
      ContinuousMap.const I (L 0) := hcov.liftPath_const (hL 0).symm
  rw [← congrFun e₀ 1, e₁] at key
  have := congrArg Complex.im key
  simp [L, Real.pi_ne_zero] at this

/-- The plane less the lenses, as an open subset of the plane as a surface. -/
def Surface.lenses (s : Bool) : TopologicalSpace.Opens (Surface.plane.{u} s) :=
  ⟨Surface.planeHomeo s ⁻¹' lensCompl, isOpen_lensCompl.preimage (Surface.planeHomeo s).continuous⟩

/-- The surface has the space of the plane less the lenses. -/
theorem Surface.nonempty_homeomorph_lenses (s : Bool) :
    Nonempty ((Surface.plane.{u} s).restrict (Surface.lenses s) ≃ₜ lensCompl) :=
  ⟨(Surface.planeHomeo s).subtype fun _ => Iff.rfl⟩

end FactorizationHomology
