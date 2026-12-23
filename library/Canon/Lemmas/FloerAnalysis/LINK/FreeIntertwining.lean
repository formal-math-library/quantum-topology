/-
The projection at a crossing carries the path of a free neck model to that of the diagram.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreePairCurve
import Canon.Lemmas.FloerAnalysis.LINK.FreeProjectionDeriv
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.StabPathHolomorphic
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckHolomorphic

/-!
# The projection intertwines the paths

For `ρ = t ^ 10`: where one point is inside `‖ζ‖ < ρ`, the others outside `‖ζ‖ ≤ 2 ρ`, and the
cut-off at it is one or the old path is `i` at the others, and where two points are in the unit
disc with product of the order of `t ^ 40` and the others with the centre form a tuple of `O`, the
projection carries the path of the model to that of the diagram and the coordinate of the inner
point, or the product and the sum of the two, to multiplication by `i`.

## Main results

* `FloerAnalysis.Link.IsFreeNeckModel.intertwines_inner`: one point near the centre.
* `FloerAnalysis.Link.IsFreeNeckModel.intertwines_pair`: two points in the disc.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open GLUA (mapDeriv valueDeriv)
open GLUB (flatPath)

section Coordinates

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {c : BoundaryCoordinates X 1} {d : ℕ} {β : ℝ → ℝ} {ρ : ℝ}

/-- A map that is holomorphic at a point has a derivative there commuting with `i`. -/
theorem mapDeriv_smul_I {n : ℕ} {π : SymmetricProductSpace X (d + 1) → SymmetricProductSpace X n}
    {y : SymmetricProductSpace X (d + 1)}
    (hπ : MDifferentiableAt 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin n → ℂ) π y) (v : Fin (d + 1) → ℂ) :
    mapDeriv (e := n) π y (Complex.I • v) = Complex.I • mapDeriv (e := n) π y v :=
  Stab.mfderiv_smul_I_of_mdifferentiableAt hπ v

/-- A function that is holomorphic at a point has a derivative there commuting with `i`. -/
theorem valueDeriv_smul_I {F : SymmetricProductSpace X (d + 1) → ℂ}
    {y : SymmetricProductSpace X (d + 1)}
    (hF : MDifferentiableAt 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ) F y) (v : Fin (d + 1) → ℂ) :
    valueDeriv F y (Complex.I • v) = Complex.I * valueDeriv F y v :=
  Stab.mfderiv_smul_I_of_mdifferentiableAt hF v

omit [RiemannSurface X] [Nonempty X] in
/-- Two entries of an ordered tuple read in the coordinate. -/
theorem hasMFDerivAt_coordPair {p : Fin (d + 1) → X} {i j : Fin (d + 1)}
    (hi : p i ∈ (c.coord 0).source) (hj : p j ∈ (c.coord 0).source) :
    HasMFDerivAt (ModelWithCorners.pi fun _ : Fin (d + 1) => 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ)
      (fun p : Fin (d + 1) → X => (c.coord 0 (p i), c.coord 0 (p j))) p
      (((Stab.planeDeriv (c.coord 0) (p i) : ℂ →L[ℝ] ℂ).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℂ) i)).prod
        ((Stab.planeDeriv (c.coord 0) (p j) : ℂ →L[ℝ] ℂ).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℂ) j))) := by
  have hcoord : ∀ k, p k ∈ (c.coord 0).source →
      HasMFDerivAt (ModelWithCorners.pi fun _ : Fin (d + 1) => 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ)
        (fun p : Fin (d + 1) → X => c.coord 0 (p k)) p
        ((Stab.planeDeriv (c.coord 0) (p k) : ℂ →L[ℝ] ℂ).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℂ) k)) := fun k hk =>
    ((((contMDiffOn_of_mem_maximalAtlas (mem_maximalAtlas_real (c.coord_mem 0))).contMDiffAt
      ((c.coord 0).open_source.mem_nhds hk)).mdifferentiableAt
        (show (∞ : WithTop ℕ∞) ≠ 0 by simp)).hasMFDerivAt).comp p (Stab.hasMFDerivAt_apply k p)
  have hd : HasMFDerivAt (ModelWithCorners.pi fun _ : Fin (d + 1) => 𝓘(ℝ, ℂ))
      (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (fun p : Fin (d + 1) → X => (c.coord 0 (p i), c.coord 0 (p j))) p _ :=
    (hcoord i hi).prodMk (hcoord j hj)
  rw [← modelWithCornersSelf_prod] at hd
  exact hd

/-- The quotient map is differentiable over the reals. -/
theorem mdifferentiableAt_mk_real {n : ℕ} (p : Fin n → X) :
    MDifferentiableAt (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin n → ℂ)
      (SymmetricProductSpace.mk : (Fin n → X) → SymmetricProductSpace X n) p :=
  (contMDiff_mk_real (S := X) (d := n) p).mdifferentiableAt (by simp)

/-- The derivative of a function of two entries of an ordered tuple. -/
theorem valueDeriv_mkDeriv {F : SymmetricProductSpace X (d + 1) → ℂ} {G : ℂ × ℂ → ℂ}
    {p : Fin (d + 1) → X} {i j : Fin (d + 1)}
    (hi : p i ∈ (c.coord 0).source) (hj : p j ∈ (c.coord 0).source)
    (hF : MDifferentiableAt 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, ℂ) F (SymmetricProductSpace.mk p))
    (hG : DifferentiableAt ℝ G (c.coord 0 (p i), c.coord 0 (p j)))
    (hev : (fun q => F (SymmetricProductSpace.mk q)) =ᶠ[𝓝 p]
      fun q => G (c.coord 0 (q i), c.coord 0 (q j))) (v : Fin (d + 1) → ℂ) :
    valueDeriv F (SymmetricProductSpace.mk p) (mkDeriv p v) =
      fderiv ℝ G (c.coord 0 (p i), c.coord 0 (p j))
        (Stab.planeDeriv (c.coord 0) (p i) (v i), Stab.planeDeriv (c.coord 0) (p j) (v j)) := by
  have h1 := mfderiv_comp p hF (mdifferentiableAt_mk_real p)
  have h2 := (hG.hasFDerivAt.hasMFDerivAt.comp p (hasMFDerivAt_coordPair hi hj)).mfderiv
  have h3 := (DFunLike.congr_fun h1 v).symm
  have hev' : F ∘ SymmetricProductSpace.mk =ᶠ[𝓝 p]
      G ∘ fun q : Fin (d + 1) → X => (c.coord 0 (q i), c.coord 0 (q j)) := hev
  rw [hev'.mfderiv_eq, h2] at h3
  exact h3

omit [RiemannSurface X] [Nonempty X] in
/-- A point of the coordinate of norm at most `r` is in the closure of the disc. -/
theorem mem_closure_coordDisc {r : ℝ} (hr : 0 < r) (hc : closedBall (0 : ℂ) r ⊆ (c.coord 0).target)
    {a : X} (ha : a ∈ (c.coord 0).source) (hle : ‖c.coord 0 a‖ ≤ r) :
    a ∈ closure (coordDisc c r) := by
  have h := mem_closure_image (s := ball (0 : ℂ) r)
    ((c.coord 0).continuousAt_symm (hc (mem_closedBall_zero_iff.2 hle)))
    (by rw [closure_ball (0 : ℂ) hr.ne']; exact mem_closedBall_zero_iff.2 hle)
  rw [(c.coord 0).left_inv ha] at h
  refine closure_mono ?_ h
  rintro _ ⟨z, hz, rfl⟩
  have hzt := hc (ball_subset_closedBall hz)
  exact ⟨(c.coord 0).map_target hzt, by rw [mem_preimage, (c.coord 0).right_inv hzt]; exact hz⟩

omit [RiemannSurface X] [Nonempty X] in
/-- The sum is differentiable. -/
theorem differentiableAt_pairSum (hρ : 0 < ρ) (hβ : ContDiff ℝ ∞ β) (h1 : ∀ r ≤ ρ, β r = 1)
    (q : ℂ × ℂ) : DifferentiableAt ℝ (fun q : ℂ × ℂ => pairSum β {q.1, q.2}) q := by
  have hb := (contDiff_cutoff_norm hβ hρ h1).differentiable (by simp)
  simp only [pairSum_pair]
  exact ((Complex.ofRealCLM.differentiableAt.comp q ((hb q.2).comp q differentiableAt_snd)).mul
    differentiableAt_fst).add
    ((Complex.ofRealCLM.differentiableAt.comp q ((hb q.1).comp q differentiableAt_fst)).mul
      differentiableAt_snd)

omit [RiemannSurface X] [Nonempty X] [ChartedSpace ℂ X] in
/-- An ordered tuple with exactly two entries in the disc splits off the pair. -/
theorem points_mk_pair {p : Fin (d + 1) → X} {i j : Fin (d + 1)} (hij : i ≠ j) :
    ∃ n₀, j.succAbove n₀ = i ∧ points (SymmetricProductSpace.mk p) = ({p i, p j} : Multiset X) +
      (Finset.univ.erase n₀).val.map fun n => p (j.succAbove n) := by
  classical
  obtain ⟨n₀, hn₀⟩ := Fin.exists_succAbove_eq hij
  refine ⟨n₀, hn₀, ?_⟩
  rw [points_mk, ← Fin.univ_val_map, Fin.univ_succAbove d j, Finset.cons_val, Multiset.map_cons,
    Finset.map_val, Multiset.map_map, ← Finset.insert_erase (Finset.mem_univ n₀),
    Finset.insert_val_of_notMem (Finset.notMem_erase n₀ _), Multiset.map_cons]
  simp only [Fin.succAboveEmb_apply, Function.comp_apply, hn₀, Finset.erase_insert_eq_erase]
  simp [Multiset.cons_swap]

omit [RiemannSurface X] in
/-- The projection of an ordered tuple with the two entries `i`, `j` in the disc. -/
theorem freeProjection_mk {p : Fin (d + 1) → X} {i j : Fin (d + 1)} (hij : i ≠ j)
    (hi : p i ∈ coordDisc c 1) (hj : p j ∈ coordDisc c 1)
    (hout : ∀ n, n ≠ i → n ≠ j → p n ∉ coordDisc c 1) :
    freeProjection c β ρ (SymmetricProductSpace.mk p) = SymmetricProductSpace.mk (fun n =>
        if j.succAbove n = i then (c.coord 0).symm (pairSum β {c.coord 0 (p i), c.coord 0 (p j)})
        else p (j.succAbove n)) ∧
      discValues c 1 (SymmetricProductSpace.mk p) = {c.coord 0 (p i), c.coord 0 (p j)} := by
  classical
  obtain ⟨n₀, hn₀, hp⟩ := points_mk_pair (p := p) hij
  have hr : ∀ x ∈ (Finset.univ.erase n₀).val.map fun n => p (j.succAbove n),
      x ∉ coordDisc c 1 := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Multiset.mem_map.1 hx
    exact hout _ (fun e => Finset.ne_of_mem_erase (Finset.mem_def.2 hn)
      (Fin.succAbove_right_injective (e.trans hn₀.symm))) (Fin.succAbove_ne j n)
  obtain ⟨h1, h2⟩ := points_freeProjection_of_pair (β := β) (ρ := ρ) hp hi hj hr
  refine ⟨SymmetricProductSpace.ext ?_, h2⟩
  rw [h1, points_mk, ← Fin.univ_val_map]
  conv_rhs => rw [← Finset.insert_erase (Finset.mem_univ n₀),
    Finset.insert_val_of_notMem (Finset.notMem_erase n₀ _), Multiset.map_cons, if_pos hn₀]
  refine congrArg _ (Multiset.map_congr rfl fun n hn => (if_neg fun e =>
    Finset.ne_of_mem_erase (Finset.mem_def.2 hn)
      (Fin.succAbove_right_injective (e.trans hn₀.symm))).symm)

omit [RiemannSurface X] [Nonempty X] in
/-- Near an ordered tuple of the first region the same two entries stay in the disc. -/
theorem eventually_pair {p : Fin (d + 1) → X} {i j : Fin (d + 1)}
    (hi : p i ∈ coordDisc c 1) (hj : p j ∈ coordDisc c 1)
    (hout : ∀ n, n ≠ i → n ≠ j → p n ∈ (closure (coordDisc c 2))ᶜ) :
    ∀ᶠ q in 𝓝 p, q i ∈ coordDisc c 1 ∧ q j ∈ coordDisc c 1 ∧
      ∀ n, n ≠ i → n ≠ j → q n ∉ coordDisc c 1 := by
  refine ((continuous_apply i).continuousAt.eventually_mem
    ((isOpen_coordDisc c 1).mem_nhds hi)).and
    (((continuous_apply j).continuousAt.eventually_mem ((isOpen_coordDisc c 1).mem_nhds hj)).and
      (eventually_all.2 fun n => ?_))
  by_cases hn : n = i ∨ n = j
  · exact Eventually.of_forall fun q h1 h2 => absurd hn (by tauto)
  · filter_upwards [(continuous_apply n).continuousAt.eventually_mem
      (isClosed_closure.isOpen_compl.mem_nhds (hout n (by tauto) (by tauto)))] with q hq _ _
    exact fun h => hq (subset_closure (coordDisc_mono c one_le_two h))

/-- The derivative of the projection at an ordered tuple of distinct points. -/
theorem mapDeriv_freeProjection_mkDeriv (hρ : 0 < ρ) (hρ' : 2 * ρ ≤ 1) (hβ : ContDiff ℝ ∞ β)
    (h1 : ∀ r ≤ ρ, β r = 1) (h0 : ∀ r, 2 * ρ ≤ r → β r = 0)
    {p : Fin (d + 1) → X} {i j : Fin (d + 1)} (hij : i ≠ j) (hi : p i ∈ coordDisc c 1)
    (hj : p j ∈ coordDisc c 1) (hout : ∀ n, n ≠ i → n ≠ j → p n ∈ (closure (coordDisc c 2))ᶜ)
    (hy : SymmetricProductSpace.mk p ∈ pairRegion c β ρ)
    (hZ : pairSum β {c.coord 0 (p i), c.coord 0 (p j)} ∈ (c.coord 0).target)
    (v : Fin (d + 1) → ℂ) :
    mapDeriv (e := d) (freeProjection c β ρ) (SymmetricProductSpace.mk p) (mkDeriv p v) =
      mkDeriv (fun n => if j.succAbove n = i then
          (c.coord 0).symm (pairSum β {c.coord 0 (p i), c.coord 0 (p j)})
        else p (j.succAbove n))
        (fun n => if j.succAbove n = i then
          Stab.planeDeriv (c.coord 0).symm (pairSum β {c.coord 0 (p i), c.coord 0 (p j)})
            (fderiv ℝ (fun q : ℂ × ℂ => pairSum β {q.1, q.2}) (c.coord 0 (p i), c.coord 0 (p j))
              (Stab.planeDeriv (c.coord 0) (p i) (v i), Stab.planeDeriv (c.coord 0) (p j) (v j)))
        else v (j.succAbove n)) := by
  classical
  set G : ℂ × ℂ → ℂ := fun q => pairSum β {q.1, q.2}
  set T : (Fin (d + 1) → X) → Fin d → X := fun q n => if j.succAbove n = i then
    (c.coord 0).symm (G (c.coord 0 (q i), c.coord 0 (q j))) else q (j.succAbove n)
  set D : (Fin (d + 1) → ℂ) →L[ℝ] (Fin d → ℂ) := ContinuousLinearMap.pi fun n =>
    if j.succAbove n = i then
      (Stab.planeDeriv (c.coord 0).symm (G (c.coord 0 (p i), c.coord 0 (p j))) : ℂ →L[ℝ] ℂ).comp
        ((fderiv ℝ G (c.coord 0 (p i), c.coord 0 (p j))).comp
          (((Stab.planeDeriv (c.coord 0) (p i) : ℂ →L[ℝ] ℂ).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℂ) i)).prod
            ((Stab.planeDeriv (c.coord 0) (p j) : ℂ →L[ℝ] ℂ).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℂ) j))))
    else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℂ) (j.succAbove n)
  have hT : HasMFDerivAt (ModelWithCorners.pi fun _ : Fin (d + 1) => 𝓘(ℝ, ℂ))
      (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) T p D := by
    refine Stab.hasMFDerivAt_pi_iff.2 fun n => ?_
    by_cases hn : j.succAbove n = i
    · have hfun : (fun q => T q n) = (c.coord 0).symm ∘ G ∘
          fun q : Fin (d + 1) → X => (c.coord 0 (q i), c.coord 0 (q j)) := by
        funext q
        simp [T, hn]
      have hD : (ContinuousLinearMap.proj n).comp D =
          (Stab.planeDeriv (c.coord 0).symm (G (c.coord 0 (p i), c.coord 0 (p j))) : ℂ →L[ℝ] ℂ).comp
            ((fderiv ℝ G (c.coord 0 (p i), c.coord 0 (p j))).comp
              (((Stab.planeDeriv (c.coord 0) (p i) : ℂ →L[ℝ] ℂ).comp
                  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℂ) i)).prod
                ((Stab.planeDeriv (c.coord 0) (p j) : ℂ →L[ℝ] ℂ).comp
                  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℂ) j)))) := by
        ext w
        simp [D, hn]
      rw [hfun, hD]
      exact ((((contMDiffOn_symm_of_mem_maximalAtlas (mem_maximalAtlas_real
        (c.coord_mem 0))).contMDiffAt ((c.coord 0).open_target.mem_nhds hZ)).mdifferentiableAt
          (show (∞ : WithTop ℕ∞) ≠ 0 by simp)).hasMFDerivAt).comp p
        (((differentiableAt_pairSum hρ hβ h1 _).hasFDerivAt.hasMFDerivAt).comp p
          (hasMFDerivAt_coordPair hi.1 hj.1))
    · have hfun : (fun q => T q n) = fun q : Fin (d + 1) → X => q (j.succAbove n) := by
        funext q
        simp [T, hn]
      have hD : (ContinuousLinearMap.proj n).comp D =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℂ) (j.succAbove n) := by
        ext w
        simp [D, hn]
      rw [hfun, hD]
      exact Stab.hasMFDerivAt_apply _ p
  have hπ : MDifferentiableAt 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin d → ℂ) (freeProjection c β ρ)
      (SymmetricProductSpace.mk p) :=
    ((contMDiffOn_freeProjection hρ hρ' hβ h1 h0).contMDiffAt
      (((isOpen_pairRegion hβ hρ h1).union isOpen_innerRegion).mem_nhds (Or.inl hy))
      ).mdifferentiableAt (by simp)
  have hev : freeProjection c β ρ ∘ SymmetricProductSpace.mk =ᶠ[𝓝 p]
      SymmetricProductSpace.mk ∘ T := by
    filter_upwards [eventually_pair hi hj hout] with q hq
    exact (freeProjection_mk hij hq.1 hq.2.1 hq.2.2).1
  have h2 := (DFunLike.congr_fun (mfderiv_comp p hπ (mdifferentiableAt_mk_real p)) v).symm
  rw [hev.mfderiv_eq, ((mdifferentiableAt_mk_real (T p)).hasMFDerivAt.comp p hT).mfderiv] at h2
  refine h2.trans (congrArg (mkDeriv (T p)) (funext fun n => ?_))
  by_cases hn : j.succAbove n = i
  · simp only [D]; erw [ContinuousLinearMap.pi_apply]; rw [if_pos hn, if_pos hn]; rfl
  · simp only [D]; erw [ContinuousLinearMap.pi_apply]; rw [if_neg hn, if_neg hn]; rfl

omit [RiemannSurface X] in
/-- The points of a value of the chart of the inner region. -/
theorem points_splitChart_coordOuter {r : ℝ} (x : SymmetricProductSpace X d) (e : X) :
    points (Stab.splitChart (d := d) (coordOuter c r) (isOpen_coordDisc c r)
      (disjoint_coordOuter_coordDisc c r) (x, e)) = e ::ₘ points x := by
  rw [Stab.splitChart_apply, points_appendPoint, points_map]
  simp [coordOuter]

/-- The derivatives of the projection and of the inner coordinate in the chart of the inner
region. -/
theorem deriv_freeProjection_splitChart (hρ : 0 < ρ) (hρ' : 2 * ρ ≤ 1) (hβ : ContDiff ℝ ∞ β)
    (h1 : ∀ r ≤ ρ, β r = 1) (h0 : ∀ r, 2 * ρ ≤ r → β r = 0) {x : SymmetricProductSpace X d}
    {e : X}
    (hq : (x, e) ∈ (Stab.splitChart (d := d) (coordOuter c (2 * ρ)) (isOpen_coordDisc c (2 * ρ))
      (disjoint_coordOuter_coordDisc c _)).source)
    (hy : Stab.splitChart (d := d) (coordOuter c (2 * ρ)) (isOpen_coordDisc c (2 * ρ))
      (disjoint_coordOuter_coordDisc c _) (x, e) ∈ innerRegion c ρ)
    (he : e ∈ coordDisc c ρ) (v : Fin d → ℂ) (σ : ℂ) :
    mapDeriv (e := d) (freeProjection c β ρ)
        (Stab.splitChart (d := d) (coordOuter c (2 * ρ)) (isOpen_coordDisc c (2 * ρ))
          (disjoint_coordOuter_coordDisc c _) (x, e))
        (Stab.splitDeriv (d := d) (coordOuter c (2 * ρ)) (isOpen_coordDisc c (2 * ρ))
          (disjoint_coordOuter_coordDisc c _) (x, e) (v, σ)) = v ∧
      valueDeriv (innerValue c ρ)
        (Stab.splitChart (d := d) (coordOuter c (2 * ρ)) (isOpen_coordDisc c (2 * ρ))
          (disjoint_coordOuter_coordDisc c _) (x, e))
        (Stab.splitDeriv (d := d) (coordOuter c (2 * ρ)) (isOpen_coordDisc c (2 * ρ))
          (disjoint_coordOuter_coordDisc c _) (x, e) (v, σ)) =
        Stab.planeDeriv (c.coord 0) e σ := by
  set Θ := Stab.splitChart (d := d) (coordOuter c (2 * ρ)) (isOpen_coordDisc c (2 * ρ))
    (disjoint_coordOuter_coordDisc c _)
  obtain ⟨hsm, hsm'⟩ := contMDiffOn_coordOuter c (2 * ρ)
  have hmem : ∀ᶠ q in 𝓝 (x, e), q ∈ Θ.source ∧ Θ q ∈ innerRegion c ρ :=
    (Θ.open_source.eventually_mem hq).and
      ((Θ.continuousAt hq).eventually_mem (isOpen_innerRegion.mem_nhds hy))
  have hΘd : MDifferentiableAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ))
      𝓘(ℝ, Fin (d + 1) → ℂ) Θ (x, e) :=
    ((Stab.contMDiffOn_splitChart _ _ _ hsm hsm').contMDiffAt
      (Θ.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  refine ⟨?_, ?_⟩
  · have hπd : MDifferentiableAt 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin d → ℂ)
        (freeProjection c β ρ) (Θ (x, e)) :=
      ((contMDiffOn_freeProjection hρ hρ' hβ h1 h0).contMDiffAt
        (((isOpen_pairRegion hβ hρ h1).union isOpen_innerRegion).mem_nhds
          (Or.inr hy))).mdifferentiableAt (by simp)
    have hev : freeProjection c β ρ ∘ Θ =ᶠ[𝓝 (x, e)] Prod.fst := by
      filter_upwards [hmem] with q hq'
      exact (freeProjection_of_inner hρ' h1 h0 hq'.2).trans
        (congrArg Prod.fst (Θ.left_inv hq'.1))
    have h2 := (DFunLike.congr_fun (mfderiv_comp (x, e) hπd hΘd) (v, σ)).symm
    rw [hev.mfderiv_eq, mfderiv_fst] at h2
    exact h2
  · have hFd : MDifferentiableAt 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, ℂ) (innerValue c ρ)
        (Θ (x, e)) :=
      (contMDiffOn_innerValue.contMDiffAt (isOpen_innerRegion.mem_nhds hy)).mdifferentiableAt
        (by simp)
    have hev : innerValue c ρ ∘ Θ =ᶠ[𝓝 (x, e)] c.coord 0 ∘ Prod.snd := by
      filter_upwards [hmem] with q hq'
      exact congrArg (fun q => c.coord 0 q.2) (Θ.left_inv hq'.1)
    have hcd : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (c.coord 0) e
        (Stab.planeDeriv (c.coord 0) e) :=
      (((contMDiffOn_of_mem_maximalAtlas (mem_maximalAtlas_real (c.coord_mem 0))).contMDiffAt
        ((c.coord 0).open_source.mem_nhds he.1)).mdifferentiableAt
          (show (∞ : WithTop ℕ∞) ≠ 0 by simp)).hasMFDerivAt
    have h2 := (DFunLike.congr_fun (mfderiv_comp (x, e) hFd hΘd) (v, σ)).symm
    rw [hev.mfderiv_eq, (hcd.comp (f := Prod.snd) (x, e) (hasMFDerivAt_snd (x, e))).mfderiv] at h2
    exact h2

end Coordinates

variable {k : ℕ} {P : LinkPointed k} {A : AnalyticData P.D} {J : P.Path} {j₀ : Fin k}
  {S : FreeSetup P A J j₀} {τ η t : ℝ}
  {O O' : Set (SymmetricProductSpace P.D.Surface P.D.d)} {h : IsFreeScale τ (t ^ 40)}
  {χ : P.D.Surface → ℝ} {β : ℝ → ℝ}
  {A' : AnalyticData (freePairData S.target S.disjoint h).addPair}
  {J' : EndomorphismPath 𝓘(ℝ, Fin (P.D.d + 1) → ℂ)
    (SymmetricProductSpace P.D.Surface (P.D.d + 1))}
  (hM : IsFreeNeckModel S τ η O O' t h χ β A' J') {s : ℝ}

/-- A tuple with a point in the disc of the coordinate sees the complex structure. -/
theorem FreeSetup.apply_eq_I (S : FreeSetup P A J j₀) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {x : SymmetricProductSpace P.D.Surface P.D.d}
    (hx : ∃ a ∈ points x, a ∈ (S.coord.coord 0).source) (v : Fin P.D.d → ℂ) :
    J s x v = Complex.I • v :=
  S.good.1.2.1 s hs x (S.mem_nearDiagonal x hx) v

include hM

/-- The radius of the inner region is below one half. -/
theorem IsFreeNeckModel.radius_facts :
    0 < t ^ 10 ∧ 2 * t ^ 10 ≤ 1 ∧ t ^ 10 < t ^ 6 := by
  have h0 := hM.pos
  refine ⟨pow_pos h0 10, ?_, pow_lt_pow_right_of_lt_one₀ h0 (by linarith [hM.lt_half])
    (by norm_num)⟩
  linarith [hM.zone_lt, pow_le_one₀ (n := 6) h0.le (by linarith [hM.lt_half] : t ≤ 1)]

/-- **Two points in the disc.** -/
theorem IsFreeNeckModel.intertwines_pair (hs : s ∈ Icc (0 : ℝ) 1)
    (hOnd : ∀ x ∈ O, (points x).Nodup) {y : SymmetricProductSpace P.D.Surface (P.D.d + 1)}
    (hy : y ∈ pairRegion S.coord β (t ^ 10))
    (hO : ∀ [DecidablePred (· ∉ coordDisc S.coord 1)],
      ∀ x : SymmetricProductSpace P.D.Surface P.D.d,
      points x = S.coord.point 0 ::ₘ (points y).filter (· ∉ coordDisc S.coord 1) → x ∈ O)
    {C₁ C₂ : ℝ} (hC₁ : 2 * t ≤ C₁) (hC₂ : t * C₂ ≤ 1)
    (hlo : C₁ * t ^ 40 ≤ ‖(discValues S.coord 1 y).prod‖)
    (hhi : ‖(discValues S.coord 1 y).prod‖ ≤ C₂ * t ^ 40) (w : Fin (P.D.d + 1) → ℂ) :
    mapDeriv (e := P.D.d) (freeProjection S.coord β (t ^ 10)) y (flatPath J' s y w) =
        flatPath J s (freeProjection S.coord β (t ^ 10) y)
          (mapDeriv (e := P.D.d) (freeProjection S.coord β (t ^ 10)) y w) ∧
      valueDeriv (fun y => (discValues S.coord 1 y).prod) y (flatPath J' s y w) =
        Complex.I * valueDeriv (fun y => (discValues S.coord 1 y).prod) y w ∧
      valueDeriv (fun y => pairSum β (discValues S.coord 1 y)) y (flatPath J' s y w) =
        Complex.I * valueDeriv (fun y => pairSum β (discValues S.coord 1 y)) y w := by
  classical
  obtain ⟨hρ, hρ', -⟩ := hM.radius_facts
  have hδ : t ^ 6 ≤ (1 : ℝ) := pow_le_one₀ hM.pos.le (by linarith [hM.lt_half])
  set c := S.coord
  obtain ⟨x, r, hyr, hr, hx, hn, hZ⟩ := id hy
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective y
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.1 (card_points x)
  have hrd : ∀ z ∈ r, z ∉ coordDisc c 1 := fun z hz h =>
    hr z hz (subset_closure (coordDisc_mono c one_le_two h))
  have hfil : (points (SymmetricProductSpace.mk p)).filter (· ∈ coordDisc c 1) = points x ∧
      (points (SymmetricProductSpace.mk p)).filter (· ∉ coordDisc c 1) = r := by
    rw [hyr, Multiset.filter_add, Multiset.filter_add, Multiset.filter_eq_self.2 hx,
      Multiset.filter_eq_nil.2 hrd, Multiset.filter_eq_nil.2 fun z hz => not_not.2 (hx z hz),
      Multiset.filter_eq_self.2 hrd]
    simp
  have hcount : (points (SymmetricProductSpace.mk p)).countP (· ∈ coordDisc c 1) = 2 := by
    rw [Multiset.countP_eq_card_filter, hfil.1, card_points]
  obtain ⟨i, j, hij, hi, hj, hout⟩ := exists_pair_mem hcount
  have hout2 : ∀ n, n ≠ i → n ≠ j → p n ∈ (closure (coordDisc c 2))ᶜ := fun n h1 h2 => by
    refine hr _ ?_
    rw [← hfil.2]
    exact Multiset.mem_filter.2 ⟨mem_points_mk.2 ⟨n, rfl⟩, hout n h1 h2⟩
  obtain ⟨hproj, hval⟩ := freeProjection_mk (β := β) (ρ := t ^ 10) hij hi hj hout
  have hZ' : pairSum β {c.coord 0 (p i), c.coord 0 (p j)} ∈ (c.coord 0).target := by
    rw [← hval, discValues, hfil.1]
    exact hZ
  set T : Fin P.D.d → P.D.Surface := fun n => if j.succAbove n = i then
    (c.coord 0).symm (pairSum β {c.coord 0 (p i), c.coord 0 (p j)}) else p (j.succAbove n)
  have hJI : ∀ u, flatPath J s (freeProjection c β (t ^ 10) (SymmetricProductSpace.mk p)) u =
      Complex.I • u := by
    intro u
    refine S.apply_eq_I hs ⟨_, ?_, (c.coord 0).map_target hZ'⟩ u
    obtain ⟨n₀, hn₀⟩ := Fin.exists_succAbove_eq hij
    rw [hproj]
    exact mem_points_mk.2 ⟨n₀, if_pos hn₀⟩
  by_cases hinj : Function.Injective p
  · -- distinct points: on ordered tuples
    obtain ⟨v, rfl⟩ := (bijective_mkDeriv hinj).2 w
    obtain ⟨u, hu⟩ := (bijective_mkDeriv hinj).2
      (J' s (SymmetricProductSpace.mk p) (mkDeriv p v))
    obtain ⟨hoth, hprod⟩ := hM.apply_pair hs hδ (by norm_num) hij hi hj hout hinj hu.symm
    have hprodval : ‖(discValues c 1 (SymmetricProductSpace.mk p)).prod‖ =
        ‖c.coord 0 (p i) * c.coord 0 (p j)‖ := by simp [hval]
    have hsum := hM.apply_pairSum hs hδ (by norm_num) hij hi hj hout hinj (fun z hz => hO z hz)
      hC₁ hC₂ (hprodval ▸ hlo) (hprodval ▸ hhi) hu.symm
    have hFd : ∀ (F : SymmetricProductSpace P.D.Surface (P.D.d + 1) → ℂ) (G : ℂ × ℂ → ℂ),
        MDifferentiableAt 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) 𝓘(ℝ, ℂ) F (SymmetricProductSpace.mk p) →
        DifferentiableAt ℝ G (c.coord 0 (p i), c.coord 0 (p j)) →
        (∀ q, q i ∈ coordDisc c 1 → q j ∈ coordDisc c 1 →
          (∀ n, n ≠ i → n ≠ j → q n ∉ coordDisc c 1) →
          F (SymmetricProductSpace.mk q) = G (c.coord 0 (q i), c.coord 0 (q j))) →
        ∀ z : Fin (P.D.d + 1) → ℂ, valueDeriv F (SymmetricProductSpace.mk p) (mkDeriv p z) =
          fderiv ℝ G (c.coord 0 (p i), c.coord 0 (p j))
            (Stab.planeDeriv (c.coord 0) (p i) (z i), Stab.planeDeriv (c.coord 0) (p j) (z j)) :=
      fun F G hF hG he z => valueDeriv_mkDeriv hi.1 hj.1 hF hG
        ((eventually_pair hi hj hout2).mono fun q hq => he q hq.1 hq.2.1 hq.2.2) z
    have hsmP := ((contMDiffOn_discProd (c := c) (β := β) (ρ := t ^ 10)).contMDiffAt
      ((isOpen_pairRegion hM.contDiff_beta hρ hM.beta_one).mem_nhds hy)).mdifferentiableAt
        (n := ∞) (by simp)
    have hsumd : MDifferentiableAt 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) 𝓘(ℝ, ℂ)
        (fun y => pairSum β (discValues c 1 y)) (SymmetricProductSpace.mk p) :=
      (contMDiffOn_discSum hρ hM.contDiff_beta hM.beta_one).contMDiffAt
        ((isOpen_pairRegion hM.contDiff_beta hρ hM.beta_one).mem_nhds hy) |>.mdifferentiableAt
          (by simp)
    have hG := differentiableAt_pairSum hρ hM.contDiff_beta hM.beta_one
      (c.coord 0 (p i), c.coord 0 (p j))
    have hmul : ∀ q : ℂ × ℂ, HasFDerivAt (fun q : ℂ × ℂ => q.1 * q.2)
        (q.1 • ContinuousLinearMap.snd ℝ ℂ ℂ + q.2 • ContinuousLinearMap.fst ℝ ℂ ℂ) q :=
      fun q => hasFDerivAt_fst.mul hasFDerivAt_snd
    change mapDeriv (e := P.D.d) _ _ (J' s _ (mkDeriv p v)) = _ ∧
      valueDeriv _ _ (J' s _ (mkDeriv p v)) = _ ∧ valueDeriv _ _ (J' s _ (mkDeriv p v)) = _
    rw [← hu, hJI]
    refine ⟨?_, ?_, ?_⟩
    · rw [mapDeriv_freeProjection_mkDeriv hρ hρ' hM.contDiff_beta hM.beta_one hM.beta_zero hij hi
        hj hout2 hy hZ', mapDeriv_freeProjection_mkDeriv hρ hρ' hM.contDiff_beta hM.beta_one
        hM.beta_zero hij hi hj hout2 hy hZ', ← mkDeriv_smul_I]
      refine congrArg (mkDeriv T) (funext fun n => ?_)
      by_cases hn : j.succAbove n = i
      · simp only [Pi.smul_apply, smul_eq_mul, hn, if_true]
        refine (congrArg (fun z => Stab.planeDeriv (c.coord 0).symm _ z) hsum).trans ?_
        exact Stab.mfderiv_mul_I (c.coord 0).symm
          (contMDiffOn_symm_of_mem_maximalAtlas (c.coord_mem 0)) hZ' _
      · simp only [Pi.smul_apply, smul_eq_mul, if_neg hn]
        exact hoth _ hn (Fin.succAbove_ne j n)
    · have hval' := hFd _ (fun q => q.1 * q.2) hsmP (hmul _).differentiableAt
        fun q h1 h2 h3 => by simp [(freeProjection_mk (β := β) (ρ := t ^ 10) hij h1 h2 h3).2]
      rw [hval', hval']
      simp only [(hmul _).fderiv, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      exact hprod
    · have hval' := hFd _ (fun q => pairSum β {q.1, q.2}) hsumd hG fun q h1 h2 h3 => by
        rw [(freeProjection_mk (β := β) (ρ := t ^ 10) hij h1 h2 h3).2]
      rw [hval', hval']
      exact hsum
  · -- the two points coincide near the centre
    have hOr : (c.point 0 ::ₘ r).Nodup := by
      have hcard : Multiset.card (c.point 0 ::ₘ r) = P.D.d := by
        have := congrArg Multiset.card hyr
        rw [Multiset.card_add, card_points, card_points] at this
        rw [Multiset.card_cons]
        omega
      exact hOnd _ (hO (⟨c.point 0 ::ₘ r, hcard⟩ : SymmetricProductSpace P.D.Surface P.D.d)
        (congrArg (c.point 0 ::ₘ ·) hfil.2.symm))
    have hnn : ¬ (points x).Nodup := fun hxn => hinj <| by
      have : (points (SymmetricProductSpace.mk p)).Nodup := by
        rw [hyr]
        exact Multiset.nodup_add.2 ⟨hxn, (Multiset.nodup_cons.1 hOr).2,
          Multiset.disjoint_left.2 fun {z} hz hzr => hrd z hzr (hx z hz)⟩
      rwa [nodup_points_mk] at this
    have hsmall := hn.resolve_left hnn
    have hband : ∀ z ∈ points (SymmetricProductSpace.mk p), z ∈ coordDisc c 1 →
        ‖c.coord 0 z‖ < t ^ 10 ∨ 2 * t ^ 10 < ‖c.coord 0 z‖ := fun z hz hz1 =>
      Or.inl (mem_ball_zero_iff.1 (hsmall z (hfil.1 ▸ Multiset.mem_filter.2 ⟨hz, hz1⟩)).2)
    have hno : ∀ i' j', ¬ S.IsZoneLift O' t p i' j' := fun i' j' hz => by
      have hin : p i' ∈ coordDisc c 1 := ⟨hz.2.1, mem_ball_zero_iff.2
        (lt_of_le_of_lt hz.2.2.2.1.2 (lt_of_lt_of_le hM.zone_lt hδ))⟩
      rcases hband _ (mem_points_mk.2 ⟨i', rfl⟩) hin with h | h
      · exact h.not_ge hz.2.2.2.1.1
      · exact h.not_ge hz.2.2.2.1.2
    obtain ⟨hπ, hp', hs'⟩ := mdifferentiableAt_freeProjection_complex hM.beta_one hM.beta_zero hy
      hband
    change mapDeriv (e := P.D.d) _ _ (J' s _ w) = _ ∧ valueDeriv _ _ (J' s _ w) = _ ∧
      valueDeriv _ _ (J' s _ w) = _
    rw [hM.apply_eq_I_pair hs (show (1 : ℝ) ≤ 2 by norm_num) hij hi hj hno w, hJI]
    exact ⟨mapDeriv_smul_I hπ w, valueDeriv_smul_I hp' w, valueDeriv_smul_I hs' w⟩

/-- The path of the model in the chart of the inner region. -/
theorem IsFreeNeckModel.flatPath_splitChart (hs : s ∈ Icc (0 : ℝ) 1)
    {x : SymmetricProductSpace P.D.Surface P.D.d} {e : P.D.Surface}
    (hq : (x, e) ∈ (Stab.splitChart (d := P.D.d) (coordOuter S.coord (2 * t ^ 10))
      (isOpen_coordDisc S.coord (2 * t ^ 10)) (disjoint_coordOuter_coordDisc S.coord _)).source)
    (he : e ∈ coordDisc S.coord (t ^ 10))
    (hχ : χ e = 1 ∨ ∀ v, flatPath J s x v = Complex.I • v) (v : Fin P.D.d → ℂ) (σ : ℂ) :
    flatPath J' s (Stab.splitChart (d := P.D.d) (coordOuter S.coord (2 * t ^ 10))
        (isOpen_coordDisc S.coord (2 * t ^ 10)) (disjoint_coordOuter_coordDisc S.coord _) (x, e))
      (Stab.splitDeriv (d := P.D.d) (coordOuter S.coord (2 * t ^ 10))
        (isOpen_coordDisc S.coord (2 * t ^ 10)) (disjoint_coordOuter_coordDisc S.coord _) (x, e)
        (v, σ)) =
      Stab.splitDeriv (d := P.D.d) (coordOuter S.coord (2 * t ^ 10))
        (isOpen_coordDisc S.coord (2 * t ^ 10)) (disjoint_coordOuter_coordDisc S.coord _) (x, e)
        (flatPath J s x v, Complex.I * σ) := by
  classical
  obtain ⟨hρ, hρ', hρ6⟩ := hM.radius_facts
  set c := S.coord
  set ρ := t ^ 10
  obtain ⟨hsm, hsm'⟩ := contMDiffOn_coordOuter c (2 * ρ)
  obtain ⟨hxo, -⟩ := (Stab.mem_splitChart_source _ _ _).1 hq
  have hpts := points_splitChart_coordOuter (r := 2 * ρ) (c := c) x e
  set Θ := Stab.splitChart (d := P.D.d) (coordOuter c (2 * ρ)) (isOpen_coordDisc c (2 * ρ))
    (disjoint_coordOuter_coordDisc c _)
  set L := Stab.splitDeriv (d := P.D.d) (coordOuter c (2 * ρ)) (isOpen_coordDisc c (2 * ρ))
    (disjoint_coordOuter_coordDisc c _) (x, e)
  change J' s (Θ (x, e)) (L (v, σ)) = _
  have hsmulI : ∀ u : Fin (P.D.d + 1) → ℂ, u = L (v, σ) →
      Complex.I • u = L (Complex.I • v, Complex.I * σ) := fun u hu => by
    rw [hu]
    exact (Stab.mfderiv_splitChart_smul_I _ _ _ hsm hsm' hq v σ).symm
  have h6 : e ∈ coordDisc c (t ^ 6) := coordDisc_mono c hρ6.le he
  by_cases hband : ∃ a ∈ points x, a ∈ (c.coord 0).source ∧ ‖c.coord 0 a‖ ≤ t ^ 6
  · -- another point near: the complex structure
    obtain ⟨a, hax, has, ha6⟩ := hband
    have hI' : J' s (Θ (x, e)) (L (v, σ)) = Complex.I • L (v, σ) := by
      rcases ha6.lt_or_eq with hlt | heq
      · obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective (Θ (x, e))
        rw [← hp] at hpts
        rw [← hp]
        refine hM.eq_I_many s hs p (fun h1 => ?_) (fun i' j' hz => ?_) _
        · rw [hpts, Multiset.countP_cons_of_pos _ h6] at h1
          have hz := Multiset.countP_eq_zero.1 (Nat.succ_injective h1) a hax
          exact hz ⟨has, mem_ball_zero_iff.2 hlt⟩
        · -- only the inner point is inside the zone
          have honly : ∀ n, p n ∈ (c.coord 0).source →
              ‖c.coord 0 (p n)‖ ≤ 2 * t ^ 10 → p n = e := fun n hn hle => by
            have hm : p n ∈ points (SymmetricProductSpace.mk p) := mem_points_mk.2 ⟨n, rfl⟩
            rw [hpts] at hm
            refine (Multiset.mem_cons.1 hm).resolve_right fun hnx => ?_
            exact hxo _ hnx (mem_closure_coordDisc (by linarith)
              (S.target ▸ closedBall_subset_ball (by linarith)) hn hle)
          obtain ⟨-, hi', hj', ⟨hi1, hi2⟩, ⟨-, hj2⟩, -⟩ := hz
          have h28 : t ^ 28 < t ^ 10 := pow_lt_pow_right_of_lt_one₀ hM.pos
            (by linarith [hM.lt_half]) (by norm_num)
          have e1 := honly i' hi' hi2
          have e2 := honly j' hj' (by linarith)
          rw [e2] at hj2
          rw [e1] at hi1
          linarith
      · refine hM.eq_I_band s hs _ ⟨a, by rw [hpts]; exact Multiset.mem_cons_of_mem hax, has,
          ?_, ?_⟩ _
        · rw [heq]
          exact pow_lt_pow_right_of_lt_one₀ hM.pos (by linarith [hM.lt_half]) (by norm_num)
        · rw [heq]
          linarith [pow_le_one₀ (n := 6) hM.pos.le (by linarith [hM.lt_half] : t ≤ 1)]
    rw [hI', hsmulI _ rfl]
    exact congrArg (fun z => L (z, Complex.I * σ)) (S.apply_eq_I hs ⟨a, hax, has⟩ v).symm
  · -- split at `t ^ 6`
    push Not at hband
    set Θ6 := Stab.splitChart (d := P.D.d) (coordOuter c (t ^ 6)) (isOpen_coordDisc c (t ^ 6))
      (disjoint_coordOuter_coordDisc c _)
    obtain ⟨hsm6, hsm6'⟩ := contMDiffOn_coordOuter c (t ^ 6)
    have hq6 : (x, e) ∈ Θ6.source := (Stab.mem_splitChart_source _ _ _).2
      ⟨fun a ha => mem_coordOuter S.target
        (lt_of_le_of_lt (pow_le_one₀ hM.pos.le (by linarith [hM.lt_half])) (by norm_num))
        (hband a ha), h6⟩
    have hid : ∀ r : ℝ, ⇑(coordOuter c r) = (id : P.D.Surface → P.D.Surface) := fun r => rfl
    have hΘ : ⇑Θ6 = ⇑Θ := funext fun q => by
      rw [Stab.splitChart_apply, Stab.splitChart_apply, hid, hid]
    have hL : Stab.splitDeriv (d := P.D.d) (coordOuter c (t ^ 6)) (isOpen_coordDisc c (t ^ 6))
        (disjoint_coordOuter_coordDisc c _) (x, e) = L := by
      simp only [L, Stab.splitDeriv]
      rw [hΘ]
    have hsp := Stab.splitPath_apply (coordOuter c (t ^ 6)) (isOpen_coordDisc c (t ^ 6))
      (disjoint_coordOuter_coordDisc c _) hsm6 hsm6' (χ := χ) (J := J) s hq6 v σ
    rw [hL] at hsp
    have hJ6 := (hM.eq_split s hs _ (Θ6.map_source hq6) (L (v, σ))).trans hsp
    rw [hΘ] at hJ6
    refine hJ6.trans ?_
    refine congrArg (fun z => L (z, Complex.I * σ)) ?_
    rcases hχ with hχ | hχ
    · rw [hχ]
      exact DFunLike.congr_fun (Stab.scaleToI_one_of_isPath S.good.1 hs x) v
    · have hJx : Scaling.modelMap (J s x) = Scaling.mulI (Fin P.D.d → ℂ) :=
        ContinuousLinearMap.ext fun u => hχ u
      rw [hJx, Scaling.scaleToI_mulI]
      exact (hχ v).symm

/-- **One point near the centre.** -/
theorem IsFreeNeckModel.intertwines_inner (hs : s ∈ Icc (0 : ℝ) 1)
    {y : SymmetricProductSpace P.D.Surface (P.D.d + 1)} (hy : y ∈ innerRegion S.coord (t ^ 10))
    (hχ : (∀ a ∈ points y, a ∈ coordDisc S.coord (t ^ 10) → χ a = 1) ∨
      ∀ v, flatPath J s (freeProjection S.coord β (t ^ 10) y) v = Complex.I • v)
    (w : Fin (P.D.d + 1) → ℂ) :
    mapDeriv (e := P.D.d) (freeProjection S.coord β (t ^ 10)) y (flatPath J' s y w) =
        flatPath J s (freeProjection S.coord β (t ^ 10) y)
          (mapDeriv (e := P.D.d) (freeProjection S.coord β (t ^ 10)) y w) ∧
      valueDeriv (innerValue S.coord (t ^ 10)) y (flatPath J' s y w) =
        Complex.I * valueDeriv (innerValue S.coord (t ^ 10)) y w := by
  obtain ⟨hρ, hρ', hρ6⟩ := hM.radius_facts
  set c := S.coord
  set ρ := t ^ 10
  set Θ := Stab.splitChart (d := P.D.d) (coordOuter c (2 * ρ)) (isOpen_coordDisc c (2 * ρ))
    (disjoint_coordOuter_coordDisc c _)
  obtain ⟨hsm, hsm'⟩ := contMDiffOn_coordOuter c (2 * ρ)
  obtain ⟨⟨x, e⟩, hq, rfl⟩ : ∃ q ∈ Θ.source, Θ q = y :=
    ⟨_, Θ.map_target hy.1, Θ.right_inv hy.1⟩
  have hsymm : Θ.symm (Θ (x, e)) = (x, e) := Θ.left_inv hq
  have he : e ∈ coordDisc c ρ := by
    have := (mem_prod.1 hy.2).2
    change (Θ.symm (Θ (x, e))).2 ∈ _ at this
    rwa [hsymm] at this
  have hπ : freeProjection c β ρ (Θ (x, e)) = x :=
    (freeProjection_of_inner hρ' hM.beta_one hM.beta_zero hy).trans (congrArg Prod.fst hsymm)
  rw [hπ] at hχ ⊢
  obtain ⟨⟨v, σ⟩, rfl⟩ : ∃ u, Stab.splitDeriv (d := P.D.d) (coordOuter c (2 * ρ))
      (isOpen_coordDisc c (2 * ρ)) (disjoint_coordOuter_coordDisc c _) (x, e) u = w :=
    ⟨_, (Stab.splitDeriv_inverse _ _ _ hsm hsm' hq).2 w⟩
  obtain ⟨h1, h2⟩ := deriv_freeProjection_splitChart hρ hρ' hM.contDiff_beta hM.beta_one
    hM.beta_zero hq hy he v σ
  obtain ⟨h3, h4⟩ := deriv_freeProjection_splitChart hρ hρ' hM.contDiff_beta hM.beta_one
    hM.beta_zero hq hy he (flatPath J s x v) (Complex.I * σ)
  rw [hM.flatPath_splitChart hs hq he (hχ.imp_left fun h => h e
    (by rw [points_splitChart_coordOuter]; exact Multiset.mem_cons_self _ _) he) v σ, h1, h2, h3,
    h4]
  exact ⟨rfl, Stab.mfderiv_mul_I (c.coord 0) (contMDiffOn_of_mem_maximalAtlas (c.coord_mem 0))
    he.1 σ⟩

end FloerAnalysis.Link

end
