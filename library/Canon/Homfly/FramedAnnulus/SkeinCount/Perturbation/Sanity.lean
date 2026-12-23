/-
Tests for the perturbations of the Cauchy-Riemann equation for bare maps.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Perturbation
import Canon.Lemmas.FurtherProofs.SkeinCount.BareDiscs
import Canon.Lemmas.FurtherProofs.SkeinCount.BareMap
import Canon.Lemmas.Manifold.MFDerivZero
import Canon.Lemmas.FurtherProofs.SkeinCount.BentStructure
import Canon.Lemmas.FurtherProofs.SkeinCount.ClassPerturbation
import Canon.Lemmas.FurtherProofs.SkeinCount.ConstantComponents
import Canon.Lemmas.FurtherProofs.SkeinCount.ConstantPerturbation
import Canon.Lemmas.FurtherProofs.SkeinCount.HolomorphicDerivative
import Canon.Lemmas.FurtherProofs.SkeinCount.LongestGap
import Canon.Lemmas.FurtherProofs.SkeinCount.RootDisc
import Canon.Lemmas.FurtherProofs.SkeinCount.Liouville

/-!
# Tests for perturbations

Away from a Lagrangian cylinder in `ℂ³` the structure `i` is bent by the map `v ↦ (0, conj v₁, 0)`,
times a number that depends on the branch, on the bare map and on the component of its domain.  A
disc on the first axis solves exactly the branches that are not bent there.  A structure that
follows the parameter of the disc is no perturbation, and neither is one that jumps when the disc
is moved.

The bare maps of each class can be perturbed on their own, and a perturbation extends to the maps
with constant components, which solve the equation for every structure.
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff ComplexConjugate

namespace SkeinCount.PerturbationSanity

open Canon.Models.CayleyDisc BareMap BentStructure DiscMaps SkeinsOnBranes
open SkeinsOnBranes.Disc (middle val_middle)
open StatementNotions.BareHolomorphicCurve (scale_ne_zero)

/-! ### The Cauchy-Riemann equation -/

section Equation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {L : Set X} {u v : BareMap L}

/-- A vector of the plane is the sum of its components. -/
theorem eq_smul_add_smul (w : EuclideanSpace ℝ (Fin 2)) :
    w = w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1 := by
  ext i
  fin_cases i <;> simp

/-- A linear map of the plane that vanishes on the two basis vectors is zero. -/
theorem eq_zero_of_single {D : EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (h0 : D (EuclideanSpace.single 0 1) = 0) (h1 : D (EuclideanSpace.single 1 1) = 0) : D = 0 :=
  ContinuousLinearMap.ext fun w => by
    rw [eq_smul_add_smul w, map_add, map_smul, map_smul, h0, h1]
    simp

/-- An equation of linear maps on one vector of the plane holds on all vectors. -/
theorem comm_iff {D : EuclideanSpace ℝ (Fin 2) →L[ℝ] E} {K : E →L[ℝ] E} (hK : ∀ w, K (K w) = -w) :
    D (EuclideanSpace.single 0 1) = K (D (EuclideanSpace.single 1 1)) ↔
      ∀ w : EuclideanSpace ℝ (Fin 2), D !₂[w 1, -w 0] = K (D w) := by
  refine ⟨fun h w => ?_, fun h => ?_⟩
  · have h2 : !₂[w 1, -w 0] = w 1 • EuclideanSpace.single 0 (1 : ℝ) +
        -w 0 • EuclideanSpace.single 1 1 := eq_smul_add_smul _
    conv_rhs => rw [eq_smul_add_smul w]
    simp only [h2, map_add, map_smul, h, hK]
    module
  · refine (congrArg D ?_).trans (h (EuclideanSpace.single 1 1))
    ext i
    fin_cases i <;> simp

/-- **The equation** `du ∘ i = J ∘ du` holds on all tangent vectors of the domain. -/
theorem isHolomorphic_iff
    {J : u.carrier → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : ∀ p x w, J p x (J p x w) = -w) : u.IsHolomorphic J ↔
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun ∧ ∀ p (w : EuclideanSpace ℝ (Fin 2)),
        mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p !₂[w 1, -w 0] =
          J p (u.toFun p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p w) :=
  and_congr_right fun _ => forall_congr' fun p => comm_iff (E := E) (hJ p _)

/-- **Isomorphic maps** are holomorphic for the same structures. -/
theorem isHolomorphic_of_isomorphism
    {J : v.carrier → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : ∀ p x w, J p x (J p x w) = -w) {e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier}
    (he : BorderedRiemannSurface.IsBiholomorphism e) (h : v.toFun ∘ e = u.toFun)
    (hv : v.IsHolomorphic J) : u.IsHolomorphic fun p => J (e p) := by
  rw [isHolomorphic_iff hJ] at hv
  rw [isHolomorphic_iff fun p => hJ (e p), ← h]
  refine ⟨hv.1.comp e.contMDiff, fun p w => ?_⟩
  rw [mfderiv_comp p (hv.1.mdifferentiable (by simp) _) (e.contMDiff.mdifferentiable (by simp) p)]
  obtain ⟨b, hb, hb'⟩ := he.1.exists_mfderiv_turned (e.contMDiff p) w
  exact (congrArg _ hb').trans ((hv.2 (e p) b).trans (congrArg _ (congrArg _ hb.symm)))

/-- **Positive area.** A holomorphic bare map has positive area on each component. -/
theorem exists_area_pos {σ : SymplecticForm 𝓘(ℝ, E) E} {L : Set E} {u : BareMap L}
    {J : u.carrier → ∀ x : E, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : ∀ p, σ.IsTamed (J p)) (hu : u.IsHolomorphic J) (p : u.carrier) :
    ∃ q ∈ connectedComponent p, 0 < σ.toFun (u.toFun q)
      ![mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun q (EuclideanSpace.single 1 (1 : ℝ)),
        mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun q (EuclideanSpace.single 0 (1 : ℝ))] := by
  by_contra! h
  have hz : ∀ q ∈ connectedComponent p, mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun q = 0 := fun q hq => by
    have h1 : mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun q (EuclideanSpace.single 1 (1 : ℝ)) = 0 := by
      by_contra h1
      have h2 := h q hq
      rw [hu.2 q] at h2
      exact absurd (hJ q _ _ h1) (not_lt.2 h2)
    exact eq_zero_of_single (E := E) ((hu.2 q).trans ((congrArg _ h1).trans (map_zero _))) h1
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  obtain ⟨q, hq, hne⟩ := u.isBare p
  exact hne (Manifold.eq_of_mfderiv_eq_zero_of_isPreconnected isOpen_connectedComponent
    isPreconnected_connectedComponent (fun y _ => hu.1.mdifferentiable (by simp) y) hz hq
    mem_connectedComponent)

end Equation

/-! ### Bent complex structures -/

/-- The distance of two bent structures. -/
theorem isWithin_bent_iff {ε : ℝ} (hε : 0 ≤ ε) (a b : ℝ) (x : Fin 3 → ℂ) :
    IsWithin Flat.symplectic Flat.complexStructure ε x (bent a) (bent b) ↔ |a - b| ≤ ε := by
  refine ⟨fun hw => ?_, fun hab v => ?_⟩
  · have h1 := ((symplectic_bent_sub_bent a b x (axis 1)).symm.trans_le (hw (axis 1))).trans_eq
      (congrArg _ (symplectic_complexStructure x (axis 1)))
    refine abs_le_of_sq_le_sq ?_ hε
    simpa [axis, Fin.sum_univ_three] using h1
  · refine (symplectic_bent_sub_bent a b x v).trans_le ((mul_le_mul
      (sq_le_sq' (abs_le.1 hab).1 (abs_le.1 hab).2)
      (Finset.single_le_sum (f := fun k => ‖(show Fin 3 → ℂ from v) k‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)) (sq_nonneg _) (sq_nonneg _)).trans_eq
      (congrArg _ (symplectic_complexStructure x v).symm))

/-- Functions of the bare maps that are continuous up to order agree for isomorphic maps, up to
order. -/
theorem exists_perm_eq {n : ℕ} {c : ∀ u : BareMap cylinder, Fin n → u.carrier → ℝ}
    (hc : ∀ (u : BareMap cylinder) (P : Finset u.carrier) (O : Set u.carrier), IsOpen O → ↑P ⊆ O →
      ∀ ε > 0, ∀ᶠ q in u.approach P, ∃ π : Equiv.Perm (Fin n), ∀ k, ∀ p ∉ O,
        |c q.1 (π k) (q.2 p) - c u k p| ≤ ε) {u v : BareMap cylinder}
    {e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier} (he : BorderedRiemannSurface.IsBiholomorphism e)
    (h : v.toFun ∘ e = u.toFun) : ∃ π : Equiv.Perm (Fin n), ∀ k p, c v (π k) (e p) = c u k p := by
  have h1 (m : ℕ) : ∃ π : Equiv.Perm (Fin n), ∀ k p,
      |c v (π k) (e p) - c u k p| ≤ 1 / ((m : ℝ) + 1) := by
    obtain ⟨π, hπ⟩ := eventually_pure.1 ((hc u ∅ ∅ isOpen_empty (by simp) _
      (by positivity : 0 < 1 / ((m : ℝ) + 1))).filter_mono (pure_le_approach he h ∅))
    exact ⟨π, fun k p => hπ k p (notMem_empty p)⟩
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin n), ∃ᶠ m : ℕ in atTop, ∀ k p,
      |c v (π k) (e p) - c u k p| ≤ 1 / ((m : ℝ) + 1) := by
    by_contra hc
    obtain ⟨m, hm⟩ := (eventually_all.2 fun π => not_frequently.1 (not_exists.1 hc π)).exists
    exact (h1 m).elim hm
  exact ⟨π, fun k p => sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto_of_frequently
    tendsto_one_div_add_atTop_nhds_zero_nat (hπ.mono fun m hm => hm k p)))⟩

/-- The branches `i + c_k(u, p) χ N`, for a bump function `χ` about the origin and numbers
`c_k(u, p)` between `-1` and `1` that depend smoothly on the point `p` of the domain of `u`. -/
abbrev bentBy {n : ℕ} (hn : 0 < n) (c : ∀ u : BareMap cylinder, Fin n → u.carrier → ℝ)
    (hb : ∀ u k p, |c u k p| ≤ 1) (hs : ∀ u k, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (c u k))
    (hc : ∀ (u : BareMap cylinder) (P : Finset u.carrier) (O : Set u.carrier), IsOpen O → ↑P ⊆ O →
      ∀ ε > 0, ∀ᶠ q in u.approach P, ∃ π : Equiv.Perm (Fin n), ∀ k, ∀ p ∉ O,
        |c q.1 (π k) (q.2 p) - c u k p| ≤ ε) :
    Perturbation Flat.symplectic Flat.complexStructure cylinder where
  isTamed := Flat.isTamed
  number := n
  number_pos := hn
  branch u k p x := bent (c u k p * bump x)
  contMDiff u k := contMDiff_bent
    (((hs u k).comp contMDiff_fst).smul (bump.contDiff.contMDiff.comp contMDiff_snd))
  isTamed_branch u k p := isTamed_bent (contDiff_const.mul bump.contDiff) fun x => by
    rw [abs_mul, abs_of_nonneg bump.nonneg]
    exact (mul_le_of_le_one_right (abs_nonneg _) bump.le_one).trans (hb u k p)
  exists_support := ⟨_, isCompact_closedBall 0 (1 / 2), disjoint_cylinder, fun u k p x hx => by
    have h : c u k p * bump x = 0 := by
      rw [bump.zero_of_le_dist (le_of_lt (not_le.1 hx)), mul_zero]
    exact (congrArg bent h).trans bent_zero⟩
  branch_isomorphic _ _ _ he h := (exists_perm_eq hc he h).imp fun _ hπ k p x =>
    congrArg (fun t => bent (t * bump x)) (hπ k p)
  continuity u P O hO hP ε hε := by
    filter_upwards [hc u P O hO hP ε hε] with q ⟨π, hπ⟩ _
    refine ⟨π, fun k p hp x => (isWithin_bent_iff hε.le _ _ x).2 ?_⟩
    rw [← sub_mul, abs_mul, abs_of_nonneg bump.nonneg]
    exact (mul_le_of_le_one_right (abs_nonneg _) bump.le_one).trans (hπ k p hp)

/-- How much the structures are bent is the size of the perturbation. -/
theorem isSmall_bentBy_iff {n : ℕ} {hn : 0 < n}
    {c : ∀ u : BareMap cylinder, Fin n → u.carrier → ℝ} {hb hs hc} {ε : ℝ} (hε : 0 ≤ ε) :
    (bentBy hn c hb hs hc).IsSmall ε ↔ ∀ u k p, |c u k p| ≤ ε := by
  have h (a : ℝ) (x) : IsWithin Flat.symplectic Flat.complexStructure ε x (bent a)
      (Flat.complexStructure x) ↔ |a| ≤ ε := by
    refine Iff.trans ?_ ((isWithin_bent_iff hε a 0 x).trans (by rw [sub_zero]))
    rw [bent_zero]
    rfl
  refine ⟨fun hs u k p => ?_, fun hs u k p x => (h _ x).2 ?_⟩
  · have := (h _ 0).1 (hs u k p 0)
    rwa [bump_zero, mul_one] at this
  · rw [abs_mul, abs_of_nonneg bump.nonneg]
    exact (mul_le_of_le_one_right (abs_nonneg _) bump.le_one).trans (hs u k p)

/-! ### Solutions -/

/-- The disc `z ↦ (z, 0, 0)` is holomorphic exactly for the structures that are not bent along
it. -/
theorem isHolomorphic_disc_iff {c : Surface → (Fin 3 → ℂ) → ℝ} :
    disc.IsHolomorphic (fun p x => bent (c p x)) ↔ ∀ p, c p (axis (val p)) = 0 := by
  have h0 : ∀ (p : Surface) (v : EuclideanSpace ℝ (Fin 2)),
      mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) disc.toFun p v =
        axis (Disc.scale (Disc.index p) (val p) * Disc.planeEquiv v) :=
    mfderiv_comp_val (axis.restrictScalars ℝ)
  refine Iff.trans (and_iff_right ((axis.restrictScalars ℝ).contMDiff.comp Disc.contMDiff_val))
    (forall_congr' fun p => ?_)
  rw [h0, h0, Disc.planeEquiv_single_zero, Disc.planeEquiv_single_one, mul_one]
  refine Iff.trans (b := axis _ = bent (c p (axis (val p))) (axis _)) Iff.rfl ?_
  rw [bent_axis, left_eq_add, smul_eq_zero, or_iff_left]
  simpa using scale_ne_zero p

/-- The derivative of the reflected disc. -/
theorem mfderiv_conjDisc (p : Surface) (v : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) conjDisc.toFun p v =
      axis (conj (Disc.scale (Disc.index p) (val p) * Disc.planeEquiv v)) :=
  mfderiv_comp_val ((axis.restrictScalars ℝ).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) p v

/-- The reflected disc is holomorphic for none of these structures. -/
theorem not_isHolomorphic_conjDisc {c : Surface → (Fin 3 → ℂ) → ℝ} :
    ¬ conjDisc.IsHolomorphic fun p x => bent (c p x) := by
  rintro ⟨-, h⟩
  have h1 := h middle
  rw [mfderiv_conjDisc, mfderiv_conjDisc, Disc.planeEquiv_single_zero, Disc.planeEquiv_single_one,
    mul_one] at h1
  have h2 : axis (conj (Disc.scale (Disc.index middle) (val middle) * Complex.I)) =
    bent (c middle (axis (conj (val middle))))
      (axis (conj (Disc.scale (Disc.index middle) (val middle)))) := h1
  have h3 := congrFun (h2.trans (bent_axis _ _)) 0
  simp only [axis, map_mul, Complex.conj_I, Pi.add_apply, Pi.smul_apply,
    ContinuousLinearMap.single_apply, Pi.single_eq_same] at h3
  rw [Pi.single_eq_of_ne (by decide), smul_zero, add_zero] at h3
  have h4 := mul_left_cancel₀ ((map_ne_zero _).2 (scale_ne_zero middle)) h3
  simp [Complex.ext_iff] at h4
  norm_num at h4

/-- A disc that is not differentiable at its centre is holomorphic for no endomorphisms. -/
theorem not_isHolomorphic_rootDisc (J : Surface → (Fin 3 → ℂ) → (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ) :
    ¬ rootDisc.IsHolomorphic J := fun h =>
  not_mdifferentiableAt_rootDisc (h.1.mdifferentiable (by simp) middle)

/-- Structures at distance zero are equal. -/
theorem eq_of_isWithin_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    {σ : SymplecticForm 𝓘(ℝ, E) X}
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} (hJ : σ.IsTamed J) {x : X}
    {A B : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} (h : IsWithin σ J 0 x A B) :
    A = B :=
  ContinuousLinearMap.ext fun v => sub_eq_zero.1 <| by_contra fun hv =>
    absurd (hJ x ((A - B) v) hv) (not_lt.2 ((h v).trans_eq (by rw [sq, zero_mul, zero_mul])))

/-- A perturbation of size zero has the holomorphic disc as a solution. -/
theorem exists_isHolomorphic_disc
    {Λ : Perturbation Flat.symplectic Flat.complexStructure cylinder} (hΛ : Λ.IsSmall 0) :
    ∃ k, disc.IsHolomorphic (Λ.branch disc k) := by
  have hd := (isHolomorphic_disc_iff (c := fun _ _ => 0)).2 fun _ => rfl
  refine ⟨⟨0, Λ.number_pos⟩, hd.1, fun p => (hd.2 p).trans (DFunLike.congr_fun ?_ _)⟩
  exact bent_zero.trans (eq_of_isWithin_zero Flat.isTamed (hΛ disc _ p _)).symm

/-- Near the Lagrangian and at infinity the structure is not changed. -/
theorem eventually_branch_eq (Λ : Perturbation Flat.symplectic Flat.complexStructure cylinder) :
    ∀ᶠ x in 𝓝ˢ cylinder ⊔ cocompact (Fin 3 → ℂ), ∀ u k p,
      Λ.branch u k p x = Flat.complexStructure x := by
  obtain ⟨K, hK, hL, h⟩ := Λ.exists_support
  refine eventually_sup.2 ⟨?_, ?_⟩
  · filter_upwards [hK.isClosed.isOpen_compl.mem_nhdsSet.2 hL.symm.subset_compl_right]
      with x hx u k p
    exact h u k p x hx
  · filter_upwards [hK.compl_mem_cocompact] with x hx u k p
    exact h u k p x hx

/-- **One structure.** A tame almost complex structure that differs from `J` on a compact set off
the Lagrangian only is a perturbation, the same for all bare maps. -/
theorem exists_branch_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    {σ : SymplecticForm 𝓘(ℝ, E) X}
    {J J' : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {L K : Set X}
    (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J) (hJ' : IsAlmostComplexStructure J')
    (ht' : σ.IsTamed J') (hK : IsCompact K) (hKL : Disjoint K L) (h : ∀ x ∉ K, J' x = J x) :
    ∃ Λ : Perturbation σ J L, ∀ u k p, Λ.branch u k p = J' :=
  ⟨.ofBranches hJ ht one_pos (fun _ => hJ') (fun _ => ht') hK hKL fun _ => h, fun _ _ _ => rfl⟩

/-- **Only tame structures.** The structure `i + 2 χ N` differs from `i` on a compact set off the
Lagrangian only.  But it is not tame, so it is no branch. -/
theorem branch_ne {Λ : Perturbation Flat.symplectic Flat.complexStructure cylinder}
    (u : BareMap cylinder) (k : Fin Λ.number) (p : u.carrier) :
    Λ.branch u k p ≠ fun x => bent (2 * bump x) :=
  fun h => not_isTamed_bent (h ▸ Λ.isTamed_branch u k p)

/-- The distance of a point of the disc from the real line is not differentiable at the centre. -/
theorem not_mdifferentiableAt_abs_im :
    ¬ MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun p => |(val p).im|) middle := fun h => by
  let l (t : ℝ) : EuclideanSpace ℝ (Fin 2) := Disc.planeEquiv.symm (t + Complex.I)
  have hr (t : ℝ) : l t ∈ range (𝓡∂ 2) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    simp [l, Disc.planeEquiv_symm_apply]
  have h0 : l 0 = extChartAt (𝓡∂ 2) middle middle := Disc.planeEquiv.injective <| by
    rw [Disc.chart_point, Disc.index_middle, val_middle]
    simp [l, cayley, centre]
  have hd : DifferentiableAt ℝ l 0 := by fun_prop
  have h1 : DifferentiableAt ℝ (writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, ℝ) middle
      (fun p => |(val p).im|) ∘ l) 0 := by
    have := (mdifferentiableAt_iff _ _ ).1 h
    rw [← h0] at this
    exact differentiableWithinAt_univ.1 (this.2.comp 0 hd.differentiableWithinAt fun t _ => hr t)
  have h2 (t : ℝ) : (writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, ℝ) middle (fun p => |(val p).im|) ∘ l) t =
      |(invCayley true (t + Complex.I)).im| := by
    have := Disc.writtenInExtChartAt_val middle (hr t)
    rw [Disc.index_middle, ContinuousLinearEquiv.apply_symm_apply] at this
    exact congrArg (fun z : ℂ => |z.im|) this
  have h3 (t : ℝ) : |t| = |(invCayley true (t + Complex.I)).im| * ((t ^ 2 + 4) / 2) := by
    have h4 : (t : ℂ) + Complex.I + Complex.I = ⟨t, 2⟩ := by
      apply Complex.ext <;> norm_num
    have h5 : (invCayley true (t + Complex.I)).im = -(2 * t / (t ^ 2 + 4)) := by
      rw [invCayley, h4, Complex.div_im, Complex.normSq_mk]
      simp [centre]
      ring
    rw [h5, abs_neg, abs_div, abs_of_pos (by positivity : 0 < t ^ 2 + 4), abs_mul, abs_two]
    field_simp
  refine not_differentiableAt_abs_zero ?_
  rw [funext h3]
  simp only [← h2]
  exact h1.mul (by fun_prop)

/-- When the branches are bent structures, the bending is smooth in both points together. -/
theorem contMDiff_of_branch_eq {L : Set (Fin 3 → ℂ)}
    {Λ : Perturbation Flat.symplectic Flat.complexStructure L} {u : BareMap L} {k : Fin Λ.number}
    {c : u.carrier × (Fin 3 → ℂ) → ℝ} (h : ∀ q, Λ.branch u k q.1 q.2 = bent (c q)) :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, Fin 3 → ℂ)) 𝓘(ℝ, ℝ) ∞ c := fun q => by
  have h1 := (Bundle.contMDiffAt_totalSpace.1 (Λ.contMDiff u k q)).2
  have h2 : ContDiff ℝ ∞ fun A : (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ => (A (axis 1) 1).re :=
    Complex.reCLM.contDiff.comp (by fun_prop)
  refine (h2.contMDiff.contMDiffAt.comp q h1).congr_of_eventuallyEq (.of_eq (funext fun r => ?_))
  have h3 : (bent (c r) (axis 1) 1).re = c r := by simp [bent_apply, axis]
  rw [← h3, ← h]
  simp only [Function.comp_apply, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    TangentBundle.continuousLinearMapAt_model_space, TangentBundle.symmL_model_space]
  rfl

/-- **Smooth in the domain.** A structure that is bent by the distance of a point of the disc from
the real line has a kink there, so that it is no branch. -/
theorem not_exists_kink : ¬ ∃ Λ : Perturbation Flat.symplectic Flat.complexStructure cylinder,
    ∀ (k : Fin Λ.number) (p : Surface) (x : Fin 3 → ℂ),
      Λ.branch disc k p x = bent (|(val p).im| * bump x) := by
  rintro ⟨Λ, h⟩
  have h1 := contMDiff_of_branch_eq (Λ := Λ) (u := disc) (k := ⟨0, Λ.number_pos⟩)
    (c := fun q => |(val q.1).im| * bump q.2) fun q => h _ q.1 q.2
  refine not_mdifferentiableAt_abs_im (((h1.mdifferentiable (by simp) (middle, 0)).comp middle
    (mdifferentiableAt_id.prodMk mdifferentiableAt_const)).congr_of_eventuallyEq
      (.of_eq (funext fun p => ?_)))
  simp [bump_zero]

/-- **Smooth in both points together.** The function `s² t / (s² + t²)` is smooth in `s` and in
`t`, but not in the pair, so that a structure that is bent by it is no branch. -/
theorem not_exists_separate :
    ¬ ∃ Λ : Perturbation Flat.symplectic Flat.complexStructure (range Flat.real),
      ∀ (k : Fin Λ.number) (p : Surface) (x : Fin 3 → ℂ),
        Λ.branch (flatDisc one_ne_zero) k p x = bent (raisedBump x *
          ((val p).re ^ 2 * (x 1).re / ((val p).re ^ 2 + (x 1).re ^ 2))) := by
  rintro ⟨Λ, h⟩
  let c (q : Surface × (Fin 3 → ℂ)) : ℝ := raisedBump q.2 *
    ((val q.1).re ^ 2 * (q.2 1).re / ((val q.1).re ^ 2 + (q.2 1).re ^ 2))
  have h0 : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, Fin 3 → ℂ)) 𝓘(ℝ, ℝ) c
      (middle, axis (2 * Complex.I)) :=
    (contMDiff_of_branch_eq (Λ := Λ) (u := flatDisc one_ne_zero) (k := ⟨0, Λ.number_pos⟩)
      fun q => h _ q.1 q.2).mdifferentiable (by simp) _
  have h1 : mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, Fin 3 → ℂ)) 𝓘(ℝ, ℝ) c (middle, axis (2 * Complex.I)) = 0 := by
    rw [mfderiv_prod_eq_add h0]
    have h2 : (fun z : Surface × (Fin 3 → ℂ) => c (z.1, axis (2 * Complex.I))) = fun _ => 0 := by
      funext z
      simp [c, axis]
    have h3 : (fun z : Surface × (Fin 3 → ℂ) => c (middle, z.2)) = fun _ => 0 := by
      funext z
      simp [c, val_middle]
    rw [h2, h3, mfderiv_const]
    exact add_zero _
  let γ (p : Surface) : Surface × (Fin 3 → ℂ) :=
    (p, axis (2 * Complex.I) + (val p).re • (Pi.single 1 1 : Fin 3 → ℂ))
  have hv := (Disc.contMDiff_val.mdifferentiable (by norm_num)) middle
  have hγ : MDifferentiableAt (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ, Fin 3 → ℂ)) γ middle := by
    refine mdifferentiableAt_id.prodMk ?_
    refine MDifferentiableAt.comp middle (g := fun z : ℂ =>
      axis (2 * Complex.I) + z.re • (Pi.single 1 1 : Fin 3 → ℂ)) ?_ hv
    exact (DifferentiableAt.mdifferentiableAt (by fun_prop))
  have hm : γ middle = (middle, axis (2 * Complex.I)) := by simp [γ, val_middle]
  have h2 : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (c ∘ γ) middle = 0 := by
    rw [mfderiv_comp middle (hm ▸ h0) hγ, hm, h1]
    exact ContinuousLinearMap.zero_comp _
  have h3 : c ∘ γ =ᶠ[𝓝 middle] ((2 : ℝ)⁻¹ • Complex.reCLM) ∘ val := by
    have h4 := hγ.continuousAt.snd.tendsto
    rw [hm] at h4
    filter_upwards [h4 raisedBump.eventuallyEq_one] with p (hp : raisedBump (γ p).2 = 1)
    have h5 : ((γ p).2 1).re = (val p).re := by simp [γ, axis]
    show raisedBump (γ p).2 * ((val p).re ^ 2 * ((γ p).2 1).re / _) = 2⁻¹ * (val p).re
    rw [hp, h5, one_mul]
    obtain h6 | h6 := eq_or_ne (val p).re 0
    · simp [h6]
    · field_simp
      ring
  have h4 := DFunLike.congr_fun (((((2 : ℝ)⁻¹ • Complex.reCLM).hasFDerivAt.hasMFDerivAt.comp middle
    hv.hasMFDerivAt).mfderiv).symm.trans (h3.mfderiv_eq.symm.trans h2))
    (Disc.planeEquiv.symm (Disc.scale (Disc.index middle) (val middle))⁻¹)
  have h5 : (2 : ℝ)⁻¹ * (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) val middle
    (Disc.planeEquiv.symm (Disc.scale (Disc.index middle) (val middle))⁻¹) : ℂ).re = 0 := h4
  rw [Disc.mfderiv_val, ContinuousLinearEquiv.apply_symm_apply,
    mul_inv_cancel₀ (scale_ne_zero middle)] at h5
  norm_num at h5

/-- Structures that are not tame, like `i + 2 χ N`, and endomorphisms that are no almost complex
structures, like `(1 + χ) i`, have no perturbations. -/
theorem isEmpty_perturbation :
    IsEmpty (Perturbation Flat.symplectic (fun x => bent (2 * bump x)) cylinder) ∧
      IsEmpty (Perturbation Flat.symplectic (fun x => (1 + bump x) • Flat.complexStructure x)
        cylinder) := by
  refine ⟨⟨fun Λ => not_isTamed_bent Λ.isTamed⟩, ⟨fun Λ => ?_⟩⟩
  have h : (1 + bump 0) • Complex.I • (1 + bump 0) • Complex.I • axis 1 = -axis 1 :=
    DFunLike.congr_fun (Λ.isTamed.comp_self 0) (axis 1)
  have h1 := congrArg Complex.re (congrFun h 0)
  rw [bump_zero] at h1
  norm_num [axis] at h1

/-- **Solutions have positive area,** on each component of their domain. -/
theorem exists_area_pos_of_solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : SymplecticForm 𝓘(ℝ, E) E}
    {J : ∀ x : E, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {L : Set E}
    (Λ : Perturbation σ J L) {u : BareMap L} {k : Fin Λ.number}
    (hu : u.IsHolomorphic (Λ.branch u k)) (p : u.carrier) :
    ∃ q ∈ connectedComponent p, 0 < σ.toFun (u.toFun q)
      ![mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun q (EuclideanSpace.single 1 (1 : ℝ)),
        mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun q (EuclideanSpace.single 0 (1 : ℝ))] :=
  exists_area_pos (Λ.isTamed_branch u k) hu p

/-! ### Nearly holomorphic maps -/

/-- **Holomorphic maps** are nearly holomorphic. -/
theorem isNearlyHolomorphic_of_isHolomorphic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    {σ : SymplecticForm 𝓘(ℝ, E) X}
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {L : Set X} {u : BareMap L}
    (hJ : ∀ x w, J x (J x w) = -w) (ht : σ.IsTamed J) (hu : u.IsHolomorphic fun _ => J) :
    u.IsNearlyHolomorphic σ J := by
  refine ⟨hu.1, fun p v => ?_⟩
  intro a b
  have h0 : a = J _ b := ((isHolomorphic_iff fun _ => hJ).1 hu).2 p v
  have h1 := nonneg_of_isTamed ht _ b
  rw [h0, sub_self, (σ.toFun (u.toFun p)).map_coord_zero 0 rfl]
  exact ⟨by linarith, by linarith⟩

/-- The discs `z ↦ (z, s, 0)` are nearly holomorphic. -/
theorem isNearlyHolomorphic_shiftedDisc (s : ℝ) :
    (shiftedDisc s).IsNearlyHolomorphic Flat.symplectic Flat.complexStructure := by
  have hd := (isHolomorphic_disc_iff (c := fun _ _ => 0)).2 fun _ => rfl
  simp only [bent_zero] at hd
  have hc : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ fun _ : Surface =>
      (Pi.single 1 (s : ℂ) : Fin 3 → ℂ) := contMDiff_const
  have h (p : Surface) : mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (shiftedDisc s).toFun p =
      mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) disc.toFun p :=
    (((hd.1.mdifferentiable (by simp) p).hasMFDerivAt.add
      (hasMFDerivAt_const _ p)).mfderiv).trans (add_zero _)
  refine isNearlyHolomorphic_of_isHolomorphic (fun x w =>
    DFunLike.congr_fun (Flat.isAlmostComplexStructure.comp_self x) w) Flat.isTamed
      ⟨hd.1.add hc, fun p => ?_⟩
  rw [h p]
  exact hd.2 p

/-- The reflected disc is not nearly holomorphic. -/
theorem not_isNearlyHolomorphic_conjDisc :
    ¬ conjDisc.IsNearlyHolomorphic Flat.symplectic Flat.complexStructure := by
  rintro ⟨-, h⟩
  have h1 := (h middle (EuclideanSpace.single 1 1)).1
  have h2 : !₂[EuclideanSpace.single (1 : Fin 2) (1 : ℝ) 1,
      -EuclideanSpace.single (1 : Fin 2) (1 : ℝ) 0] = EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i <;> simp
  rw [h2, mfderiv_conjDisc, mfderiv_conjDisc, Disc.planeEquiv_single_zero,
    Disc.planeEquiv_single_one, mul_one] at h1
  have h3 := (congrArg (4 * ·) (symplectic_complexStructure _ _)).symm.trans_le
    (h1.trans_eq (symplectic_complexStructure _ _))
  have h4 (z : ℂ) : 4 * ∑ k, ‖(axis (conj (z * Complex.I)) - Complex.I • axis (conj z)) k‖ ^ 2 =
      16 * ‖z‖ ^ 2 := by
    rw [map_mul, Complex.conj_I, ← map_smul, ← map_sub,
      show conj z * -Complex.I - Complex.I • conj z = -2 * Complex.I * conj z by
        rw [smul_eq_mul]; ring]
    simp [Fin.sum_univ_three, axis]
    ring
  have h5 (z : ℂ) : ∑ k, ‖axis (conj z) k‖ ^ 2 = ‖z‖ ^ 2 := by simp [Fin.sum_univ_three, axis]
  have h6 := (h4 _).symm.trans_le (h3.trans_eq (h5 _))
  have h7 : 0 < ‖Disc.scale (Disc.index middle) (val middle)‖ := norm_pos_iff.2 (scale_ne_zero _)
  nlinarith

/-- In `ℂ³` the area of `b` and `a` is positive when `a` is near `i b`. -/
theorem le_form_of_near {a b : Fin 3 → ℂ}
    (h : 4 * ∑ k, ‖(a - Complex.I • b) k‖ ^ 2 ≤ ∑ k, ‖b k‖ ^ 2) :
    ∑ k, ‖b k‖ ^ 2 ≤ 4 * Flat.form ![b, a] := by
  have h1 : 3 / 4 * ∑ k, ‖b k‖ ^ 2 - ∑ k, ‖(a - Complex.I • b) k‖ ^ 2 ≤ Flat.form ![b, a] := by
    rw [Flat.form_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Pi.sub_apply, Pi.smul_apply, Complex.sub_re, Complex.sub_im, smul_eq_mul,
      Complex.I_mul_re, Complex.I_mul_im]
    nlinarith [sq_nonneg ((b k).re / 2 + ((a k).im - (b k).re)),
      sq_nonneg ((b k).im / 2 - ((a k).re + (b k).im))]
  have h2 : 0 ≤ ∑ k, ‖b k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- **Solutions are nearly holomorphic** when the perturbation is small. -/
theorem isNearlyHolomorphic_of_isSmall
    {Λ : Perturbation Flat.symplectic Flat.complexStructure cylinder} (hΛ : Λ.IsSmall (1 / 2))
    {u : BareMap cylinder} {k : Fin Λ.number} (hu : u.IsHolomorphic (Λ.branch u k)) :
    u.IsNearlyHolomorphic Flat.symplectic Flat.complexStructure := by
  refine ⟨hu.1, fun p v => ?_⟩
  intro a b
  have h0 : a = Λ.branch u k p (u.toFun p) b := ((isHolomorphic_iff fun p x w =>
    DFunLike.congr_fun ((Λ.isTamed_branch u k p).comp_self x) w).1 hu).2 p v
  have h1 := hΛ u k p (u.toFun p) b
  have h2 : a - Flat.complexStructure (u.toFun p) b =
    (Λ.branch u k p (u.toFun p) - Flat.complexStructure (u.toFun p)) b := congrArg (· - _) h0
  rw [← h2] at h1
  have h3 : 4 * Flat.symplectic.toFun (u.toFun p) ![a - Flat.complexStructure (u.toFun p) b,
      Flat.complexStructure (u.toFun p) (a - Flat.complexStructure (u.toFun p) b)] ≤
        Flat.symplectic.toFun (u.toFun p) ![b, Flat.complexStructure (u.toFun p) b] := by linarith
  exact ⟨h3, (symplectic_complexStructure (u.toFun p) b).trans_le (le_form_of_near
    ((congrArg (4 * ·) (symplectic_complexStructure (u.toFun p) _)).symm.trans_le
      (h3.trans_eq (symplectic_complexStructure (u.toFun p) b))))⟩

/-- No map with boundary on `ℝ³` is nearly holomorphic, but for the map of the empty surface. -/
theorem isEmpty_of_isNearlyHolomorphic {u : BareMap (range Flat.real)}
    (hu : u.IsNearlyHolomorphic Flat.symplectic Flat.complexStructure) : IsEmpty u.carrier := by
  have h1 (q) := hu.2 q (EuclideanSpace.single 1 1)
  have h2 : !₂[EuclideanSpace.single (1 : Fin 2) (1 : ℝ) 1,
      -EuclideanSpace.single (1 : Fin 2) (1 : ℝ) 0] = EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i <;> simp
  rw [h2] at h1
  refine ⟨fun p => (integral_pos_of_forall_pos (σ := Flat.symplectic) hu.1 (fun q hq => ?_)
    (fun q hq => ?_) p).ne' ?_⟩
  · have := Flat.isTamed (u.toFun q) _ hq
    linarith [(h1 q).2]
  · have h3 := (h1 q).1
    rw [hq, map_zero, sub_zero,
      (Flat.symplectic.toFun (u.toFun q)).map_coord_zero (m := ![0, 0]) 0 rfl] at h3
    by_contra h4
    linarith [Flat.isTamed (u.toFun q) _ h4]
  · rw [FlatPair.extDeriv_liouville]
    exact integral_pullback_extDeriv_eq_zero _ FlatPair.isSmoothForm_liouville
      (FlatPair.vanishesOn_liouville Subset.rfl) hu.1 u.mapsTo_boundary

/-! ### The dependence on the bare map -/

/-- A structure that follows the parameter of the disc is no perturbation. -/
theorem not_exists_parameter : ¬ ∃ Λ : Perturbation Flat.symplectic Flat.complexStructure cylinder,
    ∀ (f : Surface → ℂ) (hf : Continuous f) (hb : ∀ p, ‖val p‖ = 1 → ‖f p‖ = 1)
      (hc : ∀ c, ∃ p, f p ≠ c) (k : Fin Λ.number) (p : Surface) (x : Fin 3 → ℂ),
      Λ.branch (discMap f hf hb hc) k p x = bent (bump x * (val p).re) := by
  rintro ⟨Λ, h⟩
  obtain ⟨π, hπ⟩ := Λ.branch_isomorphic disc turnedDisc halfTurn isBiholomorphism_halfTurn
    (funext fun p => congrArg axis (neg_neg (val p)))
  have h1 := hπ ⟨0, Λ.number_pos⟩ (pole true) 0
  have h2 : bump 0 * (val (negPoint (pole true))).re = bump 0 * (val (pole true)).re :=
    bent_injective ((h _ _ _ _ _ _ _).symm.trans (h1.trans (h _ _ _ _ _ _ _)))
  rw [val_negPoint, val_pole, bump_zero] at h2
  norm_num [centre] at h2

/-- The discs `z ↦ (s Re z, 0, 0)` and `z ↦ (-s Re z, 0, 0)` are isomorphic, and far from
holomorphic.  A structure that is bent for one of them only is no perturbation. -/
theorem not_exists_flatDisc :
    ¬ ∃ Λ : Perturbation Flat.symplectic Flat.complexStructure (range Flat.real),
      ∀ (s : ℝ) (hs : s ≠ 0) (k : Fin Λ.number) (p : Surface) (x : Fin 3 → ℂ),
        Λ.branch (flatDisc hs) k p x = bent (raisedBump x * if 0 < s then 1 else 0) := by
  rintro ⟨Λ, h⟩
  obtain ⟨π, hπ⟩ := Λ.branch_isomorphic (flatDisc one_ne_zero)
    (flatDisc (neg_ne_zero.2 one_ne_zero)) halfTurn isBiholomorphism_halfTurn (funext fun p => by
      show (-1 * (-val p).re) • Flat.real _ = (1 * (val p).re) • Flat.real _
      rw [Complex.neg_re, neg_mul_neg])
  have h1 := bent_injective ((h _ _ _ _ _).symm.trans
    ((hπ ⟨0, Λ.number_pos⟩ middle (axis (2 * Complex.I))).trans (h _ _ _ _ _)))
  rw [raisedBump.one_of_mem_closedBall (Metric.mem_closedBall_self raisedBump.rIn_pos.le)] at h1
  norm_num at h1

/-- The discs `z ↦ (z, s, 0)` tend to `z ↦ (z, 0, 0)`. -/
theorem tendsto_shiftedDisc :
    Tendsto (fun s => (⟨shiftedDisc s, id⟩ : Σ v : BareMap cylinder, Surface → v.carrier)) (𝓝 0)
      ((shiftedDisc 0).approach ∅) := by
  simp only [approach, tendsto_iInf, tendsto_principal]
  rintro W - U ⟨hU, hu⟩ δ hδ
  obtain ⟨ε, hε, hU⟩ := exists_tube _ hU hu
  filter_upwards [Metric.ball_mem_nhds 0 hε] with s hs
  have hg (p : Surface) : (p, (shiftedDisc s).toFun p) ∈ U := hU p _ <| by
    show ‖axis (val p) + Pi.single 1 (s : ℂ) - (axis (val p) + Pi.single 1 ((0 : ℝ) : ℂ))‖ < ε
    rw [add_sub_add_left_eq_sub, ← Pi.single_sub, Pi.norm_single]
    simpa using hs
  exact ⟨⟨⊤, fun _ _ => trivial, isOpen_univ.isOpenEmbedding_subtypeVal,
    isHolomorphicUpTo_of_isHolomorphic
      (isHolomorphic_comp_coe BorderedRiemannSurface.isBiholomorphism_refl.1 _) (le_of_lt hδ)⟩,
    fun p _ => hg p, fun q hq => ⟨q, by_contra fun h => hq ⟨q, h, rfl⟩, hg q⟩⟩

/-- **A structure that jumps** when the disc is moved is no perturbation. -/
theorem not_exists_jump : ¬ ∃ Λ : Perturbation Flat.symplectic Flat.complexStructure cylinder,
    ∀ (s : ℝ) (k : Fin Λ.number) (p : Surface) (x : Fin 3 → ℂ),
      Λ.branch (shiftedDisc s) k p x = bent (bump x * if s = 0 then 1 else 0) := by
  rintro ⟨Λ, h⟩
  have h1 := (tendsto_shiftedDisc.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).eventually
    (Λ.continuity (shiftedDisc 0) ∅ ∅ isOpen_empty (by simp) (1 / 2) (by norm_num))
  obtain ⟨s, hs, hs0 : s ≠ 0⟩ := (h1.and eventually_mem_nhdsWithin).exists
  obtain ⟨π, hπ⟩ := hs (isNearlyHolomorphic_shiftedDisc s)
  have h2 := hπ ⟨0, Λ.number_pos⟩ middle (notMem_empty _) 0
  rw [h, h, isWithin_bent_iff (by norm_num), if_neg hs0, if_pos rfl, bump_zero] at h2
  norm_num at h2

/-- The bump function on the side `Re z₃ > 0` only. -/
def halfBump (x : Fin 3 → ℂ) : ℝ := bump x * Real.smoothTransition (4 * (x 2).re)

/-- The bump function on one side is one at the point `(0, 0, 1/4)`. -/
theorem halfBump_single : halfBump (Pi.single 2 (1 / 4)) = 1 := by
  have h : Pi.single 2 (1 / 4) ∈ Metric.closedBall (0 : Fin 3 → ℂ) (1 / 4) := by
    rw [mem_closedBall_zero_iff, Pi.norm_single]
    norm_num
  rw [halfBump, bump.one_of_mem_closedBall h, one_mul]
  norm_num [Real.smoothTransition.one_of_one_le]

/-- On the other side it vanishes. -/
theorem halfBump_neg_single : halfBump (-Pi.single 2 (1 / 4)) = 0 := by
  rw [halfBump, Real.smoothTransition.zero_of_nonpos (by norm_num), mul_zero]

/-- **The branches are whole.**  The two structures that are bent on one side each do not tend to
the two structures that are bent on both sides and on none, although they agree with these at each
point, up to order. -/
theorem not_exists_exchange :
    ¬ ∃ (Λ : Perturbation Flat.symplectic Flat.complexStructure cylinder)
      (e : Fin 2 ≃ Fin Λ.number), ∀ (s : ℝ) (p : Surface) (x : Fin 3 → ℂ),
        Λ.branch (shiftedDisc s) (e 0) p x =
          bent (halfBump x + if s = 0 then halfBump (-x) else 0) ∧
        Λ.branch (shiftedDisc s) (e 1) p x = bent (if s = 0 then 0 else halfBump (-x)) := by
  rintro ⟨Λ, e, h⟩
  have h1 := (tendsto_shiftedDisc.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).eventually
    (Λ.continuity (shiftedDisc 0) ∅ ∅ isOpen_empty (by simp) (1 / 2) (by norm_num))
  obtain ⟨s, hs, hs0 : s ≠ 0⟩ := (h1.and eventually_mem_nhdsWithin).exists
  obtain ⟨π, hπ⟩ := hs (isNearlyHolomorphic_shiftedDisc s)
  have h2 := hπ (e 0) middle (notMem_empty _)
  obtain ⟨j, hj⟩ := e.surjective (π (e 0))
  rw [← hj] at h2
  have h3 := h2 (Pi.single 2 (1 / 4))
  have h4 := h2 (-Pi.single 2 (1 / 4))
  rw [(h 0 _ _).1, if_pos rfl] at h3 h4
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · rw [(h s _ _).1, isWithin_bent_iff (by norm_num), if_neg hs0, neg_neg, halfBump_single,
      halfBump_neg_single] at h4
    norm_num at h4
  · rw [(h s _ _).2, isWithin_bent_iff (by norm_num), if_neg hs0, halfBump_single,
      halfBump_neg_single] at h3
    norm_num at h3

/-- **The branches keep their weights.**  Two branches that agree for the disc `z ↦ (z, 0, 0)` stay
close to each other when the disc is moved, so the second of them can't go over to a third one. -/
theorem not_exists_reweighted :
    ¬ ∃ (Λ : Perturbation Flat.symplectic Flat.complexStructure cylinder)
      (e : Fin 3 ≃ Fin Λ.number), ∀ (s : ℝ) (k : Fin 3) (p : Surface) (x : Fin 3 → ℂ),
        Λ.branch (shiftedDisc s) (e k) p x = bent (if k = 0 ∨ k = 1 ∧ s = 0 then 0 else bump x) := by
  rintro ⟨Λ, e, h⟩
  have h1 := (tendsto_shiftedDisc.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).eventually
    (Λ.continuity (shiftedDisc 0) ∅ ∅ isOpen_empty (by simp) (1 / 2) (by norm_num))
  obtain ⟨s, hs, hs0 : s ≠ 0⟩ := (h1.and eventually_mem_nhdsWithin).exists
  obtain ⟨π, hπ⟩ := hs (isNearlyHolomorphic_shiftedDisc s)
  have h2 (k : Fin 3) (hk : k = 0 ∨ k = 1) : π (e k) = e 0 := by
    obtain ⟨j, hj⟩ := e.surjective (π (e k))
    have h3 := hπ (e k) middle (notMem_empty _) 0
    rw [← hj, h, h, isWithin_bent_iff (by norm_num), bump_zero,
      if_pos (show k = 0 ∨ k = 1 ∧ (0 : ℝ) = 0 by simpa using hk), sub_zero] at h3
    rcases eq_or_ne j 0 with rfl | h4
    · exact hj.symm
    · rw [if_neg fun h5 => hs0 (h5.resolve_left h4).2] at h3
      norm_num at h3
  exact absurd (e.injective (π.injective ((h2 0 (.inl rfl)).trans (h2 1 (.inr rfl)).symm)))
    (by decide)

open Classical in
/-- **Far from holomorphic maps** the branches may jump.  With boundary on `ℝ³`, where no map is
nearly holomorphic, the structure can be bent for the maps to the plane `z₁ = 0` alone. -/
theorem exists_branch_eq_ite :
    ∃ Λ : Perturbation Flat.symplectic Flat.complexStructure (range Flat.real), ∀ u k p x,
      Λ.branch u k p x = bent (raisedBump x * if ∀ q, u.toFun q 1 = 0 then 1 else 0) := by
  refine ⟨{
    isTamed := Flat.isTamed
    number := 1
    number_pos := one_pos
    branch := fun u _ _ x => bent (raisedBump x * if ∀ q, u.toFun q 1 = 0 then 1 else 0)
    contMDiff := fun u _ => contMDiff_bent
      ((raisedBump.contDiff.mul contDiff_const).contMDiff.comp contMDiff_snd)
    isTamed_branch := fun u _ _ => isTamed_bent (raisedBump.contDiff.mul contDiff_const) fun x => by
      rw [abs_mul, abs_of_nonneg raisedBump.nonneg]
      exact mul_le_one₀ raisedBump.le_one (abs_nonneg _) (by split_ifs <;> simp)
    exists_support := ⟨_, isCompact_closedBall _ (1 / 2), disjoint_range_real,
      fun u _ _ x hx => by
        rw [raisedBump.zero_of_le_dist (le_of_lt (not_le.1 hx)), zero_mul]
        exact bent_zero⟩
    branch_isomorphic := fun u v e _ h => ⟨1, fun _ p x => by
      rw [← h]
      exact congrArg (fun t => bent (raisedBump x * t))
        (if_congr (e.surjective.forall (p := fun q => v.toFun q 1 = 0)) rfl rfl)⟩
    continuity := fun _ _ _ _ _ _ _ => .of_forall fun q hq =>
      ⟨1, fun _ p => ((isEmpty_of_isNearlyHolomorphic hq).false (q.2 p)).elim⟩ },
    fun _ _ _ _ => rfl⟩

open Classical in
/-- The branches have no order: isomorphic maps may have them in different orders. -/
theorem exists_branch_ne :
    ∃ (Λ : Perturbation Flat.symplectic Flat.complexStructure cylinder) (k : Fin Λ.number)
      (p : Surface) (x : Fin 3 → ℂ),
      Λ.branch turnedDisc k (negPoint p) x ≠ Λ.branch disc k p x := by
  have hne : turnedDisc ≠ disc := fun h => by
    injection h with _ _ _ h
    exact centre_ne_zero true (neg_eq_self.1 (axis_injective (congrFun h (pole true))))
  let σ (u : BareMap cylinder) : Equiv.Perm (Fin 2) := if u = disc then 1 else Equiv.swap 0 1
  refine ⟨bentBy two_pos (fun u k _ => (σ u k : ℕ)) (fun u k _ => by
      rw [Nat.abs_cast]
      exact_mod_cast Nat.le_of_lt_succ (σ u k).2) (fun _ _ => contMDiff_const)
    fun u _ _ _ _ _ hε => .of_forall fun q => ⟨(σ u).trans (σ q.1).symm, fun k _ _ => by
      simpa using hε.le⟩, 0, middle, 0, fun h => ?_⟩
  have h1 : ((σ turnedDisc 0 : ℕ) : ℝ) * bump 0 = (σ disc 0 : ℕ) * bump 0 := bent_injective h
  simp [σ, hne, bump_zero] at h1

/-- The height of a point of a bare map. -/
def height (u : BareMap cylinder) (p : u.carrier) : ℝ := (u.toFun p 1).re

/-- The heights of two points differ by at most the distance of their images. -/
theorem abs_height_sub_le {u v : BareMap cylinder} (p : u.carrier) (q : v.carrier) :
    |height v q - height u p| ≤ ‖v.toFun q - u.toFun p‖ := by
  rw [height, height, ← Complex.sub_re, ← Pi.sub_apply]
  exact (Complex.abs_re_le_norm _).trans (norm_le_pi_norm _ 1)

/-- The height is a continuous function on the domain. -/
theorem continuous_height (u : BareMap cylinder) : Continuous (height u) :=
  Complex.continuous_re.comp ((continuous_apply 1).comp u.continuous_toFun)

/-- The height is bounded below, since the domain is compact. -/
theorem bddBelow_height (u : BareMap cylinder) : BddBelow (range (height u)) :=
  (isCompact_range (continuous_height u)).bddBelow

/-- The longest gap between the heights of a bare map, up to the height of the point `p`. -/
def gap (u : BareMap cylinder) (p : u.carrier) : ℝ := longestGap (height u) p

/-- The longest gap is not negative. -/
theorem zero_le_gap (u : BareMap cylinder) (p : u.carrier) : 0 ≤ gap u p :=
  le_csSup (bddAbove_gapLengths (bddBelow_height u)) zero_mem_gapLengths

/-- The longest gap up to a point is constant on the components of the domain. -/
theorem isLocallyConstant_gap (u : BareMap cylinder) : IsLocallyConstant (gap u) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun p => ?_
  filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := p))] with q hq
  exact longestGap_eq isPreconnected_connectedComponent (continuous_height u).continuousOn
    (bddBelow_height u) hq mem_connectedComponent

/-- The longest gap is continuous, also when the domain breaks. -/
theorem eventually_gap (u : BareMap cylinder) (P : Finset u.carrier) {O : Set u.carrier}
    (hO : IsOpen O) (hP : ↑P ⊆ O) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in u.approach P, ∀ p ∉ O, |gap q.1 (q.2 p) - gap u p| ≤ ε := by
  have hn (j : u.carrier) : IsOpen {r | ‖u.toFun r - u.toFun j‖ < ε / 8} :=
    isOpen_lt (u.continuous_toFun.sub continuous_const).norm continuous_const
  have hr (j : u.carrier) : ∃ r ∉ P, ‖u.toFun r - u.toFun j‖ < ε / 8 := by
    have := neBot_punctured u j
    obtain ⟨r, hr, hrP⟩ := ((infinite_of_mem_nhds j ((hn j).mem_nhds (by simp [hε]))).sdiff
      P.finite_toSet).nonempty
    exact ⟨r, hrP, hr⟩
  choose r hrP hr using hr
  let W : Set u.carrier := (O ∩ ⋃ j ∈ P, {r | ‖u.toFun r - u.toFun j‖ < ε / 8}) \ (r '' P)
  have hW : IsOpen W ∧ ↑P ⊆ W :=
    ⟨(hO.inter (isOpen_biUnion fun j _ => hn j)).sdiff (P.finite_toSet.image r).isClosed,
      fun j hj => ⟨⟨hP hj, mem_biUnion hj (by simp [hε])⟩, fun ⟨k, _, h⟩ => hrP k (h ▸ hj)⟩⟩
  let U : Set (u.carrier × (Fin 3 → ℂ)) := {p | ‖p.2 - u.toFun p.1‖ < ε / 4}
  have hU : IsOpen U ∧ ∀ p, (p, u.toFun p) ∈ U :=
    ⟨isOpen_lt (continuous_snd.sub (u.continuous_toFun.comp continuous_fst)).norm
      continuous_const, fun p => by simp [U, hε]⟩
  filter_upwards [eventually_isCloseOff hW.1 hW.2 hU.1 hU.2 one_pos]
  rintro ⟨v, ψ⟩ ⟨-, h1, h2⟩ p hp
  have h1 (p) (hp : p ∉ W) : ‖v.toFun (ψ p) - u.toFun p‖ < ε / 4 := h1 p hp
  have hv (q : v.carrier) : ∃ p, |height v q - height u p| ≤ ε / 2 := by
    by_cases hq : q ∈ ψ '' Wᶜ
    · obtain ⟨p, hp, rfl⟩ := hq
      exact ⟨p, (abs_height_sub_le _ _).trans (by linarith [h1 p hp])⟩
    · obtain ⟨p, -, hp : ‖v.toFun q - u.toFun p‖ < ε / 4⟩ := h2 q hq
      exact ⟨p, (abs_height_sub_le _ _).trans (by linarith)⟩
  have hu (p : u.carrier) : ∃ q, |height v q - height u p| ≤ ε / 2 := by
    by_cases hp : p ∈ W
    · obtain ⟨j, hj, hpj : ‖u.toFun p - u.toFun j‖ < ε / 8⟩ := mem_iUnion₂.1 hp.1.2
      refine ⟨ψ (r j), (abs_height_sub_le _ _).trans ?_⟩
      have h3 := h1 (r j) fun h => h.2 ⟨j, hj, rfl⟩
      have h4 : v.toFun (ψ (r j)) - u.toFun p = (v.toFun (ψ (r j)) - u.toFun (r j)) +
          ((u.toFun (r j) - u.toFun j) - (u.toFun p - u.toFun j)) := by abel
      rw [h4]
      linarith [norm_add_le (v.toFun (ψ (r j)) - u.toFun (r j))
        ((u.toFun (r j) - u.toFun j) - (u.toFun p - u.toFun j)), hr j,
        norm_sub_le (u.toFun (r j) - u.toFun j) (u.toFun p - u.toFun j)]
    · exact ⟨ψ p, (abs_height_sub_le _ _).trans (by linarith [h1 p hp])⟩
  have hp : |height v (ψ p) - height u p| ≤ ε / 2 :=
    (abs_height_sub_le _ _).trans (by linarith [h1 p fun h => hp h.1.1])
  have h3 := longestGap_le (bddBelow_height u) hv hu hp
  simp only [abs_sub_comm (height v _)] at hv hu hp
  have h4 := longestGap_le (bddBelow_height v) hu hv hp
  exact abs_sub_le_iff.2 ⟨by rw [gap, gap]; linarith, by rw [gap, gap]; linarith⟩

/-- Two discs at different heights. -/
abbrev twoHeights : BareMap cylinder where
  carrier := Surface ⊕ Surface
  toFun := Sum.elim (fun p => axis (val p)) fun p => axis (val p) + Pi.single 1 1
  continuous_toFun := (axis.continuous.comp continuous_val).sumElim
    ((axis.continuous.comp continuous_val).add continuous_const)
  mapsTo_boundary := by
    rw [ModelWithCorners.boundary_disjointUnion]
    rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) <;> have hp := (mem_boundary_iff p).1 hp
    · exact axis_mem_cylinder.2 hp
    · simpa [cylinder, axis] using hp
  isBare := by
    rintro (p | p) <;> obtain ⟨q, hq⟩ := exists_val_ne (val p)
    · exact ⟨.inl q, (isPreconnected_range continuous_inl).subset_connectedComponent ⟨p, rfl⟩
        ⟨q, rfl⟩, fun h => hq (axis_injective h)⟩
    · exact ⟨.inr q, (isPreconnected_range continuous_inr).subset_connectedComponent ⟨p, rfl⟩
        ⟨q, rfl⟩, fun h => hq (axis_injective (add_right_cancel h))⟩

/-- The structure may depend on the point of the domain: here it is bent on one of two discs. -/
theorem exists_branch_inl_ne_inr :
    ∃ (Λ : Perturbation Flat.symplectic Flat.complexStructure cylinder) (k : Fin Λ.number),
      Λ.branch twoHeights k (.inl middle) 0 ≠ Λ.branch twoHeights k (.inr middle) 0 := by
  refine ⟨bentBy one_pos (fun u _ p => min (gap u p) 1) (fun u _ p =>
    abs_le.2 ⟨le_min (by linarith [zero_le_gap u p]) (by norm_num), min_le_right _ _⟩) (fun u _ p =>
    contMDiffAt_const.congr_of_eventuallyEq (((isLocallyConstant_gap u).comp
      (min · 1)).eventually_eq p)) fun u P O hO hP ε hε => ?_, 0, fun h => ?_⟩
  · filter_upwards [eventually_gap u P hO hP hε] with q hq
    refine ⟨1, fun _ p hp => (abs_min_sub_min_le_max _ _ _ _).trans ?_⟩
    rw [sub_self, abs_zero]
    exact max_le (hq p hp) hε.le
  have h1 : min (gap twoHeights (.inl middle)) 1 * bump 0 =
      min (gap twoHeights (.inr middle)) 1 * bump 0 := bent_injective h
  have hl (p) : height twoHeights (.inl p) = 0 := by simp [height, axis]
  have hr (p) : height twoHeights (.inr p) = 1 := by simp [height, axis]
  have h2 : gap twoHeights (.inl middle) ≤ 0 := by
    refine csSup_le ⟨0, zero_mem_gapLengths⟩ ?_
    rintro s ⟨t, ⟨p | p, hp⟩, hs, -⟩
    · linarith [hl p, hl middle]
    · linarith [hr p, hl middle]
  have h3 : 1 ≤ gap twoHeights (.inr middle) := by
    refine le_csSup (bddAbove_gapLengths (bddBelow_height _)) ⟨0, ⟨.inl middle, (hl _).le⟩,
      by rw [hr, zero_add], ?_⟩
    rintro (p | p) hp
    · exact absurd hp.1 (by rw [hl]; exact lt_irrefl 0)
    · exact absurd hp.2 (by rw [hr, zero_add]; exact lt_irrefl 1)
  rw [bump_zero, mul_one, mul_one, min_eq_right h3] at h1
  linarith [min_le_left (gap twoHeights (.inl middle)) 1]

end SkeinCount.PerturbationSanity

/-! ### The maps that are perturbed -/

namespace Supplements.PerturbationTest

open AlgebraicTopology SkeinCount

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- **Class by class.**  For perturbations `Λ A`, one for each class `A`, with the same number of
branches and with one compact support, there is one perturbation with the branches of `Λ A` at the
bare maps of class `A`. -/
theorem exists_forall_hasClass [FiniteDimensional ℝ E] [T4Space X] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
    (hi : IsClosedEmbedding i)
    (Λ : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →
      Perturbation σ J (range i)) {N : ℕ} (hN : ∀ A, (Λ A).number = N)
    (hK : ∃ K, IsCompact K ∧ Disjoint K (range i) ∧
      ∀ A u k p, ∀ x ∉ K, (Λ A).branch u k p x = J x) :
    ∃ (Λ' : Perturbation σ J (range i)) (e : ∀ A, Fin Λ'.number ≃ Fin (Λ A).number),
      ∀ A u, HasClass (range i) u.toFun A → ∀ k, Λ'.branch u k = (Λ A).branch u (e A k) :=
  exists_perturbation_forall_hasClass hi Λ hN hK

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- **Constant components** solve the equation for every structure. -/
theorem mfderiv_eq_of_constant {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {f : S → X} {p : S}
    (h : ∀ q ∈ connectedComponent p, f q = f p)
    (A : TangentSpace 𝓘(ℝ, E) (f p) →L[ℝ] TangentSpace 𝓘(ℝ, E) (f p)) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f p (EuclideanSpace.single 0 (1 : ℝ)) =
      A (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f p (EuclideanSpace.single 1 (1 : ℝ))) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  have h1 : f =ᶠ[𝓝 p] fun _ => f p :=
    eventually_of_mem (isOpen_connectedComponent.mem_nhds mem_connectedComponent) h
  have h2 : mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f p = 0 := h1.mfderiv_eq.trans mfderiv_const
  rw [h2]
  exact (map_zero A).symm

/-- **All maps.**  A perturbation extends to the maps with constant components.  There is no
perturbation at these, and at the other components the branches are those of the bare map that the
map is there, up to order. -/
theorem exists_extension {L : Set X} (Λ : Perturbation σ J L) :
    ∃ B : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [BorderedRiemannSurface S] [CompactSpace S] (f : S → X), Continuous f →
        MapsTo f ((𝓡∂ 2).boundary S) L → Fin Λ.number → S →
          ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
      ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [BorderedRiemannSurface S] [CompactSpace S] (f : S → X) (hf : Continuous f)
        (hL : MapsTo f ((𝓡∂ 2).boundary S) L),
        (∀ k, ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
          fun q : S × X => Bundle.TotalSpace.mk'
            (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
            (B S f hf hL k q.1 q.2)) ∧
        (∀ k p, σ.IsTamed (B S f hf hL k p)) ∧
        (∀ k p, (∀ q ∈ connectedComponent p, f q = f p) → B S f hf hL k p = J) ∧
        ∀ (u : BareMap L) (U : Opens S), (∀ p, p ∈ U ↔ ∃ q ∈ connectedComponent p, f q ≠ f p) →
          ∀ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ U, BorderedRiemannSurface.IsBiholomorphism e →
            (∀ p, f (e p) = u.toFun p) →
              ∃ π : Equiv.Perm (Fin Λ.number), ∀ k p x,
                B S f hf hL (π k) (e p) x = Λ.branch u k p x :=
  exists_perturbation_extension Λ

end Supplements.PerturbationTest

end
