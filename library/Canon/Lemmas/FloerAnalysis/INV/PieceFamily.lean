/-
A circle inside the piece of a plane model in place of the circle at its first puncture.
-/
import Canon.Lemmas.FloerAnalysis.INV.PieceModel
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Surface.CircleImmersion
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Round circles of a piece in place of a boundary circle

In a plane model of the piece of a basepoint off a pointed family, let the circle at the puncture
zero be at no other puncture.  Then a round circle about zero through no puncture can take its
place: the part of the piece outside it keeps the basepoint, and the part inside joins the piece
on the other side of the replaced circle.

## Main results

* `FloerAnalysis.INV.closure_image_diff_subset`: closures of images of compact plane sets.
* `FloerAnalysis.INV.IsPieceModel.exists_disc_ge`: the model near infinity.
* `FloerAnalysis.INV.IsPieceModel.isPointedFamily_update`: the family stays pointed.
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.INV

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A component of a set is relatively closed in it. -/
theorem closure_connectedComponentIn_inter_subset {Y : Type*} [TopologicalSpace Y] {F : Set Y}
    {x : Y} (hx : x ∈ F) :
    closure (connectedComponentIn F x) ∩ F ⊆ connectedComponentIn F x := fun y hy =>
  (isPreconnected_connectedComponentIn.subset_closure (subset_insert y _)
      (insert_subset hy.1 subset_closure)).subset_connectedComponentIn
    (mem_insert_of_mem y (mem_connectedComponentIn hx))
    (insert_subset hy.2 (connectedComponentIn_subset F x)) (mem_insert y _)

/-- A relatively closed preconnected open subset of a set is the component of each of its
points. -/
theorem connectedComponentIn_eq_of_isOpen {Y : Type*} [TopologicalSpace Y] {F M : Set Y} {x : Y}
    (hMo : IsOpen M) (hM : IsPreconnected M) (hMF : M ⊆ F) (hcl : closure M ∩ F ⊆ M)
    (hx : x ∈ M) : connectedComponentIn F x = M :=
  Subset.antisymm
    (isPreconnected_connectedComponentIn.subset_left_of_subset_union hMo
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
      (fun y hy => (em (y ∈ closure M)).imp
        (fun h => hcl ⟨h, connectedComponentIn_subset _ _ hy⟩) fun h => h)
      ⟨x, mem_connectedComponentIn (hMF hx), hx⟩)
    (hM.subset_connectedComponentIn hx hMF)

/-- A point of norm near one is near the unit circle. -/
theorem mem_thickening_sphere {ζ : ℂ} {δ : ℝ} (h : |‖ζ‖ - 1| < δ) (hζ : ζ ≠ 0) :
    ζ ∈ thickening δ (sphere (0 : ℂ) 1) := by
  have hn := norm_pos_iff.2 hζ
  refine mem_thickening_iff.2 ⟨(‖ζ‖⁻¹ : ℝ) • ζ, ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  · rw [dist_eq_norm, show ζ - (‖ζ‖⁻¹ : ℝ) • ζ = (1 - ‖ζ‖⁻¹) • ζ by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs, ← abs_norm ζ, ← abs_mul, abs_norm, sub_mul, one_mul,
      inv_mul_cancel₀ hn.ne']
    exact h

/-- An immersion of an open set of the plane into a surface is open there. -/
theorem isOpen_image_of_injective_mfderiv [IsManifold 𝓘(ℝ, ℂ) ∞ X] {g : ℂ → X} {V W : Set ℂ}
    (hV : IsOpen V) (hg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g V)
    (hg' : ∀ z ∈ V, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z)) (hW : IsOpen W) (hWV : W ⊆ V) :
    IsOpen (g '' W) := by
  refine Manifold.isOpen_image_of_isLocalDiffeomorphAt (I := 𝓘(ℝ, ℂ)) (n := ∞) hW fun z hz => ?_
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · filter_upwards [hV.mem_nhds (hWV hz)] with y hy using hg.contMDiffAt (hV.mem_nhds hy)
  · let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z
    exact ⟨hg' z (hWV hz), LinearMap.surjective_of_injective (f := L.toLinearMap) (hg' z (hWV hz))⟩

/-- The image of a round circle of the plane under an immersion injective on it is a smoothly
embedded circle. -/
theorem isSmoothEmbedding_comp_circle [T2Space X] [IsManifold 𝓘(ℝ, ℂ) ∞ X] {g : ℂ → X}
    {V : Set ℂ} (hV : IsOpen V) (hg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g V)
    (hg' : ∀ z ∈ V, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z)) {r : ℝ} (hr : 0 < r)
    (hrV : sphere (0 : ℂ) r ⊆ V) (hinj : InjOn g (sphere 0 r)) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun u : Circle => g ((r : ℂ) * u) := by
  have hmem : ∀ u : Circle, (r : ℂ) * u ∈ sphere (0 : ℂ) r := fun u => by
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Circle.norm_coe, mul_one]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hm : ContDiff ℝ ∞ fun z : ℂ => (r : ℂ) * z := contDiff_const.mul contDiff_id
  have hat : ∀ u : Circle, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ => g ((r : ℂ) * z)) u :=
    fun u => (hg.contMDiffAt (hV.mem_nhds (hrV (hmem u)))).comp
      (f := fun z : ℂ => (r : ℂ) * z) (u : ℂ) hm.contDiffAt.contMDiffAt
  refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2 ⟨fun u => ?_, ?_, ?_⟩
  · exact (hat u).comp (f := fun u : Circle => (u : ℂ)) u (Manifold.contMDiff_circle_coe u)
  · exact fun u v huv => Subtype.ext (mul_left_cancel₀ hrC (hinj (hmem u) (hmem v) huv))
  · intro u
    rw [show (fun u : Circle => g ((r : ℂ) * u)) =
        (fun z : ℂ => g ((r : ℂ) * z)) ∘ fun u : Circle => (u : ℂ) from rfl,
      mfderiv_comp u ((hat u).mdifferentiableAt (by simp))
        ((Manifold.contMDiff_circle_coe (n := ∞) u).mdifferentiableAt (by simp))]
    refine Injective.comp (g := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => g ((r : ℂ) * z)) (u : ℂ)) ?_
      (Surface.CircleImmersion.injective_mfderiv_coe u)
    refine injective_mfderiv_comp_plane (g := g) hm.contDiffAt ?_
      (hg.contMDiffAt (hV.mem_nhds (hrV (hmem u)))) (hg' _ (hrV (hmem u)))
    have hd : HasFDerivAt (fun z : ℂ => (r : ℂ) * z)
        ((r : ℂ) • ContinuousLinearMap.id ℝ ℂ) (u : ℂ) := (hasFDerivAt_id _).const_mul (r : ℂ)
    erw [hd.fderiv]
    exact fun a b hab => mul_left_cancel₀ hrC (by simpa using hab)

/-- The closure of the image of a compact plane set without punctures lies in this image and the
circles of the ends at its punctures. -/
theorem closure_image_diff_subset [T2Space X] {f : ℂ → X} {P : Set ℂ} (hP : P.Finite)
    (hf : ContinuousOn f Pᶜ) {C : Set X} {K : Set ℂ} (hK : IsCompact K)
    (hend : ∀ p ∈ P ∩ K, ∃ A ε, IsSmoothEnd 𝓘(ℝ, ℂ) f p 0 A ε ∧ A '' sphere 0 1 ⊆ C) :
    closure (f '' (K \ P)) ⊆ f '' (K \ P) ∪ C := by
  intro x hx
  by_contra hxn
  choose A ε hA hAC using hend
  have htube : ∀ p (hp : p ∈ P ∩ K), ∃ s > 0, s < ε p hp ∧
      x ∉ A p hp '' {ζ | 1 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1 + s} := by
    intro p hp
    set O : Set ℂ := unitAnnulus (ε p hp) ∩ A p hp ⁻¹' {x}ᶜ
    have hO : IsOpen O := (hA p hp).contMDiffOn.continuousOn.isOpen_inter_preimage
      (isOpen_unitAnnulus _) isOpen_compl_singleton
    have hsph : sphere (0 : ℂ) 1 ⊆ O := fun ζ hζ => by
      refine ⟨?_, fun h => hxn (Or.inr (hAC p hp ⟨ζ, hζ, h⟩))⟩
      show |‖ζ‖ - 1| < ε p hp
      rw [mem_sphere_zero_iff_norm.1 hζ, sub_self, abs_zero]
      exact (hA p hp).pos
    obtain ⟨δ, hδ, hδO⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hO hsph
    refine ⟨min δ (ε p hp) / 2, by have := (hA p hp).pos; positivity,
      by linarith [min_le_right δ (ε p hp), (hA p hp).pos], ?_⟩
    rintro ⟨ζ, ⟨h1, h2⟩, hζx⟩
    refine (hδO (mem_thickening_sphere ?_ (norm_pos_iff.1 (zero_lt_one.trans_le h1)))).2 hζx
    rw [abs_of_nonneg (sub_nonneg.2 h1)]
    linarith [min_le_left δ (ε p hp)]
  choose s hs hsε hsx using htube
  have hclosed : ∀ p hp, IsClosed (A p hp '' {ζ | 1 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1 + s p hp}) := fun p hp => by
    have hc : IsCompact {ζ : ℂ | 1 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1 + s p hp} :=
      (isCompact_closedBall (0 : ℂ) (1 + s p hp)).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const))
        fun ζ hζ => mem_closedBall_zero_iff.2 hζ.2
    refine (hc.image_of_continuousOn ((hA p hp).contMDiffOn.continuousOn.mono ?_)).isClosed
    rintro ζ ⟨h1, h2⟩
    show |‖ζ‖ - 1| < ε p hp
    rw [abs_of_nonneg (sub_nonneg.2 h1)]
    exact (sub_le_iff_le_add'.2 h2).trans_lt (hsε p hp)
  have := (hP.inter_of_left K).to_subtype
  set K' : Set ℂ := K \ ⋃ q : ↥(P ∩ K), ball (q : ℂ) (s q q.2)
  have hK'P : K' ⊆ K \ P := fun z hz =>
    ⟨hz.1, fun hzP => hz.2 (mem_iUnion.2 ⟨⟨z, hzP, hz.1⟩, mem_ball_self (hs z ⟨hzP, hz.1⟩)⟩)⟩
  have hK'c : IsClosed (f '' K') :=
    ((hK.diff (isOpen_iUnion fun q : ↥(P ∩ K) => isOpen_ball)).image_of_continuousOn
      (hf.mono fun z hz => (hK'P hz).2)).isClosed
  have hsub : f '' (K \ P) ⊆
      f '' K' ∪ ⋃ q : ↥(P ∩ K), A q q.2 '' {ζ | 1 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1 + s q q.2} := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases hzb : z ∈ ⋃ q : ↥(P ∩ K), ball (q : ℂ) (s q q.2)
    · obtain ⟨⟨p, hp⟩, hzp⟩ := mem_iUnion.1 hzb
      rw [mem_ball, dist_eq_norm] at hzp
      have hne : z - p ≠ 0 := sub_ne_zero.2 fun e => hz.2 (e ▸ hp.1)
      have hρ := norm_pos_iff.2 hne
      have hn : ‖((1 + ‖z - p‖) / ‖z - p‖ : ℝ) • (z - p)‖ = 1 + ‖z - p‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hρ.ne']
      refine Or.inr (mem_iUnion.2 ⟨⟨p, hp⟩,
        ((1 + ‖z - p‖) / ‖z - p‖ : ℝ) • (z - p), ?_, ?_⟩)
      · show 1 ≤ ‖_‖ ∧ ‖_‖ ≤ 1 + s p hp
        rw [hn]
        exact ⟨le_add_of_nonneg_right hρ.le, add_le_add (by norm_num) hzp.le⟩
      · rw [(hA p hp).eq _ (show |_ - 1| < ε p hp by
          rw [hn, add_sub_cancel_left, abs_of_pos hρ]; exact hzp.le.trans_lt (hsε p hp))
              (by rw [hn]; exact
              lt_add_of_pos_right _ hρ)]
        congr 1
        rw [radialMap, hn, smul_smul, add_zero, add_sub_cancel_left,
          show ‖z - p‖ / (1 + ‖z - p‖) * ((1 + ‖z - p‖) / ‖z - p‖) = 1 by field_simp, one_smul,
          add_sub_cancel]
    · exact Or.inl ⟨z, ⟨hz.1, hzb⟩, rfl⟩
  have hcl : IsClosed (f '' K' ∪ ⋃ q : ↥(P ∩ K), A q q.2 '' {ζ | 1 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1 + s q q.2}) :=
    hK'c.union (isClosed_iUnion_of_finite fun q => hclosed q q.2)
  rcases hcl.closure_subset_iff.2 hsub hx with h | h
  · exact hxn (Or.inl (image_mono hK'P h))
  · obtain ⟨q, hq⟩ := mem_iUnion.1 h
    exact hsx q q.2 hq

variable {k d : ℕ} {w : Fin k → X} {γ : Fin d → Circle → X} {j : Fin k} {N : ℕ} {f : ℂ → X}
  {idx : ℕ → Fin d}

namespace IsPieceModel

variable (h : IsPieceModel w γ j N f idx)
include h

/-- The model misses the circles. -/
theorem notMem_iUnion {z : ℂ} (hz : z ∉ axisPoint '' Iic N) : f z ∉ ⋃ i, range (γ i) :=
  connectedComponentIn_subset _ _ (h.image_eq.subset ⟨z, hz, rfl⟩).1

/-- The model misses the circles. -/
theorem disjoint_range (l : Fin d) : Disjoint (range (γ l)) (f '' (axisPoint '' Iic N)ᶜ) :=
  disjoint_right.2 fun _ ⟨_, hz, e⟩ hy => h.notMem_iUnion hz (e ▸ mem_iUnion.2 ⟨l, hy⟩)

/-- The model misses the basepoints. -/
theorem ne_basepoint (hγ : IsPointedFamily w γ) {z : ℂ} (hz : z ∉ axisPoint '' Iic N)
    (m : Fin k) : f z ≠ w m := fun e => by
  obtain ⟨h1, h2⟩ := h.image_eq.subset ⟨z, hz, rfl⟩
  rw [e] at h1 h2
  exact h2 (congrArg w ((hγ.component (w j) (hγ.notMem j)).unique h1
    (mem_connectedComponentIn (hγ.notMem j))))

omit [TopologicalSpace X] [ChartedSpace ℂ X] h in
/-- No point beyond the last nested circle is a puncture. -/
theorem notMem_axisPoint_of_lt {z : ℂ} (hz : nestedRadius N < ‖z‖) :
    z ∉ axisPoint '' Iic N := by
  rintro ⟨l, hl, rfl⟩
  rcases norm_axisPoint_cases l N with h' | h'
  · linarith [nestedRadius_pos N]
  · rcases l with _ | l
    · simp [axisPoint] at hz
      exact (nestedRadius_pos N).not_ge hz.le
    · rw [norm_axisPoint_succ, nestedRadius] at h'
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 12) (mem_Iic.1 hl)
      linarith [pow_pos (by norm_num : (0 : ℝ) < 12) N]

/-- Near infinity the model is a punctured disc about the basepoint. -/
theorem exists_disc_ge : ∃ (ψ : ℂ → X) (O : Set ℂ) (R₀ : ℝ), BP.IsDisc ψ O ∧
    nestedRadius N < R₀ ∧ closedBall 0 R₀⁻¹ ⊆ O ∧ ψ 0 = w j ∧
    ∀ R ≥ R₀, f '' sphere 0 R = ψ '' sphere 0 R⁻¹ ∧
      ψ '' closedBall 0 R⁻¹ = insert (w j) (f '' {z | R ≤ ‖z‖}) ∧
      ψ '' ball 0 R⁻¹ = insert (w j) (f '' {z | R < ‖z‖}) := by
  obtain ⟨ψ, O, hψ, h0, hψ0, hev⟩ := h.exists_disc
  obtain ⟨a, ha⟩ := eventually_atTop.1 hev
  obtain ⟨r, hr, hrO⟩ := nhds_basis_closedBall.mem_iff.1 (hψ.isOpen.mem_nhds h0)
  have hN := nestedRadius_pos N
  set R₀ : ℝ := max (max a r⁻¹) (nestedRadius N + 1)
  have hR₀ : nestedRadius N < R₀ := (lt_add_one _).trans_le (le_max_right _ _)
  refine ⟨ψ, O, R₀, hψ, hR₀, (closedBall_subset_closedBall ?_).trans hrO, hψ0, fun R hR => ?_⟩
  · exact inv_le_of_inv_le₀ hr ((le_max_right _ _).trans (le_max_left _ _))
  have hR0 : 0 < R := hN.trans (hR₀.trans_le hR)
  have hsph : ∀ {t : ℝ}, R₀ ≤ t → f '' sphere 0 t = ψ '' sphere 0 t⁻¹ := fun ht =>
    ha _ (((le_max_left _ _).trans (le_max_left _ _)).trans ht)
  refine ⟨hsph hR, Subset.antisymm ?_ (insert_subset ⟨0, by simp [hR0.le], hψ0⟩ ?_),
    Subset.antisymm ?_ (insert_subset ⟨0, by simp [hR0], hψ0⟩ ?_)⟩
  all_goals intro y hy; obtain ⟨z, hz, rfl⟩ := hy
  · rcases eq_or_ne z 0 with rfl | hz0
    · exact mem_insert_iff.2 (Or.inl hψ0)
    have hn := norm_pos_iff.2 hz0
    have hle : R ≤ ‖z‖⁻¹ := (le_inv_comm₀ hR0 hn).2 (mem_closedBall_zero_iff.1 hz)
    obtain ⟨z', hz', e⟩ := (hsph (hR.trans hle)).symm.subset ⟨z, by simp, rfl⟩
    exact mem_insert_of_mem _ ⟨z', hle.trans_eq (mem_sphere_zero_iff_norm.1 hz').symm, e⟩
  · obtain ⟨z', hz', e⟩ := (hsph (hR.trans hz)).subset ⟨z, by simp, rfl⟩
    exact ⟨z', mem_closedBall_zero_iff.2 ((mem_sphere_zero_iff_norm.1 hz').trans_le
      (inv_anti₀ hR0 hz)), e⟩
  · rcases eq_or_ne z 0 with rfl | hz0
    · exact mem_insert_iff.2 (Or.inl hψ0)
    have hn := norm_pos_iff.2 hz0
    have hlt : R < ‖z‖⁻¹ := (lt_inv_comm₀ hR0 hn).2 (mem_ball_zero_iff.1 hz)
    obtain ⟨z', hz', e⟩ := (hsph (hR.trans hlt.le)).symm.subset ⟨z, by simp, rfl⟩
    exact mem_insert_of_mem _ ⟨z', hlt.trans_eq (mem_sphere_zero_iff_norm.1 hz').symm, e⟩
  · obtain ⟨z', hz', e⟩ := (hsph (hR.trans hz.le)).subset ⟨z, by simp, rfl⟩
    exact ⟨z', mem_ball_zero_iff.2 ((mem_sphere_zero_iff_norm.1 hz').trans_lt
      (inv_strictAnti₀ hR0 hz)), e⟩

/-- A round circle about zero through no puncture can take the place of the circle at the
puncture zero, if this circle is at no other puncture. -/
theorem isPointedFamily_update [T2Space X] [IsManifold 𝓘(ℝ, ℂ) ∞ X] (hγ : IsPointedFamily w γ)
    (h0 : ∀ l, 1 ≤ l → l ≤ N → idx l ≠ idx 0) {R : ℝ} (hR : 0 < R)
    (hRP : ∀ z ∈ sphere (0 : ℂ) R, z ∉ axisPoint '' Iic N) {c : Circle → X}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (hcr : range c = f '' sphere 0 R) :
    IsPointedFamily w (update γ (idx 0) c) := by
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  set i := idx 0 with hi
  set P : Set ℂ := axisPoint '' Iic N with hPdef
  have hP : P.Finite := (finite_Iic N).image _
  have hPo : IsOpen Pᶜ := hP.isClosed.isOpen_compl
  have hf := h.contMDiffOn.continuousOn
  set Γ : Set X := ⋃ l, range (γ l)
  set N' : Set X := ⋃ l, range (update γ i c l)
  set C : Set X := ⋃ l ∈ ({i}ᶜ : Set (Fin d)), range (γ l) with hC
  set T : Set X := connectedComponentIn Γᶜ (w j)
  have hwΓ : ∀ m, w m ∈ Γᶜ := hγ.notMem
  have hCΓ : C ⊆ Γ := iUnion₂_subset fun l _ => subset_iUnion (fun l => range (γ l)) l
  have hΓC : Γ ⊆ range (γ i) ∪ C := iUnion_subset fun l => by
    rcases eq_or_ne l i with rfl | hl
    · exact subset_union_left
    · exact (subset_biUnion_of_mem (u := fun l => range (γ l)) hl).trans subset_union_right
  have hiC : Disjoint (range (γ i)) C :=
    disjoint_iUnion₂_right.2 fun l hl => hγ.disjoint (Ne.symm hl)
  have hN' : N' = range c ∪ C := by
    apply Subset.antisymm
    · refine iUnion_subset fun l => ?_
      rcases eq_or_ne l i with rfl | hl
      · rw [update_self]; exact subset_union_left
      · rw [update_of_ne hl]
        exact (subset_biUnion_of_mem (u := fun l => range (γ l)) hl).trans subset_union_right
    · refine union_subset ((subset_iUnion _ i).trans' (by rw [update_self]))
        (iUnion₂_subset fun l hl => ?_)
      exact (subset_iUnion _ l).trans' (by rw [update_of_ne hl])
  have hcP : range c ⊆ f '' Pᶜ := hcr ▸ image_mono hRP
  have hcT : range c ⊆ T := fun y hy => (h.image_eq.subset (hcP hy)).1
  have hTΓ : T ⊆ Γᶜ := connectedComponentIn_subset _ _
  have hT : ∀ y ∈ T, y = w j ∨ y ∈ f '' Pᶜ := fun y hy =>
    (eq_or_ne y (w j)).imp_right fun hne => h.image_eq.symm.subset ⟨hy, hne⟩
  obtain ⟨ψ, O', R₀', hψ, hR₀', hO', hψ0, hψR'⟩ := h.exists_disc_ge
  -- the part outside the new circle
  set R₀ : ℝ := max R₀' R + 1 with hR₀def
  have hR₀R : R < R₀ := (le_max_right _ _).trans_lt (lt_add_one _)
  have hR₀R₀ : R₀' ≤ R₀ := (le_max_left _ _).trans (lt_add_one _).le
  have hR₀pos : 0 < R₀ := hR.trans hR₀R
  set R₂ : ℝ := R₀ + 1
  have hR₂ : R₀ < R₂ := lt_add_one _
  have hψR : ∀ r ≥ R₀, f '' sphere 0 r = ψ '' sphere 0 r⁻¹ ∧
      ψ '' closedBall 0 r⁻¹ = insert (w j) (f '' {z | r ≤ ‖z‖}) ∧
      ψ '' ball 0 r⁻¹ = insert (w j) (f '' {z | r < ‖z‖}) := fun r hr => hψR' r (hR₀R₀.trans hr)
  have hbig : ∀ z : ℂ, R₀ ≤ ‖z‖ → z ∉ P := fun z hz =>
    notMem_axisPoint_of_lt (hR₀'.trans_le (hR₀R₀.trans hz))
  have hballO : closedBall (0 : ℂ) R₀⁻¹ ⊆ O' := (closedBall_subset_closedBall
    (inv_anti₀ ((nestedRadius_pos N).trans hR₀') hR₀R₀)).trans hO'
  set ring : Set ℂ := {z | R < ‖z‖ ∧ ‖z‖ < R₂}
  have hring : IsOpen ring := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hringc : IsPreconnected ring := by
    convert BP.isPreconnected_ball_diff_closedBall (0 : ℂ) (R := R₂) hR.le using 1
    ext z
    simp [ring, and_comm]
  have hopen : ∀ W : Set ℂ, IsOpen W → IsOpen (f '' (W \ P)) := fun W hW =>
    isOpen_image_of_injective_mfderiv hPo h.contMDiffOn h.injective_mfderiv
      (hW.sdiff hP.isClosed) fun z hz => hz.2
  have hpre : ∀ W : Set ℂ, IsOpen W → IsPreconnected W → IsPreconnected (f '' (W \ P)) :=
    fun W hW hW' => (Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
      (by rw [Complex.rank_real_complex]; simp) hW hW'
      (fun _ _ => BoundarylessManifold.isInteriorPoint) hP).image _ (hf.mono fun z hz => hz.2)
  set O : Set X := f '' (ring \ P) ∪ ψ '' ball 0 R₀⁻¹
  have hOo : IsOpen O := (hopen _ hring).union
    (hψ.isOpen_image isOpen_ball (ball_subset_closedBall.trans hballO))
  have hwjO : w j ∈ O := Or.inr ⟨0, mem_ball_self (inv_pos.2 hR₀pos), hψ0⟩
  have hOT : O ⊆ T := by
    rw [show O = f '' (ring \ P) ∪ ψ '' ball 0 R₀⁻¹ from rfl, (hψR R₀ le_rfl).2.2]
    refine union_subset ?_ (insert_subset (mem_connectedComponentIn (hwΓ j)) ?_)
    all_goals rintro _ ⟨z, hz, rfl⟩
    · exact (h.image_eq.subset ⟨z, hz.2, rfl⟩).1
    · exact (h.image_eq.subset ⟨z, hbig z (show R₀ ≤ ‖z‖ from le_of_lt hz), rfl⟩).1
  have hmid : ((R₀ + R₂) / 2 : ℝ) > R₀ ∧ ((R₀ + R₂) / 2 : ℝ) < R₂ := by
    constructor <;> linarith
  have hOc : IsPreconnected O := by
    set z : ℂ := (((R₀ + R₂) / 2 : ℝ) : ℂ)
    have hz : ‖z‖ = (R₀ + R₂) / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    refine (hpre _ hring hringc).union (f z) ⟨z, ⟨⟨by linarith, by linarith⟩,
      hbig z (by linarith)⟩, rfl⟩ ?_ ((convex_ball _ _).isPreconnected.image _
        (hψ.contMDiffOn.continuousOn.mono (ball_subset_closedBall.trans hballO)))
    rw [(hψR R₀ le_rfl).2.2]
    exact mem_insert_of_mem _ ⟨z, show R₀ < ‖z‖ by linarith, rfl⟩
  have hinj : ∀ {z z' : ℂ}, z ∉ P → z' ∉ P → f z = f z' → z = z' := fun hz hz' e =>
    h.injOn hz hz' e
  have hdisj : ∀ z : ℂ, z ∉ P → ‖z‖ ≠ R → f z ∉ range c := fun z hz hne hy => by
    rw [hcr] at hy
    obtain ⟨z', hz', e⟩ := hy
    exact hne (hinj (hRP z' hz') hz e ▸ mem_sphere_zero_iff_norm.1 hz')
  have hON : O ⊆ N'ᶜ := by
    intro y hy hyN
    rw [hN'] at hyN
    rcases hyN with hyc | hyC
    · rcases hy with ⟨z, hz, rfl⟩ | hy
      · exact hdisj z hz.2 hz.1.1.ne' hyc
      · rw [(hψR R₀ le_rfl).2.2] at hy
        rcases hy with rfl | ⟨z, hz, rfl⟩
        · exact h.ne_basepoint hγ (hRP _ (hcr.subset hyc).choose_spec.1) j
            (hcr.subset hyc).choose_spec.2
        · exact hdisj z (hbig z (le_of_lt hz)) (hR₀R.trans hz).ne' hyc
    · exact hTΓ (hOT hy) (hCΓ hyC)
  have hclosure : ∀ K : Set ℂ, IsCompact K → (0 : ℂ) ∉ K →
      closure (f '' (K \ P)) ⊆ f '' (K \ P) ∪ C := fun K hK hK0 => by
    refine closure_image_diff_subset hP hf hK ?_
    rintro _ ⟨⟨l, hl, rfl⟩, hlK⟩
    obtain ⟨A, ε, hA, hAl⟩ := h.exists_end l hl
    have hl0 : l ≠ 0 := fun e => hK0 (by simpa [e, axisPoint] using hlK)
    exact ⟨A, ε, hA, hAl.trans_subset (subset_biUnion_of_mem (u := fun l => range (γ l))
      (h0 l (Nat.one_le_iff_ne_zero.2 hl0) hl))⟩
  have hOcl : closure O ∩ N'ᶜ ⊆ O := by
    rintro y ⟨hy, hyN⟩
    rw [closure_union] at hy
    rcases hy with hy | hy
    · have hKc : IsCompact {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ ≤ R₂} :=
        (isCompact_closedBall (0 : ℂ) R₂).of_isClosed_subset
          ((isClosed_le continuous_const continuous_norm).inter
            (isClosed_le continuous_norm continuous_const))
          fun z hz => mem_closedBall_zero_iff.2 hz.2
      rcases hclosure _ hKc (fun e => by
          have := e.1
          rw [norm_zero] at this
          linarith)
          (closure_mono (image_mono (sdiff_subset_sdiff_left (show ring ⊆ {z : ℂ | R ≤ ‖z‖ ∧ ‖z‖ ≤ R₂} from
            fun z hz => ⟨hz.1.le, hz.2.le⟩))) hy) with ⟨z, ⟨⟨h1, h2⟩, hzP⟩, rfl⟩ | hyC
      · rcases h1.eq_or_lt with e | h1'
        · exact absurd (hN'.symm.subset (Or.inl (hcr.symm.subset
            ⟨z, mem_sphere_zero_iff_norm.2 e.symm, rfl⟩))) hyN
        · rcases h2.eq_or_lt with e | h2'
          · refine Or.inr ?_
            rw [(hψR R₀ le_rfl).2.2]
            exact mem_insert_of_mem _ ⟨z, show R₀ < ‖z‖ by linarith, rfl⟩
          · exact Or.inl ⟨z, ⟨⟨h1', h2'⟩, hzP⟩, rfl⟩
      · exact absurd (hN'.symm.subset (Or.inr hyC)) hyN
    · have hy' := (((isCompact_closedBall (0 : ℂ) R₀⁻¹).image_of_continuousOn
        (hψ.contMDiffOn.continuousOn.mono hballO)).isClosed.closure_subset_iff.2
          (image_mono ball_subset_closedBall)) hy
      rw [(hψR R₀ le_rfl).2.1] at hy'
      rcases hy' with rfl | ⟨z, hz, rfl⟩
      · exact hwjO
      · rcases (show R₀ ≤ ‖z‖ from hz).eq_or_lt with e | hlt
        · exact Or.inl ⟨z, ⟨⟨by linarith, by linarith⟩, hbig z hz⟩, rfl⟩
        · refine Or.inr ?_
          rw [(hψR R₀ le_rfl).2.2]
          exact mem_insert_of_mem _ ⟨z, hlt, rfl⟩
  -- the collar of the replaced circle
  obtain ⟨A, ε, hA, hAi⟩ := h.exists_end 0 (Nat.zero_le N)
  have hax : axisPoint 0 = 0 := if_pos rfl
  rw [hax] at hA
  have hsphA : sphere (0 : ℂ) 1 ⊆ unitAnnulus ε := fun ζ hζ => by
    show |‖ζ‖ - 1| < ε
    rw [mem_sphere_zero_iff_norm.1 hζ, sub_self, abs_zero]
    exact hA.pos
  have hAc : ∀ ζ ∈ unitAnnulus ε, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ A ζ := fun ζ hζ =>
    hA.contMDiffOn.contMDiffAt ((isOpen_unitAnnulus ε).mem_nhds hζ)
  obtain ⟨t, hto, hsph, htinj⟩ := hA.injOn.exists_isOpen_superset (isCompact_sphere (0 : ℂ) 1)
    (fun ζ hζ => (hAc ζ (hsphA hζ)).continuousAt)
    (fun ζ hζ => Manifold.exists_mem_nhds_injOn_of_injective_mfderiv
      ((hAc ζ (hsphA hζ)).of_le (by simp)) (hA.injective_mfderiv ζ (hsphA hζ)))
  obtain ⟨δ₁, hδ₁, hδ₁t⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open
    (hto.inter (isOpen_unitAnnulus ε)) (subset_inter hsph hsphA)
  set K₁ : ℝ := min (R / 2) (min (1 / 2) δ₁)
  have hK₁ : 0 < K₁ := lt_min (half_pos hR) (lt_min (by norm_num) hδ₁)
  have hK₁R : K₁ < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have hK₁h : K₁ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hnear : ∀ ζ : ℂ, |‖ζ‖ - 1| < K₁ → ζ ∈ t ∧ ζ ∈ unitAnnulus ε := fun ζ hζ =>
    hδ₁t (mem_thickening_sphere (hζ.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      (norm_pos_iff.1 (by linarith [(abs_lt.1 hζ).1])))
  have hsmallP : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → z ∉ P := by
    rintro z hz0 hz1 ⟨l, -, rfl⟩
    rcases l with _ | l
    · exact hz0 hax
    · rw [norm_axisPoint_succ] at hz1
      linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 12) (n := l + 1)]
  have hAeq : ∀ z : ℂ, z ≠ 0 → ‖z‖ < K₁ →
      ∃ ζ, ‖ζ‖ = 1 + ‖z‖ ∧ ζ ∈ t ∧ A ζ = f z := by
    intro z hz0 hzK
    have hzn := norm_pos_iff.2 hz0
    have hn : ‖((1 + ‖z‖) / ‖z‖ : ℝ) • z‖ = 1 + ‖z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hzn.ne']
    have hmem := hnear (((1 + ‖z‖) / ‖z‖ : ℝ) • z)
      (by rwa [hn, add_sub_cancel_left, abs_of_pos hzn])
    refine ⟨_, hn, hmem.1, ?_⟩
    rw [hA.eq _ hmem.2 (by linarith)]
    congr 1
    rw [radialMap, hn, smul_smul, add_zero, add_sub_cancel_left,
      show ‖z‖ / (1 + ‖z‖) * ((1 + ‖z‖) / ‖z‖) = 1 by field_simp, one_smul, zero_add]
  -- the rest of the piece keeps away from the replaced circle
  set far : Set X := closure (f '' ({z : ℂ | K₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂} \ P)) ∪
    ψ '' closedBall 0 R₀⁻¹
  have hKc : IsCompact {z : ℂ | K₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂} :=
    (isCompact_closedBall (0 : ℂ) R₂).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      fun z hz => mem_closedBall_zero_iff.2 hz.2
  have hfar : IsClosed far := isClosed_closure.union
    ((isCompact_closedBall (0 : ℂ) R₀⁻¹).image_of_continuousOn
      (hψ.contMDiffOn.continuousOn.mono hballO)).isClosed
  have hfari : Disjoint far (range (γ i)) := by
    rw [disjoint_left]
    rintro y (hy | hy) hyi
    · rcases hclosure _ hKc (fun e => by
          have := e.1
          rw [norm_zero] at this
          linarith) hy with ⟨z, hz, rfl⟩ | hyC
      · exact disjoint_left.1 (h.disjoint_range i) hyi ⟨z, hz.2, rfl⟩
      · exact disjoint_left.1 hiC hyi hyC
    · rw [(hψR R₀ le_rfl).2.1] at hy
      rcases hy with rfl | ⟨z, hz, rfl⟩
      · exact hwΓ j (mem_iUnion.2 ⟨i, hyi⟩)
      · exact disjoint_left.1 (h.disjoint_range i) hyi ⟨z, hbig z hz, rfl⟩
  have hcl : ∀ l, IsClosed (range (γ l)) := fun l =>
    (isCompact_range (hγ.isSmoothEmbedding l).isEmbedding.continuous).isClosed
  have hCc : IsClosed C := (toFinite _).isClosed_biUnion fun l _ => hcl l
  obtain ⟨δ₂, hδ₂, hδ₂A⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open
    (hA.contMDiffOn.continuousOn.isOpen_inter_preimage (isOpen_unitAnnulus ε)
      (hfar.union hCc).isOpen_compl)
    (fun ζ hζ => ⟨hsphA hζ, fun hy => by
      rcases hy with hy | hy
      · exact disjoint_left.1 hfari hy (hAi.subset ⟨ζ, hζ, rfl⟩)
      · exact disjoint_left.1 hiC (hAi.subset ⟨ζ, hζ, rfl⟩) hy⟩)
  set η : ℝ := min δ₂ K₁
  have hηpos : 0 < η := lt_min hδ₂ hK₁
  have hηK : η ≤ K₁ := min_le_right _ _
  have hη1 : η ≤ 1 / 2 := hηK.trans hK₁h
  have hcollar : ∀ ζ : ℂ, |‖ζ‖ - 1| < η →
      ζ ∈ t ∧ ζ ∈ unitAnnulus ε ∧ A ζ ∉ far ∧ A ζ ∉ C := by
    intro ζ hζ
    obtain ⟨h2, h3⟩ := hδ₂A (mem_thickening_sphere (hζ.trans_le (min_le_left _ _))
      (norm_pos_iff.1 (by linarith [(abs_lt.1 hζ).1])))
    exact ⟨(hnear ζ (hζ.trans_le hηK)).1, h2, fun h' => h3 (Or.inl h'), fun h' => h3 (Or.inr h')⟩
  have hout : ∀ ζ : ℂ, |‖ζ‖ - 1| < η → 1 < ‖ζ‖ → A ζ ∈ f '' (ball 0 R \ P) := by
    intro ζ hζ h1
    rw [hA.eq ζ (hcollar ζ hζ).2.1 h1]
    have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (by linarith)
    have hn : ‖radialMap (fun r => (r - 1 + 0) / r) ζ‖ = ‖ζ‖ - 1 + 0 :=
      norm_radialMap_div (h := fun r => r - 1 + 0) hζ0 (by linarith)
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · rw [zero_add, mem_ball_zero_iff, hn]
      linarith [(abs_lt.1 hζ).2]
    · rw [zero_add]
      exact hsmallP _ (norm_pos_iff.1 (by rw [hn]; linarith))
        (by rw [hn]; linarith [(abs_lt.1 hζ).2])
  have hinner : ∀ ζ : ℂ, |‖ζ‖ - 1| < η → ‖ζ‖ < 1 → A ζ ∈ Γᶜ ∧ A ζ ∉ T := by
    intro ζ hζ h1
    obtain ⟨hζt, hζε, hζfar, hζC⟩ := hcollar ζ hζ
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · rcases hΓC hy with hy | hy
      · obtain ⟨ζ', hζ', e⟩ := hAi.symm.subset hy
        rw [← htinj (hsph hζ') hζt e] at h1
        rw [mem_sphere_zero_iff_norm] at hζ'
        linarith
      · exact hζC hy
    rcases hT _ hy with e | ⟨z, hz, e⟩
    · refine hζfar (Or.inr ?_)
      rw [(hψR R₀ le_rfl).2.1, e]
      exact mem_insert _ _
    rcases lt_or_ge ‖z‖ K₁ with hzK | hzK
    · have hz0 : z ≠ 0 := fun e' => hz ⟨0, Nat.zero_le N, by rw [hax, e']⟩
      obtain ⟨ζ', hn, hζ't, hAe⟩ := hAeq z hz0 hzK
      have := congrArg norm (htinj hζ't hζt (hAe.trans e))
      linarith [norm_nonneg z]
    refine hζfar ?_
    rcases le_or_gt ‖z‖ R₂ with h2 | h2
    · exact Or.inl (subset_closure ⟨z, ⟨⟨hzK, h2⟩, hz⟩, e⟩)
    · refine Or.inr ?_
      rw [(hψR R₀ le_rfl).2.1, ← e]
      exact mem_insert_of_mem _ ⟨z, show R₀ ≤ ‖z‖ by linarith, rfl⟩
  -- the part inside the new circle and the piece across the replaced one
  set ann : Set ℂ := {ζ | 1 - η < ‖ζ‖ ∧ ‖ζ‖ < 1 + η}
  have hann : ∀ ζ ∈ ann, |‖ζ‖ - 1| < η := fun ζ hζ =>
    abs_lt.2 ⟨by linarith [hζ.1], by linarith [hζ.2]⟩
  have hanno : IsOpen ann := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hpreann : ∀ a b : ℝ, 0 ≤ a → IsPreconnected {ζ : ℂ | a < ‖ζ‖ ∧ ‖ζ‖ < b} := fun a b ha => by
    convert BP.isPreconnected_ball_diff_closedBall (0 : ℂ) (R := b) ha using 1
    ext z
    simp [and_comm]
  set E : Set X := A '' ann
  have hEo : IsOpen E := isOpen_image_of_injective_mfderiv (isOpen_unitAnnulus ε) hA.contMDiffOn
    hA.injective_mfderiv hanno fun ζ hζ => (hcollar ζ (hann ζ hζ)).2.1
  have hcA : ∀ s : Set ℂ, s ⊆ ann → ContinuousOn A s := fun s hs =>
    hA.contMDiffOn.continuousOn.mono fun ζ hζ => (hcollar ζ (hann ζ (hs hζ))).2.1
  set ζ₀ : ℂ := ((1 - η / 2 : ℝ) : ℂ)
  have hζ₀n : ‖ζ₀‖ = 1 - η / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hζ₀ : ζ₀ ∈ ann ∧ ‖ζ₀‖ < 1 := ⟨⟨by linarith, by linarith⟩, by linarith⟩
  obtain ⟨hq, hqT⟩ := hinner ζ₀ (hann ζ₀ hζ₀.1) hζ₀.2
  set V : Set X := connectedComponentIn Γᶜ (A ζ₀)
  have hΓc : IsClosed Γ := isClosed_iUnion_of_finite hcl
  have hVo : IsOpen V := hΓc.isOpen_compl.connectedComponentIn
  have hVT : Disjoint V T := disjoint_left.2 fun y hy hyT => hqT <| by
    rw [show T = connectedComponentIn Γᶜ y from (connectedComponentIn_eq hyT),
      ← show V = connectedComponentIn Γᶜ y from connectedComponentIn_eq hy]
    exact mem_connectedComponentIn hq
  set B : Set X := f '' (ball 0 R \ P)
  have hBT : B ⊆ T := fun y ⟨z, hz, e⟩ => (h.image_eq.subset ⟨z, hz.2, e⟩).1
  have hEsub : E ⊆ B ∪ range (γ i) ∪ V := by
    rintro _ ⟨ζ, hζ, rfl⟩
    rcases lt_trichotomy ‖ζ‖ 1 with h1 | h1 | h1
    · refine Or.inr (((hpreann (1 - η) 1 (by linarith)).image A
        (hcA _ fun ζ' hζ' => ⟨hζ'.1, by linarith [hζ'.2]⟩)).subset_connectedComponentIn
          (⟨ζ₀, ⟨hζ₀.1.1, hζ₀.2⟩, rfl⟩) ?_ ⟨ζ, ⟨hζ.1, h1⟩, rfl⟩)
      rintro _ ⟨ζ', hζ', rfl⟩
      exact (hinner ζ' (hann ζ' ⟨hζ'.1, by linarith [hζ'.2]⟩) hζ'.2).1
    · exact Or.inl (Or.inr (hAi.subset ⟨ζ, mem_sphere_zero_iff_norm.2 h1, rfl⟩))
    · exact Or.inl (Or.inl (hout ζ (hann ζ hζ) h1))
  have hiE : range (γ i) ⊆ E := hAi.symm.subset.trans (image_mono fun ζ hζ => by
    rw [mem_sphere_zero_iff_norm] at hζ
    exact ⟨by linarith, by linarith⟩)
  set M : Set X := B ∪ E ∪ V
  have hMo : IsOpen M := ((hopen _ isOpen_ball).union hEo).union hVo
  set ζ₁ : ℂ := ((1 + η / 2 : ℝ) : ℂ)
  have hζ₁n : ‖ζ₁‖ = 1 + η / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hζ₁ : ζ₁ ∈ ann := ⟨by linarith, by linarith⟩
  have hMc : IsPreconnected M :=
    ((hpre _ isOpen_ball (convex_ball _ _).isPreconnected).union (A ζ₁)
      (hout ζ₁ (hann ζ₁ hζ₁) (by linarith)) (mem_image_of_mem A hζ₁)
      ((hpreann _ _ (by linarith)).image A (hcA _ subset_rfl))).union (A ζ₀)
        (Or.inr ⟨ζ₀, hζ₀.1, rfl⟩) (mem_connectedComponentIn hq)
        isPreconnected_connectedComponentIn
  have hMeq : ∀ y ∈ M, y ∈ B ∪ range (γ i) ∪ V := by
    rintro y ((hy | hy) | hy)
    · exact Or.inl (Or.inl hy)
    · exact hEsub hy
    · exact Or.inr hy
  have hMN : M ⊆ N'ᶜ := by
    intro y hy hyN
    rw [hN'] at hyN
    rcases hMeq y hy with (hy | hy) | hy
    · obtain ⟨z, hz, rfl⟩ := hy
      exact hyN.elim (hdisj z hz.2 (mem_ball_zero_iff.1 hz.1).ne)
        fun hyC => h.notMem_iUnion hz.2 (hCΓ hyC)
    · exact hyN.elim (fun hyc => hTΓ (hcT hyc) (mem_iUnion.2 ⟨i, hy⟩))
        fun hyC => disjoint_left.1 hiC hy hyC
    · exact hyN.elim (fun hyc => disjoint_left.1 hVT hy (hcT hyc))
        fun hyC => connectedComponentIn_subset _ _ hy (hCΓ hyC)
  have hBcl : ∀ y ∈ closure B, y ∉ N' → y ∈ M := by
    intro y hy hyN
    rcases closure_image_diff_subset hP hf (C := Γ) (isCompact_closedBall (0 : ℂ) R) (fun p hp => by
      obtain ⟨l, hl, rfl⟩ := hp.1
      obtain ⟨A', ε', hA', hAl⟩ := h.exists_end l hl
      exact ⟨A', ε', hA', hAl.trans_subset (subset_iUnion (fun l => range (γ l)) _)⟩)
      (closure_mono (image_mono (sdiff_subset_sdiff_left ball_subset_closedBall)) hy) with
      ⟨z, hz, rfl⟩ | hyΓ
    · rcases (mem_closedBall_zero_iff.1 hz.1).eq_or_lt with e | hlt
      · exact absurd (hN'.symm.subset (Or.inl (hcr.symm.subset
          ⟨z, mem_sphere_zero_iff_norm.2 e, rfl⟩))) hyN
      · exact Or.inl (Or.inl ⟨z, ⟨mem_ball_zero_iff.2 hlt, hz.2⟩, rfl⟩)
    · rcases hΓC hyΓ with hyi | hyC
      · exact Or.inl (Or.inr (hiE hyi))
      · exact absurd (hN'.symm.subset (Or.inr hyC)) hyN
  have hMcl : closure M ∩ N'ᶜ ⊆ M := by
    rintro y ⟨hy, hyN⟩
    have hy' := closure_mono (show M ⊆ B ∪ range (γ i) ∪ V from hMeq) hy
    rw [closure_union, closure_union, (hcl i).closure_eq] at hy'
    rcases hy' with (hy' | hy') | hy'
    · exact hBcl y hy' hyN
    · exact Or.inl (Or.inr (hiE hy'))
    · by_cases hyΓ : y ∈ Γ
      · rcases hΓC hyΓ with hyi | hyC
        · exact Or.inl (Or.inr (hiE hyi))
        · exact absurd (hN'.symm.subset (Or.inr hyC)) hyN
      · exact Or.inr (closure_connectedComponentIn_inter_subset hq ⟨hy', hyΓ⟩)
  -- the family
  have huniq : ∀ m, w m ∈ T → m = j := fun m hm =>
    (hγ.component (w j) (hwΓ j)).unique hm (mem_connectedComponentIn (hwΓ j))
  refine ⟨fun l => ?_, fun l l' hll => ?_, fun m hm => ?_, fun p hp => ?_⟩
  · rcases eq_or_ne l i with rfl | hl
    · rwa [update_self]
    · rw [update_of_ne hl]
      exact hγ.isSmoothEmbedding l
  · show Disjoint (range (update γ i c l)) (range (update γ i c l'))
    rcases eq_or_ne l i with rfl | hl <;> rcases eq_or_ne l' i with rfl | hl'
    · exact absurd rfl hll
    · rw [update_self, update_of_ne hl']
      exact ((h.disjoint_range l').mono_right hcP).symm
    · rw [update_self, update_of_ne hl]
      exact (h.disjoint_range l).mono_right hcP
    · rw [update_of_ne hl, update_of_ne hl']
      exact hγ.disjoint hll
  · rcases hN'.subset hm with hmc | hmC
    · obtain ⟨z, hz, e⟩ := hcP hmc
      exact h.ne_basepoint hγ hz m e
    · exact hwΓ m (hCΓ hmC)
  have hpN : p ∈ N'ᶜ := hp
  by_cases hpO : p ∈ O
  · rw [connectedComponentIn_eq_of_isOpen hOo hOc hON hOcl hpO]
    exact ⟨j, hwjO, fun m hm => huniq m (hOT hm)⟩
  by_cases hpM : p ∈ M
  · rw [connectedComponentIn_eq_of_isOpen hMo hMc hMN hMcl hpM]
    obtain ⟨n, hn, hnu⟩ := hγ.component (A ζ₀) hq
    refine ⟨n, Or.inr hn, fun m hm => ?_⟩
    rcases hMeq _ hm with (hm' | hm') | hm'
    · obtain ⟨z, hz, e⟩ := hm'
      exact absurd e (h.ne_basepoint hγ hz.2 m)
    · exact absurd (mem_iUnion.2 ⟨i, hm'⟩) (hwΓ m)
    · exact hnu m hm'
  -- the other pieces
  have hpΓ : p ∈ Γᶜ := fun hpΓ => (hΓC hpΓ).elim (fun hpi => hpM (Or.inl (Or.inr (hiE hpi))))
    fun hpC => hpN (hN'.symm.subset (Or.inr hpC))
  have hpT : p ∉ T := by
    intro hpT
    rcases hT p hpT with rfl | ⟨z, hz, rfl⟩
    · exact hpO hwjO
    rcases lt_trichotomy ‖z‖ R with h1 | h1 | h1
    · exact hpM (Or.inl (Or.inl ⟨z, ⟨mem_ball_zero_iff.2 h1, hz⟩, rfl⟩))
    · exact hpN (hN'.symm.subset (Or.inl (hcr.symm.subset
        ⟨z, mem_sphere_zero_iff_norm.2 h1, rfl⟩)))
    rcases lt_or_ge ‖z‖ R₂ with h2 | h2
    · exact hpO (Or.inl ⟨z, ⟨⟨h1, h2⟩, hz⟩, rfl⟩)
    · refine hpO (Or.inr ?_)
      rw [(hψR R₀ le_rfl).2.2]
      exact mem_insert_of_mem _ ⟨z, show R₀ < ‖z‖ by linarith, rfl⟩
  set W : Set X := connectedComponentIn Γᶜ p
  have hWsub : W ⊆ Γᶜ := connectedComponentIn_subset _ _
  have hWT : Disjoint W T := disjoint_left.2 fun y hy hyT => hpT <| by
    rw [show T = connectedComponentIn Γᶜ y from (connectedComponentIn_eq hyT),
      ← show W = connectedComponentIn Γᶜ y from connectedComponentIn_eq hy]
    exact mem_connectedComponentIn hpΓ
  have hWM : Disjoint W M := disjoint_right.2 fun y hy hyW => by
    rcases hMeq y hy with (hy | hy) | hy
    · exact disjoint_left.1 hWT hyW (hBT hy)
    · exact hWsub hyW (mem_iUnion.2 ⟨i, hy⟩)
    · refine hpM (Or.inr ?_)
      rw [show V = connectedComponentIn Γᶜ y from connectedComponentIn_eq hy,
        ← show W = connectedComponentIn Γᶜ y from connectedComponentIn_eq hyW]
      exact mem_connectedComponentIn hpΓ
  rw [connectedComponentIn_eq_of_isOpen (M := W) hΓc.isOpen_compl.connectedComponentIn
    isPreconnected_connectedComponentIn ?_ ?_ (mem_connectedComponentIn hpΓ)]
  · exact hγ.component p hpΓ
  · intro y hy hyN
    rcases hN'.subset hyN with hyc | hyC
    · exact disjoint_left.1 hWT hy (hcT hyc)
    · exact hWsub hy (hCΓ hyC)
  · rintro y ⟨hy, hyN⟩
    by_cases hyΓ : y ∈ Γ
    · exfalso
      rcases hΓC hyΓ with hyi | hyC
      · obtain ⟨x, hxE, hxW⟩ := mem_closure_iff.1 hy E hEo (hiE hyi)
        exact disjoint_left.1 hWM hxW (Or.inl (Or.inr hxE))
      · exact hyN (hN'.symm.subset (Or.inr hyC))
    · exact closure_connectedComponentIn_inter_subset hpΓ ⟨hy, hyΓ⟩

end IsPieceModel

end FloerAnalysis.INV
