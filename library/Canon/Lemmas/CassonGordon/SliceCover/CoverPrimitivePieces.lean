/-
The part of a cyclic cover over a tube of the branch plane.
-/
import Canon.Lemmas.CassonGordon.CyclicCoverBound.CoverBound
import Canon.Lemmas.CassonGordon.SliceCover.BranchedPlane
import Canon.Lemmas.CassonGordon.SliceCover.CoverPieces
import Canon.Lemmas.Duality.KroneckerDual
import Canon.Lemmas.SingularHomology.SphereHomology
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# The tubes upstairs

Over a tube of the branch plane a cyclic covering of degree `N` of the completion is the disjoint
union of `N` translates of a contractible tube, each less the branch set a product of a square
with a punctured disc.  So the tubes have no cohomology of positive degree, and off the branch
set primitive cohomology of dimension at most `φ(N)` in degree one and none above.

## Main results

* `CassonGordon.punctured_squareDomain_cohomology`.
* `CassonGordon.planeAdjoin_branchPlane_eq`.
* `CassonGordon.exists_branchPieces`.
-/

open Set Function Metric TopManifold Topology SingularHomology CategoryTheory AlgebraicTopology
  Module

noncomputable section

namespace CassonGordon

/-- The rational cohomology of the punctured domain of the squaring model over a contractible
space is that of the circle. -/
theorem punctured_squareDomain_cohomology (B : Type) [TopologicalSpace B] [ContractibleSpace B]
    {r : ℝ} (hr : 0 < r) :
    let Z := B × ↥(planeSq ⁻¹' (ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0}))
    FiniteDimensional ℚ (singularCohomologyB ℚ Z ℚ 0) ∧
      FiniteDimensional ℚ (singularCohomologyB ℚ Z ℚ 1) ∧
      finrank ℚ (singularCohomologyB ℚ Z ℚ 1) = 1 ∧
      ∀ k, 2 ≤ k → Subsingleton (singularCohomologyB ℚ Z ℚ k) := by
  intro Z
  have h : ∀ w : ℂ, w ∈ planeSq ⁻¹' (ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0}) ↔
      complexPlane w ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (√r) \ {0} := by
    intro w
    simp [norm_planeSq, planeSq_eq_zero_iff, Real.lt_sqrt (norm_nonneg w)]
  let e : ContinuousMap.HomotopyEquiv Z (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ((Homeomorph.refl B).prodCongr (complexPlane.toHomeomorph.subtype h)).toHomotopyEquiv.trans
      (FoxMilnor.puncturedBoxHomotopyEquiv B (Real.sqrt_pos.2 hr))
  let eH := fun k => singularCohomologyB.equivOfHomotopyEquiv ℚ ℚ k e
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere hrank 0 zero_le_one)
  obtain ⟨f⟩ := nonempty_singularHomology_sphere_linearEquiv (ModuleCat.of ℚ ℚ) (d := 1)
    one_ne_zero
  let e₁ := (singularCohomologyRatEquivDual (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) 1).trans
    f.dualMap.symm
  refine ⟨Module.Finite.equiv ((singularCohomologyZeroEquivOfPathConnected ℚ
      (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ℚ).symm.trans (eH 0)),
    Module.Finite.equiv (e₁.symm.trans (eH 1)), ?_, fun k hk => ?_⟩
  · rw [← (e₁.symm.trans (eH 1)).finrank_eq, Subspace.dual_finrank_eq]
    exact Module.finrank_self ℚ
  · have := subsingleton_singularHomology_sphere (M := ModuleCat.of ℚ ℚ) (k := k) (d := 1)
      (by omega) (by omega)
    have := (singularCohomologyRatEquivDual
      (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) k).toEquiv.subsingleton
    exact (eH k).symm.toEquiv.subsingleton

variable {X : Type} [TopologicalSpace X] {f : ℝ × ℝ → X} {E : Type} [TopologicalSpace E]
  {p : E → ↥(range f)ᶜ}

omit [TopologicalSpace E] in
/-- The preimage of a tube over a square fills in that square of the branch plane. -/
theorem planeAdjoin_branchPlane_eq (hf : IsClosedEmbedding f)
    {e : OpenPartialHomeomorph ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) X}
    (he : ∀ p ∈ e.source, (e p ∈ range f ↔ p.2 = 0) ∧ (p.2 = 0 → e p = f p.1)) {r : ℝ} (hr : 0 < r)
    (hsub : ball (0 : ℝ × ℝ) r ×ˢ ball (0 : EuclideanSpace ℝ (Fin 2)) r ⊆ e.source) :
    range Completion.ofCover ∪
        Completion.proj (p := p) ⁻¹' (e '' (ball (0 : ℝ × ℝ) r ×ˢ ball 0 r)) =
      planeAdjoin (Completion.branchPlane p) (openRect (-r) r (-r) r) := by
  have hball : openRect (-r) r (-r) r = ball (0 : ℝ × ℝ) r := by
    ext ⟨a, b⟩
    simp [openRect, Prod.norm_def, abs_lt]
  rw [planeAdjoin, Completion.compl_range_branchPlane, hball]
  ext u
  refine or_congr_right' fun hu => ⟨fun h => ?_, ?_⟩
  · rw [← Completion.compl_range_branchPlane, mem_compl_iff, not_not] at hu
    obtain ⟨z, rfl⟩ := hu
    obtain ⟨y, hy, hyz⟩ := h
    rw [Completion.proj_branchPlane] at hyz
    rw [(he y (hsub hy)).2 ((he y (hsub hy)).1.1 (hyz ▸ mem_range_self z))] at hyz
    exact ⟨z, hf.injective hyz ▸ hy.1, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(z, 0), ⟨hz, mem_ball_self hr⟩, (he (z, 0) (hsub ⟨hz, mem_ball_self hr⟩)).2 rfl⟩

variable {G : Type} [CommGroup G] [Fintype G] {Uh : Type} [TopologicalSpace Uh] [MulAction G Uh]

/-- The translates of a piece in an invariant set. -/
theorem translates_data [ContinuousConstSMul G Uh] {g : G} {D W : Set Uh} (hW : IsOpen W)
    (hD : ∀ h : G, ∀ u ∈ D, h • u ∈ D)
    (hgen : ∀ x : G, x ∈ Subgroup.zpowers g)
    (hsep : ∀ u ∈ W, ∀ h : G, h • u ∈ W → h = 1) (hcov : ∀ u ∈ D, ∃ h : G, h • u ∈ W)
    (k : ℕ) :
    (FiniteDimensional ℚ (singularCohomologyB ℚ ↥(D ∩ W) ℚ k) →
      ∀ ρ : C(↥D, ↥D), (∀ y, (ρ y : Uh) = g • (y : Uh)) →
        FiniteDimensional ℚ (primitivePart (orderOf g) (singularCohomologyB.map ℚ ℚ k ρ)) ∧
          finrank ℚ (primitivePart (orderOf g) (singularCohomologyB.map ℚ ℚ k ρ)) ≤
            (orderOf g).totient * finrank ℚ (singularCohomologyB ℚ ↥(D ∩ W) ℚ k)) ∧
      (Subsingleton (singularCohomologyB ℚ ↥(D ∩ W) ℚ k) →
        Subsingleton (singularCohomologyB ℚ ↥D ℚ k)) := by
  have hdist : ∀ i < orderOf g, ∀ j < orderOf g, ∀ u : Uh,
      g ^ i • u ∈ W → g ^ j • u ∈ W → i = j := fun i hi j hj u hiu hju => by
    refine pow_injOn_Iio_orderOf (x := g) hi hj ?_
    refine (inv_mul_eq_one.1 (hsep _ hju ((g ^ j)⁻¹ * g ^ i) ?_)).symm
    rw [mul_comm, mul_smul, inv_smul_smul]
    exact hiu
  have hsurj : ∀ u ∈ D, ∃ i < orderOf g, g ^ i • u ∈ W := fun u hu => by
    obtain ⟨h, hh⟩ := hcov u hu
    obtain ⟨i, rfl⟩ := (isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.2 (hgen h)
    refine ⟨i % orderOf g, Nat.mod_lt _ (orderOf_pos g), ?_⟩
    rw [pow_mod_orderOf]
    exact hh
  constructor
  · intro hfd ρ hρ
    have hit : ∀ i y, ((ρ : ↥D → ↥D)^[i] y : Uh) = g ^ i • (y : Uh) := fun i y => by
      induction i with
      | zero => rw [pow_zero, one_smul]; rfl
      | succ i ih => rw [Function.iterate_succ_apply', hρ, ih, pow_succ', mul_smul]
    let eW : ↥(Subtype.val ⁻¹' W : Set ↥D) ≃ₜ ↥(D ∩ W) :=
      { toFun := fun y => ⟨y.1.1, y.1.2, y.2⟩
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    let eC := singularCohomologyB.equivOfHomotopyEquiv ℚ ℚ k eW.toHomotopyEquiv
    have : FiniteDimensional ℚ (singularCohomologyB ℚ ↥(Subtype.val ⁻¹' W : Set ↥D) ℚ k) :=
      Module.Finite.equiv eC
    rw [eC.finrank_eq]
    refine finrank_primitivePart_le_of_translates (fun y => Subtype.ext ?_)
      (hW.preimage continuous_subtype_val) (fun i hi j hj hij => ?_) (fun y => ?_) k
    · rw [hit, pow_orderOf_eq_one, one_smul]
    · refine Set.disjoint_left.2 fun y hy hy' => hij (hdist i hi j hj y.1 ?_ ?_)
      · exact hit i y ▸ hy
      · exact hit j y ▸ hy'
    · obtain ⟨i, hi, hy⟩ := hsurj y.1 y.2
      exact ⟨i, hi, show ((ρ : ↥D → ↥D)^[i] y : Uh) ∈ W from (hit i y).symm ▸ hy⟩
  · intro hs
    let S : Fin (orderOf g) → Set ↥D := fun i => (fun y => g ^ (i : ℕ) • (y : Uh)) ⁻¹' W
    have : ∀ i, Subsingleton (singularCohomologyB ℚ ↥(S i) ℚ k) := fun i =>
      subsingleton_of_homeomorph (B := ↥(D ∩ W))
        { toFun := fun y => ⟨g ^ (i : ℕ) • y.1.1, hD _ _ y.1.2, y.2⟩
          invFun := fun y => ⟨⟨(g ^ (i : ℕ))⁻¹ • y.1, hD _ _ y.2.1⟩, by
            show g ^ (i : ℕ) • (g ^ (i : ℕ))⁻¹ • y.1 ∈ W
            rw [smul_inv_smul]
            exact y.2.2⟩
          left_inv := fun y => Subtype.ext (Subtype.ext (inv_smul_smul _ _))
          right_inv := fun y => Subtype.ext (smul_inv_smul _ _)
          continuous_toFun := ((continuous_const_smul _).comp
            (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
          continuous_invFun := (((continuous_const_smul _).comp
            continuous_subtype_val).subtype_mk _).subtype_mk _ }
    exact subsingleton_of_openPartition (S := S)
      (fun i => hW.preimage ((continuous_const_smul _).comp continuous_subtype_val))
      (fun i j hij => Set.disjoint_left.2 fun y hy hy' =>
        hij (Fin.ext (hdist i i.2 j j.2 y.1 hy hy')))
      fun y => (hsurj y.1 y.2).elim fun i hi => ⟨⟨i, hi.1⟩, hi.2⟩

variable [LocallyPathConnectedSpace X] (hf : IsClosedEmbedding f)
  (hflat : ∀ q, HasFlatChartAt 4 2 (range f) (f q))
  (hX : IsAcyclic (ModuleCat.of ℤ ℤ) (univ : Set X)) [PathConnectedSpace E]
  (hp : IsCoveringMap p) (h2 : ∀ x, Nat.card (p ⁻¹' {x}) = 2) {g : G}
  (hgen : ∀ x : G, x ∈ Subgroup.zpowers g) {q : C(Uh, Completion p)}
  (hq : IsQuotientCoveringMap q G)

include hf hflat hX hp h2 hgen hq in
/-- **The tubes upstairs.**  See the module docstring. -/
theorem exists_branchPieces :
    ∃ r : ℝ, 0 < r ∧ ∃ B : Set Uh, IsOpen B ∧ (∀ h : G, ∀ u ∈ B, h • u ∈ B) ∧
      q ⁻¹' range Completion.ofCover ∪ B =
        q ⁻¹' planeAdjoin (Completion.branchPlane p) (openRect (-r) r (-r) r) ∧
      (∀ k, k ≠ 0 → Subsingleton (singularCohomologyB ℚ ↥B ℚ k)) ∧
      (∀ k, 2 ≤ k → Subsingleton
        (singularCohomologyB ℚ ↥(q ⁻¹' range Completion.ofCover ∩ B) ℚ k)) ∧
      ∀ ρ : C(↥(q ⁻¹' range Completion.ofCover ∩ B), ↥(q ⁻¹' range Completion.ofCover ∩ B)),
        (∀ y, (ρ y : Uh) = g • (y : Uh)) →
          FiniteDimensional ℚ (primitivePart (orderOf g) (singularCohomologyB.map ℚ ℚ 0 ρ)) ∧
          FiniteDimensional ℚ (primitivePart (orderOf g) (singularCohomologyB.map ℚ ℚ 1 ρ)) ∧
          finrank ℚ (primitivePart (orderOf g) (singularCohomologyB.map ℚ ℚ 1 ρ)) ≤
            (orderOf g).totient := by
  obtain ⟨e, r, ch, hr, hsub, he, hch, hproj, hrange⟩ :=
    exists_branchChart hf hflat hX hp h2 (0 : ℝ × ℝ)
  refine ⟨r, hr, q ⁻¹' range ch, hch.isOpen_range.preimage q.continuous, fun h u hu => ?_, ?_, ?_⟩
  · rw [mem_preimage, hq.map_smul]
    exact hu
  · rw [← preimage_union, hrange, planeAdjoin_branchPlane_eq hf he hr hsub]
  have hcs := hq.isCancelSMul
  have := hq.toContinuousConstSMul
  have hι := Completion.isOpenEmbedding_ofCover (p := p) hp.continuous
  -- a section over the tube
  let Y := ball (0 : ℝ × ℝ) r ×ˢ (planeSq ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 2)) r)
  have hconv : Convex ℝ Y := by
    refine (convex_ball _ _).prod ?_
    rw [show planeSq ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 2)) r = ball (0 : ℂ) (√r) from by
      ext w
      simp [norm_planeSq, Real.lt_sqrt (norm_nonneg w)]]
    exact convex_ball _ _
  have hy₀ : ((0 : ℝ × ℝ), (0 : ℂ)) ∈ Y := ⟨mem_ball_self hr, by
    rw [mem_preimage, (planeSq_eq_zero_iff 0).2 rfl]
    exact mem_ball_self hr⟩
  have : ContractibleSpace ↥Y := hconv.contractibleSpace ⟨_, hy₀⟩
  have : LocallyPathConnectedSpace ↥Y :=
    (isOpen_ball.prod (isOpen_ball.preimage continuous_planeSq)).locallyPathConnectedSpace
  obtain ⟨u₀, hu₀⟩ := hq.surjective (ch ⟨_, hy₀⟩)
  obtain ⟨sec, ⟨-, hsec⟩, -⟩ := hq.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨ch, hch.continuous⟩ (⟨_, hy₀⟩ : ↥Y) u₀ hu₀
  have hqs : ∀ y, q (sec y) = ch y := congrFun hsec
  have hemb : IsOpenEmbedding sec := by
    refine .of_continuous_injective_isOpenMap sec.continuous
      (fun a b h => hch.injective ((hqs a).symm.trans ((congrArg q h).trans (hqs b)))) ?_
    exact (IsLocalHomeomorph.of_comp (g := q)
      (by rw [show q ∘ sec = ch from funext hqs]; exact hch.isLocalHomeomorph)
      hq.isCoveringMap.isLocalHomeomorph sec.continuous).isOpenMap
  have hsep : ∀ u ∈ range sec, ∀ h : G, h • u ∈ range sec → h = 1 := by
    rintro _ ⟨a, rfl⟩ h ⟨b, hb⟩
    obtain rfl : b = a := hch.injective (by rw [← hqs, hb, hq.map_smul, hqs])
    exact IsCancelSMul.right_cancel _ _ _ (hb.symm.trans (one_smul G _).symm)
  have hcov : ∀ u ∈ q ⁻¹' range ch, ∃ h : G, h • u ∈ range sec := fun u ⟨y, hy⟩ => by
    obtain ⟨h, hh⟩ := hq.apply_eq_iff_mem_orbit.1 ((hqs y).trans hy)
    exact ⟨h, y, hh.symm⟩
  have hBinv : ∀ h : G, ∀ u ∈ q ⁻¹' range ch, h • u ∈ q ⁻¹' range ch := fun h u hu => by
    rw [mem_preimage, hq.map_smul]
    exact hu
  have hIinv : ∀ h : G, ∀ u ∈ q ⁻¹' range Completion.ofCover ∩ q ⁻¹' range ch,
      h • u ∈ q ⁻¹' range Completion.ofCover ∩ q ⁻¹' range ch := fun h u hu =>
    ⟨show q (h • u) ∈ range Completion.ofCover from (hq.map_smul h).symm ▸ hu.1, hBinv h u hu.2⟩
  -- the piece of the tubes
  have hW : ContractibleSpace ↥(q ⁻¹' range ch ∩ range sec) := by
    have hsubset : range sec ⊆ q ⁻¹' range ch := by
      rintro _ ⟨y, rfl⟩
      exact ⟨y, (hqs y).symm⟩
    rw [inter_eq_right.2 hsubset]
    exact hemb.isEmbedding.toHomeomorph.symm.contractibleSpace
  -- the piece off the branch set
  have hoff : ∀ y, sec y ∈ q ⁻¹' range Completion.ofCover ↔ y.1.2 ≠ 0 := fun y => by
    rw [mem_preimage, hqs, ← Completion.preimage_proj_compl, mem_preimage, mem_compl_iff, hproj,
      (he (y.1.1, planeSq y.1.2) (hsub ⟨y.2.1, y.2.2⟩)).1, planeSq_eq_zero_iff]
  let m := sec ∘ offAxis (q := (0 : ℝ × ℝ)) (r := r)
  have hm : IsOpenEmbedding m := hemb.comp (isOpenEmbedding_offAxis _ r)
  have hmrange : range m = q ⁻¹' range Completion.ofCover ∩ q ⁻¹' range ch ∩ range sec := by
    ext u
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨⟨(hoff _).2 (offAxis_ne_zero a), _, (hqs _).symm⟩, _, rfl⟩
    · rintro ⟨⟨hu, -⟩, y, rfl⟩
      obtain ⟨a, rfl⟩ := (eq_zero_or_exists_offAxis y).resolve_left ((hoff y).1 hu)
      exact ⟨a, rfl⟩
  let φ := (Homeomorph.setCongr hmrange.symm).trans hm.isEmbedding.toHomeomorph.symm
  have : ContractibleSpace ↥(ball (0 : ℝ × ℝ) r) :=
    (convex_ball _ _).contractibleSpace ⟨0, mem_ball_self hr⟩
  obtain ⟨h0, h1, h1', hk⟩ := punctured_squareDomain_cohomology ↥(ball (0 : ℝ × ℝ) r) hr
  let eφ := fun k => singularCohomologyB.equivOfHomotopyEquiv ℚ ℚ k φ.toHomotopyEquiv
  have := fun k => translates_data (g := g) hemb.isOpen_range hIinv hgen hsep
    (fun u hu => hcov u hu.2) k
  refine ⟨fun k hk0 => (translates_data (g := g) hemb.isOpen_range hBinv hgen hsep hcov k).2
      (subsingleton_singularCohomology_of_contractibleSpace ℚ _ ℚ hk0), fun k h2k => ?_,
    fun ρ hρ => ⟨?_, ?_⟩⟩
  · exact (this k).2 (have := hk k h2k; (eφ k).symm.toEquiv.subsingleton)
  · exact ((this 0).1 (Module.Finite.equiv (eφ 0)) ρ hρ).1
  · have h := (this 1).1 (Module.Finite.equiv (eφ 1)) ρ hρ
    rw [← (eφ 1).finrank_eq, h1', mul_one] at h
    exact h

end CassonGordon
