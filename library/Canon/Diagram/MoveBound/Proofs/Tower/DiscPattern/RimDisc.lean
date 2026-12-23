/-
A disc cut off by a null rim of a surface in the boundary.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.TopManifold.Basic
import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.BoundaryCurve
import Canon.Other.Proofs.Lemmas.Manifold.PL.BoundaryTriangles
import Canon.Other.Proofs.Lemmas.Manifold.PL.TopologicalChart
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundaryInjective
import Canon.Other.Proofs.Lemmas.Manifold.Surface.InnermostRim
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.Disc

/-!
# A disc cut off by a null rim

Let a compact connected surface lie in the boundary of a polyhedral three-manifold, with its edge
in the edges, and be no disc. If a curve in the edge is null in the boundary, an innermost one
bounds a piecewise affine square in the boundary that is off the surface inside. The square
retracts, less its centre and with a collar, to the surface, where its rim is not null.

## Main results

* `LowDimensionalTopology.Tower.exists_rim_disc`.

This file contains auxiliary lemmas only.
-/

open Set Metric Function Topology Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Geometry.SimplicialComplex ℝ E}

omit [FiniteDimensional ℝ E] in
/-- A polyhedral manifold is a topological manifold. -/
theorem isTopologicalManifoldWithBoundary_of_isPLManifoldSet {n : ℕ} [NeZero n] {Z : Set E}
    [SecondCountableTopology Z] (hZ : IsPLManifoldSet n Z) :
    IsTopologicalManifoldWithBoundary n Z :=
  ⟨inferInstance, inferInstance, fun w => by
    obtain ⟨U, f, hf, hwU⟩ := hZ w.1 w.2
    obtain ⟨e, hes, -⟩ := hf.exists_halfSpace_chart w
    exact ⟨e, hes ▸ hwU⟩⟩

/-- The boundary of a polyhedral three-manifold is a closed surface. -/
theorem isTopologicalManifold_plBoundary (hX : IsPLManifoldSet 3 K.space) :
    TopManifold.IsTopologicalManifold 2 (plBoundary 3 K.space) ∧
      HasPlaneCharts (plBoundary 3 K.space) := by
  have hM := isTopologicalManifoldWithBoundary_of_isPLManifoldSet hX
  have himg : Subtype.val '' manifoldBoundary 3 K.space = plBoundary 3 K.space :=
    Subset.antisymm
      (by rintro _ ⟨y, hy, rfl⟩; exact (mem_plBoundary_iff_mem_manifoldBoundary hX y).2 hy)
      fun y hy => ⟨⟨y, hy.1⟩, (mem_plBoundary_iff_mem_manifoldBoundary hX ⟨y, hy.1⟩).1 hy, rfl⟩
  let φ : manifoldBoundary 3 K.space ≃ₜ plBoundary 3 K.space :=
    (IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr himg)
  refine ⟨?_, fun x => ?_⟩
  · have h := (TopManifold.IsTopologicalManifold.ofOther hM).boundary.1
    rw [TopManifold.boundary_eq_other_of_other hM] at h
    exact h.of_homeomorph φ
  · obtain ⟨e, he⟩ := DehnLemma.hasPlaneCharts_manifoldBoundary hM (φ.symm x)
    exact ⟨φ.symm.toOpenPartialHomeomorph.trans e, by simpa using he⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The inside of a surface in a surface without boundary is open there. -/
theorem exists_isOpen_inter_eq_interior {X A : Set E} (hX : HasPlaneCharts X) (hA : A ⊆ X) :
    ∃ W, IsOpen W ∧ X ∩ W = Subtype.val '' manifoldInterior 2 A := by
  have hopen := isOpen_image_of_planeCharts
    (hasPlaneCharts_of_manifoldInterior_eq_univ (manifoldInterior_manifoldInterior 2)) hX
    isOpen_univ (f := fun p : manifoldInterior 2 A => (⟨p.1.1, hA p.1.2⟩ : X))
    (by fun_prop) fun a _ b _ e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
  obtain ⟨W, hW, hWe⟩ := isOpen_induced_iff.1 hopen
  refine ⟨W, hW, ?_⟩
  ext y
  refine ⟨fun ⟨hyX, hyW⟩ => ?_, ?_⟩
  · obtain ⟨p, -, hp⟩ := hWe.subset (show (⟨y, hyX⟩ : X) ∈ Subtype.val ⁻¹' W from hyW)
    exact ⟨p.1, p.2, congrArg Subtype.val hp⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨hA p.2, hWe.superset
      ⟨⟨p, hp⟩, mem_univ _, rfl⟩⟩

/-- A nonzero point of the plane pushed out to the unit circle if it is inside. -/
def rimPush (z : ℂ) : ℂ :=
  (max ‖z‖ 1 / ‖z‖) • z

/-- The push fixes what is outside the open disc. -/
theorem rimPush_of_one_le {z : ℂ} (hz : 1 ≤ ‖z‖) : rimPush z = z := by
  rw [rimPush, max_eq_left hz, div_self (by linarith), one_smul]

/-- The pushed point has modulus at least one. -/
theorem norm_rimPush {z : ℂ} (hz : z ≠ 0) : ‖rimPush z‖ = max ‖z‖ 1 := by
  rw [rimPush, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz)]

/-- The push is continuous off the origin. -/
theorem continuousOn_rimPush : ContinuousOn rimPush {0}ᶜ :=
  ((continuous_norm.max continuous_const).continuousOn.div continuous_norm.continuousOn
    fun _ hz => norm_ne_zero_iff.2 hz).smul continuousOn_id

/-- **A disc cut off by a null rim.** -/
theorem exists_rim_disc (hK : K.faces.Finite) (hX : IsPLManifoldSet 3 K.space) {A : Set E}
    (hA : A ⊆ plBoundary 3 K.space) (hAc : IsCompact A) (hAn : IsConnected A)
    (hAm : IsTopologicalManifoldWithBoundary 2 A) (hnc : ¬ ContractibleSpace A)
    (hedge : Subtype.val '' manifoldBoundary 2 A ⊆
      ⋃ e ∈ {e ∈ K.faces | e.card ≤ 2}, convexHull ℝ (e : Set E))
    (γ : C(Circle, plBoundary 3 K.space)) (hγ : Injective γ)
    (hγA : ∀ z, (γ z : E) ∈ Subtype.val '' manifoldBoundary 2 A) (hnull : γ.Nullhomotopic) :
    ∃ (j : (Fin 2 → ℝ) → E) (W : Set E) (ρ : C(↥(plBoundary 3 K.space ∩ W), A)),
      IsPiecewiseAffineOn j (plBall 2) ∧ InjOn j (plBall 2) ∧
      j '' plBall 2 ⊆ plBoundary 3 K.space ∧ IsOpen W ∧
      (∀ y : ↥(plBoundary 3 K.space ∩ W), (y : E) ∉ j '' plBall 2 →
        (y : E) ∈ A \ closure (plBoundary 3 K.space \ A) ∧ (ρ y : E) = y) ∧
      IsEssential (plBoundary 3 K.space ∩ W) ρ (j '' plSphere 1) ∧
      j '' plBall 2 ⊆ closure (j '' plBall 2 \ Subtype.val '' manifoldBoundary 2 A) ∧
      ∀ P : Set E, IsPreconnected P →
        P ⊆ plBoundary 3 K.space \ Subtype.val '' manifoldBoundary 2 A →
        (P ∩ j '' plBall 2).Nonempty → P ⊆ j '' plBall 2 := by
  classical
  revert γ
  set X := plBoundary 3 K.space with hXdef
  intro γ hγ hγA hnull
  set C := Subtype.val '' manifoldBoundary 2 A
  obtain ⟨hX2, hXp⟩ := isTopologicalManifold_plBoundary hX
  have : CompactSpace A := isCompact_iff_compactSpace.1 hAc
  have : ConnectedSpace A := isConnected_iff_connectedSpace.1 hAn
  have hCA : C ⊆ A := Subtype.coe_image_subset A _
  have hbd : IsClosed (manifoldBoundary 2 A) := isClosed_compl_iff.2 (isOpen_manifoldInterior)
  have hC : IsCompact C := hbd.isCompact.image continuous_subtype_val
  let ψ : manifoldBoundary 2 A ≃ₜ C := IsEmbedding.subtypeVal.homeomorphImage _
  have hCarcs : HasArcs C := fun x => by
    obtain ⟨g, hg, hx⟩ := hAm.hasArcs_manifoldBoundary (ψ.symm x)
    obtain ⟨t, ht⟩ := hx
    exact ⟨ψ ∘ g, ψ.isOpenEmbedding.comp hg, t, by simp [ht]⟩
  -- the null curve as a map of the disc
  obtain ⟨F, hF⟩ := exists_disc_extension_of_nullhomotopic hnull
  let e := (Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
  let f : ℂ → E := fun z =>
    if hz : e z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 then F ⟨e z, hz⟩ else 0
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, e z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun z hz => by
      rwa [mem_closedBall_zero_iff, e.norm_map, ← mem_closedBall_zero_iff]
  have hfc : ContinuousOn f (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (F.continuous.comp ((e.continuous.comp
      continuous_subtype_val).subtype_mk fun z => hmem z.1 z.2))).congr
      fun z => by simp only [domRestrict_apply, f, dif_pos (hmem z.1 z.2)]; rfl
  have hfγ : ∀ z : Circle, f z = γ z := fun z => by
    simp only [f, dif_pos (hmem _ (mem_closedBall_zero_iff.2 z.norm_coe.le))]
    exact congrArg Subtype.val (hF z _)
  have hfX : MapsTo f (closedBall 0 1) X := fun z hz => by
    simp only [f, dif_pos (hmem z hz)]; exact (F _).2
  obtain ⟨g, hg, hgX, hgC, hgfree⟩ := exists_innermost_rim hXp hC hCarcs (hCA.trans hA) hfc hfX
    (fun z hz w hw h => by
      rw [hfγ ⟨z, hz⟩, hfγ ⟨w, hw⟩] at h
      exact congrArg Subtype.val (hγ (Subtype.ext h)))
    (fun z hz => by rw [hfγ ⟨z, hz⟩]; exact hγA _)
  -- the rim as a circle of the edge of the surface
  have hcirc : ∀ z : Circle, (z : ℂ) ∈ sphere (0 : ℂ) 1 := fun z => z.2
  have hrimA : ∀ z : Circle, g z ∈ A := fun z => hCA (hgC (mem_image_of_mem g (hcirc z)))
  let c : C(Circle, A) := ⟨fun z => ⟨g z, hrimA z⟩,
    (hg.continuousOn.comp_continuous continuous_subtype_val
      fun z => sphere_subset_closedBall (hcirc z)).subtype_mk _⟩
  have hci : Injective c := fun z w h => Subtype.ext (hg.injOn (sphere_subset_closedBall (hcirc z))
    (sphere_subset_closedBall (hcirc w)) (congrArg Subtype.val h))
  have hcb : ∀ z, c z ∈ manifoldBoundary 2 A := fun z => by
    obtain ⟨p, hp, hpe⟩ := hgC (mem_image_of_mem g (hcirc z))
    rwa [show c z = p from Subtype.ext hpe.symm]
  have hcnull : ¬ c.Nullhomotopic := fun hn =>
    hnc <| hAm.contractibleSpace_of_nullhomotopic_boundary c hci hcb
      (isOpen_iff_eventually.2 fun y hy => by
        obtain ⟨z, hz⟩ := hy
        have h := (hg.rim_eq_component hC hCarcs hgC).2 _ (mem_image_of_mem g (hcirc z))
        rw [show g (z : ℂ) = (y : A).1 from congrArg Subtype.val hz] at h
        filter_upwards [(continuous_subtype_val.comp continuous_subtype_val).tendsto y h] with q hq
        obtain ⟨w, hw, hwq⟩ := hq ⟨q.1, q.2, rfl⟩
        exact ⟨⟨w, hw⟩, Subtype.ext hwq⟩) hn
  obtain ⟨W₁, hW₁, hW₁e⟩ := exists_isOpen_inter_eq_interior hXp hA
  have hint : A \ C ⊆ Subtype.val '' manifoldInterior 2 A := fun y hy =>
    ⟨⟨y, hy.1⟩, not_not.1 fun h => hy.2 ⟨_, h, rfl⟩, rfl⟩
  have hball : IsPreconnected (ball (0 : ℂ) 1) := (convex_ball _ _).isPreconnected
  have hgball : IsPreconnected (g '' ball 0 1) :=
    hball.image g (hg.continuousOn.mono ball_subset_closedBall)
  have hdense : g '' closedBall 0 1 ⊆ closure (g '' ball 0 1) := by
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact ContinuousOn.image_closure (by rw [closure_ball _ one_ne_zero]; exact hg.continuousOn)
  have hoffA : Disjoint (g '' ball 0 1) A := by
    refine disjoint_left.2 fun y hy hyA => hcnull ?_
    have hyC : ∀ w ∈ g '' ball 0 1, w ∉ C := fun w hw => disjoint_left.1 hgfree hw
    have hsub : g '' ball 0 1 ⊆ A := fun w hw => by
      by_contra hwA
      obtain ⟨v, hv, hvW, hvA⟩ := hgball W₁ Aᶜ hW₁ hAc.isClosed.isOpen_compl
        (fun v hv => (em (v ∈ A)).imp
          (fun h => (hW₁e.superset (hint ⟨h, hyC v hv⟩)).2) id)
        ⟨y, hy, (hW₁e.superset (hint ⟨hyA, hyC y hy⟩)).2⟩ ⟨w, hw, hwA⟩
      obtain ⟨u, hu, rfl⟩ := hv
      obtain ⟨p, -, hp⟩ := hW₁e.subset ⟨hgX (ball_subset_closedBall hu), hvW⟩
      exact hvA (hp ▸ p.2)
    have hall : ∀ z : closedBall (0 : ℂ) 1, g z ∈ A := fun z =>
      closure_minimal hsub hAc.isClosed (hdense (mem_image_of_mem g z.2))
    let G : C(closedBall (0 : ℂ) 1, A) := ⟨fun z => ⟨g z, hall z⟩,
      (hg.continuousOn.comp_continuous continuous_subtype_val fun z => z.2).subtype_mk _⟩
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    let ι : C(Circle, closedBall (0 : ℂ) 1) :=
      ⟨fun z => ⟨z, sphere_subset_closedBall (hcirc z)⟩, by fun_prop⟩
    have hn : ((G.comp (ContinuousMap.id _)).comp ι).Nullhomotopic :=
      ((id_nullhomotopic (closedBall (0 : ℂ) 1)).comp_right G).comp_left ι
    exact (show c = (G.comp (ContinuousMap.id _)).comp ι from rfl) ▸ hn
  -- the piecewise affine square
  obtain ⟨L, hL, hLX, hLmem⟩ := exists_subcomplex_space hK (A := X) (fun y hy => hy.1)
    fun s hs ⟨y, hy, hyX⟩ => by
      obtain ⟨t, ht, hst⟩ := exists_boundaryTriangle_superset hK hX hs hy hyX
      exact (convexHull_mono (Finset.coe_subset.2 hst)).trans
        (convexHull_subset_plBoundary hK hX ht)
  let δ : C(closedBall (0 : ℂ) 1, L.space) := ⟨fun z => ⟨g z, hLX.symm ▸ hgX z.2⟩,
    (hg.continuousOn.comp_continuous continuous_subtype_val fun z => z.2).subtype_mk _⟩
  obtain ⟨j, hj, hjr⟩ := NormalSurfaces.Conjugacy.exists_bijOn_plBall_of_disc (δ := δ)
    (hX2.of_homeomorph (Homeomorph.setCongr hLX.symm)) hL
    (fun a b h => Subtype.ext (hg.injOn a.2 b.2 (congrArg Subtype.val h))) (by
      rintro _ ⟨z, hz, rfl⟩
      have hzC : g z ∈ C := hgC (mem_image_of_mem g (mem_sphere_zero_iff_norm.2 hz))
      obtain ⟨e', ⟨heK, he2⟩, hze⟩ := mem_iUnion₂.1 (hedge hzC)
      obtain ⟨r, hre, hrne, hzr⟩ := exists_mem_openFace hze
      have hrK := K.down_closed heK hre hrne
      refine mem_biUnion (x := r) ⟨(hLmem r).2 ⟨hrK, ?_⟩, (Finset.card_le_card hre).trans he2⟩
        (openFace_subset_convexHull r hzr)
      obtain ⟨t, ht, hrt⟩ := exists_boundaryTriangle_superset hK hX hrK hzr (hgX z.2)
      exact (convexHull_mono (Finset.coe_subset.2 hrt)).trans
        (convexHull_subset_plBoundary hK hX ht))
  have hjD : j '' plBall 2 = g '' closedBall 0 1 := by
    rw [hj.bijOn.image_eq]
    exact (range_comp g Subtype.val).trans (by rw [Subtype.range_coe])
  have hjS : j '' plSphere 1 = g '' sphere 0 1 := by
    rw [hjr]
    ext y
    exact ⟨fun ⟨z, hz, h⟩ => ⟨z, mem_sphere_zero_iff_norm.2 hz, h⟩,
      fun ⟨z, hz, h⟩ => ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, h⟩⟩
  -- the collar outside
  obtain ⟨U, k, -, hcU, hk, hk₀, hk₁, -⟩ := hAm.exists_collar (isCompact_range c.continuous)
  let cU : Circle → U := fun z => ⟨⟨c z, hcb z⟩, hcU _ (mem_range_self z)⟩
  have hcUc : Continuous cU := by fun_prop
  let sh : ℝ → Ico (0 : ℝ) 1 := fun t =>
    if h : t - 1 ∈ Ico (0 : ℝ) 1 then ⟨t - 1, h⟩ else ⟨0, by simp⟩
  have hunit : ∀ z : ℂ, z ≠ 0 → ‖z‖⁻¹ • z ∈ sphere (0 : ℂ) 1 := fun z hz =>
    mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)])
  let out : ℂ → E := fun z => if hz : z = 0 then 0 else
    (k (cU ⟨‖z‖⁻¹ • z, hunit z hz⟩, sh ‖z‖) : A)
  let G : ℂ → E := fun z => if ‖z‖ ≤ 1 then g z else out z
  set B := closedBall (0 : ℂ) (3 / 2)
  have hG : ∀ z ∈ B, z ∉ closedBall (0 : ℂ) 1 →
      ∃ (u : Circle) (t : Ico (0 : ℝ) 1), G z = (k (cU u, t) : E) ∧ 0 < (t : ℝ) ∧
        z = (1 + (t : ℝ)) • (u : ℂ) := fun z hzB hz => by
    rw [mem_closedBall_zero_iff, not_le] at hz
    have hzB' : ‖z‖ ≤ 3 / 2 := mem_closedBall_zero_iff.1 hzB
    have h : ‖z‖ - 1 ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hz0 : z ≠ 0 := fun h => by norm_num [h] at hz
    refine ⟨⟨‖z‖⁻¹ • z, hunit z hz0⟩, sh ‖z‖,
      by simp only [G, if_neg (not_le.2 hz), out, dif_neg hz0], ?_, ?_⟩
    · simp only [sh, dif_pos h]; linarith
    · simp only [sh, dif_pos h]
      rw [smul_smul, add_sub_cancel, mul_inv_cancel₀ (norm_ne_zero_iff.2 hz0), one_smul]
  have hGA : ∀ z ∈ B, 1 ≤ ‖z‖ → G z ∈ A := fun z hzB hz => by
    rcases hz.eq_or_lt with h | h
    · simp only [G, if_pos h.ge]
      exact hCA (hgC (mem_image_of_mem g (mem_sphere_zero_iff_norm.2 h.symm)))
    · obtain ⟨u, t, hu, -, -⟩ := hG z hzB (by simpa using h)
      exact hu ▸ (k _).2
  have hGX : ∀ z ∈ B, G z ∈ X := fun z hzB => (le_total ‖z‖ 1).elim
    (fun h => by simp only [G, if_pos h]; exact hgX (mem_closedBall_zero_iff.2 h))
    fun h => hA (hGA z hzB h)
  have hGc : ContinuousOn G B := by
    refine ContinuousOn.if (fun z hz => ?_) ?_ ?_
    · have hz1 : ‖z‖ = 1 := by
        have := frontier_le_subset_eq continuous_norm continuous_const hz.2
        simpa using this
      have hz0 : z ≠ 0 := fun h => by simp [h] at hz1
      simp only [out, dif_neg hz0, sh, hz1, sub_self, left_mem_Ico, zero_lt_one, ↓reduceDIte,
        inv_one, one_smul]
      rw [hk₀]
      rfl
    · refine hg.continuousOn.mono ?_
      rw [show {z : ℂ | ‖z‖ ≤ 1} = closedBall 0 1 by ext; simp]
      exact (inter_subset_right).trans (closure_minimal subset_rfl isClosed_closedBall)
    · have hsub : B ∩ closure {z : ℂ | ¬ ‖z‖ ≤ 1} ⊆ {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 3 / 2} := fun z hz =>
        ⟨closure_minimal (fun w hw => (not_le.1 hw).le)
          (isClosed_le continuous_const continuous_norm) hz.2, mem_closedBall_zero_iff.1 hz.1⟩
      refine ContinuousOn.mono ?_ hsub
      rw [continuousOn_iff_continuous_domRestrict]
      have hz0 : ∀ z : {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 3 / 2}, (z : ℂ) ≠ 0 := fun z h => by
        have := z.2.1; norm_num [h] at this
      refine (continuous_subtype_val.comp (hk.continuous.comp ((hcUc.comp
        (Continuous.subtype_mk (f := fun z : {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 3 / 2} =>
          ‖(z : ℂ)‖⁻¹ • (z : ℂ)) ((continuous_norm.comp continuous_subtype_val).inv₀
            (fun z => norm_ne_zero_iff.2 (hz0 z)) |>.smul continuous_subtype_val) fun z =>
            hunit z (hz0 z))).prodMk
        (Continuous.subtype_mk (f := fun z : {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 3 / 2} => ‖(z : ℂ)‖ - 1)
          (by fun_prop) fun z => ⟨by linarith [z.2.1], by linarith [z.2.2]⟩)))).congr fun z => ?_
      have h : ‖(z : ℂ)‖ - 1 ∈ Ico (0 : ℝ) 1 := ⟨by linarith [z.2.1], by linarith [z.2.2]⟩
      simp only [domRestrict_apply, out, dif_neg (hz0 z), sh, dif_pos h]
      rfl
  have hkoff : ∀ u (t : Ico (0 : ℝ) 1), 0 < (t : ℝ) → (k (cU u, t) : E) ∈ A \ C := fun u t ht =>
    ⟨(k _).2, fun ⟨p, hp, hpe⟩ => ht.ne' (hk₁ _ (Subtype.ext hpe ▸ hp))⟩
  have hdisj : ∀ u (t : Ico (0 : ℝ) 1), 0 < (t : ℝ) → (k (cU u, t) : E) ∉ g '' closedBall 0 1 := by
    rintro u t ht ⟨w, hw, he⟩
    obtain ⟨hA', hC'⟩ := hkoff u t ht
    rw [← he] at hA' hC'
    rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h | h
    · exact disjoint_left.1 hoffA (mem_image_of_mem g (mem_ball_zero_iff.2 h)) hA'
    · exact hC' (hgC (mem_image_of_mem g (mem_sphere_zero_iff_norm.2 h)))
  have hGi : InjOn G B := fun a ha b hb h => by
    by_cases ha1 : a ∈ closedBall (0 : ℂ) 1 <;> by_cases hb1 : b ∈ closedBall (0 : ℂ) 1
    · simp only [G, if_pos (mem_closedBall_zero_iff.1 ha1),
        if_pos (mem_closedBall_zero_iff.1 hb1)] at h
      exact hg.injOn ha1 hb1 h
    · obtain ⟨u, t, hu, ht, -⟩ := hG b hb hb1
      simp only [G, if_pos (mem_closedBall_zero_iff.1 ha1)] at h
      exact absurd ⟨a, ha1, h.trans hu⟩ (hdisj u t ht)
    · obtain ⟨u, t, hu, ht, -⟩ := hG a ha ha1
      simp only [G, if_pos (mem_closedBall_zero_iff.1 hb1)] at h
      exact absurd ⟨b, hb1, h.symm.trans hu⟩ (hdisj u t ht)
    · obtain ⟨u, t, hu, -, hua⟩ := hG a ha ha1
      obtain ⟨u', t', hu', -, hub⟩ := hG b hb hb1
      have he := hk.injective (Subtype.ext (hu.symm.trans (h.trans hu')))
      rw [Prod.ext_iff] at he
      rw [hua, hub, show t = t' from he.2,
        show u = u' from hci (congrArg (fun q : U => q.1.1) he.1 :)]
  -- the retraction
  set R₀ := ball (0 : ℂ) (3 / 2) \ {0}
  have hR₀ : R₀ ⊆ B := sdiff_subset.trans ball_subset_closedBall
  obtain ⟨W, hW, hWe⟩ : ∃ W, IsOpen W ∧ X ∩ W = G '' R₀ := by
    let f' : B → X := fun z => ⟨G z, hGX z z.2⟩
    have hcharts : HasPlaneCharts (ball (0 : ℂ) (3 / 2) \ {0} : Set ℂ) := fun z =>
      ⟨(TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe
        ⟨R₀, isOpen_ball.sdiff isClosed_singleton⟩ ⟨z⟩), by simp⟩
    have hopen := isOpen_image_of_planeCharts hcharts hXp isOpen_univ
      (f := fun z : R₀ => (⟨G z, hGX z (hR₀ z.2)⟩ : X))
      ((hGc.comp_continuous continuous_subtype_val fun z => hR₀ z.2).subtype_mk _).continuousOn
      fun a _ b _ e => Subtype.ext (hGi (hR₀ a.2) (hR₀ b.2) (congrArg Subtype.val e))
    obtain ⟨W, hW, hWe⟩ := isOpen_induced_iff.1 hopen
    refine ⟨W, hW, ?_⟩
    ext y
    refine ⟨fun ⟨hyX, hyW⟩ => ?_, ?_⟩
    · obtain ⟨p, -, hp⟩ := hWe.subset (show (⟨y, hyX⟩ : X) ∈ Subtype.val ⁻¹' W from hyW)
      exact ⟨p.1, p.2, congrArg Subtype.val hp⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨hGX p (hR₀ hp), hWe.superset ⟨⟨p, hp⟩, mem_univ _, rfl⟩⟩
  set inv := invFunOn G B
  have hinv : ∀ {y}, y ∈ X ∩ W → inv y ∈ R₀ ∧ G (inv y) = y := fun {y} hy => by
    obtain ⟨z, hz, rfl⟩ := hWe.subset hy
    rw [show inv (G z) = z from hGi.leftInvOn_invFunOn (hR₀ hz)]
    exact ⟨hz, rfl⟩
  have hpush : ∀ z ∈ R₀, rimPush z ∈ B ∧ 1 ≤ ‖rimPush z‖ := fun z hz => by
    rw [mem_closedBall_zero_iff, norm_rimPush (by simpa using hz.2)]
    exact ⟨max_le (mem_ball_zero_iff.1 hz.1).le (by norm_num), le_max_right _ _⟩
  have hρA : ∀ y : ↥(X ∩ W), G (rimPush (inv y)) ∈ A := fun y =>
    hGA _ (hpush _ (hinv y.2).1).1 (hpush _ (hinv y.2).1).2
  have hρc : ContinuousOn (fun y => G (rimPush (inv y))) (X ∩ W) := by
    refine hGc.comp (continuousOn_rimPush.comp ?_ fun y hy => (hinv hy).1.2) fun y hy =>
      (hpush _ (hinv hy).1).1
    refine (continuousOn_invFunOn (isCompact_closedBall _ _) hGc hGi).mono ?_
    rw [hWe]
    exact image_mono hR₀
  refine ⟨j, W, ⟨fun y => ⟨_, hρA y⟩, (continuousOn_iff_continuous_domRestrict.1 hρc).subtype_mk _⟩,
    hj.isPiecewiseAffineOn, hj.bijOn.injOn, ?_, hW, ?_, ?_, ?_, ?_⟩
  · rw [hjD]; exact image_subset_iff.2 hgX
  · intro y hy
    obtain ⟨hz, hGz⟩ := hinv y.2
    have hz1 : inv y ∉ closedBall (0 : ℂ) 1 := fun h => hy (hjD ▸ ⟨inv y, h, by
      simpa only [G, if_pos (mem_closedBall_zero_iff.1 h)] using hGz⟩)
    obtain ⟨u, t, hu, ht, -⟩ := hG _ (hR₀ hz) hz1
    have hyA : (y : E) ∈ A \ C := by rw [← hGz, hu]; exact hkoff u t ht
    refine ⟨⟨hyA.1, fun hcl => ?_⟩, ?_⟩
    · have hyW := (hW₁e.superset (hint hyA)).2
      obtain ⟨v, hv, hvX, hvA⟩ := mem_closure_iff.1 hcl W₁ hW₁ hyW
      obtain ⟨p, -, hp⟩ := hW₁e.subset ⟨hvX, hv⟩
      exact hvA (hp ▸ p.2)
    · show G (rimPush (inv y)) = y
      rw [rimPush_of_one_le (le_of_lt (by simpa using hz1)), hGz]
  · have hsub : j '' plSphere 1 ⊆ X ∩ W := by
      rw [hjS, hWe]
      rintro _ ⟨z, hz, rfl⟩
      have h1 := mem_sphere_zero_iff_norm.1 hz
      exact ⟨z, ⟨mem_ball_zero_iff.2 (by rw [h1]; norm_num), fun h => by
        simp [show z = 0 from h] at h1⟩, by simp only [G, if_pos h1.le]⟩
    refine ⟨hsub, fun hn => hcnull ?_⟩
    let r : C(Circle, j '' plSphere 1) :=
      ⟨fun z => ⟨g z, hjS.superset (mem_image_of_mem g (hcirc z))⟩,
      (hg.continuousOn.comp_continuous continuous_subtype_val
        fun z => sphere_subset_closedBall (hcirc z)).subtype_mk _⟩
    convert hn.comp_left r using 1
    ext z
    have h1 : ‖(z : ℂ)‖ = 1 := z.norm_coe
    have hzB : (z : ℂ) ∈ B := mem_closedBall_zero_iff.2 (by rw [h1]; norm_num)
    show g z = G (rimPush (inv (g z)))
    rw [show g (z : ℂ) = G z by simp only [G, if_pos h1.le],
      show inv (G z) = (z : ℂ) from hGi.leftInvOn_invFunOn hzB,
      rimPush_of_one_le h1.ge]
  · rw [hjD]
    refine hdense.trans (closure_mono fun y hy => ⟨image_mono ball_subset_closedBall hy, ?_⟩)
    exact disjoint_left.1 hgfree hy
  · intro P hP hPX ⟨y, hyP, hyD⟩ w hw
    rw [hjD] at hyD ⊢
    by_contra hwD
    have hrimP : Disjoint P (g '' sphere 0 1) :=
      disjoint_left.2 fun v hv hvs => (hPX hv).2 (hgC hvs)
    exact hwD <| ((hg.subset_or_disjoint_of_disjoint_rim hXp hgX hP (fun v hv => (hPX hv).1) hrimP
      ).resolve_right fun h => disjoint_left.1 h hyP hyD).trans
        (image_mono ball_subset_closedBall) hw

end LowDimensionalTopology.Tower
