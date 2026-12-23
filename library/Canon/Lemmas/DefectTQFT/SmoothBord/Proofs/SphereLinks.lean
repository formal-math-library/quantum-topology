/-
The links of the inner vertices of triangulated oriented three-manifolds.
-/
import Canon.Bridge.Proofs.DefectTQFT.RTDefect.FullSubdivision
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.ManifoldComplex
import Canon.Lemmas.DefectTQFT.Bord.IsoOfTopIso
import Canon.Lemmas.DefectTQFT.Bord.LocalLink
import Canon.Lemmas.DefectTQFT.Bord.TopIsoIsotopy
import Canon.Lemmas.DefectTQFT.SmoothBord.ModelChart
import Canon.Lemmas.DefectTQFT.SmoothBord.OpenPart
import Canon.Lemmas.FurtherTheory.RTDefect.Suspension
import Canon.Lemmas.OrientedStratified.Inner
import Canon.Lemmas.OrientedStratified.ManifoldBoundary
import Canon.Lemmas.OrientedStratified.SmoothStructure

/-!
# The links of inner vertices

In a triangulated oriented three-manifold the link of a vertex inside the manifold is a piecewise
linear sphere with its signs.

## Main result

* `DefectTQFT.StratifiedComplex.IsOpenPart.exists_equivalent_underlying_link`
-/

open Set Filter Topology SignedModel OrientedStratified
open scoped Manifold

noncomputable section

universe u v

namespace DefectTQFT.StratifiedComplex

variable {n c k : ℕ} {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c}

section Signs

variable {C : Set (Fin k → ℝ)} {Z : Type*} [TopologicalSpace Z] {f : Z → P.Space}

/-- Coordinates around an inner point of an oriented chart are an oriented chart with one of the
two signs. -/
theorem IsOriented.exists_chart {e : OpenPartialHomeomorph Z (SignedModel C)}
    (he : P.IsOriented f e) {z : Z} (hz : z ∈ e.source)
    (hi : ((e z).2 : Fin k → ℝ) ∈ interior C) {φ : OpenPartialHomeomorph Z (Fin k → ℝ)}
    (hφ : z ∈ φ.source) : ∃ (σ : ℤˣ) (d : OpenPartialHomeomorph Z (SignedModel (fullSpace k))),
      z ∈ d.source ∧ P.IsOriented f d ∧ ∀ y, d y = (σ, ⟨φ y, trivial⟩) := by
  set s := (e z).1 with hs
  let O : Set Z := e.source ∩ e ⁻¹' {p | p.1 = s ∧ (p.2 : Fin k → ℝ) ∈ interior C}
  have hO : IsOpen O := e.isOpen_inter_preimage (((isOpen_discrete {s}).preimage
    continuous_fst).inter (isOpen_interior.preimage (continuous_subtype_val.comp continuous_snd)))
  let U : Set (Fin k → ℝ) := φ.target ∩ φ.symm ⁻¹' O
  have hU : IsOpen U := φ.isOpen_inter_preimage_symm hO
  let h (u : Fin k → ℝ) : Fin k → ℝ := (e (φ.symm u)).2
  have hc : ContinuousOn h U := (continuous_subtype_val.comp continuous_snd).comp_continuousOn
    (e.continuousOn.comp (φ.continuousOn_symm.mono inter_subset_left) fun u hu => hu.2.1)
  have hinj : InjOn h U := fun u hu w hw huw => φ.symm.injOn hu.1 hw.1 (e.injOn hu.2.1 hw.2.1
    (Prod.ext (hu.2.2.1.trans hw.2.2.1.symm) (Subtype.ext huw)))
  have hmem {y : Z} (hy : y ∈ φ.source) (hyO : y ∈ O) : φ y ∈ U :=
    ⟨φ.map_source hy, by rwa [mem_preimage, φ.left_inv hy]⟩
  have hzU : φ z ∈ U := hmem hφ ⟨hz, rfl, hi⟩
  obtain ⟨ρ, hρ⟩ := exists_hasLocalDegree hU hc hinj hzU
  obtain ⟨V, hV, hVo, hzV⟩ := eventually_nhds_iff.1
    ((hρ.eventually hU hc hinj hzU).and (hU.mem_nhds hzU))
  let ι : OpenPartialHomeomorph (Fin k → ℝ) (SignedModel (fullSpace k)) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin k => ℝ).symm.toHomeomorph.toOpenPartialHomeomorph ≫ₕ
      (sheet k (ρ * s)).symm
  let d := φ ≫ₕ OpenPartialHomeomorph.ofSet V hVo ≫ₕ ι
  have hd : ∀ {y}, y ∈ d.source ↔ y ∈ φ.source ∧ φ y ∈ V := by
    intro y
    simp [d, ι, sheet]
  refine ⟨ρ * s, d, hd.2 ⟨hφ, hzV⟩, ?_, fun y => rfl⟩
  intro t ht hT y hy hyt _
  obtain ⟨hyφ, hyV⟩ := hd.1 hy
  have hyO := (hV _ hyV).2.2
  rw [mem_preimage, φ.left_inv hyφ] at hyO
  obtain ⟨G, hG, hGy⟩ := he ht hT y hyO.1 hyt hyO.2.2
  have hhy {w : Z} (hw : w ∈ φ.source) : h (φ w) = (e w).2 := by
    simp only [h, φ.left_inv hw]
  refine ⟨G ∘ h, ?_, ?_⟩
  · rw [hyO.2.1, ← hhy hyφ] at hG
    have h1 := (hV _ hyV).1.comp hG
    rwa [mul_left_comm] at h1
  · filter_upwards [hGy, φ.open_source.mem_nhds hyφ] with w h1 h2
    exact h1.trans (congrArg G (hhy h2)).symm

end Signs

section Charts

/-- The coordinates of the origin. -/
theorem excess_zero (j : Fin (k + 1)) : excess (0 : Fin k → ℝ) j = 0 := by
  have h : (Fin.cons 0 0 : Fin (k + 1) → ℝ) = 0 := by
    ext j
    cases j using Fin.cases <;> simp
  simp [excess, h]

/-- The origin is the apex of the model. -/
theorem conePlace_zero : conePlace (0 : Fin k → ℝ) = Pi.single (2 * (k + 1)) 1 := by
  funext v
  simp [conePlace, excess_zero, Pi.single_apply]

/-- The place of a point in the model is piecewise linear in its coordinates around the origin. -/
theorem isAffineSelectionAt_conePlace : PL.IsAffineSelectionAt id (conePlace (k := k)) 0 := by
  classical
  let c : Fin (k + 1) → (Fin k → ℝ) →ₗ[ℝ] ℝ := Fin.cons 0 fun i => LinearMap.proj i
  have hc (z : Fin k → ℝ) (j : Fin (k + 1)) : c j z = (Fin.cons 0 z : Fin (k + 1) → ℝ) j := by
    cases j using Fin.cases <;> simp [c]
  let A (b : Fin (k + 1)) : (Fin k → ℝ) →ᵃ[ℝ] ℕ → ℝ := (LinearMap.pi fun v : ℕ =>
    (∑ j : Fin (k + 1), if v = 2 * (j : ℕ) then c j - c b else 0) -
      if v = 2 * (k + 1) then ∑ i, (c i - c b) else 0).toAffineMap +
        AffineMap.const ℝ (Fin k → ℝ) (Pi.single (2 * (k + 1)) 1 : ℕ → ℝ)
  refine ⟨{z | ∑ j, excess z j < 1}, (isOpen_lt (continuous_finsetSum _ fun j _ =>
    continuous_excess j) continuous_const).mem_nhds ?_, Finset.univ.image A, fun z hz => ?_⟩
  · simp [excess_zero]
  · obtain ⟨b, hb⟩ := exists_excess_eq_zero z
    refine ⟨A b, Finset.mem_image_of_mem _ (Finset.mem_univ b), funext fun v => ?_⟩
    have he (j : Fin (k + 1)) : excess z j = c j z - c b z := by
      have h1 : excess z j - excess z b = _ := sub_sub_sub_cancel_right _ _ _
      rw [hb, sub_zero] at h1
      rw [h1, hc, hc]
    have hi (p : Prop) [Decidable p] (ℓ : (Fin k → ℝ) →ₗ[ℝ] ℝ) :
        (if p then ℓ else 0) z = if p then ℓ z else 0 := by
      split_ifs <;> rfl
    rw [conePlace, max_eq_left (le_of_lt hz)]
    by_cases hv : v = 2 * (k + 1)
    · subst hv
      simp only [A, he, div_one, if_true, id, AffineMap.coe_add, Pi.add_apply, LinearMap.pi_apply,
        LinearMap.coe_toAffineMap, LinearMap.sub_apply, LinearMap.sum_apply, hi,
        AffineMap.const_apply, Pi.single_eq_same]
      ring
    · simp [A, he, hi, hv]

/-- A complex whose realisation is a three-manifold with boundary has piecewise linear coordinates
around the inner points. -/
theorem exists_piecewiseLinearChart
    (hP : ∀ x : P.Space, ∃ e : OpenPartialHomeomorph P.Space (EuclideanHalfSpace 3), x ∈ e.source)
    {x : P.Space} {e : OpenPartialHomeomorph P.Space (Fin 3 → ℝ)} (hx : x ∈ e.source) :
    ∃ φ : OpenPartialHomeomorph P.Space (Fin 3 → ℝ), x ∈ φ.source ∧ φ x = 0 ∧
      PL.IsAffineSelectionAt Subtype.val φ x := by
  classical
  obtain ⟨K, h, hK, -⟩ := P.exists_isFullSubdivision one_pos
  have hh := hK.apply_eq
  obtain ⟨U, f, hf, hxU⟩ := Canon.isPLManifoldSet_of_isTopologicalManifoldWithBoundary
    hK.finite_faces (Canon.IsTopologicalManifoldWithBoundary.of_homeomorph (M := P.Space)
      ⟨inferInstance, inferInstance, hP⟩ h) (h x) (h x).2
  let O : Set P.Space := {y | (h y : P.vertexFinset → ℝ) ∈ U}
  have hO : IsOpen O := hf.isOpen.preimage (continuous_subtype_val.comp h.continuous)
  let g (y : P.Space) : Fin 3 → ℝ := f (h y) - f (h x)
  have hg : ContinuousOn g O := (hf.isPiecewiseAffineOn.1.comp
    (continuous_subtype_val.comp h.continuous).continuousOn fun y hy => ⟨(h y).2, hy⟩).sub
      continuousOn_const
  have hinj : InjOn g O := fun y hy w hw hyw => h.injective (Subtype.ext (Subtype.mk.inj
    (hf.isEmbedding.injective (a₁ := ⟨_, (h y).2, hy⟩) (a₂ := ⟨_, (h w).2, hw⟩)
      (sub_left_injective hyw))))
  obtain ⟨E, hE, hEg⟩ := exists_openPartialHomeomorph (g := g ∘ e.symm)
    (e.isOpen_inter_preimage_symm hO)
    (hg.comp (e.continuousOn_symm.mono inter_subset_left) fun u hu => hu.2)
    (hinj.comp (e.symm.injOn.mono inter_subset_left) fun u hu => hu.2)
  obtain ⟨V, hV, A, hA, hVA⟩ := hf.isPiecewiseAffineOn.2 (h x) ⟨(h x).2, hxU⟩
  have hsel : PL.IsAffineSelectionAt Subtype.val g x := by
    refine ⟨{y | (h y : P.vertexFinset → ℝ) ∈ V}, ?_, hA.toFinset.image
      fun a : (P.vertexFinset → ℝ) →ᴬ[ℝ] Fin 3 → ℝ =>
        (a.toAffineMap - AffineMap.const ℝ _ (f (h x))).comp P.coords.toAffineMap, fun y hy => ?_⟩
    · refine (tendsto_nhdsWithin_iff.2 ⟨(continuous_subtype_val.comp h.continuous).tendsto x,
        ?_⟩).eventually hV
      filter_upwards [hO.mem_nhds hxU] with y hy
      exact ⟨(h y).2, hy⟩
    · obtain ⟨a, ha, hay⟩ := hVA _ hy
      refine ⟨_, Finset.mem_image_of_mem _ (hA.mem_toFinset.2 ha),
        (congrArg (· - f (h x)) hay).trans ?_⟩
      rw [hh y]
      rfl
  have hφ : (e ≫ₕ E) =ᶠ[𝓝 x] g := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    rw [OpenPartialHomeomorph.coe_trans, hEg]
    simp only [Function.comp_apply, e.left_inv hy]
  refine ⟨e ≫ₕ E, ⟨hx, ?_⟩, hφ.self_of_nhds.trans (sub_self _), hsel.congr_of_eventuallyEq hφ⟩
  rw [hE]
  exact ⟨e.map_source hx, (congrArg (· ∈ O) (e.left_inv hx)).mpr hxU⟩

end Charts

section Links

/-- The only label of the bulk. -/
abbrev bulk : Σ i, bulkLabels.{u} 3 i := ⟨Fin.last 3, ⟨⟨⟩, rfl⟩⟩

/-- Every point of a complex without decoration lies in the bulk. -/
theorem labelAt_eq_bulk {P : StratifiedComplex (bulkLabels.{u} 3) c} (x : P.Space) :
    P.labelAt x = some bulk := by
  obtain ⟨⟨_, ⟨⟨⟩, rfl⟩⟩, h⟩ := Option.isSome_iff_exists.1 x.2.2.2.1
  exact h

/-- The link of a vertex with oriented coordinates is a piecewise linear sphere with its signs. -/
theorem exists_equivalent_underlying_link {L : Fin 4 → Type u} {K : StratifiedComplex L 0}
    (hK : ∀ x : K.Space, ∃ e : OpenPartialHomeomorph K.Space (EuclideanHalfSpace 3), x ∈ e.source)
    {x : K.Space} {v : ℕ} (hx : x.1 = Pi.single v 1)
    {e : OpenPartialHomeomorph K.Space (SignedModel (halfSpace 3))} (hxe : x ∈ e.source)
    (hi : ((e x).2 : Fin 3 → ℝ) ∈ interior (halfSpace 3)) (he : K.IsOriented id e) :
    ∃ o : ℤˣ, Equivalent (K.link v).underlying
      (joinSphere 1 bulk o (empty (bulkLabels.{u} 3) (3 + 1))) := by
  classical
  obtain ⟨φ, hxφ, hφ0, hφ⟩ := exists_piecewiseLinearChart hK
    (e := e ≫ₕ innerChange 3 ≫ₕ sheet 3 (e x).1 ≫ₕ (PiLp.continuousLinearEquiv 2 ℝ
      fun _ : Fin 3 => ℝ).toHomeomorph.toOpenPartialHomeomorph) (x := x) (by
        simp [hxe, innerChange, sheet, hi])
  obtain ⟨σ, d, hxd, hd, hdy⟩ := he.exists_chart hxe hi hxφ
  set o := σ * (-1) ^ 3 with ho
  have hσ : o * (-1) ^ 3 = σ := by rw [ho, mul_assoc, ← mul_pow]; simp
  let M := modelCone (c := 0) (k := 3) bulk o (empty (bulkLabels.{u} 3) (3 + 1)) rfl
  let m := modelChart (c := 0) (k := 3) bulk o (empty (bulkLabels.{u} 3) (3 + 1)) rfl σ
  have hm : M.IsOriented Subtype.val m := by
    have h := isOriented_modelChart (c := 0) (k := 3) (x := bulk) (o := o)
      (S := empty (bulkLabels.{u} 3) (3 + 1)) (hk := rfl) (by norm_num)
    rwa [hσ] at h
  -- the coordinates as a map to the model
  let ψ := d ≫ₕ m.symm
  have hψ (y : K.Space) : (ψ y).1.1 = conePlace (φ y) := by
    show conePlace ((d y).2 : Fin 3 → ℝ) = _
    rw [hdy]
  have hxψ : x ∈ ψ.source := by
    refine ⟨hxd, ?_⟩
    show d x ∈ m.target
    rw [hdy, hφ0]
    exact ⟨rfl, by simp [excess_zero]⟩
  have hψd {y : K.Space} (hy : y ∈ ψ.source) : m (ψ y) = d y := m.right_inv hy.2
  have hM : M.IsOriented (fun y => (ψ y).1) (ψ ≫ₕ m) := hm.trans_left fun _ _ => rfl
  have hKψ : K.IsOriented id (ψ ≫ₕ m) := by
    intro s hs hT y hy hys _
    obtain ⟨G, hG, hGy⟩ := hd hs hT y hy.1.1 hys (by simp [fullSpace])
    refine ⟨G, by rwa [← hψd hy.1] at hG, ?_⟩
    filter_upwards [hGy, ψ.open_source.mem_nhds hy.1] with w h1 h2
    rwa [← hψd h2] at h1
  let Q := K.underlying
  let h := K.underlyingSpace
  let g (y : Q.Space) : M.Space := (ψ (h.symm y)).1
  have hgh : g ∘ h = fun y => (ψ y).1 :=
    funext fun y => congrArg (fun z => (ψ z).1) (h.symm_apply_apply y)
  obtain ⟨u, hu, A, hA⟩ : PL.IsAffineSelectionAt Subtype.val (fun y => (ψ y).1.1) x := by
    rw [funext hψ]
    exact (hφ0 ▸ isAffineSelectionAt_conePlace).comp (κ := id) hφ (φ.continuousAt hxφ)
  obtain ⟨E, -⟩ := exists_iso_link_of_local (P := M) (Q := Q) (v := 2 * (3 + 1)) (w := v) (g (h x))
    (by
      show (ψ (h.symm (h x))).1.1 = _
      rw [h.symm_apply_apply, hψ, hφ0, conePlace_zero]) (h x) hx
    (U := {y | h.symm y ∈ ψ.source ∩ u}) (h.symm.continuous.continuousAt.preimage_mem_nhds (by
      rw [h.symm_apply_apply]
      exact inter_mem (ψ.open_source.mem_nhds hxψ) hu)) g rfl
    (continuous_subtype_val.comp_continuousOn (ψ.continuousOn.comp h.symm.continuous.continuousOn
      fun y hy => hy.1))
    (fun y hy w hw e => h.symm.injective (ψ.injOn hy.1 hw.1 (Subtype.ext e))) (by
      have hN : ∀ᶠ w in 𝓝 (ψ x).1, w ∈ M.indexSet (bulk : Σ i, bulkLabels.{u} 3 i).1 :=
        Eventually.of_forall fun w => ⟨bulk, labelAt_eq_bulk w, rfl⟩
      have h1 := map_nhds_subtype_coe_eq_nhds (ψ x).2 hN
      rw [← ψ.map_nhds_eq hxψ, Filter.map_map] at h1
      rw [← h.map_nhds_eq x, Filter.map_map, hgh]
      exact ((congrArg 𝓝 (congrFun hgh x)).trans h1.symm).le) A (fun y hy => hA _ hy.2)
    (fun y _ => (labelAt_eq_bulk _).trans (labelAt_eq_bulk _).symm) (by
      intro s t k hs ht p hsT htT hps hpt haff h0 h0'
      obtain rfl : k = 3 + 1 := by
        obtain ⟨⟨_, ⟨⟨⟩, rfl⟩⟩, -, h1⟩ := hsT
        exact hs.symm.trans h1
      refine IsAffineOnHull.frameDet_pos hs ht hsT htT (fun a => (hps a).subset)
        (fun a => (hpt a).subset) (fun w hw => (haff w hw).imp fun y hy => hy.2) h0 h0'
        fun w hw y hy hys hyt => ?_
      obtain ⟨y', hy', hyw, -⟩ := haff w hw
      obtain rfl : y = y' := Subtype.ext (hy.trans hyw.symm)
      have h1 := exists_hasLocalDegree_of_isOriented (P := Q) (Q := M) (f := h) (e := ψ ≫ₕ m)
        (isPart_underlying (f := id) .id) ((isOriented_underlying_iff rfl).2 hKψ) (g := g)
        (by rw [hgh]; exact hM) (z := h.symm y) ⟨hy'.1, m.symm.map_source hy'.1.2⟩
        hs ht hsT htT
      rw [h.apply_symm_apply] at h1
      exact h1 hys hyt)
  have hJ : M.link (2 * (3 + 1)) = joinSphere 1 bulk o (empty (bulkLabels.{u} 3) (3 + 1)) :=
    link_coneOver (fun hv => by
      have h1 : joinLabel (0 + 1) bulk (empty (bulkLabels.{u} 3) (3 + 1)) {2 * (3 + 1)} = none :=
        if_pos (.inr (.inl fun h => absurd (h.subset (mem_evenPart.2
          (Finset.mem_singleton_self _))) (by simp)))
      exact absurd hv (by simp [vertices, mem_faces, joinSphere, h1])) _ _
  refine ⟨o, ?_⟩
  rw [← link_underlying, ← hJ]
  exact ⟨E⟩

/-- **The links of inner vertices**: in a triangulated oriented three-manifold the link of a vertex
inside the manifold is a piecewise linear sphere with its signs. -/
theorem IsOpenPart.exists_equivalent_underlying_link {X : Type v} [TopologicalSpace X]
    {S : Stratification halfSpace 3 X} {L : Fin 4 → Type u} {l : X → Σ i, L i}
    {K : StratifiedComplex L 0} {k : K.Space ≃ₜ X} (hk : K.IsOpenPart S l k.symm) {x : K.Space}
    {v : ℕ} (hx : x.1 = Pi.single v 1) (hi : k x ∈ S.interior) :
    ∃ o : ℤˣ, Equivalent (K.link v).underlying
      (joinSphere 1 ⟨Fin.last 3, ⟨⟨⟩, rfl⟩⟩ o (empty (bulkLabels.{u} 3) (3 + 1))) := by
  obtain ⟨c, hc, hxc⟩ := S.orientation.exists_mem_source (k x)
  refine StratifiedComplex.exists_equivalent_underlying_link (fun y => ?_) hx
    (e := k.toOpenPartialHomeomorph ≫ₕ c) ⟨trivial, hxc⟩
    ((mem_interiorPoints_iff keepsInterior_degreeGroupoid hc hxc).1 hi)
    ((hk.isOriented hc).trans_left fun y _ => k.symm_apply_apply y)
  obtain ⟨Φ, hy, -⟩ := exists_halfSpaceChart S.orientation (k y)
  exact ⟨k.toOpenPartialHomeomorph ≫ₕ Φ, trivial, hy⟩

end Links

end DefectTQFT.StratifiedComplex
