/-
A bad sphere in a covering space gives a radial one for some lifted triangulation.
-/
import Canon.Bridge.Proofs.EquivariantSphere.InteriorPoints
import Canon.Bridge.Proofs.EquivariantSphere.LiftedLevel
import Canon.Bridge.Proofs.EquivariantSphere.SmoothBase
import Canon.Lemmas.Manifold3.EquivariantSphere.EquivariantFill
import Canon.Lemmas.Manifold3.EquivariantSphere.LevelStart
import Canon.Lemmas.Manifold3.EquivariantSphere.SameCollar

/-!
# The start

In a reducible simply connected covering of a compact three-manifold some lifted triangulation
carries a bad sphere which is radial over a trace: the level of the height across the collar of a
bad sphere is, after a subdivision of the triangulation below, the zero set of a function which
is affine on every lifted simplex.

## Main results

* `EquivariantSphere.exists_radialSphere_start`
-/

noncomputable section

open Set Filter Topology Function TopologicalSpace
open Geometry (SimplicialComplex)
open Canon
open scoped Manifold ContDiff

namespace EquivariantSphere

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A continuous function on a preconnected space whose values are one half more than integers is
constant. -/
theorem eq_of_forall_half_integer {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {g : Y → ℝ} (hg : Continuous g) (h : ∀ y, ∃ n : ℤ, g y = n + 1 / 2) (a b : Y) : g a = g b := by
  by_contra hne
  wlog hlt : g a < g b generalizing a b
  · exact this b a (Ne.symm hne) ((not_lt.1 hlt).lt_of_ne (Ne.symm hne))
  obtain ⟨m, hm⟩ := h a
  obtain ⟨m', hm'⟩ := h b
  have hmm : m + 1 ≤ m' := by
    have : (m : ℝ) < m' := by linarith
    exact_mod_cast this
  have hcast : (m : ℝ) + 1 ≤ m' := by exact_mod_cast hmm
  obtain ⟨y, hy⟩ := intermediate_value_univ a b hg (show (m : ℝ) + 1 ∈ Icc (g a) (g b) from
    ⟨by linarith, by linarith⟩)
  obtain ⟨k, hk⟩ := h y
  have h2 : ((2 * k + 1 : ℤ) : ℝ) = ((2 * m + 2 : ℤ) : ℝ) := by push_cast; linarith
  have := Int.cast_inj.1 h2
  omega

universe u v

/-- **The start**: in a simply connected covering with a sphere which bounds no ball, some lifted
triangulation has a bad sphere radial over a trace. -/
theorem exists_radialSphere_start {M : Type u} {X : Type v} [TopologicalSpace M] [CompactSpace M]
    [TopologicalSpace X] [SimplyConnectedSpace X] (hM : TopManifold.IsTopologicalManifold 3 M)
    {p : X → M} (hp : IsCoveringMap p) (hirr : ¬ Manifold3.IsIrreducible X) :
    ∃ (n : ℕ) (K : SimplicialComplex ℝ (Fin n → ℝ)) (φ : K.Polyhedron ≃ₜ M) (_ : K.faces.Finite)
      (V : Type v) (_ : LinearOrder V) (L : LiftedComplex K φ p V) (S τ : Set (V → ℝ)),
      IsBadSphere L.tets S ∧ IsRadialNear L.tets S τ ∧ IsTrace L.tets τ := by
  classical
  simp only [Manifold3.IsIrreducible, not_forall] at hirr
  obtain ⟨c, hc, hcb⟩ := hirr
  have := hM.t2Space
  have := hp.t2Space
  have : Nonempty M := ⟨p (c (⟨EuclideanSpace.single 0 1, by simp⟩, 0))⟩
  obtain ⟨cs, n, K, f, hcs, hK, hf, hfc, himm⟩ := Manifold3.exists_finite_smoothImmersion hM
  obtain ⟨φ, hφ⟩ := exists_polyhedronHomeomorph hK hf hfc
  obtain ⟨V₀, _, ⟨L₀⟩⟩ := exists_liftedComplex hM K hK φ hp
  obtain ⟨ψ, g, T₀, hT₀, hT₀sub, hgc, hgψ, hgout, hfar, hpiece⟩ :=
    exists_liftedLevel hp himm hφ L₀ hc
  set S := Subtype.val '' {w : range c | supNorm (ψ w : E3) ∈ Icc (1 / 2 : ℝ) (3 / 2)} with hS
  choose! γ hγ hγval using hpiece
  have := hT₀.to_subtype
  obtain ⟨K', hK', hsub, hfull, haff⟩ := exists_subdivision_affineOn hK
    (fun s : T₀ => (s : Finset V₀).image L₀.vertexMap) (fun s => γ s) fun s => hγ s s.2
  obtain ⟨φ', hφ'⟩ := exists_polyhedronHomeomorph hK' (hsub.space_eq ▸ hf : BijOn f K'.space univ)
    (hsub.space_eq ▸ hfc)
  obtain ⟨V, _, ⟨L⟩⟩ := exists_liftedComplex hM K' hK' φ' hp
  set T := L.tets
  set π := L.vertexMap
  -- the height is affine on the tetrahedra of the subdivision
  have hone : ∀ {s : Finset V} {v : V}, v ∈ s → Pi.single v (1 : ℝ) ∈ cell s := fun {s v} hv =>
    ⟨fun u hu => Pi.single_eq_of_ne (by rintro rfl; exact hu hv) _,
      fun u => by by_cases h : u = v <;> simp [h],
      by rw [Finset.sum_pi_single', if_pos hv]⟩
  let pt : V → polyhedron T := fun v =>
    ⟨Pi.single v 1, mem_iUnion₂.2 ⟨_, (L.exists_mem v).choose_spec.1,
      hone (L.exists_mem v).choose_spec.2⟩⟩
  have haffine : ∀ s ∈ T, ∀ w : polyhedron T, (w : V → ℝ) ∈ cell s →
      g (L.homeo w) = ∑ v ∈ s, (w : V → ℝ) v * g (L.homeo (pt v)) := by
    intro s hs
    obtain ⟨q, hq, hqs⟩ := L.exists_mem_faces s hs
    have hqi : s.image π = q := Finset.coe_injective (by rw [Finset.coe_image]; exact hqs)
    have hne : s.Nonempty := Finset.card_pos.1 (by rw [L.isManifoldComplex.card_eq s hs]; omega)
    have hmem : ∀ w ∈ cell s, w ∈ polyhedron T := fun w hw => mem_iUnion₂.2 ⟨s, hs, hw⟩
    have : PreconnectedSpace (cell s) := isPreconnected_iff_preconnectedSpace.1
      (convex_cell s).isPreconnected
    let c₀ : cell s := ⟨centre s, centre_mem_cell hne⟩
    let A : cell s → X := fun w => L.homeo ⟨w, hmem w w.2⟩
    have hA : Continuous A := L.homeo.continuous.comp (continuous_subtype_val.subtype_mk _)
    let y : cell s → Fin n → ℝ := fun w => ∑ v ∈ s, (w : V → ℝ) v • π v
    have hy : Continuous y := continuous_finsetSum s fun v _ =>
      ((continuous_apply v).comp continuous_subtype_val).smul continuous_const
    have hpA : ∀ w, y w ∈ K.space ∧ p (A w) = f (y w) := fun w => by
      obtain ⟨hm, h⟩ := L.map_homeo s hs ⟨w, hmem w w.2⟩ w.2
      exact ⟨hsub.space_eq.le hm, h.trans (hφ' _)⟩
    -- the old tetrahedron under it
    obtain ⟨w₀, hw₀⟩ := L₀.homeo.surjective (A c₀)
    obtain ⟨s₀, hs₀, hws₀⟩ := mem_iUnion₂.1 w₀.2
    obtain ⟨q₀, hq₀, hqs₀⟩ := L₀.exists_mem_faces s₀ hs₀
    have hqi₀ : s₀.image L₀.vertexMap = q₀ :=
      Finset.coe_injective (by rw [Finset.coe_image]; exact hqs₀)
    obtain ⟨hm₀, hp₀⟩ := L₀.map_homeo s₀ hs₀ w₀ hws₀
    rw [hw₀] at hp₀
    have hy₀ : y c₀ = ∑ v ∈ s₀, w₀.1 v • L₀.vertexMap v :=
      hf.injOn (hpA c₀).1 hm₀ ((hpA c₀).2.symm.trans (hp₀.trans (hφ _)))
    have hqq : convexHull ℝ (q : Set (Fin n → ℝ)) ⊆ convexHull ℝ (q₀ : Set (Fin n → ℝ)) := by
      refine hfull q hq q₀ hq₀ ⟨y c₀, ⟨fun z => (s.card : ℝ)⁻¹, fun z hz => ?_, ?_, ?_⟩, ?_⟩
      · exact inv_pos.2 (by exact_mod_cast hne.card_pos)
      · rw [← hqi, Finset.sum_const, Finset.card_image_of_injOn (L.injOn_vertexMap s hs),
          nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast hne.card_pos.ne')]
      · rw [← hqi, Finset.sum_image (L.injOn_vertexMap s hs)]
        exact Finset.sum_congr rfl fun v hv => by
          rw [show (c₀ : V → ℝ) v = (s.card : ℝ)⁻¹ from centre_of_mem hv]
      · rw [hy₀, ← hqi₀]
        exact mem_hull_image hws₀
    -- the lift through the old tetrahedron
    obtain ⟨Bs, hBs⟩ := exists_affineMap_eq (hqi₀ ▸ K.indep hq₀ : AffineIndependent ℝ
      ((↑) : s₀.image L₀.vertexMap → Fin n → ℝ)) (fun z (v : s₀) =>
        if L₀.vertexMap v = z then (1 : ℝ) else 0)
    have hBu : ∀ u ∈ cell s₀, ∀ v : s₀,
        Bs (∑ a ∈ s₀, u a • L₀.vertexMap a) v = u v := fun u hu v => by
      rw [affineMap_sum Bs s₀ u hu.2.2 L₀.vertexMap, Finset.sum_apply,
        Finset.sum_eq_single_of_mem (v : V₀) v.2 fun a ha hne => ?_]
      · rw [Pi.smul_apply, hBs _ (Finset.mem_image_of_mem _ v.2)]
        simp
      · rw [Pi.smul_apply, hBs _ (Finset.mem_image_of_mem _ ha)]
        simp [show L₀.vertexMap v ≠ L₀.vertexMap a from
          fun h => hne (L₀.injOn_vertexMap s₀ hs₀ v.2 ha h).symm]
    let B : cell s → V₀ → ℝ := fun w a => if h : a ∈ s₀ then Bs (y w) ⟨a, h⟩ else 0
    have hB : ∀ w, B w ∈ cell s₀ ∧ ∑ a ∈ s₀, B w a • L₀.vertexMap a = y w := fun w => by
      obtain ⟨u, hu, huy⟩ := exists_weights_of_mem_hull (L₀.injOn_vertexMap s₀ hs₀)
        (hqi₀ ▸ hqq (hqi ▸ mem_hull_image w.2) : y w ∈ _)
      have : B w = u := funext fun a => by
        by_cases h : a ∈ s₀
        · simp only [B, dif_pos h, ← huy]
          exact hBu u hu ⟨a, h⟩
        · simp only [B, dif_neg h, hu.1 a h]
      exact this ▸ ⟨hu, huy⟩
    let A₀ : cell s → X := fun w => L₀.homeo ⟨B w, mem_iUnion₂.2 ⟨s₀, hs₀, (hB w).1⟩⟩
    have hA₀ : Continuous A₀ := by
      refine L₀.homeo.continuous.comp (Continuous.subtype_mk (continuous_pi fun a => ?_) _)
      by_cases h : a ∈ s₀
      · simp only [B, dif_pos h]
        exact (continuous_apply _).comp (Bs.continuous.comp hy)
      · simp only [B, dif_neg h]
        exact continuous_const
    have hpA₀ : p ∘ A₀ = p ∘ A := funext fun w => by
      obtain ⟨_, h⟩ := L₀.map_homeo s₀ hs₀ ⟨B w, mem_iUnion₂.2 ⟨s₀, hs₀, (hB w).1⟩⟩ (hB w).1
      exact h.trans ((hφ _).trans ((congrArg f (hB w).2).trans (hpA w).2.symm))
    have hAA : A₀ = A := hp.eq_of_comp_eq hA₀ hA hpA₀ c₀ <| by
      have : B c₀ = w₀.1 := funext fun a => by
        by_cases h : a ∈ s₀
        · simp only [B, dif_pos h, hy₀]
          exact hBu _ hws₀ ⟨a, h⟩
        · simp only [B, dif_neg h]
          exact (hws₀.1 a h).symm
      exact (congrArg L₀.homeo (Subtype.ext this)).trans hw₀
    -- an affine function below
    obtain ⟨G, hG⟩ : ∃ G : (Fin n → ℝ) →ᴬ[ℝ] ℝ, ∀ w, g (A w) = G (y w) := by
      by_cases hs₀T : s₀ ∈ T₀
      · obtain ⟨G, hG⟩ := haff ⟨s₀, hs₀T⟩ q hq (hqi₀.symm ▸ hqq)
        refine ⟨G, fun w => ?_⟩
        rw [← hG (hqi ▸ mem_hull_image w.2 : y w ∈ _), ← hAA]
        exact ((hγval s₀ hs₀T ⟨B w, mem_iUnion₂.2 ⟨s₀, hs₀, (hB w).1⟩⟩ (hB w).1).symm.trans
          (congrArg (γ s₀) (hB w).2))
      · refine ⟨ContinuousAffineMap.const ℝ (Fin n → ℝ) (g (A c₀)), fun w =>
          eq_of_forall_half_integer (hgc.comp hA) (fun w => hgout _ ?_) w c₀⟩
        rw [← hAA]
        exact hfar s₀ hs₀ hs₀T ⟨B w, _⟩ (hB w).1
    intro w hw
    refine (hG ⟨w, hw⟩).trans ((affineMap_sum G s _ hw.2.2 π).trans
      (Finset.sum_congr rfl fun v hv => ?_))
    rw [smul_eq_mul]
    congr 1
    have h := hG ⟨Pi.single v 1, hone hv⟩
    have hyv : y ⟨Pi.single v 1, hone hv⟩ = π v := by
      simp only [y]
      rw [Finset.sum_eq_single_of_mem v hv fun u _ hu => by rw [Pi.single_eq_of_ne hu, zero_smul],
        Pi.single_eq_same, one_smul]
    rw [hyv] at h
    exact h.symm
  -- a level which avoids the vertices
  have hSc : IsCompact S := isCompact_shell ψ (by norm_num)
  have hfin : {v | L.homeo (pt v) ∈ S}.Finite := by
    have h := (locallyFinite_cell L.isManifoldComplex.finite_star).finite_nonempty_inter_compact
      (hSc.image L.homeo.symm.continuous)
    refine (h.biUnion fun t _ => (t : Finset V).finite_toSet).subset fun v hv => ?_
    obtain ⟨hs, hvs⟩ := (L.exists_mem v).choose_spec
    exact mem_iUnion₂.2 ⟨⟨_, hs⟩,
      ⟨pt v, hone hvs, L.homeo (pt v), hv, L.homeo.symm_apply_apply _⟩, hvs⟩
  obtain ⟨ε, ⟨hε0, hε1⟩, hεn⟩ := ((Ioo_infinite (show (0 : ℝ) < 1 / 4 by norm_num)).sdiff
    (hfin.image fun v => g (L.homeo (pt v)))).nonempty
  have hhalf : ∀ x, x ∉ S → g x ≠ ε := fun x hx he => by
    obtain ⟨m, hm⟩ := hgout x hx
    have h1 : ((-1 : ℤ) : ℝ) < m := by push_cast; linarith
    have h2 : (m : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 h1
    have := Int.cast_lt.1 h2
    omega
  let a : V → ℝ := fun v => g (L.homeo (pt v)) - ε
  have ha : ∀ v, a v ≠ 0 := fun v he => by
    have he' : g (L.homeo (pt v)) = ε := sub_eq_zero.1 he
    by_cases hv : L.homeo (pt v) ∈ S
    · exact hεn ⟨v, hv, he'⟩
    · exact hhalf _ hv he'
  have hheight : ∀ w : polyhedron T, height a w = g (L.homeo w) - ε := fun w => by
    obtain ⟨s, hs, hw⟩ := mem_iUnion₂.1 w.2
    rw [height_eq_sum hw, haffine s hs w hw]
    simp only [a, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.2.2, one_mul]
  -- the level is a slice of a collar of the same region
  obtain ⟨d, hd⟩ := exists_bicollar_level ψ (show (0 : ℝ) < 1 + ε by linarith)
  let c₂ : Metric.sphere (0 : E3) 1 × ℝ → X := fun z => d z
  have hc₂ : IsOpenEmbedding c₂ :=
    hc.isOpen_range.isOpenEmbedding_subtypeVal.comp d.isOpenEmbedding
  have hr : range c₂ = range c := by
    rw [show c₂ = Subtype.val ∘ d from rfl, range_comp, d.surjective.range_eq, image_univ,
      Subtype.range_coe]
  have hcut : ∀ z : range c, cutHeight (ψ z) = ε ↔ supNorm (ψ z : E3) = 1 + ε := fun z => by
    constructor
    · intro h
      rw [cutHeight] at h
      rcases max_choice (-(1 / 2) : ℝ) (min (1 / 2) (supNorm (ψ z : E3) - 1)) with h' | h' <;>
        rw [h'] at h
      · linarith
      rcases min_choice (1 / 2 : ℝ) (supNorm (ψ z : E3) - 1) with h'' | h'' <;> rw [h''] at h <;>
        linarith
    · intro h
      rw [cutHeight, h, add_sub_cancel_left, min_eq_right (by linarith),
        max_eq_right (by linarith)]
  have hlevel : levelSet T a =
      Subtype.val '' range fun u => L.homeo.symm (c₂ (u, 0)) := by
    ext q
    constructor
    · rintro ⟨hq, h0⟩
      rw [show height a q = height a (⟨q, hq⟩ : polyhedron T).1 from rfl, hheight, sub_eq_zero] at h0
      obtain ⟨z, -, hz⟩ : L.homeo ⟨q, hq⟩ ∈ S := by_contra fun h => hhalf _ h h0
      rw [← hz, hgψ, hcut] at h0
      obtain ⟨u, hu⟩ := hd.superset h0
      exact ⟨⟨q, hq⟩, ⟨u, L.homeo.symm_apply_eq.2 ((congrArg Subtype.val hu).trans hz)⟩, rfl⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      refine ⟨(L.homeo.symm (c₂ (u, 0))).2, ?_⟩
      rw [hheight, L.homeo.apply_symm_apply, sub_eq_zero, hgψ, hcut]
      exact hd.subset ⟨u, rfl⟩
  have : CompactSpace (Metric.sphere (0 : E3) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have hcompact : IsCompact (levelSet T a) := by
    rw [hlevel]
    exact (isCompact_range (L.homeo.symm.continuous.comp
      (hc₂.continuous.comp (continuous_id.prodMk continuous_const)))).image continuous_subtype_val
  have hint : levelSet T a ⊆ interiorPart T := by
    rw [hlevel]
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    let W : Opens X := ⟨range c, hc.isOpen_range⟩
    let P : Opens E3 := ⟨{0}ᶜ, isOpen_compl_singleton⟩
    have hW : Nonempty W := ⟨d (u, 0)⟩
    have hP : Nonempty P := ⟨ψ (d (u, 0))⟩
    let e : OpenPartialHomeomorph X E3 := (W.openPartialHomeomorphSubtypeCoe hW).symm.trans
      ((ψ : W ≃ₜ P).toOpenPartialHomeomorph.trans (P.openPartialHomeomorphSubtypeCoe hP))
    refine mem_interiorPart_of_mem_source L.isManifoldComplex.card_eq
      (e := L.homeo.toOpenPartialHomeomorph.trans e) ⟨mem_univ _, ?_⟩
    show L.homeo (L.homeo.symm (c₂ (u, 0))) ∈ e.source
    rw [L.homeo.apply_symm_apply]
    refine ⟨?_, mem_univ _, mem_univ _⟩
    show c₂ (u, 0) ∈ (W.openPartialHomeomorphSubtypeCoe hW).target
    rw [Opens.openPartialHomeomorphSubtypeCoe_target]
    exact (d (u, 0)).2
  have hbad : IsBadSphere T (levelSet T a) := by
    refine ⟨L.homeo.symm ∘ c₂, L.homeo.symm.isOpenEmbedding.comp hc₂, hlevel.symm, fun h =>
      hcb (Manifold3.boundsBall_of_range_eq hc hc₂ hr ?_)⟩
    refine (Manifold3.Transport.boundsBall_image_iff L.homeo.symm).1 ?_
    rwa [← range_comp]
  obtain ⟨S', τ, h⟩ :=
    exists_isRadialNear_of_levelSet L.isManifoldComplex ha hcompact hint hbad
  exact ⟨n, K', φ', hK', V, inferInstance, L, S', τ, h⟩

end EquivariantSphere
