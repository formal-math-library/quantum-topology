/-
The frontier and finiteness conditions for the strata of triangulated manifolds.
-/
import Canon.Geometry.Manifold.Stratified.Oriented
import Canon.Lemmas.DefectTQFT.Bord.Contract
import Canon.Lemmas.DefectTQFT.Bord.StrataAdjacency
import Canon.Lemmas.DefectTQFT.Bord.Suspension
import Canon.Lemmas.DefectTQFT.Bord.TopIso
import Canon.Lemmas.DefectTQFT.Gray.Engine.Drawn
import Canon.Lemmas.OrientedStratified.Interior
import Canon.Lemmas.FieldTheoryResults.RTDefect.RealisedSpace

/-!
# The frontier condition for triangulated manifolds

Let a complex that is modelled on defect data triangulate a manifold, the simplices of one index
forming the strata of one dimension.  Then a stratum that meets the closure of another one lies in
that closure, and there are finitely many strata.  For a bordism this holds on the interior and on
the boundary, and each stratum reaches the interior.

## Main results

* `DefectTQFT.StratifiedComplex.isFrontierFinite_univ`: closed manifolds.
* `DefectTQFT.StratifiedComplex.isFrontierFinite_interior`,
  `DefectTQFT.StratifiedComplex.isFrontierFinite_compl_interior`: the interior and the boundary of a
  bordism.
* `DefectTQFT.StratifiedComplex.inter_interior_nonempty`: each stratum reaches the interior.
-/

open Set Topology FieldTheoryResults.RTDefect

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c} {v : ℕ}

/-- Near a point inside a ray from a vertex the complex is the product of the link with an
interval, so adjacency in the link gives adjacency in the complex. -/
theorem isAdjacentAt_ray {z : (P.link v).Space} (h : IsAdjacentAt (P.link v).indexAt univ z)
    {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {x : P.Space} (hx : x.1 = ray v r z.1) :
    IsAdjacentAt P.indexAt univ x := by
  let ρ : Ioo (0 : ℝ) 1 × (P.link v).Space → P.Space := fun p =>
    ⟨ray v p.1 p.2.1, ray_mem_points p.2 p.1.2.1.le p.1.2.2.le⟩
  have hρ : Continuous ρ := by
    refine Continuous.subtype_mk ?_ _
    unfold ray
    fun_prop
  obtain ⟨p, hp⟩ : ∃ p : Ioo (0 : ℝ) 1, (p : ℝ) = r := ⟨⟨r, h0, h1⟩, rfl⟩
  have hpx : ρ (p, z) = x := Subtype.ext <| by
    rw [hx, ← hp]
  have : LocallyConnectedSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.locallyConnectedSpace
  rw [← hpx]
  refine IsAdjacentAt.map hρ (W := univ) ?_ ?_
  · convert h.prod p using 1
    exact funext fun p => congrArg (Option.map Sigma.fst)
      (labelAt_ray p.2 p.1.2.1 p.1.2.2 (ρ p) rfl)
  rw [nhdsWithin_univ, nhdsWithin_univ]
  refine le_antisymm hρ.continuousAt fun A hA => ?_
  rw [Filter.mem_map, nhds_prod_eq] at hA
  obtain ⟨I, hI, O, hO, hIO⟩ := Filter.mem_prod_iff.1 hA
  obtain ⟨I', hI', hII⟩ := (mem_nhds_subtype _ _ _).1 hI
  obtain ⟨O', hO', hOO⟩ := (mem_nhds_subtype _ _ _).1 hO
  rw [hp] at hI'
  -- the height and the direction of a point near the ray
  let ζ : P.Space → ℕ → ℝ := fun y => (1 - y.1 v)⁻¹ • (y.1 - y.1 v • Pi.single v 1)
  have hζ : ∀ (y : P.Space) (s : ℝ) (w : (P.link v).Space), 0 < s → y.1 = ray v s w.1 →
      1 - y.1 v = s ∧ ζ y = w.1 := fun y s w hs hy => by
    have h2 : y.1 v = 1 - s := by rw [hy, ray_self (apply_eq_zero_of_link w)]
    refine ⟨by rw [h2]; ring, ?_⟩
    show (1 - y.1 v)⁻¹ • (y.1 - y.1 v • Pi.single v 1) = w.1
    rw [h2, hy, ray, add_sub_cancel_left, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hs.ne',
      one_smul]
  obtain ⟨hv, hz⟩ := hζ x r z h0 hx
  have hval : Continuous fun y : P.Space => y.1 v :=
    (continuous_apply v).comp continuous_subtype_val
  have hc : Filter.Tendsto (fun y : P.Space => 1 - y.1 v) (𝓝 x) (𝓝 r) :=
    hv ▸ (continuous_const.sub hval).continuousAt
  have hζc : Filter.Tendsto ζ (𝓝 x) (𝓝 z.1) := by
    rw [← hz]
    refine Filter.Tendsto.smul (hv ▸ hc.inv₀ h0.ne') ?_
    exact (continuous_subtype_val.sub (hval.smul continuous_const)).continuousAt
  rw [hpx]
  filter_upwards [hζc hO', hc hI', hc (Ioo_mem_nhds h0 h1)] with y hyO hyI hy
  obtain ⟨w, s, hs0, hs1, -, hys⟩ := exists_eq_ray y (by linarith [hy.2]) fun h => by
    have := hy.1
    simp [h] at this
  obtain ⟨hys1, hys2⟩ := hζ y s w hs0 hys
  have hyA : ρ (⟨s, hs0, hs1⟩, w) ∈ A :=
    hIO ⟨hII (show s ∈ I' from hys1 ▸ hyI), hOO (show w.1 ∈ O' from hys2 ▸ hyO)⟩
  rwa [show ρ (⟨s, hs0, hs1⟩, w) = y from Subtype.ext hys.symm] at hyA

section End

variable {D : DefectData.{u} n} {M : StratifiedComplex D.Label (c + 1)}
  {P : StratifiedComplex D.Label c} {m : ℕ → ℕ} {a : ℕ} {κ : ℤˣ}

/-- The end cone of a modelled vertex is modelled at its apex. -/
theorem isModelledAt_endCone (ha : IsModelledAt D.adjacency M a) (κ : ℤˣ) :
    IsModelledAt D.adjacency (M.endCone a κ) 0 := by
  have h1 : IsModelledAt D.adjacency (M.endCone a 1) 0 := by
    have hlab : (M.endCone a 1).label {0} = M.label {a} := by
      simp [endCone]
    refine ha.of_equivalent hlab (fun hT => ?_) ?_
    · obtain ⟨x, hx, hxc⟩ := hT
      refine (if_pos ⟨x, hlab.trans hx, hxc⟩).trans ?_
      simp [shuffleSign]
    · rw [link_endCone]
      obtain ⟨e, -⟩ := exists_iso_map (M.link a) (f := (· + 1)) fun p _ q _ h => by simpa using h
      exact ⟨e.symm⟩
  rcases Int.units_eq_one_or κ with rfl | rfl
  · exact h1
  · rw [endCone_neg_one]
    exact h1.reverse c.succ_pos

/-- The directions from an end vertex into the end are those at the base of the end cone. -/
theorem apex_eq_zero_iff (hm : Set.InjOn m M.vertices) (e : Iso (P.link (m a)) (M.endCone a κ))
    (he : e.Fixes (M.link a).faces m (· + 1)) (z : (P.link (m a)).Space) :
    (e.toHomeomorph z).1 0 = 0 ↔
      ∃ t ∈ (M.link a).faces, (P.link (m a)).support z.1 = t.image m := by
  constructor
  · intro h0
    set u := (M.endCone a κ).support (e.toHomeomorph z).1 with hu
    obtain ⟨hune, hut⟩ := mem_faces_endCone.1 (e.toHomeomorph z).2.2.2.1
    have h0u : 0 ∉ u := fun h => (ne_zero_iff_mem_support _ 0).2 h h0
    have hut' : u = ((u.erase 0).image (· - 1)).image (· + 1) := by
      conv_lhs => rw [← Finset.erase_eq_of_notMem h0u, erase_zero_eq_image]
    set t := (u.erase 0).image (· - 1)
    have htne : (t.image (· + 1)).Nonempty := by
      rw [← hut']
      exact hune
    have ht : t ∈ (M.link a).faces :=
      mem_faces_link.2 ⟨hut.1, Finset.image_nonempty.1 htne, hut.2⟩
    have hinj : Set.InjOn (· + 1) (t : Set ℕ) := fun p _ q _ h => by simpa using h
    obtain ⟨h1, h2⟩ := eq_markPoint_of_support (e.toHomeomorph z) (f := (· + 1)) (t := t)
      (hut' ▸ (e.toHomeomorph z).2.2.2.1) hut'.subset hinj
    obtain ⟨z', hz', hez'⟩ := he t ht _ (fun v => (e.toHomeomorph z).2.1 (v + 1)) h2
    obtain rfl : z' = z := e.toHomeomorph.injective (Subtype.ext (hez'.trans h1.symm))
    refine ⟨t, ht, Finset.ext fun p => ?_⟩
    rw [← ne_zero_iff_mem_support, hz', markPoint, Finset.mem_image]
    constructor
    · intro hne
      obtain ⟨v, hv, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      exact ⟨v, (Finset.mem_filter.1 hv).1, (Finset.mem_filter.1 hv).2⟩
    · rintro ⟨v, hv, rfl⟩
      have hpos : ∀ w ∈ t, 0 < (e.toHomeomorph z').1 (w + 1) := fun w hw => by
        refine ((e.toHomeomorph z').2.1 _).lt_of_ne' ((ne_zero_iff_mem_support _ _).2 ?_)
        rw [← hu, hut']
        exact Finset.mem_image_of_mem (· + 1) hw
      have hne : (t.filter (m · = m v)).Nonempty := ⟨v, Finset.mem_filter.2 ⟨hv, rfl⟩⟩
      exact (Finset.sum_pos (fun w hw => hpos w (Finset.mem_filter.1 hw).1) hne).ne'
  · rintro ⟨t, ht, hz⟩
    have hinj : Set.InjOn m t := hm.mono fun v hv =>
      vertices_link_subset (mem_vertices_of_mem ht hv)
    obtain ⟨h1, h2⟩ := eq_markPoint_of_support z (hz ▸ z.2.2.2.1) hz.subset hinj
    obtain ⟨z', hz', hez'⟩ := he t ht _ (fun v => z.2.1 (m v)) h2
    obtain rfl : z' = z := Subtype.ext (hz'.trans h1.symm)
    rw [hez', markPoint, Finset.sum_eq_zero]
    intro v hv
    exact absurd (Finset.mem_filter.1 hv).2 (Nat.succ_ne_zero v)

/-- The points of a ray from an end vertex lie in the end if the direction does. -/
theorem support_ray_mem_image_iff (hm : Set.InjOn m M.vertices) (ha : a ∈ M.vertices)
    (e : Iso (P.link (m a)) (M.endCone a κ)) (he : e.Fixes (M.link a).faces m (· + 1))
    (z : (P.link (m a)).Space) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    P.support (ray (m a) r z.1) ∈ Finset.image m '' M.faces ↔ (e.toHomeomorph z).1 0 = 0 := by
  rw [apex_eq_zero_iff hm e he, support_ray z h0 h1]
  obtain ⟨hz, hzne, -⟩ := mem_faces_link.1 z.2.2.2.1
  constructor
  · rintro ⟨t, ht, hts⟩
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 (hts ▸ Finset.mem_insert_self (m a) _)
    obtain rfl := hm (mem_vertices_of_mem ht hb) ha hba
    have h2 : (P.link (m b)).support z.1 = (t.erase b).image m := by
      ext p
      constructor
      · intro hp
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (hts ▸ Finset.mem_insert_of_mem hp)
        exact Finset.mem_image_of_mem m (Finset.mem_erase.2 ⟨fun h => hz (h ▸ hp), hv⟩)
      · intro hp
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
        obtain ⟨hvb, hvt⟩ := Finset.mem_erase.1 hv
        refine (Finset.mem_insert.1 (hts ▸ Finset.mem_image_of_mem m hvt)).resolve_left fun h =>
          hvb (hm (mem_vertices_of_mem ht hvt) ha h)
    refine ⟨t.erase b, mem_faces_link.2 ⟨Finset.notMem_erase b t,
      Finset.image_nonempty.1 (h2 ▸ hzne), ?_⟩, h2⟩
    rwa [Finset.insert_erase hb]
  · rintro ⟨t, ht, hts⟩
    exact ⟨insert a t, (mem_faces_link.1 ht).2.2, by rw [hts, Finset.image_insert]⟩

/-- In the star of an end vertex, but off the end, all strata near a point reach the stratum of the
point. -/
theorem isAdjacentAt_end (hm : Set.InjOn m M.vertices) (ha : a ∈ M.vertices)
    (haM : IsModelledAt D.adjacency M a) (h : EquivalentRel (M.link a).faces (P.link (m a), m)
      (M.endCone a κ, (· + 1))) {x : P.Space} (hx : 0 < x.1 (m a))
    (hxM : P.support x.1 ∉ Finset.image m '' M.faces) : IsAdjacentAt P.indexAt univ x := by
  obtain ⟨e, he⟩ := h
  have hx0 : x.1 ≠ Pi.single (m a) 1 := fun h0 => hxM ⟨{a}, ha, by
    rw [support_eq_singleton h0, Finset.image_singleton]⟩
  obtain ⟨z, r, h0, h1, -, hxz⟩ := exists_eq_ray x hx hx0
  rw [hxz, support_ray_mem_image_iff hm ha e he z h0 h1] at hxM
  have h2 := isAdjacentAt_of_isModelledAt (isModelledAt_endCone haM κ)
    (((e.toHomeomorph z).2.1 0).lt_of_ne' hxM)
  refine isAdjacentAt_ray ?_ h0 h1 hxz
  rw [← e.toHomeomorph.symm_apply_apply z]
  refine IsAdjacentAt.map e.toHomeomorph.symm.continuous (W := univ) ?_ ?_
  · convert h2 using 1
    refine funext fun k => congrArg (Option.map Sigma.fst) ?_
    rw [← e.labelAt_eq, e.toHomeomorph.apply_symm_apply]
  · rw [nhdsWithin_univ, nhdsWithin_univ, e.toHomeomorph.symm.map_nhds_eq]

/-- A point in the star of an end vertex is joined within its stratum to points off the end. -/
theorem exists_isPreconnected_end (hm : Set.InjOn m M.vertices) (ha : a ∈ M.vertices)
    (hlab : P.label {m a} = M.label {a})
    (h : EquivalentRel (M.link a).faces (P.link (m a), m) (M.endCone a κ, (· + 1))) {x : P.Space}
    (hx : 0 < x.1 (m a)) : ∃ K : Set P.Space, IsPreconnected K ∧ x ∈ K ∧
      (∀ k ∈ K, P.labelAt k = P.labelAt x) ∧
      ∃ k ∈ K, 0 < k.1 (m a) ∧ P.support k.1 ∉ Finset.image m '' M.faces := by
  obtain ⟨e, he⟩ := h
  by_cases hxM : P.support x.1 ∉ Finset.image m '' M.faces
  · exact ⟨{x}, isPreconnected_singleton, rfl, fun k hk => hk ▸ rfl, x, rfl, hx, hxM⟩
  have hC := isConeAt_endCone M ha κ
  let A : (M.endCone a κ).Space := ⟨Pi.single 0 1, single_mem_points hC.apex⟩
  have hA : (M.endCone a κ).support A.1 = {0} := support_eq_singleton rfl
  by_cases hx0 : x.1 = Pi.single (m a) 1
  · let b : P.Space := ⟨ray (m a) (1 / 2) (e.toHomeomorph.symm A).1,
      ray_mem_points _ (by norm_num) (by norm_num)⟩
    have hb : 0 < b.1 (m a) := by
      show 0 < ray (m a) (1 / 2) (e.toHomeomorph.symm A).1 (m a)
      rw [ray_self (apply_eq_zero_of_link _)]
      norm_num
    obtain ⟨K, hK, hbK, hxK, hlK, -⟩ := exists_isPreconnected_vertex hx0 hb
    have hbx : P.labelAt b = P.labelAt x := by
      rw [labelAt_ray _ (by norm_num) (by norm_num) b rfl, ← e.labelAt_eq,
        e.toHomeomorph.apply_symm_apply, labelAt, hA, labelAt, support_eq_singleton hx0, hlab]
      simp [endCone]
    refine ⟨insert x K, hK.subset_closure (subset_insert _ _) (insert_subset hxK subset_closure),
      mem_insert _ _, ?_, b, mem_insert_of_mem _ hbK, hb, ?_⟩
    · rintro k (rfl | hk)
      exacts [rfl, (hlK k hk).trans hbx]
    · rw [support_ray_mem_image_iff hm ha e he _ (by norm_num) (by norm_num),
        e.toHomeomorph.apply_symm_apply]
      simp [A]
  · obtain ⟨z, r, h0, h1, -, hxz⟩ := exists_eq_ray x hx hx0
    have hz := (e.toHomeomorph z).2.2.2.1
    obtain ⟨γ, hγ⟩ := exists_segment (hC.insert_mem _ hz) (Finset.subset_insert 0 _)
      (hA.subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_insert_self 0 _)))
    rw [not_not, hxz, support_ray_mem_image_iff hm ha e he z h0 h1] at hxM
    let ρ : unitInterval → P.Space := fun t =>
      ⟨ray (m a) r (e.toHomeomorph.symm (γ t)).1, ray_mem_points _ h0.le h1.le⟩
    have hρ : Continuous ρ := by
      refine Continuous.subtype_mk ?_ _
      unfold ray
      fun_prop
    have hlρ : ∀ t, P.labelAt (ρ t) = (M.endCone a κ).labelAt (γ t) := fun t => by
      rw [labelAt_ray _ h0 h1 (ρ t) rfl, ← e.labelAt_eq, e.toHomeomorph.apply_symm_apply]
    have hρ0 : ρ 0 = x := Subtype.ext <| by
      have : γ 0 = e.toHomeomorph z := Subtype.ext (by simp [hγ])
      show ray (m a) r (e.toHomeomorph.symm (γ 0)).1 = x.1
      rw [this, e.toHomeomorph.symm_apply_apply, hxz]
    have hl : ∀ t : unitInterval, 0 < t → t < 1 → P.labelAt (ρ t) = P.labelAt x :=
      fun t ht0 ht1 => by
        rw [hlρ, labelAt, support_segment ht0 ht1 (hγ t), hA, Finset.union_comm,
          ← Finset.insert_eq, hC.label_insert _ hz fun h => (ne_zero_iff_mem_support _ 0).2
            (h ▸ Finset.mem_singleton_self 0) hxM, ← hρ0, hlρ, labelAt]
        simp [hγ]
    let t₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    have ht₀ : (0 : unitInterval) < t₀ ∧ t₀ < 1 :=
      ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
    refine ⟨ρ '' Ico 0 1, isPreconnected_Ico.image ρ hρ.continuousOn,
      ⟨0, left_mem_Ico.2 (ht₀.1.trans ht₀.2), hρ0⟩, ?_, ρ t₀,
      mem_image_of_mem ρ ⟨ht₀.1.le, ht₀.2⟩, ?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      rcases ht.1.eq_or_lt with rfl | h
      exacts [congrArg _ hρ0, hl t h ht.2]
    · show 0 < ray (m a) r _ (m a)
      rw [ray_self (apply_eq_zero_of_link _)]
      linarith
    · rw [support_ray_mem_image_iff hm ha e he _ h0 h1, e.toHomeomorph.apply_symm_apply, hγ]
      simp [A, hxM, t₀]

end End

section Stratification

open OrientedStratified

variable {X : Type*} [TopologicalSpace X] {C : ∀ j, Set (Fin j → ℝ)} {d : ℕ}
  {S : Stratification C d X} {h : P.Space ≃ₜ X}

/-- If each point lies in the stratum of its index, the strata are the sets of the points with a
given index. -/
theorem mem_stratum_iff
    (hS : ∀ {x y}, P.labelAt x = some y → ∃ j, j + c = (y.1 : ℕ) ∧ h x ∈ S.stratum j)
    {x : P.Space} {k : ℕ} :
    h x ∈ S.stratum k ↔ ∃ i : Fin (n + 1), P.indexAt x = some i ∧ k + c = i := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (mem_faces.1 x.2.2.2.1)
  obtain ⟨j, hj, hx⟩ := hS hy
  have hi : P.indexAt x = some y.1 := congrArg (Option.map Sigma.fst) hy
  constructor
  · intro hk
    obtain rfl : j = k := le_antisymm (not_lt.1 fun hlt => hx.2 k hlt hk.1)
      (not_lt.1 fun hlt => hk.2 j hlt hx.1)
    exact ⟨y.1, hi, hj⟩
  · rintro ⟨i, hi', hk⟩
    obtain rfl : y.1 = i := Option.some_inj.1 (hi.symm.trans hi')
    obtain rfl : j = k := by omega
    exact hx

/-- The frontier and finiteness conditions for a stratification triangulated by a complex in which
the strata reach each other. -/
theorem isFrontierFinite_of_isAdjacentAt
    (hS : ∀ {x y}, P.labelAt x = some y → ∃ j, j + c = (y.1 : ℕ) ∧ h x ∈ S.stratum j) {U : Set X}
    (hU : ∀ x y : P.Space, P.support x.1 = P.support y.1 → h x ∈ U → h y ∈ U)
    (hadj : ∀ x, h x ∈ U → IsAdjacentAt P.indexAt (h ⁻¹' U) x) : S.IsFrontierFinite U := by
  let f : X → Option (Fin (n + 1)) := P.indexAt ∘ h.symm
  have hidx : ∀ q k, q ∈ S.stratum k ↔ ∃ i : Fin (n + 1), f q = some i ∧ k + c = i := fun q k => by
    rw [← h.apply_symm_apply q, mem_stratum_iff hS, h.apply_symm_apply]
    rfl
  have hf : ∀ {j p}, p ∈ S.stratum j → S.stratum j = f ⁻¹' {f p} := fun {j p} hp => by
    obtain ⟨i, hi, hji⟩ := (hidx p j).1 hp
    ext q
    rw [hidx, mem_preimage, hi, mem_singleton_iff]
    refine ⟨fun ⟨k, hk, hjk⟩ => hk.trans (congrArg some (Fin.ext (hjk.symm.trans hji))), fun hq =>
      ⟨i, hq, hji⟩⟩
  have hstrata : S.strataIn U = {T | ∃ p ∈ U, T = connectedComponentIn (f ⁻¹' {f p} ∩ U) p} := by
    ext T
    constructor
    · rintro ⟨j, p, ⟨hp, hpU⟩, rfl⟩
      exact ⟨p, hpU, by rw [← hf hp]⟩
    · rintro ⟨p, hpU, rfl⟩
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (mem_faces.1 (h.symm p).2.2.2.1)
      obtain ⟨j, -, hj⟩ := hS hy
      rw [h.apply_symm_apply] at hj
      exact ⟨j, p, ⟨hj, hpU⟩, by rw [hf hj]⟩
  have hadj' : ∀ p ∈ U, IsAdjacentAt f U p := fun p hp => by
    have h1 := hadj (h.symm p) (by rwa [h.apply_symm_apply])
    rw [← h.apply_symm_apply p]
    refine IsAdjacentAt.map h.continuous (W := h ⁻¹' U) ?_ ?_
    · convert h1 using 1
      exact funext fun x => congrArg P.indexAt (h.symm_apply_apply x)
    · rw [h.isEmbedding.map_nhdsWithin_eq, image_preimage_eq U h.surjective]
  rw [Stratification.IsFrontierFinite, hstrata]
  refine ⟨?_, finite_connectedComponentIn (s := fun p => P.support (h.symm p).1) ?_ ?_⟩
  · rintro _ ⟨p, -, rfl⟩ _ ⟨q, -, rfl⟩ hne
    exact connectedComponentIn_subset_closure_of_isAdjacentAt hadj' hne
  · exact (P.vertexFinset.powerset.finite_toSet).subset (image_subset_iff.2 fun p _ =>
      Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _)))
  · intro p hp q _ hpq
    obtain ⟨γ, hγ⟩ := exists_segment (h.symm p).2.2.2.1 subset_rfl hpq.symm.subset
    have h0 : γ 0 = h.symm p := Subtype.ext (by simp [hγ])
    have h1 : γ 1 = h.symm q := Subtype.ext (by simp [hγ])
    have hsup : ∀ t, P.support (γ t).1 = P.support (h.symm p).1 := fun t => by
      rcases t.2.1.eq_or_lt with ht0 | ht0
      · rw [← h0, show t = 0 from Subtype.ext ht0.symm]
      rcases t.2.2.eq_or_lt with ht1 | ht1
      · rw [show t = 1 from Subtype.ext ht1, h1]
        exact hpq.symm
      rw [support_segment ht0 ht1 (hγ t), ← show P.support (h.symm p).1 = _ from hpq,
        Finset.union_self]
    refine (isPreconnected_range (h.continuous.comp γ.continuous)).subset_connectedComponentIn
      ⟨0, by simp [h0]⟩ ?_ ⟨1, by simp [h1]⟩
    rintro _ ⟨t, rfl⟩
    refine ⟨?_, hU (h.symm p) _ (hsup t).symm (by rwa [h.apply_symm_apply])⟩
    show P.indexAt (h.symm (h (γ t))) = P.indexAt (h.symm p)
    rw [h.symm_apply_apply, indexAt, labelAt, hsup]
    rfl

/-- In a complex modelled on defect data all strata near a point reach the stratum of the point. -/
theorem isAdjacentAt_of_forall_isModelledAt {D : DefectData.{u} n} {P : StratifiedComplex D.Label c}
    (hP : ∀ v ∈ P.vertices, IsModelledAt D.adjacency P v) (x : P.Space) :
    IsAdjacentAt P.indexAt univ x := by
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces x.2.2.2.1
  exact isAdjacentAt_of_isModelledAt (hP v (mem_vertices_of_mem x.2.2.2.1 hv))
    ((x.2.1 v).lt_of_ne' ((ne_zero_iff_mem_support x v).2 hv))

/-- **Closed manifolds.**  The strata of a manifold triangulated by a complex that is modelled on
defect data have the frontier and finiteness properties. -/
theorem isFrontierFinite_univ {D : DefectData.{u} n} {P : StratifiedComplex D.Label c}
    (hP : ∀ v ∈ P.vertices, IsModelledAt D.adjacency P v) {h : P.Space ≃ₜ X}
    (hS : ∀ {x y}, P.labelAt x = some y → ∃ j, j + c = (y.1 : ℕ) ∧ h x ∈ S.stratum j) :
    S.IsFrontierFinite univ :=
  isFrontierFinite_of_isAdjacentAt hS (fun _ _ _ _ => trivial) fun x _ =>
    isAdjacentAt_of_forall_isModelledAt hP x

end Stratification

/-- A map of the vertices that keeps the labels embeds the points, with their strata. -/
theorem exists_isClosedEmbedding {c' : ℕ} {M : StratifiedComplex L c'} {m : ℕ → ℕ}
    (hm : Set.InjOn m M.vertices) (hl : ∀ s ∈ M.faces, P.label (s.image m) = M.label s) :
    ∃ F : M.Space → P.Space, IsClosedEmbedding F ∧
      range F = {x | ∃ s ∈ M.faces, P.support x.1 = s.image m} ∧
      ∀ x, P.indexAt (F x) = M.indexAt x := by
  have hf : ∀ s ∈ M.faces, s.image m ∈ P.faces := fun s hs => by
    rw [mem_faces, hl s hs]
    exact hs
  have hs : ∀ x : M.Space, P.support (markedPoint hm hf x).1 = (M.support x.1).image m := by
    refine fun x => Finset.ext fun p => ?_
    rw [← ne_zero_iff_mem_support, Finset.mem_image]
    constructor
    · intro h
      obtain ⟨v, hv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      exact ⟨v, (ne_zero_iff_mem_support x v).1 hne, (Finset.mem_filter.1 hv).2⟩
    · rintro ⟨v, hv, rfl⟩
      rw [markedPoint_apply hm hf x (mem_vertices_of_mem x.2.2.2.1 hv)]
      exact (ne_zero_iff_mem_support x v).2 hv
  refine ⟨markedPoint hm hf, (continuous_markedPoint hm hf).isClosedEmbedding
    (injective_markedPoint hm hf), ext fun y => ⟨?_, ?_⟩, fun x => ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, x.2.2.2.1, hs x⟩
  · rintro ⟨s, hsM, hy⟩
    obtain ⟨h1, h2⟩ := eq_markPoint_of_support y (hy ▸ y.2.2.2.1) hy.subset
      (hm.mono fun v hv => mem_vertices_of_mem hsM hv)
    obtain ⟨x, -, hx⟩ := exists_point_markPoint hsM (fun v => y.2.1 (m v)) h2
    exact ⟨x, Subtype.ext ((hx m).trans h1.symm)⟩
  · rw [indexAt, labelAt, hs, hl _ x.2.2.2.1]
    rfl

section Bordism

open OrientedStratified

variable {D : DefectData.{u} n} {M N : DefectObj D} {W : DefectBordism M N} {X : Type*}
  [TopologicalSpace X] {C : ∀ j, Set (Fin j → ℝ)} {d : ℕ} {S : Stratification C d X}
  {h : W.complex.Space ≃ₜ X}

/-- Off the ends of a bordism all strata near a point reach the stratum of the point. -/
theorem isAdjacentAt_of_notMem_ends {x : W.complex.Space} (hx : x ∉ W.ends) :
    IsAdjacentAt W.complex.indexAt univ x := by
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces x.2.2.2.1
  have hv0 : 0 < x.1 v := (x.2.1 v).lt_of_ne' ((ne_zero_iff_mem_support x v).2 hv)
  by_cases hM : v ∈ W.inMap '' M.complex.vertices
  · obtain ⟨a, ha, rfl⟩ := hM
    exact isAdjacentAt_end W.injOn_in ha (M.isModelled a ha) (W.cone_in a ha) hv0
      fun ⟨s, hs, h⟩ => hx (.inl ⟨s, hs, h.symm⟩)
  by_cases hN : v ∈ W.outMap '' N.complex.vertices
  · obtain ⟨a, ha, rfl⟩ := hN
    exact isAdjacentAt_end W.injOn_out ha (N.isModelled a ha) (W.cone_out a ha) hv0
      fun ⟨s, hs, h⟩ => hx (.inr ⟨s, hs, h.symm⟩)
  exact isAdjacentAt_of_isModelledAt
    (W.isModelled v (mem_vertices_of_mem x.2.2.2.1 hv) hM hN) hv0

/-- Whether a point lies in the ends of a bordism depends on its simplex alone. -/
theorem mem_ends_congr {x y : W.complex.Space}
    (hxy : W.complex.support x.1 = W.complex.support y.1) : x ∈ W.ends ↔ y ∈ W.ends := by
  simp only [DefectBordism.ends, mem_ofPred_eq, hxy]

/-- Each point of a bordism is joined within its stratum to a point off the ends. -/
theorem exists_isPreconnected_notMem_ends (x : W.complex.Space) :
    ∃ K : Set W.complex.Space, IsPreconnected K ∧ x ∈ K ∧
      (∀ k ∈ K, W.complex.labelAt k = W.complex.labelAt x) ∧ ∃ k ∈ K, k ∉ W.ends := by
  by_cases hx : x ∉ W.ends
  · exact ⟨{x}, isPreconnected_singleton, rfl, fun k hk => hk ▸ rfl, x, rfl, hx⟩
  have hpos : ∀ {v : ℕ}, v ∈ W.complex.support x.1 → 0 < x.1 v := fun {v} hv =>
    (x.2.1 v).lt_of_ne' ((ne_zero_iff_mem_support x v).2 hv)
  rcases not_not.1 hx with ⟨s, hs, hxs⟩ | ⟨s, hs, hxs⟩ <;>
    obtain ⟨a, ha⟩ := nonempty_of_mem_faces hs <;>
    have haV := mem_vertices_of_mem hs ha
  · obtain ⟨K, hK, hxK, hKl, k, hk, hka, hkM⟩ := exists_isPreconnected_end W.injOn_in haV
      (by simpa using W.label_in {a} haV) (W.cone_in a haV)
      (hpos (hxs ▸ Finset.mem_image_of_mem _ ha))
    refine ⟨K, hK, hxK, hKl, k, hk, ?_⟩
    rintro (⟨t, ht, hkt⟩ | ⟨t, ht, hkt⟩)
    · exact hkM ⟨t, ht, hkt.symm⟩
    · have h1 := (ne_zero_iff_mem_support k _).1 hka.ne'
      obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 (hkt ▸ h1)
      exact W.disjoint_ends.le_bot ⟨mem_image_of_mem _ haV, b, mem_vertices_of_mem ht hb, hba⟩
  · obtain ⟨K, hK, hxK, hKl, k, hk, hka, hkN⟩ := exists_isPreconnected_end W.injOn_out haV
      (by simpa using W.label_out {a} haV) (W.cone_out a haV)
      (hpos (hxs ▸ Finset.mem_image_of_mem _ ha))
    refine ⟨K, hK, hxK, hKl, k, hk, ?_⟩
    rintro (⟨t, ht, hkt⟩ | ⟨t, ht, hkt⟩)
    · have h1 := (ne_zero_iff_mem_support k _).1 hka.ne'
      obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 (hkt ▸ h1)
      exact W.disjoint_ends.le_bot ⟨⟨b, mem_vertices_of_mem ht hb, hba⟩, mem_image_of_mem _ haV⟩
    · exact hkN ⟨t, ht, hkt.symm⟩

/-- **The interior of a bordism.**  The strata have the frontier and finiteness properties off the
ends. -/
theorem isFrontierFinite_interior
    (hS : ∀ {x y}, W.complex.labelAt x = some y → h x ∈ S.stratum y.1)
    (hint : ∀ x, h x ∈ S.interior ↔ x ∉ W.ends) : S.IsFrontierFinite S.interior := by
  refine isFrontierFinite_of_isAdjacentAt (fun hy => ⟨_, rfl, hS hy⟩) (fun x y hxy => ?_)
    fun x hx => ?_
  · rw [hint, hint, mem_ends_congr hxy]
    exact id
  · refine (isAdjacentAt_of_notMem_ends ((hint x).1 hx)).congr ?_
    rw [nhdsWithin_univ, (S.isOpen_interior.preimage h.continuous).nhdsWithin_eq hx]

/-- **The boundary of a bordism.**  The strata have the frontier and finiteness properties on the
ends. -/
theorem isFrontierFinite_compl_interior
    (hS : ∀ {x y}, W.complex.labelAt x = some y → h x ∈ S.stratum y.1)
    (hint : ∀ x, h x ∈ S.interior ↔ x ∉ W.ends) : S.IsFrontierFinite S.interiorᶜ := by
  have hends : ∀ x, h x ∈ S.interiorᶜ ↔ x ∈ W.ends := fun x => by
    rw [mem_compl_iff, hint, not_not]
  refine isFrontierFinite_of_isAdjacentAt (fun hy => ⟨_, rfl, hS hy⟩) (fun x y hxy => ?_)
    fun x hx => ?_
  · rw [hends, hends, mem_ends_congr hxy]
    exact id
  obtain ⟨F, hF, hFr, hFi⟩ := exists_isClosedEmbedding W.injOn_in W.label_in
  obtain ⟨G, hG, hGr, hGi⟩ := exists_isClosedEmbedding W.injOn_out W.label_out
  have hd : Disjoint (range F) (range G) := by
    rw [hFr, hGr]
    refine disjoint_left.2 fun y ⟨s, hs, hys⟩ ⟨t, ht, hyt⟩ => ?_
    obtain ⟨a, ha⟩ := nonempty_of_mem_faces hs
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 (hyt ▸ hys ▸ Finset.mem_image_of_mem _ ha)
    exact W.disjoint_ends.le_bot ⟨mem_image_of_mem _ (mem_vertices_of_mem hs ha), b,
      mem_vertices_of_mem ht hb, hba⟩
  have hFG : h ⁻¹' S.interiorᶜ = range F ∪ range G := by
    rw [hFr, hGr]
    exact ext hends
  have key : ∀ {K K' : DefectObj D} {F : K.complex.Space → W.complex.Space}
      {G : K'.complex.Space → W.complex.Space}, IsClosedEmbedding F → IsClosedEmbedding G →
      Disjoint (range F) (range G) → (∀ x, W.complex.indexAt (F x) = K.complex.indexAt x) →
      ∀ y, IsAdjacentAt W.complex.indexAt (range F ∪ range G) (F y) :=
    fun {K K' F G} hF hG hd hi y => by
      refine IsAdjacentAt.map hF.continuous (W := univ) ?_ ?_
      · convert isAdjacentAt_of_forall_isModelledAt K.isModelled y using 1
        exact funext hi
      · have h1 : 𝓝[range G] (F y) = ⊥ := by
          rw [← notMem_closure_iff_nhdsWithin_eq_bot, hG.isClosed_range.closure_eq]
          exact disjoint_left.1 hd (mem_range_self y)
        rw [nhdsWithin_univ, nhdsWithin_union, h1, sup_bot_eq, hF.isEmbedding.map_nhds_eq]
  have hx' : x ∈ range F ∪ range G := hFG ▸ hx
  rw [hFG]
  rcases hx' with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact key hF hG hd hFi y
  · rw [Set.union_comm]
    exact key hG hF hd.symm hGi y

/-- **Neatness.**  Each stratum of a bordism reaches the interior. -/
theorem inter_interior_nonempty
    (hS : ∀ {x y}, W.complex.labelAt x = some y → h x ∈ S.stratum y.1)
    (hint : ∀ x, h x ∈ S.interior ↔ x ∉ W.ends) {T : Set X} (hT : T ∈ S.strataIn univ) :
    (T ∩ S.interior).Nonempty := by
  obtain ⟨j, p, ⟨hp, -⟩, rfl⟩ := hT
  obtain ⟨x, rfl⟩ := h.surjective p
  obtain ⟨K, hK, hxK, hKl, k, hk, hkW⟩ := exists_isPreconnected_notMem_ends x
  refine ⟨h k, (hK.image h h.continuous.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem h hxK) ?_ (mem_image_of_mem h hk), (hint k).2 hkW⟩
  rintro _ ⟨q, hq, rfl⟩
  refine ⟨(mem_stratum_iff fun hy => ⟨_, rfl, hS hy⟩).2 ?_, trivial⟩
  rw [indexAt, hKl q hq]
  exact (mem_stratum_iff fun hy => ⟨_, rfl, hS hy⟩).1 hp

end Bordism

end DefectTQFT.StratifiedComplex
