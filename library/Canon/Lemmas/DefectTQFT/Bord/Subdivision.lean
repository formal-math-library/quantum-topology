/-
Stratified complexes from triangulations of stratified polyhedra.
-/
import Canon.Lemmas.DefectTQFT.Bord.MapLaws
import Canon.Lemmas.DefectTQFT.Gray.Engine.Chart
import Canon.Lemmas.SimplicialComplex.StellarPoint

/-!
# Stratified complexes from triangulations

A finite simplicial complex in space on each open simplex of which a labelling is constant, with
no simplex too large for the index of its stratum and with orientation tests that are
multiplicative and non-zero on top simplices, gives a stratified complex with a chart on its
polyhedron, linear on each simplex.

* `DefectTQFT.StratifiedComplex.exists_spaceChart_of_simplicialComplex`: the complex, the places
  of its vertices and the chart.
-/

open Set Finset

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {ι : Type*}

/-- Points of a complex whose faces go injectively to faces of a triangulation are determined by
their places. -/
theorem injective_evalAt_of_faces {V : Type*} [AddCommGroup V] [Module ℝ V]
    {P : StratifiedComplex L c} {g : ℕ → V} (T : Geometry.SimplicialComplex ℝ V)
    [DecidableEq V] (hg : Set.InjOn g P.vertices) (hT : ∀ s ∈ P.faces, s.image g ∈ T.faces) :
    Function.Injective (evalAt P g) := by
  classical
  let w : P.Space → V →₀ ℝ := fun x =>
    Finsupp.mapDomain g (Finsupp.indicator (P.support x.1) fun i _ => x.1 i)
  have hsub : ∀ x : P.Space, (P.support x.1 : Set ℕ) ⊆ P.vertices := fun x =>
    coe_subset_vertices x.2.2.2.1
  have hind : ∀ x : P.Space, (Finsupp.indicator (P.support x.1) fun i _ => x.1 i).support =
      P.support x.1 := fun x => by
    ext i
    rw [Finsupp.mem_support_iff, Finsupp.indicator_apply, dite_eq_ite]
    by_cases hi : i ∈ P.support x.1
    · simp [hi, (ne_zero_iff_mem_support x i).2 hi]
    · simp [hi]
  have happ : ∀ (x : P.Space) (i : ℕ), i ∈ P.vertices → w x (g i) = x.1 i := fun x i hi => by
    rw [show w x = _ from rfl, Finsupp.mapDomain_apply' P.vertices _
      (by rw [hind]; exact hsub x) hg hi, Finsupp.indicator_apply, dite_eq_ite]
    split_ifs with h
    · rfl
    · exact (eq_zero_of_support_subset x subset_rfl h).symm
  have hmem : ∀ x : P.Space, w x ∈ Geometry.SimplicialComplex.weights T.faces := fun x => by
    refine ⟨?_, fun v => ?_, ?_⟩
    · rw [Finsupp.mapDomain_support_of_injOn _ (by rw [hind]; exact hg.mono (hsub x)), hind]
      exact hT _ x.2.2.2.1
    · by_cases hv : v ∈ g '' P.vertices
      · obtain ⟨i, hi, rfl⟩ := hv
        rw [happ x i hi]
        exact x.2.1 i
      · refine (Finsupp.notMem_support_iff.1 fun h => hv ?_).ge
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
        exact mem_image_of_mem g (hsub x (hind x ▸ hi))
    · rw [show w x = _ from rfl, Finsupp.linearCombination_mapDomain,
        Finsupp.linearCombination_apply, Finsupp.sum, hind]
      refine Eq.trans ?_ (sum_eq_one P x (Finset.filter_subset _ _) subset_rfl)
      exact Finset.sum_congr rfl fun i hi => by
        rw [Finsupp.indicator_apply, dif_pos (show i ∈ P.support x.1 from hi)]
        simp
  intro x y h
  have hval : ∀ z : P.Space, Finsupp.linearCombination ℝ id (w z) = evalAt P g z := fun z => by
    rw [show w z = _ from rfl, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply,
      Finsupp.sum, hind, evalAt_eq_sum P g z (Finset.filter_subset _ _) subset_rfl]
    exact Finset.sum_congr rfl fun i hi => by
      rw [Finsupp.indicator_apply, dif_pos (show i ∈ P.support z.1 from hi)]
      simp
  have hw := T.injOn_weights (hmem x) (hmem y) (by rw [hval, hval, h])
  refine Subtype.ext (funext fun i => ?_)
  by_cases hi : i ∈ P.vertices
  · rw [← happ x i hi, ← happ y i hi, hw]
  · rw [x.2.2.1 i (fun h => hi (mem_vertexFinset.1 h)),
      y.2.2.1 i (fun h => hi (mem_vertexFinset.1 h))]

/-- A triangulation subordinate to labels and orientation tests gives a stratified complex with a
chart that is linear on simplices. -/
theorem exists_spaceChart_of_simplicialComplex [DecidableEq (ι → ℝ)]
    (T : Geometry.SimplicialComplex ℝ (ι → ℝ)) (hfin : T.faces.Finite)
    (lab : (ι → ℝ) → Option (Σ i, L i)) (vol : ∀ k, (Fin k → ι → ℝ) → ℝ)
    (hvol : ∀ (k : ℕ) (q : Fin k → ι → ℝ) (W : Matrix (Fin k) (Fin k) ℝ),
      (∀ σ ∈ T.faces, σ = Finset.univ.image q → σ.card = k →
        (∀ i, ∑ j, W i j = 1) → (∀ i j, 0 < W i j) →
          vol k (fun i => ∑ j, W i j • q j) = W.det * vol k q))
    (hlab : ∀ σ ∈ T.faces, ∃ x : Σ i, L i, σ.card + c ≤ x.1 + 1 ∧
      (∀ w : (ι → ℝ) → ℝ, (∀ v ∈ σ, 0 < w v) → ∑ v ∈ σ, w v = 1 →
        lab (∑ v ∈ σ, w v • v) = some x) ∧
      (σ.card + c = x.1 + 1 → ∀ q : Fin σ.card → ι → ℝ, Function.Injective q →
        (∀ a, q a ∈ σ) → vol σ.card q ≠ 0)) :
    ∃ (P : StratifiedComplex L c) (g : ℕ → ι → ℝ) (C : SpaceChart P T.space lab vol),
      Set.InjOn g P.vertices ∧ (∀ s ∈ P.faces, s.image g ∈ T.faces) ∧
      (∀ σ ∈ T.faces, ∃ s ∈ P.faces, s.image g = σ) ∧
      (∀ x, (C.toHomeomorph x).1 = evalAt P g x) ∧
      ∀ (s : Finset ℕ) (k : ℕ) (hs : s.card = k), P.IsTop s →
        0 < ((P.orient s : ℤ) : ℝ) * vol k (fun a => g (s.orderEmbOfFin hs a)) := by
  classical
  -- the vertices and their numbers
  let V : Set (ι → ℝ) := ⋃ σ ∈ T.faces, (σ : Set (ι → ℝ))
  have hVfin : V.Finite := hfin.biUnion fun σ _ => σ.finite_toSet
  let N := hVfin.toFinset.card
  let e : Fin N ≃ hVfin.toFinset := hVfin.toFinset.equivFin.symm
  let g : ℕ → ι → ℝ := fun i => if h : i < N then (e ⟨i, h⟩).1 else 0
  have hg : Set.InjOn g (Finset.range N : Set ℕ) := fun i hi j hj hij => by
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    simp only [g, dif_pos hi, dif_pos hj] at hij
    exact congrArg Fin.val (e.injective (Subtype.ext hij))
  have hsurj : ∀ σ ∈ T.faces, ∀ v ∈ σ, ∃ i < N, g i = v := fun σ hσ v hv => by
    obtain ⟨a, ha⟩ := e.surjective ⟨v, hVfin.mem_toFinset.2 (Set.mem_biUnion hσ hv)⟩
    exact ⟨a, a.2, by simp [g, ha]⟩
  choose x hxc hx hxv using hlab
  let lab' : Finset ℕ → Option (Σ i, L i) := fun s =>
    if h : s ⊆ Finset.range N ∧ s.image g ∈ T.faces then some (x _ h.2) else none
  have hpos : ∀ {s : Finset ℕ} {y}, lab' s = some y → s ⊆ Finset.range N ∧
      ∃ h : s.image g ∈ T.faces, x _ h = y ∧ (s.image g).card = s.card := by
    intro s y h
    simp only [lab'] at h
    split_ifs at h with h'
    exact ⟨h'.1, h'.2, Option.some_inj.1 h,
      card_image_of_injOn (hg.mono (Finset.coe_subset.2 h'.1))⟩
  let sgn : Finset ℕ → ℤˣ := fun s =>
    if 0 < vol s.card (fun a => g (s.orderEmbOfFin rfl a)) then 1 else -1
  let P : StratifiedComplex L c :=
    { label := lab'
      label_empty := dif_neg fun h => by simpa using T.nonempty_of_mem_faces h.2
      finite_faces := (Finset.range N).powerset.finite_toSet.subset fun s hs => by
        simp only [Set.mem_ofPred_eq, lab'] at hs
        split_ifs at hs with h
        · exact Finset.mem_coe.2 (Finset.mem_powerset.2 h.1)
        · simp at hs
      isSome_of_subset := fun s t hs hts ht => by
        simp only [lab'] at hs ⊢
        split_ifs at hs with h
        · rw [dif_pos ⟨hts.trans h.1, T.down_closed h.2 (Finset.image_subset_image hts)
            (ht.image g)⟩]
          rfl
        · simp at hs
      card_le := fun s y hy => by
        obtain ⟨-, h, rfl, hc⟩ := hpos hy
        rw [← hc]
        exact hxc _ h
      orient := topOrient lab' c sgn
      orient_eq_one := topOrient_eq_one _ _ _ }
  have hface : ∀ {s}, s ∈ P.faces → s ⊆ Finset.range N ∧ s.image g ∈ T.faces := fun {s} hs => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨h1, h, -⟩ := hpos hy
    exact ⟨h1, h⟩
  have hgP : Set.InjOn g P.vertices := hg.mono fun v hv => by
    simpa using (hface hv).1 (Finset.mem_singleton_self v)
  have honto : ∀ σ ∈ T.faces, ∃ s ∈ P.faces, s.image g = σ := fun σ hσ => by
    have hσ' : ((Finset.range N).filter (g · ∈ σ)).image g = σ := by
      refine subset_antisymm (Finset.image_subset_iff.2 fun i hi => (Finset.mem_filter.1 hi).2)
        fun v hv => ?_
      obtain ⟨i, hi, rfl⟩ := hsurj σ hσ v hv
      exact Finset.mem_image_of_mem g (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hv⟩)
    refine ⟨_, ?_, hσ'⟩
    show (lab' _).isSome
    simp only [lab']
    rw [dif_pos ⟨Finset.filter_subset _ _, hσ'.symm ▸ hσ⟩]
    rfl
  have heval : ∀ (z : P.Space), evalAt P g z =
      ∑ v ∈ (P.support z.1).image g, z.1 (Function.invFunOn g P.vertices v) • v := fun z => by
    rw [evalAt_eq_sum P g z (Finset.filter_subset _ _) subset_rfl,
      Finset.sum_image (hgP.mono (coe_subset_vertices z.2.2.2.1))]
    exact Finset.sum_congr rfl fun i hi => by
      rw [hgP.leftInvOn_invFunOn (coe_subset_vertices z.2.2.2.1 hi)]
  have hrange : range (evalAt P g) = T.space := by
    refine Subset.antisymm (range_subset_iff.2 fun z => ?_) fun p hp => ?_
    · refine Geometry.SimplicialComplex.mem_space_iff.2 ⟨_, (hface z.2.2.2.1).2, ?_⟩
      rw [evalAt_eq_sum P g z (Finset.filter_subset _ _) subset_rfl, Finset.coe_image]
      exact (convex_convexHull ℝ _).sum_mem (fun i _ => z.2.1 i)
        (sum_eq_one P z (Finset.filter_subset _ _) subset_rfl)
        fun i hi => subset_convexHull ℝ _ (mem_image_of_mem g hi)
    · obtain ⟨σ, hσ, hpσ⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hp
      obtain ⟨s, hs, rfl⟩ := honto σ hσ
      obtain ⟨w, hw0, hw1, hwp⟩ := Finset.mem_convexHull'.1 hpσ
      have hinj : Set.InjOn g (s : Set ℕ) := hgP.mono (coe_subset_vertices hs)
      rw [Finset.sum_image hinj] at hw1 hwp
      refine ⟨⟨fun i => if i ∈ s then w (g i) else 0, mem_points_of_mem_faces hs
        (fun i => by split_ifs with h; exacts [hw0 _ (Finset.mem_image_of_mem g h), le_rfl])
        (fun i hi => if_neg hi) ((Finset.sum_congr rfl fun i hi => if_pos hi).trans hw1)⟩, ?_⟩
      rw [evalAt_eq_sum P g _ (subset_vertexFinset hs) fun i hi => ?_]
      · refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) hwp
        show (if i ∈ s then w (g i) else 0) • g i = _
        rw [if_pos hi]
      · by_contra h
        exact (Finset.mem_filter.1 hi).2 (if_neg h)
  have hinjE := injective_evalAt_of_faces T hgP fun s hs => (hface hs).2
  have hcont : Continuous (evalAt P g) := continuous_finsetSum _ fun v _ =>
    ((continuous_apply v).comp continuous_subtype_val).smul continuous_const
  let F : P.Space ≃ T.space := (Equiv.ofInjective _ hinjE).trans (Equiv.setCongr hrange)
  have hF : Continuous F := (hcont.subtype_mk _).congr fun z => rfl
  let H : P.Space ≃ₜ T.space := hF.homeoOfEquivCompactToT2
  have hH : ∀ z, (H z).1 = evalAt P g z := fun z => rfl
  have horient : ∀ (s : Finset ℕ) (k : ℕ) (hs : s.card = k), P.IsTop s →
      0 < ((P.orient s : ℤ) : ℝ) * vol k (fun a => g (s.orderEmbOfFin hs a)) := by
    intro s k hs hsT
    subst hs
    obtain ⟨σ, hσ, hσc⟩ := id hsT
    obtain ⟨-, h, rfl, hcard⟩ := hpos hσ
    have hne : vol s.card (fun a => g (s.orderEmbOfFin rfl a)) ≠ 0 := by
      have key : ∀ (m : ℕ), (s.image g).card = m → ∀ q : Fin m → ι → ℝ, Function.Injective q →
          (∀ a, q a ∈ s.image g) → vol m q ≠ 0 := by
        rintro m rfl q hq hqm
        exact hxv _ h (by rw [hcard]; exact hσc) q hq hqm
      exact key _ hcard _ (fun a b hab => (s.orderEmbOfFin rfl).injective (hgP
        (coe_subset_vertices hsT.mem_faces (Finset.orderEmbOfFin_mem s rfl a))
        (coe_subset_vertices hsT.mem_faces (Finset.orderEmbOfFin_mem s rfl b)) hab)) fun a =>
        Finset.mem_image_of_mem g (Finset.orderEmbOfFin_mem s rfl a)
    rw [show P.orient s = sgn s from if_pos hsT]
    simp only [sgn]
    split_ifs with hv
    · simpa using hv
    · simpa using lt_of_le_of_ne (not_lt.1 hv) hne
  refine ⟨P, g,
    { toHomeomorph := H
      isPL := fun z => PL.isAffineSelectionAt_of_eventually_eq_affine
        (∑ v ∈ P.vertexFinset,
          (LinearMap.proj v : (ℕ → ℝ) →ₗ[ℝ] ℝ).smulRight (g v)).toAffineMap
        (Filter.Eventually.of_forall fun y => by
          rw [hH]
          simp [evalAt, LinearMap.sum_apply])
      isPL_symm := fun y => by
        have h1 : ∀ s : Finset ℕ, ∃ a : (ι → ℝ) →ᵃ[ℝ] (ℕ → ℝ),
            ∀ z : P.Space, P.support z.1 = s → a (evalAt P g z) = z.1 := fun s => by
          by_cases hs : s ∈ P.faces
          · obtain ⟨a, ha⟩ := exists_affine_inverse hinjE hs
            exact ⟨a, fun z hz => ha z hz.le⟩
          · exact ⟨0, fun z hz => absurd (hz ▸ z.2.2.2.1) hs⟩
        choose a ha using h1
        refine ⟨univ, Filter.univ_mem, P.vertexFinset.powerset.image a, fun q _ =>
          ⟨a (P.support (H.symm q).1), Finset.mem_image_of_mem a
            (Finset.mem_powerset.2 (Finset.filter_subset _ _)), ?_⟩⟩
        have := ha _ (H.symm q) rfl
        rw [← hH, H.apply_symm_apply] at this
        exact this.symm
      labelAt_eq := fun z => ?_
      pos := ?_ }, hgP, fun s hs => (hface hs).2, honto, hH, horient⟩
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 z.2.2.2.1
    obtain ⟨-, h, rfl, -⟩ := hpos hy
    refine hy.trans ?_
    rw [hH, heval]
    refine (hx _ h _ (fun v hv => ?_) ?_).symm
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
      rw [hgP.leftInvOn_invFunOn (coe_subset_vertices z.2.2.2.1 hi)]
      exact (z.2.1 i).lt_of_ne' ((ne_zero_iff_mem_support z i).2 hi)
    · rw [Finset.sum_image (hgP.mono (coe_subset_vertices z.2.2.2.1))]
      refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_)
        (sum_eq_one P z (Finset.filter_subset _ _) subset_rfl)
      rw [hgP.leftInvOn_invFunOn (coe_subset_vertices z.2.2.2.1 hi)]
  · intro s σ k hs p hsT hσ hps _ hp0
    obtain ⟨-, h, rfl, hcard⟩ := hpos (show lab' s = some σ from hσ)
    obtain ⟨σ', hσ', hσc⟩ := id hsT
    obtain rfl : σ' = x _ h := Option.some_inj.1 (hσ'.symm.trans hσ)
    subst hs
    have hq : ∀ i, (H (p i)).1 = ∑ j, (p i).1 (s.orderEmbOfFin rfl j) •
        g (s.orderEmbOfFin rfl j) := fun i => by
      rw [hH, evalAt_eq_sum P g (p i) (subset_vertexFinset hsT.mem_faces) (hps i).le]
      conv_lhs => rw [← Finset.map_orderEmbOfFin_univ s rfl, Finset.sum_map]
      rfl
    have hsgn := horient s s.card rfl hsT
    have himg : s.image g = Finset.univ.image fun a => g (s.orderEmbOfFin rfl a) := by
      conv_lhs => rw [← Finset.map_orderEmbOfFin_univ s rfl, Finset.map_eq_image,
        Finset.image_image]
      rfl
    have hscale := hvol s.card (fun a => g (s.orderEmbOfFin rfl a))
      (Matrix.of fun i j => (p i).1 (s.orderEmbOfFin rfl j)) _ h himg hcard
      (fun i => by
        simp only [Matrix.of_apply]
        refine Eq.trans ?_ (sum_eq_one P (p i) (subset_vertexFinset hsT.mem_faces) (hps i).le)
        conv_rhs => rw [← Finset.map_orderEmbOfFin_univ s rfl, Finset.sum_map]
        rfl)
      fun i j => ((p i).2.1 _).lt_of_ne' ((ne_zero_iff_mem_support (p i) _).2
        ((hps i).symm ▸ Finset.orderEmbOfFin_mem s rfl j))
    simp only [Matrix.of_apply, ← hq] at hscale
    rw [hscale, show P.orient s = sgn s from if_pos hsT]
    have hdet : frameDet s rfl (fun a => (p a).1) ≠ 0 := hp0
    simp only [frameDet] at hdet ⊢
    set d := (Matrix.of fun a b => (p a).1 (s.orderEmbOfFin rfl b)).det
    set v := vol s.card fun a => g (s.orderEmbOfFin rfl a)
    have hd : 0 < d * d := mul_self_pos.2 hdet
    rw [show P.orient s = sgn s from if_pos hsT] at hsgn
    calc (0 : ℝ) < d * d * (((sgn s : ℤˣ) : ℤ) * v) := mul_pos hd hsgn
      _ = _ := by ring

end DefectTQFT.StratifiedComplex

end
