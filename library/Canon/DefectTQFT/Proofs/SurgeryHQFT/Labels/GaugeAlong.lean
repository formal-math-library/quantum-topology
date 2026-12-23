/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Relative.Middle
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.Transport

/-!
# The gauge between the degrees of two triangulations

Two triangulations with paths to the base point at their vertices are the targets of two complexes
by simplicial maps that are homotopic to the homeomorphisms of those complexes relative to the
boundary, and the complexes are related by a piecewise linear homeomorphism of that kind.  Then at
chosen vertices of the carriers of a common subdivision the degrees differ by a gauge that is
trivial over the boundary vertices.

## Main results

* `DefectTQFT.gaugeAlong_of_homotopicRel`: the gauge.
-/

open AbstractSimplicialComplex HQFT.StateSum
open Pachner (vertexSet)

noncomputable section

namespace DefectTQFT

variable {X : Type*} [TopologicalSpace X] {x : X} {G : Type*} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G) {W : Type*} [TopologicalSpace W] (h : C(W, X)) {B : Set W}
  {T T' U U' : TriangulationB W}

/-- A point whose support is one vertex is that vertex. -/
theorem eq_vertex_of_support {n : ℕ} {K : AbstractSimplicialComplex (Fin n)}
    {y : K.stdRealization} {v : Fin n}
    (hy : ∀ i, (y : Fin n → ℝ) i ≠ 0 → i = v) : y = K.vertex v := by
  refine Subtype.ext (funext fun i => ?_)
  have h0 : ∀ j, j ≠ v → (y : Fin n → ℝ) j = 0 := fun j hj => not_not.1 (mt (hy j) hj)
  rw [coe_vertex]
  by_cases hi : i = v
  · subst hi
    rw [Pi.single_eq_same, ← (realization_subset_stdSimplex K y.2).2,
      Fintype.sum_eq_single i h0]
  · rw [Pi.single_eq_of_ne hi, h0 i hi]

/-- The holonomy along a constant path with a path transported along an equality. -/
theorem holonomy_cast_left {a b c : W} (e : a = b) (e' : b = c) (γb : Path (h b) x)
    (γc : Path (h c) x) :
    holonomy φ h (γb.cast (congrArg h e) rfl) γc ((Path.refl a).cast rfl (e.trans e').symm) =
      holonomy φ h γb γc ((Path.refl b).cast rfl e'.symm) := by
  subst e
  rfl

variable {V : Type*} [DecidableEq V] {P : Finset V}

open Classical in
/-- **The gauge between the degrees of two triangulations.** -/
theorem gaugeAlong_of_homotopicRel (θ : Fin U.numVertices ↪ V) (θ' : Fin U'.numVertices ↪ V)
    (g : Canon.PLHomeomorph U.complex U'.complex)
    (hagree : ∀ y ∈ Canon.geometricRealization U.complex,
      (Finset.univ.filter (y · ≠ 0)).image θ ⊆ P ∨
          (Finset.univ.filter (g.toFun y · ≠ 0)).image θ' ⊆ P →
        (Finset.univ.filter (y · ≠ 0)).image θ = (Finset.univ.filter (g.toFun y · ≠ 0)).image θ')
    {cc : C(U.complex.stdRealization, U'.complex.stdRealization)}
    (hcc : ∀ y, (cc y : Fin U'.numVertices → ℝ) = g.toFun y)
    (hg : ContinuousMap.HomotopicRel (U.toHomeomorph : C(U.complex.stdRealization, W))
      ((U'.toHomeomorph : C(U'.complex.stdRealization, W)).comp cc) (U.toHomeomorph ⁻¹' B))
    {ρ : Fin U.numVertices → Fin T.numVertices}
    {r : C(U.complex.stdRealization, T.complex.stdRealization)}
    (hρ : ∀ s ∈ U.faces, s.image ρ ∈ T.faces ∧ ∀ y : U.complex.stdRealization,
      (y : Fin U.numVertices → ℝ) ∈ closedFace s → (r y : Fin T.numVertices → ℝ) ∈
        closedFace (s.image ρ))
    (hr : ContinuousMap.HomotopicRel (U.toHomeomorph : C(U.complex.stdRealization, W))
      ((T.toHomeomorph : C(T.complex.stdRealization, W)).comp r) (U.toHomeomorph ⁻¹' B))
    {ρ' : Fin U'.numVertices → Fin T'.numVertices}
    {r' : C(U'.complex.stdRealization, T'.complex.stdRealization)}
    (hρ' : ∀ s ∈ U'.faces, s.image ρ' ∈ T'.faces ∧ ∀ y : U'.complex.stdRealization,
      (y : Fin U'.numVertices → ℝ) ∈ closedFace s → (r' y : Fin T'.numVertices → ℝ) ∈
        closedFace (s.image ρ'))
    (hr' : ContinuousMap.HomotopicRel (U'.toHomeomorph : C(U'.complex.stdRealization, W))
      ((T'.toHomeomorph : C(T'.complex.stdRealization, W)).comp r') (U'.toHomeomorph ⁻¹' B))
    (γ : ∀ v, Path (h (T.vertex v)) x) (γ' : ∀ v, Path (h (T'.vertex v)) x)
    (hPB : ∀ v, θ v ∈ P → U.vertex v ∈ B)
    (hγ : ∀ v v', θ v ∈ P → θ' v' = θ v → ∃ e : T.vertex (ρ v) = T'.vertex (ρ' v'),
      holonomy φ h (γ _) (γ' _) ((Path.refl _).cast rfl e.symm) = 1)
    {D D' : Option V → Option V → G}
    (hD : ∀ v w, {v, w} ∈ U.faces →
      D (some (θ v)) (some (θ w)) = edgeDegree φ T h γ (ρ v) (ρ w))
    (hD' : ∀ v w, {v, w} ∈ U'.faces →
      D' (some (θ' v)) (some (θ' w)) = edgeDegree φ T' h γ' (ρ' v) (ρ' w)) :
    GaugeAlong P θ θ' g D D' := by
  intro A car car' p hpos hAfin gch hgch
  have hcomp : ContinuousMap.HomotopicRel (U.toHomeomorph : C(U.complex.stdRealization, W))
      (((T'.toHomeomorph : C(T'.complex.stdRealization, W)).comp r').comp cc)
      (U.toHomeomorph ⁻¹' B) := by
    obtain ⟨Hg⟩ := id hg
    obtain ⟨Hr⟩ := id hr'
    refine hg.trans ⟨⟨⟨⟨fun q => Hr (q.1, cc q.2), Hr.continuous.comp
      (continuous_fst.prodMk (cc.continuous.comp continuous_snd))⟩, fun y => Hr.apply_zero _,
      fun y => Hr.apply_one _⟩, fun t y hy => ?_⟩⟩
    refine Hr.eq_fst t ?_
    have e : U'.toHomeomorph (cc y) = U.toHomeomorph y :=
      (Hg.apply_one y).symm.trans (Hg.eq_fst 1 hy)
    show U'.toHomeomorph (cc y) ∈ B
    exact e ▸ hy
  obtain ⟨H₁⟩ := id hr
  obtain ⟨H₂⟩ := id hcomp
  have hfix : ∀ {n n' : ℕ} {K : AbstractSimplicialComplex (Fin n)}
      {K' : AbstractSimplicialComplex (Fin n')} {ρ : Fin n → Fin n'}
      {r : C(K.stdRealization, K'.stdRealization)} {v : Fin n},
      (∀ y : K.stdRealization, (y : Fin n → ℝ) ∈ closedFace {v} →
        (r y : Fin n' → ℝ) ∈ closedFace (({v} : Finset (Fin n)).image ρ)) →
      r (K.vertex v) = K'.vertex (ρ v) := by
    intro n n' K K' ρ r v hv
    refine eq_vertex_of_support fun i hi => ?_
    have := hv (K.vertex v)
      (by rw [coe_vertex]; exact single_mem_closedFace (Finset.mem_singleton_self v))
    exact Finset.mem_singleton.1 (by
      simpa using AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero this hi)
  have hrv : ∀ v, r (U.complex.vertex v) = T.complex.vertex (ρ v) := fun v =>
    hfix (hρ _ (U.singleton_mem v)).2
  -- paths at the vertices of the first complex
  let γU : ∀ v, Path (h (U.vertex v)) x := fun v =>
    if e : U.vertex v = T.vertex (ρ v) then (γ (ρ v)).cast (congrArg h e) rfl
    else ((H₁.evalAt (U.complex.vertex v)).map h.continuous).trans
      ((γ (ρ v)).cast (congrArg h (congrArg T.toHomeomorph (hrv v))) rfl)
  have hγU : ∀ v (e : U.vertex v = T.vertex (ρ v)), γU v = (γ (ρ v)).cast (congrArg h e) rfl :=
    fun v e => dif_pos e
  have hsupp : ∀ {y}, y ∈ vertexSet A → ∀ {F : Finset (Fin U.numVertices)},
      car y ⊆ F.image θ → p y ∈ closedFace F := fun {y} hy F hF =>
    ⟨realization_subset_stdSimplex _ (hpos.mem_realization y hy), fun i hi =>
      by_contra fun hne => hi (θ.injective.mem_finset_image.1 (hF (by
        rw [hpos.car_eq y hy]
        exact Finset.mem_image_of_mem θ (Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩))))⟩
  have hsupp' : ∀ {y}, y ∈ vertexSet A → ∀ {F : Finset (Fin U'.numVertices)},
      car' y ⊆ F.image θ' → g.toFun (p y) ∈ closedFace F := fun {y} hy F hF =>
    ⟨realization_subset_stdSimplex _ (g.mapsTo (hpos.mem_realization y hy)), fun i hi =>
      by_contra fun hne => hi (θ'.injective.mem_finset_image.1 (hF (by
        rw [hpos.car'_eq y hy]
        exact Finset.mem_image_of_mem θ' (Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩))))⟩
  have hplace : ∀ y : vertexSet A, ∃ v, θ v = gch (car y) ∧
      v ∈ Finset.univ.filter (p y.1 · ≠ 0) := fun y => by
    have hne := ((U.complex.isRelLowerSet_faces
      (support_mem_faces (hpos.mem_realization y.1 y.2))).1).image θ
    rw [← hpos.car_eq y.1 y.2] at hne
    obtain ⟨v, hv, e⟩ := Finset.mem_image.1 (hpos.car_eq y.1 y.2 ▸ hgch _ hne)
    exact ⟨v, hpos.car_eq y.1 y.2 ▸ e, hv⟩
  have hplace' : ∀ y : vertexSet A, ∃ v, θ' v = gch (car' y) ∧
      v ∈ Finset.univ.filter (g.toFun (p y.1) · ≠ 0) := fun y => by
    have hne := ((U'.complex.isRelLowerSet_faces
      (support_mem_faces (g.mapsTo (hpos.mem_realization y.1 y.2)))).1).image θ'
    rw [← hpos.car'_eq y.1 y.2] at hne
    obtain ⟨v, hv, e⟩ := Finset.mem_image.1 (hpos.car'_eq y.1 y.2 ▸ hgch _ hne)
    exact ⟨v, hpos.car'_eq y.1 y.2 ▸ e, hv⟩
  choose a ha ha₂ using hplace
  choose a' ha' ha₂' using hplace'
  have hbase : ∀ q : {v // θ v ∈ P}, ∃ v', θ' v' = θ q.1 ∧
      cc (U.complex.vertex q.1) = U'.complex.vertex v' := fun ⟨v, hv⟩ => by
    have e : Finset.univ.filter ((U.complex.vertex v : Fin U.numVertices → ℝ) · ≠ 0) = {v} := by
      ext i
      by_cases hi : i = v <;> simp [coe_vertex, hi]
    have h' := hagree _ (U.complex.vertex v).2 (Or.inl (by rw [e]; simpa using hv))
    rw [e, Finset.image_singleton] at h'
    obtain ⟨v', -, hv'⟩ := Finset.mem_image.1 (h' ▸ Finset.mem_singleton_self (θ v))
    refine ⟨v', hv', eq_vertex_of_support fun i hi => θ'.injective ?_⟩
    rw [hv']
    refine Finset.mem_singleton.1 (h'.symm ▸ Finset.mem_image_of_mem θ'
      (Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_⟩))
    exact hcc _ ▸ hi
  choose b' hb' hcb' using hbase
  let Q := vertexSet A ⊕ {v // θ v ∈ P}
  let fa : Q → Fin U.numVertices := Sum.elim a fun q => q.1
  let fa' : Q → Fin U'.numVertices := Sum.elim a' b'
  let fp : Q → U.complex.stdRealization :=
    Sum.elim (fun y => ⟨p y.1, hpos.mem_realization y.1 y.2⟩) fun q => U.complex.vertex q.1
  have hsingle : ∀ {n : ℕ} {K : AbstractSimplicialComplex (Fin n)} {i : Fin n}
      {s : Finset (Fin n)}, i ∈ s → (K.vertex i : Fin n → ℝ) ∈ closedFace s :=
    fun {n K i s} hi => by
      rw [coe_vertex]
      exact single_mem_closedFace hi
  -- the faces and the images of the points
  have hfaces : ∀ q : Q, ∃ s ∈ U.faces, ∃ s' ∈ U'.faces, fa q ∈ s ∧ fa' q ∈ s' ∧
      (fp q : Fin U.numVertices → ℝ) ∈ closedFace s ∧
        (cc (fp q) : Fin U'.numVertices → ℝ) ∈ closedFace s' := by
    rintro (y | q)
    · refine ⟨_, support_mem_faces (hpos.mem_realization y.1 y.2), _,
        support_mem_faces (g.mapsTo (hpos.mem_realization y.1 y.2)), ha₂ y, ha₂' y,
        hsupp y.2 (hpos.car_eq y.1 y.2).le, ?_⟩
      rw [hcc]
      exact hsupp' y.2 (hpos.car'_eq y.1 y.2).le
    · refine ⟨{q.1}, U.singleton_mem _, {b' q}, U'.singleton_mem _, Finset.mem_singleton_self _,
        Finset.mem_singleton_self _, hsingle (Finset.mem_singleton_self _), ?_⟩
      show (cc (U.complex.vertex q.1) : Fin U'.numVertices → ℝ) ∈ _
      rw [hcb' q]
      exact hsingle (Finset.mem_singleton_self _)
  obtain ⟨l₁, hl₁, hone₁⟩ := exists_gauge_edgeDegree_of_homotopy φ (T := T) (T' := U)
    H₁.toHomotopy h γU γ fa (ρ ∘ fa) fp fun q => by
      obtain ⟨s, hs, -, -, h1, -, h2, -⟩ := hfaces q
      exact ⟨s, hs, _, (hρ s hs).1, h1, Finset.mem_image_of_mem ρ h1, h2, (hρ s hs).2 _ h2⟩
  obtain ⟨l₂, hl₂, hone₂⟩ := exists_gauge_edgeDegree_of_homotopy φ (T := T') (T' := U)
    (c := r'.comp cc) H₂.toHomotopy h γU γ' fa (ρ' ∘ fa') fp fun q => by
      obtain ⟨s, hs, s', hs', h1, h1', h2, h2'⟩ := hfaces q
      exact ⟨s, hs, _, (hρ' s' hs').1, h1, Finset.mem_image_of_mem ρ' h1', h2,
        (hρ' s' hs').2 _ h2'⟩
  have hq₁ : ∀ q, l₁ (Sum.inr q) = 1 := fun q => by
    have e : U.vertex q.1 = T.vertex (ρ q.1) := by
      have := H₁.eq_fst 1 (show U.complex.vertex q.1 ∈ U.toHomeomorph ⁻¹' B from hPB q.1 q.2)
      exact (((H₁.apply_one _).symm.trans this).symm).trans
        (congrArg T.toHomeomorph (hrv q.1))
    rw [hone₁ (Sum.inr q) e rfl (hrv q.1)
      fun t => H₁.eq_fst t (show U.complex.vertex q.1 ∈ U.toHomeomorph ⁻¹' B from hPB q.1 q.2)]
    refine inv_eq_one.2 (Eq.trans ?_ (holonomy_refl φ h (γ (ρ q.1))))
    show holonomy φ h (γU q.1) (γ (ρ q.1)) _ = _
    rw [hγU q.1 e]
    exact holonomy_cast_left φ h e rfl (γ (ρ q.1)) _
  have hq₂ : ∀ q, l₂ (Sum.inr q) = 1 := fun q => by
    have e : U.vertex q.1 = T.vertex (ρ q.1) := by
      have := H₁.eq_fst 1 (show U.complex.vertex q.1 ∈ U.toHomeomorph ⁻¹' B from hPB q.1 q.2)
      exact (((H₁.apply_one _).symm.trans this).symm).trans
        (congrArg T.toHomeomorph (hrv q.1))
    obtain ⟨e', hhol⟩ := hγ q.1 (b' q) q.2 (hb' q)
    have hc : (r'.comp cc) (U.complex.vertex q.1) = T'.complex.vertex (ρ' (b' q)) := by
      show r' (cc _) = _
      rw [hcb' q]
      exact hfix (hρ' _ (U'.singleton_mem _)).2
    rw [hone₂ (Sum.inr q) (e.trans e') rfl hc
      fun t => H₂.eq_fst t (show U.complex.vertex q.1 ∈ U.toHomeomorph ⁻¹' B from hPB q.1 q.2)]
    refine inv_eq_one.2 ((Eq.trans ?_ hhol))
    show holonomy φ h (γU q.1) (γ' (ρ' (b' q))) _ = _
    rw [hγU q.1 e]
    exact holonomy_cast_left φ h e e' (γ (ρ q.1)) _
  let l : V → G := fun z => if hz : z ∈ vertexSet A then
    l₂ (Sum.inl ⟨z, hz⟩) * (l₁ (Sum.inl ⟨z, hz⟩))⁻¹ else 1
  refine ⟨l, fun z hz hzP => ?_, fun y z hyz => ?_⟩
  · have hag := hagree _ (hpos.mem_realization z hz) (Or.inl (hpos.car_eq z hz ▸ hzP))
    rw [← hpos.car_eq z hz, ← hpos.car'_eq z hz] at hag
    let qy : Q := Sum.inl ⟨z, hz⟩
    have haP : θ (a ⟨z, hz⟩) ∈ P := by
      rw [ha]
      refine hzP (hgch _ ?_)
      rw [hpos.car_eq z hz]
      exact ⟨_, Finset.mem_image_of_mem θ (ha₂ ⟨z, hz⟩)⟩
    let qv : Q := Sum.inr ⟨a ⟨z, hz⟩, haP⟩
    have hbv : b' ⟨a ⟨z, hz⟩, haP⟩ = a' ⟨z, hz⟩ := θ'.injective <| by
      rw [hb', ha, ha', hag]
    set s := Finset.univ.filter (p z · ≠ 0)
    set s' := Finset.univ.filter (g.toFun (p z) · ≠ 0)
    have hs : s ∈ U.faces := support_mem_faces (hpos.mem_realization z hz)
    have hs' : s' ∈ U'.faces := support_mem_faces (g.mapsTo (hpos.mem_realization z hz))
    have hps : p z ∈ closedFace s := hsupp hz (hpos.car_eq z hz).le
    have hseg : ∀ w : U.complex.stdRealization,
        (w : Fin U.numVertices → ℝ) ∈ segment ℝ (U.complex.vertex (a ⟨z, hz⟩) :
          Fin U.numVertices → ℝ) (p z) → (w : Fin U.numVertices → ℝ) ∈ closedFace s :=
      fun w hw => (convex_closedFace s).segment_subset (hsingle (ha₂ ⟨z, hz⟩)) hps hw
    have h1 := hl₁ qv qy ⟨s, hs, _, (hρ s hs).1, ⟨ha₂ _, ha₂ _⟩,
      ⟨Finset.mem_image_of_mem ρ (ha₂ _), Finset.mem_image_of_mem ρ (ha₂ _)⟩,
      ⟨hsingle (ha₂ _), hps⟩, fun w hw => (hρ s hs).2 w (hseg w hw)⟩
    have h2 := hl₂ qv qy ⟨s, hs, _, (hρ' s' hs').1, ⟨ha₂ _, ha₂ _⟩,
      ⟨Finset.mem_image_of_mem ρ' (show fa' qv ∈ s' from (show fa' qv = _ from hbv) ▸ ha₂' _),
        Finset.mem_image_of_mem ρ' (ha₂' _)⟩, ⟨hsingle (ha₂ _), hps⟩, fun w hw => by
        refine (hρ' s' hs').2 _ ?_
        -- the image of a point with carrier in `P` keeps the names
        have hw' := hseg w hw
        have hsub : (Finset.univ.filter ((w : Fin U.numVertices → ℝ) · ≠ 0)).image θ ⊆ car z := by
          rw [hpos.car_eq z hz]
          exact Finset.image_subset_image fun i hi => by_contra fun hn =>
            (Finset.mem_filter.1 hi).2 (hw'.2 i hn)
        have := hagree _ w.2 (Or.inl (hsub.trans hzP))
        refine ⟨realization_subset_stdSimplex _ (cc w).2, fun i hi => by_contra fun hn => ?_⟩
        rw [hcc] at hn
        have hm := hsub (this.symm ▸ Finset.mem_image_of_mem θ'
          (Finset.mem_filter.2 ⟨Finset.mem_univ i, hn⟩))
        rw [hag, hpos.car'_eq z hz] at hm
        exact hi (θ'.injective.mem_finset_image.1 hm)⟩
    simp only [qv, qy, fa, fa', Function.comp_apply, Sum.elim_inl, Sum.elim_inr, hbv,
      edgeDegree_self, mul_one, hq₁, hq₂, inv_one] at h1 h2
    simp only [l, dif_pos hz, ← h1, ← h2, inv_one, mul_one]
  · have hy : y ∈ vertexSet A := hAfin.subset_vertexSet hyz (Finset.mem_insert_self y _)
    have hz : z ∈ vertexSet A :=
      hAfin.subset_vertexSet hyz (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
    obtain ⟨F, hF, heF⟩ := hpos.carried _ hyz
    obtain ⟨F', hF', heF'⟩ := hpos.carried' _ hyz
    have hsubF : ∀ w ∈ ({y, z} : Finset V), car w ⊆ F.image θ := fun w hw =>
      (show F.image θ = _ from heF).symm ▸ Finset.subset_biUnion_of_mem car hw
    have hsubF' : ∀ w ∈ ({y, z} : Finset V), car' w ⊆ F'.image θ' := fun w hw =>
      (show F'.image θ' = _ from heF').symm ▸ Finset.subset_biUnion_of_mem car' hw
    have hmem : ∀ w (hw : w ∈ ({y, z} : Finset V)) (hwA : w ∈ vertexSet A),
        a ⟨w, hwA⟩ ∈ F ∧ a' ⟨w, hwA⟩ ∈ F' := fun w hw hwA => by
      refine ⟨θ.injective.mem_finset_image.1 ?_, θ'.injective.mem_finset_image.1 ?_⟩
      · rw [ha]
        exact hsubF w hw (hgch _ (hpos.car_eq w hwA ▸
          ⟨_, Finset.mem_image_of_mem θ (ha₂ ⟨w, hwA⟩)⟩))
      · rw [ha']
        exact hsubF' w hw (hgch _ (hpos.car'_eq w hwA ▸
          ⟨_, Finset.mem_image_of_mem θ' (ha₂' ⟨w, hwA⟩)⟩))
    have hy₀ := Finset.mem_insert_self y ({z} : Finset V)
    have hz₀ : z ∈ ({y, z} : Finset V) := Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
    have hFne : F.Nonempty := ⟨_, (hmem y hy₀ hy).1⟩
    have hFne' : F'.Nonempty := ⟨_, (hmem y hy₀ hy).2⟩
    have hFf : F ∈ U.faces := hF.resolve_left hFne.ne_empty
    have hFf' : F' ∈ U'.faces := hF'.resolve_left hFne'.ne_empty
    have hpy := hsupp hy (hsubF y hy₀)
    have hpz := hsupp hz (hsubF z hz₀)
    have h1 := hl₁ (Sum.inl ⟨y, hy⟩) (Sum.inl ⟨z, hz⟩) ⟨F, hFf, _, (hρ F hFf).1,
      ⟨(hmem y hy₀ hy).1, (hmem z hz₀ hz).1⟩,
      ⟨Finset.mem_image_of_mem ρ (hmem y hy₀ hy).1, Finset.mem_image_of_mem ρ (hmem z hz₀ hz).1⟩,
      ⟨hpy, hpz⟩, fun w hw => (hρ F hFf).2 w ((convex_closedFace F).segment_subset hpy hpz hw)⟩
    have h2 := hl₂ (Sum.inl ⟨y, hy⟩) (Sum.inl ⟨z, hz⟩) ⟨F, hFf, _, (hρ' F' hFf').1,
      ⟨(hmem y hy₀ hy).1, (hmem z hz₀ hz).1⟩,
      ⟨Finset.mem_image_of_mem ρ' (hmem y hy₀ hy).2,
        Finset.mem_image_of_mem ρ' (hmem z hz₀ hz).2⟩, ⟨hpy, hpz⟩, fun w hw => by
        refine (hρ' F' hFf').2 _ ?_
        obtain ⟨u, v, hu, hv, huv, hw'⟩ := hw
        let c : V → ℝ := fun q => (if q = y then u else 0) + if q = z then v else 0
        have hsum : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (f : V → E),
            ∑ q ∈ ({y, z} : Finset V), c q • f q = u • f y + v • f z := fun f => by
          simp [c, add_smul, ite_smul, Finset.sum_add_distrib]
        have hlin := hpos.linear _ hyz c
          (fun q _ => add_nonneg (by split_ifs <;> simp [hu]) (by split_ifs <;> simp [hv]))
          (by simp [c, Finset.sum_add_distrib, huv])
        rw [hsum, hsum, show u • p y + v • p z = (w : Fin U.numVertices → ℝ) from hw'] at hlin
        rw [hcc, hlin]
        exact convex_closedFace _ (hsupp' hy (hsubF' y hy₀)) (hsupp' hz (hsubF' z hz₀)) hu hv huv⟩
    simp only [fa, fa', Function.comp_apply, Sum.elim_inl] at h1 h2
    rw [← ha' ⟨y, hy⟩, ← ha' ⟨z, hz⟩, ← ha ⟨y, hy⟩, ← ha ⟨z, hz⟩, hD _ _ ?_, hD' _ _ ?_, h1, h2]
    · simp only [l, dif_pos hy, dif_pos hz]
      group
    · exact U'.down_closed _ hFf' _ (Finset.insert_subset (hmem y hy₀ hy).2
        (Finset.singleton_subset_iff.2 (hmem z hz₀ hz).2)) (Finset.insert_nonempty _ _)
    · exact U.down_closed _ hFf _ (Finset.insert_subset (hmem y hy₀ hy).1
        (Finset.singleton_subset_iff.2 (hmem z hz₀ hz).1)) (Finset.insert_nonempty _ _)

end DefectTQFT
