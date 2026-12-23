/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Existence.C1Maps
import Canon.Bridge.Proofs.StateSum.FourManifold.Existence.Smooth.CutAlong
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Realization
import Canon.Triangulation.Basic

/-!
# The staircase layer between a triangulation and a subdivided copy

Let `q` map the product of the realisation of a complex on ordered vertices with the unit
interval into a manifold, regularly on each prism, and let a complex triangulate the complement
of the levels below `s`, with a linear map that recovers the coordinates of the points at the
level `s`.  Then the joins of the simplices at the bottom with the simplices at the level `s`
that lie over them in the order of the vertices fill the layer: together they triangulate the
whole manifold, with the bottom not subdivided.

## Main results

* `Canon.exists_staircaseComplex`
-/

open Set Filter Geometry Metric Function AbstractSimplicialComplex
open scoped Manifold Topology

noncomputable section

namespace Canon

/-- A mass function is cut, at a given mass, into a part supported below and a part supported
above. -/
theorem exists_staircase_split {N : ℕ} {y : Fin N → ℝ} (hy : y ∈ stdSimplex ℝ (Fin N)) {c : ℝ}
    (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    ∃ z w : Fin N → ℝ, z + w = y ∧ (∀ a, 0 ≤ z a) ∧ (∀ a, 0 ≤ w a) ∧ ∑ a, z a = c ∧
      ∀ a b, z a ≠ 0 → w b ≠ 0 → a ≤ b := by
  classical
  let g : ℕ → ℝ := fun k => ∑ b ∈ (Finset.univ.filter fun b : Fin N => (b : ℕ) < k), y b
  have hmono : Monotone g := fun i j hij => Finset.sum_le_sum_of_subset_of_nonneg
    (fun b hb => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hb).2.trans_le hij⟩)
    fun b _ _ => hy.1 b
  have hstep : ∀ a : Fin N, g (a + 1) = g a + y a := fun a => by
    have h : (Finset.univ.filter fun b : Fin N => (b : ℕ) < a + 1) =
        insert a (Finset.univ.filter fun b : Fin N => (b : ℕ) < a) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    simp only [g, h, Finset.sum_insert (by simp : a ∉ Finset.univ.filter fun b : Fin N =>
      (b : ℕ) < a)]
    ring
  let z : Fin N → ℝ := fun a => min (g (a + 1)) c - min (g a) c
  refine ⟨z, y - z, by simp, fun a => sub_nonneg.2 (min_le_min_right _ (hmono (Nat.le_succ _))),
    fun a => ?_, ?_, fun a b ha hb => ?_⟩
  · have := hy.1 a
    simp only [Pi.sub_apply, z, hstep]
    rcases min_cases (g a + y a) c with h | h <;> rcases min_cases (g a) c with h' | h' <;>
      linarith
  · have hN : g N = 1 := by
      rw [← hy.2]
      exact Finset.sum_congr (Finset.filter_true_of_mem fun b _ => b.2) fun _ _ => rfl
    rw [Fin.sum_univ_eq_sum_range fun k => min (g (k + 1)) c - min (g k) c, Finset.sum_range_sub
      fun k => min (g k) c]
    simp [g, hN, hc, hc1]
  · by_contra hlt
    rw [not_le] at hlt
    have h1 : g (b + 1) ≤ g a := hmono (Fin.lt_def.1 hlt)
    have hga : g a < c := by
      by_contra h
      rw [not_lt] at h
      exact ha (by simp only [z]; rw [min_eq_right (h.trans (hmono (Nat.le_succ _))),
        min_eq_right h, sub_self])
    refine hb ?_
    simp only [Pi.sub_apply, z]
    rw [min_eq_left (h1.trans hga.le),
      min_eq_left ((hmono (Nat.le_succ _)).trans (h1.trans hga.le)),
      hstep]
    ring

/-- The two parts of a mass function cut at a given mass, one supported below the other, are
unique. -/
theorem staircase_unique {N : ℕ} {z w z' w' : Fin N → ℝ} (hz : ∀ a, 0 ≤ z a) (hw : ∀ a, 0 ≤ w a)
    (hz' : ∀ a, 0 ≤ z' a) (hw' : ∀ a, 0 ≤ w' a) (hadd : z + w = z' + w')
    (hsum : ∑ a, z a = ∑ a, z' a) (hord : ∀ a b, z a ≠ 0 → w b ≠ 0 → a ≤ b)
    (hord' : ∀ a b, z' a ≠ 0 → w' b ≠ 0 → a ≤ b) : z = z' ∧ w = w' := by
  have hzz : z = z' := by
    by_contra hne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    obtain ⟨a, ha⟩ : ∃ a, z' a < z a := by
      by_contra! h
      exact hi ((Finset.sum_eq_sum_iff_of_le fun j _ => h j).1 hsum i (Finset.mem_univ i))
    obtain ⟨b, hb⟩ : ∃ b, z b < z' b := by
      by_contra! h
      exact hi ((Finset.sum_eq_sum_iff_of_le fun j _ => h j).1 hsum.symm i (Finset.mem_univ i)).symm
    have hab := congrFun hadd a
    have hbb := congrFun hadd b
    simp only [Pi.add_apply] at hab hbb
    have hle : a ≤ b := hord a b ((hz' a).trans_lt ha).ne' (by linarith [hw' b])
    have hle' : b ≤ a := hord' b a ((hz b).trans_lt hb).ne' (by linarith [hw a])
    rw [le_antisymm hle hle'] at ha
    linarith
  exact ⟨hzz, add_left_cancel (hzz ▸ hadd)⟩

/-- The hull of a unit simplex times the two ends of the unit interval is the prism. -/
theorem convexHull_prism {N : ℕ} (t : Finset (Fin N)) :
    convexHull ℝ (((t.map unitVertex) ×ˢ ({0, 1} : Finset ℝ) : Finset ((Fin N → ℝ) × ℝ)) :
      Set ((Fin N → ℝ) × ℝ)) = closedFace t ×ˢ Icc (0 : ℝ) 1 := by
  rw [Finset.coe_product, convexHull_prod, convexHull_map_unitVertex, Finset.coe_pair,
    convexHull_pair, segment_eq_Icc zero_le_one]
  rfl

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The layer between a triangulated bottom and a complex above it is filled by staircase
joins, and the bottom is a full subcomplex. -/
theorem exists_staircaseComplex {N : ℕ} (Δ : AbstractSimplicialComplex (Fin N))
    {q : (Fin N → ℝ) × ℝ → M} (hq : InjOn q (Δ.stdRealization ×ˢ Icc 0 1))
    (hreg : ∀ t ∈ Δ.faces, IsC1On I q ((t.map unitVertex) ×ˢ ({0, 1} : Finset ℝ)))
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) {K₃ : SimplicialComplex ℝ G} {h₃ : G → M}
    (hfin : K₃.faces.Finite) (hinj : InjOn h₃ K₃.space)
    (hreg₃ : ∀ r ∈ K₃.faces, IsC1On I h₃ r)
    (himg : h₃ '' K₃.space = (q '' (Δ.stdRealization ×ˢ Ico 0 s))ᶜ)
    (π : G →L[ℝ] (Fin N → ℝ) × ℝ)
    (hπ : ∀ y ∈ K₃.space, ∀ x ∈ Δ.stdRealization, h₃ y = q (x, s) → π y = (x, s))
    (hcut : IsCutAlong K₃ h₃ (q '' (Δ.stdRealization ×ˢ {s}))) :
    ∃ (K₄ : SimplicialComplex ℝ ((Fin N → ℝ) × G × ℝ)) (h₄ : (Fin N → ℝ) × G × ℝ → M),
      K₄.faces.Finite ∧ InjOn h₄ K₄.space ∧ h₄ '' K₄.space = univ ∧
        (∀ σ ∈ K₄.faces, IsC1On I h₄ σ) ∧
        (∀ u, u.map ⟨fun a => (Pi.single a 1, 0, 0),
          fun _ _ h => unitVertex.injective (congrArg Prod.fst h)⟩ ∈ K₄.faces ↔ u ∈ Δ.faces) ∧
        ∀ y ∈ Δ.stdRealization, h₄ (y, 0, 0) = q (y, 0) := by
  classical
  set R := Δ.stdRealization
  set eb : Fin N ↪ (Fin N → ℝ) × G × ℝ := ⟨fun a => (Pi.single a 1, 0, 0),
    fun a b h => unitVertex.injective (congrArg Prod.fst h)⟩
  set et : G ↪ (Fin N → ℝ) × G × ℝ := ⟨fun y => (0, y, 1),
    fun a b h => (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).1⟩
  set A := q '' (R ×ˢ ({s} : Set ℝ))
  have heb : ∀ a, eb a = (Pi.single a 1, 0, 0) := fun _ => rfl
  have het : ∀ y, et y = (0, y, 1) := fun _ => rfl
  let T : Finset G → Finset (Fin N) :=
    fun r => r.biUnion fun v => Finset.univ.filter fun a => (π v).1 a ≠ 0
  let Adm : Finset (Fin N) → Finset G → Prop := fun u r =>
    (r = ∅ ∨ r ∈ K₃.faces) ∧ (u.Nonempty → MapsTo h₃ (convexHull ℝ (r : Set G)) A ∧
      u ∪ T r ∈ Δ.faces ∧ ∀ a ∈ u, ∀ b ∈ T r, a ≤ b)
  have hlevel : ∀ y ∈ K₃.space, h₃ y ∈ A → (π y).2 = s ∧ (π y).1 ∈ R ∧ h₃ y = q ((π y).1, s) := by
    rintro y hy ⟨⟨x, r⟩, ⟨hx, rfl⟩, hxy⟩
    rw [hπ y hy x hx hxy.symm]
    exact ⟨rfl, hx, hxy.symm⟩
  have hdisj : ∀ (u : Finset (Fin N)) (r : Finset G), Disjoint (u.map eb) (r.map et) := by
    intro u r
    refine Finset.disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hp
    obtain ⟨y, -, hy⟩ := Finset.mem_map.1 hp'
    have := (Prod.ext_iff.1 (Prod.ext_iff.1 hy).2).2
    simp [heb, het] at this
  -- the parts of a combination
  have hparts : ∀ (u : Finset (Fin N)) (r : Finset G) (w : (Fin N → ℝ) × G × ℝ → ℝ),
      ∑ p ∈ u.map eb ∪ r.map et, w p = ∑ a ∈ u, w (eb a) + ∑ y ∈ r, w (et y) ∧
      ∑ p ∈ u.map eb ∪ r.map et, w p • p =
        (∑ a ∈ u, w (eb a) • Pi.single a 1, ∑ y ∈ r, w (et y) • y, ∑ y ∈ r, w (et y)) := by
    intro u r w
    rw [Finset.sum_union (hdisj u r), Finset.sum_union (hdisj u r), Finset.sum_map, Finset.sum_map,
      Finset.sum_map, Finset.sum_map]
    refine ⟨rfl, Prod.ext ?_ (Prod.ext ?_ ?_)⟩ <;>
      simp [Prod.fst_sum, Prod.snd_sum, heb, het]
  have hz : ∀ (u : Finset (Fin N)) (c : Fin N → ℝ) (b : Fin N),
      (∑ a ∈ u, c a • (Pi.single a (1 : ℝ) : Fin N → ℝ)) b = if b ∈ u then c b else 0 := by
    intro u c b
    simp [Finset.sum_apply, Pi.single_apply]
  let K₄ : SimplicialComplex ℝ ((Fin N → ℝ) × G × ℝ) :=
    { faces := {σ | σ.Nonempty ∧ ∃ u r, σ = u.map eb ∪ r.map et ∧ Adm u r}
      isRelLowerSet_faces := by
        rintro σ ⟨hne, u, r, rfl, hr, hu⟩
        refine ⟨hne, fun τ hτ hτne => ⟨hτne, u.filter (eb · ∈ τ), r.filter (et · ∈ τ), ?_, ?_, ?_⟩⟩
        · ext p
          constructor
          · intro hp
            rcases Finset.mem_union.1 (hτ hp) with h | h <;>
              obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 h
            · exact Finset.mem_union_left _
                (Finset.mem_map_of_mem eb (Finset.mem_filter.2 ⟨ha, hp⟩))
            · exact Finset.mem_union_right _
                (Finset.mem_map_of_mem et (Finset.mem_filter.2 ⟨ha, hp⟩))
          · intro hp
            rcases Finset.mem_union.1 hp with h | h <;>
              obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 h <;> exact (Finset.mem_filter.1 ha).2
        · rcases (r.filter (et · ∈ τ)).eq_empty_or_nonempty with h | h
          · exact .inl h
          · rcases hr with rfl | hr
            · simp at h
            · exact .inr (K₃.down_closed hr (Finset.filter_subset _ _) h)
        · intro hne'
          obtain ⟨hA, hface, hord⟩ := hu (hne'.mono (Finset.filter_subset _ _))
          have hT : T (r.filter (et · ∈ τ)) ⊆ T r :=
            Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.filter_subset _ _)
          exact ⟨hA.mono_left (convexHull_mono (Finset.coe_subset.2 (Finset.filter_subset _ _))),
            (Δ.isRelLowerSet_faces hface).2
              (Finset.union_subset_union (Finset.filter_subset _ _) hT)
              (hne'.mono Finset.subset_union_left),
            fun a ha b hb => hord a (Finset.mem_filter.1 ha).1 b (hT hb)⟩
      indep := by
        rintro σ ⟨-, u, r, rfl, hr, -⟩
        rw [affineIndependent_iff]
        intro t w hw hw0 i hi
        let w' : (Fin N → ℝ) × G × ℝ → ℝ := fun p =>
          if h : p ∈ u.map eb ∪ r.map et then (if (⟨p, h⟩ : {p // p ∈ u.map eb ∪ r.map et}) ∈ t
            then w ⟨p, h⟩ else 0) else 0
        have hval : ∀ p : {p // p ∈ u.map eb ∪ r.map et},
            w' p = if p ∈ t then w p else 0 := fun p => dif_pos p.2
        have h1 : ∑ p ∈ u.map eb ∪ r.map et, w' p = 0 := by
          rw [← Finset.sum_coe_sort, Finset.sum_congr rfl fun p _ => hval p, Finset.sum_ite_mem,
            Finset.univ_inter]
          exact hw
        have h2 : ∑ p ∈ u.map eb ∪ r.map et, w' p • p = 0 := by
          rw [← Finset.sum_coe_sort, Finset.sum_congr rfl fun p _ => by rw [hval p, ite_smul,
            zero_smul], Finset.sum_ite_mem, Finset.univ_inter]
          exact hw0
        rw [(hparts u r w').1] at h1
        rw [(hparts u r w').2] at h2
        obtain ⟨hu0, hr0, hl0⟩ : _ ∧ _ ∧ _ :=
          ⟨congrArg Prod.fst h2, congrArg (Prod.fst ∘ Prod.snd) h2,
            congrArg (Prod.snd ∘ Prod.snd) h2⟩
        suffices hall : ∀ p ∈ u.map eb ∪ r.map et, w' p = 0 by
          have := hall i i.2
          rwa [hval i, if_pos hi] at this
        intro p hp
        rcases Finset.mem_union.1 hp with h | h <;> obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 h
        · simpa [hz, ha] using congrFun hu0 a
        · rcases hr with rfl | hr
          · simp at ha
          · exact (K₃.indep hr).eq_zero_of_sum_eq_zero_subtype (w := fun y => w' (et y)) hl0 hr0
              a ha
      inter_subset_convexHull := by
        rintro σ σ' ⟨-, u, r, rfl, hr, -⟩ ⟨-, u', r', rfl, hr', -⟩ ξ ⟨hξ, hξ'⟩
        obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hξ
        obtain ⟨v, hv, hv1, hwv⟩ := Finset.mem_convexHull'.1 hξ'
        rw [(hparts u' r' v).2, (hparts u r w).2] at hwv
        have huu : ∀ a ∈ u, a ∉ u' → w (eb a) = 0 := fun a ha ha' => by
          simpa [hz, ha, ha'] using (congrFun (congrArg Prod.fst hwv) a).symm
        have hrr : ∀ y ∈ r, y ∉ r' → w (et y) = 0 := by
          intro y hy hy'
          have hl : ∑ y ∈ r', v (et y) = ∑ y ∈ r, w (et y) :=
            congrArg (Prod.snd ∘ Prod.snd) hwv
          have hx : ∑ y ∈ r', v (et y) • y = ∑ y ∈ r, w (et y) • y :=
            congrArg (Prod.fst ∘ Prod.snd) hwv
          have hwn : ∀ b ∈ r, 0 ≤ w (et b) := fun b hb =>
            hw _ (Finset.mem_union_right _ (Finset.mem_map_of_mem et hb))
          have hvn : ∀ b ∈ r', 0 ≤ v (et b) := fun b hb =>
            hv _ (Finset.mem_union_right _ (Finset.mem_map_of_mem et hb))
          set l := ∑ y ∈ r, w (et y) with hldef
          rcases eq_or_ne l 0 with h0 | h0
          · exact (Finset.sum_eq_zero_iff_of_nonneg hwn).1 h0 y hy
          have hl0 : 0 < l := lt_of_le_of_ne (Finset.sum_nonneg hwn) h0.symm
          have hrf : r ∈ K₃.faces := hr.resolve_left (Finset.ne_empty_of_mem hy)
          have hrf' : r' ∈ K₃.faces := hr'.resolve_left fun h => h0 (by
            rw [← hl, h, Finset.sum_empty])
          have e1 := bary_eq hrf (w := fun b => l⁻¹ * w (et b))
            (fun b hb => mul_nonneg (by positivity) (hwn b hb))
            (by rw [← Finset.mul_sum, ← hldef, inv_mul_cancel₀ h0]) y
          have e2 := bary_eq hrf' (w := fun b => l⁻¹ * v (et b))
            (fun b hb => mul_nonneg (by positivity) (hvn b hb))
            (by rw [← Finset.mul_sum, hl, inv_mul_cancel₀ h0]) y
          simp only [mul_smul, ← Finset.smul_sum, hx, if_neg hy'] at e2
          simp only [mul_smul, ← Finset.smul_sum, if_pos hy] at e1
          exact (mul_eq_zero.1 (e1.symm.trans e2)).resolve_left (inv_ne_zero h0)
        set I₀ := (u.map eb ∪ r.map et) ∩ (u'.map eb ∪ r'.map et)
        have hout : ∀ p ∈ u.map eb ∪ r.map et, p ∉ I₀ → w p = 0 := by
          intro p hp hp'
          rcases Finset.mem_union.1 hp with h | h <;> obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 h
          · exact huu a ha fun h' => hp' (Finset.mem_inter.2
              ⟨hp, Finset.mem_union_left _ (Finset.mem_map_of_mem eb h')⟩)
          · exact hrr a ha fun h' => hp' (Finset.mem_inter.2
              ⟨hp, Finset.mem_union_right _ (Finset.mem_map_of_mem et h')⟩)
        rw [← Finset.coe_inter]
        refine Finset.mem_convexHull'.2 ⟨w, fun p hp => hw p (Finset.mem_inter.1 hp).1, ?_, ?_⟩
        · rw [Finset.sum_subset Finset.inter_subset_left hout, hw1]
        · exact Finset.sum_subset Finset.inter_subset_left fun p hp hp' => by
            rw [hout p hp hp', zero_smul] }
  -- the affine map of the layer
  let Λ : (Fin N → ℝ) × G × ℝ →L[ℝ] (Fin N → ℝ) × ℝ :=
    (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (G × ℝ) +
      (ContinuousLinearMap.fst ℝ (Fin N → ℝ) ℝ).comp (π.comp
        ((ContinuousLinearMap.fst ℝ G ℝ).comp
          (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (G × ℝ))))).prod
      (s • (ContinuousLinearMap.snd ℝ G ℝ).comp (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (G × ℝ)))
  have hΛ : ∀ ξ, Λ ξ = (ξ.1 + (π ξ.2.1).1, s * ξ.2.2) := fun ξ => rfl
  let h₄ : (Fin N → ℝ) × G × ℝ → M := fun ξ => if ξ.2.2 = 1 then h₃ ξ.2.1 else q (Λ ξ)
  -- the coordinates of a point of a join
  have key : ∀ u r, u.Nonempty → Adm u r →
      ∀ ξ ∈ convexHull ℝ ((u.map eb ∪ r.map et : Finset _) : Set ((Fin N → ℝ) × G × ℝ)),
      (∀ a, 0 ≤ ξ.1 a) ∧ (∀ a, 0 ≤ (π ξ.2.1).1 a) ∧ (∀ a, ξ.1 a ≠ 0 → a ∈ u) ∧
        (∀ a, (π ξ.2.1).1 a ≠ 0 → a ∈ T r) ∧ ∑ a, ξ.1 a = 1 - ξ.2.2 ∧
        ξ.2.2 ∈ Icc (0 : ℝ) 1 ∧ Λ ξ ∈ closedFace (u ∪ T r) ×ˢ Icc (0 : ℝ) s ∧
        (ξ.2.2 = 0 → ξ.2.1 = 0) ∧ (0 < ξ.2.2 → ξ.2.2⁻¹ • ξ.2.1 ∈ K₃.space ∧
          h₃ (ξ.2.2⁻¹ • ξ.2.1) = q (ξ.2.2⁻¹ • (π ξ.2.1).1, s)) := by
    rintro u r hu ⟨hr, hadm⟩ ξ hξ
    obtain ⟨hA, hface, -⟩ := hadm hu
    obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hξ
    rw [(hparts u r w).1] at hw1
    rw [(hparts u r w).2]
    have hwu : ∀ a ∈ u, 0 ≤ w (eb a) := fun a ha =>
      hw _ (Finset.mem_union_left _ (Finset.mem_map_of_mem eb ha))
    have hwr : ∀ y ∈ r, 0 ≤ w (et y) := fun y hy =>
      hw _ (Finset.mem_union_right _ (Finset.mem_map_of_mem et hy))
    have hv : ∀ y ∈ r, y ∈ K₃.space ∧ (π y).1 ∈ R := fun y hy => by
      have hrf := hr.resolve_left (Finset.ne_empty_of_mem hy)
      have hyh : y ∈ convexHull ℝ (r : Set G) := subset_convexHull ℝ _ hy
      exact ⟨K₃.convexHull_subset_space hrf hyh,
        (hlevel y (K₃.convexHull_subset_space hrf hyh) (hA hyh)).2.1⟩
    have hR : ∀ x ∈ R, (∀ a, 0 ≤ x a) ∧ ∑ a, x a = 1 := fun x hx => by
      obtain ⟨t, -, hxt⟩ := mem_iUnion₂.1 hx
      exact ⟨hxt.1.1, hxt.1.2⟩
    have hπx : (π (∑ y ∈ r, w (et y) • y)).1 = ∑ y ∈ r, w (et y) • (π y).1 := by
      simp [map_sum, map_smul, Prod.fst_sum]
    set l := ∑ y ∈ r, w (et y) with hl
    have hz1 : ∀ a, 0 ≤ (∑ b ∈ u, w (eb b) • (Pi.single b (1 : ℝ) : Fin N → ℝ)) a := fun a => by
      rw [hz]; split_ifs with h
      exacts [hwu a h, le_rfl]
    have hz2 : ∀ a, 0 ≤ (π (∑ y ∈ r, w (et y) • y)).1 a := fun a => by
      rw [hπx, Finset.sum_apply]
      exact Finset.sum_nonneg fun y hy => mul_nonneg (hwr y hy) ((hR _ (hv y hy).2).1 a)
    have hs1 : ∀ a, (∑ b ∈ u, w (eb b) • (Pi.single b (1 : ℝ) : Fin N → ℝ)) a ≠ 0 → a ∈ u :=
      fun a ha => by_contra fun h => ha (by rw [hz, if_neg h])
    have hs2 : ∀ a, (π (∑ y ∈ r, w (et y) • y)).1 a ≠ 0 → a ∈ T r := fun a ha => by
      rw [hπx, Finset.sum_apply] at ha
      obtain ⟨y, hy, hya⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
      exact Finset.mem_biUnion.2 ⟨y, hy, Finset.mem_filter.2 ⟨Finset.mem_univ a,
        fun h => hya (by simp [h])⟩⟩
    have hsum : ∑ a, (∑ b ∈ u, w (eb b) • (Pi.single b (1 : ℝ) : Fin N → ℝ)) a = 1 - l := by
      simp only [hz, Finset.sum_ite_mem, Finset.univ_inter]
      linarith
    have hl01 : l ∈ Icc (0 : ℝ) 1 :=
      ⟨Finset.sum_nonneg hwr, by linarith [Finset.sum_nonneg hwu]⟩
    refine ⟨hz1, hz2, hs1, hs2, hsum, hl01, ⟨⟨⟨fun a => add_nonneg (hz1 a) (hz2 a), ?_⟩,
      fun a ha => ?_⟩, mul_nonneg hs₀.le hl01.1, mul_le_of_le_one_right hs₀.le hl01.2⟩,
      fun h0 => Finset.sum_eq_zero fun y hy => ?_, fun hl0 => ?_⟩
    · simp only [hΛ, Pi.add_apply, Finset.sum_add_distrib, hsum]
      rw [hπx]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm, Finset.sum_congr rfl fun y hy => by
        rw [← Finset.mul_sum, (hR _ (hv y hy).2).2, mul_one]]
      rw [← hl]
      ring
    · simp only [hΛ, Pi.add_apply]
      rw [not_not.1 (mt (hs1 a) fun h => ha (Finset.mem_union_left _ h)),
        not_not.1 (mt (hs2 a) fun h => ha (Finset.mem_union_right _ h)), add_zero]
    · rw [(Finset.sum_eq_zero_iff_of_nonneg hwr).1 h0 y hy, zero_smul]
    · have hmem : l⁻¹ • ∑ y ∈ r, w (et y) • y ∈ convexHull ℝ (r : Set G) := by
        refine Finset.mem_convexHull'.2 ⟨fun y => l⁻¹ * w (et y),
          fun y hy => mul_nonneg (by positivity) (hwr y hy),
          by rw [← Finset.mul_sum, ← hl, inv_mul_cancel₀ hl0.ne'], ?_⟩
        simp [Finset.smul_sum, mul_smul]
      have hrf : r ∈ K₃.faces := hr.resolve_left fun h => hl0.ne' (by simp [hl, h])
      refine ⟨K₃.convexHull_subset_space hrf hmem, ?_⟩
      rw [(hlevel _ (K₃.convexHull_subset_space hrf hmem) (hA hmem)).2.2, map_smul, Prod.smul_fst]
  have hRmem : ∀ t ∈ Δ.faces, closedFace t ⊆ R := fun t ht x hx => mem_iUnion₂.2 ⟨t, ht, hx⟩
  have htop : ∀ u r, Adm u r →
      ∀ ξ ∈ convexHull ℝ ((u.map eb ∪ r.map et : Finset _) : Set ((Fin N → ℝ) × G × ℝ)),
      ξ.2.2 = 1 → ξ.1 = 0 ∧ ξ.2.1 ∈ K₃.space := by
    rintro u r ⟨hr, -⟩ ξ hξ hone
    obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hξ
    rw [(hparts u r w).1] at hw1
    rw [(hparts u r w).2] at hone ⊢
    have hwu : ∀ a ∈ u, w (eb a) = 0 := by
      refine (Finset.sum_eq_zero_iff_of_nonneg fun a ha =>
        hw _ (Finset.mem_union_left _ (Finset.mem_map_of_mem eb ha))).1 ?_
      simp only at hone
      linarith
    have hrf : r ∈ K₃.faces := hr.resolve_left fun h => by simp [h] at hone
    exact ⟨Finset.sum_eq_zero fun a ha => by rw [hwu a ha, zero_smul],
      K₃.convexHull_subset_space hrf (Finset.mem_convexHull'.2 ⟨fun y => w (et y),
        fun y hy => hw _ (Finset.mem_union_right _ (Finset.mem_map_of_mem et hy)), hone, rfl⟩)⟩
  have hempty : ∀ r, Adm ∅ r →
      ∀ ξ ∈ convexHull ℝ ((r.map et : Finset _) : Set ((Fin N → ℝ) × G × ℝ)),
      ξ.1 = 0 ∧ ξ.2.2 = 1 ∧ ξ.2.1 ∈ convexHull ℝ (r : Set G) := by
    intro r _ ξ hξ
    obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hξ
    have h := (hparts ∅ r w).2
    rw [Finset.map_empty, Finset.empty_union] at h
    rw [h, Finset.sum_empty]
    rw [Finset.sum_map] at hw1
    exact ⟨rfl, hw1, Finset.mem_convexHull'.2 ⟨fun y => w (et y),
      fun y hy => hw _ (Finset.mem_map_of_mem et hy), hw1, rfl⟩⟩
  have hsame : ∀ u r u' r', u.Nonempty → Adm u r → u'.Nonempty → Adm u' r' →
      ∀ ξ ∈ convexHull ℝ ((u.map eb ∪ r.map et : Finset _) : Set ((Fin N → ℝ) × G × ℝ)),
      ∀ η ∈ convexHull ℝ ((u'.map eb ∪ r'.map et : Finset _) : Set ((Fin N → ℝ) × G × ℝ)),
      Λ ξ = Λ η → ξ = η := by
    intro u r u' r' hu hur hu' hur' ξ hξ η hη h
    obtain ⟨p1, p2, p3, p4, p5, p6, -, p8, p9⟩ := key u r hu hur ξ hξ
    obtain ⟨q1, q2, q3, q4, q5, -, -, q8, q9⟩ := key u' r' hu' hur' η hη
    rw [hΛ, hΛ] at h
    obtain ⟨hadd, hlev⟩ := Prod.ext_iff.1 h
    have hl : ξ.2.2 = η.2.2 := mul_left_cancel₀ hs₀.ne' hlev
    obtain ⟨hzeq, hweq⟩ := staircase_unique p1 p2 q1 q2 hadd (by rw [p5, q5, hl])
      (fun a b ha hb => (hur.2 hu).2.2 a (p3 a ha) b (p4 b hb))
      (fun a b ha hb => (hur'.2 hu').2.2 a (q3 a ha) b (q4 b hb))
    refine Prod.ext hzeq (Prod.ext ?_ hl)
    rcases p6.1.eq_or_lt with h0 | h0
    · rw [p8 h0.symm, q8 (hl ▸ h0.symm)]
    · obtain ⟨a1, a2⟩ := p9 h0
      obtain ⟨b1, b2⟩ := q9 (hl ▸ h0)
      rw [← hl] at b1 b2
      rw [← hweq] at b2
      exact smul_right_injective G (inv_ne_zero h0.ne') (hinj a1 b1 (a2.trans b2.symm))
  -- the map on a join with a nonempty bottom
  have hjoin : ∀ u r, u.Nonempty → Adm u r →
      EqOn h₄ (q ∘ Λ) (convexHull ℝ ((u.map eb ∪ r.map et : Finset _) :
        Set ((Fin N → ℝ) × G × ℝ))) := by
    intro u r hu hur ξ hξ
    by_cases h1 : ξ.2.2 = 1
    · obtain ⟨-, -, -, -, -, -, -, -, hpos⟩ := key u r hu hur ξ hξ
      obtain ⟨-, hq'⟩ := hpos (by rw [h1]; exact one_pos)
      rw [h1, inv_one, one_smul, one_smul] at hq'
      simp only [h₄, if_pos h1, comp_apply, hΛ, (htop u r hur ξ hξ h1).1, zero_add, h1, mul_one,
        hq']
    · simp only [h₄, if_neg h1, comp_apply]
  have hlow : ∀ ξ ∈ K₄.space, ξ.2.2 ≠ 1 → ∃ u r, u.Nonempty ∧ Adm u r ∧
      ξ ∈ convexHull ℝ ((u.map eb ∪ r.map et : Finset _) : Set ((Fin N → ℝ) × G × ℝ)) := by
    intro ξ hξ h1
    obtain ⟨σ, ⟨-, u, r, rfl, hur⟩, hξσ⟩ := SimplicialComplex.mem_space_iff.1 hξ
    refine ⟨u, r, u.eq_empty_or_nonempty.resolve_left ?_, hur, hξσ⟩
    rintro rfl
    exact h1 (hempty r hur ξ (by simpa using hξσ)).2.1
  have hbelow : ∀ ξ ∈ K₄.space, ξ.2.2 ≠ 1 →
      Λ ξ ∈ R ×ˢ Ico (0 : ℝ) s ∧ h₄ ξ = q (Λ ξ) := by
    intro ξ hξ h1
    obtain ⟨u, r, hu, hur, hξσ⟩ := hlow ξ hξ h1
    obtain ⟨-, -, -, -, -, hl, ⟨hmem1, hmem2⟩, -, -⟩ := key u r hu hur ξ hξσ
    refine ⟨⟨hRmem _ (hur.2 hu).2.1 hmem1, hmem2.1, ?_⟩, if_neg h1⟩
    rw [hΛ]
    exact mul_lt_of_lt_one_right hs₀ (lt_of_le_of_ne hl.2 h1)
  have hIco : R ×ˢ Ico (0 : ℝ) s ⊆ R ×ˢ Icc 0 1 := fun p hp => ⟨hp.1, hp.2.1, hp.2.2.le.trans hs₁⟩
  refine ⟨K₄, h₄, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ((Set.toFinite (univ : Set (Finset (Fin N)))).prod
      (hfin.union (finite_singleton ∅))).image (fun p => p.1.map eb ∪ p.2.map et) |>.subset ?_
    rintro σ ⟨-, u, r, rfl, hr, -⟩
    exact ⟨(u, r), ⟨mem_univ u, hr.symm.imp_right id⟩, rfl⟩
  · intro ξ hξ η hη he
    have hin : ∀ ζ ∈ K₄.space, ζ.2.2 = 1 → ζ.1 = 0 ∧ ζ.2.1 ∈ K₃.space ∧ h₄ ζ = h₃ ζ.2.1 := by
      intro ζ hζ h1
      obtain ⟨σ, ⟨-, u, r, rfl, hur⟩, hζσ⟩ := SimplicialComplex.mem_space_iff.1 hζ
      exact ⟨(htop u r hur ζ hζσ h1).1, (htop u r hur ζ hζσ h1).2, if_pos h1⟩
    have hnot : ∀ ζ ∈ K₄.space, ζ.2.2 ≠ 1 → ∀ y ∈ K₃.space, h₄ ζ ≠ h₃ y := fun ζ hζ h1 y hy h => by
      have hmem : h₃ y ∈ (q '' (R ×ˢ Ico 0 s))ᶜ := himg ▸ mem_image_of_mem h₃ hy
      exact hmem ⟨Λ ζ, (hbelow ζ hζ h1).1, (hbelow ζ hζ h1).2.symm.trans h⟩
    by_cases h1 : ξ.2.2 = 1 <;> by_cases h1' : η.2.2 = 1
    · obtain ⟨a0, a1, a2⟩ := hin ξ hξ h1
      obtain ⟨b0, b1, b2⟩ := hin η hη h1'
      exact Prod.ext (a0.trans b0.symm) (Prod.ext (hinj a1 b1 (a2.symm.trans (he.trans b2)))
        (h1.trans h1'.symm))
    · obtain ⟨a0, a1, a2⟩ := hin ξ hξ h1
      exact absurd (he.symm.trans a2) (hnot η hη h1' _ a1)
    · obtain ⟨b0, b1, b2⟩ := hin η hη h1'
      exact absurd (he.trans b2) (hnot ξ hξ h1 _ b1)
    · obtain ⟨hΛξ, hhξ⟩ := hbelow ξ hξ h1
      obtain ⟨hΛη, hhη⟩ := hbelow η hη h1'
      have hΛeq : Λ ξ = Λ η := hq (hIco hΛξ) (hIco hΛη) (hhξ.symm.trans (he.trans hhη))
      obtain ⟨u, r, hu, hur, hξσ⟩ := hlow ξ hξ h1
      obtain ⟨u', r', hu', hur', hησ⟩ := hlow η hη h1'
      exact hsame u r u' r' hu hur hu' hur' ξ hξσ η hησ hΛeq
  · refine eq_univ_of_forall fun p => ?_
    by_cases hp : p ∈ q '' (R ×ˢ Ico 0 s)
    swap
    · obtain ⟨y, hy, rfl⟩ : p ∈ h₃ '' K₃.space := himg.symm ▸ hp
      obtain ⟨r, hr, hyr⟩ := SimplicialComplex.mem_space_iff.1 hy
      refine ⟨(0, y, 1), SimplicialComplex.mem_space_iff.2 ⟨r.map et, ⟨(K₃.nonempty_of_mem_faces
        hr).map, ∅, r, by simp, .inr hr, fun h => absurd h Finset.not_nonempty_empty⟩, ?_⟩,
        if_pos rfl⟩
      obtain ⟨c, hc, hc1, rfl⟩ := Finset.mem_convexHull'.1 hyr
      refine Finset.mem_convexHull'.2 ⟨fun ξ => c ξ.2.1, fun ξ hξ => ?_, ?_, ?_⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hξ
        exact hc a ha
      · rw [Finset.sum_map]
        exact hc1
      · rw [Finset.sum_map]
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [Prod.fst_sum, Prod.snd_sum, het, hc1]
    obtain ⟨⟨y, t⟩, ⟨hy, ht0, hts⟩, rfl⟩ := hp
    obtain ⟨t₀, ht₀, hyt⟩ := mem_iUnion₂.1 hy
    set l := t / s
    have hl1 : l < 1 := (div_lt_one hs₀).2 hts
    have hl0 : 0 ≤ l := div_nonneg ht0 hs₀.le
    obtain ⟨z, w, hzw, hzn, hwn, hzsum, hord⟩ :=
      exists_staircase_split hyt.1 (c := 1 - l) (by linarith) (by linarith)
    have hwsum : ∑ a, w a = l := by
      have : ∑ a, (z + w) a = 1 := hzw.symm ▸ hyt.1.2
      simp only [Pi.add_apply, Finset.sum_add_distrib, hzsum] at this
      linarith
    have hyz : ∀ a, z a ≠ 0 ∨ w a ≠ 0 → a ∈ t₀ := fun a ha => by_contra fun h => by
      have h0 := hyt.2 a h
      rw [← hzw, Pi.add_apply] at h0
      rcases ha with ha | ha
      · exact ha (by linarith [hzn a, hwn a])
      · exact ha (by linarith [hzn a, hwn a])
    set u := Finset.univ.filter fun a => z a ≠ 0
    have hu : u.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      rw [Finset.sum_eq_zero fun a ha => not_not.1 (h ha)] at hzsum
      linarith
    -- the part at the level
    obtain ⟨r, c, hr, hc, hc1, hcw, hT⟩ : ∃ (r : Finset G) (c : G → ℝ),
        ((r = ∅ ∨ r ∈ K₃.faces) ∧ MapsTo h₃ (convexHull ℝ (r : Set G)) A) ∧
          (∀ v ∈ r, 0 ≤ c v) ∧ ∑ v ∈ r, c v = l ∧ (π (∑ v ∈ r, c v • v)).1 = w ∧
          ∀ a ∈ T r, w a ≠ 0 := by
      rcases hl0.eq_or_lt with h0 | hl0'
      · refine ⟨∅, 0, ⟨.inl rfl, by simp [mapsTo_empty]⟩, by simp, by simpa using h0, ?_,
          by simp [T]⟩
        ext a
        simp [(Finset.sum_eq_zero_iff_of_nonneg fun b _ => hwn b).1 (hwsum.trans h0.symm) a
          (Finset.mem_univ a)]
      have hw1 : l⁻¹ • w ∈ closedFace t₀ := by
        refine ⟨⟨fun a => mul_nonneg (by positivity) (hwn a), ?_⟩, fun a ha => ?_⟩
        · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hwsum]
          exact inv_mul_cancel₀ hl0'.ne'
        · simp [not_not.1 fun h => ha (hyz a (.inr h))]
      obtain ⟨y₀, hy₀, hy₀q⟩ : q (l⁻¹ • w, s) ∈ h₃ '' K₃.space := by
        rw [himg]
        rintro ⟨p, hp, hpe⟩
        rw [hq (hIco hp) ⟨hRmem t₀ ht₀ hw1, hs₀.le, hs₁⟩ hpe] at hp
        exact lt_irrefl s hp.2.2
      obtain ⟨r₁, hr₁, hyr₁, hr₁A⟩ := hcut y₀ hy₀
        (hy₀q.symm ▸ ⟨(l⁻¹ • w, s), ⟨hRmem t₀ ht₀ hw1, rfl⟩, rfl⟩)
      obtain ⟨r, hrK, hyr⟩ := exists_face_mem_openFace K₃ hy₀
      have hrA : MapsTo h₃ (convexHull ℝ (r : Set G)) A := hr₁A.mono_left
        (convexHull_subset_of_openFace_mem hrK hr₁ (subset_convexHull ℝ _) hyr hyr₁)
      obtain ⟨c, hc, hc1, hcy⟩ := hyr
      have hπy : (π y₀).1 = l⁻¹ • w := by rw [hπ y₀ hy₀ _ (hRmem t₀ ht₀ hw1) hy₀q]
      refine ⟨r, fun v => l * c v, ⟨.inr hrK, hrA⟩, fun v hv => mul_nonneg hl0 (hc v hv).le,
        by rw [← Finset.mul_sum, hc1, mul_one], ?_, fun a ha => ?_⟩
      · simp only [mul_smul, ← Finset.smul_sum, hcy, map_smul, Prod.smul_fst, hπy]
        rw [smul_inv_smul₀ hl0'.ne']
      · obtain ⟨v, hv, hva⟩ := Finset.mem_biUnion.1 ha
        have hvn : ∀ v' ∈ r, ∀ b, 0 ≤ (π v').1 b := fun v' hv' b => by
          have hh : v' ∈ convexHull ℝ (r : Set G) := subset_convexHull ℝ _ hv'
          obtain ⟨t', -, ht'⟩ := mem_iUnion₂.1
            (hlevel v' (K₃.convexHull_subset_space hrK hh) (hrA hh)).2.1
          exact ht'.1.1 b
        intro h0
        have hsum0 : ∑ v' ∈ r, c v' * (π v').1 a = 0 := by
          have := congrFun hπy a
          rw [← hcy, map_sum] at this
          simpa [Prod.fst_sum, Finset.sum_apply, h0] using this
        exact (Finset.mem_filter.1 hva).2 ((mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
          fun v' hv' => mul_nonneg (hc v' hv').le (hvn v' hv' a)).1 hsum0 v hv)).resolve_left
            (hc v hv).ne')
    have hadm : Adm u r := by
      refine ⟨hr.1, fun _ => ⟨hr.2, (Δ.isRelLowerSet_faces ht₀).2 ?_
        (hu.mono Finset.subset_union_left), fun a ha b hb => hord a b (Finset.mem_filter.1 ha).2
          (hT b hb)⟩⟩
      exact Finset.union_subset (fun a ha => hyz a (.inl (Finset.mem_filter.1 ha).2))
        fun b hb => hyz b (.inr (hT b hb))
    refine ⟨(z, ∑ v ∈ r, c v • v, l), SimplicialComplex.mem_space_iff.2 ⟨u.map eb ∪ r.map et,
      ⟨hu.map.mono Finset.subset_union_left, u, r, rfl, hadm⟩, ?_⟩, ?_⟩
    · let W : (Fin N → ℝ) × G × ℝ → ℝ := fun ξ =>
        (∑ a ∈ u with eb a = ξ, z a) + ∑ v ∈ r with et v = ξ, c v
      have hne : ∀ (a : Fin N) (v : G), et v ≠ eb a := fun a v h => by
        simp [heb, het] at h
      have hzu : ∀ a ∈ u, W (eb a) = z a := fun a ha => by
        simp [W, Finset.sum_filter, hne, ha]
      have hcr : ∀ v ∈ r, W (et v) = c v := fun v hv => by
        simp [W, Finset.sum_filter, fun a => (hne a v).symm, hv]
      refine Finset.mem_convexHull'.2 ⟨W, fun ξ _ => add_nonneg (Finset.sum_nonneg fun a _ => hzn a)
        (Finset.sum_nonneg fun v hv => hc v (Finset.mem_filter.1 hv).1), ?_, ?_⟩
      · rw [(hparts u r W).1, Finset.sum_congr rfl hzu, Finset.sum_congr rfl hcr, hc1,
          Finset.sum_filter_ne_zero, hzsum]
        ring
      · have e1 : ∑ a ∈ u, W (eb a) • (Pi.single a (1 : ℝ) : Fin N → ℝ) = z := funext fun b => by
          rw [hz u (fun a => W (eb a))]
          by_cases hb : z b = 0
          · simp [u, hb]
          · rw [if_pos (by simp [u, hb]), hzu b (by simp [u, hb])]
        have e2 : ∑ v ∈ r, W (et v) • v = ∑ v ∈ r, c v • v :=
          Finset.sum_congr rfl fun v hv => by rw [hcr v hv]
        rw [(hparts u r W).2, e1, e2, Finset.sum_congr rfl hcr, hc1]
    · show (if l = 1 then _ else _) = _
      rw [if_neg hl1.ne, hΛ]
      show q (z + (π (∑ v ∈ r, c v • v)).1, s * l) = q (y, t)
      rw [hcw, hzw, mul_div_cancel₀ t hs₀.ne']
  · rintro σ ⟨-, u, r, rfl, hur⟩
    rcases u.eq_empty_or_nonempty with rfl | hu
    · rw [Finset.map_empty, Finset.empty_union]
      rcases hur.1 with rfl | hr
      · refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> simp at hx
      refine ((hreg₃ r hr).comp_affine ((ContinuousLinearMap.fst ℝ G ℝ).comp
        (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (G × ℝ))).toContinuousAffineMap
        (fun ξ hξ => (hempty r hur ξ hξ).2.2) fun ξ hξ η hη h => ?_).congr fun ξ hξ =>
          if_pos (hempty r hur ξ hξ).2.1
      exact Prod.ext ((hempty r hur ξ hξ).1.trans (hempty r hur η hη).1.symm)
        (Prod.ext h ((hempty r hur ξ hξ).2.1.trans (hempty r hur η hη).2.1.symm))
    refine ((hreg _ (hur.2 hu).2.1).comp_affine Λ.toContinuousAffineMap
      (fun ξ hξ => ?_) fun ξ hξ η hη h => ?_).congr (hjoin u r hu hur)
    · rw [convexHull_prism]
      obtain ⟨-, -, -, -, -, -, hmem, -, -⟩ := key u r hu hur ξ hξ
      exact ⟨hmem.1, hmem.2.1, hmem.2.2.trans hs₁⟩
    · exact hsame u r u r hu hur hu hur ξ hξ η hη h
  · refine fun u => ⟨?_, fun hu => ?_⟩
    · rintro ⟨hne, u', r, he, -, hu'⟩
      obtain rfl : r = ∅ := Finset.eq_empty_of_forall_notMem fun y hy =>
        Finset.disjoint_left.1 (hdisj u r) (show et y ∈ u.map eb from by
          rw [he]; exact Finset.mem_union_right _ (Finset.mem_map_of_mem et hy))
          (Finset.mem_map_of_mem et hy)
      obtain rfl : u = u' := Finset.map_injective eb (by simpa using he)
      simpa [T] using (hu' (Finset.map_nonempty.1 hne)).2.1
    · refine ⟨((Δ.isRelLowerSet_faces hu).1).map, u, ∅, by simp, .inl rfl, fun _ => ⟨by
        simp [mapsTo_empty], ?_,
        by simp [T]⟩⟩
      simpa [T] using hu
  · intro y _
    show (if (0 : ℝ) = 1 then _ else _) = _
    rw [if_neg zero_ne_one, hΛ]
    simp

end Canon
