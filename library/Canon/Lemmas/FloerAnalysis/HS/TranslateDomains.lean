/-
The non-negative triangle domains of a small translate of one family of an admissible pair.
-/
import Canon.Lemmas.FloerAnalysis.HS.TranslateGenerators
import Canon.Lemmas.FloerAnalysis.HS.TranslateSigns
import Canon.Lemmas.FloerAnalysis.HS.TranslateWindows

/-!
# Triangles of a small translate

Let `(a, b, w)` be admissible and let the curves of `b` be cores of disjoint bands.  For graphs
`c` in the bands that are small with their derivatives and change their sign near chosen angles,
the generators of `(a, c)` correspond to those of `(a, b)`.  The non-negative triangle domains
that avoid the basepoints form no cycle between different generators, and from a generator to its
translate there is at most one, which vanishes at given points outside the bands.

## Main results

* `FloerAnalysis.HS.HasTranslateTriangles`: the three properties of the domains.
* `FloerAnalysis.HS.exists_translateTriangles`: small translates have them at all points off
  short arcs, and the first and last also through all other points.
* `FloerAnalysis.HS.exists_hasTranslateTriangles`: they have them at given points.
-/

noncomputable section

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold Real

namespace FloerAnalysis.HS

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

/-- The non-negative triangle domains of `(a, b, c)` that avoid `w` form no cycle along `e`; those
from a generator through `y` to its image agree; and they vanish on `E`. -/
structure HasTranslateTriangles (a b c : Fin d → Circle → S) (w E : Set S)
    (y : SymmetricProductSpace S d)
    (e : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) ≃ ↥(torus (range ∘ a) ∩ torus (range ∘ c))) :
    Prop where
  /-- Domains between different generators form no cycle. -/
  acyclic : ∀ x, ¬ Relation.TransGen (fun x x' => x ≠ x' ∧ ∃ f,
    IsTriangleDomain a b c x.1 y (e x').1 f ∧ (∀ u ∈ w, f u = 0) ∧
      ∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, 0 ≤ f u) x x
  /-- From a generator to its image there is one domain at most. -/
  unique : ∀ x, ∀ f f' : S → ℤ, IsTriangleDomain a b c x.1 y (e x).1 f →
    IsTriangleDomain a b c x.1 y (e x).1 f' → (∀ u ∈ w, f u = 0) → (∀ u ∈ w, f' u = 0) →
    (∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, 0 ≤ f u) →
    (∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, 0 ≤ f' u) →
    ∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, f u = f' u
  /-- It vanishes on `E`. -/
  vanish : ∀ x, ∀ f : S → ℤ, IsTriangleDomain a b c x.1 y (e x).1 f → (∀ u ∈ w, f u = 0) →
    (∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, 0 ≤ f u) → ∀ u ∈ E, f u = 0

variable [CompactSpace S] [PreconnectedSpace S] [Nonempty (Fin d)] {a b : Fin d → Circle → S}

/-- **All triangles of a small translate.**  For a bound `δ` on the widths there are a width `η`
and a bound `τ` for which every system of graphs below `τ` with derivatives below `τ`, changing
sign from `φ₀ i - η` to `φ₀ i + η`, has a bijection of generators such that the non-negative
triangle domains through any points that avoid the basepoints form no cycle, those to an image
vanish on `E`, and those through points `y` off these arcs have the three properties.  The
translated points lie in given neighbourhoods of the crossings. -/
theorem exists_translateTriangles (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) {w E : Set S} (hw : w.Finite) (hE : E.Finite)
    (hoff : w ∪ E ⊆ univ \ (circleSet a ∪ circleSet b)) (hadm : IsAdmissibleDiagram univ a b w)
    {G : Fin d → ℝ × ℝ → S} (hG : ∀ i, Isotopy.IsBand (G i))
    (hGb : ∀ i s, b i (Circle.exp s) = G i (s, 0))
    (hGd : ∀ i j (p r : ℝ × ℝ), |p.2| < 1 → |r.2| < 1 → G i p = G j r → i = j)
    {φ₀ : Fin d → ℝ} (hφ : ∀ i, G i (φ₀ i, 0) ∉ circleSet a) {δ : ℝ} (hδ : 0 < δ)
    {U : S → Set S} (hU : ∀ p ∈ circleSet a ∩ circleSet b, U p ∈ 𝓝 p) :
    ∃ η ∈ Ioc 0 δ, ∃ τ > 0, ∀ h : Fin d → ℝ → ℝ, (∀ i, Differentiable ℝ (h i)) →
      (∀ i, Periodic (h i) (2 * π)) → (∀ i s, |h i s| < τ) → (∀ i s, |deriv (h i) s| < τ) →
      (∀ i, h i (φ₀ i - η) * h i (φ₀ i + η) < 0) →
      ∀ c : Fin d → Circle → S, IsCurveFamily c → (∀ i s, c i (Circle.exp s) = G i (s, h i s)) →
      Crosses a c → Crosses b c →
      Disjoint (circleSet c) (w ∪ E) ∧ ∃ (T : S → S)
        (e : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) ≃
          ↥(torus (range ∘ a) ∩ torus (range ∘ c))),
        BijOn T (circleSet a ∩ circleSet b) (circleSet a ∩ circleSet c) ∧
        (∀ p ∈ circleSet a ∩ circleSet b, T p ∈ U p ∧ ∀ k,
          (p ∈ range (a k) → T p ∈ range (a k)) ∧ (p ∈ range (b k) → T p ∈ range (c k))) ∧
        (∀ x, ∀ p : Fin d → S, (∀ k, p k ∈ range (a k)) → SymmetricProductSpace.mk p = x.1 →
          (e x).1 = SymmetricProductSpace.mk (T ∘ p)) ∧
        (∀ x, ¬ Relation.TransGen (fun x x' => x ≠ x' ∧ ∃ z f,
          IsTriangleDomain a b c x.1 z (e x').1 f ∧ (∀ u ∈ w, f u = 0) ∧
            ∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, 0 ≤ f u) x x) ∧
        (∀ x z, ∀ f : S → ℤ, IsTriangleDomain a b c x.1 z (e x).1 f → (∀ u ∈ w, f u = 0) →
          (∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, 0 ≤ f u) →
          ∀ u ∈ E, f u = 0) ∧
        ∀ (y : SymmetricProductSpace S d) (Y : Fin d → S), SymmetricProductSpace.mk Y = y →
          (∀ i, ∀ s ∈ Icc (φ₀ i - η) (φ₀ i + η), ∀ k,
            G i (s, 0) ≠ Y k ∧ G i (s, h i s) ≠ Y k) →
          HasTranslateTriangles a b c w E y e := by
  have hclosed : IsClosed (circleSet a) :=
    isClosed_iUnion_of_finite fun k => (isCompact_range (ha.continuous k)).isClosed
  choose ε hε hbox using fun i => exists_oriented_box (hG i) hclosed (hφ i)
  obtain ⟨η, hη, hηε⟩ : ∃ η > 0, η ≤ δ ∧ ∀ i, η ≤ ε i := by
    obtain ⟨η, hη, hpos⟩ := (((eventually_le_nhds hδ).and
      (eventually_all.2 fun i => eventually_le_nhds (hε i).1)).filter_mono
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) |>.and eventually_mem_nhdsWithin).exists
    exact ⟨η, hpos, hη⟩
  obtain ⟨hηδ, hηε⟩ := hηε
  obtain ⟨τ₀, hτ₀, hτε⟩ : ∃ τ₀ ∈ Ioo (0 : ℝ) 1, ∀ i, τ₀ ≤ ε i := by
    obtain ⟨τ₀, hτ, hpos⟩ := (((eventually_lt_nhds (zero_lt_one' ℝ)).and
      (eventually_all.2 fun i => eventually_le_nhds (hε i).1)).filter_mono
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) |>.and eventually_mem_nhdsWithin).exists
    exact ⟨τ₀, ⟨hpos, hτ.1⟩, hτ.2⟩
  have hbox' : ∀ i (p : ℝ × ℝ), |p.1 - φ₀ i| ≤ η → |p.2| ≤ τ₀ →
      G i p ∉ circleSet a ∧ G i p ∈ (chartAt ℂ (G i (φ₀ i, 0))).source ∧
        0 < bandArea (G i) (G i (φ₀ i, 0)) p * bandArea (G i) (G i (φ₀ i, 0)) (φ₀ i, 0) :=
    fun i p h1 h2 => hbox i p (h1.trans (hηε i)) (h2.trans (hτε i))
  -- the ends of the segments are far points
  set corners : Set S :=
    ⋃ i, G i '' (({φ₀ i - η, φ₀ i + η} : Set ℝ) ×ˢ ({-τ₀, τ₀} : Set ℝ)) with hcorners
  have hcfin : corners.Finite :=
    finite_iUnion fun i => (((finite_singleton _).insert _).prod
      ((finite_singleton _).insert _)).image _
  have hcoff : corners ⊆ univ \ (circleSet a ∪ circleSet b) := by
    intro u hu
    obtain ⟨i, ⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ := mem_iUnion.1 hu
    have ht' : |t| = τ₀ := by
      rcases ht with rfl | rfl
      · rw [abs_neg, abs_of_pos hτ₀.1]
      · rw [abs_of_pos hτ₀.1]
    have hs' : |s - φ₀ i| ≤ η := by
      rcases hs with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
    refine ⟨trivial, fun h => h.elim (hbox' i (s, t) hs' ht'.le).1 fun hB => ?_⟩
    obtain ⟨j, w', hw'⟩ := mem_iUnion.1 hB
    obtain ⟨s', rfl⟩ := Circle.exp_surjective w'
    rw [hGb] at hw'
    have ht1 : |t| < 1 := ht' ▸ hτ₀.2
    obtain rfl := hGd j i _ (s, t) (by simp) ht1 hw'
    have h0 : (0 : ℝ) = t := ((hG j).injective _ (s, t) (by simp) ht1 hw').1
    rw [← h0, abs_zero] at ht'
    exact hτ₀.1.ne ht'
  obtain ⟨Q, K, circ, lo, hi, ch, q, hEQ, hfar⟩ :=
    exists_farData ha hb hab ((hw.union hE).union hcfin) (union_subset hoff hcoff)
  obtain ⟨τ, hτ, htrans⟩ := exists_translate ha hb hab hG hGb hGd hfar hU
  refine ⟨η, ⟨hη, hηδ⟩, min τ (τ₀ / 2), lt_min hτ (half_pos hτ₀.1), ?_⟩
  intro h hdiff hper hval hder hsign c hc hGc hac hbc
  obtain ⟨hcK, T, hT, hTU, hTidx⟩ := htrans h hdiff hper
    (fun i s => (hval i s).trans_le (min_le_left _ _))
    (fun i s => (hder i s).trans_le (min_le_left _ _)) c hc hGc
  have hwQ : w ⊆ Q := fun u hu => hEQ (Or.inl (Or.inl hu))
  refine ⟨disjoint_left.2 fun u hu hu' =>
    disjoint_left.1 hcK hu (hfar.subset (hEQ (Or.inl hu'))), T, ?_⟩
  obtain ⟨e, he⟩ := exists_generatorEquiv (A := range ∘ a) (B := range ∘ b) (C := range ∘ c)
    ha.disjoint hc.disjoint hT fun p hp k => ⟨(hTidx p hp k).1, (hTidx p hp k).2.1⟩
  refine ⟨e, hT, fun p hp => ⟨hTU p hp, fun k => ⟨(hTidx p hp k).1, (hTidx p hp k).2.1⟩⟩, he, ?_⟩
  -- angles of the generators
  have hgen : ∀ x : ↥(torus (range ∘ a) ∩ torus (range ∘ b)), ∃ par par' : Fin d → ℝ,
      SymmetricProductSpace.mk (fun k => a k (Circle.exp (par k))) = x.1 ∧
      (∀ k, a k (Circle.exp (par k)) ∈ circleSet b) ∧
      SymmetricProductSpace.mk (fun k => a k (Circle.exp (par' k))) = (e x).1 ∧
      ∀ p ∈ circleSet a ∩ circleSet b,
        windowCount (lo p) (hi p) (par' (circ p)) = windowCount (lo p) (hi p) (par (circ p)) := by
    intro x
    obtain ⟨P, hP, hPx⟩ := x.2.1
    have hPb : ∀ k, P k ∈ circleSet b := mem_iUnion_of_mk_mem (hPx.symm ▸ x.2.2)
    have hPab : ∀ k, P k ∈ circleSet a ∩ circleSet b := fun k =>
      ⟨mem_iUnion.2 ⟨k, hP k⟩, hPb k⟩
    have hθ : ∀ k, ∃ θ θ', a k (Circle.exp θ) = P k ∧ a k (Circle.exp θ') = T (P k) := fun k => by
      obtain ⟨u, hu⟩ := hP k
      obtain ⟨u', hu'⟩ := (hTidx _ (hPab k) k).1 ⟨u, hu⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      obtain ⟨θ', rfl⟩ := Circle.exp_surjective u'
      exact ⟨θ, θ', hu, hu'⟩
    choose θ θ' hθ hθ' using hθ
    refine ⟨θ, θ', ?_, fun k => (hθ k).symm ▸ hPb k, ?_, fun p hp =>
      (hTidx _ (hPab (circ p)) (circ p)).2.2 _ _ (hθ _) (hθ' _) p hp rfl⟩
    · rw [funext hθ]
      exact hPx
    · rw [funext hθ', he x P hP hPx]
      rfl
  choose par par' hpar hmem hpar' hwin using hgen
  have hacyc : ∀ x, ¬ Relation.TransGen (fun x x' => x ≠ x' ∧ ∃ z f,
      IsTriangleDomain a b c x.1 z (e x').1 f ∧ (∀ u ∈ w, f u = 0) ∧
        ∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, 0 ≤ f u) x x :=
    not_transGen_self_of_triangles ha hb hc hfar hwQ hcK hadm
      (e := fun x : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) => x.1) (e' := fun x => (e x).1)
      Subtype.val_injective hpar hmem hpar' hwin fun _ _ hr => hr
  have hvan : ∀ x z, ∀ f : S → ℤ, IsTriangleDomain a b c x.1 z (e x).1 f →
      (∀ u ∈ w, f u = 0) →
      (∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, 0 ≤ f u) →
      ∀ u ∈ E, f u = 0 := fun x z f hf hfw hnn u hu =>
    eq_zero_of_isTriangleDomain ha hb hc hfar hwQ hcK hadm (hpar x) (hpar' x) (hwin x)
      hf hfw hnn u (hEQ (Or.inl (Or.inr hu)))
  refine ⟨hacyc, hvan, fun y Y hY hYoff => ?_⟩
  obtain ⟨hbtest, hctest⟩ := hasSignTest_translate (Q := Q) (P := circleSet a ∪ range Y) ha hb hc
    hG hGb hGd hdiff hper hGc (η := fun _ => η) (fun _ => hη.le) hτ₀ hbox'
    (fun i φ hφ => ⟨hEQ (Or.inr (mem_iUnion.2 ⟨i, (φ, -τ₀), ⟨hφ, Or.inl rfl⟩, rfl⟩)),
      hEQ (Or.inr (mem_iUnion.2 ⟨i, (φ, τ₀), ⟨hφ, Or.inr rfl⟩, rfl⟩))⟩)
    (fun i s => (hval i s).trans_le (min_le_right _ _)) hsign
    fun i s hs => by
      have hs' : |s - φ₀ i| ≤ η := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hle : |h i s| ≤ τ₀ := by
        linarith [(hval i s).trans_le (min_le_right τ (τ₀ / 2)), hτ₀.1]
      refine ⟨fun hP => hP.elim (hbox' i (s, 0) hs' (by simpa using hτ₀.1.le)).1 ?_,
        fun hP => hP.elim (hbox' i (s, h i s) hs' hle).1 ?_⟩
      · rintro ⟨k, hk⟩
        exact (hYoff i s hs k).1 hk.symm
      · rintro ⟨k, hk⟩
        exact (hYoff i s hs k).2 hk.symm
  refine ⟨fun x hx => hacyc x (Relation.TransGen.mono (fun _ _ hr => ⟨hr.1, y, hr.2⟩) _ _ hx),
    fun x f f' hf hf' hfw hfw' hnn hnn' => ?_, fun x f => hvan x y f⟩
  exact eq_of_nonneg_triangles ha hb hc hab hac hbc hfar hwQ hcK hadm (hpar x) (hmem x)
    (hpar' x) (hwin x) subset_union_left ⟨Y, hY, fun k => Or.inr (mem_range_self k)⟩
    hbtest hctest hf hf' hfw hfw' hnn hnn'

/-- **Triangles of a small translate.**  For a bound `δ` on the widths there are a width `η` and a
bound `τ` for which every system of graphs below `τ` with derivatives below `τ`, changing sign
from `φ₀ i - η` to `φ₀ i + η`, whose points `y` keep off these arcs, has a bijection of
generators with the three properties.  The translated points lie in given neighbourhoods of the
crossings. -/
theorem exists_hasTranslateTriangles (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) {w E : Set S} (hw : w.Finite) (hE : E.Finite)
    (hoff : w ∪ E ⊆ univ \ (circleSet a ∪ circleSet b)) (hadm : IsAdmissibleDiagram univ a b w)
    {G : Fin d → ℝ × ℝ → S} (hG : ∀ i, Isotopy.IsBand (G i))
    (hGb : ∀ i s, b i (Circle.exp s) = G i (s, 0))
    (hGd : ∀ i j (p r : ℝ × ℝ), |p.2| < 1 → |r.2| < 1 → G i p = G j r → i = j)
    {φ₀ : Fin d → ℝ} (hφ : ∀ i, G i (φ₀ i, 0) ∉ circleSet a) {δ : ℝ} (hδ : 0 < δ)
    {U : S → Set S} (hU : ∀ p ∈ circleSet a ∩ circleSet b, U p ∈ 𝓝 p) :
    ∃ η ∈ Ioc 0 δ, ∃ τ > 0, ∀ h : Fin d → ℝ → ℝ, (∀ i, Differentiable ℝ (h i)) →
      (∀ i, Periodic (h i) (2 * π)) → (∀ i s, |h i s| < τ) → (∀ i s, |deriv (h i) s| < τ) →
      (∀ i, h i (φ₀ i - η) * h i (φ₀ i + η) < 0) →
      ∀ c : Fin d → Circle → S, IsCurveFamily c → (∀ i s, c i (Circle.exp s) = G i (s, h i s)) →
      Crosses a c → Crosses b c → ∀ (y : SymmetricProductSpace S d) (Y : Fin d → S),
      SymmetricProductSpace.mk Y = y →
      (∀ i, ∀ s ∈ Icc (φ₀ i - η) (φ₀ i + η), ∀ k,
        G i (s, 0) ≠ Y k ∧ G i (s, h i s) ≠ Y k) →
      Disjoint (circleSet c) (w ∪ E) ∧ ∃ (T : S → S)
        (e : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) ≃
          ↥(torus (range ∘ a) ∩ torus (range ∘ c))),
        BijOn T (circleSet a ∩ circleSet b) (circleSet a ∩ circleSet c) ∧
        (∀ p ∈ circleSet a ∩ circleSet b, T p ∈ U p ∧ ∀ k,
          (p ∈ range (a k) → T p ∈ range (a k)) ∧ (p ∈ range (b k) → T p ∈ range (c k))) ∧
        (∀ x, ∀ p : Fin d → S, (∀ k, p k ∈ range (a k)) → SymmetricProductSpace.mk p = x.1 →
          (e x).1 = SymmetricProductSpace.mk (T ∘ p)) ∧
        HasTranslateTriangles a b c w E y e := by
  obtain ⟨η, hη, τ, hτ, h⟩ :=
    exists_translateTriangles ha hb hab hw hE hoff hadm hG hGb hGd hφ hδ hU
  refine ⟨η, hη, τ, hτ, fun g hd hper hval hder hsign c hc hGc hac hbc y Y hY hYoff => ?_⟩
  obtain ⟨hdisj, T, e, hT, hTU, he, -, -, hH⟩ := h g hd hper hval hder hsign c hc hGc hac hbc
  exact ⟨hdisj, T, e, hT, hTU, he, hH y Y hY hYoff⟩

end FloerAnalysis.HS
