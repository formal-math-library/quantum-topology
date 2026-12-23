import Canon.Lemmas.BordismPresentation.StringNet.Normal.KiteFrame
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Strip
import Mathlib.Order.Filter.Cofinite
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# The window of a side

A frame whose lower part is the kite of a side cuts, over all but finitely many pairs of
abscissae, into two common columns and a window.  The window is a rectangle in the kite, the line
of the side is its bottom between those of the columns, and the strip is a common value followed
by the morphism of the window.

## Main results

* `BordismPresentation.StringNets.exists_pair_mem`: a pair good for two finite exceptions.
* `BordismPresentation.StringNets.eq_of_frame`: the places of the kite in a frame.
* `BordismPresentation.StringNets.exists_sideStrip`: the window of a side.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u t w

/-- Two exceptional relations, each finite in one of the orders, miss a pair in two intervals. -/
theorem exists_pair_mem {a a' b b' : ℝ} (ha : a < a') (hb : b < b') {P Q : ℝ → ℝ → Prop}
    (hP : ∀ᶠ x in cofinite, ∀ᶠ y in cofinite, P x y)
    (hQ : ∀ᶠ y in cofinite, ∀ᶠ x in cofinite, Q x y) :
    ∃ x ∈ Ioo a a', ∃ y ∈ Ioo b b', P x y ∧ Q x y := by
  have hX : ({x ∈ Ioo a a' | ∀ᶠ y in cofinite, P x y}).Infinite :=
    ((Ioo_infinite ha).sdiff hP).mono fun x hx =>
      ⟨hx.1, not_not.1 hx.2⟩
  let e := hX.natEmbedding
  have hbad : ((⋃ n, {y | ¬ P (e n : ℝ) y}) ∪
      {y | ¬ ∀ᶠ x in cofinite, Q x y}).Countable :=
    (countable_iUnion fun n => (eventually_cofinite.1 (e n).2.2).countable).union
      (eventually_cofinite.1 hQ).countable
  obtain ⟨y, hy, hyI⟩ := (hbad.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hb)
  simp only [mem_compl_iff, mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists,
    not_not] at hy
  obtain ⟨n, hn⟩ := (((Subtype.val_injective.comp e.injective).tendsto_cofinite.eventually
    hy.2)).exists
  exact ⟨e n, (e n).2.1, y, hyI, hy.1 n, hn⟩

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D]
  {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Δ : CellDecomposition σ M base} {η : ℝ}
  {x : D} {k : ℂ → S}

/-- **The places of the kite in a frame.**  A point of the frame that is a point of the kite above
the band has its coordinates. -/
theorem eq_of_frame (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) (hinj : InjOn k unitSquare)
    (hk : ∀ u w, η ≤ w → w + η < kiteAbscissa η u → w + η < 1 - kiteAbscissa η u →
      k ⟨u, (w - η) / (1 - 2 * η)⟩ = kiteFrame Δ η x ⟨u, w⟩)
    {z : ℂ} (hz : z ∈ unitSquare) {q : ℂ} (hq : η ≤ q.im) (h1 : q.im + η < q.re)
    (h2 : q.im + η < 1 - q.re) (e : k z = edgeKite Δ x q) :
    z = ⟨(q.re - 2 * η) / (1 - 4 * η), (q.im - η) / (1 - 2 * η)⟩ := by
  obtain ⟨h0, h4⟩ := hη
  have hu : kiteAbscissa η ((q.re - 2 * η) / (1 - 4 * η)) = q.re := by
    rw [kiteAbscissa, mul_div_cancel₀ _ (by linarith)]
    ring
  refine hinj hz ⟨⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2
    (by linarith)⟩, div_nonneg (by linarith) (by linarith),
    (div_le_one (by linarith)).2 (by linarith)⟩ ?_
  rw [e, hk _ _ hq (by rwa [hu]) (by rwa [hu]), kiteFrame, hu]

variable [T2Space S] {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {U U' : Set S} {ι : Type w} [Finite ι] {K : Set S}

/-- **The window of a side.** -/
theorem exists_sideStrip (hC : IsUnitCentral C) (G : ι → ColouredGraph C σ U') (i₀ : ι)
    (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) {w₁ p : ℝ} (hw : η < w₁) (hp : p = (w₁ - η) / (1 - 2 * η))
    (hk : ∀ u w, η ≤ w → w + η < kiteAbscissa η u → w + η < 1 - kiteAbscissa η u →
      k ⟨u, (w - η) / (1 - 2 * η)⟩ = kiteFrame Δ η x ⟨u, w⟩)
    (hd : IsEmbeddedDisc σ U (k ∘ rectMap 0 1 0 p)) (hK : IsClosed K)
    (ha : ∀ i, (G i₀).toGraphData.AgreeOutside (G i).toGraphData K)
    {b r l : ι → List (C × Bool)} {t : List (C × Bool)}
    {c : ∀ i, 𝟙_ C ⟶ lineObj (b i ++ (r i ++ (t ++ l i)))}
    (H : ∀ i, IsSquareValue (G i).toGraphData (k ∘ rectMap 0 1 0 p) (b i) (r i) t (l i) (c i)) :
    ∀ᶠ A in cofinite, ∀ᶠ B in cofinite, 0 < A → A < B → B < 1 →
      w₁ + η < kiteAbscissa η A → w₁ + η < 1 - kiteAbscissa η B →
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc 0 p, k ⟨u, v⟩ ∈ K → u ∈ Ioo A B) →
      ∃ (bl br X₂ τ X₁' rr ll : List (C × Bool))
        (S₀ : 𝟙_ C ⟶ lineObj ((bl ++ (oppositeLine (X₂ ++ (τ ++ X₁')) ++ br)) ++
          (rr ++ (t ++ ll)))), ∀ i, ∃ (T : List (C × Bool))
        (cp : 𝟙_ C ⟶ lineObj (oppositeLine T ++ (X₂ ++ (τ ++ X₁')))),
        IsSquareValue (G i).toGraphData (kiteFrame Δ η x ∘ rectMap A B η w₁) (oppositeLine T) X₂ τ
            X₁' cp ∧
        b i = bl ++ (oppositeLine T ++ br) ∧
        bl.length = {u ∈ Ioo (0 : ℝ) 1 |
          kiteFrame Δ η x ⟨A * u, η⟩ ∈ (G i).support}.ncard ∧
        r i = rr ∧ l i = ll ∧
        HEq (c i) (S₀ ≫ inWord (o := lineLetter)
          (L' := (bl ++ (oppositeLine T ++ br)) ++ (rr ++ (t ++ ll))) [] (rr ++ (t ++ ll)) rfl rfl
          (inWord (o := lineLetter) (L' := bl ++ (oppositeLine T ++ br)) bl br rfl rfl
            (windowMate cp))) := by
  obtain ⟨B₀, hB₀, hstrip⟩ := exists_strip hC G i₀ hd hK ha H
  filter_upwards [hB₀.eventually_cofinite_notMem] with A hA
  by_cases hI : 0 < A ∧ A < 1
  swap
  · exact .of_forall fun B h0 h1 h2 => absurd ⟨h0, h1.trans h2⟩ hI
  obtain ⟨B₁, hB₁, hstrip'⟩ := hstrip A hA hI.1 hI.2
  filter_upwards [hB₁.eventually_cofinite_notMem] with B hB h0 h1 h2 hwA hwB hKk
  obtain ⟨η0, η4⟩ := hη
  have hp0 : 0 ≤ p := hp ▸ div_nonneg (by linarith) (by linarith)
  have dis : ∀ x₀ x₁ : ℝ, 0 ≤ x₀ → x₀ ≤ x₁ → x₁ ≤ 1 → (∀ u ∈ Icc x₀ x₁, u ∉ Ioo A B) →
      Disjoint ((k ∘ rectMap x₀ x₁ 0 p) '' unitSquare) K := fun x₀ x₁ g0 g1 g2 hout =>
    disjoint_left.2 <| by
      rintro _ ⟨z, hz, rfl⟩ hzK
      obtain ⟨m1, m2⟩ := rectMap_mem g1 hp0 hz
      exact hout _ m1 (hKk _ ⟨g0.trans m1.1, m1.2.trans g2⟩ _ m2 hzK)
  obtain ⟨bl, br, X₂, τ, X₁', rr, ll, S₀, hout, hmid⟩ := hstrip' B hB h1 h2
    (dis 0 A le_rfl h0.le hI.2.le fun u hu hu' => by linarith [hu.2, hu'.1])
    (dis B 1 (by linarith) h2.le le_rfl fun u hu hu' => by linarith [hu.1, hu'.2])
  refine ⟨bl, br, X₂, τ, X₁', rr, ll, S₀, fun i => ?_⟩
  obtain ⟨T, cp, Hm, eb, er, el, ec⟩ := hmid i
  obtain ⟨⟨X, tl, cl, Hl⟩, -⟩ := hout i
  have hmono : ∀ {u u' : ℝ}, u ≤ u' → kiteAbscissa η u ≤ kiteAbscissa η u' := fun h => by
    simp only [kiteAbscissa]
    nlinarith
  refine ⟨T, cp, Hm.congr fun z hz => ?_, eb, ?_, er, el, ec⟩
  · obtain ⟨m1, m2⟩ := rectMap_mem h1.le hw.le hz
    have e1 : rectMap A B 0 p z = ⟨(rectMap A B η w₁ z).re,
        ((rectMap A B η w₁ z).im - η) / (1 - 2 * η)⟩ := by
      rw [rectMap_apply, rectMap_apply, hp]
      apply Complex.ext <;> simp
      ring
    rw [Function.comp_apply, e1, hk _ _ m2.1 ?_ ?_]
    · rfl
    · linarith [hmono m1.1, m2.2]
    · linarith [hmono m1.2, m2.2]
  · rw [Hl.length_bottom (G i) (isEmbeddedDisc_columns hd h0 hI.2).1]
    congr 1
    ext u
    simp only [mem_ofPred_eq, and_congr_right_iff]
    intro hu
    have hAu : A * u < 1 := by nlinarith [hu.2]
    have e1 : rectMap 0 A 0 p ⟨u, 0⟩ = ⟨A * u, (η - η) / (1 - 2 * η)⟩ := by
      rw [rectMap_apply]
      apply Complex.ext <;> simp
    rw [Function.comp_apply, e1, hk _ _ le_rfl ?_ ?_]
    · simp only [kiteAbscissa]
      nlinarith [mul_pos h0 hu.1]
    · simp only [kiteAbscissa]
      nlinarith

end BordismPresentation.StringNets
