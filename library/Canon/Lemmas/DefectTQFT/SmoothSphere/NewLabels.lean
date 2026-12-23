/-
New labels on the simplices of a complex.
-/
import Canon.Lemmas.DefectTQFT.Bord.SupportPoints
import Canon.Lemmas.DefectTQFT.SmoothBord.OpenSimplex
import Canon.Lemmas.DefectTQFT.SmoothBord.SameComplex
import Canon.Lemmas.FurtherTheory.PointDefects.Raise
import Canon.Lemmas.OrientedStratified.CoordinateSign

/-!
# New labels

The simplices of a complex may be given other labels and signs; the realisation stays the same.

## Main definitions

* `DefectTQFT.StratifiedComplex.withLabels`: the complex with new labels and signs.
* `DefectTQFT.StratifiedComplex.congrSpace`: complexes with the same simplices have the same points.

## Main results

* `DefectTQFT.StratifiedComplex.exists_isLabelledTriangulation_of_support_eq`,
  `DefectTQFT.StratifiedComplex.exists_isLabelledTriangulation`: labels and signs from a manifold.
-/

open Set Topology Filter
open OrientedStratified SignedModel
open FurtherTheory.PointDefects (support_eq_of_faces points_eq_of_faces)

universe u w

namespace DefectTQFT.StratifiedComplex

variable {n n' c c' : ℕ} {L : Fin (n + 1) → Type u} {L' : Fin (n' + 1) → Type u}

open Classical in
/-- The simplices of `P` with the labels `lab` and the signs `o`. -/
noncomputable def withLabels (P : StratifiedComplex L c) (lab : ∀ s ∈ P.faces, Σ i, L' i)
    (o : Finset ℕ → ℤˣ) (h : ∀ s hs, s.card + c' ≤ (lab s hs).1 + 1) :
    StratifiedComplex L' c' where
  label s := if hs : s ∈ P.faces then some (lab s hs) else none
  label_empty := dif_neg fun h => (nonempty_of_mem_faces h).ne_empty rfl
  finite_faces := P.finite_faces.subset fun s hs => by
    rw [Set.mem_ofPred_eq] at hs
    split_ifs at hs with h
    · exact h
    · simp at hs
  isSome_of_subset s t hs hts ht := by
    split_ifs at hs with h
    · rw [dif_pos (show t ∈ P.faces from P.isSome_of_subset h hts ht)]
      rfl
    · simp at hs
  card_le s x hx := by
    split_ifs at hx with hs
    rw [← Option.some_inj.1 hx]
    exact h s hs
  orient := topOrient (fun s => if hs : s ∈ P.faces then some (lab s hs) else none) c' o
  orient_eq_one := topOrient_eq_one _ _ _

section

variable {P : StratifiedComplex L c} {lab : ∀ s ∈ P.faces, Σ i, L' i} {o : Finset ℕ → ℤˣ}
  {h : ∀ s hs, s.card + c' ≤ (lab s hs).1 + 1}

theorem label_withLabels {s : Finset ℕ} (hs : s ∈ P.faces) :
    (P.withLabels lab o h).label s = some (lab s hs) :=
  dif_pos hs

theorem faces_withLabels : (P.withLabels lab o h).faces = P.faces := by
  ext s
  refine ⟨fun hs => ?_, fun hs => mem_faces.2 (by rw [label_withLabels hs]; rfl)⟩
  by_contra hn
  have h1 : (P.withLabels lab o h).label s = none := dif_neg hn
  rw [mem_faces, h1] at hs
  simp at hs

theorem orient_withLabels {s : Finset ℕ} (hs : (P.withLabels lab o h).IsTop s) :
    (P.withLabels lab o h).orient s = o s :=
  if_pos hs

end

variable {P : StratifiedComplex L c} {S : StratifiedComplex L' c'} (h : S.faces = P.faces)

/-- Complexes with the same simplices have the same points. -/
def congrSpace : S.Space ≃ₜ P.Space :=
  Homeomorph.setCongr (points_eq_of_faces h)

/-- Open simplices are connected. -/
theorem isPreconnected_support_eq (P : StratifiedComplex L c) (s : Finset ℕ) :
    IsPreconnected {x : P.Space | P.support x.1 = s} := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  refine Convex.isPreconnected fun x hx y hy a b ha hb hab => ?_
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  have hs : s ∈ P.faces := hx ▸ x.2.2.2.1
  have hpos : ∀ z : P.Space, P.support z.1 = s → ∀ v ∈ s, 0 < z.1 v := fun z hz v hv =>
    lt_of_le_of_ne (z.2.1 v) ((ne_zero_iff_mem_support z v).2 (hz.symm ▸ hv)).symm
  have h0 : ∀ v ∈ s, 0 < (a • x.1 + b • y.1) v := fun v hv => by
    have h1 := hpos x hx v hv
    have h2 := hpos y hy v hv
    rcases ha.eq_or_lt with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      simpa using h2
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' h1) (mul_nonneg hb h2.le)
  have h0' : ∀ v ∉ s, (a • x.1 + b • y.1) v = 0 := fun v hv => by
    simp [eq_zero_of_support_subset x hx.le hv, eq_zero_of_support_subset y hy.le hv]
  refine ⟨⟨a • x.1 + b • y.1, mem_points_of_mem_faces hs (fun v => ?_) h0' ?_⟩, ?_, rfl⟩
  · exact add_nonneg (mul_nonneg ha (x.2.1 v)) (mul_nonneg hb (y.2.1 v))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_eq_one P x (subset_vertexFinset hs) hx.le, sum_eq_one P y (subset_vertexFinset hs) hy.le,
      mul_one, hab]
  · ext v
    rw [mem_support]
    exact ⟨fun h => by_contra fun hv => h.2 (h0' v hv), fun hv =>
      ⟨subset_vertexFinset hs hv, (h0 v hv).ne'⟩⟩

section Strata

variable {d j : ℕ} {X : Type w} [TopologicalSpace X] {C : ∀ j, Set (Fin j → ℝ)}
  {M : Stratification C d X}

section

variable {k : X → Σ i, L i} {h : P.Space ≃ₜ X} (hl : ∀ x, P.labelAt x = some (k (h x)))
  (hk : ∀ x, ∃ j, j + c = ((k x).1 : ℕ) ∧ x ∈ M.stratum j) {s : Finset ℕ} (hs : s.card = j + 1)
  (hT : P.IsTop s)

include hl hk hT

/-- Topological coordinates near a point inside a top simplex. -/
theorem exists_eventually_hasTopCoordinates (z : M.stratum j) (hz : P.support (h.symm z).1 = s) :
    ∃ σ, ∀ᶠ y : M.stratum j in 𝓝 z,
      M.HasTopCoordinates j σ (fun y => simplexCoords hs (h.symm y).1) y := by
  subst hz
  have hp := isPart_of_labelAt_eq hl hk j
  obtain ⟨c, hc, hzc⟩ := (M.strataAtlas j).exists_mem_source z
  have hi := hp.mem_interior hT hzc
  obtain ⟨U, q, hU, hzU, hq, hqi, hqy⟩ :=
    hp.exists_injOn_simplexCoords hzc hi hs (hp.eventually_support_eq hT)
  obtain ⟨τ, hτ⟩ := exists_hasLocalDegree hU hq hqi hzU
  refine ⟨τ * (c z).1, ?_⟩
  filter_upwards [eventually_fst_eq hzc, eventually_eventually_nhds.2 hqy,
    ((continuous_subtype_val.comp continuous_snd).continuousAt.comp
      (c.continuousAt hzc)).eventually (hτ.eventually hU hq hqi hzU)] with y hy hqy hτy
  refine ⟨y.2, c, hc, hy.1, q, ?_, hqy⟩
  rw [show (c y).1 = (c z).1 from hy.2, mul_assoc, Int.units_mul_self, mul_one]
  exact hτy

/-- The coordinates of a top simplex have one sign. -/
theorem exists_hasTopCoordinates : ∃ σ, ∀ x, P.support x.1 = s →
    M.HasTopCoordinates j σ (fun y => simplexCoords hs (h.symm y).1) (h x) := by
  have hp := isPart_of_labelAt_eq hl hk j
  have hmem (x : P.Space) (hx : P.support x.1 = s) : h x ∈ M.stratum j := by
    obtain ⟨i, hi, hxi⟩ := hk (h x)
    obtain ⟨y, hy, hc⟩ := hT
    have h1 : P.labelAt x = P.label s := congrArg P.label hx
    obtain rfl := Option.some_inj.1 (hy.symm.trans (h1.symm.trans (hl x)))
    rwa [show j = i by omega]
  let O : Set (M.stratum j) := {y | P.support (h.symm y).1 = s}
  have hO : IsPreconnected O := by
    refine (IsInducing.subtypeVal.comp hp.isOpenEmbedding.isInducing).isPreconnected_image.1 ?_
    convert P.isPreconnected_support_eq s using 1
    ext x
    refine ⟨?_, fun hx => ⟨⟨h x, hmem x hx⟩, ?_, h.symm_apply_apply x⟩⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · exact (congrArg (fun x : P.Space => P.support x.1) (h.symm_apply_apply x)).trans hx
  let A (σ : ℤˣ) : Set (M.stratum j) := {y | ∀ᶠ z : M.stratum j in 𝓝 y,
    P.support (h.symm z).1 = s ∧ M.HasTopCoordinates j σ (fun y => simplexCoords hs (h.symm y).1) z}
  have hA (σ) : IsOpen (A σ) := isOpen_setOfPred_eventually_nhds
  have hOA : O ⊆ A 1 ∪ A (-1) := fun y hy => by
    obtain ⟨σ, hσ⟩ := exists_eventually_hasTopCoordinates hl hk hs hT y hy
    have h1 := (hp.eventually_support_eq (z := y) (by exact hy.symm ▸ hT)).mono
      fun z hz => hz.trans hy
    rcases Int.units_eq_one_or σ with rfl | rfl
    exacts [Or.inl (h1.and hσ), Or.inr (h1.and hσ)]
  have hd : Disjoint (A 1) (A (-1)) := by
    refine disjoint_left.2 fun y h1 h2 => ?_
    obtain ⟨hy, h1⟩ := h1.self_of_nhds
    obtain ⟨c, hc, hyc⟩ := (M.strataAtlas j).exists_mem_source y
    have hi := hp.mem_interior (by exact hy.symm ▸ hT) hyc
    obtain ⟨g, hg, hgy⟩ := h1.exists_of_mem hc hyc hi
    obtain ⟨g', hg', hgy'⟩ := h2.self_of_nhds.2.exists_of_mem hc hyc hi
    have h3 := hg.unique (hg'.congr (eventuallyEq_of_chart hyc hi (by
      filter_upwards [hgy, hgy'] with z h1 h2
      exact h2.symm.trans h1)))
    exact absurd (mul_right_cancel h3) (by decide)
  obtain ⟨σ, hσ⟩ : ∃ σ, O ⊆ A σ := (O.eq_empty_or_nonempty).elim
    (fun h => ⟨1, h ▸ empty_subset _⟩) fun ⟨y, hy⟩ => (hOA hy).elim
      (fun h => ⟨1, hO.subset_left_of_subset_union (hA 1) (hA (-1)) hd hOA ⟨y, hy, h⟩⟩)
      fun h => ⟨-1, hO.subset_right_of_subset_union (hA 1) (hA (-1)) hd hOA ⟨y, hy, h⟩⟩
  exact ⟨σ, fun x hx => (hσ (a := ⟨h x, hmem x hx⟩) ((congrArg (fun x : P.Space => P.support x.1)
    (h.symm_apply_apply x)).trans hx)).self_of_nhds.2⟩

end

/-- A simplex whose inside lies in one stratum has at most its dimension. -/
theorem card_le_of_mem_stratum {φ : P.Space ≃ₜ X} {s : Finset ℕ} (hs : s ∈ P.faces)
    (hj : ∀ x, P.support x.1 = s → φ x ∈ M.stratum j) : s.card ≤ j + 1 := by
  obtain ⟨x, hx⟩ := exists_support_eq hs
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (nonempty_of_mem_faces hs).card_pos.ne'
  obtain ⟨U, w, hU, hw, hwU, hUs⟩ := exists_simplexPoint hi hs
  have hγ : ∀ p ∈ U, ∃ z : M.stratum j, φ.symm z = w p := fun p hp =>
    ⟨⟨_, hj _ (hwU p hp).1⟩, φ.symm_apply_apply _⟩
  have : Nonempty (M.stratum j) := ⟨⟨_, hj x hx⟩⟩
  choose! γ hγ using hγ
  obtain ⟨c, -, hc⟩ := (M.strataAtlas j).exists_mem_source (γ (simplexCoords hi x.1))
  obtain ⟨V, hV, -, ho, hf, hfi⟩ := exists_injOn_chart hU ((φ.symm.isInducing.comp
    IsInducing.subtypeVal).continuousOn_iff.2 (hw.congr hγ)) (fun p hp q hq h => by
      rw [← (hwU p hp).2, ← (hwU q hq).2, ← hγ p hp, ← hγ q hq, h]) hc
  have h1 := Brouwer.finrank_le_of_continuousOn_injOn ho
    ⟨simplexCoords hi x.1, hUs x hx, show γ _ ∈ V from mem_of_mem_nhds hV⟩ hf hfi
  simp only [Module.finrank_fin_fun] at h1
  omega

/-- **Labels from a manifold**: a homeomorphism from the realisation of a complex to a manifold with
labelled oriented strata becomes a triangulation after new labels and signs, if all points inside a
simplex have the same label. -/
theorem exists_isLabelledTriangulation_of_support_eq {k : X → Σ i, L' i} {φ : P.Space ≃ₜ X}
    (hk : ∀ x, ∃ j, j + c' = ((k x).1 : ℕ) ∧ x ∈ M.stratum j)
    (h : ∀ x y : P.Space, P.support x.1 = P.support y.1 → k (φ x) = k (φ y)) :
    ∃ (S : StratifiedComplex L' c') (hS : S.faces = P.faces),
      S.IsLabelledTriangulation M k ((congrSpace hS).trans φ) := by
  choose x hx using fun s (hs : s ∈ P.faces) => exists_support_eq hs
  let lab (s) (hs : s ∈ P.faces) : Σ i, L' i := k (φ (x s hs))
  have hcard (s hs) : s.card + c' ≤ (lab s hs).1 + 1 := by
    obtain ⟨j, hj, hxj⟩ := hk (φ (x s hs))
    have := card_le_of_mem_stratum hs (φ := φ) (M := M) (j := j) fun y hy => by
      obtain ⟨i, hi, hyi⟩ := hk (φ y)
      rw [h y (x s hs) (hy.trans (hx s hs).symm)] at hi
      rwa [show j = i by omega]
    show s.card + c' ≤ (k (φ (x s hs))).1 + 1
    omega
  have hl (o) (y : (P.withLabels lab o hcard).Space) : (P.withLabels lab o hcard).labelAt y =
      some (k (((congrSpace faces_withLabels).trans φ) y)) := by
    have hy : P.support y.1 ∈ P.faces := (congrSpace faces_withLabels y).2.2.2.1
    rw [labelAt, support_eq_of_faces faces_withLabels, label_withLabels hy]
    exact congrArg some (h _ (congrSpace faces_withLabels y) (hx _ hy))
  let K := P.withLabels lab 1 hcard
  let ψ : K.Space ≃ₜ X := (congrSpace faces_withLabels).trans φ
  have ho (s : Finset ℕ) : ∃ σ, K.IsTop s → ∀ {j} (hs : s.card = j + 1) {x}, K.support x.1 = s →
      M.HasTopCoordinates j σ (fun y => simplexCoords hs (ψ.symm y).1) (ψ x) := by
    by_cases hT : K.IsTop s
    · obtain ⟨j, hs⟩ := Nat.exists_eq_succ_of_ne_zero
        (nonempty_of_mem_faces hT.mem_faces).card_pos.ne'
      obtain ⟨σ, hσ⟩ := exists_hasTopCoordinates (hl 1) hk hs hT
      refine ⟨σ, fun _ i hi x hx => ?_⟩
      obtain rfl : i = j := by omega
      exact hσ x hx
    · exact ⟨1, fun h => (hT h).elim⟩
  choose o ho using ho
  refine ⟨P.withLabels lab o hcard, faces_withLabels, hl o, fun {j s} hs hT x hx => ?_⟩
  rw [orient_withLabels hT]
  exact ho s hT hs hx

/-- **Labels from a manifold**: this is so when each open simplex lies in one stratum and the labels
are constant on the components of the strata. -/
theorem exists_isLabelledTriangulation {k : X → Σ i, L' i} {φ : P.Space ≃ₜ X}
    (h : ∀ s ∈ P.faces, ∃ j, ∀ x, P.support x.1 = s → φ x ∈ M.stratum j)
    (hk : ∀ j, ∀ x ∈ M.stratum j, ((k x).1 : ℕ) = j + c')
    (hk' : ∀ j, IsLocallyConstant fun x : M.stratum j => k x) :
    ∃ (S : StratifiedComplex L' c') (hS : S.faces = P.faces),
      S.IsLabelledTriangulation M k ((congrSpace hS).trans φ) := by
  refine exists_isLabelledTriangulation_of_support_eq (fun x => ?_) fun x y hxy => ?_
  · obtain ⟨j, hj⟩ := M.exists_mem_stratum x
    exact ⟨j, (hk j x hj).symm, hj⟩
  · obtain ⟨j, hj⟩ := h _ y.2.2.2.1
    have := isPreconnected_iff_preconnectedSpace.1 (P.isPreconnected_support_eq (P.support y.1))
    have h1 := (hk' j).comp_continuous (f := fun z : {z : P.Space | P.support z.1 = _} =>
      (⟨φ z, hj z z.2⟩ : M.stratum j)) (by fun_prop)
    exact h1.apply_eq_of_preconnectedSpace ⟨x, hxy⟩ ⟨y, rfl⟩

end Strata

end DefectTQFT.StratifiedComplex
