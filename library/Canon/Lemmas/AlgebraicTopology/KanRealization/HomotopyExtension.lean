/-
The homotopy extension property of a subcomplex.
-/
import Canon.Lemmas.AlgebraicTopology.KanRealization.Maps
import Mathlib.Topology.CompactOpen

/-!
# Homotopy extension for subcomplexes

* `SSet.exists_simplex_retraction`: the cylinder on a simplex retracts onto its base and its
  boundary, by projection from a point above the barycentre.
* `SSet.exists_homotopy_extend`: a homotopy on the realisation of a subcomplex extends over the
  realisation of the whole simplicial set, from any map that extends its starting map.
-/

noncomputable section

universe u v

open CategoryTheory Simplicial Opposite Limits

namespace SSet

variable {X : SSet.{u}}

/-- The cylinder on a simplex retracts onto the union of its base and the cylinder on the
boundary. -/
theorem exists_simplex_retraction (n : ℕ) :
    ∃ r : C(unitInterval × _root_.stdSimplex ℝ (Fin (n + 1)),
        unitInterval × _root_.stdSimplex ℝ (Fin (n + 1))),
      (∀ p, (r p).1 = 0 ∨ ∃ j, (r p).2 j = 0) ∧
        ∀ p, (p.1 = 0 ∨ ∃ j, p.2 j = 0) → r p = p := by
  let β : ℝ := 1 / (n + 1)
  have hβ : 0 < β := by positivity
  have hβn : ((n + 1 : ℕ) : ℝ) * β = 1 := by
    simp only [β]
    push_cast
    field_simp
  -- the gauge of the simplex seen from the barycentre
  let μ : _root_.stdSimplex ℝ (Fin (n + 1)) → ℝ := fun t =>
    Finset.univ.sup' Finset.univ_nonempty fun j => 1 - t j / β
  have hμc : Continuous μ := Continuous.finset_sup'_apply _ fun j _ =>
    continuous_const.sub (((continuous_apply j).comp continuous_subtype_val).div_const _)
  have hμge : ∀ t j, 1 - t j / β ≤ μ t := fun t j =>
    Finset.le_sup' (fun j => 1 - t j / β) (Finset.mem_univ j)
  have hμle : ∀ t, μ t ≤ 1 := fun t => Finset.sup'_le _ _ fun j _ => by
    have := div_nonneg (_root_.stdSimplex.zero_le t j) hβ.le
    linarith
  have hμone : ∀ t, (∃ j, t j = 0) → μ t = 1 := fun t ⟨j, hj⟩ => by
    refine le_antisymm (hμle t) (le_trans ?_ (hμge t j))
    simp [hj]
  let D : unitInterval × _root_.stdSimplex ℝ (Fin (n + 1)) → ℝ := fun p =>
    max (2 - (p.1 : ℝ)) (2 * μ p.2)
  have hDc : Continuous D := (continuous_const.sub
    (continuous_subtype_val.comp continuous_fst)).max
    (continuous_const.mul (hμc.comp continuous_snd))
  have hD1 : ∀ p, 1 ≤ D p := fun p => le_max_of_le_left (by linarith [p.1.2.2])
  have hD0 : ∀ p, 0 < D p := fun p => lt_of_lt_of_le one_pos (hD1 p)
  let T : unitInterval × _root_.stdSimplex ℝ (Fin (n + 1)) → Fin (n + 1) → ℝ := fun p j =>
    β + 2 / D p * (p.2 j - β)
  have hT : ∀ p, T p ∈ _root_.stdSimplex ℝ (Fin (n + 1)) := by
    intro p
    refine ⟨fun j => ?_, ?_⟩
    · have h1 : -(μ p.2 * β) ≤ p.2 j - β := by
        have h := mul_le_mul_of_nonneg_right (hμge p.2 j) hβ.le
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hβ.ne'] at h
        linarith
      have h2 : 2 * μ p.2 / D p ≤ 1 := (div_le_one (hD0 p)).2 (le_max_right _ _)
      have h3 : 2 / D p * -(μ p.2 * β) ≤ 2 / D p * (p.2 j - β) :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg zero_le_two (hD0 p).le)
      have h4 : 2 * μ p.2 / D p * β ≤ β := mul_le_of_le_one_left hβ.le h2
      have h5 : 2 / D p * -(μ p.2 * β) = -(2 * μ p.2 / D p * β) := by ring
      simp only [T]
      linarith
    · simp only [T]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        _root_.stdSimplex.sum_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hβn]
      ring
  let H : unitInterval × _root_.stdSimplex ℝ (Fin (n + 1)) → ℝ := fun p =>
    2 * (1 - (2 - (p.1 : ℝ)) / D p)
  have hH : ∀ p, H p ∈ unitInterval := by
    intro p
    have h1 : (2 - (p.1 : ℝ)) / D p ≤ 1 := (div_le_one (hD0 p)).2 (le_max_left _ _)
    have h2 : D p ≤ 2 * (2 - (p.1 : ℝ)) :=
      max_le (by linarith [p.1.2.2]) (by linarith [p.1.2.2, hμle p.2])
    have h3 : 1 / 2 ≤ (2 - (p.1 : ℝ)) / D p := by
      rw [le_div_iff₀ (hD0 p)]
      linarith
    simp only [H, Set.mem_Icc]
    constructor <;> linarith
  refine ⟨⟨fun p => (⟨H p, hH p⟩, ⟨T p, hT p⟩), ?_⟩, fun p => ?_, fun p hp => ?_⟩
  · refine Continuous.prodMk (Continuous.subtype_mk (continuous_const.mul (continuous_const.sub
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div hDc
        fun p => (hD0 p).ne'))) _) (Continuous.subtype_mk (continuous_pi fun j => ?_) _)
    exact continuous_const.add ((continuous_const.div hDc fun p => (hD0 p).ne').mul
      (((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)).sub
        continuous_const))
  · rcases le_or_gt (2 * μ p.2) (2 - (p.1 : ℝ)) with h | h
    · refine Or.inl (Subtype.ext ?_)
      change 2 * (1 - (2 - (p.1 : ℝ)) / D p) = 0
      rw [show D p = 2 - (p.1 : ℝ) from max_eq_left h, div_self]
      · ring
      · linarith [p.1.2.2]
    · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        fun j => 1 - p.2 j / β
      refine Or.inr ⟨j, ?_⟩
      change T p j = 0
      have hμ0 : μ p.2 ≠ 0 := by
        intro h0
        rw [h0] at h
        linarith [p.1.2.2]
      have hjβ : p.2 j - β = -(μ p.2 * β) := by
        rw [show μ p.2 = 1 - p.2 j / β from hj, sub_mul, one_mul, div_mul_cancel₀ _ hβ.ne']
        ring
      simp only [T]
      rw [show D p = 2 * μ p.2 from max_eq_right h.le, hjβ]
      field_simp
      ring
  · have hD2 : D p = 2 := by
      rcases hp with hp | hp
      · have h0 : (p.1 : ℝ) = 0 := by rw [hp]; rfl
        change max (2 - (p.1 : ℝ)) (2 * μ p.2) = 2
        rw [h0, sub_zero]
        exact max_eq_left (by linarith [hμle p.2])
      · change max (2 - (p.1 : ℝ)) (2 * μ p.2) = 2
        rw [hμone p.2 hp, mul_one]
        exact max_eq_right (by linarith [p.1.2.1])
    refine Prod.ext (Subtype.ext ?_) (_root_.stdSimplex.ext (funext fun j => ?_))
    · change 2 * (1 - (2 - (p.1 : ℝ)) / D p) = p.1
      rw [hD2]
      ring
    · change β + 2 / D p * (p.2 j - β) = p.2 j
      rw [hD2]
      ring

/-- A homotopy on the realisation of a subcomplex extends over the whole realisation, from any
map that extends the starting map. -/
theorem exists_homotopy_extend {Z : Type v} [TopologicalSpace Z] (A : X.Subcomplex)
    (f : C(SSet.toTop.obj X, Z))
    (H : C(unitInterval × SSet.toTop.obj (A : SSet.{u}), Z))
    (h0 : ∀ a, H (0, a) = f (SSet.toTop.map A.ι a)) :
    ∃ G : C(unitInterval × SSet.toTop.obj X, Z), (∀ x, G (0, x) = f x) ∧
      ∀ p : unitInterval × SSet.toTop.obj (A : SSet.{u}),
        G (p.1, SSet.toTop.map A.ι p.2) = H p := by
  classical
  have hι := isClosedEmbedding_toTop_map A.ι
  let e := hι.isEmbedding.toHomeomorph
  let flip : C(SSet.toTop.obj (A : SSet.{u}), C(unitInterval, Z)) :=
    ContinuousMap.curry (H.comp ⟨fun p => (p.2, p.1), continuous_snd.prodMk continuous_fst⟩)
  let g : C(Set.range (SSet.toTop.map A.ι), C(unitInterval, Z)) :=
    flip.comp ⟨e.symm, e.symm.continuous⟩
  have hg : ∀ a : Set.range (SSet.toTop.map A.ι), g a 0 = f a.1 := fun a => by
    obtain ⟨x, rfl⟩ := e.surjective a
    change H (0, e.symm (e x)) = f (SSet.toTop.map A.ι x)
    rw [e.symm_apply_apply, h0]
  suffices hcells : ∀ n (σ : X.nonDegenerate n)
      (b : {t : _root_.stdSimplex ℝ (Fin (n + 1)) // ∃ j, t j = 0} → C(unitInterval, Z)),
      Continuous b → (∀ t, b t 0 = f (simplexMap σ.1 t.1)) →
      ∃ c : C(_root_.stdSimplex ℝ (Fin (n + 1)), C(unitInterval, Z)),
        (∀ t, c t.1 = b t) ∧ ∀ t, c t 0 = f (simplexMap σ.1 t) by
    obtain ⟨G, hGS, hG0⟩ := exists_extend_cells (Set.range (SSet.toTop.map A.ι))
      hι.isClosed_range
      (fun n σ t s ht hs h => (simplexMap_mem_range_toTop_map_iff A σ s hs).2
        ((simplexMap_mem_range_toTop_map_iff A σ t ht).1 h))
      g (fun x v => v 0 = f x) hg fun n σ _ => hcells n σ
    refine ⟨⟨fun p => G p.2 p.1, (ContinuousMap.continuous_uncurry_of_continuous G).comp
      (continuous_snd.prodMk continuous_fst)⟩, hG0, fun p => ?_⟩
    change G (SSet.toTop.map A.ι p.2) p.1 = H p
    refine (DFunLike.congr_fun (hGS (e p.2)) p.1).trans ?_
    change H (p.1, e.symm (e p.2)) = H p
    rw [e.symm_apply_apply]
  intro n σ b hb hb0
  obtain ⟨r, hr, hr'⟩ := exists_simplex_retraction n
  let B : Set (_root_.stdSimplex ℝ (Fin (n + 1))) := {t | ∃ j, t j = 0}
  let F : unitInterval × _root_.stdSimplex ℝ (Fin (n + 1)) → Z := fun p =>
    if hp : p.2 ∈ B then b ⟨p.2, hp⟩ p.1 else f (simplexMap σ.1 p.2)
  let S₀ : Set (unitInterval × _root_.stdSimplex ℝ (Fin (n + 1))) := {p | p.1 = 0}
  let S₁ : Set (unitInterval × _root_.stdSimplex ℝ (Fin (n + 1))) := {p | p.2 ∈ B}
  have hF₀ : ContinuousOn F S₀ := by
    refine ((f.continuous.comp ((simplexMap σ.1).continuous.comp
      continuous_snd)).continuousOn).congr fun p hp => ?_
    by_cases hB : p.2 ∈ B
    · rw [show F p = b ⟨p.2, hB⟩ p.1 from dif_pos hB, show p.1 = 0 from hp]
      exact hb0 ⟨p.2, hB⟩
    · exact dif_neg hB
  have hF₁ : ContinuousOn F S₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun p : S₁ => b ⟨p.1.2, p.2⟩ p.1.1 :=
      (ContinuousMap.continuous_uncurry_of_continuous ⟨b, hb⟩).comp
        (((continuous_snd.comp continuous_subtype_val).subtype_mk _).prodMk
          (continuous_fst.comp continuous_subtype_val))
    exact hc.congr fun p => (dif_pos p.2 : F p.1 = b ⟨p.1.2, p.2⟩ p.1.1).symm
  have hF : ContinuousOn F (S₀ ∪ S₁) := hF₀.union_of_isClosed hF₁
    (isClosed_eq continuous_fst continuous_const)
    ((isClosed_exists_eq_zero n).preimage continuous_snd)
  have hcF : Continuous fun p => F (r p) :=
    hF.comp_continuous r.continuous fun p => (hr p).imp id id
  refine ⟨ContinuousMap.curry ⟨fun p => F (r (p.2, p.1)),
    hcF.comp (continuous_snd.prodMk continuous_fst)⟩, fun t => ContinuousMap.ext fun s => ?_,
    fun t => ?_⟩
  · change F (r (s, t.1)) = b t s
    rw [hr' _ (Or.inr t.2)]
    exact dif_pos (show t.1 ∈ B from t.2)
  · change F (r (0, t)) = f (simplexMap σ.1 t)
    rw [hr' _ (Or.inl rfl)]
    by_cases hB : t ∈ B
    · exact (dif_pos hB).trans (hb0 ⟨t, hB⟩)
    · exact dif_neg hB

end SSet
