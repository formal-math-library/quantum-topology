/-
Links of vertices of embedded complexes.
-/
import Canon.Lemmas.DefectTQFT.Bord.MapLaws
import Mathlib.Algebra.BigOperators.Field

/-!
# Links of embedded complexes

If a complex is put into a real vector space linearly on simplices, a linear form that is positive
on the edges at a vertex sends the star of the vertex radially onto an affine section, linearly on
the link.  A complex embedded onto this section with the same labels and orientations is then
isomorphic to the link.

* `DefectTQFT.StratifiedComplex.radialPlace`: where the radial projection puts a vertex.
* `DefectTQFT.StratifiedComplex.exists_iso_link`: the isomorphism.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The radial projection from `g p` of the vertices to the section on which `φ` is `1`. -/
def radialPlace (g : ℕ → V) (p : ℕ) (φ : V →ₗ[ℝ] ℝ) (q : ℕ) : V :=
  (φ (g q - g p))⁻¹ • (g q - g p)

variable {P : StratifiedComplex L c} {Q : StratifiedComplex L (c + 1)} {g g' : ℕ → V} {p : ℕ}
  {φ : V →ₗ[ℝ] ℝ}

/-- A point of the link, moved towards the vertex, is a point of the complex on the same ray. -/
theorem exists_lift_link (hφ : ∀ q ∈ (P.link p).vertices, 0 < φ (g q - g p))
    (z : (P.link p).Space) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ t : ℝ, 0 < t → t * σ < 1 → ∃ x : P.Space,
      x.1 p = 1 - t * σ ∧ (∀ q, q ≠ p → x.1 q = t * (z.1 q / φ (g q - g p))) ∧
      evalAt P g x = g p + t • evalAt (P.link p) (radialPlace g p φ) z ∧
      P.labelAt x = (P.link p).labelAt z := by
  classical
  set e := (P.link p).support z.1
  obtain ⟨hpe, hne, hins⟩ := mem_faces_link.1 z.2.2.2.1
  have heV : e ⊆ (P.link p).vertexFinset := filter_subset _ _
  have hpos : ∀ q ∈ e, 0 < z.1 q / φ (g q - g p) := fun q hq =>
    div_pos ((z.2.1 q).lt_of_ne' ((ne_zero_iff_mem_support z q).2 hq))
      (hφ q (mem_vertexFinset.1 (heV hq)))
  refine ⟨∑ q ∈ e, z.1 q / φ (g q - g p), sum_pos hpos hne, fun t ht hlt => ?_⟩
  set σ := ∑ q ∈ e, z.1 q / φ (g q - g p)
  let x : ℕ → ℝ := fun q => if q = p then 1 - t * σ else t * (z.1 q / φ (g q - g p))
  have hxe : ∀ q ∈ e, x q = t * (z.1 q / φ (g q - g p)) := fun q hq =>
    if_neg (ne_of_mem_of_not_mem hq hpe)
  have hout : ∀ q ∉ insert p e, x q = 0 := fun q hq => by
    obtain ⟨hqp, hqe⟩ := not_or.1 (mt mem_insert.2 hq)
    simp only [x, if_neg hqp, eq_zero_of_support_subset z subset_rfl hqe, zero_div, mul_zero]
  have h0 : ∀ q, 0 ≤ x q := fun q => by
    by_cases hq : q ∈ insert p e
    · rcases mem_insert.1 hq with hqp | hq
      · simp only [x, if_pos hqp]; linarith
      · rw [hxe q hq]; exact (mul_pos ht (hpos q hq)).le
    · exact (hout q hq).ge
  have hsum : ∑ q ∈ insert p e, x q = 1 := by
    rw [sum_insert hpe, sum_congr rfl hxe, ← mul_sum]
    simp only [x, if_pos]
    ring
  refine ⟨⟨x, mem_points_of_mem_faces hins h0 hout hsum⟩, if_pos rfl, fun q hq => if_neg hq, ?_, ?_⟩
  · rw [evalAt_eq_sum P g _ (subset_vertexFinset hins) fun q hq => ?_,
      evalAt_eq_sum (P.link p) (radialPlace g p φ) z heV subset_rfl, sum_insert hpe, smul_sum]
    · have h1 : (∑ q ∈ e, x q • g q) =
          (∑ q ∈ e, t • z.1 q • radialPlace g p φ q) + (t * σ) • g p := by
        rw [mul_sum, sum_smul, ← sum_add_distrib]
        refine sum_congr rfl fun q hq => ?_
        rw [hxe q hq, radialPlace, smul_smul, smul_smul,
          show t * z.1 q * (φ (g q - g p))⁻¹ = t * (z.1 q / φ (g q - g p)) by
            rw [div_eq_mul_inv, mul_assoc],
          smul_sub, sub_add_cancel]
      rw [show (∑ q ∈ e, (⟨x, mem_points_of_mem_faces hins h0 hout hsum⟩ : P.Space).1 q • g q) =
        _ from h1]
      simp only [x, if_pos, sub_smul, one_smul]
      abel
    · by_contra h
      exact (mem_filter.1 hq).2 (hout q h)
  · rw [labelAt, labelAt, label_link_of_mem z.2.2.2.1]
    congr 1
    ext q
    refine ⟨fun hq => by_contra fun h => (mem_filter.1 hq).2 (hout q h), fun hq =>
      mem_filter.2 ⟨subset_vertexFinset hins hq, ?_⟩⟩
    rcases mem_insert.1 hq with hqp | hq
    · simp only [x, if_pos hqp]
      exact (sub_pos.2 hlt).ne'
    · change x q ≠ 0
      rw [hxe q hq]
      exact (mul_pos ht (hpos q hq)).ne'

/-- A point of the complex in the open star of the vertex, other than the vertex, lies over one
of the link. -/
theorem exists_link_point (hφ : ∀ q ∈ (P.link p).vertices, 0 < φ (g q - g p)) (x : P.Space)
    (hp : 0 < x.1 p) (hx : evalAt P g x ≠ g p) :
    0 < φ (evalAt P g x - g p) ∧ ∃ z : (P.link p).Space,
      evalAt P g x = g p + φ (evalAt P g x - g p) • evalAt (P.link p) (radialPlace g p φ) z := by
  classical
  set s := P.support x.1
  have hsV : s ⊆ P.vertexFinset := filter_subset _ _
  have hps : p ∈ s := (ne_zero_iff_mem_support x p).1 hp.ne'
  have heq : evalAt P g x - g p = ∑ q ∈ s.erase p, x.1 q • (g q - g p) := by
    rw [evalAt_eq_sum P g x hsV subset_rfl]
    simp only [smul_sub, sum_sub_distrib, ← sum_smul]
    rw [sum_erase_eq_sub hps, sum_erase_eq_sub hps, sum_eq_one P x hsV subset_rfl, sub_smul,
      one_smul]
    abel
  have hne : (s.erase p).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h, sum_empty, sub_eq_zero] at heq
    exact hx heq
  have hface : s.erase p ∈ (P.link p).faces :=
    mem_faces_link.2 ⟨notMem_erase _ _, hne, by rw [insert_erase hps]; exact x.2.2.2.1⟩
  have hterm : ∀ q ∈ s.erase p, 0 < x.1 q * φ (g q - g p) := fun q hq =>
    mul_pos ((x.2.1 q).lt_of_ne' ((ne_zero_iff_mem_support x q).2 (mem_of_mem_erase hq)))
      (hφ q (mem_vertexFinset.1 (subset_vertexFinset hface hq)))
  have hT : φ (evalAt P g x - g p) = ∑ q ∈ s.erase p, x.1 q * φ (g q - g p) := by
    rw [heq, map_sum]
    simp
  have hTpos : 0 < φ (evalAt P g x - g p) := hT ▸ sum_pos hterm hne
  let z : ℕ → ℝ := fun q =>
    if q ∈ s.erase p then x.1 q * φ (g q - g p) / φ (evalAt P g x - g p) else 0
  have hz : z ∈ (P.link p).points := mem_points_of_mem_faces hface
    (fun q => by simp only [z]; split_ifs with h <;>
      first | exact div_nonneg (hterm q h).le hTpos.le | exact le_rfl)
    (fun q hq => if_neg hq)
    ((sum_congr rfl fun q hq => if_pos hq).trans (by rw [← Finset.sum_div, ← hT,
      div_self hTpos.ne']))
  refine ⟨hTpos, ⟨z, hz⟩, ?_⟩
  rw [evalAt_eq_sum (P.link p) _ ⟨z, hz⟩ (subset_vertexFinset hface) fun q hq =>
    by_contra fun h => (mem_filter.1 hq).2 (if_neg h), smul_sum, ← sub_eq_iff_eq_add', heq]
  refine sum_congr rfl fun q hq => ?_
  have := (hφ q (mem_vertexFinset.1 (subset_vertexFinset hface hq))).ne'
  rw [← heq, radialPlace, smul_smul, smul_smul]
  congr 1
  simp only [z, if_pos hq]
  field_simp

variable [TopologicalSpace V] [T2Space V] [ContinuousAdd V] [ContinuousSMul ℝ V]

/-- The link of a vertex of an embedded complex is isomorphic to a complex embedded onto the
section of the star by the level set `1` of a linear form positive on the edges at the vertex. -/
theorem exists_iso_link (hg : Function.Injective (evalAt P g))
    (hg' : Function.Injective (evalAt Q g'))
    (hφ : ∀ q ∈ (P.link p).vertices, 0 < φ (g q - g p))
    (hφ' : ∀ y, φ (evalAt Q g' y) = 1)
    (hfrom : ∀ x : P.Space, 0 < x.1 p → evalAt P g x ≠ g p →
      ∃ (t : ℝ) (y : Q.Space), evalAt P g x = g p + t • evalAt Q g' y)
    (hto : ∀ y : Q.Space, ∃ t : ℝ, 0 < t ∧ ∃ x : P.Space,
      0 < x.1 p ∧ evalAt P g x = g p + t • evalAt Q g' y)
    (hlab : ∀ (x : P.Space) (y : Q.Space) (t : ℝ), 0 < t → 0 < x.1 p →
      evalAt P g x = g p + t • evalAt Q g' y → Q.labelAt y = P.labelAt x)
    (horient : ∀ (e t : Finset ℕ) (k : ℕ) (he : e.card = k) (ht : t.card = k)
      (M : Matrix (Fin k) (Fin k) ℝ), (P.link p).IsTop e → Q.IsTop t → M.det ≠ 0 →
      (∀ i, ∑ j, M i j = 1) →
      (∀ i, g' (t.orderEmbOfFin ht i) = ∑ j, M i j • radialPlace g p φ (e.orderEmbOfFin he j)) →
      0 < (((P.link p).orient e : ℤ) : ℝ) * ((Q.orient t : ℤ) : ℝ) * M.det) :
    ∃ E : Iso (P.link p) Q, ∀ (z : (P.link p).Space) (y : Q.Space),
      evalAt (P.link p) (radialPlace g p φ) z = evalAt Q g' y → E.toHomeomorph z = y := by
  have hφz : ∀ z, φ (evalAt (P.link p) (radialPlace g p φ) z) = 1 := fun z => by
    rw [evalAt_eq_sum _ _ z (filter_subset _ _) subset_rfl, map_sum]
    refine (sum_congr rfl fun q hq => ?_).trans
      (sum_eq_one _ z (filter_subset _ _) subset_rfl)
    have := (hφ q (mem_vertexFinset.1 (filter_subset _ _ hq))).ne'
    rw [radialPlace, map_smul, map_smul, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ this, mul_one]
  -- a point of the link and the point over it that is close to the vertex
  have hcan : ∀ (x : P.Space) (t : ℝ) (w : V), evalAt P g x = g p + t • w → φ w = 1 →
      t = φ (evalAt P g x - g p) := fun x t w h hw => by
    rw [h, add_sub_cancel_left, map_smul, hw, smul_eq_mul, mul_one]
  have hne : ∀ {t : ℝ} {w : V}, 0 < t → φ w = 1 → g p + t • w ≠ g p := fun {t w} ht hw h => by
    have := congrArg φ (add_eq_left.1 h)
    rw [map_smul, hw, smul_eq_mul, mul_one, map_zero] at this
    exact ht.ne' this
  have hinj : Function.Injective (evalAt (P.link p) (radialPlace g p φ)) := fun z z' h => by
    obtain ⟨σ, hσ, hl⟩ := exists_lift_link hφ z
    obtain ⟨σ', hσ', hl'⟩ := exists_lift_link hφ z'
    have ht : (0 : ℝ) < (σ + σ' + 1)⁻¹ := inv_pos.2 (by linarith)
    obtain ⟨x, -, hxq, hx, -⟩ := hl _ ht (by
      rw [inv_mul_lt_iff₀ (by linarith : (0 : ℝ) < σ + σ' + 1)]; linarith)
    obtain ⟨x', -, hxq', hx', -⟩ := hl' _ ht (by
      rw [inv_mul_lt_iff₀ (by linarith : (0 : ℝ) < σ + σ' + 1)]; linarith)
    obtain rfl : x = x' := hg (by rw [hx, hx', h])
    refine Subtype.ext (funext fun q => ?_)
    by_cases hq : q ∈ (P.link p).vertexFinset
    · have hqp : q ≠ p := fun hqp => (mem_faces_link.1
        (show ({q} : Finset ℕ) ∈ (P.link p).faces from mem_vertexFinset.1 hq)).1
          (mem_singleton.2 hqp.symm)
      have := mul_left_cancel₀ ht.ne' ((hxq q hqp).symm.trans (hxq' q hqp))
      exact (div_left_inj' (hφ q (mem_vertexFinset.1 hq)).ne').1 this
    · rw [z.2.2.1 q hq, z'.2.2.1 q hq]
  have hmatch : ∀ z, ∃ (t : ℝ) (x : P.Space) (y : Q.Space), 0 < t ∧ 0 < x.1 p ∧
      evalAt (P.link p) (radialPlace g p φ) z = evalAt Q g' y ∧
      evalAt P g x = g p + t • evalAt Q g' y ∧ P.labelAt x = (P.link p).labelAt z := fun z => by
    obtain ⟨σ, hσ, hl⟩ := exists_lift_link hφ z
    obtain ⟨x, hxp, -, hx, hlx⟩ := hl (2 * σ)⁻¹ (by positivity) (by
      rw [mul_inv, mul_assoc, inv_mul_cancel₀ hσ.ne']; norm_num)
    have hxpos : 0 < x.1 p := by
      rw [hxp, mul_inv, mul_assoc, inv_mul_cancel₀ hσ.ne']; norm_num
    obtain ⟨t, y, hy⟩ := hfrom x hxpos (hx ▸ hne (by positivity) (hφz z))
    obtain rfl : t = (2 * σ)⁻¹ :=
      (hcan x t _ hy (hφ' y)).trans (hcan x _ _ hx (hφz z)).symm
    exact ⟨_, x, y, by positivity, hxpos,
      smul_right_injective V (by positivity : (2 * σ)⁻¹ ≠ 0)
        (add_left_cancel (hx.symm.trans hy)), hy, hlx⟩
  have hrange : Set.range (evalAt (P.link p) (radialPlace g p φ)) = Set.range (evalAt Q g') := by
    refine Set.Subset.antisymm (Set.range_subset_iff.2 fun z => ?_)
      (Set.range_subset_iff.2 fun y => ?_)
    · obtain ⟨-, -, y, -, -, hy, -⟩ := hmatch z
      exact ⟨y, hy.symm⟩
    · obtain ⟨t, ht, x, hxp, hx⟩ := hto y
      obtain ⟨-, z, hz⟩ := exists_link_point hφ x hxp (hx ▸ hne ht (hφ' y))
      rw [← hcan x t _ hx (hφ' y)] at hz
      exact ⟨z, smul_right_injective V ht.ne' (add_left_cancel (hz.symm.trans hx))⟩
  have hlab' : ∀ z y, evalAt (P.link p) (radialPlace g p φ) z = evalAt Q g' y →
      Q.labelAt y = (P.link p).labelAt z := fun z y h => by
    obtain ⟨t, x, y', ht, hxp, hy', hx, hlx⟩ := hmatch z
    obtain rfl : y' = y := hg' (hy'.symm.trans h)
    rw [← hlx, hlab x y' t ht hxp hx]
  let E := isoOfEmbeddings (P.link p) Q _ g' hinj hg' hrange hlab' horient
  exact ⟨E, fun z y h => hg' ((evalAt_isoOfEmbeddings _ _ _ _ _ _ _ _ _ z).trans h)⟩

end DefectTQFT.StratifiedComplex

end
