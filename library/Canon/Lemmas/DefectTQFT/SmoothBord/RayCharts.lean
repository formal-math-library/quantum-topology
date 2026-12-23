/-
Oriented charts of the rays from a vertex.
-/
import Canon.Lemmas.DefectTQFT.Bord.ProductLinks
import Canon.Lemmas.DefectTQFT.SmoothBord.IsoOrientation
import Canon.Lemmas.DefectTQFT.SmoothBord.OpenPart
import Canon.Lemmas.OrientedStratified.ProductCoordinates

/-!
# Charts of rays

A chart of a stratum of the link of a vertex, followed by the distance from the vertex, is a chart
of the rays from the vertex over that stratum.  It is oriented if the chart is oriented for the link
with all orientations reversed, in which a frame followed by the outward direction is positive, and
only then.

## Main results

* `DefectTQFT.StratifiedComplex.isOriented_ray`
* `DefectTQFT.StratifiedComplex.isOriented_of_ray`
-/

open Filter Topology SignedModel OrientedStratified
open scoped Manifold

universe u

namespace DefectTQFT.StratifiedComplex

/-- The determinant of the unit matrix with a row inserted. -/
theorem det_insertNth {j : ℕ} (b : Fin (j + 1)) (ρ : Fin (j + 1) → ℝ) :
    (Matrix.of (b.insertNth ρ fun i : Fin j => Pi.single i.castSucc 1) :
      Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ).det = (-1) ^ (b + j : ℕ) * ρ (Fin.last j) := by
  rw [Matrix.det_succ_column _ (Fin.last j), Fin.sum_univ_succAbove _ b,
    Finset.sum_eq_zero fun i _ => ?_, add_zero]
  · have h1 : (Matrix.of (b.insertNth ρ fun i : Fin j => Pi.single i.castSucc 1) :
        Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ).submatrix b.succAbove (Fin.last j).succAbove = 1 := by
      ext i l
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [h1]
    simp
  · simp

/-- The coordinates on a simplex from those on the face opposite to the vertex `v` and the distance
from `v`. -/
theorem exists_affine_erase {j : ℕ} {s u : Finset ℕ} (hs : s.card = j + 1 + 1) {v : ℕ}
    (hv : v ∈ s) (hsu : s.erase v = u) (hu : u.card = j + 1) :
    ∃ A : (Fin (j + 1) → ℝ) → Fin (j + 1) → ℝ,
      (∀ x, HasLocalDegree (-(shuffleSign u {v})) A x) ∧ ∀ w : ℕ → ℝ, ∑ i ∈ s, w i = 1 →
        simplexCoords hs w = A (snocEquiv j (simplexCoords hu w, 1 - w v)) := by
  subst hsu
  obtain ⟨b, rfl⟩ : ∃ b, s.orderEmbOfFin hs b = v := Set.mem_range.1 (by simpa using hv)
  rw [shuffleSign_erase hs b]
  have hU := orderEmbOfFin_erase hs b hu
  have hsum (w : ℕ → ℝ) : ∑ i ∈ s, w i = ∑ i, w (s.orderEmbOfFin hs i) := by
    conv_lhs => rw [← Finset.map_orderEmbOfFin_univ s hs, Finset.sum_map]
    rfl
  have hdet (c : Fin (j + 1)) (ρ : Fin (j + 1) → ℝ) (β x : Fin (j + 1) → ℝ)
      (h : (-1) ^ (c + j : ℕ) * ρ (Fin.last j) = (-1) ^ (b + j : ℕ)) :
      HasLocalDegree (-(-1) ^ (j + 1 - b : ℕ)) (fun z => (Matrix.of (c.insertNth ρ fun i : Fin j =>
        Pi.single i.castSucc 1) : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ).mulVec z + β) x := by
    refine hasLocalDegree_affine ?_ _ _
    have h3 : j + 1 - b + (b + j) = 2 * j + 1 := by omega
    rw [det_insertNth, h, sign]
    push_cast
    rw [neg_mul, ← pow_add, h3, pow_succ, pow_mul]
    norm_num
  rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b, rfl⟩
  · refine ⟨_, fun x => hdet 0 (Fin.snoc (fun _ => -1) 1) 0 x (by simp),
      fun w hw => funext fun c => ?_⟩
    rw [hsum, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one] at hw
    refine Fin.cases ?_ (fun i => ?_) c
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, simplexCoords, hU, snocEquiv_apply]
      linarith
    · simp [Matrix.mulVec, dotProduct, simplexCoords, hU, snocEquiv_apply, Pi.single_apply]
  · refine ⟨_, fun x => hdet b (Fin.snoc 0 (-1)) (Pi.single b 1) x ?_,
      fun w hw => funext fun c => ?_⟩
    · simp [pow_succ, add_right_comm]
    · obtain rfl | ⟨i, rfl⟩ := b.eq_self_or_eq_succAbove c
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, simplexCoords, hU, snocEquiv_apply]
      · simp [Matrix.mulVec, dotProduct, simplexCoords, hU, snocEquiv_apply, Pi.single_apply]

/-- Multiplying all coordinates but the last by the last. -/
def scaleLast (j : ℕ) (z : Fin (j + 1) → ℝ) : Fin (j + 1) → ℝ :=
  Fin.snoc (fun i => z (Fin.last j) * z i.castSucc) (z (Fin.last j))

theorem hasLocalDegree_scaleLast {j : ℕ} {z : Fin (j + 1) → ℝ} (hz : 0 < z (Fin.last j)) :
    HasLocalDegree 1 (scaleLast j) z := by
  let M : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ := Matrix.of (Fin.snoc
    (fun i => Pi.single i.castSucc (z (Fin.last j)) + Pi.single (Fin.last j) (z i.castSucc))
    (Pi.single (Fin.last j) 1))
  refine hasLocalDegree_of_hasFDerivAt (g' := M.toLin'.toContinuousLinearMap) ?_ ?_ ?_
  · have hp (i : Fin (j + 1)) : HasFDerivAt (fun z : Fin (j + 1) → ℝ => z i)
        (ContinuousLinearMap.proj i : (Fin (j + 1) → ℝ) →L[ℝ] ℝ) z := hasFDerivAt_apply i z
    refine hasFDerivAt_pi'.2 (Fin.lastCases ?_ fun i => ?_)
    · simp only [scaleLast, Fin.snoc_last]
      refine (hp (Fin.last j)).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
      change w (Fin.last j) = M.mulVec w (Fin.last j)
      simp [M, Matrix.mulVec]
    · simp only [scaleLast, Fin.snoc_castSucc]
      refine ((hp (Fin.last j)).fun_mul (hp i.castSucc)).congr_fderiv
        (ContinuousLinearMap.ext fun w => ?_)
      change z (Fin.last j) * w i.castSucc + z i.castSucc * w (Fin.last j) = M.mulVec w i.castSucc
      simp [M, Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib, Pi.single_apply]
  · rw [ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin',
      Matrix.det_of_isUpperTriangular]
    · simp [M, Fin.prod_univ_castSucc, SignedModel.sign_one, hz]
    · refine fun i l (hil : l < i) => ?_
      revert hil
      refine Fin.lastCases (fun hil => ?_) (fun i hil => ?_) i
      · simp [M, hil.ne]
      · simp [M, hil.ne, (hil.trans (Fin.castSucc_lt_last i)).ne]
  · refine Eventually.of_forall fun y => (continuous_pi (Fin.lastCases ?_ fun i => ?_)).continuousAt
    · simpa only [scaleLast, Fin.snoc_last] using continuous_apply _
    · simp only [scaleLast, Fin.snoc_castSucc]
      fun_prop

variable {n c j : ℕ} {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c} {v : ℕ} {Z : Type*}
  [TopologicalSpace Z] {φ : Z → (P.link v).Space} {K : Set ℝ} {ρ : ℝ → ℝ} {f : Z × K → P.Space}

/-- Coordinates with a sign on a simplex of the link, followed by the distance from the vertex, are
coordinates on the simplex with this vertex added. -/
theorem exists_hasLocalDegree_ray
    {e : OpenPartialHomeomorph Z (SignedModel (Set.univ : Set (Fin j → ℝ)))}
    (hφ : ∀ z y, (P.link v).labelAt (φ z) = some y → (y.1 : ℕ) ≤ j + (c + 1)) {z : Z} {t : K}
    (hρ : ∀ᶠ t' in 𝓝 (t : ℝ), 0 < deriv ρ t') (h01 : ρ t ∈ Set.Ioo 0 1) (hf : Continuous f)
    (hfφ : ∀ᶠ p in 𝓝 (z, t), (f p).1 = (1 - ρ p.2) • Pi.single v 1 + ρ p.2 • (φ p.1).1)
    {u : Finset ℕ} (hu : u.card = j + 1) (hzu : (P.link v).support (φ z).1 = u)
    (hs : (insert v u).card = j + 1 + 1) (hT : P.IsTop (insert v u)) {τ : ℤˣ}
    {q : (Fin j → ℝ) → Fin j → ℝ} (hq : HasLocalDegree τ q (e z).2)
    (hqy : ∀ᶠ y in 𝓝 z, simplexCoords hu (φ y).1 = q (e y).2) :
    P.support (f (z, t)).1 = insert v u ∧
      ∃ g, HasLocalDegree (-(τ * shuffleSign u {v})) g (MaximalAtlas.prodChart K e (z, t)).2 ∧
        ∀ᶠ y in 𝓝 (z, t), simplexCoords hs (f y).1 = g (MaximalAtlas.prodChart K e y).2 := by
  have hφv (z : Z) : (φ z).1 v = 0 := (φ z).2.2.1 v fun h =>
    (mem_faces_link.1 (mem_vertexFinset.1 h)).1 (Finset.mem_singleton_self v)
  have hvs (z) : v ∉ (P.link v).support (φ z).1 := fun h =>
    (ne_zero_iff_mem_support _ v).2 h (hφv z)
  have hd : ∀ᶠ t' in 𝓝 (t : ℝ), DifferentiableAt ℝ ρ t' :=
    hρ.mono fun _ h => differentiableAt_of_deriv_ne_zero h.ne'
  have hfv (p) (h : (f p).1 = (1 - ρ p.2) • Pi.single v 1 + ρ p.2 • (φ p.1).1) :
      (f p).1 v = 1 - ρ p.2 := by simp [h, hφv]
  have hfi (p) (h : (f p).1 = (1 - ρ p.2) • Pi.single v 1 + ρ p.2 • (φ p.1).1) {i : ℕ}
      (hi : i ≠ v) : (f p).1 i = ρ p.2 * (φ p.1).1 i := by simp [h, hi]
  have hsup (p) (h : (f p).1 = (1 - ρ p.2) • Pi.single v 1 + ρ p.2 • (φ p.1).1)
      (h01 : ρ p.2 ∈ Set.Ioo 0 1) :
      P.support (f p).1 = insert v ((P.link v).support (φ p.1).1) := by
    ext i
    rw [← ne_zero_iff_mem_support, Finset.mem_insert, ← ne_zero_iff_mem_support]
    rcases eq_or_ne i v with rfl | hi
    · simp [hfv p h, sub_ne_zero, h01.2.ne']
    · simp [hfi p h hi, hi, h01.1.ne']
  have hzs : P.support (f (z, t)).1 = insert v u := by rw [hsup _ hfφ.self_of_nhds h01, hzu]
  obtain ⟨A, hA, hAs⟩ := exists_affine_erase hs (Finset.mem_insert_self v u)
    (Finset.erase_insert (hzu ▸ hvs z)) hu
  have h1 (p : Fin j → ℝ) : HasLocalDegree 1 (mapLast j ρ) (snocEquiv j (p, (t : ℝ))) := by
    refine hasLocalDegree_of_hasFDerivAt (hasFDerivAt_mapLast (by simpa [snocEquiv_apply] using
      hd.self_of_nhds)) ?_ ?_
    · rw [det_prodMap]
      simpa [SignedModel.sign_one, ContinuousLinearMap.det, snocEquiv_apply] using hρ.self_of_nhds
    · have h2 : Tendsto (fun y : Fin (j + 1) → ℝ => y (Fin.last j))
          (𝓝 (snocEquiv j (p, (t : ℝ)))) (𝓝 (t : ℝ)) := by
        convert (continuous_apply (Fin.last j)).tendsto _ using 2
        simp [snocEquiv_apply]
      exact (h2.eventually hd).mono fun y hy => (hasFDerivAt_mapLast hy).continuousAt
  have hm (p : Fin j → ℝ) (t : ℝ) : mapLast j ρ (snocEquiv j (p, t)) = snocEquiv j (p, ρ t) := by
    simp [mapLast]
  have h2 := (hq.prod t).comp ((show HasLocalDegree 1 (mapLast j ρ) _ by
    rw [Function.comp_apply, Function.comp_apply, (snocEquiv j).symm_apply_apply]
    exact h1 _).comp ((hasLocalDegree_scaleLast (by
      rw [Function.comp_apply, Function.comp_apply, (snocEquiv j).symm_apply_apply, Prod.map_apply,
        hm, snocEquiv_apply, Fin.snoc_last]
      exact h01.1)).comp (hA _)))
  rw [one_mul, one_mul, mul_neg] at h2
  refine ⟨hzs, _, h2, ?_⟩
  have h3 : ∀ᶠ y in 𝓝 (z, t), ρ y.2 ∈ Set.Ioo 0 1 :=
    (ContinuousAt.comp (f := fun y : Z × K => (y.2 : ℝ)) hd.self_of_nhds.continuousAt
      (continuous_subtype_val.comp continuous_snd).continuousAt).eventually_mem
        (isOpen_Ioo.mem_nhds h01)
  filter_upwards [continuous_fst.continuousAt.eventually hqy, hfφ, h3,
    hf.continuousAt.eventually (eventually_support_subset _)] with y hy hyφ hy1 hys
  rw [hzs, hsup y hyφ hy1] at hys
  have hyu : insert v u = insert v ((P.link v).support (φ y.1).1) := by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_faces.1 (φ y.1).2.2.2.1)
    have h3 := (P.link v).card_le hx
    have h4 := hφ y.1 x hx
    exact Finset.eq_of_subset_of_card_le hys (by
      rw [Finset.card_insert_of_notMem (hvs y.1)]
      omega)
  have hsum : ∑ i ∈ insert v u, (f y).1 i = 1 := sum_eq_one P (f y)
    (subset_vertexFinset hT.mem_faces) ((hsup y hyφ hy1).trans hyu.symm).subset
  have hu' : simplexCoords hu (f y).1 = ρ y.2 • simplexCoords hu (φ y.1).1 := funext fun i =>
    hfi y hyφ fun h => hzu ▸ hvs z <| h ▸ Finset.orderEmbOfFin_mem _ hu i.succ
  rw [hAs _ hsum, hu', hy, hfv y hyφ, sub_sub_cancel]
  show _ = A (scaleLast j (mapLast j ρ (snocEquiv j (Prod.map q id ((snocEquiv j).symm
    (snocEquiv j ((e y.1).2, y.2)))))))
  rw [(snocEquiv j).symm_apply_apply, Prod.map_apply, hm, id, snocEquiv_apply, snocEquiv_apply,
    scaleLast]
  simp only [Fin.snoc_last, Fin.snoc_castSucc]
  rfl

/-- A chart for the link, followed by the distance from the vertex, is an oriented chart of the
rays. -/
theorem isOriented_ray {e : OpenPartialHomeomorph Z (SignedModel (Set.univ : Set (Fin j → ℝ)))}
    (he : (P.link v).reverse.IsOriented φ e)
    (hφ : ∀ z y, (P.link v).labelAt (φ z) = some y → (y.1 : ℕ) ≤ j + (c + 1))
    (hρ : ∀ t, 0 < deriv ρ t) (h01 : ∀ t, ρ t ∈ Set.Ioo 0 1) (hf : Continuous f)
    (hfφ : ∀ p, (f p).1 = (1 - ρ p.2) • Pi.single v 1 + ρ p.2 • (φ p.1).1) :
    P.IsOriented f (MaximalAtlas.prodChart K e) := by
  rintro s hs hT ⟨z, t⟩ hz hzs -
  have hvs : v ∉ (P.link v).support (φ z).1 := fun h =>
    (mem_faces_link.1 (φ z).2.2.2.1).1 h
  obtain rfl : insert v ((P.link v).support (φ z).1) = s := by
    rw [← hzs, hfφ]
    exact (support_ray (φ z) (h01 t).1 (h01 t).2).symm
  have hu : ((P.link v).support (φ z).1).card = j + 1 := by
    rwa [Finset.card_insert_of_notMem hvs, Nat.add_right_cancel_iff] at hs
  have huT := (isTop_link (φ z).2.2.2.1).2 hT
  obtain ⟨q, hq, hqy⟩ := he hu huT z hz.1.1 rfl (by simp)
  obtain ⟨-, g, hg, h⟩ := exists_hasLocalDegree_ray hφ (.of_forall hρ) (h01 t) hf (.of_forall hfφ)
    hu rfl hs hT hq hqy
  refine ⟨g, ?_, h⟩
  rw [orient_reverse huT, orient_link huT, neg_mul, neg_mul, neg_neg,
    mul_right_comm (P.orient _ * _), mul_assoc (P.orient _), Int.units_mul_self, mul_one] at hg
  exact hg

/-- A chart for the link is oriented if, followed by the distance from the vertex, it is an oriented
chart of the rays. -/
theorem isOriented_of_ray {e : OpenPartialHomeomorph Z (SignedModel (Set.univ : Set (Fin j → ℝ)))}
    (hφ : (P.link v).IsPart (j + (c + 1)) φ) {t : K} (ht : (t : ℝ) ∈ interior K)
    (hρ : ∀ᶠ t' in 𝓝 (t : ℝ), 0 < deriv ρ t') (h01 : ρ t ∈ Set.Ioo 0 1) (hf : Continuous f)
    (hfφ : ∀ᶠ t' in 𝓝 t, ∀ z, (f (z, t')).1 = (1 - ρ t') • Pi.single v 1 + ρ t' • (φ z).1)
    (he : P.IsOriented f (MaximalAtlas.prodChart K e)) : (P.link v).reverse.IsOriented φ e := by
  rintro u hu (huT : (P.link v).IsTop u) z hz hzu -
  obtain ⟨U, q, hU, hzU, hq, hqi, hqy⟩ := hφ.exists_injOn_simplexCoords hz (by simp) hu
    ((hφ.eventually_support_eq (z := z) (hzu.symm ▸ huT)).mono fun y hy => hy.trans hzu)
  obtain ⟨τ, hτ⟩ := exists_hasLocalDegree hU hq hqi hzU
  refine ⟨q, ?_, hqy⟩
  have hvu : v ∉ u := (mem_faces_link.1 huT.mem_faces).1
  have hs : (insert v u).card = j + 1 + 1 := by rw [Finset.card_insert_of_notMem hvu, hu]
  have hT : P.IsTop (insert v u) := (isTop_link huT.mem_faces).1 huT
  obtain ⟨hzs, g, hg, h⟩ := exists_hasLocalDegree_ray (fun z y hy => by
    obtain ⟨y', hy', h⟩ := hφ.mem_indexSet z
    exact (Option.some_inj.1 (hy.symm.trans hy') ▸ h).le) hρ h01 hf
      (continuous_snd.continuousAt.eventually hfφ |>.mono fun p hp => hp p.1) hu hzu hs hT hτ hqy
  have h1 := hg.unique (he.hasLocalDegree hs hT ⟨⟨hz, trivial⟩, trivial⟩ (by
    rw [interior_lastIn]
    show snocEquiv j ((e z).2, (t : ℝ)) (Fin.last j) ∈ interior K
    rwa [snocEquiv_apply, Fin.snoc_last]) hzs h)
  have h2 := congrArg (-· * shuffleSign u {v}) h1
  simp only [neg_neg, mul_assoc, Int.units_mul_self, mul_one] at h2
  rw [orient_reverse huT, orient_link huT]
  convert hτ using 1
  rw [h2, neg_mul, neg_mul, mul_right_comm]
  rfl

end DefectTQFT.StratifiedComplex
