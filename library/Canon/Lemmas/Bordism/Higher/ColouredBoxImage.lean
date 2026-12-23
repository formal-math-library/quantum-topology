import Canon.Bordism.Higher.VerticalSpace
import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.Bordism.Higher.TangentSpace

/-!
# Parts of a family of bordisms in the family of boxes

Over an interval of the box direction `i` a family of embedded bordisms is submersive onto the box
coordinates `i, …, d` and the simplex.  If a linear map is surjective on the tangent vectors that
vanish in these directions, this holds for its level set as well.  And the part in a closed set that
avoids the first and the last interval of the other directions has a closed image.

## Main results

* `HigherBord.PBordSimplex.setOf_exists_upperCoords_eq_mem_nhds`: the image of a level set is a
  neighbourhood.
* `HigherBord.PBordSimplex.mem_image_upperCoords_inter_of_mem_closure`: the image of the part in a
  closed set is closed in that of the family of boxes.
-/

open Filter Topology

namespace HigherBord

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- Let `x` be a point of a family of embedded bordisms over an interval of the box direction `i`,
and `P` a linear map that is surjective on the vertical tangent vectors at `x` that vanish in the
directions from `i` on.  The points near `x` with the same value of `P` project onto a neighbourhood
in the box coordinates `i, …, d` and the simplex. -/
theorem PBordSimplex.setOf_exists_upperCoords_eq_mem_nhds {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (σ : PBordSimplex r n d k l) (i : Fin d)
    (j : Fin (k i + 1)) {x : Total r d l} (hx : x ∈ σ.M) (h1 : (σ.I i).a j x.2.2 ≤ x.2.1 i)
    (h2 : x.2.1 i ≤ (σ.I i).b j x.2.2) {W : Set (Ambient r d l)} (hW : W ∈ 𝓝 x.toAmbient)
    (P : Ambient r d l →L[ℝ] V)
    (hP : ∀ t, ∃ v ∈ verticalSpace σ.M x, (∀ i', i ≤ i' → v.2 i' = 0) ∧ P (v.1, v.2, 0) = t) :
    {q | ∃ y ∈ σ.M, y.toAmbient ∈ W ∧ P y.toAmbient = P x.toAmbient ∧
      upperCoords i y.2 = q} ∈ 𝓝 (upperCoords i x.2) := by
  obtain ⟨-, c, F, -, hFeq, -, hT⟩ := σ.cut_submersive i j x hx h1 h2
  obtain ⟨hFs, hsurj, U, hU, hxU, hMU⟩ := id hFeq
  let pr : Ambient r d l →L[ℝ] ({j : Fin d // i ≤ j} → ℝ) × (Fin l → ℝ) :=
    ((ContinuousLinearMap.pi fun j : {j : Fin d // i ≤ j} => ContinuousLinearMap.proj j.1).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))).prod
      (Ambient.simplexChart r d l)
  have hΦ : HasStrictFDerivAt (fun e : Ambient r d l => (F e, P e, pr e))
      ((fderiv ℝ F (Total.toAmbient x)).prod (P.prod pr)) (Total.toAmbient x) :=
    (hFs.contDiffAt.hasStrictFDerivAt (by simp)).prodMk
      (P.hasStrictFDerivAt.prodMk pr.hasStrictFDerivAt)
  have hrange : ((fderiv ℝ F (Total.toAmbient x)).prod (P.prod pr)).range = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨u, w, t, y⟩ -
    obtain ⟨e₁, he₁⟩ := hsurj u
    let h : Fin (l + 1) → ℝ := Fin.lastCases (-∑ i, (y i - Ambient.simplexChart r d l e₁ i))
      (fun i => y i - Ambient.simplexChart r d l e₁ i)
    have hh : h ∈ simplexDirection l := by
      rw [mem_simplexDirection, Fin.sum_univ_castSucc]
      simp [h]
    obtain ⟨e₂, he₂, hpe₂⟩ := hT (fun j => t j - e₁.2.1 j.1, h) ⟨trivial, hh⟩
    obtain ⟨v, hv, hv0, hvP⟩ := hP (w - P (e₁ + e₂))
    have hvF : fderiv ℝ F x.toAmbient ((v.1, v.2, 0) : Ambient r d l) = 0 := by
      have h := tangentSpace_le_ker hFeq hv
      simpa using h
    have h12 : pr (e₁ + e₂) = (t, y) := by
      refine Prod.ext (funext fun j => ?_) (funext fun i => ?_)
      · have hj : e₂.2.1 j.1 = t j - e₁.2.1 j.1 := congrFun (congrArg Prod.fst hpe₂) j
        change e₁.2.1 j.1 + e₂.2.1 j.1 = t j
        rw [hj]
        ring
      · have hi : e₂.2.2 (Fin.castSucc i) = y i - Ambient.simplexChart r d l e₁ i :=
          (congrFun (congrArg Prod.snd hpe₂) (Fin.castSucc i)).trans (by simp [h])
        change e₁.2.2 (Fin.castSucc i) + e₂.2.2 (Fin.castSucc i) = y i
        rw [hi, Ambient.simplexChart_apply]
        ring
    have hprv : pr ((v.1, v.2, 0) : Ambient r d l) = 0 :=
      Prod.ext (funext fun j => hv0 j.1 j.2) (funext fun _ => rfl)
    refine ⟨e₁ + e₂ + (v.1, v.2, 0), Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · change fderiv ℝ F (Total.toAmbient x) (e₁ + e₂ + (v.1, v.2, 0)) = u
      rw [map_add, map_add, he₁, he₂, hvF, add_zero, add_zero]
    · change P (e₁ + e₂ + (v.1, v.2, 0)) = w
      rw [map_add, hvP, add_sub_cancel]
    · change pr (e₁ + e₂ + (v.1, v.2, 0)) = (t, y)
      rw [map_add, hprv, add_zero, h12]
  have hFx : F (Total.toAmbient x) = 0 :=
    ((Set.ext_iff.1 hMU (Total.toAmbient x)).1 ⟨⟨x, hx, rfl⟩, hxU⟩).1
  have hU' : (fun e : Ambient r d l => (F e, P e, pr e)) '' (U ∩ W) ∈
      𝓝 ((fun e : Ambient r d l => (F e, P e, pr e)) (Total.toAmbient x)) := by
    rw [← hΦ.map_nhds_eq_of_surj hrange]
    exact Filter.image_mem_map (Filter.inter_mem (hU.mem_nhds hxU) hW)
  have hg : Continuous fun q : ({j : Fin d // i ≤ j} → ℝ) × ExtSimplex l =>
      ((0 : Fin c → ℝ), P x.toAmbient, q.1, fun i : Fin l => q.2.1 (Fin.castSucc i)) :=
    continuous_const.prodMk (continuous_const.prodMk (continuous_fst.prodMk (continuous_pi fun i =>
      (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd))))
  have hgx : ((0 : Fin c → ℝ), P x.toAmbient, (upperCoords i x.2).1,
      fun i : Fin l => x.2.2.1 (Fin.castSucc i)) =
      (F (Total.toAmbient x), P x.toAmbient, pr (Total.toAmbient x)) :=
    Prod.ext hFx.symm rfl
  filter_upwards [hg.continuousAt.preimage_mem_nhds (x := upperCoords i x.2)
    (by rw [show (upperCoords i x.2).2 = x.2.2 from rfl, hgx]; exact hU')] with q hq
  obtain ⟨e, ⟨heU, heW⟩, heq⟩ := hq
  obtain ⟨y, hy, rfl⟩ : e ∈ Total.toAmbient '' σ.M :=
    ((Set.ext_iff.1 hMU e).2 ⟨congrArg Prod.fst heq, heU⟩).1
  exact ⟨y, hy, heW, congrArg (fun p => p.2.1) heq, Prod.ext (congrArg (fun p => p.2.2.1) heq)
    (ExtSimplex.ext_castSucc fun i => congrFun (congrArg (fun p => p.2.2.2) heq) i)⟩

/-- The points of the family of boxes that lie over a compact set of the coordinates `i, …, d` and
between the first and the last interval in the other directions form a compact set. -/
theorem isCompact_setOf_between (I : ∀ i : Fin d, IntSimplex (k i) l) (i : Fin d)
    {K : Set (({j : Fin d // i ≤ j} → ℝ) × ExtSimplex l)} (hK : IsCompact K) :
    IsCompact {p : (Fin d → ℝ) × ExtSimplex l | upperCoords i p ∈ K ∧
      ∀ i' < i, (I i').b 0 p.2 ≤ p.1 i' ∧ p.1 i' ≤ (I i').a (Fin.last (k i')) p.2} := by
  let fill : (Fin d → ℝ) × (({j : Fin d // i ≤ j} → ℝ) × ExtSimplex l) →
      (Fin d → ℝ) × ExtSimplex l := fun z =>
    (fun i' => if h : i ≤ i' then z.2.1 ⟨i', h⟩ else
      (1 - z.1 i') * (I i').b 0 z.2.2 + z.1 i' * (I i').a (Fin.last (k i')) z.2.2, z.2.2)
  have hfill : Continuous fill := by
    refine (continuous_pi fun i' => ?_).prodMk (continuous_snd.comp continuous_snd)
    by_cases h : i ≤ i'
    · simp only [dif_pos h]
      fun_prop
    · simp only [dif_neg h]
      have ha := (I i').continuous_a (Fin.last (k i'))
      have hb := (I i').continuous_b 0
      fun_prop
  refine (((isCompact_univ_pi fun _ : Fin d => isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hK).image
    hfill).of_isClosed_subset
    ?_ fun p hp => ?_
  · have h : IsClosed (upperCoords i ⁻¹' K ∩ ⋂ i' : Set.Iio i, {p : (Fin d → ℝ) × ExtSimplex l |
        (I i').b 0 p.2 ≤ p.1 i' ∧ p.1 i' ≤ (I i').a (Fin.last (k i')) p.2}) :=
      (hK.isClosed.preimage (continuous_upperCoords i)).inter (isClosed_iInter fun i' =>
        (isClosed_le (((I i').continuous_b 0).comp continuous_snd)
          ((continuous_apply i'.1).comp continuous_fst)).inter (isClosed_le
            ((continuous_apply i'.1).comp continuous_fst)
              (((I i').continuous_a _).comp continuous_snd)))
    convert h using 1
    ext p
    simp
  · have hθ : ∀ i', ∃ θ ∈ Set.Icc (0 : ℝ) 1, i' < i → p.1 i' =
        (1 - θ) * (I i').b 0 p.2 + θ * (I i').a (Fin.last (k i')) p.2 := fun i' => by
      by_cases h : i' < i
      · have hmem := hp.2 i' h
        obtain ⟨θ, hθ, he⟩ := (segment_eq_image ℝ ((I i').b 0 p.2)
          ((I i').a (Fin.last (k i')) p.2)).subset
            ((segment_eq_Icc (hmem.1.trans hmem.2)).symm.subset hmem)
        exact ⟨θ, hθ, fun _ => by simpa using he.symm⟩
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, fun h' => absurd h' h⟩
    choose θ hθ hθe using hθ
    refine ⟨(θ, upperCoords i p), ⟨fun i' _ => hθ i', hp.1⟩, Prod.ext (funext fun i' => ?_) rfl⟩
    by_cases h : i ≤ i'
    · simp only [fill, dif_pos h]
      rfl
    · simp only [fill, dif_neg h]
      exact (hθe i' (not_le.1 h)).symm

/-- Let the points of a family of embedded bordisms in a closed set avoid the first and the last
interval of the directions before `i`.  Their image in the box coordinates `i, …, d` and the simplex
is closed in that of the family of boxes. -/
theorem PBordSimplex.mem_image_upperCoords_inter_of_mem_closure (σ : PBordSimplex r n d k l)
    (i : Fin d) {A : Set (Total r d l)} (hA : IsClosed A)
    (hout : ∀ x ∈ σ.M ∩ A, ∀ i' < i,
      (σ.I i').b 0 x.2.2 ≤ x.2.1 i' ∧ x.2.1 i' ≤ (σ.I i').a (Fin.last (k i')) x.2.2)
    {q : ({j : Fin d // i ≤ j} → ℝ) × ExtSimplex l}
    (hq : q ∈ closure ((fun x : Total r d l => upperCoords i x.2) '' (σ.M ∩ A)))
    (hbox : q ∈ upperCoords i '' boxFamily σ.I) :
    q ∈ (fun x : Total r d l => upperCoords i x.2) '' (σ.M ∩ A) := by
  obtain ⟨u, hu, huq⟩ := mem_closure_iff_seq_limit.1 hq
  have hmemBox : ∀ p ∈ insert q (Set.range u), p ∈ upperCoords i '' boxFamily σ.I := by
    rintro p (rfl | ⟨j, rfl⟩)
    · exact hbox
    · obtain ⟨x, hx, hxu⟩ := hu j
      exact ⟨x.2, σ.subset_box _ hx.1, hxu⟩
  have hC := isCompact_setOf_between σ.I i huq.isCompact_insert_range
  have hcl := (((σ.proper _ (fun p hp i' => ?_) hC).inter_right hA).image
    ((continuous_upperCoords i).comp continuous_snd)).isClosed
  · obtain ⟨y, ⟨⟨hy, -⟩, hyA⟩, hyq⟩ := hcl.mem_of_tendsto huq (.of_forall fun j => by
      obtain ⟨x, hx, hxu⟩ := hu j
      exact ⟨x, ⟨⟨hx.1, Or.inr ⟨j, hxu.symm⟩, hout x hx⟩, hx.2⟩, hxu⟩)
    exact ⟨y, ⟨hy, hyA⟩, hyq⟩
  · obtain ⟨p', hp', he⟩ := hmemBox _ hp.1
    have he2 : p'.2 = p.2 := congrArg (fun t => t.2) he
    by_cases h : i ≤ i'
    · have he1 : p'.1 i' = p.1 i' := congrFun (congrArg (fun t => t.1) he) ⟨i', h⟩
      rw [← he1, ← he2]
      exact hp' i'
    · have h1 := hp.2 i' (not_le.1 h)
      exact ⟨((σ.I i').lt 0 _).trans_le h1.1, h1.2.trans_lt ((σ.I i').lt _ _)⟩

end HigherBord
