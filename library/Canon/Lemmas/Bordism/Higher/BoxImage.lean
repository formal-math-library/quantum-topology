import Canon.Bordism.Higher.PBord
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Convex.Topology

/-!
# The image of a family of bordisms in the family of boxes

Over an interval of the box direction `i` a family of embedded bordisms is submersive onto the
box directions `i, …, d` and the simplex.  If every point of the family lies over an interval of
that direction, its image in those coordinates is therefore open.  If moreover the coordinates in
the earlier directions avoid the first and the last interval, they stay in a compact part of the
boxes, and the image is closed in the image of the family of boxes, which is connected.  Hence
such a family is empty or lies over every point of these coordinates; in particular it is empty
as soon as one of its pullbacks along maps of vertex sets is.  This applies to a family with a
single interval in the first direction.

## Main results

* `HigherBord.IntSimplex.continuous_a`, `HigherBord.IntSimplex.continuous_b`: the end points of
  a family of intervals are continuous.
* `HigherBord.Ambient.simplexChart`, `HigherBord.ExtSimplex.ext_castSucc`: the first `l`
  coordinates as a chart of the extended simplex.
* `HigherBord.isPreconnected_boxFamily`: the family of boxes is connected.
* `HigherBord.PBordSimplex.isOpen_image_upperCoords`: the image is open.
* `HigherBord.PBordSimplex.mem_image_upperCoords_of_mem_closure`: it is closed in that of the
  family of boxes.
* `HigherBord.PBordSimplex.eq_empty_or_image_upperCoords_eq`: the family is empty or lies over
  every point of the image of the family of boxes.
* `HigherBord.PBordSimplex.eq_empty_of_spatial_eq_empty`: it is empty if a pullback is.
* `HigherBord.PBordSimplex.spatial_M_eq_empty_iff`: the case of a single first interval.
-/

open Filter Topology

namespace HigherBord

variable {r n d l m : ℕ} {k : Fin d → ℕ}

/-- The left end points of a simplex of intervals are continuous in the parameter. -/
theorem IntSimplex.continuous_a {k l : ℕ} (I : IntSimplex k l) (j : Fin (k + 1)) :
    Continuous (I.a j) := by
  obtain ⟨G, hG, hGs⟩ := I.smooth_a j
  exact (hG.continuous.comp continuous_subtype_val).congr hGs

/-- The right end points of a simplex of intervals are continuous in the parameter. -/
theorem IntSimplex.continuous_b {k l : ℕ} (I : IntSimplex k l) (j : Fin (k + 1)) :
    Continuous (I.b j) := by
  obtain ⟨G, hG, hGs⟩ := I.smooth_b j
  exact (hG.continuous.comp continuous_subtype_val).congr hGs

/-- The first `l` simplex coordinates of a point of the ambient space `ℝ^r × ℝ^d × ℝ^(l+1)`:
together with the coordinate sum they determine the simplex coordinates. -/
def Ambient.simplexChart (r d l : ℕ) : Ambient r d l →L[ℝ] (Fin l → ℝ) :=
  (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castSucc i)).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

/-- The chart reads off the first `l` simplex coordinates. -/
theorem Ambient.simplexChart_apply (e : Ambient r d l) (i : Fin l) :
    Ambient.simplexChart r d l e i = e.2.2 (Fin.castSucc i) :=
  rfl

/-- Two points of the extended simplex with the same first `l` coordinates are equal. -/
theorem ExtSimplex.ext_castSucc {s s' : ExtSimplex l}
    (h : ∀ i : Fin l, s.1 (Fin.castSucc i) = s'.1 (Fin.castSucc i)) : s = s' := by
  refine Subtype.ext (funext fun i => ?_)
  have h1 := s.2
  have h2 := s'.2
  rw [Fin.sum_univ_castSucc] at h1 h2
  have hsum : ∑ i : Fin l, s.1 (Fin.castSucc i) = ∑ i : Fin l, s'.1 (Fin.castSucc i) :=
    Finset.sum_congr rfl fun i _ => h i
  induction i using Fin.lastCases with
  | last => linarith
  | cast i => exact h i

/-- The extended simplex is connected: it is an affine subspace of `ℝ^(l+1)`. -/
theorem ExtSimplex.preconnectedSpace (l : ℕ) : PreconnectedSpace (ExtSimplex l) := by
  refine Subtype.preconnectedSpace (Convex.isPreconnected fun x hx y hy a b _ _ hab => ?_)
  change ∑ i, (a • x + b • y) i = 1
  have hx' : ∑ i, x i = 1 := hx
  have hy' : ∑ i, y i = 1 := hy
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hx', hy']
  linarith

/-- The family of open boxes over the extended simplex is connected: it is swept out by the
affine parametrisations of the boxes by the open unit cube. -/
theorem isPreconnected_boxFamily (I : ∀ i : Fin d, IntSimplex (k i) l) :
    IsPreconnected (boxFamily I) := by
  have := ExtSimplex.preconnectedSpace l
  have hsrc : IsPreconnected
      ((Set.univ.pi fun _ : Fin d => Set.Ioo (0 : ℝ) 1) ×ˢ (Set.univ : Set (ExtSimplex l))) :=
    (isPreconnected_univ_pi fun _ => isPreconnected_Ioo).prod isPreconnected_univ
  let φ : (Fin d → ℝ) × ExtSimplex l → (Fin d → ℝ) × ExtSimplex l := fun q =>
    (fun i => (I i).a 0 q.2 + q.1 i * ((I i).b (Fin.last (k i)) q.2 - (I i).a 0 q.2), q.2)
  have hφ : Continuous φ :=
    (continuous_pi fun i => (((I i).continuous_a 0).comp continuous_snd).add
      (((continuous_apply i).comp continuous_fst).mul
        ((((I i).continuous_b _).comp continuous_snd).sub
          (((I i).continuous_a 0).comp continuous_snd)))).prodMk continuous_snd
  have himg : φ '' ((Set.univ.pi fun _ : Fin d => Set.Ioo (0 : ℝ) 1) ×ˢ
      (Set.univ : Set (ExtSimplex l))) = boxFamily I := by
    ext q
    constructor
    · rintro ⟨p, ⟨hp, -⟩, rfl⟩ i
      have hi := hp i (Set.mem_univ i)
      have hab : (I i).a 0 p.2 < (I i).b (Fin.last (k i)) p.2 :=
        ((I i).lt 0 p.2).trans_le ((I i).b_mono 0 _ (Fin.zero_le _) p.2)
      change (I i).a 0 p.2 < (I i).a 0 p.2 + p.1 i * _ ∧
        (I i).a 0 p.2 + p.1 i * _ < (I i).b (Fin.last (k i)) p.2
      constructor
      · nlinarith [hi.1, hi.2]
      · nlinarith [hi.1, hi.2]
    · intro hq
      have hab : ∀ i, 0 < (I i).b (Fin.last (k i)) q.2 - (I i).a 0 q.2 := fun i =>
        sub_pos.2 ((hq i).1.trans (hq i).2)
      refine ⟨(fun i => (q.1 i - (I i).a 0 q.2) /
        ((I i).b (Fin.last (k i)) q.2 - (I i).a 0 q.2), q.2), ⟨fun i _ => ⟨?_, ?_⟩, trivial⟩, ?_⟩
      · exact div_pos (sub_pos.2 (hq i).1) (hab i)
      · rw [div_lt_one (hab i)]
        linarith [(hq i).2]
      · refine Prod.ext (funext fun i => ?_) rfl
        change (I i).a 0 q.2 + (q.1 i - (I i).a 0 q.2) /
          ((I i).b (Fin.last (k i)) q.2 - (I i).a 0 q.2) *
            ((I i).b (Fin.last (k i)) q.2 - (I i).a 0 q.2) = q.1 i
        rw [div_mul_cancel₀ _ (hab i).ne']
        ring
  rw [← himg]
  exact hsrc.image φ hφ.continuousOn

/-- The box coordinates with index at least `i` and the simplex coordinate of a point of
`ℝ^d × |Δ^l|_e`: the projection `p_{i,…,d}` away from `ℝ^r`. -/
def upperCoords (i : Fin d) (q : (Fin d → ℝ) × ExtSimplex l) :
    ({j : Fin d // i ≤ j} → ℝ) × ExtSimplex l :=
  (fun j => q.1 j.1, q.2)

/-- The projection to the last coordinates is continuous. -/
theorem continuous_upperCoords (i : Fin d) : Continuous (upperCoords (l := l) i) :=
  (continuous_pi fun j => (continuous_apply j.1).comp continuous_fst).prodMk continuous_snd

/-- Near a point over an interval of the direction `i` a family of embedded bordisms projects
onto a neighbourhood in the box coordinates `i, …, d` and the simplex: there it is submersive
onto these coordinates. -/
theorem PBordSimplex.image_upperCoords_mem_nhds (σ : PBordSimplex r n d k l) (i : Fin d)
    (j : Fin (k i + 1)) {x : Total r d l} (hx : x ∈ σ.M) (h1 : (σ.I i).a j x.2.2 ≤ x.2.1 i)
    (h2 : x.2.1 i ≤ (σ.I i).b j x.2.2) :
    (fun x : Total r d l => upperCoords i x.2) '' σ.M ∈ 𝓝 (upperCoords i x.2) := by
  obtain ⟨-, c, F, -, ⟨hFs, hsurj, U, hU, hxU, hMU⟩, -, hT⟩ := σ.cut_submersive i j x hx h1 h2
  let π : Ambient r d l →L[ℝ] ({j : Fin d // i ≤ j} → ℝ) × (Fin l → ℝ) :=
    ((ContinuousLinearMap.pi fun j : {j : Fin d // i ≤ j} => ContinuousLinearMap.proj j.1).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))).prod
      (Ambient.simplexChart r d l)
  have hΦ : HasStrictFDerivAt (fun e : Ambient r d l => (F e, π e))
      ((fderiv ℝ F (Total.toAmbient x)).prod π) (Total.toAmbient x) :=
    (hFs.contDiffAt.hasStrictFDerivAt (by simp)).prodMk π.hasStrictFDerivAt
  have hrange : ((fderiv ℝ F (Total.toAmbient x)).prod π).range = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨u, t, y⟩ -
    obtain ⟨e₁, he₁⟩ := hsurj u
    let h : Fin (l + 1) → ℝ := Fin.lastCases (-∑ i, (y i - Ambient.simplexChart r d l e₁ i))
      (fun i => y i - Ambient.simplexChart r d l e₁ i)
    have hh : h ∈ simplexDirection l := by
      rw [mem_simplexDirection, Fin.sum_univ_castSucc]
      simp [h]
    obtain ⟨e₂, he₂, hpe₂⟩ := hT (fun j => t j - e₁.2.1 j.1, h) ⟨trivial, hh⟩
    refine ⟨e₁ + e₂, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · change fderiv ℝ F (Total.toAmbient x) (e₁ + e₂) = u
      rw [map_add, he₁, he₂, add_zero]
    · funext j
      have hj : e₂.2.1 j.1 = t j - e₁.2.1 j.1 := congrFun (congrArg Prod.fst hpe₂) j
      change e₁.2.1 j.1 + e₂.2.1 j.1 = t j
      rw [hj]
      ring
    · funext i
      have hi : e₂.2.2 (Fin.castSucc i) = y i - Ambient.simplexChart r d l e₁ i :=
        (congrFun (congrArg Prod.snd hpe₂) (Fin.castSucc i)).trans (by simp [h])
      change e₁.2.2 (Fin.castSucc i) + e₂.2.2 (Fin.castSucc i) = y i
      rw [hi, Ambient.simplexChart_apply]
      ring
  have hFx : F (Total.toAmbient x) = 0 :=
    ((Set.ext_iff.1 hMU (Total.toAmbient x)).1 ⟨⟨x, hx, rfl⟩, hxU⟩).1
  have hU' : (fun e : Ambient r d l => (F e, π e)) '' U ∈
      𝓝 ((fun e : Ambient r d l => (F e, π e)) (Total.toAmbient x)) := by
    rw [← hΦ.map_nhds_eq_of_surj hrange]
    exact Filter.image_mem_map (hU.mem_nhds hxU)
  have hg : Continuous fun q : ({j : Fin d // i ≤ j} → ℝ) × ExtSimplex l =>
      ((0 : Fin c → ℝ), q.1, fun i : Fin l => q.2.1 (Fin.castSucc i)) :=
    continuous_const.prodMk (continuous_fst.prodMk (continuous_pi fun i =>
      (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)))
  have hgx : ((0 : Fin c → ℝ), (upperCoords i x.2).1,
      fun i : Fin l => x.2.2.1 (Fin.castSucc i)) =
      (F (Total.toAmbient x), π (Total.toAmbient x)) :=
    Prod.ext hFx.symm rfl
  filter_upwards [hg.continuousAt.preimage_mem_nhds (x := upperCoords i x.2)
    (by rw [show (upperCoords i x.2).2 = x.2.2 from rfl, hgx]; exact hU')] with q hq
  obtain ⟨e, heU, heq⟩ := hq
  obtain ⟨y, hy, rfl⟩ : e ∈ Total.toAmbient '' σ.M :=
    ((Set.ext_iff.1 hMU e).2 ⟨congrArg Prod.fst heq, heU⟩).1
  exact ⟨y, hy, Prod.ext (congrArg (fun p => p.2.1) heq)
    (ExtSimplex.ext_castSucc fun i => congrFun (congrArg (fun p => p.2.2) heq) i)⟩

/-- The image in the box coordinates `i, …, d` and the simplex of a family of embedded bordisms
all of whose points lie over intervals of the direction `i` is open. -/
theorem PBordSimplex.isOpen_image_upperCoords (σ : PBordSimplex r n d k l) (i : Fin d)
    (hmem : ∀ x ∈ σ.M, ∃ j, (σ.I i).a j x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (σ.I i).b j x.2.2) :
    IsOpen ((fun x : Total r d l => upperCoords i x.2) '' σ.M) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨j, hj⟩ := hmem x hx
  exact σ.image_upperCoords_mem_nhds i j hx hj.1 hj.2

/-- The image in the box coordinates `i, …, d` and the simplex of a family of embedded bordisms
whose coordinates in the directions before `i` avoid the first and the last interval is closed
in the image of the family of boxes: those coordinates stay in a compact part of the boxes. -/
theorem PBordSimplex.mem_image_upperCoords_of_mem_closure (σ : PBordSimplex r n d k l) (i : Fin d)
    (hout : ∀ x ∈ σ.M, ∀ i' < i,
      (σ.I i').b 0 x.2.2 ≤ x.2.1 i' ∧ x.2.1 i' ≤ (σ.I i').a (Fin.last (k i')) x.2.2)
    {q : ({j : Fin d // i ≤ j} → ℝ) × ExtSimplex l}
    (hq : q ∈ closure ((fun x : Total r d l => upperCoords i x.2) '' σ.M))
    (hbox : q ∈ upperCoords i '' boxFamily σ.I) :
    q ∈ (fun x : Total r d l => upperCoords i x.2) '' σ.M := by
  obtain ⟨u, hu, huq⟩ := mem_closure_iff_seq_limit.1 hq
  choose x hx hxu using hu
  have hle : ∀ i' < i, ∀ p ∈ insert q (Set.range u),
      (σ.I i').b 0 p.2 ≤ (σ.I i').a (Fin.last (k i')) p.2 := by
    intro i' hi' p hp
    have hcl : IsClosed {s | (σ.I i').b 0 s ≤ (σ.I i').a (Fin.last (k i')) s} :=
      isClosed_le ((σ.I i').continuous_b _) ((σ.I i').continuous_a _)
    have hj : ∀ j, (u j).2 ∈ {s | (σ.I i').b 0 s ≤ (σ.I i').a (Fin.last (k i')) s} := fun j => by
      rw [← hxu j]
      exact (hout (x j) (hx j) i' hi').1.trans (hout (x j) (hx j) i' hi').2
    rcases hp with rfl | ⟨j, rfl⟩
    · exact hcl.mem_of_tendsto ((continuous_snd.tendsto _).comp huq)
        (Filter.Eventually.of_forall hj)
    · exact hj j
  have hmemBox : ∀ p ∈ insert q (Set.range u), p ∈ upperCoords i '' boxFamily σ.I := by
    rintro p (rfl | ⟨j, rfl⟩)
    · exact hbox
    · exact ⟨(x j).2, σ.subset_box _ (hx j), hxu j⟩
  let fill : (Fin d → ℝ) × (({j : Fin d // i ≤ j} → ℝ) × ExtSimplex l) →
      (Fin d → ℝ) × ExtSimplex l := fun z =>
    (fun i' => if h : i ≤ i' then z.2.1 ⟨i', h⟩ else
      (1 - z.1 i') * (σ.I i').b 0 z.2.2 + z.1 i' * (σ.I i').a (Fin.last (k i')) z.2.2, z.2.2)
  have hfill : Continuous fill := by
    refine (continuous_pi fun i' => ?_).prodMk (continuous_snd.comp continuous_snd)
    by_cases h : i ≤ i'
    · simp only [dif_pos h]
      fun_prop
    · simp only [dif_neg h]
      have ha := (σ.I i').continuous_a (Fin.last (k i'))
      have hb := (σ.I i').continuous_b 0
      fun_prop
  let C := fill '' ((Set.univ.pi fun _ : Fin d => Set.Icc (0 : ℝ) 1) ×ˢ insert q (Set.range u))
  have hC : IsCompact C :=
    ((isCompact_univ_pi fun _ => isCompact_Icc).prod huq.isCompact_insert_range).image hfill
  have hCbox : C ⊆ boxFamily σ.I := by
    rintro _ ⟨⟨z, p⟩, ⟨hz, hp⟩, rfl⟩ i'
    obtain ⟨p', hp', rfl⟩ := hmemBox p hp
    by_cases h : i ≤ i'
    · simp only [fill, dif_pos h]
      exact hp' i'
    · simp only [fill, dif_neg h]
      have h1 := hle i' (not_le.1 h) _ hp
      have h2 := (σ.I i').lt 0 p'.2
      have h3 := (σ.I i').lt (Fin.last (k i')) p'.2
      have h4 := hz i' (Set.mem_univ i')
      change (σ.I i').b 0 p'.2 ≤ (σ.I i').a (Fin.last (k i')) p'.2 at h1
      change (σ.I i').a 0 p'.2 < (1 - z i') * (σ.I i').b 0 p'.2 +
        z i' * (σ.I i').a (Fin.last (k i')) p'.2 ∧ (1 - z i') * (σ.I i').b 0 p'.2 +
        z i' * (σ.I i').a (Fin.last (k i')) p'.2 < (σ.I i').b (Fin.last (k i')) p'.2
      constructor
      · nlinarith [mul_nonneg h4.1 (sub_nonneg.2 h1)]
      · nlinarith [mul_nonneg (sub_nonneg.2 h4.2) (sub_nonneg.2 h1)]
  have hxC : ∀ j, (x j).2 ∈ C := fun j => by
    have hθ : ∀ i', ∃ θ ∈ Set.Icc (0 : ℝ) 1, i' < i → (x j).2.1 i' =
        (1 - θ) * (σ.I i').b 0 (x j).2.2 +
          θ * (σ.I i').a (Fin.last (k i')) (x j).2.2 := fun i' => by
      by_cases h : i' < i
      · have hmem := hout (x j) (hx j) i' h
        obtain ⟨θ, hθ, he⟩ := (segment_eq_image ℝ ((σ.I i').b 0 (x j).2.2)
          ((σ.I i').a (Fin.last (k i')) (x j).2.2)).subset
            ((segment_eq_Icc (hmem.1.trans hmem.2)).symm.subset hmem)
        exact ⟨θ, hθ, fun _ => by simpa using he.symm⟩
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, fun h' => absurd h' h⟩
    choose θ hθ hθe using hθ
    refine ⟨(θ, upperCoords i (x j).2),
      ⟨fun i' _ => hθ i', Or.inr ⟨j, (hxu j).symm⟩⟩, Prod.ext (funext fun i' => ?_) rfl⟩
    by_cases h : i ≤ i'
    · simp only [fill, dif_pos h]
      rfl
    · simp only [fill, dif_neg h]
      exact (hθe i' (not_le.1 h)).symm
  have hcl : IsClosed ((fun x : Total r d l => upperCoords i x.2) ''
      (σ.M ∩ Prod.snd ⁻¹' C)) :=
    ((σ.proper C hCbox hC).image ((continuous_upperCoords i).comp continuous_snd)).isClosed
  obtain ⟨y, ⟨hy, -⟩, hyq⟩ := hcl.mem_of_tendsto huq
    (Filter.Eventually.of_forall fun j => ⟨x j, ⟨hx j, hxC j⟩, hxu j⟩)
  exact ⟨y, hy, hyq⟩

/-- A family of embedded bordisms is empty or lies over every point of the box coordinates
`i, …, d` and the simplex, when its points lie over intervals of the direction `i` and avoid
the first and the last interval of the directions before `i`: its image there is open and
closed, and the family of boxes is connected. -/
theorem PBordSimplex.eq_empty_or_image_upperCoords_eq (σ : PBordSimplex r n d k l) (i : Fin d)
    (hmem : ∀ x ∈ σ.M, ∃ j, (σ.I i).a j x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (σ.I i).b j x.2.2)
    (hout : ∀ x ∈ σ.M, ∀ i' < i,
      (σ.I i').b 0 x.2.2 ≤ x.2.1 i' ∧ x.2.1 i' ≤ (σ.I i').a (Fin.last (k i')) x.2.2) :
    σ.M = ∅ ∨ (fun x : Total r d l => upperCoords i x.2) '' σ.M =
      upperCoords i '' boxFamily σ.I := by
  by_cases hne : σ.M = ∅
  · exact Or.inl hne
  refine Or.inr (Set.Subset.antisymm ?_ fun q hq => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.2, σ.subset_box x hx, rfl⟩
  by_contra hqM
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hne
  have hcover : upperCoords i '' boxFamily σ.I ⊆
      (fun x : Total r d l => upperCoords i x.2) '' σ.M ∪
        (closure ((fun x : Total r d l => upperCoords i x.2) '' σ.M))ᶜ := fun p hp => by
    by_cases hpc : p ∈ closure ((fun x : Total r d l => upperCoords i x.2) '' σ.M)
    · exact Or.inl (σ.mem_image_upperCoords_of_mem_closure i hout hpc hp)
    · exact Or.inr hpc
  obtain ⟨p, -, hp1, hp2⟩ := ((isPreconnected_boxFamily σ.I).image _
    (continuous_upperCoords i).continuousOn) _ _ (σ.isOpen_image_upperCoords i hmem)
    isClosed_closure.isOpen_compl hcover
    ⟨upperCoords i x.2, ⟨x.2, σ.subset_box x hx, rfl⟩, x, hx, rfl⟩
    ⟨q, hq, fun hqc => hqM (σ.mem_image_upperCoords_of_mem_closure i hout hqc hq)⟩
  exact hp2 (subset_closure hp1)

/-- Such a family is empty as soon as one of its pullbacks along maps of vertex sets is. -/
theorem PBordSimplex.eq_empty_of_spatial_eq_empty (σ : PBordSimplex r n d k l) (i : Fin d)
    (hmem : ∀ x ∈ σ.M, ∃ j, (σ.I i).a j x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (σ.I i).b j x.2.2)
    (hout : ∀ x ∈ σ.M, ∀ i' < i,
      (σ.I i').b 0 x.2.2 ≤ x.2.1 i' ∧ x.2.1 i' ≤ (σ.I i').a (Fin.last (k i')) x.2.2)
    (f : Fin (m + 1) → Fin (l + 1)) (h : (σ.spatial f).M = ∅) : σ.M = ∅ := by
  rcases σ.eq_empty_or_image_upperCoords_eq i hmem hout with h1 | h1
  · exact h1
  exfalso
  let s : ExtSimplex l := ExtSimplex.map f (ExtSimplex.vertex 0)
  have hbox : ((fun i => ((σ.I i).a 0 s + (σ.I i).b (Fin.last (k i)) s) / 2, s) :
      (Fin d → ℝ) × ExtSimplex l) ∈ boxFamily σ.I := fun i => by
    have hab : (σ.I i).a 0 s < (σ.I i).b (Fin.last (k i)) s :=
      ((σ.I i).lt 0 s).trans_le ((σ.I i).b_mono 0 _ (Fin.zero_le _) s)
    change (σ.I i).a 0 s < ((σ.I i).a 0 s + (σ.I i).b (Fin.last (k i)) s) / 2 ∧
      ((σ.I i).a 0 s + (σ.I i).b (Fin.last (k i)) s) / 2 < (σ.I i).b (Fin.last (k i)) s
    constructor <;> linarith
  obtain ⟨x, hx, hxs⟩ := h1.superset ⟨_, hbox, rfl⟩
  have hx2 : x.2.2 = s := congrArg Prod.snd hxs
  have hmap : Total.map f (x.1, x.2.1, ExtSimplex.vertex 0) = x :=
    Prod.ext rfl (Prod.ext rfl hx2.symm)
  have hmem' : ((x.1, x.2.1, ExtSimplex.vertex 0) : Total r d m) ∈ (σ.spatial f).M := by
    change Total.map f (x.1, x.2.1, ExtSimplex.vertex 0) ∈ σ.M
    rw [hmap]
    exact hx
  rw [h] at hmem'
  exact hmem'

/-- A family of embedded bordisms with a single interval in the first box direction is empty
exactly when its pullback along a map of vertex sets is: if it is not empty, it has a point over
every point of the family of boxes. -/
theorem PBordSimplex.spatial_M_eq_empty_iff (σ : PBordSimplex r n d k l) (h0 : 0 < d)
    (hk : k ⟨0, h0⟩ = 0) (f : Fin (m + 1) → Fin (l + 1)) :
    (σ.spatial f).M = ∅ ↔ σ.M = ∅ := by
  refine ⟨fun h => σ.eq_empty_of_spatial_eq_empty ⟨0, h0⟩ (fun x hx => ?_)
    (fun x _ i' hi' => absurd hi' (by simp [Fin.lt_def])) f h, fun h => ?_⟩
  · have hb := σ.subset_box x hx ⟨0, h0⟩
    have hl : Fin.last (k ⟨0, h0⟩) = 0 := Fin.ext (by simp [hk])
    rw [hl] at hb
    exact ⟨0, hb.1.le, hb.2.le⟩
  · change Total.map f ⁻¹' σ.M = ∅
    rw [h]
    rfl

end HigherBord
