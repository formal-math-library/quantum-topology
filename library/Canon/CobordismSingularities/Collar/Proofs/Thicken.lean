import Canon.Bordism.Higher.FramedBoundary
import Canon.CobordismSingularities.Proofs.Looping.Geometry.Image

/-!
# Thickening by a looped direction

A family of bordisms in `d` directions becomes one in `d + 1` directions, standing at the time
`1/2` of a new first direction whose intervals are `[0, 1/4] ≤ [3/4, 1]`.  The coordinates of
`ℝ^∞` are untouched, so the free boundary is kept.

## Main definitions

* `CobordismSingularities.Collar.thickenGraph`: the map of graph spaces.
* `CobordismSingularities.Collar.thickenPlain`: thickened tuples of structured bordisms.
* `CobordismSingularities.Collar.thickenBdry`: thickened tuples with coloured boundary.
* `CobordismSingularities.Collar.thickenFrBdry`: thickened tuples of framed bordisms with free
  boundary.
-/

open Bundle HigherBord Set Filter
open CobordismSingularities.Looping (imagePoint imageVec imageVec_apply)
open scoped ContDiff Topology

noncomputable section

namespace CobordismSingularities.Collar

/-- Two constant intervals `[0, 1/4] ≤ [3/4, 1]`, the second repeated in higher levels. -/
def gapIntervals (k l : ℕ) : IntSimplex k l where
  a j _ := if (j : ℕ) = 0 then 0 else 3 / 4
  b j _ := if (j : ℕ) = 0 then 1 / 4 else 1
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt j _ := by split <;> norm_num
  a_mono i j h _ := by
    have h' : (i : ℕ) ≤ j := h
    split <;> split <;> first | omega | norm_num
  b_mono i j h _ := by
    have h' : (i : ℕ) ≤ j := h
    split <;> split <;> first | omega | norm_num

/-- The time `1/2` lies in neither of the two intervals. -/
theorem gapIntervals_not_half {k l : ℕ} (j : Fin (k + 1)) (s : ExtSimplex l) :
    ¬((gapIntervals k l).a j s ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ (gapIntervals k l).b j s) := by
  rintro ⟨h1, h2⟩
  change (if (j : ℕ) = 0 then (0 : ℝ) else 3 / 4) ≤ 1 / 2 at h1
  change (1 / 2 : ℝ) ≤ if (j : ℕ) = 0 then (1 / 4 : ℝ) else 1 at h2
  split_ifs at h1 h2 <;> norm_num at *

/-- In a positive level the time `1/2` lies strictly between the outer ends of the intervals. -/
theorem half_mem_gapIntervals {k l : ℕ} (hk : 0 < k) (s : ExtSimplex l) :
    (gapIntervals k l).a 0 s < 1 / 2 ∧ (1 / 2 : ℝ) < (gapIntervals k l).b (Fin.last k) s := by
  constructor
  · change (if ((0 : Fin (k + 1)) : ℕ) = 0 then (0 : ℝ) else 3 / 4) < 1 / 2
    simp
  · change (1 / 2 : ℝ) < if ((Fin.last k : Fin (k + 1)) : ℕ) = 0 then (1 / 4 : ℝ) else 1
    rw [Fin.val_last, if_neg hk.ne']
    norm_num

/-- Reindexing along a map that sends exactly `0` to `0` keeps the two intervals. -/
theorem reindex_gapIntervals {k k' l : ℕ} (g : Fin (k' + 1) →o Fin (k + 1))
    (hg : ∀ j, ((g j : Fin (k + 1)) : ℕ) = 0 ↔ (j : ℕ) = 0) :
    (gapIntervals k l).reindex g = gapIntervals k' l := by
  refine IntSimplex.ext (funext fun j => funext fun _ => ?_) (funext fun j => funext fun _ => ?_)
  · exact if_congr (hg j) rfl rfl
  · exact if_congr (hg j) rfl rfl

variable {d l l' q q' : ℕ} {k k₁ : Fin (d + 1) → ℕ}

/-- The intervals of a thickened family. -/
def thickenIntervals (k : Fin (d + 1) → ℕ) (I : ∀ i : Fin d, IntSimplex (k i.succ) l) :
    ∀ i : Fin (d + 1), IntSimplex (k i) l :=
  Fin.cases (gapIntervals (k 0) l) I

/-- The new direction has the two intervals `[0, 1/4] ≤ [3/4, 1]`. -/
theorem thickenIntervals_zero (I : ∀ i : Fin d, IntSimplex (k i.succ) l) :
    thickenIntervals k I 0 = gapIntervals (k 0) l := rfl

/-- The old directions keep their intervals. -/
theorem thickenIntervals_succ (I : ∀ i : Fin d, IntSimplex (k i.succ) l) (i : Fin d) :
    thickenIntervals k I i.succ = I i := by simp [thickenIntervals]

/-- With `1/2` in front, times are in the thickened box exactly when they are in the box. -/
theorem cons_half_mem_boxFamily (hk : 0 < k 0) (I : ∀ i : Fin d, IntSimplex (k i.succ) l)
    {t : Fin d → ℝ} {s : ExtSimplex l} :
    ((Fin.cons (1 / 2) t, s) : (Fin (d + 1) → ℝ) × ExtSimplex l) ∈
        boxFamily (thickenIntervals k I) ↔ (t, s) ∈ boxFamily I := by
  constructor
  · intro h i
    have := h i.succ
    simpa [thickenIntervals_succ] using this
  · intro h i
    induction i using Fin.cases with
    | zero => simpa [thickenIntervals_zero] using half_mem_gapIntervals hk s
    | succ i => simpa [thickenIntervals_succ] using h i

variable {X : Type} {F : Type} {E : X → Type} {r : ℕ}

/-- The map of graph spaces: the point at the new time `1/2`, the vector not moving in it. -/
def thickenGraph (z : GraphInf F E d l) : GraphInf F E (d + 1) l :=
  (((z.1.1.1, (Fin.cons (1 / 2) z.1.1.2.1, z.1.1.2.2)), (z.1.2.1, Fin.cons 0 z.1.2.2)), z.2)

/-- Thickening commutes with cutting down to the half space. -/
theorem image_thickenGraph_inter_halfSpace (G : Set (GraphInf F E d l)) :
    thickenGraph '' (G ∩ GraphInf.halfSpace F E d l) =
      thickenGraph '' G ∩ GraphInf.halfSpace F E (d + 1) l := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨w, hw.1, rfl⟩, hw.2⟩
  · rintro ⟨⟨w, hw, rfl⟩, h⟩
    exact ⟨w, ⟨hw, h⟩, rfl⟩

/-- Thickening keeps transversality to the hyperplane. -/
theorem isTransverse_thicken {I : ∀ i : Fin d, IntSimplex (k i.succ) l}
    {G : Set (GraphInf F E d l)} (h : GraphInf.IsTransverse I G) :
    GraphInf.IsTransverse (thickenIntervals k I) (thickenGraph '' G) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩ h0
    obtain ⟨z', hz', e, hne⟩ := h.1 z hz h0
    refine ⟨thickenGraph z', ⟨z', hz', rfl⟩, ?_, hne⟩
    simp [thickenGraph, e]
  · rintro i j _ ⟨z, hz, rfl⟩ h0 h1 h2
    induction i using Fin.cases with
    | zero =>
      exfalso
      simp only [thickenIntervals_zero, thickenGraph, Fin.cons_zero] at h1 h2
      exact gapIntervals_not_half j _ ⟨h1, h2⟩
    | succ i =>
      simp only [thickenIntervals_succ, thickenGraph, Fin.cons_succ] at h1 h2
      obtain ⟨z', hz', e, hne, hlater⟩ := h.2 i j z hz h0 h1 h2
      refine ⟨thickenGraph z', ⟨z', hz', rfl⟩, by simp [thickenGraph, e], hne, fun i' hi' => ?_⟩
      induction i' using Fin.cases with
      | zero => exact absurd hi' (by simp)
      | succ i' => simpa [thickenGraph] using hlater i' (Fin.succ_le_succ_iff.1 hi')

variable [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}

/-- The linear part of the thickening of the ambient spaces. -/
def thickenLinear (r d l : ℕ) : Ambient r d l →L[ℝ] Ambient r (d + 1) l :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    ((ContinuousLinearMap.pi (Fin.cases 0 fun i => coordT r d l i)).prod
      (ContinuousLinearMap.pi fun i => coordS r d l i))

/-- The linear part of the thickening puts `0` in the new time. -/
theorem thickenLinear_apply (e : Ambient r d l) :
    thickenLinear r d l e = (e.1, Fin.cons 0 e.2.1, e.2.2) := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
  induction i using Fin.cases with
  | zero => rfl
  | succ i => simp [thickenLinear, coordT]

/-- The thickening of the ambient spaces. -/
def thickenAmbient (e : Ambient r d l) : Ambient r (d + 1) l :=
  thickenLinear r d l e + (0, Pi.single 0 (1 / 2), 0)

/-- The thickening puts `1/2` in the new time. -/
theorem thickenAmbient_apply (e : Ambient r d l) :
    thickenAmbient e = (e.1, Fin.cons (1 / 2) e.2.1, e.2.2) := by
  rw [thickenAmbient, thickenLinear_apply]
  refine Prod.ext (add_zero _) (Prod.ext (funext fun i => ?_) (add_zero _))
  induction i using Fin.cases with
  | zero => simp
  | succ i => simp [Fin.succ_ne_zero]

/-- A thickened point has the new time `1/2`. -/
theorem imagePoint_thickenAmbient (x : Total r d l) :
    imagePoint thickenAmbient x = (x.1, Fin.cons (1 / 2) x.2.1, x.2.2) := by
  simp [imagePoint, thickenAmbient_apply, Total.toAmbient]

/-- The derivative of the thickening is its linear part. -/
theorem fderiv_thickenAmbient (e : Ambient r d l) :
    fderiv ℝ thickenAmbient e = thickenLinear r d l :=
  ((thickenLinear r d l).hasFDerivAt.add_const _).fderiv

/-- A thickened vector has no component in the new time. -/
theorem imageVec_thickenAmbient (x : Total r d l) (u : (Fin r → ℝ) × (Fin d → ℝ)) :
    imageVec thickenAmbient x u = (u.1, Fin.cons 0 u.2) := by
  rw [imageVec_apply, fderiv_thickenAmbient, thickenLinear_apply]

/-- The cuts of a thickened family are submersive. -/
theorem cut_thicken {K : Fin d → ℕ} {M : Set (Total r d l)} {x : Total r d l}
    (σ : PBordSimplex r n d K l) (hσ : σ.M = M) (hx : x ∈ M) (i : Fin d) (j : Fin (K i + 1))
    (h1 : (σ.I i).a j x.2.2 ≤ x.2.1 i) (h2 : x.2.1 i ≤ (σ.I i).b j x.2.2) :
    IsSubmersiveOnAt (n + l) (Total.toAmbient '' M)
      ((cutProj r (d + 1) l i.succ).comp (thickenLinear r d l).toLinearMap)
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient := by
  subst hσ
  obtain ⟨hM, c, G, hc, hG, hker, hsur⟩ := σ.cut_submersive i j x hx h1 h2
  refine ⟨hM, c, G, hc, hG, fun e he => ⟨trivial, ?_⟩, fun w hw => ?_⟩
  · show (thickenLinear r d l e).2.2 ∈ _
    rw [thickenLinear_apply]
    exact (hker e he).2
  · obtain ⟨e, he, hew⟩ := hsur (fun p => w.1 ⟨p.1.succ, Fin.succ_le_succ_iff.2 p.2⟩, w.2)
      ⟨trivial, hw.2⟩
    refine ⟨e, he, Prod.ext (funext fun p => ?_) ?_⟩
    · obtain ⟨p, hp⟩ := p
      induction p using Fin.cases with
      | zero => exact absurd hp (by simp)
      | succ p =>
        show (thickenLinear r d l e).2.1 p.succ = _
        rw [thickenLinear_apply]
        simp only [Fin.cons_succ]
        exact congrFun (congrArg Prod.fst hew) ⟨p, Fin.succ_le_succ_iff.1 hp⟩
    · show (thickenLinear r d l e).2.2 = _
      rw [thickenLinear_apply]
      exact congrArg Prod.snd hew

/-- The thickening of a structured simplex. -/
theorem exists_strSimplex_thicken (hk : 0 < k 0)
    (σ : StrSimplex F E r n d (fun i => k i.succ) l) :
    ∃ τ : StrSimplex F E r n (d + 1) k l,
      τ.I = thickenIntervals k σ.I ∧ τ.graphInf = thickenGraph '' σ.graphInf := by
  have hpoint : ∀ x : Total r d l, (imagePoint thickenAmbient x).2 =
      (Fin.cons (1 / 2) x.2.1, x.2.2) := fun x => by rw [imagePoint_thickenAmbient]
  have hΨ : ContDiff ℝ ∞ (thickenAmbient (r := r) (d := d) (l := l)) :=
    (thickenLinear r d l).contDiff.add contDiff_const
  obtain ⟨τ, hI, -, hG⟩ := Looping.exists_strSimplex_image (P := σ.M) σ isOpen_univ
    (Set.inter_univ _).symm hΨ (fun e => by rw [thickenAmbient_apply])
    (fun x _ y _ h => by
      rw [imagePoint_thickenAmbient, imagePoint_thickenAmbient] at h
      obtain ⟨x1, x2, x3⟩ := x
      obtain ⟨y1, y2, y3⟩ := y
      simp only [Prod.mk.injEq, Fin.cons_inj, true_and] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl)
    (fun x _ => by
      rw [fderiv_thickenAmbient]
      intro a b h
      rw [thickenLinear_apply, thickenLinear_apply] at h
      obtain ⟨a1, a2, a3⟩ := a
      obtain ⟨b1, b2, b3⟩ := b
      simp only [Prod.mk.injEq, Fin.cons_inj, true_and] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl)
    (thickenIntervals k σ.I)
    (fun x hx => by
      rw [hpoint]
      exact (cons_half_mem_boxFamily hk _).2 (σ.subset_box x hx))
    (σ.isBounded.subset (by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by rw [imagePoint_thickenAmbient]⟩))
    (fun K hK hKc => by
      let tail : (Fin (d + 1) → ℝ) × ExtSimplex l → (Fin d → ℝ) × ExtSimplex l :=
        fun q => (fun i => q.1 i.succ, q.2)
      have ht : Continuous tail := by
        exact (continuous_pi fun i => (continuous_apply i.succ).comp continuous_fst).prodMk
          continuous_snd
      have hsub : tail '' K ⊆ boxFamily σ.I := by
        rintro _ ⟨q, hq, rfl⟩ i
        have := hK hq i.succ
        simpa [tail, thickenIntervals_succ] using this
      refine (σ.proper _ hsub (hKc.image ht)).of_isClosed_subset ?_ ?_
      · have e : σ.M ∩ imagePoint thickenAmbient ⁻¹' (Prod.snd ⁻¹' K) =
            (σ.M ∩ Prod.snd ⁻¹' (tail '' K)) ∩ imagePoint thickenAmbient ⁻¹' (Prod.snd ⁻¹' K) := by
          ext x
          constructor
          · rintro ⟨hx, hxK⟩
            refine ⟨⟨hx, _, hxK, ?_⟩, hxK⟩
            rw [hpoint]
            simp [tail]
          · exact fun h => ⟨h.1.1, h.2⟩
        rw [e]
        exact ((σ.proper _ hsub (hKc.image ht)).isClosed).inter
          ((hKc.isClosed.preimage continuous_snd).preimage (Looping.continuous_imagePoint hΨ))
      · rintro x ⟨hx, hxK⟩
        refine ⟨hx, _, hxK, ?_⟩
        rw [hpoint]
        simp [tail])
    (fun i j x hx h1 h2 => by
      rw [fderiv_thickenAmbient]
      rw [hpoint] at h1 h2
      induction i using Fin.cases with
      | zero =>
        exfalso
        simp only [thickenIntervals_zero, Fin.cons_zero] at h1 h2
        exact gapIntervals_not_half j _ ⟨h1, h2⟩
      | succ i =>
        simp only [thickenIntervals_succ, Fin.cons_succ] at h1 h2
        exact cut_thicken σ.toPBordSimplex rfl hx i j h1 h2)
    thickenGraph (fun x _ u _ v => by
      rw [imageVec_thickenAmbient, imagePoint_thickenAmbient]
      rfl)
  refine ⟨τ, hI, hG.trans (congrArg _ (Set.inter_eq_left.2 ?_))⟩
  rintro _ ⟨q, rfl⟩
  exact ⟨q.1.1, q.2.1, rfl⟩

/-- A thickened tuple is a tuple. -/
theorem thickenPlain_property (hk : 0 < k 0)
    (p : StableStrTuple F E n d q (fun i => k i.succ) l) :
    (∃ r : ℕ, ∀ β : Fin q, ∃ σ : StrSimplex F E r n (d + 1) k l,
      σ.I = thickenIntervals k p.1.1 ∧ σ.graphInf = thickenGraph '' p.1.2 β) ∧
    Pairwise (Function.onFun Disjoint fun β =>
      GraphInf.support F E (thickenGraph '' p.1.2 β)) := by
  obtain ⟨r, hr⟩ := p.2.1
  refine ⟨⟨r, fun β => ?_⟩, fun β β' hne => ?_⟩
  · obtain ⟨σ, hI, hG⟩ := hr β
    obtain ⟨τ, hτI, hτG⟩ := exists_strSimplex_thicken hk σ
    exact ⟨τ, hτI.trans (by rw [hI]), hτG.trans (by rw [hG])⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ ⟨_, ⟨w', hw', rfl⟩, e⟩
    refine Set.disjoint_left.1 (p.2.2 hne) ⟨w, hw, rfl⟩ ⟨w', hw', ?_⟩
    simp only [thickenGraph, Prod.mk.injEq, Fin.cons_inj, true_and] at e
    exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)

/-- The thickening of a tuple of disjoint structured bordisms. -/
def thickenPlain (hk : 0 < k 0) (p : StableStrTuple F E n d q (fun i => k i.succ) l) :
    StableStrTuple F E n (d + 1) q k l :=
  ⟨(thickenIntervals k p.1.1, fun β => thickenGraph '' p.1.2 β), thickenPlain_property hk p⟩

/-- A thickened tuple with coloured boundary is one. -/
theorem thickenBdry_property (hk : 0 < k 0)
    (p : StableBdryTuple F E n d q (fun i => k i.succ) l) :
    ∃ w : StableStrTuple F E n (d + 1) q k l, w.1.1 = thickenIntervals k p.1.1 ∧
      (∀ β, GraphInf.IsTransverse (thickenIntervals k p.1.1) (w.1.2 β)) ∧
        ∀ β, thickenGraph '' p.1.2 β = w.1.2 β ∩ GraphInf.halfSpace F E (d + 1) l := by
  obtain ⟨w, hI, htr, hG⟩ := p.2
  refine ⟨thickenPlain hk w, congrArg (thickenIntervals k) hI,
    fun β => isTransverse_thicken (htr β), fun β => ?_⟩
  rw [hG β, image_thickenGraph_inter_halfSpace]
  rfl

/-- The thickening of a tuple of bordisms with coloured boundary. -/
def thickenBdry (hk : 0 < k 0) (p : StableBdryTuple F E n d q (fun i => k i.succ) l) :
    StableBdryTuple F E n (d + 1) q k l :=
  ⟨(thickenIntervals k p.1.1, fun β => thickenGraph '' p.1.2 β), thickenBdry_property hk p⟩

/-- The thickening of a tuple of framed bordisms with free boundary. -/
def thickenFrBdry {n : ℕ} (hk : 0 < k 0) (p : StableFrBdryTuple n d q (fun i => k i.succ) l) :
    StableFrBdryTuple n (d + 1) q k l :=
  ⟨thickenBdry hk p.1, by
    rintro β _ ⟨z, hz, rfl⟩ h0
    exact p.2 β z hz h0⟩

end CobordismSingularities.Collar
