/-
A null rim is null on the closed side.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.Sides
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.Essential
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.EdgeValues

/-!
# Null rims beside a surface

Every point of a surface has beside it one corner of the new lakes on a given side, and its
polygon one lake.  The values of the segments from one point of each lake to these corners are a
flat labelling in the fundamental group of the closed side.  Its potential along a null rim turns
into values of the segments of the rim that multiply to one, so the rim is null in the closed side.

## Main results

* `LowDimensionalTopology.Tower.nullhomotopic_of_isRimNull`.

This file contains auxiliary lemmas only.
-/

open Set Canon NormalSurface NormalSurfaces NormalSurfaces.Retriangulate NormalSurfaces.Knottedness
open NormalSurfaces.Knottedness.PatternedComplex

noncomputable section

namespace LowDimensionalTopology.Tower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : PatternedComplex}
  {Q : C.Pattern} {pos : Fin (C.cut Q).size → E} {s : Point Q.count → Bool} {b : Bool}

/-- The values of the polygons at their points, from the corners beside them. -/
theorem exists_sideLabelling (hQ : IsPlaced (C.cut Q) pos) (hs : Q.IsCoorientation s)
    {G : Type} [Group G] (e : E → E → G)
    (he : ∀ p : Point Q.count, (!s p) = b →
      ∀ u ∈ facet (C.cut Q) pos (cutEquiv Q (.beside p)),
      ∀ v ∈ facet (C.cut Q) pos (cutEquiv Q (.beside p)),
      ∀ w ∈ facet (C.cut Q) pos (cutEquiv Q (.beside p)), e u v * e v w = e u w) :
    ∃ ψ : Point Q.count → G, Pattern.IsFlatLabelling Q ψ ∧ ∀ p : Point Q.count, (!s p) = b →
      ∃ c ∈ facet (C.cut Q) pos (cutEquiv Q (.beside p)),
        c = Classical.epsilon (· ∈ facet (C.cut Q) pos (cutEquiv Q (.beside p))) ∧
        ψ p = e c (pos (cutEquiv Q (.along p))) ∧
        ψ (Q.arc p) = e c (pos (cutEquiv Q (.beside p))) := by
  classical
  let F : Point Q.count → Set E := fun p =>
    facet (C.cut Q) pos (cutEquiv Q (.beside (if (!s p) = b then p else Q.arc p)))
  let v : Point Q.count → E := fun p =>
    if (!s p) = b then pos (cutEquiv Q (.along p)) else pos (cutEquiv Q (.beside (Q.arc p)))
  have harc : ∀ p, (!s (Q.arc p)) = b ↔ ¬ (!s p) = b := fun p => by
    rw [hs.arc]; cases s p <;> cases b <;> decide
  have hflip : ∀ p, (!s (Q.flipPoint p)) = b ↔ ¬ (!s p) = b := fun p => by
    rw [hs.flip]; cases s p <;> cases b <;> decide
  have hon : ∀ p, (!s (if (!s p) = b then p else Q.arc p)) = b := fun p => by
    split_ifs with h
    · exact h
    · exact (harc p).2 h
  have hnext : ∀ p : Point Q.count, pos (cutEquiv Q (.beside (Q.arc (Q.flipPoint p)))) =
      pos (cutEquiv Q (.along p)) ∧ facet (C.cut Q) pos (cutEquiv Q (.beside p)) =
        facet (C.cut Q) pos (cutEquiv Q (.beside (Q.arc (Q.flipPoint p)))) := fun p => by
    rw [show cutEquiv Q (.beside (Q.arc (Q.flipPoint p))) =
      (C.cut Q).next (cutEquiv Q (.beside p)) from (cut_next Q (.beside p)).symm]
    refine ⟨(hQ.pos_next _).trans (congrArg pos (cut_flip Q _)), facet_congr ?_⟩
    exact (Equiv.Perm.SameCycle.refl _ _).apply_right
  have hFarc : ∀ p, F (Q.arc p) = F p := fun p => by
    by_cases h : (!s p) = b
    · simp only [F, if_pos h, if_neg fun h' => (harc p).1 h' h, Q.arc_arc]
    · simp only [F, if_neg h, if_pos ((harc p).2 h)]
  have hflipOn : ∀ p, (!s p) = b → v (Q.flipPoint p) = v p ∧ F (Q.flipPoint p) = F p :=
    fun p h => by
      simp only [v, F, if_pos h, if_neg fun h' => (hflip p).1 h' h]
      exact ⟨(hnext p).1, (hnext p).2.symm⟩
  have hflipAll : ∀ p, v (Q.flipPoint p) = v p ∧ F (Q.flipPoint p) = F p := fun p => by
    by_cases h : (!s p) = b
    · exact hflipOn p h
    · obtain ⟨h₁, h₂⟩ := hflipOn _ ((hflip p).2 h)
      rw [Q.flipPoint_flipPoint] at h₁ h₂
      exact ⟨h₁.symm, h₂.symm⟩
  have hglueOn : ∀ p, C.kind p.1 = .glued → (!s p) = b → v (Q.gluePoint p) = v p := by
    intro p hk h
    have h' : ¬ (!s (Q.gluePoint p)) = b := by rw [hs.glue p hk, ← h]; simp
    simp only [v, if_pos h, if_neg h', Q.arc_gluePoint]
    have hd : (C.cut Q).kind (cutEquiv Q (.along p)) = .glued := by rw [cut_kind]; exact hk
    have := hQ.pos_flip_glue hd
    simp only [cut_glue, Pattern.cutGlue, if_pos hk, cut_flip, Pattern.cutFlip] at this
    exact this
  have hglue : ∀ p, v (Q.gluePoint p) = v p := fun p => by
    by_cases hk : C.kind p.1 = .glued
    · by_cases h : (!s p) = b
      · exact hglueOn p hk h
      · have h' := hglueOn (Q.gluePoint p) (by rw [Q.fst_gluePoint, C.kind_glue, hk])
          (by rw [hs.glue p hk]; cases hp : s p <;> cases b <;> simp [hp] at h ⊢)
        rw [Q.gluePoint_gluePoint] at h'
        exact h'.symm
    · rw [Q.gluePoint_eq_self hk]
  have hv : ∀ p, v p ∈ F p := fun p => by
    by_cases h : (!s p) = b
    · simp only [v, F, if_pos h]
      rw [← (hnext p).1, (hnext p).2]
      exact pos_mem_facet (Equiv.Perm.SameCycle.refl _ _)
    · simp only [v, F, if_neg h]
      exact pos_mem_facet (Equiv.Perm.SameCycle.refl _ _)
  have hc : ∀ p, Classical.epsilon (· ∈ F p) ∈ F p := fun p =>
    Classical.epsilon_spec (p := (· ∈ F p)) ⟨_, hv p⟩
  have hstep : ∀ p, (e (Classical.epsilon (· ∈ F p)) (v p))⁻¹ *
      e (Classical.epsilon (· ∈ F (Q.arc p))) (v (Q.arc p)) = e (v p) (v (Q.arc p)) := fun p => by
    rw [hFarc, inv_mul_eq_iff_eq_mul]
    exact (he _ (hon p) _ (hc p) _ (hv p) _
      (show v (Q.arc p) ∈ F p from hFarc p ▸ hv (Q.arc p))).symm
  refine ⟨fun p => e (Classical.epsilon (· ∈ F p)) (v p),
    ⟨fun p => by simp only [(hflipAll p).1, (hflipAll p).2], fun p => ?_⟩, fun p h => ?_⟩
  · rw [hstep, hstep, hglue, Q.arc_gluePoint, hglue]
  · have hF : F p = facet (C.cut Q) pos (cutEquiv Q (.beside p)) := by simp only [F, if_pos h]
    refine ⟨_, hF ▸ hc p, rfl, ?_, ?_⟩
    · simp only [hF, v, if_pos h]
    · simp only [hFarc, hF, v, if_neg (fun h' => (harc p).1 h' h), Q.arc_arc]

variable {n N : ℕ} {V : Fin n → Fin 4 → Fin N} {h : IsStageData V}
  {P : h.simplicialComplex.Pattern} {x : Fin n × Fin 10 → ℕ} {σ : Point P.count → Bool}
  (hx : IsLabelledNumbers V x)
  (hcount : ∀ d : Fin h.simplicialComplex.size, P.count d + 1 = dartGaps x d)
  (harc : ∀ p : Point P.count, ∃ (k : Fin 7) (j : ℕ),
    j < x ((dartEquiv h p.1).1, k.castLE (by norm_num)) ∧
    ∀ q ∈ [p, P.arc p], discLevel x (dartEquiv h p.1).1 k
      (edgePoint (dartEquiv h q.1).2.1 (Simplicial.far (dartEquiv h q.1).2)
        ((q.2.1 + 1 : ℕ) / (P.count q.1 + 1 : ℕ))) = j + 1)
  (hman : IsPLManifoldSet 3 (cutComplement V x))

include hx hcount harc hman in
/-- **A null rim is null on the closed side.** -/
theorem nullhomotopic_of_isRimNull (hσ : P.IsCoorientation σ)
    (D : (h.simplicialComplex.cut P).Pattern) (xD : Point D.count → Fin N → ℝ) (k : ℕ)
    (r : ℕ → Point D.count) (g : C(Circle, sideRegion (P := P) x σ b))
    (hk : 0 < k)
    (hxD : ∀ q : Point D.count, xD q ∈ openEdge (h.simplicialComplex.cut P) (cutPos x P) q.1 ∧
      xD (D.flipPoint q) = xD q ∧ xD (D.gluePoint q) = xD q)
    (hside : ∀ q : Point D.count, (h.simplicialComplex.cut P).kind q.1 = .lake →
      Pattern.OnSide σ b ((cutEquiv P).symm q.1))
    (hr : ∀ i, r (i + k) = r i ∧ (h.simplicialComplex.cut P).kind (r i).1 = .lake ∧
      xD (r (i + 1)) = xD (D.arc (r i)) ∧ r (i + 1) ≠ D.arc (r i) ∧
      StateCircles.circleSetoid D.flipPoint D.gluePoint (D.arc (r i)) (r (i + 1)))
    (hg : ∀ i : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
      (g (Circle.exp (2 * Real.pi * ((i + t) / k))) : Fin N → ℝ) =
        (1 - t) • xD (r i) + t • xD (D.arc (r i)))
    (hnull : Pattern.IsRimNull D) :
    ((⟨inclusion (sideRegion_subset_closedSide hx hcount harc hman),
      continuous_inclusion _⟩ : C(sideRegion (P := P) x σ b, closedSide (P := P) x σ b)).comp
        g).Nullhomotopic := by
  classical
  have hQ := isPlaced_cutPos hx hcount harc (P := P)
  set G := (⟨inclusion (sideRegion_subset_closedSide hx hcount harc hman),
    continuous_inclusion _⟩ : C(sideRegion (P := P) x σ b, closedSide (P := P) x σ b)).comp g
  obtain ⟨e, he, hloop⟩ := exists_segmentValues (G 1)
  -- the lakes on the side
  have hsub : ∀ p, (!σ p) = b → facet (h.simplicialComplex.cut P) (cutPos x P)
      (cutEquiv P (.beside p)) ⊆ closedSide (P := P) x σ b := fun p hp => by
    refine subset_biUnion_of_mem (u := fun d => facet (h.simplicialComplex.cut P) (cutPos x P) d) ?_
    show Pattern.OnSide σ b _
    rw [Equiv.symm_apply_apply]
    exact hp
  obtain ⟨ψ, hψ, hcorner⟩ := exists_sideLabelling hQ hσ e fun p hp u hu v hv w hw =>
    he _ (hsub p hp) (convex_convexHull ℝ _) u hu v hv w hw
  obtain ⟨lam, hlam⟩ := hnull _ ψ hψ
  have hlake : ∀ q : Point D.count, (h.simplicialComplex.cut P).kind q.1 = .lake →
      ∃ p, q.1 = cutEquiv P (.beside p) ∧ (!σ p) = b := fun q hq => by
    have hq' := hside q hq
    obtain ⟨u, hu⟩ := (cutEquiv P).surjective q.1
    rw [← hu, Equiv.symm_apply_apply] at hq'
    rcases u with y | p | p
    exacts [hq'.elim, hq'.elim, ⟨p, hu.symm, hq'⟩]
  have hedge : ∀ (q : Point D.count) d, (h.simplicialComplex.cut P).SameRegion d q.1 →
      xD q ∈ facet (h.simplicialComplex.cut P) (cutPos x P) d := fun q d hd =>
    hQ.segment_subset_facet hd (openSegment_subset_segment ℝ _ _ (hxD q).1)
  let c : Set (Fin N → ℝ) → Fin N → ℝ := fun F => Classical.epsilon (· ∈ F)
  let μ : ℕ → FundamentalGroup (closedSide (P := P) x σ b) (G 1) := fun i =>
    lam (r i) * e (c (facet (h.simplicialComplex.cut P) (cutPos x P) (r i).1)) (xD (r i))
  refine hloop G k hk rfl (fun i _ => ?_) μ
    (by simp only [μ]; rw [show r k = r 0 by simpa using (hr 0).1]) fun i _ => ?_
  · obtain ⟨p, hp, hpb⟩ := hlake (r i) (hr i).2.1
    refine ⟨_, hp ▸ hsub p hpb, convex_convexHull ℝ _, fun t ht => ?_⟩
    show (g _ : Fin N → ℝ) ∈ _
    rw [hg i t ht]
    exact (convex_convexHull ℝ _) (hedge _ _ (Equiv.Perm.SameCycle.refl _ _))
      (hedge _ _ (D.sameRegion_arc _)) (by linarith [ht.2]) ht.1 (by ring)
  set z := D.arc (r i) with hz
  have hzk : (h.simplicialComplex.cut P).kind z.1 = .lake := by
    rw [hz, D.kind_arc]
    exact (hr i).2.1
  obtain ⟨p, hp, hpb⟩ := hlake z hzk
  -- across the glued sides to the next point
  have hpk : h.simplicialComplex.kind p.1 = .glued := by
    by_contra hne
    have hl := cut_kind_eq_lake (d := (D.flipPoint z).1) (P := P) (by
      rw [D.fst_flipPoint, hp, cut_flip, cut_kind]; exact hne)
    have := hside _ hl
    rwa [D.fst_flipPoint, hp, cut_flip, Equiv.symm_apply_apply] at this
  set y := D.flipPoint (D.gluePoint (D.flipPoint z)) with hy
  set p' := P.gluePoint (P.arc p) with hp'
  have hy₁ : y.1 = cutEquiv P (.beside p') := by
    rw [hy, D.fst_flipPoint, D.fst_gluePoint, D.fst_flipPoint, hp, cut_flip, Pattern.cutFlip,
      cut_glue, Pattern.cutGlue, if_pos hpk, cut_flip]
    rfl
  have hyne : y ≠ z := fun e' => by
    have e₁ := congrArg D.flipPoint e'
    rw [hy, D.flipPoint_flipPoint] at e₁
    have e₂ := congrArg Sigma.fst e₁
    rw [D.fst_gluePoint] at e₂
    refine ((h.simplicialComplex.cut P).glue_ne_iff _).2 ?_ e₂
    rw [D.fst_flipPoint, hp, cut_flip, cut_kind]
    exact hpk
  have hykind : (h.simplicialComplex.cut P).kind y.1 = .lake := by rw [hy₁, cut_kind]; rfl
  have hnext : r (i + 1) = y := by
    refine (existsUnique_other_fixed D.flipPoint_flipPoint D.flipPoint_ne D.gluePoint_gluePoint
      (x := z) (D.gluePoint_eq_self (by rw [hzk]; decide))).unique
      ⟨(hr i).2.2.2.1, D.gluePoint_eq_self (by rw [(hr (i + 1)).2.1]; decide), (hr i).2.2.2.2⟩
      ⟨hyne, D.gluePoint_eq_self (by rw [hykind]; decide), ?_⟩
    exact Setoid.trans' _ (StateCircles.circleSetoid_left _ _ _)
      (Setoid.trans' _ (StateCircles.circleSetoid_right _ _ _)
        (StateCircles.circleSetoid_left _ _ _))
  obtain ⟨hl₁, hl₂⟩ := hlam z p hp
  rw [← hy, ← hp'] at hl₂
  rw [show D.arc z = r i by rw [hz, D.arc_arc]] at hl₁
  have hp'b : (!σ p') = b := by
    rw [hp', hσ.glue _ (by rw [P.kind_arc, hpk]), hσ.arc, Bool.not_not]
    exact hpb
  obtain ⟨c₀, hc₀, rfl, -, hψ₀⟩ := hcorner p hpb
  obtain ⟨c₁, hc₁, rfl, hψ₁, -⟩ := hcorner p' hp'b
  -- both lakes have the corner at the far end
  have hend : cutPos x P (cutEquiv P (.along p')) = cutPos x P (cutEquiv P (.beside p)) := by
    have hd : (h.simplicialComplex.cut P).kind (cutEquiv P (.along p)) = .glued := by
      rw [cut_kind]
      exact hpk
    have := hQ.pos_glue _ hd
    rw [cut_glue, Pattern.cutGlue, if_pos hpk, cut_flip] at this
    exact this
  rw [hψ₀, hψ₁, hend] at hl₂
  have hA₀ := hedge z (cutEquiv P (.beside p)) (by rw [hp]; exact Equiv.Perm.SameCycle.refl _ _)
  have hA₁ := hedge y (cutEquiv P (.beside p')) (by rw [hy₁]; exact Equiv.Perm.SameCycle.refl _ _)
  have hxy : xD y = xD z := by rw [← hnext]; exact (hr i).2.2.1
  rw [hxy] at hA₁
  have hfar₀ : cutPos x P (cutEquiv P (.beside p)) ∈
      facet (h.simplicialComplex.cut P) (cutPos x P) (cutEquiv P (.beside p)) :=
    pos_mem_facet (Equiv.Perm.SameCycle.refl _ _)
  have hfar₁ : cutPos x P (cutEquiv P (.beside p)) ∈
      facet (h.simplicialComplex.cut P) (cutPos x P) (cutEquiv P (.beside p')) := by
    rw [← hend, show cutEquiv P (.along p') = (h.simplicialComplex.cut P).flip
      (cutEquiv P (.beside p')) from (cut_flip P (.beside p')).symm, ← hQ.pos_next]
    exact pos_mem_facet ((Equiv.Perm.SameCycle.refl _ _).apply_right)
  rw [← he _ (hsub p hpb) (convex_convexHull ℝ _) _ hc₀ _ hA₀ _ hfar₀,
    ← he _ (hsub p' hp'b) (convex_convexHull ℝ _) _ hc₁ _ hA₁ _ hfar₁, ← mul_assoc, ← mul_assoc,
    mul_left_inj, ← hl₁] at hl₂
  have hF : facet (h.simplicialComplex.cut P) (cutPos x P) (r i).1 =
      facet (h.simplicialComplex.cut P) (cutPos x P) (cutEquiv P (.beside p)) :=
    (facet_congr (D.sameRegion_arc (r i))).trans (by rw [← hz, hp])
  have hv₀ : (G (Circle.exp (2 * Real.pi * ((i : ℝ) / k))) : Fin N → ℝ) = xD (r i) := by
    show (g _ : Fin N → ℝ) = _
    simpa using hg i 0 ⟨le_rfl, zero_le_one⟩
  have hv₁ : (G (Circle.exp (2 * Real.pi * (((i + 1 : ℕ) : ℝ) / k))) : Fin N → ℝ) = xD z := by
    show (g _ : Fin N → ℝ) = _
    simpa [hz] using hg i 1 ⟨zero_le_one, le_rfl⟩
  simp only [μ, c, hnext, hy₁, hxy, hv₀, hv₁, hF]
  have hA : xD (r i) ∈ facet (h.simplicialComplex.cut P) (cutPos x P) (cutEquiv P (.beside p)) :=
    hF ▸ hedge (r i) _ (Equiv.Perm.SameCycle.refl _ _)
  rw [mul_assoc, he _ (hsub p hpb) (convex_convexHull ℝ _) _ hc₀ _ hA _ hA₀]
  exact hl₂

end LowDimensionalTopology.Tower
