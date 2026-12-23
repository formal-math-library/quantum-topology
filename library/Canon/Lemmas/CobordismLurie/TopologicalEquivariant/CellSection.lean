import Canon.Lemmas.CobordismLow.CW.DiscLift
import Canon.Lemmas.CobordismLow.Equivariant.SimplexLift
import Canon.Lemmas.CobordismLurie.TopologicalEquivariant.BundleGluing
import Mathlib.Topology.LocalAtTarget

/-!
# Equivariant sections over a CW complex

Let `π : P → X` be a principal bundle over a Hausdorff CW complex and `q : W → P` an equivariant
map along which maps extend from spheres to discs. Then `q` has a continuous equivariant section,
built cell by cell: over a closed cell the bundle has a lift, and an equivariant map is determined
by, and continuous with, its values along lifts.

## Main results

* `CobordismLurie.TopEq.continuous_of_continuous_lift`: continuity of an equivariant map is
  checked along lifts of a quotient map of the base.
* `CobordismLurie.TopEq.exists_equivariant_section`: the section.
-/

open Set Metric Topology

open Topology.RelCWComplex (cell map skeletonLT openCell closedCell)

namespace CobordismLurie.TopEq

variable {G P X W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace P] [TopologicalSpace X] [MulAction G P] [TopologicalSpace W] [MulAction G W]
  [ContinuousSMul G W] {π : P → X}

/-- An equivariant map out of the part of a principal bundle over a subset of the base is
continuous when it is continuous along a continuous lift of a quotient map onto that subset. -/
theorem continuous_of_continuous_lift (h : IsPrincipalBundle G π) {Z : Type} [TopologicalSpace Z]
    {T : Set X} {q : Z → T} (hq : IsQuotientMap q) (f : {p // π p ∈ T} → W)
    (heq : ∀ (g : G) (p p' : {p // π p ∈ T}), p'.1 = g • p.1 → f p' = g • f p)
    (s : C(Z, P)) (hs : ∀ z, π (s z) = (q z).1)
    (hf : Continuous fun z => f ⟨s z, (hs z).symm ▸ (q z).2⟩) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  obtain ⟨e, hx, he⟩ := h.exists_leftChart (π p₀.1)
  let U : Set T := Subtype.val ⁻¹' e.baseSet
  have hq' : IsQuotientMap (U.restrictPreimage q) :=
    hq.restrictPreimage_isOpen (e.open_baseSet.preimage continuous_subtype_val)
  have htgt : ∀ u : U, (u.1.1, (1 : G)) ∈ e.target := fun u => e.mem_target.2 u.2
  let σ : C(U, P) := ⟨fun u => e.toOpenPartialHomeomorph.symm (u.1.1, 1),
    e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
      ((continuous_subtype_val.comp continuous_subtype_val).prodMk continuous_const) htgt⟩
  have hπσ : ∀ u, π (σ u) = u.1.1 := fun u => e.proj_symm_apply (htgt u)
  have hfσ : Continuous fun u : U => f ⟨σ u, (hπσ u).symm ▸ u.1.2⟩ := by
    refine hq'.continuous_iff.2 ?_
    obtain ⟨g, hg⟩ := CobordismLow.exists_continuous_smul_eq h
      (s.comp ⟨fun z : q ⁻¹' U => z.1, continuous_subtype_val⟩)
      (σ.comp ⟨U.restrictPreimage q, hq'.continuous⟩)
      fun z => (hs z.1).trans (hπσ (U.restrictPreimage q z)).symm
    exact (g.continuous.smul (hf.comp continuous_subtype_val)).congr fun z =>
      (heq (g z) ⟨s z.1, _⟩ _ (hg z).symm).symm
  have hNo : IsOpen {p : {p // π p ∈ T} | p.1 ∈ e.source} :=
    e.open_source.preimage continuous_subtype_val
  refine (continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt
    (hNo.mem_nhds (e.mem_source.2 hx))
  let χ : {p : {p // π p ∈ T} | p.1 ∈ e.source} → U := fun p =>
    ⟨⟨π p.1.1, p.1.2⟩, e.mem_source.1 p.2⟩
  have hχ : Continuous χ :=
    ((h.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
      _).subtype_mk _
  refine ((continuous_snd.comp (e.toOpenPartialHomeomorph.continuousOn.comp_continuous
    (continuous_subtype_val.comp continuous_subtype_val)
    fun p : {p : {p // π p ∈ T} | p.1 ∈ e.source} => (p.2 : p.1.1 ∈ e.source))).smul
      (hfσ.comp hχ)).congr fun p => (heq _ _ p.1 ?_).symm
  have hσs : σ (χ p) ∈ e.source := e.mem_source.2 ((hπσ _).symm ▸ (χ p).2)
  refine e.injOn p.2 (he _ hσs _).1 ?_
  show e p.1.1 = e ((e p.1.1).2 • σ (χ p))
  rw [(he _ hσs _).2]
  have hσe : e (σ (χ p)) = (π p.1.1, 1) := e.apply_symm_apply (htgt (χ p))
  rw [hσe, mul_one]
  exact (e.mk_proj_snd p.2).symm

section Cells

variable [T2Space X] [Topology.CWComplex (univ : Set X)]

omit [TopologicalSpace G] [TopologicalSpace P] [MulAction G P] in
/-- A point off the previous skeleton lies on one point of one closed cell of its dimension. -/
theorem eq_of_map_eq_of_notMem_skeletonLT {k : ℕ} {i i' : cell (univ : Set X) k}
    {v v' : closedBall (0 : Fin k → ℝ) 1} (he : map k i' v'.1 = map k i v.1)
    (hk : map k i v.1 ∉ (skeletonLT (univ : Set X) (k : ℕ∞) : Set X)) : i' = i ∧ v' = v := by
  have hb : ∀ (j : cell (univ : Set X) k) (w : closedBall (0 : Fin k → ℝ) 1),
      map k j w.1 = map k i v.1 → w.1 ∈ ball (0 : Fin k → ℝ) 1 := fun j w hw => by
    rcases (ball_union_sphere (x := (0 : Fin k → ℝ)) (ε := 1)).symm.subset w.2 with hb | hb
    · exact hb
    · refine absurd ?_ hk
      rw [← hw]
      exact RelCWComplex.cellFrontier_subset_skeletonLT k j ⟨w.1, hb, rfl⟩
  have hii : (⟨k, i'⟩ : Σ n, cell (univ : Set X) n) = ⟨k, i⟩ := by
    by_contra hne
    exact (RelCWComplex.disjoint_openCell_of_ne hne).le_bot
      ⟨⟨v'.1, hb i' v' he, rfl⟩, ⟨v.1, hb i v rfl, he.symm⟩⟩
  obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 hii).2
  exact ⟨rfl, Subtype.ext ((map k i').injOn
    (RelCWComplex.source_eq k i' ▸ hb i' v' he)
    (RelCWComplex.source_eq k i' ▸ hb i' v rfl) he)⟩

omit [IsTopologicalGroup G] in
/-- A point of the bundle over a skeleton but not over the previous one is a translate of the lift
of a point of a closed cell. -/
theorem exists_smul_lift_eq (h : IsPrincipalBundle G π) {k : ℕ}
    (l : cell (univ : Set X) k → closedBall (0 : Fin k → ℝ) 1 → P)
    (hl : ∀ i v, π (l i v) = map k i v.1)
    (p : {p // π p ∈ (skeletonLT (univ : Set X) ((k + 1 : ℕ) : ℕ∞) : Set X)})
    (hp : π p.1 ∉ (skeletonLT (univ : Set X) (k : ℕ∞) : Set X)) :
    ∃ x : (Σ _ : cell (univ : Set X) k, closedBall (0 : Fin k → ℝ) 1 × G),
      x.2.2 • l x.1 x.2.1 = p.1 := by
  obtain ⟨m, hm, j, v, hv, he⟩ := Topology.CWComplex.mem_skeletonLT_iff.1 p.2
  rcases (Nat.lt_succ_iff.1 (by exact_mod_cast hm) : m ≤ k).lt_or_eq with hm | rfl
  · exact absurd (Topology.CWComplex.mem_skeletonLT_iff.2
      ⟨m, by exact_mod_cast hm, j, v, hv, he⟩) hp
  · obtain ⟨g, hg⟩ := h.exists_smul_eq ((hl j ⟨v, ball_subset_closedBall hv⟩).trans he)
    exact ⟨⟨j, ⟨v, ball_subset_closedBall hv⟩, g⟩, hg⟩

/-- An equivariant section over a skeleton extends to the next skeleton when maps extend along
`q` from spheres to discs. -/
theorem exists_section_skeleton_succ (h : IsPrincipalBundle G π) (q : C(W, P))
    (hq : ∀ (g : G) w, q (g • w) = g • q w)
    (ext : ∀ (k : ℕ) (p : C(closedBall (0 : Fin k → ℝ) 1, P))
      (w : C(sphere (0 : Fin k → ℝ) 1, W)),
      (∀ s, q (w s) = p ⟨s.1, sphere_subset_closedBall s.2⟩) →
      ∃ w' : C(closedBall (0 : Fin k → ℝ) 1, W), (∀ x, q (w' x) = p x) ∧
        ∀ s : sphere (0 : Fin k → ℝ) 1, w' ⟨s.1, sphere_subset_closedBall s.2⟩ = w s)
    (k : ℕ) (J : C({p // π p ∈ (skeletonLT (univ : Set X) (k : ℕ∞) : Set X)}, W))
    (hJq : ∀ p, q (J p) = p.1)
    (hJg : ∀ (g : G) p p', p'.1 = g • p.1 → J p' = g • J p) :
    ∃ J' : C({p // π p ∈ (skeletonLT (univ : Set X) ((k + 1 : ℕ) : ℕ∞) : Set X)}, W),
      (∀ p, q (J' p) = p.1) ∧ (∀ (g : G) p p', p'.1 = g • p.1 → J' p' = g • J' p) ∧
      ∀ p p', p'.1 = p.1 → J' p' = J p := by
  classical
  have hball : ∀ i : cell (univ : Set X) k,
      ContinuousOn (map k i) (closedBall (0 : Fin k → ℝ) 1) := RelCWComplex.continuousOn k
  choose l hlc hl using fun i => CobordismLow.exists_lift_closedBall h (hball i)
  have hfr : ∀ i (v : closedBall (0 : Fin k → ℝ) 1), v.1 ∈ sphere (0 : Fin k → ℝ) 1 →
      π (l i v) ∈ (skeletonLT (univ : Set X) (k : ℕ∞) : Set X) := fun i v hv => by
    rw [hl i v]
    exact RelCWComplex.cellFrontier_subset_skeletonLT k i ⟨v.1, hv, rfl⟩
  let js : ∀ i, C(sphere (0 : Fin k → ℝ) 1, W) := fun i =>
    ⟨fun v => J ⟨l i ⟨v.1, sphere_subset_closedBall v.2⟩, hfr i _ v.2⟩,
      J.continuous.comp (((hlc i).comp (continuous_subtype_val.subtype_mk _)).subtype_mk _)⟩
  choose c hcq hcs using fun i => ext k ⟨l i, hlc i⟩ (js i) fun v => hJq _
  have hnot : ∀ i (v : closedBall (0 : Fin k → ℝ) 1),
      π (l i v) ∈ (skeletonLT (univ : Set X) (k : ℕ∞) : Set X) →
      v.1 ∈ sphere (0 : Fin k → ℝ) 1 := fun i v hmem => by
    rcases (ball_union_sphere (x := (0 : Fin k → ℝ)) (ε := 1)).symm.subset v.2 with hv | hv
    · rw [hl i v] at hmem
      exact absurd ⟨v.1, hv, rfl⟩ (Set.disjoint_left.1
        (RelCWComplex.disjoint_skeletonLT_openCell (C := (univ : Set X)) (j := i) le_rfl) hmem)
    · exact hv
  have hex := exists_smul_lift_eq h l hl
  let F : {p // π p ∈ (skeletonLT (univ : Set X) ((k + 1 : ℕ) : ℕ∞) : Set X)} → W := fun p =>
    if hp : π p.1 ∈ (skeletonLT (univ : Set X) (k : ℕ∞) : Set X) then J ⟨p.1, hp⟩
    else let x := (hex p hp).choose; x.2.2 • c x.1 x.2.1
  have hold : ∀ p p', p'.1 = p.1 → F p' = J p := by
    rintro ⟨p, hp⟩ ⟨_, hp'⟩ rfl
    exact dif_pos hp
  have hnew : ∀ i v (g : G) p, p.1 = g • l i v → F p = g • c i v := by
    rintro i v g ⟨p, hp⟩ rfl
    have hπ : π (g • l i v) = π (l i v) := h.map_smul _ _
    by_cases hk : π (g • l i v) ∈ (skeletonLT (univ : Set X) (k : ℕ∞) : Set X)
    · have hv : v.1 ∈ sphere (0 : Fin k → ℝ) 1 := hnot i v (by rw [← hπ]; exact hk)
      rw [hold ⟨g • l i v, hk⟩ ⟨g • l i v, hp⟩ rfl]
      exact (hJg g ⟨l i v, hfr i v hv⟩ ⟨g • l i v, hk⟩ rfl).trans
        (congrArg (g • ·) (hcs i ⟨v.1, hv⟩).symm)
    · simp only [F, dif_neg hk]
      generalize_proofs hx
      have hg := hx.choose_spec
      generalize hx.choose = x at hg ⊢
      obtain ⟨i', v', g'⟩ := x
      have he : map k i' v'.1 = map k i v.1 := by
        rw [← hl i' v', ← hl i v, ← h.map_smul g', hg, hπ]
      obtain ⟨rfl, rfl⟩ : i' = i ∧ v' = v := eq_of_map_eq_of_notMem_skeletonLT he (by
        rw [← hl i v, ← hπ]
        exact hk)
      rw [CobordismLow.eq_of_smul_eq_smul h hg]
  have hFg : ∀ (g : G) p p', p'.1 = g • p.1 → F p' = g • F p := by
    intro g p p' hp
    by_cases hk : π p.1 ∈ (skeletonLT (univ : Set X) (k : ℕ∞) : Set X)
    · have hk' : π p'.1 ∈ (skeletonLT (univ : Set X) (k : ℕ∞) : Set X) := by
        rw [hp, h.map_smul]
        exact hk
      rw [hold ⟨p.1, hk⟩ p rfl, hold ⟨p'.1, hk'⟩ p' rfl]
      exact hJg g _ _ hp
    · obtain ⟨⟨i, v, g'⟩, hg'⟩ := hex p hk
      rw [hnew i v g' p hg'.symm,
        hnew i v (g * g') p' (by rw [hp, ← hg', mul_smul]), mul_smul]
  have hFq : ∀ p, q (F p) = p.1 := fun p => by
    by_cases hk : π p.1 ∈ (skeletonLT (univ : Set X) (k : ℕ∞) : Set X)
    · rw [hold ⟨p.1, hk⟩ p rfl]
      exact hJq _
    · obtain ⟨⟨i, v, g'⟩, hg'⟩ := hex p hk
      rw [hnew i v g' p hg'.symm, hq, hcq]
      exact hg'
  refine ⟨⟨F, ?_⟩, hFq, hFg, hold⟩
  let A : Set X := skeletonLT (univ : Set X) (k : ℕ∞)
  let r : {p // π p ∈ A} → A := A.restrictPreimage π
  have hr : IsOpenQuotientMap r :=
    ⟨h.surjective.restrictPreimage _, h.continuous.restrictPreimage, h.isOpenMap.restrictPreimage _⟩
  have hQ : IsQuotientMap fun z : {p // π p ∈ A} ⊕
      (Σ _ : cell (univ : Set X) k, closedBall (0 : Fin k → ℝ) 1) =>
      skeletonGlue (univ : Set X) k (Sum.map r id z) :=
    (isQuotientMap_skeletonGlue _ k).comp
      (IsOpenQuotientMap.isQuotientMap
        ⟨Sum.map_surjective.2 ⟨hr.surjective, Function.surjective_id⟩,
        hr.continuous.sumMap continuous_id, hr.isOpenMap.sumMap IsOpenMap.id⟩)
  refine continuous_of_continuous_lift h hQ F hFg
    ⟨Sum.elim Subtype.val fun z => l z.1 z.2,
      continuous_subtype_val.sumElim (continuous_sigma hlc)⟩ ?_ ?_
  · rintro (p | z)
    · rfl
    · exact hl z.1 z.2
  · refine continuous_sum_dom.2 ⟨J.continuous.congr fun p => (hold p _ rfl).symm, ?_⟩
    exact continuous_sigma fun i => (c i).continuous.congr fun v =>
      ((hnew i v 1 _ (one_smul G _).symm).trans (one_smul G _)).symm

/-- **Equivariant sections.** An equivariant map onto a principal bundle over a Hausdorff CW
complex along which maps extend from spheres to discs has a continuous equivariant section. -/
theorem exists_equivariant_section [ContinuousSMul G P] (h : IsPrincipalBundle G π) (q : C(W, P))
    (hq : ∀ (g : G) w, q (g • w) = g • q w)
    (ext : ∀ (k : ℕ) (p : C(closedBall (0 : Fin k → ℝ) 1, P))
      (w : C(sphere (0 : Fin k → ℝ) 1, W)),
      (∀ s, q (w s) = p ⟨s.1, sphere_subset_closedBall s.2⟩) →
      ∃ w' : C(closedBall (0 : Fin k → ℝ) 1, W), (∀ x, q (w' x) = p x) ∧
        ∀ s : sphere (0 : Fin k → ℝ) 1, w' ⟨s.1, sphere_subset_closedBall s.2⟩ = w s) :
    ∃ J : C(P, W), (∀ p, q (J p) = p) ∧ ∀ (g : G) p, J (g • p) = g • J p := by
  let Good : ∀ k : ℕ, Type := fun k =>
    {J : C({p // π p ∈ (skeletonLT (univ : Set X) (k : ℕ∞) : Set X)}, W) //
      (∀ p, q (J p) = p.1) ∧ ∀ (g : G) p p', p'.1 = g • p.1 → J p' = g • J p}
  have h0 : ∀ p : {p // π p ∈ (skeletonLT (univ : Set X) ((0 : ℕ) : ℕ∞) : Set X)}, False :=
    fun p => by simpa [CWComplex.skeletonLT_zero_eq_empty] using p.2
  choose next hnq hng hnJ using fun k (J : Good k) =>
    exists_section_skeleton_succ h q hq ext k J.1 J.2.1 J.2.2
  let Js : ∀ k, Good k := fun k => Nat.rec
    (⟨⟨fun p => (h0 p).elim, continuous_iff_continuousAt.2 fun p => (h0 p).elim⟩,
      fun p => (h0 p).elim, fun _ p => (h0 p).elim⟩ : Good 0)
    (fun k J => ⟨next k J, hnq k J, hng k J⟩) k
  have hle : ∀ (m d : ℕ) p p', p'.1 = p.1 → (Js (m + d)).1 p' = (Js m).1 p := by
    intro m d
    induction d with
    | zero => exact fun p p' e => congrArg (Js m).1 (Subtype.ext e)
    | succ d ih =>
      intro p p' e
      have hp : π p.1 ∈ (skeletonLT (univ : Set X) ((m + d : ℕ) : ℕ∞) : Set X) :=
        RelCWComplex.skeletonLT_mono (by norm_cast; omega) p.2
      exact (hnJ (m + d) (Js (m + d)) ⟨p.1, hp⟩ p' e).trans (ih p ⟨p.1, hp⟩ rfl)
  have hex : ∀ p, ∃ k : ℕ, π p ∈ (skeletonLT (univ : Set X) (k : ℕ∞) : Set X) := fun p =>
    mem_iUnion.1 ((RelCWComplex.iUnion_skeletonLT_eq_complex (C := (univ : Set X))).ge
      (mem_univ (π p)))
  choose n hn using hex
  have hJ : ∀ p (k : ℕ) (hp : π p ∈ (skeletonLT (univ : Set X) (k : ℕ∞) : Set X)),
      (Js (n p)).1 ⟨p, hn p⟩ = (Js k).1 ⟨p, hp⟩ := by
    intro p k hp
    suffices ∀ (m : ℕ) (hm : π p ∈ (skeletonLT (univ : Set X) (m : ℕ∞) : Set X)),
        (Js m).1 ⟨p, hm⟩ = (Js k).1 ⟨p, hp⟩ from this _ (hn p)
    intro m hm
    rcases le_total k m with hk | hk <;> obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    · exact hle k d _ _ rfl
    · exact (hle m d _ _ rfl).symm
  have heq : ∀ (g : G) p, (Js (n (g • p))).1 ⟨g • p, hn _⟩ = g • (Js (n p)).1 ⟨p, hn p⟩ := by
    intro g p
    have hp : π (g • p) ∈ (skeletonLT (univ : Set X) (n p : ℕ∞) : Set X) := by
      rw [h.map_smul]
      exact hn p
    rw [hJ (g • p) (n p) hp]
    exact (Js (n p)).2.2 g ⟨p, hn p⟩ ⟨g • p, hp⟩ rfl
  let F : {p // π p ∈ (univ : Set X)} → W := fun p => (Js (n p.1)).1 ⟨p.1, hn p.1⟩
  let r : ∀ k : ℕ, {p // π p ∈ (skeletonLT (univ : Set X) (k : ℕ∞) : Set X)} →
      (skeletonLT (univ : Set X) (k : ℕ∞) : Set X) := fun k => Set.restrictPreimage _ π
  have hQ : IsQuotientMap fun z : Σ k : ℕ,
      {p // π p ∈ (skeletonLT (univ : Set X) (k : ℕ∞) : Set X)} =>
      sigmaSkeleton (univ : Set X) (Sigma.map id r z) :=
    (isQuotientMap_sigma_skeletonLT _).comp (IsOpenQuotientMap.isQuotientMap
      ⟨Function.surjective_id.sigma_map fun _ => h.surjective.restrictPreimage _,
        Continuous.sigma_map fun _ => h.continuous.restrictPreimage,
        isOpenMap_sigma_map.2 fun _ => h.isOpenMap.restrictPreimage _⟩)
  have hF : Continuous F := continuous_of_continuous_lift h hQ F
    (by rintro g ⟨p, _⟩ ⟨_, _⟩ rfl; exact heq g p)
    ⟨fun z => z.2.1, continuous_sigma fun _ => continuous_subtype_val⟩ (fun _ => rfl)
    (continuous_sigma fun k => (Js k).1.continuous.congr fun p => (hJ p.1 k p.2).symm)
  exact ⟨⟨fun p => F ⟨p, mem_univ _⟩, hF.comp (continuous_id.subtype_mk _)⟩,
    fun p => (Js (n p)).2.1 _, heq⟩

end Cells

end CobordismLurie.TopEq
