import Canon.Lemmas.CobordismLow.CW.DiscLift
import Canon.Lemmas.CobordismLow.CW.Finite
import Canon.Lemmas.CobordismLow.Equivariant.SimplexLift
import Canon.Lemmas.CWComplex.SemilocallySimplyConnected

/-!
# Deforming a punctured finite subcomplex onto a smaller one

When a cell of greatest dimension of a finite subcomplex loses its centre, the rest is pushed
radially onto the subcomplex without the cell.  A principal bundle follows: a section over the
closed cell says where the points over a moving point of the cell go, and the points over the
smaller subcomplex stay where they are.

## Main results

* `CobordismLow.IsClosedCells.erase`: the subcomplex without a cell of greatest dimension.
* `CobordismLow.exists_puncture_deformation`: the equivariant deformation of the total space.
-/

open Set Metric Topology Topology.RelCWComplex unitInterval

namespace CobordismLow

section Cells

variable {X : Type*} [TopologicalSpace X] {C : Set X} [CWComplex C]
  {S : Finset (Σ n, cell C n)}

/-- The cells that meet the frontier of a cell have smaller dimension. -/
theorem lt_of_mem_openCell_of_mem_cellFrontier {n m : ℕ} {i : cell C n} {j : cell C m} {x : X}
    (hi : x ∈ cellFrontier n i) (hj : x ∈ openCell m j) : m < n := by
  obtain ⟨F, hF⟩ := CWComplex.cellFrontier_subset_finite_openCell n i
  have := hF hi
  simp only [mem_iUnion] at this
  obtain ⟨l, hl, k, -, hk⟩ := this
  by_contra hm
  have hne : (⟨l, k⟩ : Σ n, cell C n) ≠ ⟨m, j⟩ := fun h => by
    have : l = m := congrArg Sigma.fst h
    omega
  exact (disjoint_openCell_of_ne hne).le_bot ⟨hk, hj⟩

/-- Without a cell of greatest dimension a closed set of cells stays closed. -/
theorem IsClosedCells.erase [DecidableEq (Σ n, cell C n)] (hS : IsClosedCells S)
    {e : Σ n, cell C n} (htop : ∀ f ∈ S, f.1 ≤ e.1) : IsClosedCells (S.erase e) := by
  intro f hf x hx
  have hfS := Finset.mem_of_mem_erase hf
  obtain ⟨g, hg, hxg⟩ := mem_cellUnion.1 (hS f hfS hx)
  refine mem_cellUnion.2 ⟨g, Finset.mem_erase.2 ⟨?_, hg⟩, hxg⟩
  rintro rfl
  exact absurd (lt_of_mem_openCell_of_mem_cellFrontier hx hxg) (not_lt.2 (htop f hfS))

/-- A finite subcomplex is the open cell together with the union of the other cells. -/
theorem cellUnion_eq_union_erase [DecidableEq (Σ n, cell C n)] {e : Σ n, cell C n} (he : e ∈ S) :
    cellUnion S = cellUnion (S.erase e) ∪ openCell e.1 e.2 := by
  conv_lhs => rw [← Finset.insert_erase he]
  ext x
  simp only [mem_union, mem_cellUnion, Finset.mem_insert]
  constructor
  · rintro ⟨f, rfl | hf, hx⟩
    exacts [Or.inr hx, Or.inl ⟨f, hf, hx⟩]
  · rintro (⟨f, hf, hx⟩ | hx)
    exacts [⟨f, Or.inr hf, hx⟩, ⟨e, Or.inl rfl, hx⟩]

/-- The open cell that is left out is disjoint from the union of the other cells. -/
theorem notMem_cellUnion_erase [DecidableEq (Σ n, cell C n)] {e : Σ n, cell C n} {x : X}
    (hx : x ∈ openCell e.1 e.2) : x ∉ cellUnion (S.erase e) := fun hx' =>
  Finset.notMem_erase e S (mem_of_mem_openCell_of_mem_cellUnion hx hx')

/-- Two points of the closed unit ball with the same image are equal, or both lie on the unit
sphere. -/
theorem eq_or_mem_sphere_of_map_eq {n : ℕ} {i : cell C n} {y y' : Fin n → ℝ}
    (hy : y ∈ closedBall (0 : Fin n → ℝ) 1) (hy' : y' ∈ closedBall (0 : Fin n → ℝ) 1)
    (h : map n i y = map n i y') :
    y = y' ∨ y ∈ sphere (0 : Fin n → ℝ) 1 ∧ y' ∈ sphere (0 : Fin n → ℝ) 1 := by
  rw [← ball_union_sphere] at hy hy'
  rcases hy with hy | hy <;> rcases hy' with hy' | hy'
  · refine Or.inl ((map n i).injOn ?_ ?_ h) <;> rwa [source_eq]
  · exact absurd (lt_of_mem_openCell_of_mem_cellFrontier (i := i) (j := i)
      ⟨y', hy', h.symm⟩ ⟨y, hy, rfl⟩) (lt_irrefl n)
  · exact absurd (lt_of_mem_openCell_of_mem_cellFrontier (i := i) (j := i)
      ⟨y, hy, h⟩ ⟨y', hy', rfl⟩) (lt_irrefl n)
  · exact Or.inr ⟨hy, hy'⟩

end Cells

section Push

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {y : V} {t : ℝ}

/-- A pushed point is not the centre. -/
theorem radialPush_ne_zero (h : y ≠ 0) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : radialPush t y ≠ 0 := by
  rw [← norm_pos_iff, norm_radialPush ⟨h₀, h₁⟩ h]
  rcases h₀.eq_or_lt with rfl | h₀
  · simpa using h
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h₁) (norm_nonneg _)) h₀

/-- A pushed point of the closed unit ball stays in it. -/
theorem radialPush_mem_closedBall (h : y ≠ 0) (hy : y ∈ closedBall (0 : V) 1) (h₀ : 0 ≤ t)
    (h₁ : t ≤ 1) : radialPush t y ∈ closedBall (0 : V) 1 := by
  rw [mem_closedBall_zero_iff] at hy ⊢
  rw [norm_radialPush ⟨h₀, h₁⟩ h]
  nlinarith

end Push

section PushCell

variable {X : Type*} [TopologicalSpace X] {C : Set X} [CWComplex C]
  [DecidableEq (Σ n, cell C n)] {S : Finset (Σ n, cell C n)} {n : ℕ} {i : cell C n}

/-- Only the unit sphere goes to the other cells. -/
theorem norm_eq_one_of_map_mem_cellUnion_erase {y : Fin n → ℝ}
    (hy : y ∈ closedBall (0 : Fin n → ℝ) 1)
    (h : map n i y ∈ cellUnion (S.erase ⟨n, i⟩)) : ‖y‖ = 1 := by
  rw [← ball_union_sphere] at hy
  rcases hy with hb | hb
  · exact absurd h (notMem_cellUnion_erase (e := ⟨n, i⟩) ⟨_, hb, rfl⟩)
  · exact mem_sphere_zero_iff_norm.1 hb

/-- The frontier of a cell of a subcomplex lies in the union of the other cells. -/
theorem cellFrontier_subset_cellUnion_erase (hS : IsClosedCells S)
    (he : (⟨n, i⟩ : Σ n, cell C n) ∈ S) :
    cellFrontier n i ⊆ cellUnion (S.erase ⟨n, i⟩) := fun x hx => by
  rcases cellUnion_eq_union_erase he ▸ hS ⟨n, i⟩ he hx with hxA | hxe
  · exact hxA
  · exact absurd (lt_of_mem_openCell_of_mem_cellFrontier hx hxe) (lt_irrefl n)

/-- A point pushed from the centre stays in the punctured subcomplex. -/
theorem map_radialPush_mem_punctured (hS : IsClosedCells S)
    (he : (⟨n, i⟩ : Σ n, cell C n) ∈ S) {y : Fin n → ℝ} (hy : y ∈ closedBall (0 : Fin n → ℝ) 1)
    (hy₀ : y ≠ 0) (t : I) :
    map n i (radialPush (t : ℝ) y) ∈ cellUnion S \ {map n i 0} := by
  have hmem := radialPush_mem_closedBall hy₀ hy t.2.1 t.2.2
  refine ⟨?_, fun hc => ?_⟩
  · rw [← ball_union_sphere] at hmem
    rcases hmem with hb | hb
    · exact cellUnion_eq_union_erase he ▸ Or.inr ⟨_, hb, rfl⟩
    · exact cellUnion_eq_union_erase he ▸
        Or.inl (cellFrontier_subset_cellUnion_erase hS he ⟨_, hb, rfl⟩)
  · rcases eq_or_mem_sphere_of_map_eq hmem (mem_closedBall_self zero_le_one) hc with h0 | h0
    · exact radialPush_ne_zero hy₀ t.2.1 t.2.2 h0
    · simpa using h0.2

end PushCell

/-- A map given on the lifts, in a compact space, of the points of a closed set and constant on
the lifts of each point glues with a map on another closed set which agrees with it. -/
theorem exists_continuous_of_lifts {X Y P : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] [TopologicalSpace P] {R : Set (X × Y)} (hR : IsClosed R) {A : Set X}
    (hA : IsClosed A) {F : R → P} (hF : Continuous F)
    (hwd : ∀ q q' : R, q.1.1 = q'.1.1 → F q = F q') {f : X → P} (hf : Continuous f)
    (hFf : ∀ q : R, q.1.1 ∈ A → F q = f q.1.1) (hcov : ∀ x, x ∈ A ∨ ∃ y, (x, y) ∈ R) :
    ∃ L : X → P, Continuous L ∧ (∀ q : R, L q.1.1 = F q) ∧ ∀ x ∈ A, L x = f x := by
  classical
  let B : Set X := Prod.fst '' R
  have hlift : ∀ x ∈ B, ∃ y, (x, y) ∈ R := by
    rintro x ⟨⟨x, y⟩, hy, rfl⟩
    exact ⟨y, hy⟩
  let L : X → P := fun x =>
    if hx : x ∈ B then F ⟨(x, (hlift x hx).choose), (hlift x hx).choose_spec⟩ else f x
  have hLF : ∀ q : R, L q.1.1 = F q := fun q => by
    have hmem : q.1.1 ∈ B := ⟨q.1, q.2, rfl⟩
    simp only [L, dif_pos hmem]
    exact hwd _ _ rfl
  have hLA : ∀ x ∈ A, L x = f x := fun x hx => by
    by_cases hx' : x ∈ B
    · simp only [L, dif_pos hx']
      exact hFf _ hx
    · exact dif_neg hx'
  refine ⟨L, continuousOn_univ.1 ?_, hLF, hLA⟩
  rw [show univ = A ∪ B from (eq_univ_of_forall fun x => (hcov x).imp_right
    fun ⟨y, hy⟩ => ⟨(x, y), hy, rfl⟩).symm]
  refine ContinuousOn.union_of_isClosed (hf.continuousOn.congr hLA) ?_ hA
    (isClosedMap_fst_of_compactSpace R hR)
  let Φ : R → B := fun q => ⟨q.1.1, q.1, q.2, rfl⟩
  have hΦc : Continuous Φ := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hΦs : Function.Surjective Φ := fun x =>
    ⟨⟨(x.1, (hlift x.1 x.2).choose), (hlift x.1 x.2).choose_spec⟩, rfl⟩
  have hΦclosed : IsClosedMap Φ := fun T hT => by
    have := isClosedMap_fst_of_compactSpace (X := X) (Y := Y) _
      (hR.isClosedEmbedding_subtypeVal.isClosedMap T hT)
    have heq : Φ '' T = Subtype.val ⁻¹' (Prod.fst '' (Subtype.val '' T)) := by
      rw [image_image]
      ext q
      exact ⟨fun ⟨x, hx, hxq⟩ => ⟨x, hx, congrArg Subtype.val hxq⟩,
        fun ⟨x, hx, hxq⟩ => ⟨x, hx, Subtype.ext hxq⟩⟩
    rw [heq]
    exact this.preimage continuous_subtype_val
  refine continuousOn_iff_continuous_domRestrict.2
    ((hΦclosed.isQuotientMap hΦc hΦs).continuous_iff.2 ?_)
  exact hF.congr fun q => (hLF q).symm

variable {G P X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace P] [TopologicalSpace X] [T2Space X] [MulAction G P] {π : P → X}
  {C : Set X} [CWComplex C]

/-- **The puncture deformation.** Let `e` be a cell of greatest dimension in a finite subcomplex
and `V` the subcomplex without the centre of `e`.  The part of a principal bundle over `V` moves
equivariantly over `V` from the identity into the part over the subcomplex without `e`, and points
over that subcomplex stay over it. -/
theorem exists_puncture_deformation [DecidableEq (Σ n, cell C n)] (h : IsPrincipalBundle G π)
    {S : Finset (Σ n, cell C n)} (hS : IsClosedCells S) {e : Σ n, cell C n} (he : e ∈ S)
    (htop : ∀ f ∈ S, f.1 ≤ e.1) :
    ∃ L : I × {p : P // π p ∈ cellUnion S \ {map e.1 e.2 0}} → P, Continuous L ∧
      (∀ t (g : G) (p : P) (hp : π p ∈ cellUnion S \ {map e.1 e.2 0})
        (hgp : π (g • p) ∈ cellUnion S \ {map e.1 e.2 0}),
        L (t, ⟨g • p, hgp⟩) = g • L (t, ⟨p, hp⟩)) ∧
      (∀ q, π (L q) ∈ cellUnion S \ {map e.1 e.2 0}) ∧ (∀ p, L (0, p) = p.1) ∧
      (∀ p, π (L (1, p)) ∈ cellUnion (S.erase e)) ∧
      ∀ q, π q.2.1 ∈ cellUnion (S.erase e) → π (L q) ∈ cellUnion (S.erase e) := by
  obtain ⟨n, i⟩ := e
  set A : Set X := cellUnion (S.erase ⟨n, i⟩) with hA
  set W : Set X := cellUnion S \ {map n i 0} with hW
  let D : Set (Fin n → ℝ) := closedBall 0 1
  have : CompactSpace D := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have : ContinuousSMul G P := h.continuousSMul
  obtain ⟨s, hs, hsπ⟩ := exists_lift_closedBall h (continuousOn n i)
  have hcont : Continuous fun y : D => map n i y.1 :=
    (continuousOn n i).comp_continuous continuous_subtype_val fun y => y.2
  -- the translation from the section to a point over the same point of the closed cell
  let Z : Set (P × P) := {z | π z.1 = π z.2}
  obtain ⟨τ, hτ⟩ := exists_continuous_smul_eq h
    (⟨fun z : Z => z.1.1, continuous_fst.comp continuous_subtype_val⟩ : C(Z, P))
    ⟨fun z : Z => z.1.2, continuous_snd.comp continuous_subtype_val⟩ fun z => z.2
  -- the pairs of a point over the punctured subcomplex and a point of the ball over it
  let Q : Set ((I × {p : P // π p ∈ W}) × D) := {q | map n i q.2.1 = π q.1.2.1}
  have hQ0 : ∀ q : Q, q.1.2.1 ≠ 0 := fun q h0 => q.1.1.2.2.2 (by
    rw [← q.2, h0]
    rfl)
  let F : Q → P := fun q =>
    τ ⟨(s q.1.2, q.1.1.2.1), (hsπ q.1.2).trans q.2⟩ •
      s ⟨radialPush (q.1.1.1 : ℝ) q.1.2.1,
        radialPush_mem_closedBall (hQ0 q) q.1.2.2 q.1.1.1.2.1 q.1.1.1.2.2⟩
  have hF : Continuous F := by
    refine (τ.continuous.comp (Continuous.subtype_mk ?_ _)).smul
      (hs.comp (Continuous.subtype_mk ?_ _))
    · exact (hs.comp (continuous_snd.comp continuous_subtype_val)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp (continuous_fst.comp
          continuous_subtype_val)))
    · exact continuousOn_radialPush.comp_continuous (f := fun q : Q => ((q.1.1.1 : ℝ), q.1.2.1))
        (by fun_prop) hQ0
  have hFπ : ∀ q : Q, π (F q) = map n i (radialPush (q.1.1.1 : ℝ) q.1.2.1) := fun q =>
    (h.map_smul _ _).trans (hsπ _)
  have hFfix : ∀ q : Q, radialPush (q.1.1.1 : ℝ) q.1.2.1 = q.1.2.1 → F q = q.1.1.2.1 := by
    intro q hq
    have hy : (⟨radialPush (q.1.1.1 : ℝ) q.1.2.1, radialPush_mem_closedBall (hQ0 q) q.1.2.2
        q.1.1.1.2.1 q.1.1.1.2.2⟩ : D) = q.1.2 := Subtype.ext hq
    simp only [F, hy]
    exact hτ ⟨(s q.1.2, q.1.1.2.1), (hsπ q.1.2).trans q.2⟩
  have hFsphere : ∀ q : Q, ‖q.1.2.1‖ = 1 → F q = q.1.1.2.1 := fun q hq =>
    hFfix q (radialPush_of_norm_eq_one _ hq)
  have hwd : ∀ q q' : Q, q.1.1 = q'.1.1 → F q = F q' := by
    intro q q' hqq
    have hmap : map n i q.1.2.1 = map n i q'.1.2.1 := by rw [q.2, q'.2, hqq]
    rcases eq_or_mem_sphere_of_map_eq q.1.2.2 q'.1.2.2 hmap with h' | ⟨h₁, h₂⟩
    · exact congrArg F (Subtype.ext (Prod.ext hqq (Subtype.ext h')))
    · rw [hFsphere q (mem_sphere_zero_iff_norm.1 h₁), hFsphere q' (mem_sphere_zero_iff_norm.1 h₂),
        hqq]
  have hπc : Continuous fun q : I × {p : P // π p ∈ W} => π q.2.1 :=
    h.continuous.comp (continuous_subtype_val.comp continuous_snd)
  have hcov : ∀ q : I × {p : P // π p ∈ W}, π q.2.1 ∈ A ∨ ∃ y, (q, y) ∈ Q := fun q => by
    rcases cellUnion_eq_union_erase he ▸ q.2.2.1 with hq | hq
    · exact Or.inl hq
    · obtain ⟨y, hy, hyq⟩ := openCell_subset_closedCell _ _ hq
      exact Or.inr ⟨⟨y, hy⟩, hyq⟩
  -- the two closed parts: over the smaller subcomplex, and over the closed cell
  obtain ⟨L, hLc, hLF, hLA⟩ := exists_continuous_of_lifts (R := Q)
    (A := {q | π q.2.1 ∈ A})
    (isClosed_eq (hcont.comp continuous_snd) (hπc.comp continuous_fst))
    ((hS.erase htop).isCompact.isClosed.preimage hπc) hF hwd
    (f := fun q => q.2.1) (continuous_subtype_val.comp continuous_snd)
    (fun q hq => hFsphere q (norm_eq_one_of_map_mem_cellUnion_erase q.1.2.2
      ((congrArg (· ∈ A) q.2).mpr hq))) hcov
  refine ⟨L, hLc, fun t g p hp hgp => ?_, fun q => ?_, fun p => ?_, fun p => ?_, fun q hq => ?_⟩
  · rcases hcov (t, ⟨p, hp⟩) with hq | ⟨y, hy⟩
    · rw [hLA _ hq, hLA (t, ⟨g • p, hgp⟩) (show π (g • p) ∈ A by rwa [h.map_smul])]
    · have hy' : map n i y.1 = π (g • p) := by rw [h.map_smul]; exact hy
      rw [hLF ⟨((t, ⟨p, hp⟩), y), hy⟩, hLF ⟨((t, ⟨g • p, hgp⟩), y), hy'⟩]
      simp only [F]
      rw [← mul_smul]
      refine congrArg (· • _) (eq_of_smul_eq_smul h ((hτ _).trans ?_))
      rw [mul_smul]
      exact congrArg (g • ·) (hτ ⟨(s y, p), (hsπ y).trans hy⟩).symm
  · rcases hcov q with hq | ⟨y, hy⟩
    · rw [hLA q hq]
      exact q.2.2
    · rw [hLF ⟨(q, y), hy⟩, hFπ ⟨(q, y), hy⟩]
      exact map_radialPush_mem_punctured hS he y.2 (hQ0 ⟨(q, y), hy⟩) q.1
  · rcases hcov (0, p) with hq | ⟨y, hy⟩
    · exact hLA _ hq
    · rw [hLF ⟨((0, p), y), hy⟩]
      exact hFfix _ (radialPush_zero _)
  · rcases hcov (1, p) with hq | ⟨y, hy⟩
    · rw [hLA _ hq]
      exact hq
    · let r : Q := ⟨((1, p), y), hy⟩
      rw [hLF r, hFπ r]
      refine cellFrontier_subset_cellUnion_erase hS he ⟨_, mem_sphere_zero_iff_norm.2 ?_, rfl⟩
      rw [norm_radialPush (1 : I).2 (hQ0 r)]
      simp [r]
  · rw [hLA q hq]
    exact hq

end CobordismLow
