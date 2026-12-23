/-
Tests for the caltrop decompositions of 3-manifolds.
-/
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StateSum
import Canon.Lemmas.ComplementaryLemmas.ModularFunctor.DualCaltrops

noncomputable section

open Set Topology ModularFunctor.LabelSet TensorProduct StateSum
open scoped DirectSum

namespace StateSum

/-- A point with exactly three minimal coordinates lies on an edge (`modelStratum = 1`). -/
theorem modelStratum_edge : modelStratum ![1 / 6, 1 / 6, 1 / 6, 1 / 2] = 1 := by
  have h : (Finset.univ.filter fun i : Fin 4 => ∀ j, ![(1 : ℝ) / 6, 1 / 6, 1 / 6, 1 / 2] i ≤
      ![(1 : ℝ) / 6, 1 / 6, 1 / 6, 1 / 2] j) = {0, 1, 2} := by
    ext i; fin_cases i <;> simp [Fin.forall_fin_succ] <;> norm_num
  rw [modelStratum, h]; rfl

/-- A point with a unique minimal coordinate lies in an open chamber (`modelStratum = 3`). -/
theorem modelStratum_chamber : modelStratum ![0, 1 / 3, 1 / 3, 1 / 3] = 3 := by
  have h : (Finset.univ.filter fun i : Fin 4 => ∀ j, ![(0 : ℝ), 1 / 3, 1 / 3, 1 / 3] i ≤
      ![(0 : ℝ), 1 / 3, 1 / 3, 1 / 3] j) = {0} := by
    ext i; fin_cases i <;> simp [Fin.forall_fin_succ]
  rw [modelStratum, h]; rfl

/-- The removed chamber (`y₀` the unique minimum) is not in the boundary model. -/
theorem not_mem_halfModel : ![-1 / 2, 1 / 2, 1 / 2, 1 / 2] ∉ halfModel := by
  simp [halfModel, Fin.exists_fin_succ]
  norm_num

/-- An interior vertex can be charted: some chart target contains a neighbourhood of the
barycentre in the plane `∑ yᵢ = 1`. -/
theorem eventually_mem_chartModel_bary : ∃ S ∈ chartModel,
    ∀ᶠ y in 𝓝[{y : Fin 4 → ℝ | ∑ i, y i = 1}] (fun _ => (1 : ℝ) / 4), y ∈ S :=
  ⟨modelPlane, Or.inl rfl, self_mem_nhdsWithin⟩

/-- The barycentre is a boundary point of `halfModel`: no plane-neighbourhood of it lies in the
boundary model (so `halfModel` alone cannot chart an interior vertex). -/
theorem not_eventually_mem_halfModel_bary :
    ¬ ∀ᶠ y in 𝓝[{y : Fin 4 → ℝ | ∑ i, y i = 1}] (fun _ => (1 : ℝ) / 4), y ∈ halfModel := by
  intro h
  set d : Fin 4 → ℝ := ![-3, 1, 1, 1]
  have hcont : Continuous fun t : ℝ => (fun _ => (1 : ℝ) / 4) + t • d := by fun_prop
  have hlim : Filter.Tendsto (fun t : ℝ => (fun _ => (1 : ℝ) / 4) + t • d) (𝓝 0)
      (𝓝[{y : Fin 4 → ℝ | ∑ i, y i = 1}] (fun _ => (1 : ℝ) / 4)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa using hcont.tendsto 0, Filter.Eventually.of_forall
      fun t => ?_⟩
    show ∑ i, (((fun _ => (1 : ℝ) / 4) + t • d : Fin 4 → ℝ) i) = 1
    rw [Fin.sum_univ_four]; simp [d]; ring
  obtain ⟨t, ht, ht0⟩ := (((hlim.eventually h).filter_mono nhdsWithin_le_nhds).and
    self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
  obtain ⟨-, j, hj, hle⟩ := ht
  have : (0 : ℝ) < t := ht0
  fin_cases j
  · exact hj rfl
  all_goals simp [d] at hle; linarith

/-- Distinct caps are disjoint: the truncation leaves the four dual discs apart. -/
theorem caltropCap_disjoint : Pairwise fun i j => Disjoint (caltropCap i) (caltropCap j) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro y ⟨⟨hsum, hb⟩, hi⟩ ⟨-, hj⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i, j})
    (fun k _ _ => (hb k).1)
  rw [Finset.sum_pair hij, hsum, hi, hj] at h
  norm_num at h

/-- The edge through cap `0` crosses it at its centre `(2/3, 1/9, 1/9, 1/9)`. -/
theorem capCentre_mem : ![2 / 3, 1 / 9, 1 / 9, 1 / 9] ∈ caltropCap 0 ∧
    modelStratum ![2 / 3, 1 / 9, 1 / 9, 1 / 9] = 1 := by
  refine ⟨⟨⟨?_, ?_⟩, by simp⟩, ?_⟩
  · simp [Fin.sum_univ_succ]; norm_num
  · intro i; fin_cases i <;> simp <;> norm_num
  · have h : (Finset.univ.filter fun i : Fin 4 => ∀ j, ![(2 : ℝ) / 3, 1 / 9, 1 / 9, 1 / 9] i ≤
        ![(2 : ℝ) / 3, 1 / 9, 1 / 9, 1 / 9] j) = {1, 2, 3} := by
      ext i; fin_cases i <;> simp [Fin.forall_fin_succ] <;> norm_num
    rw [modelStratum, h]; rfl

/-- The centre of a cap is not on the four-punctured sphere. -/
theorem capCentre_not_mem_caltropSphere : ![2 / 3, 1 / 9, 1 / 9, 1 / 9] ∉ caltropSphere := by
  rintro ⟨-, i, hi⟩
  fin_cases i <;> simp at hi

/-- The rim of cap `0` is nonempty: it contains `(2/3, 1/3, 0, 0)`. -/
theorem capRim_nonempty : ![2 / 3, 1 / 3, 0, 0] ∈ capRim 0 := by
  have hc : ![(2 : ℝ) / 3, 1 / 3, 0, 0] ∈ caltrop := by
    refine ⟨?_, ?_⟩
    · simp [Fin.sum_univ_succ]; norm_num
    · intro i; fin_cases i <;> simp <;> norm_num
  exact ⟨⟨hc, by simp⟩, hc, 2, by simp⟩

/-- Tunnels are pairwise disjoint. -/
theorem tunnel_disjoint : Pairwise fun s t => Disjoint (tunnel s) (tunnel t) := by
  intro s t hst
  rw [Set.disjoint_left]
  rintro y ⟨⟨hsum, hb⟩, hs⟩ ⟨-, ht⟩
  have hsum' : y 0 + y 1 + y 2 + y 3 = 1 := by simpa [Fin.sum_univ_succ, add_assoc] using hsum
  have a0 := hs 0; have a1 := hs 1; have a2 := hs 2; have a3 := hs 3
  have c0 := ht 0; have c1 := ht 1; have c2 := ht 2; have c3 := ht 3
  have b0 := (hb 0).2; have b1 := (hb 1).2; have b2 := (hb 2).2; have b3 := (hb 3).2
  fin_cases s <;> fin_cases t <;> simp [tunnelEnds, abs_lt] at hst a0 a1 a2 a3 c0 c1 c2 c3 <;>
    linarith

/-- Cap `0` is punctured: its point `(2/3, 2/9, 1/18, 1/18)` lies in tunnel `m₁`, so not in the
tunneled caltrop. -/
theorem cap_punctured : ![2 / 3, 2 / 9, 1 / 18, 1 / 18] ∈ caltropCap 0 ∧
    ![2 / 3, 2 / 9, 1 / 18, 1 / 18] ∉ tunneledCaltrop := by
  have hc : ![(2 : ℝ) / 3, 2 / 9, 1 / 18, 1 / 18] ∈ caltrop := by
    refine ⟨?_, ?_⟩
    · simp [Fin.sum_univ_succ]; norm_num
    · intro i; fin_cases i <;> simp <;> norm_num
  refine ⟨⟨hc, by simp⟩, fun h => h.2 (mem_iUnion.2 ⟨0, hc, fun k hk₁ hk₂ => ?_⟩)⟩
  fin_cases k <;> simp [tunnelEnds] at hk₁ hk₂ ⊢

/-- The face sector spanned by the edges through caps `0` and `1` (`y₂ = y₃ ≤ y₀, y₁`) meets the
four-punctured sphere exactly in the arc `y₂ = y₃ = 0`, which runs from cap `0` to cap `1`: the
arc of the face's attaching circle on this caltrop. -/
theorem faceSector_inter_caltropSphere :
    {y ∈ caltrop | y 2 = y 3 ∧ y 2 ≤ y 0 ∧ y 2 ≤ y 1} ∩ caltropSphere =
      {y ∈ caltrop | y 2 = 0 ∧ y 3 = 0} ∧
    ![2 / 3, 1 / 3, 0, 0] ∈ caltropCap 0 ∩ {y ∈ caltrop | y 2 = 0 ∧ y 3 = 0} ∧
    ![1 / 3, 2 / 3, 0, 0] ∈ caltropCap 1 ∩ {y ∈ caltrop | y 2 = 0 ∧ y 3 = 0} := by
  have hc : ∀ a b : ℝ, 0 ≤ a → a ≤ 2 / 3 → 0 ≤ b → b ≤ 2 / 3 → a + b = 1 →
      ![a, b, 0, 0] ∈ caltrop := by
    intro a b ha ha' hb hb' hab
    refine ⟨?_, ?_⟩
    · simp [Fin.sum_univ_succ, hab]
    · intro i; fin_cases i <;> simp [ha, ha', hb, hb'] <;> norm_num
  refine ⟨?_, ⟨⟨hc _ _ (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num), by simp⟩,
    hc _ _ (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num), by simp⟩,
    ⟨hc _ _ (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num), by simp⟩,
    hc _ _ (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num), by simp⟩
  ext y
  constructor
  · rintro ⟨⟨hy, h23, h20, h21⟩, -, m, hm⟩
    have h2 : y 2 ≤ 0 := by
      fin_cases m <;> simp at hm <;> linarith
    have h2' := (hy.2 2).1
    exact ⟨hy, by linarith, by linarith⟩
  · rintro ⟨hy, h2, h3⟩
    exact ⟨⟨hy, by rw [h2, h3], by rw [h2]; exact (hy.2 0).1, by rw [h2]; exact (hy.2 1).1⟩,
      hy, 2, h2⟩

end StateSum

namespace Topology.CWComplex

/-- A nonempty subsingleton (a point) carries no generic cell decomposition: nonempty open
subsets of the model are infinite. -/
theorem not_isGeneric_of_subsingleton (X : Type*) [TopologicalSpace X] [CWComplex (univ : Set X)]
    [Nonempty X] [Subsingleton X] : ¬ IsGeneric X := by
  intro h
  obtain ⟨U, -, hpU, S, hS, W, hW, e, -⟩ := h (Classical.arbitrary X)
  obtain ⟨O, hO, hWO⟩ := isOpen_induced_iff.mp hW
  set d : Fin 4 → ℝ := fun i => if i = 0 then 1 else -1 / 3
  have hd : ∀ y ∈ S, ∀ t : ℝ, 0 < t → y + t • d ∈ S := by
    have hsum : ∀ y : Fin 4 → ℝ, ∑ i, y i = 1 → ∀ t : ℝ, ∑ i, (y + t • d) i = 1 := by
      intro y hy t
      have : ∑ i, (y + t • d) i = ∑ i, y i + t * ∑ i, d i := by
        simp [Finset.sum_add_distrib, Finset.mul_sum]
      rw [this, hy]; simp [d, Fin.sum_univ_succ]; norm_num
    rcases hS with rfl | rfl
    · exact fun y hy t _ => hsum y hy t
    · rintro y ⟨hy, j, hj, hjle⟩ t ht
      refine ⟨hsum y hy t, j, hj, ?_⟩
      have e0 : d 0 = 1 := if_pos rfl
      have ej : d j = -1 / 3 := if_neg hj
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0, ej]
      linarith
  set w := e ⟨_, hpU⟩
  have hw : (w.1.1 : Fin 4 → ℝ) ∈ O := by
    have h2 : (w : S) ∈ Subtype.val ⁻¹' O := by rw [hWO]; exact w.2
    exact h2
  have hcont : Continuous fun t : ℝ => w.1.1 + t • d := by fun_prop
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), w.1.1 + t • d ∈ O :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using hO.mem_nhds hw)
  obtain ⟨t, htO, ht⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists
    (f := 𝓝[>] (0 : ℝ))
  have hmem : w.1.1 + t • d ∈ S := hd _ w.1.2 t ht
  have hw' : (⟨w.1.1 + t • d, hmem⟩ : S) ∈ W := by
    have h3 : (⟨w.1.1 + t • d, hmem⟩ : S) ∈ Subtype.val ⁻¹' O := htO
    rwa [hWO] at h3
  have heq : e.symm w = e.symm ⟨_, hw'⟩ := Subtype.ext (Subsingleton.elim _ _)
  have h0 := congrArg (fun z : W => z.1.1 0) (e.symm.injective heq)
  simp [d] at h0
  exact (ne_of_gt (show (0 : ℝ) < t from ht)) h0

/-- **The cells dual to a triangulation are generic**, here those of the 3-sphere that are dual to
the boundary of a 4-simplex. -/
theorem isGeneric_dual : IsGeneric ComplementaryLemmas.DualCaltrops.S3 := fun p => by
  obtain ⟨k, hk⟩ := p.2.2.2
  refine ⟨{x | x.1 k < 1 / 5}, ?_, ?_, modelPlane, .inl rfl, univ, isOpen_univ,
    (ComplementaryLemmas.DualCaltrops.gnomonic k).trans (Homeomorph.Set.univ _).symm, fun x n =>
      ComplementaryLemmas.DualCaltrops.mem_iUnion_openCell_iff_gnomonic k x n⟩
  · exact isOpen_lt ((continuous_apply k).comp continuous_subtype_val) continuous_const
  · show p.1 k < 1 / 5
    rw [hk]; norm_num

/-- A point (a nonempty subsingleton) admits no caltrop decomposition: its only cell is a
`0`-cell, whose caltrop would need a `1`-cell through each cap. -/
theorem isEmpty_caltropDecomposition_of_subsingleton (X : Type*) [TopologicalSpace X]
    [CWComplex (univ : Set X)] [Nonempty X] [Subsingleton X] :
    IsEmpty (CaltropDecomposition X) := by
  refine ⟨fun C => ?_⟩
  have hpos : ∀ n, 0 < n → IsEmpty (RelCWComplex.cell (univ : Set X) n) := by
    intro n hn
    refine ⟨fun i => ?_⟩
    have hsrc : ∀ a : Fin n → ℝ, ‖a‖ < 1 → a ∈ (RelCWComplex.map n i).source := by
      intro a ha; rw [RelCWComplex.source_eq]; simpa using ha
    have hb : ‖(fun _ => (1 : ℝ) / 2 : Fin n → ℝ)‖ < 1 :=
      (pi_norm_lt_iff one_pos).2 fun _ => by norm_num
    have h := (RelCWComplex.map n i).injOn (hsrc 0 (by simp)) (hsrc _ hb)
      (Subsingleton.elim _ _)
    have h0 := congrFun h ⟨0, hn⟩
    norm_num at h0
  obtain ⟨x⟩ := ‹Nonempty X›
  have hx : x ∈ ⋃ (n : ℕ) (j : RelCWComplex.cell (univ : Set X) n),
      RelCWComplex.openCell n j := by
    rw [CWComplex.iUnion_openCell_eq_complex]; trivial
  obtain ⟨n, j, -⟩ := by simpa only [mem_iUnion] using hx
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (hpos 1 one_pos).false (C.ends (j, 0)).1
  · exact (hpos n hn).false j

/-- Every cell type of a CW structure on an empty space is empty: each open cell is nonempty. -/
theorem isEmpty_cell_of_isEmpty (X : Type*) [TopologicalSpace X] [CWComplex (univ : Set X)]
    [IsEmpty X] (n : ℕ) : IsEmpty (RelCWComplex.cell (univ : Set X) n) :=
  ⟨fun i => (RelCWComplex.openCell_nonempty (C := (univ : Set X)) n i).elim fun x _ =>
    isEmptyElim x⟩

/-- The caltrop decomposition of an empty space, without any caltrop. -/
def caltropDecompositionOfIsEmpty (X : Type*) [TopologicalSpace X] [CWComplex (univ : Set X)]
    [IsEmpty X] : CaltropDecomposition X :=
  haveI := isEmpty_cell_of_isEmpty X 0
  haveI := isEmpty_cell_of_isEmpty X 1
  { embed := fun v => isEmptyElim v
    ends := Equiv.equivOfIsEmpty _ _
    continuousOn_embed := fun v => isEmptyElim v
    injOn_embed := fun v => isEmptyElim v
    embed_eq_embed := fun v => isEmptyElim v
    embed_stratum := fun v => isEmptyElim v
    embed_vertex := fun v => isEmptyElim v
    embed_edge := fun v => isEmptyElim v
    glue := fun v => isEmptyElim v
    oneSkeleton_subset := fun n _ e => (isEmpty_cell_of_isEmpty X n).elim e
    frontier_neighborhood := (Set.eq_empty_of_forall_notMem fun x => isEmptyElim x).trans
      (Set.eq_empty_of_forall_notMem fun x => isEmptyElim x).symm }

/-- The caltrop decomposition of the empty type. -/
def caltropDecompositionEmpty : CaltropDecomposition Empty :=
  caltropDecompositionOfIsEmpty Empty

/-- Without a caltrop the neighbourhood is empty. -/
theorem neighborhood_caltropDecompositionEmpty : caltropDecompositionEmpty.neighborhood = ∅ :=
  Set.eq_empty_of_forall_notMem fun x => isEmptyElim x

namespace CaltropDecomposition

variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)]

/-- `M₁` contains the `1`-skeleton (vertices and open edges). -/
theorem openCell_subset_neighborhood (C : CaltropDecomposition X) {n : ℕ} (hn : n ≤ 1)
    (e : RelCWComplex.cell (univ : Set X) n) :
    RelCWComplex.openCell (C := univ) n e ⊆ C.neighborhood :=
  C.oneSkeleton_subset n hn e

/-- Caps of distinct `1`-cells have disjoint images: caltrops are glued only cap to cap along
one `1`-cell. -/
theorem disjoint_image_caltropCap (C : CaltropDecomposition X)
    {v w : RelCWComplex.cell (univ : Set X) 0} {i j : Fin 4}
    (h : (C.ends (v, i)).1 ≠ (C.ends (w, j)).1) :
    Disjoint (C.embed v '' caltropCap i) (C.embed w '' caltropCap j) := by
  rw [Set.disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', hyy'⟩
  have hdisj : ∀ {a b : Fin 4} {z : Fin 4 → ℝ}, z ∈ caltropCap a → z ∈ caltropCap b → a = b := by
    intro a b z ha hb
    by_contra hab
    obtain ⟨⟨hsum, hbd⟩, hza⟩ := ha
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {a, b})
      (fun k _ _ => (hbd k).1)
    rw [Finset.sum_pair hab, hsum, hza, hb.2] at hs
    norm_num at hs
  rcases C.embed_eq_embed w v y' hy'.1 y hy.1 hyy' with ⟨rfl, rfl⟩ | ⟨j', i', hj', hi', -, he⟩
  · exact h (by rw [hdisj hy hy'])
  · exact h (by rw [hdisj hy hi', hdisj hy' hj', he])

/-- Each cap is embedded: coinciding points lie on caps at two different ends, so no cap (or rim)
is folded onto itself. -/
theorem injOn_embed_caltropCap (C : CaltropDecomposition X)
    (v : RelCWComplex.cell (univ : Set X) 0) (i : Fin 4) : InjOn (C.embed v) (caltropCap i) := by
  have hc : ∀ {a : Fin 4} {z : Fin 4 → ℝ}, z ∈ caltropCap a → z ∈ caltropCap i → a = i :=
    fun ha hi => by_contra fun h => Set.disjoint_left.1 (caltropCap_disjoint h) ha hi
  intro y hy y' hy' hyy'
  rcases C.embed_eq_embed v v y hy.1 y' hy'.1 hyy' with ⟨-, h⟩ | ⟨a, b, ha, hb, hab, -⟩
  · exact h
  · exact absurd (by rw [hc ha hy, hc hb hy']) hab

/-- The decomposing curves lie in `∂M₁`. -/
theorem edgeCurve_subset_frontier_neighborhood (C : CaltropDecomposition X)
    (e : RelCWComplex.cell (univ : Set X) 1) : C.edgeCurve e ⊆ frontier C.neighborhood := by
  rw [neighborhood, C.frontier_neighborhood]
  exact (image_mono inter_subset_right).trans
    (subset_iUnion (fun v => C.embed v '' caltropSphere) _)

/-- The attaching circle of a face is its meet with `∂M₁`, not with `M₁`: at every `0`-cell `v`
the face point `x = embed v (1/3, 1/3, 1/6, 1/6)` lies in `M₁` but off the attaching circle. -/
theorem exists_mem_neighborhood_not_mem_attachingCircle (C : CaltropDecomposition X)
    (v : RelCWComplex.cell (univ : Set X) 0) :
    ∃ (f : RelCWComplex.cell (univ : Set X) 2) (x : X),
      x = C.embed v ![1 / 3, 1 / 3, 1 / 6, 1 / 6] ∧
      x ∈ RelCWComplex.openCell (C := univ) 2 f ∩ C.neighborhood ∧ x ∉ C.attachingCircle f := by
  have hy : (![1 / 3, 1 / 3, 1 / 6, 1 / 6] : Fin 4 → ℝ) ∈ caltrop := by
    refine ⟨?_, ?_⟩
    · simp [Fin.sum_univ_succ]; norm_num
    · intro i; fin_cases i <;> simp <;> norm_num
  have hs : modelStratum ![1 / 3, 1 / 3, 1 / 6, 1 / 6] = 2 := by
    have h : (Finset.univ.filter fun i : Fin 4 => ∀ j, ![(1 : ℝ) / 3, 1 / 3, 1 / 6, 1 / 6] i ≤
        ![(1 : ℝ) / 3, 1 / 3, 1 / 6, 1 / 6] j) = {2, 3} := by
      ext i; fin_cases i <;> simp [Fin.forall_fin_succ] <;> norm_num
    rw [modelStratum, h]; rfl
  obtain ⟨f, hf⟩ := mem_iUnion.1 ((C.embed_stratum v _ hy 2).2 hs)
  refine ⟨f, _, rfl, ⟨hf, mem_iUnion.2 ⟨v, _, hy, rfl⟩⟩, ?_⟩
  rintro ⟨-, hx⟩
  rw [neighborhood, C.frontier_neighborhood] at hx
  obtain ⟨w, y', hy', he⟩ := mem_iUnion.1 hx
  rcases C.embed_eq_embed v w _ hy y' hy'.1 he.symm with ⟨-, rfl⟩ | ⟨i, -, hi, -, -, -⟩
  · obtain ⟨-, k, hk⟩ := hy'; fin_cases k <;> norm_num at hk
  · have := hi.2; fin_cases i <;> norm_num at this

/-- The edge curves of distinct `1`-cells are disjoint. -/
theorem edgeCurve_disjoint (C : CaltropDecomposition X) :
    Pairwise fun e e' => Disjoint (C.edgeCurve e) (C.edgeCurve e') := by
  intro e e' hee'
  refine (C.disjoint_image_caltropCap ?_).mono (image_mono inter_subset_left)
    (image_mono inter_subset_left)
  simpa using hee'

/-- The decomposing curve of the edge leaving caltrop `v` through cap `i` is the rim of cap `i`:
the curve does not depend on the end it is read from. -/
theorem edgeCurve_eq (C : CaltropDecomposition X) (v : RelCWComplex.cell (univ : Set X) 0)
    (i : Fin 4) : C.edgeCurve (C.ends (v, i)).1 = C.embed v '' capRim i := by
  have h : (C.ends ((C.ends.symm ((C.ends (v, i)).1, 0)).1,
      (C.ends.symm ((C.ends (v, i)).1, 0)).2)).1 = (C.ends (v, i)).1 := by simp
  exact (C.glue _ _ v i h).2

/-- **Every caltrop is a compact piece of `X`.** -/
theorem isCompact_image_embed (C : CaltropDecomposition X)
    (v : RelCWComplex.cell (univ : Set X) 0) : IsCompact (C.embed v '' caltrop) := by
  have h : caltrop = {y | ∑ i, y i = 1} ∩ univ.pi fun _ => Icc 0 (2 / 3) := by
    ext y; simp only [caltrop, mem_ofPred_eq, mem_inter_iff, mem_univ_pi, mem_Icc]
  refine IsCompact.image_of_continuousOn ?_ (C.continuousOn_embed v)
  rw [h]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_left
    (isClosed_eq (by fun_prop) continuous_const)

/-- Every vertex is `4`-valent: `4 c₀ = 2 c₁`, the caps pairing off along the `1`-cells. -/
theorem card_ends (C : CaltropDecomposition X) :
    Nat.card (RelCWComplex.cell (univ : Set X) 0) * 4 =
      Nat.card (RelCWComplex.cell (univ : Set X) 1) * 2 := by
  simpa [Nat.card_prod] using Nat.card_congr C.ends

end CaltropDecomposition

end Topology.CWComplex

namespace ModularFunctor

variable {L : Type} [ModularFunctor.LabelSet L] [Finite L]

omit [Finite L] in
/-- The two sides of the attaching circle of `f` are labeled `l f` and `l̂ f`. -/
theorem faceLabel_sides {Y : ExtendedSurface} {F : Type} (κ : Y.boundaryIndex ≃ F × Fin 2)
    (l : F → L) (f : F) : (faceLabel κ l).label (κ.symm (f, 0)) = l f ∧
      (faceLabel κ l).label (κ.symm (f, 1)) = dual (l f) := by
  simp [faceLabel]

open scoped Classical in
/-- `p_f` is the identity on the summand `1_f`: `α = x` for `Z(M₁) = x` there. -/
theorem faceComponent_lof_one (V : ModularFunctor L) {Y : ExtendedSurface} {F : Type}
    (κ : Y.boundaryIndex ≃ F × Fin 2) (x : V.space (faceLabel κ fun _ => one)) :
    V.faceComponent κ (DirectSum.lof ℂ _ (fun l => V.space (faceLabel κ l)) _ x) = x :=
  DirectSum.component.lof_self (M := fun l : F → L => (V.space (faceLabel κ l) : Type)) ℂ
    (fun _ => one) x

open scoped Classical in
/-- `p_f` kills every summand `l_f ≠ 1_f`. -/
theorem faceComponent_lof_ne (V : ModularFunctor L) {Y : ExtendedSurface} {F : Type}
    (κ : Y.boundaryIndex ≃ F × Fin 2) (l : F → L) (hl : l ≠ fun _ => one)
    (x : V.space (faceLabel κ l)) :
    V.faceComponent κ (DirectSum.lof ℂ _ (fun l => V.space (faceLabel κ l)) l x) = 0 := by
  simp [faceComponent, DirectSum.component.of, hl]

omit [Finite L] in
/-- Cap `1` of the tunneled caltrop is labeled `n̂₁ m₁ m₂ m₃`, as in the source. -/
theorem capLabel_zero (m : Fin 6 → L) (n : Fin 4 → L) :
    capLabel m n 0 = ![dual (n 0), m 0, m 1, m 2] := by
  ext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [capLabel]
  · simp only [capLabel, Fin.cons_succ, Matrix.cons_val_succ]
    fin_cases k <;> simp [capTunnels, tunnelEnds]

omit [Finite L] in
/-- Cap `2` of the tunneled caltrop is labeled `n̂₂ m̂₁ m₅ m₆`, as in the source. -/
theorem capLabel_one (m : Fin 6 → L) (n : Fin 4 → L) :
    capLabel m n 1 = ![dual (n 1), dual (m 0), m 4, m 5] := by
  ext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [capLabel]
  · simp only [capLabel, Fin.cons_succ, Matrix.cons_val_succ]
    fin_cases k <;> simp [capTunnels, tunnelEnds]

omit [Finite L] in
/-- Cap `4` of the tunneled caltrop is labeled `n̂₄ m̂₄ m̂₅ m̂₃`, as in the source. -/
theorem capLabel_three (m : Fin 6 → L) (n : Fin 4 → L) :
    capLabel m n 3 = ![dual (n 3), dual (m 3), dual (m 4), dual (m 2)] := by
  ext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [capLabel]
  · simp only [capLabel, Fin.cons_succ, Matrix.cons_val_succ]
    fin_cases k <;> simp [capTunnels, tunnelEnds]

omit [Finite L] in
/-- Cap `3` of the tunneled caltrop is labeled `n̂₃ m₄ m̂₂ m̂₆`, as in the source. -/
theorem capLabel_two (m : Fin 6 → L) (n : Fin 4 → L) :
    capLabel m n 2 = ![dual (n 2), m 3, dual (m 1), dual (m 5)] := by
  ext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [capLabel]
  · simp only [capLabel, Fin.cons_succ, Matrix.cons_val_succ]
    fin_cases k <;> simp [capTunnels, tunnelEnds]

end ModularFunctor

namespace StateSum

open ComplementaryLemmas.DualCaltrops

/-- **The caltrop decomposition of the 3-sphere**, the boundary of the 4-simplex, whose cells are
dual to those of the simplex.  The five tetrahedra with truncated corners are the caltrops.  They
meet in pairs, along ten discs. -/
def dualCaltrops : Topology.CWComplex.CaltropDecomposition S3 where
  embed := embed
  ends := ends
  continuousOn_embed := continuousOn_embed
  injOn_embed v := (injOn_embed v).mono sdiff_subset
  embed_eq_embed v w y hy y' hy' h := (eq_or_corner_of_embed_eq hy hy' h).imp_right
    fun ⟨i, j, hi, hj, h⟩ => ⟨i, j, ⟨hy, hi⟩, ⟨hy', hj⟩, h⟩
  embed_stratum v y hy n := embed_mem_iUnion_openCell v hy n
  embed_vertex := embed_quarter_mem_openCell
  embed_edge v i y hy hs := embed_mem_openCell_ends v i hy.1 hy.2 hs
  glue v i w j h := by
    have hc (v i) : embed v '' caltropCap i = _ := image_corner v i
    have hr (v i) : embed v '' capRim i = _ :=
      (congrArg _ (sep_and (s := caltrop)).symm).trans (image_rim v i)
    rw [hc, hc, hr, hr, h]
    exact ⟨rfl, rfl⟩
  oneSkeleton_subset n hn e := openCell_subset_iUnion_embed hn e
  frontier_neighborhood := frontier_iUnion_embed

/-- The 3-sphere has a caltrop decomposition. -/
theorem nonempty_caltropDecomposition_dual :
    Nonempty (Topology.CWComplex.CaltropDecomposition S3) :=
  ⟨dualCaltrops⟩

end StateSum

namespace StateSum

/-- The model of an inner point contains the barycentre of the tetrahedron, but not the origin. -/
theorem quarter_mem_modelPlane :
    (fun _ => (1 : ℝ) / 4) ∈ modelPlane ∧ (0 : Fin 4 → ℝ) ∉ modelPlane := by
  constructor
  · norm_num [modelPlane]
  · norm_num [modelPlane]

/-- The model of a boundary point contains `(1/2, 1/6, 1/6, 1/6)`. -/
theorem mem_halfModel : ![1 / 2, 1 / 6, 1 / 6, 1 / 6] ∈ halfModel := by
  simp only [halfModel, mem_ofPred_eq]
  refine ⟨by simp [Fin.sum_univ_succ]; norm_num, 1, by simp, by simp; norm_num⟩

/-- The discs that three of the tunnels join. -/
theorem tunnelEnds_values :
    tunnelEnds 0 = (0, 1) ∧ tunnelEnds 3 = (2, 3) ∧ tunnelEnds 5 = (1, 2) :=
  ⟨rfl, rfl, rfl⟩

/-- The first tunnel contains `(2/3, 2/9, 1/18, 1/18)`, but not the centre of a disc. -/
theorem mem_tunnel : ![2 / 3, 2 / 9, 1 / 18, 1 / 18] ∈ tunnel 0 ∧
    ![2 / 3, 1 / 9, 1 / 9, 1 / 9] ∉ tunnel 0 := by
  have hc : ![(2 : ℝ) / 3, 2 / 9, 1 / 18, 1 / 18] ∈ caltrop := by
    refine ⟨?_, ?_⟩
    · simp [Fin.sum_univ_succ]; norm_num
    · intro i; fin_cases i <;> simp <;> norm_num
  refine ⟨⟨hc, fun k hk₁ hk₂ => ?_⟩, ?_⟩
  · fin_cases k <;> simp [tunnelEnds] at hk₁ hk₂ ⊢
  · rintro ⟨-, h⟩
    have h2 := h 2 (by simp [tunnelEnds]) (by simp [tunnelEnds])
    simp [abs_lt] at h2
    norm_num at h2

/-- The tunnels that end at two of the discs. -/
theorem capTunnels_values : capTunnels 1 = ![0, 4, 5] ∧ capTunnels 2 = ![3, 1, 5] :=
  ⟨rfl, rfl⟩

end StateSum

namespace StateSum

open ComplementaryLemmas.DualCaltrops

/-- The caltrops of the 3-sphere together are the points without a coordinate above `2/5`. -/
theorem neighborhood_dual : dualCaltrops.neighborhood = {x : S3 | mx x.1 ≤ 2 / 5} :=
  iUnion_embed

/-- The circle in which a face of the 3-sphere is attached: the points of the face with largest
coordinate `2/5`. -/
theorem attachingCircle_dual (f : cell 2) :
    dualCaltrops.attachingCircle f = {x : S3 | cellSet x.1 = f.1 ∧ mx x.1 = 2 / 5} := by
  rw [Topology.CWComplex.CaltropDecomposition.attachingCircle, neighborhood_dual, frontier_eq]
  exact congrArg (· ∩ _) (openCell_eq 2 f)

/-- The face dual to an edge of the 4-simplex is attached in a circle through
`(2/5, 2/5, 1/5, 0, 0)`, but not through the inner point `(3/10, 3/10, 1/5, 1/5, 0)`. -/
theorem mem_attachingCircle_dual (f : cell 2) (hf : f.1 = {2, 3, 4}) :
    (∀ x : S3, x.1 = ![2 / 5, 2 / 5, 1 / 5, 0, 0] → x ∈ dualCaltrops.attachingCircle f) ∧
      ∀ x : S3, x.1 = ![3 / 10, 3 / 10, 1 / 5, 1 / 5, 0] → x ∉ dualCaltrops.attachingCircle f := by
  rw [attachingCircle_dual]
  constructor
  · intro x hx
    have hp : mx x.1 = 2 / 5 :=
      le_antisymm (mx_le fun j => by rw [hx]; fin_cases j <;> norm_num)
        (by simpa [hx] using le_mx x.1 0)
    refine ⟨?_, hp⟩
    ext j
    rw [mem_cellSet, hp, hf, hx]
    fin_cases j <;> simp
    norm_num
  · rintro x hx ⟨-, h⟩
    have : mx x.1 ≤ 3 / 10 := mx_le fun j => by rw [hx]; fin_cases j <;> norm_num
    rw [h] at this
    norm_num at this

end StateSum

namespace ModularFunctor

variable {L : Type} [ModularFunctor.LabelSet L] [Finite L]

/-- If no space of the sphere with four holes is zero, then no space of coefficients is. -/
theorem tunneledCaltropCoeff_nontrivial (V : ModularFunctor L) (Q : StandardSurface 4)
    (m : Fin 6 → L) (n : Fin 4 → L) (hQ : ∀ l : Fin 4 → L, Nontrivial ((V.space (Q.labeled l)))) :
    Nontrivial (tunneledCaltropCoeff V Q m n) := by
  obtain ⟨x, hx⟩ := @exists_ne ((V.space (Q.labeled n))) (hQ n) 0
  have hv : ∀ c, ∃ v : (V.space (Q.labeled (capLabel m n c))), v ≠ 0 :=
    fun c => @exists_ne _ (hQ _) 0
  choose v hv using hv
  obtain ⟨φ₀, hφ₀⟩ := Module.Projective.exists_dual_ne_zero ℂ hx
  have hφ : ∀ c, ∃ φ : Module.Dual ℂ ((V.space (Q.labeled (capLabel m n c)))), φ (v c) ≠ 0 :=
    fun c => Module.Projective.exists_dual_ne_zero ℂ (hv c)
  choose φ hφ using hφ
  let ψ : Module.Dual ℂ (⨂[ℂ] c, ((V.space (Q.labeled (capLabel m n c))) : Type)) :=
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ (Fin 4) ℂ).compLinearMap φ)
  refine ⟨⟨x ⊗ₜ PiTensorProduct.tprod ℂ v, 0, fun h => ?_⟩⟩
  have h' := congrArg (TensorProduct.lid ℂ ℂ ∘ TensorProduct.map φ₀ ψ) h
  simp [ψ, PiTensorProduct.lift.tprod, hφ₀, hφ, Finset.prod_eq_zero_iff] at h'

end ModularFunctor

namespace StateSum

/-- Every rim is nonempty: cap `i` meets the four-punctured sphere. -/
theorem nonempty_capRim (i : Fin 4) : (capRim i).Nonempty := by
  fin_cases i
  · have hc : ![(2 : ℝ) / 3, 1 / 3, 0, 0] ∈ caltrop :=
      ⟨by norm_num [Fin.sum_univ_succ], fun k => by fin_cases k <;> norm_num⟩
    exact ⟨_, ⟨hc, by norm_num⟩, hc, 2, rfl⟩
  · have hc : ![(1 : ℝ) / 3, 2 / 3, 0, 0] ∈ caltrop :=
      ⟨by norm_num [Fin.sum_univ_succ], fun k => by fin_cases k <;> norm_num⟩
    exact ⟨_, ⟨hc, by norm_num⟩, hc, 2, rfl⟩
  · have hc : ![(1 : ℝ) / 3, 0, 2 / 3, 0] ∈ caltrop :=
      ⟨by norm_num [Fin.sum_univ_succ], fun k => by fin_cases k <;> norm_num⟩
    exact ⟨_, ⟨hc, by norm_num⟩, hc, 1, rfl⟩
  · have hc : ![(1 : ℝ) / 3, 0, 0, 2 / 3] ∈ caltrop :=
      ⟨by norm_num [Fin.sum_univ_succ], fun k => by fin_cases k <;> norm_num⟩
    exact ⟨_, ⟨hc, by norm_num⟩, hc, 1, rfl⟩

/-- No point of the four-punctured sphere lies on a vertex or an edge of the model: there
`modelStratum ≥ 2`. -/
theorem two_le_modelStratum_of_mem_caltropSphere {y : Fin 4 → ℝ} (hy : y ∈ caltropSphere) :
    2 ≤ modelStratum y := by
  obtain ⟨⟨hsum, hb⟩, k, hk⟩ := hy
  set S := Finset.univ.filter fun i => ∀ j, y i ≤ y j with hSdef
  have hS : ∀ i ∈ S, y i = 0 := fun i hi =>
    le_antisymm (((Finset.mem_filter.1 hi).2 k).trans hk.le) (hb i).1
  have hsplit := Finset.sum_add_sum_compl S y
  rw [Finset.sum_eq_zero hS, zero_add, hsum] at hsplit
  have hle : ∑ i ∈ Sᶜ, y i ≤ Sᶜ.card • (2 / 3 : ℝ) :=
    Finset.sum_le_card_nsmul _ _ _ fun i _ => (hb i).2
  rw [nsmul_eq_mul, hsplit] at hle
  have hcS : S.card ≤ 4 := S.card_le_univ.trans_eq (Fintype.card_fin 4)
  have hc : 2 ≤ Sᶜ.card := by
    by_contra h
    have h1 : (Sᶜ.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : Sᶜ.card ≤ 1)
    linarith
  rw [Finset.card_compl] at hc
  simp only [Fintype.card_fin] at hc
  unfold modelStratum
  rw [← hSdef]
  omega

end StateSum

namespace Topology.CWComplex.CaltropDecomposition

variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)]

/-- `M₁` is a neighbourhood of the `1`-skeleton: every vertex and open edge lies in the interior
of `M₁`, off `∂M₁`. -/
theorem openCell_subset_interior_neighborhood (C : CaltropDecomposition X) {n : ℕ} (hn : n ≤ 1)
    (e : RelCWComplex.cell (univ : Set X) n) :
    RelCWComplex.openCell (C := univ) n e ⊆ interior C.neighborhood := by
  intro x hx
  rw [← self_sdiff_frontier]
  refine ⟨C.oneSkeleton_subset n hn e hx, fun hf => ?_⟩
  rw [neighborhood, C.frontier_neighborhood] at hf
  obtain ⟨w, y, hy, rfl⟩ := mem_iUnion.1 hf
  have hs : modelStratum y = n := (C.embed_stratum w y hy.1 n).1 (mem_iUnion.2 ⟨e, hx⟩)
  have := StateSum.two_le_modelStratum_of_mem_caltropSphere hy
  omega

/-- `M₁` is a neighbourhood of the closed `1`-skeleton: every closed vertex and edge lies in the
interior of `M₁`. -/
theorem closedCell_subset_interior_neighborhood (C : CaltropDecomposition X) {n : ℕ}
    (hn : n ≤ 1) (e : RelCWComplex.cell (univ : Set X) n) :
    RelCWComplex.closedCell (C := univ) n e ⊆ interior C.neighborhood := by
  have h0 : ∀ j : RelCWComplex.cell (univ : Set X) 0,
      RelCWComplex.closedCell (C := univ) 0 j ⊆ interior C.neighborhood := fun j => by
    rw [RelCWComplex.closedCell_zero_eq_singleton, ← RelCWComplex.openCell_zero_eq_singleton]
    exact C.openCell_subset_interior_neighborhood (Nat.zero_le 1) j
  intro x hx
  rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell] at hx
  rcases hx with hx | hx
  · obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_closedCell (C := univ) n e
    have h1 := hI hx
    simp only [mem_iUnion] at h1
    obtain ⟨m, hm, j, -, hj⟩ := h1
    obtain rfl : m = 0 := by omega
    exact h0 j hj
  · exact C.openCell_subset_interior_neighborhood hn e hx

/-- The attaching circle of `f` is also the meet of the closed face with `∂M₁`: the edges and
vertices bounding `f` lie in the interior of `M₁`. -/
theorem closedCell_inter_frontier_neighborhood (C : CaltropDecomposition X)
    (f : RelCWComplex.cell (univ : Set X) 2) :
    RelCWComplex.closedCell (C := univ) 2 f ∩ frontier C.neighborhood = C.attachingCircle f := by
  refine Subset.antisymm ?_
    (inter_subset_inter_left _ (RelCWComplex.openCell_subset_closedCell (C := univ) 2 f))
  rintro x ⟨hx, hf⟩
  rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell] at hx
  rcases hx with hx | hx
  · exfalso
    obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_closedCell (C := univ) 2 f
    have h1 := hI hx
    simp only [mem_iUnion] at h1
    obtain ⟨m, hm, j, -, hj⟩ := h1
    exact disjoint_left.1 disjoint_interior_frontier
      (C.closedCell_subset_interior_neighborhood (by omega) j hj) hf
  · exact ⟨hx, hf⟩

/-- The traces on `∂M₁` of two distinct closed faces are disjoint, though the closed faces may
share edges: the attaching circles are pairwise disjoint in `∂M₁`. -/
theorem pairwise_disjoint_closedCell_inter_frontier (C : CaltropDecomposition X) :
    Pairwise fun f g : RelCWComplex.cell (univ : Set X) 2 =>
      Disjoint (RelCWComplex.closedCell (C := univ) 2 f ∩ frontier C.neighborhood)
        (RelCWComplex.closedCell (C := univ) 2 g ∩ frontier C.neighborhood) := by
  intro f g hfg
  rw [C.closedCell_inter_frontier_neighborhood, C.closedCell_inter_frontier_neighborhood]
  exact (RelCWComplex.disjoint_openCell_of_ne (C := univ)
    fun h => hfg (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).mono inter_subset_left inter_subset_left

/-- The decomposing curves correspond bijectively to the `1`-cells: `e ↦ edgeCurve e` is
injective (the curves are nonempty and pairwise disjoint). -/
theorem injective_edgeCurve (C : CaltropDecomposition X) : Function.Injective C.edgeCurve := by
  intro e e' h
  by_contra hne
  have hd : Disjoint (C.edgeCurve e) (C.edgeCurve e') := C.edgeCurve_disjoint hne
  rw [h, disjoint_self] at hd
  obtain ⟨y, hy⟩ := StateSum.nonempty_capRim (C.ends.symm (e', 0)).2
  have hm : C.embed (C.ends.symm (e', 0)).1 y ∈ C.edgeCurve e' := mem_image_of_mem _ hy
  rw [hd] at hm
  exact hm

end Topology.CWComplex.CaltropDecomposition

end
