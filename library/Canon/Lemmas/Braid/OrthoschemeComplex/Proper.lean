/-
The orthoscheme complex of the braid group is a proper metric space with a geometric action.
-/
import Canon.Braid.OrthoschemeComplex
import Canon.Geometry.Metric.CATZero
import Canon.Lemmas.Braid.OrthoschemeComplex.Action
import Canon.Lemmas.Geometry.OrthoschemeComplex.Proper
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# The geometric action on the orthoscheme complex of the braid group

The ranks are injective on every simplex, a simplex has at most `n` vertices and the simple
elements are finite in number. So the complex of the braid group is a complete metric space with
compact closed balls, and the braid group acts on it by isometries, properly and cocompactly.

## Main results

* `Braid.OrthoschemeComplex.completeSpace`, `Braid.OrthoschemeComplex.isCompact_closedEBall`.
* `Braid.OrthoschemeComplex.eq_of_edist_eq_zero`, `Braid.OrthoschemeComplex.edist_lt_top`.
* `Braid.OrthoschemeComplex.isGeometricAction`.
* `Braid.OrthoschemeComplex.properlyDiscontinuousSMul`.
-/

open scoped ENNReal

namespace Braid.OrthoschemeComplex

open Geometry.OrthoschemeComplex

variable {n : ℕ}

/-- The height of a product is the sum of the heights. -/
theorem dualRank_mul (g h : BraidGroup n) : dualRank (g * h) = dualRank g + dualRank h :=
  BraidGroup.toAdd_exponentSum_mul g h

/-- The height does not decrease along the prefix order. -/
theorem dualRank_le_of_dualPrefixLE {g h : BraidGroup n} (hle : dualPrefixLE g h) :
    dualRank g ≤ dualRank h := by
  have := DualGarside.toAdd_exponentSum_nonneg hle
  rw [BraidGroup.toAdd_exponentSum_mul, BraidGroup.toAdd_exponentSum_inv] at this
  unfold dualRank
  omega

/-- Comparable braids of one height are equal. -/
theorem eq_of_dualPrefixLE_of_dualRank_eq {g h : BraidGroup n} (hle : dualPrefixLE g h)
    (he : dualRank g = dualRank h) : g = h := by
  refine inv_mul_eq_one.1 (DualGarside.eq_one_of_exponentSum_eq_zero hle ?_)
  rw [BraidGroup.toAdd_exponentSum_mul, BraidGroup.toAdd_exponentSum_inv]
  unfold dualRank at he
  omega

/-- The height is injective on each simplex. -/
theorem injOn_dualRank {t : Finset (BraidGroup n)} (ht : t ∈ (dualComplex n).faces) :
    Set.InjOn dualRank (t : Set (BraidGroup n)) := fun x hx y hy he =>
  (ht.1 x hx y hy).elim (fun h => eq_of_dualPrefixLE_of_dualRank_eq h he)
    fun h => (eq_of_dualPrefixLE_of_dualRank_eq h he.symm).symm

/-- A simplex has at most `n` vertices. -/
theorem card_le {t : Finset (BraidGroup n)} (ht : t ∈ (dualComplex n).faces) :
    t.card ≤ n - 1 + 1 := by
  classical
  obtain ⟨-, a, -, b, -, hbet, hab⟩ := id ht
  have hmem : ∀ x ∈ t, dualRank x ∈ Finset.Icc (dualRank a) (dualRank a + (n - 1 : ℕ)) :=
    fun x hx => by
      have h1 := dualRank_le_of_dualPrefixLE (hbet x hx).1
      have h2 := dualRank_le_of_dualPrefixLE (hbet x hx).2
      have h3 := DualGarside.toAdd_exponentSum_nonneg hab.2
      simp only [BraidGroup.toAdd_exponentSum_mul, BraidGroup.toAdd_exponentSum_inv,
        DualGarside.toAdd_exponentSum_dualGarside] at h3
      rw [Finset.mem_Icc]
      unfold dualRank at h1 h2 ⊢
      omega
  refine (Finset.card_le_card_of_injOn dualRank hmem (injOn_dualRank ht)).trans ?_
  rw [Int.card_Icc]
  omega

/-- Two vertices of a simplex differ by a simple element, in one order or the other. -/
theorem mem_simples_or_mem_simples {t : Finset (BraidGroup n)} (ht : t ∈ (dualComplex n).faces)
    {v w : BraidGroup n} (hv : v ∈ t) (hw : w ∈ t) :
    v⁻¹ * w ∈ Garside.simples (bandGenerators n) (dualGarside n) ∨
      w⁻¹ * v ∈ Garside.simples (bandGenerators n) (dualGarside n) := by
  obtain ⟨htot, a, -, b, -, hbet, hab⟩ := ht
  rcases htot v hv w hw with h | h
  · exact Or.inl (mem_simples_of_between hab (hbet v hv).1 h (hbet w hw).2)
  · exact Or.inr (mem_simples_of_between hab (hbet w hw).1 h (hbet v hv).2)

/-- Every vertex has finitely many neighbours. -/
theorem finite_neighbours (v : BraidGroup n) :
    {w | ∃ t ∈ (dualComplex n).faces, v ∈ t ∧ w ∈ t}.Finite := by
  refine (((DualGarside.finite_simples n).image (v * ·)).union
    ((DualGarside.finite_simples n).image fun s => v * s⁻¹)).subset ?_
  rintro w ⟨t, ht, hv, hw⟩
  rcases mem_simples_or_mem_simples ht hv hw with h | h
  · exact Or.inl ⟨_, h, mul_inv_cancel_left v w⟩
  · exact Or.inr ⟨_, h, by group⟩

/-- Points at distance `0` are equal. -/
theorem eq_of_edist_eq_zero {p q : OrthoschemeComplex n} (h : edist p q = 0) : p = q :=
  Geometry.OrthoschemeComplex.eq_of_edist_eq_zero (fun _ => injOn_dualRank) h

/-- A ball of finite radius meets only finitely many vertices. -/
theorem exists_finite_support_subset (p : OrthoschemeComplex n) (R : ℝ) :
    ∃ A : Finset (BraidGroup n), ∀ q, edist p q ≤ ENNReal.ofReal R → q.weight.support ⊆ A :=
  Geometry.OrthoschemeComplex.exists_finite_support_subset (fun _ => injOn_dualRank)
    (fun _ => card_le) finite_neighbours p

/-- A closed ball of finite radius is compact. -/
theorem isCompact_closedEBall (p : OrthoschemeComplex n) (R : ℝ) :
    IsCompact (Metric.closedEBall p (ENNReal.ofReal R)) :=
  Geometry.OrthoschemeComplex.isCompact_closedEBall (fun _ => injOn_dualRank) (fun _ => card_le)
    finite_neighbours p R

/-- The complex is complete. -/
theorem completeSpace : CompleteSpace (OrthoschemeComplex n) :=
  Geometry.OrthoschemeComplex.completeSpace (fun _ => injOn_dualRank) (fun _ => card_le)
    finite_neighbours

/-- Two points at distance less than `a + b` have a point at most `a` from the first and at most
`b` from the second. -/
theorem exists_edist_le_edist_le {p q : OrthoschemeComplex n} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : edist p q < ENNReal.ofReal (a + b)) :
    ∃ m, edist p m ≤ ENNReal.ofReal a ∧ edist m q ≤ ENNReal.ofReal b :=
  Geometry.OrthoschemeComplex.exists_edist_le_edist_le ha hb h

/-- The vertices of a translate are the translates of the vertices. -/
theorem support_smul (g : BraidGroup n) (p : OrthoschemeComplex n) :
    (g • p).weight.support = p.weight.support.map ⟨(g * ·), mul_right_injective g⟩ :=
  Finsupp.support_embDomain _ _

/-- Left multiplication does not increase the distance. -/
theorem edist_smul_le (g : BraidGroup n) (p q : OrthoschemeComplex n) :
    edist (g • p) (g • q) ≤ edist p q := by
  classical
  have hcoord : ∀ (r : OrthoschemeComplex n) i, coord (g • r) i = coord r (i - dualRank g) :=
    fun r i => by
    show (Finsupp.embDomain _ _).sum _ = _
    rw [Finsupp.sum_embDomain]
    refine Finsupp.sum_congr fun x _ => if_congr ?_ rfl rfl
    simp only [Function.Embedding.coeFn_mk, dualRank_mul]
    omega
  have hstep : ∀ p q : OrthoschemeComplex n,
      edist (g • p) (g • q) ≤ stepLength p q := fun p q => by
    unfold Geometry.OrthoschemeComplex.stepLength
    split_ifs with h
    · obtain ⟨t, ht, hp, hq⟩ := h
      have hsub : ∀ r : OrthoschemeComplex n, r.weight.support ⊆ t →
          (g • r).weight.support ⊆ t.image (g * ·) := fun r hr => by
        rw [support_smul, Finset.map_eq_image]
        exact Finset.image_subset_image hr
      refine (edist_le_coordDist (dualComplex_smul_mem g ht) (hsub p hp) (hsub q hq)).trans
        (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      simp only [coordDist, hcoord]
      congr 1
      exact finsum_comp_equiv (Equiv.subRight (dualRank g))
        (f := fun i => (coord p i - coord q i) ^ 2)
    · exact le_top
  show _ ≤ ⨅ l, brokenLength p l q
  refine le_iInf fun (l : List (OrthoschemeComplex n)) => ?_
  induction l generalizing p with
  | nil => exact hstep p q
  | cons r l ih =>
    exact (edist_triangle _ (g • r) _).trans (add_le_add (hstep p r) (ih r))

/-- The braid group acts by isometries. -/
theorem isometry_smul (g : BraidGroup n) : Isometry fun p : OrthoschemeComplex n => g • p :=
  fun p q => le_antisymm (edist_smul_le g p q) <| by
    simpa using edist_smul_le g⁻¹ (g • p) (g • q)

/-- Any two points are at finite distance. -/
theorem edist_lt_top (p q : OrthoschemeComplex n) : edist p q < ⊤ := by
  let o : BraidGroup n → OrthoschemeComplex n :=
    Geometry.OrthoschemeComplex.vertex (dualComplex n) dualRank
  have ho : ∀ g h, g • o h = o (g * h) := fun g h =>
    Geometry.OrthoschemeComplex.Point.ext (Finsupp.embDomain_single _ _ _)
  have hband : ∀ {t s : Fin n}, s < t → edist (o 1) (o (band t s)) < ⊤ := fun {t s} h => by
    classical
    refine (edist_le_coordDist (t := {1, band t s}) ?_ (by simp [o]) (by simp [o])).trans_lt
      ENNReal.ofReal_lt_top
    have hs : (1 : BraidGroup n)⁻¹ * band t s ∈
        Garside.simples (bandGenerators n) (dualGarside n) := by simpa using dual_band_mem_simples h
    refine ⟨fun x hx y hy => ?_, 1, by simp, band t s, by simp, fun x hx => ?_, hs⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [Or.inl (dualPrefixLE_refl _), Or.inl hs.1, Or.inr hs.1, Or.inl (dualPrefixLE_refl _)]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      exacts [⟨dualPrefixLE_refl _, hs.1⟩, ⟨hs.1, dualPrefixLE_refl _⟩]
  have hgen : ∀ g, edist (o 1) (o g) < ⊤ := fun g => by
    have hg : g ∈ Subgroup.closure (bandGenerators n) :=
      DualGarside.closure_bandGenerators_eq_top n ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨t, s, hst, rfl⟩ := hx
      exact hband hst
    | one => simp
    | mul x y _ _ hx hy =>
      have he := (isometry_smul x).edist_eq (o 1) (o y)
      simp only [ho, mul_one] at he
      exact (edist_triangle _ (o x) _).trans_lt (ENNReal.add_lt_top.2 ⟨hx, he.trans_lt hy⟩)
    | inv x _ hx =>
      have he := (isometry_smul x⁻¹).edist_eq (o x) (o 1)
      simp only [ho, mul_one, inv_mul_cancel] at he
      rw [he, edist_comm]
      exact hx
  have hnear : ∀ r, edist (o 1) r < ⊤ := fun r => by
    obtain ⟨-, a, ha, -⟩ := r.support_mem
    refine (edist_triangle _ (o a) _).trans_lt (ENNReal.add_lt_top.2 ⟨hgen a, ?_⟩)
    exact (edist_le_coordDist r.support_mem (by simpa [o] using ha) subset_rfl).trans_lt
      ENNReal.ofReal_lt_top
  exact (edist_triangle p (o 1) q).trans_lt
    (ENNReal.add_lt_top.2 ⟨(edist_comm p _).trans_lt (hnear p), hnear q⟩)

/-- Finitely many braids move a point supported in one finite set into another. -/
theorem finite_setOf_support_smul_subset (A B : Finset (BraidGroup n)) :
    {g : BraidGroup n | ∃ p : OrthoschemeComplex n,
      p.weight.support ⊆ A ∧ (g • p).weight.support ⊆ B}.Finite := by
  refine ((A.finite_toSet.prod B.finite_toSet).image fun x => x.2 * x.1⁻¹).subset ?_
  rintro g ⟨p, hA, hB⟩
  obtain ⟨-, a, ha, -⟩ := p.support_mem
  refine ⟨(a, g * a), ⟨hA ha, hB ?_⟩, mul_inv_cancel_right g a⟩
  rw [support_smul]
  exact Finset.mem_map_of_mem _ ha

/-- The points supported in the simple elements form a compact fundamental set. -/
theorem exists_isCompact_iUnion_eq_univ :
    ∃ K : Set (OrthoschemeComplex n), IsCompact K ∧
      ⋃ g : BraidGroup n, (fun y : OrthoschemeComplex n => g • y) '' K = Set.univ := by
  refine ⟨_, isCompact_setOf_support_subset (DualGarside.finite_simples n).toFinset,
    Set.eq_univ_of_forall fun p => Set.mem_iUnion.2 ?_⟩
  obtain ⟨-, a, -, b, -, hbet, hab⟩ := p.support_mem
  refine ⟨a, a⁻¹ • p, fun x hx => ?_, smul_inv_smul a p⟩
  rw [support_smul] at hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
  exact (DualGarside.finite_simples n).mem_toFinset.2
    (mem_simples_of_between hab (dualPrefixLE_refl a) (hbet y hy).1 (hbet y hy).2)

/-- The action of the braid group is geometric. -/
theorem isGeometricAction :
    EMetric.IsGeometricAction (BraidGroup n) (OrthoschemeComplex n) := by
  refine ⟨isometry_smul, fun x => ⟨1, one_pos, ?_⟩, exists_isCompact_iUnion_eq_univ⟩
  obtain ⟨A, hA⟩ := exists_finite_support_subset x 1
  refine (finite_setOf_support_smul_subset A A).subset ?_
  rintro g ⟨_, ⟨y, hy, rfl⟩, hz⟩
  exact ⟨y, hA y (((edist_comm x y).trans_lt hy).le),
    hA _ (((edist_comm x _).trans_lt hz).le)⟩

/-- Finitely many braids move one compact set to a set meeting another. -/
theorem properlyDiscontinuousSMul :
    ProperlyDiscontinuousSMul (BraidGroup n) (OrthoschemeComplex n) where
  finite_disjoint_inter_image {K L} hK hL := by
    classical
    have hfin : ∀ {S : Set (OrthoschemeComplex n)}, IsCompact S →
        ∃ A : Finset (BraidGroup n), ∀ q ∈ S, q.weight.support ⊆ A := fun {S} hS => by
      obtain ⟨s, -, hs⟩ := hS.elim_nhds_subcover (fun x => Metric.eball x 1)
        fun x _ => Metric.eball_mem_nhds x one_pos
      choose f hf using fun x : OrthoschemeComplex n => exists_finite_support_subset x 1
      refine ⟨s.biUnion f, fun q hq => ?_⟩
      obtain ⟨x, hx, hqx⟩ := Set.mem_iUnion₂.1 (hs hq)
      refine (hf x q ?_).trans (Finset.subset_biUnion_of_mem f hx)
      rw [ENNReal.ofReal_one, edist_comm]
      exact hqx.le
    obtain ⟨A, hA⟩ := hfin hK
    obtain ⟨B, hB⟩ := hfin hL
    refine (finite_setOf_support_smul_subset A B).subset ?_
    rintro g ⟨_, ⟨y, hy, rfl⟩, hz⟩
    exact ⟨y, hA y hy, hB _ hz⟩

end Braid.OrthoschemeComplex
