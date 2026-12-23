/-
The values of constructible factorization algebras around two marked points.
-/
import Canon.Lemmas.Checks.PointedMorita.PairStrata
import Canon.Lemmas.Checks.PointedMorita.Proofs.CutCocone
import Canon.Lemmas.Checks.PointedMorita.Proofs.CutInvertible
import Canon.Lemmas.Checks.PointedMorita.Proofs.LineRowValues
import Canon.Lemmas.Checks.PointedMorita.Proofs.UnionSquares
import Canon.Lemmas.Checks.Proofs.FactorizationHomology.FactorizationUnions

/-!
# Constructible factorization algebras around two marked points

A factorization algebra on the line that is constructible for the marked points `0` and `1` has the
same value at all bounded open intervals around both points: the value is the colimit over the cuts
between the points, and the intervals between the cuts have one value each.  So the algebra inverts
the morphisms of rows of intervals that keep the steps and only enlarge the intervals.

## Main results

* `FactorizationHomology.LineRow.isInvertibleEdge_whole`
* `FactorizationHomology.LineRow.isInvertibleEdge_toFam_pair`
-/

open CategoryTheory SSet Simplicial TopologicalSpace InfinityCat Opposite
open Checks.FactorizationUnions (isCoCartesianEdge_app_of_unions)

namespace FactorizationHomology.LineRow

variable {a b : ℝ} {x : ℕ → ℝ} {C : SymmetricMonoidalInfinityCategory.{0}}
  {A : nerve (OpenFam ℝ) ⟶ C.total}

/-- There are cuts of every interval around the marked points. -/
theorem exists_isCut : ∃ x, ∀ a b : ℝ, a < 0 → 1 < b → IsCut a b x := by
  refine ⟨fun i => 1 - 1 / (i + 2), fun a b ha hb => ⟨ha, hb, fun i j h => ?_, fun i => ?_,
    fun i => ?_⟩⟩
  · have : (i : ℝ) + 2 < j + 2 := by exact_mod_cast Nat.add_lt_add_right h 2
    have := one_div_lt_one_div_of_lt (by positivity) this
    linarith
  · have : (1 : ℝ) / (i + 2) < 1 := (div_lt_one (by positivity)).2 (by
      have : (0 : ℝ) ≤ i := i.cast_nonneg
      linarith)
    linarith
  · have : (0 : ℝ) < 1 / (i + 2) := by positivity
    linarith

/-- A larger interval has its lower end further down. -/
theorem cutEnds_castSucc_le {a' b' : ℝ} (ha : a' ≤ a) (K : CutSet)
    (e : Fin (K.1.card - 1 + 2)) : cutEnds a' b' x K e.castSucc ≤ cutEnds a b x K e.castSucc := by
  induction e using Fin.cases with
  | zero => exact ha
  | succ i => rw [← Fin.succ_castSucc, cutEnds_mid, cutEnds_mid]

/-- A larger interval has its upper end further up. -/
theorem cutEnds_succ_le {a' b' : ℝ} (hb : b ≤ b') (K : CutSet)
    (e : Fin (K.1.card - 1 + 2)) : cutEnds a b x K e.succ ≤ cutEnds a' b' x K e.succ := by
  induction e using Fin.lastCases with
  | last => rwa [cutEnds_last, cutEnds_last]
  | cast i => rw [cutEnds_mid, cutEnds_mid]

/-- Two morphisms to a family with one member that forget no member are equal. -/
theorem hom_ext_of_card {X : Type} [TopologicalSpace X] {U V : OpenFam X} (hV : V.card = 1)
    {f g : U ⟶ V} (hf : ∀ i, f.1 i ≠ none) (hg : ∀ i, g.1 i ≠ none) : f = g :=
  Subtype.ext (funext fun i => by
    have : Subsingleton (Fin V.card) := hV ▸ inferInstance
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hf i)
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 (hg i)
    rw [hj, hk, Subsingleton.elim j k])

/-- A factorization algebra sends the inclusions of the intervals between the cuts in their union to
a coCartesian edge. -/
theorem isCoCartesianEdge_cutUnion (hA : IsFactorizationAlgebra C A) (h : IsCut a b x)
    (K : CutSet) :
    IsCoCartesianEdge C.proj (A.app _ (ComposableArrows.mk₁ ((cutUnion h).app (op K)))) :=
  isCoCartesianEdge_app_of_unions hA _ fun b y hy => by
    obtain ⟨c, hc⟩ := exists_mem_part h K hy
    refine ⟨DeltaN.cellEquiv _ c, congrArg some (Subsingleton.elim (α := Fin 1) _ _), ?_⟩
    change y ∈ ((cutRow h).obj (op K)).part ((DeltaN.cellEquiv _).symm _)
    rwa [Equiv.symm_apply_apply]

/-- **The value at an interval around both marked points** does not depend on the interval. -/
theorem isInvertibleEdge_whole (hA : IsConstructibleFactorizationAlgebra 2 pairStrata C A)
    {U W : Opens ℝ} (hUW : U ≤ W) (hU : IsPart (N := 2) 0 2 U) (hW : IsPart (N := 2) 0 2 W) :
    IsInvertibleEdge (Edge.mk' (A.app _ (ComposableArrows.mk₁
      (OpenFam.single.map (homOfLE hUW))))) := by
  obtain ⟨x, hx⟩ := exists_isCut
  have key : ∀ {V : Opens ℝ}, IsPart (N := 2) 0 2 V →
      ∃ a b, V = ⟨Set.Ioo a b, isOpen_Ioo⟩ ∧ IsCut a b x := fun {V} hV => by
    obtain ⟨a, b, -, hV, hk⟩ := hV
    have h₀ := (hk 0).2.1 (Fin.zero_le _) (by decide)
    have h₁ := (hk 1).2.1 (Fin.zero_le _) (by decide)
    simp only [Fin.isValue, Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one] at h₀ h₁
    exact ⟨a, b, Opens.ext hV, hx a b h₀.1 h₁.2⟩
  obtain ⟨a, b, rfl, h⟩ := key hU
  obtain ⟨a', b', rfl, h'⟩ := key hW
  have hab := (Set.Ioo_subset_Ioo_iff ((h.neg.trans one_pos).trans h.one_lt)).1 hUW
  refine isInvertibleEdge_of_cutOpen hA hUW h.strictMono.injective fun K => ?_
  refine isInvertibleEdge_of_square (f := toFam.map (betweenMap (h.isEnds K) (h'.isEnds K) (𝟙 _)
    fun d => ⟨cutEnds_castSucc_le hab.1 K d, cutEnds_succ_le hab.2 K d⟩))
      (u := (cutUnion h).app (op K)) (v := (cutUnion h').app (op K)) hA.2.1.1 ?_ ?_
      (isCoCartesianEdge_cutUnion ⟨hA.2.1, hA.2.2.1, hA.2.2.2.1⟩ h K)
      (isCoCartesianEdge_cutUnion ⟨hA.2.1, hA.2.2.1, hA.2.2.2.1⟩ h' K)
  · refine hom_ext_of_card rfl (fun _ => Option.some_ne_none _) fun i => ?_
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (DeltaN.cut_map_ne_none_of_isActive
      (f := (𝟙 (DeltaN.barOverObj (CutSet.count.obj K)) :).left) (fun _ => ⟨rfl, rfl⟩) i)
    exact (congrArg (Option.bind · fun _ => some (0 : Fin 1)) hj).trans_ne (Option.some_ne_none _)
  · refine isInvertibleEdge_toFam_of_isPart hA.2.1 _ rfl rfl fun c U W hUW hU hW => ?_
    have hij : ¬(((DeltaN.barOverObj (CutSet.count.obj K)).hom 0).toOrderHom (c 0).castSucc = 0 ∧
        ((DeltaN.barOverObj (CutSet.count.obj K)).hom 0).toOrderHom (c 0).succ = 2) := fun hc => by
      exact absurd (((congrArg Fin.val hc.2).symm.trans_le
        (DeltaN.isCellularMap_barCell _ (c 0))).trans_eq
          (congrArg (· + 1) (congrArg Fin.val hc.1))) (show ¬2 ≤ 0 + 1 by decide)
    obtain ⟨y, hy, hy'⟩ := hU.exists_isStratifiedBasicNbhd_pair hij
    obtain ⟨z, hz, hz'⟩ := hW.exists_isStratifiedBasicNbhd_pair hij
    exact hA.2.2.2.2 y z _ _ _ (hy'.trans hz'.symm) hy hz

/-- A factorization algebra that is constructible for two marked points inverts the morphisms of
rows that keep the steps and enlarge their intervals. -/
theorem isInvertibleEdge_toFam_pair (hA : IsConstructibleFactorizationAlgebra 2 pairStrata C A)
    {r s : LineRow 2} (f : r ⟶ s) (h : s.cells = r.cells) (hf : f.1 = eqToHom h) :
    IsInvertibleEdge (Edge.mk' (A.app _ (ComposableArrows.mk₁ (toFam.map f)))) :=
  isInvertibleEdge_toFam_of_isPart hA.2.1 f h hf fun c U W hUW hU hW => by
    by_cases hij : (r.cells.hom 0).toOrderHom (c 0).castSucc = 0 ∧
      (r.cells.hom 0).toOrderHom (c 0).succ = 2
    · rw [hij.1, hij.2] at hU hW
      exact isInvertibleEdge_whole hA hUW hU hW
    · obtain ⟨y, hy, hy'⟩ := hU.exists_isStratifiedBasicNbhd_pair hij
      obtain ⟨z, hz, hz'⟩ := hW.exists_isStratifiedBasicNbhd_pair hij
      exact hA.2.2.2.2 y z _ _ _ (hy'.trans hz'.symm) hy hz

end FactorizationHomology.LineRow
