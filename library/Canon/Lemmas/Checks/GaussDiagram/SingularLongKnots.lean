/-
Singular long knots are the long curves all of whose self-intersections are double points.
-/
import Canon.Lemmas.Diagram.DoublePoints
import Canon.Lemmas.GaussDiagram.Formula.DiagramCode
import Canon.Lemmas.GaussDiagram.Formula.SingularOrder
import Canon.Lemmas.Manifold.DoublePointCurve

/-!
# Singular long knots by their double points

A smooth immersion of the line that agrees with the fixed line outside a compact set underlies a
singular long knot, for some number of double points, exactly when every point with more than one
preimage is a double point: it has two preimages, and the two velocities are linearly independent.
In particular such a curve has only finitely many double points.

## Main results

* `Checks.SingularLongKnots.finite_pairs`
* `Checks.SingularLongKnots.exists_toFun_eq_iff`
-/

open Set Topology Knot
open scoped ContDiff Manifold

namespace Checks.SingularLongKnots

variable {f : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- A smooth immersion that agrees with the fixed line outside a compact set and crosses itself
transversally has finitely many pairs of parameters with the same image. -/
theorem finite_pairs (hf : ContDiff ℝ ∞ f) (hd : ∀ t, deriv f t ≠ 0)
    (ht : ∀ s t, s ≠ t → f s = f t → LinearIndependent ℝ ![deriv f s, deriv f t])
    (hline : ∃ R : ℝ, ∀ t, R ≤ |t| → f t = LongKnot.line t) :
    {z : ℝ × ℝ | z.1 ≠ z.2 ∧ f z.1 = f z.2}.Finite := by
  obtain ⟨R, -, hR⟩ := LongKnot.exists_double_point_bound hf.continuous hline
  have hs (t) : HasStrictDerivAt f (deriv f t) t := hf.hasStrictDerivAt (by simp)
  have hloc (z : ℝ × ℝ) : ∃ U ∈ 𝓝 z, (U ∩ {z | z.1 ≠ z.2 ∧ f z.1 = f z.2}).Subsingleton := by
    obtain ⟨s, t⟩ := z
    by_cases h : f s = f t
    · rcases eq_or_ne s t with rfl | hst
      · obtain ⟨V, hV, hinj⟩ := Diagram.exists_nhds_injOn_of_deriv_ne_zero (hs s) (hd s)
        exact ⟨V ×ˢ V, prod_mem_nhds hV hV, fun z hz => absurd (hinj hz.1.1 hz.1.2 hz.2.2) hz.2.1⟩
      · obtain ⟨U, hU, h1⟩ :=
          Diagram.exists_nhds_subsingleton_of_linearIndependent (hs s) (hs t) (ht s t hst h)
        exact ⟨U, hU, fun z hz w hw => h1 z hz.1 w hw.1 hz.2.2 hw.2.2⟩
    · exact ⟨{z | f z.1 ≠ f z.2}, (isOpen_ne_fun (hf.continuous.comp continuous_fst)
        (hf.continuous.comp continuous_snd)).mem_nhds h, fun z hz => absurd hz.2.2 hz.1⟩
  choose U hU hUs using hloc
  obtain ⟨T, -, hT⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-R) R ×ˢ Icc (-R) R))
    |>.elim_nhds_subcover U fun z _ => hU z
  refine (T.finite_toSet.biUnion fun z _ => (hUs z).finite).subset fun z hz => ?_
  obtain ⟨h1, h2⟩ := hR z.1 z.2 hz.1 (congrArg Diagram.vertProj hz.2)
  obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (hT ⟨Ioo_subset_Icc_self h1, Ioo_subset_Icc_self h2⟩)
  exact mem_iUnion₂.2 ⟨w, hw, hzw, hz⟩

/-- The curves of the singular long knots are the smooth immersions which agree with the fixed
line outside a compact set and all of whose points with several preimages are double points. -/
theorem exists_toFun_eq_iff (f : ℝ → EuclideanSpace ℝ (Fin 3)) :
    (∃ (k : ℕ) (K : SingularLongKnot k), K.toFun = f) ↔
      ContDiff ℝ ∞ f ∧ (∀ t, deriv f t ≠ 0) ∧ (∃ R : ℝ, ∀ t, R ≤ |t| → f t = LongKnot.line t) ∧
        ∀ s t, s ≠ t → f s = f t → Manifold.IsDoublePoint 𝓘(ℝ, ℝ) f (f s) := by
  simp only [Manifold.isDoublePoint_real_iff]
  constructor
  · rintro ⟨k, K, rfl⟩
    refine ⟨K.contDiff', K.deriv_ne_zero', K.eq_line', fun s t hst h => ?_⟩
    have key (j : Fin k) (c : Bool) : K.toFun ⁻¹' {K.toFun (K.branch j c)} =
        {K.branch j true, K.branch j false} := by
      ext r
      rw [mem_preimage, mem_singleton_iff, K.eq_iff', mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro (rfl | ⟨i, b, rfl, h⟩)
        · cases c <;> simp
        · obtain ⟨rfl, -⟩ := K.branch_injective' _ _ _ _ h
          cases b <;> simp
      · rintro (rfl | rfl) <;> cases c
        · exact Or.inr ⟨j, true, rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨j, false, rfl, rfl⟩
    obtain h | ⟨j, c, rfl, -⟩ := (K.eq_iff' s t).1 h
    · exact absurd h hst
    · exact ⟨_, _, (K.branch_lt' j).ne, key j c, K.transversal' j⟩
  · rintro ⟨hf, hd, hline, h⟩
    have htwo (s t) (hst : s ≠ t) (e : f s = f t) : f ⁻¹' {f s} = {s, t} ∧
        LinearIndependent ℝ ![deriv f s, deriv f t] := by
      obtain ⟨a, b, hab, hpre, hli⟩ := h s t hst e
      have hs : s ∈ ({a, b} : Set ℝ) := hpre ▸ (rfl : f s = f s)
      have ht : t ∈ ({a, b} : Set ℝ) := hpre ▸ e.symm
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
      · exact absurd rfl hst
      · exact ⟨hpre, hli⟩
      · exact ⟨hpre.trans (pair_comm _ _), LinearIndependent.pair_symm_iff.1 hli⟩
      · exact absurd rfl hst
    have hfin : {z : ℝ × ℝ | z.1 < z.2 ∧ f z.1 = f z.2}.Finite :=
      (finite_pairs hf hd (fun s t hst e => (htwo s t hst e).2) hline).subset
        fun z hz => ⟨hz.1.ne, hz.2⟩
    obtain ⟨k, ⟨e⟩⟩ := hfin.to_subtype.exists_equiv_fin
    let b (j : Fin k) (c : Bool) : ℝ := if c then (e.symm j).1.1 else (e.symm j).1.2
    have hb (j c) : f (b j c) = f (b j !c) := by
      cases c
      · exact (e.symm j).2.2.symm
      · exact (e.symm j).2.2
    have hlt (j) : b j true < b j false := (e.symm j).2.1
    have hpair (j c) : f ⁻¹' {f (b j c)} = {b j true, b j false} := by
      cases c
      · rw [hb]
        exact (htwo _ _ (hlt j).ne (hb j true)).1
      · exact (htwo _ _ (hlt j).ne (hb j true)).1
    have heq (s t) : f s = f t ↔ s = t ∨ ∃ j c, s = b j c ∧ t = b j !c := by
      refine ⟨fun hst => ?_, ?_⟩
      · rcases lt_trichotomy s t with hlt | rfl | hlt
        · exact Or.inr ⟨e ⟨(s, t), hlt, hst⟩, true, by simp [b], by simp [b]⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨e ⟨(t, s), hlt, hst.symm⟩, false, by simp [b], by simp [b]⟩
      · rintro (rfl | ⟨j, c, rfl, rfl⟩)
        · rfl
        · exact hb j c
    have hinj (j c j' c') (hjc : b j c = b j' c') : j = j' ∧ c = c' := by
      have hset : ({b j true, b j false} : Set ℝ) = {b j' true, b j' false} := by
        rw [← hpair j c, ← hpair j' c', hjc]
      have h1 : b j true = b j' true ∨ b j true = b j' false := hset.subset (mem_insert _ _)
      have h2 : b j false = b j' true ∨ b j false = b j' false :=
        hset.subset (mem_insert_of_mem _ rfl)
      have h3 : b j true = b j' true ∧ b j false = b j' false := by
        have := hlt j
        have := hlt j'
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · linarith
        · exact ⟨h1, h2⟩
        · linarith
        · linarith
      obtain rfl : j = j' := e.symm.injective (Subtype.ext (Prod.ext h3.1 h3.2))
      refine ⟨rfl, ?_⟩
      cases c <;> cases c'
      · rfl
      · exact absurd hjc.symm (hlt j).ne
      · exact absurd hjc (hlt j).ne
      · rfl
    obtain ⟨K, hK, -⟩ := SingularLongKnot.exists_of_branch f b hf hd heq hinj
      (fun j => (htwo _ _ (hlt j).ne (hb j true)).2) hline
    exact ⟨k, K, hK⟩

end Checks.SingularLongKnots
