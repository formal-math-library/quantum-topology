/-
The direction of an edge of a complex that is mapped to a circle around a line.
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.Arc
import Canon.Lemmas.DefectTQFT.Bord.Invariants
import Canon.Lemmas.DefectTQFT.PL.AffinePiece

/-!
# Edges on the circle around a line

An isomorphism with the circle around a line carries the open edges into arcs, along which the
coordinate increases in the positive direction of the edge.

## Main results

* `DefectTQFT.StratifiedComplex.edgePoint`: the points of an edge.
* `DefectTQFT.StratifiedComplex.Iso.exists_top_vertex`: vertices that are top go to such vertices.
* `DefectTQFT.StratifiedComplex.exists_strictMonoOn_arcParam`: the direction of an edge.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

section Vertex

variable {m c : ℕ} {L : Fin (m + 1) → Type u} {P Q : StratifiedComplex L c}

/-- A point of a stratum that consists of vertices is a vertex, and its image is one with the
same label and sign. -/
theorem Iso.exists_top_vertex (e : Iso P Q) (x : P.Space) {σ : Σ i, L i}
    (hx : P.labelAt x = some σ) (hσ : (σ.1 : ℕ) = c) :
    ∃ a b, x.1 = Pi.single a 1 ∧ (e.toHomeomorph x).1 = Pi.single b 1 ∧ P.label {a} = some σ ∧
      Q.label {b} = some σ ∧ P.orient {a} = Q.orient {b} := by
  have key : ∀ (R : StratifiedComplex L c) (y : R.Space), R.labelAt y = some σ →
      ∃ a, R.support y.1 = {a} := fun R y hy => by
    have h1 := R.card_le hy
    have h2 := card_pos.2 (nonempty_of_mem_faces y.2.2.2.1)
    exact card_eq_one.1 (by omega)
  obtain ⟨a, ha⟩ := key P x hx
  have hy : Q.labelAt (e.toHomeomorph x) = some σ := (e.labelAt_eq x).trans hx
  obtain ⟨b, hb⟩ := key Q _ hy
  have hxa := eq_single_of_support_subset_singleton x ha.le
  have hyb := eq_single_of_support_subset_singleton _ hb.le
  rw [labelAt, ha] at hx
  rw [labelAt, hb] at hy
  refine ⟨a, b, hxa, hyb, hx, hy, ?_⟩
  have hc : ∀ d : ℕ, ({d} : Finset ℕ).card + c = σ.1 + 1 := fun d => by simp; omega
  have h := e.orientation_eq {a} {b} 1 (card_singleton a) (card_singleton b) (fun _ => x)
    ⟨σ, hx, hc a⟩ ⟨σ, hy, hc b⟩ (fun _ => ha.le) (fun _ => hb.le)
    (fun u hu => ⟨x, by simp [(by simpa using hu.2 : u 0 = 1)],
      by simp [(by simpa using hu.2 : u 0 = 1)]⟩)
    (by simp [frameDet, hxa]) (by simp [frameDet, hyb])
  rcases Int.units_eq_one_or (P.orient {a}) with h1 | h1 <;>
    rcases Int.units_eq_one_or (Q.orient {b}) with h2 | h2 <;>
    first | exact h1.trans h2.symm | norm_num [h1, h2, frameDet, hxa, hyb] at h

/-- The point of the edge from `a` to `b` with parameter `t`. -/
def edgePoint {a b : ℕ} (hab : a ≠ b) (h : {a, b} ∈ P.faces) (t : ℝ) : P.Space :=
  ⟨Pi.single a (1 - (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ)) +
      Pi.single b (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ), by
    obtain ⟨h0, h1⟩ := (Set.projIcc (0 : ℝ) 1 zero_le_one t).2
    refine mem_points_of_mem_faces h (fun v => ?_) (fun v hv => ?_) ?_
    · simp only [Pi.add_apply, Pi.single_apply]
      split_ifs <;> linarith
    · simp only [mem_insert, mem_singleton, not_or] at hv
      simp [hv.1, hv.2]
    · simp [sum_pair hab, hab, hab.symm]⟩

variable {a b : ℕ} {hab : a ≠ b} {h : ({a, b} : Finset ℕ) ∈ P.faces}

theorem edgePoint_val {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (edgePoint hab h t).1 = Pi.single a (1 - t) + Pi.single b t := by
  simp [edgePoint, Set.projIcc_of_mem zero_le_one ⟨h0, h1⟩]

theorem continuous_edgePoint : Continuous (edgePoint hab h) := by
  refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
  have hp : Continuous fun t : ℝ =>
      ((Set.projIcc (0 : ℝ) 1 zero_le_one t : Set.Icc (0 : ℝ) 1) : ℝ) :=
    continuous_subtype_val.comp continuous_projIcc
  simp only [Pi.add_apply, Pi.single_apply]
  refine Continuous.add ?_ ?_ <;> split_ifs <;> fun_prop

theorem edgePoint_zero : (edgePoint hab h 0).1 = Pi.single a 1 := by
  simp [edgePoint_val le_rfl zero_le_one]

theorem edgePoint_one : (edgePoint hab h 1).1 = Pi.single b 1 := by
  simp [edgePoint_val zero_le_one le_rfl]

theorem injOn_edgePoint : Set.InjOn (edgePoint hab h) (Set.Icc 0 1) := fun t ht t' ht' he => by
  have := congrFun (congrArg Subtype.val he) b
  simpa [edgePoint_val ht.1 ht.2, edgePoint_val ht'.1 ht'.2, hab, hab.symm] using this

theorem support_edgePoint {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    P.support (edgePoint hab h t).1 = {a, b} := by
  ext v
  rw [← P.ne_zero_iff_mem_support, edgePoint_val h0.le h1.le]
  by_cases hva : v = a
  · subst hva; simp [hab]; linarith
  by_cases hvb : v = b
  · subst hvb; simp [hab.symm]; linarith
  · simp [hva, hvb]

/-- A point that is supported on an edge is one of its points. -/
theorem eq_edgePoint (x : P.Space) (hx : P.support x.1 ⊆ {a, b}) : x = edgePoint hab h (x.1 b) := by
  have hs := sum_eq_one P x (subset_vertexFinset h) hx
  rw [sum_pair hab] at hs
  refine Subtype.ext (funext fun v => ?_)
  rw [edgePoint_val (x.2.1 b) (by linarith [x.2.1 a])]
  by_cases hva : v = a
  · subst hva; simp [hab]; linarith
  by_cases hvb : v = b
  · subst hvb; simp [hab.symm]
  · rw [eq_zero_of_support_subset x hx (by simp [hva, hvb])]
    simp [hva, hvb]

/-- The determinant of two points on an edge. -/
theorem frameDet_pair (hab : a ≠ b) (p : Fin 2 → ℕ → ℝ) :
    frameDet {a, b} (card_pair hab) p =
      (if a < b then 1 else -1) * (p 0 a * p 1 b - p 0 b * p 1 a) := by
  simp only [frameDet, Matrix.det_fin_two, Matrix.of_apply]
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · rw [← orderEmbOfFin_unique (card_pair hab) (f := ![a, b])
      (fun x => by fin_cases x <;> simp)
      (by intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all)]
    simp [hlt]
  · rw [← orderEmbOfFin_unique (card_pair hab) (f := ![b, a])
      (fun x => by fin_cases x <;> simp)
      (by intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all)]
    simp [not_lt.2 hlt.le]

end Vertex

variable {L : Fin 4 → Type u} {n : ℕ} {wall : Fin n → L 2 × ℤˣ} {region : ℕ → L 3}
  {A : StratifiedComplex L 2} (e : Iso A (circleSphere wall region))
  {a b : ℕ} {hab : a ≠ b} {h : ({a, b} : Finset ℕ) ∈ A.faces}

/-- The interior of an edge lies on one arc. -/
theorem exists_inArc_edgePoint (hn : 0 < n) :
    ∃ j : Fin n, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      InArc n j (e.toHomeomorph (edgePoint hab h t)).1 := by
  classical
  let γ : ℝ → ℕ → ℝ := fun t => (e.toHomeomorph (edgePoint hab h t)).1
  have hγ : Continuous γ :=
    continuous_subtype_val.comp (e.toHomeomorph.continuous.comp continuous_edgePoint)
  have hcov : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ i : Fin n, InArc n i (γ t) := fun t ht => by
    refine exists_inArc hn _ fun i hi => ?_
    have hw := labelAt_single_wall i _ hi
    obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 (mem_faces.1 h)
    have hl := e.labelAt_eq (edgePoint hab h t)
    rw [hw, labelAt, support_edgePoint ht.1 ht.2] at hl
    have := A.card_le hl.symm
    rw [card_pair hab] at this
    simp at this
  obtain ⟨j, hj⟩ := hcov (1 / 2) ⟨by norm_num, by norm_num⟩
  have hU : IsOpen (γ ⁻¹' {y | InArc n j y}) := (isOpen_setOf_inArc j).preimage hγ
  have hV : IsOpen (γ ⁻¹' ⋃ i ∈ {i | i ≠ j}, {y | InArc n i y}) :=
    (isOpen_biUnion fun i _ => isOpen_setOf_inArc i).preimage hγ
  have hne : (Set.Ioo (0 : ℝ) 1 ∩ γ ⁻¹' {y | InArc n j y}).Nonempty :=
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hj⟩
  refine ⟨j, fun t ht => isPreconnected_Ioo.subset_left_of_subset_union hU hV ?_ ?_ hne ht⟩
  · refine Set.disjoint_left.2 fun s hs hs' => ?_
    obtain ⟨i, hi, his⟩ := Set.mem_iUnion₂.1 hs'
    exact hi (eq_of_inArc _ his hs)
  · intro s hs
    obtain ⟨i, hi⟩ := hcov s hs
    by_cases hij : i = j
    · exact Or.inl (hij ▸ hi)
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨i, hij, hi⟩)

/-- Along a positive edge the coordinate of its arc increases. -/
theorem exists_strictMonoOn_arcParam (hn : 0 < n)
    (hpos : A.orient {a, b} * (if a < b then 1 else -1) = 1) :
    ∃ j : Fin n, (∀ t ∈ Set.Ioo (0 : ℝ) 1, InArc n j (e.toHomeomorph (edgePoint hab h t)).1) ∧
      StrictMonoOn (fun t => arcParam n j (e.toHomeomorph (edgePoint hab h t)).1)
        (Set.Ioo (0 : ℝ) 1) := by
  obtain ⟨j, hj⟩ := exists_inArc_edgePoint e (hab := hab) (h := h) hn
  refine ⟨j, hj, ?_⟩
  let γ : ℝ → ℕ → ℝ := fun t => (e.toHomeomorph (edgePoint hab h t)).1
  have hγ : Continuous γ :=
    continuous_subtype_val.comp (e.toHomeomorph.continuous.comp continuous_edgePoint)
  have hinj : Set.InjOn (fun t => arcParam n j (γ t)) (Set.Ioo 0 1) := fun t ht t' ht' he =>
    injOn_edgePoint (Set.Ioo_subset_Icc_self ht) (Set.Ioo_subset_Icc_self ht')
      (e.toHomeomorph.injective (eq_of_arcParam_eq (hj t ht) (hj t' ht') he))
  refine (((continuousOn_arcParam j).comp hγ.continuousOn hj).strictMonoOn_of_injOn_Ioo
    zero_lt_one hinj).resolve_right fun hanti => ?_
  let l : (Fin 2 → ℝ) →ₗ[ℝ] ℕ → ℝ := Fintype.linearCombination ℝ ![Pi.single a 1, Pi.single b 1]
  let ψ : stdSimplex ℝ (Fin 2) → A.Space := fun w => edgePoint hab h (w.1 1)
  have hw2 : ∀ w : stdSimplex ℝ (Fin 2), w.1 0 + w.1 1 = 1 := fun w => by
    simpa [Fin.sum_univ_two] using w.2.2
  have hψ : ∀ w : stdSimplex ℝ (Fin 2), (ψ w).1 = l w.1 := fun w => by
    have := hw2 w
    rw [edgePoint_val (w.2.1 1) (by linarith [w.2.1 0]), Fintype.linearCombination_apply,
      Fin.sum_univ_two, show 1 - w.1 1 = w.1 0 by linarith]
    simp [← Pi.single_smul']
  have hψc : Continuous ψ :=
    continuous_edgePoint.comp ((continuous_apply 1).comp continuous_subtype_val)
  obtain ⟨r, u, hdet, hr⟩ := exists_affine_piece two_pos
    (fun w => (e.toHomeomorph (ψ w)).1) (circleSphere wall region).vertexFinset
    (fun w v hv => (e.toHomeomorph (ψ w)).2.2.1 v hv)
    (continuous_subtype_val.comp (e.toHomeomorph.continuous.comp hψc)) fun w =>
      (e.isPL _).comp
        (PL.isAffineSelectionAt_of_eventually_eq_affine l.toAffineMap
          (Filter.Eventually.of_forall hψ))
        hψc.continuousAt
  have hvert : ∀ i, ∀ k, 0 < (r i).1 k := fun i => by
    obtain ⟨x, hx, hxr, -, -⟩ := hr (Pi.single i 1) (single_mem_stdSimplex ℝ i)
    have : x = r i := Subtype.ext (hxr.trans (by simp))
    exact this ▸ hx
  have hsu : ∀ i, (circleSphere wall region).support (e.toHomeomorph (ψ (r i))).1 = u := fun i => by
    obtain ⟨x, -, hxr, -, hxu⟩ := hr (Pi.single i 1) (single_mem_stdSimplex ℝ i)
    have : x = r i := Subtype.ext (hxr.trans (by simp))
    subst this
    ext v
    rw [← (circleSphere wall region).ne_zero_iff_mem_support]
    exact hxu v
  set t₀ : ℝ := (r 0).1 1 with ht₀
  set t₁ : ℝ := (r 1).1 1 with ht₁
  have ht : ∀ i, (r i).1 1 ∈ Set.Ioo (0 : ℝ) 1 := fun i =>
    ⟨hvert i 1, by linarith [hw2 (r i), hvert i 0]⟩
  have hne : t₀ ≠ t₁ := fun he => hdet (by
    simp only [Matrix.det_fin_two, Matrix.of_apply]
    have h0 := hw2 (r 0)
    have h1 := hw2 (r 1)
    rw [← ht₀, ← ht₁, he, show (r 0).1 0 = 1 - t₁ by linarith, show (r 1).1 0 = 1 - t₁ by linarith]
    ring)
  obtain ⟨i, hi, hu | hu⟩ := (isSome_circleLabel wall region u).1
    (mem_faces.1 (hsu 0 ▸ (e.toHomeomorph (ψ (r 0))).2.2.2.1))
  · refine hne (injOn_edgePoint (hab := hab) (h := h) (Set.Ioo_subset_Icc_self (ht 0))
      (Set.Ioo_subset_Icc_self (ht 1))
      (e.toHomeomorph.injective (Subtype.ext ?_)))
    rw [eq_single_of_support_subset_singleton _ ((hsu 0).trans hu).le,
      eq_single_of_support_subset_singleton _ ((hsu 1).trans hu).le]
  have hcs := circleSize_eq hn
  set i' := (i + 1) % circleSize n with hi'
  have hii : i ≠ i' := by
    rcases lt_or_ge (i + 1) (circleSize n) with hlt | hge
    · rw [hi', Nat.mod_eq_of_lt hlt]; omega
    · rw [hi', show i + 1 = circleSize n by omega, Nat.mod_self]; omega
  have hC : ∀ k, γ ((r k).1 1) i + γ ((r k).1 1) i' = 1 := fun k => by
    have := sum_eq_one _ (e.toHomeomorph (ψ (r k)))
      ((hsu k).trans hu ▸ subset_vertexFinset (e.toHomeomorph (ψ (r k))).2.2.2.1)
      ((hsu k).trans hu).le
    rwa [sum_pair hii] at this
  have hA : ∀ k, (ψ (r k)).1 a = 1 - (r k).1 1 ∧ (ψ (r k)).1 b = (r k).1 1 := fun k => by
    rw [edgePoint_val (ht k).1.le (ht k).2.le]
    simp [hab, hab.symm]
  have hdA : frameDet {a, b} (card_pair hab) (fun k => (ψ (r k)).1) =
      (if a < b then 1 else -1) * (t₁ - t₀) := by
    rw [frameDet_pair hab, (hA 0).1, (hA 0).2, (hA 1).1, (hA 1).2]
    ring
  have hdC : frameDet {i, i'} (card_pair hii) (fun k => γ ((r k).1 1)) =
      (if i < i' then 1 else -1) * (γ t₁ i' - γ t₀ i') := by
    rw [frameDet_pair hii, show γ ((r 0).1 1) i = 1 - γ t₀ i' by linarith [hC 0],
      show γ ((r 1).1 1) i = 1 - γ t₁ i' by linarith [hC 1]]
    ring
  have hCne : γ t₁ i' - γ t₀ i' ≠ 0 := fun he => hne (injOn_edgePoint
    (Set.Ioo_subset_Icc_self (ht 0)) (Set.Ioo_subset_Icc_self (ht 1))
    (e.toHomeomorph.injective (Subtype.ext (funext fun v => by
      show γ ((r 0).1 1) v = γ ((r 1).1 1) v
      by_cases hv : v ∈ ({i, i'} : Finset ℕ)
      · rcases mem_insert.1 hv with rfl | hv
        · linarith [hC 0, hC 1]
        · rw [mem_singleton.1 hv]; linarith
      · rw [show γ ((r 0).1 1) v = 0 from
            eq_zero_of_support_subset _ ((hsu 0).trans hu).le hv,
          show γ ((r 1).1 1) v = 0 from
            eq_zero_of_support_subset _ ((hsu 1).trans hu).le hv]))))
  have htop : (circleSphere wall region).IsTop {i, i'} :=
    ⟨_, circleLabel_edge wall region hi, by simp [card_pair hii]⟩
  obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 (mem_faces.1 h)
  have hσ3 : (σ.1 : ℕ) = 3 := by
    have := σ.1.is_le
    have := A.card_le hσ
    rw [card_pair hab] at this
    omega
  have key := e.orientation_eq {a, b} {i, i'} 2 (card_pair hab) (card_pair hii)
    (fun k => ψ (r k)) ⟨σ, hσ, by rw [card_pair hab]; omega⟩ htop
    (fun k => (support_edgePoint (ht k).1 (ht k).2).le) (fun k => ((hsu k).trans hu).le)
    (fun w hw => by
      obtain ⟨x, -, hxr, hxF, -⟩ := hr w hw
      refine ⟨ψ x, ?_, hxF⟩
      simp only [hψ, hxr, map_sum, map_smul])
    (by
      rw [hdA]
      exact mul_ne_zero (by split_ifs <;> norm_num) (sub_ne_zero.2 (Ne.symm hne)))
    (by
      rw [hdC]
      exact mul_ne_zero (by split_ifs <;> norm_num) hCne)
  rw [hdA, hdC, orient_circleSphere_edge wall region hi, ← hi'] at key
  have h2 : 0 < (t₁ - t₀) * (γ t₁ i' - γ t₀ i') := by
    rcases Int.units_eq_one_or (A.orient {a, b}) with h' | h' <;> rw [h'] at key hpos <;>
      split_ifs at key hpos <;> simp_all
  have hθ : ∀ k, arcParam n j (γ ((r k).1 1)) - γ ((r k).1 1) i' = (i : ℝ) - 3 * (j : ℕ) := by
    intro k
    have hjk := hj _ (ht k)
    have hpos : 0 < γ ((r k).1 1) i ∧ 0 < γ ((r k).1 1) i' := by
      constructor <;>
        exact lt_of_le_of_ne ((e.toHomeomorph (ψ (r k))).2.1 _) (Ne.symm
          (((circleSphere wall region).ne_zero_iff_mem_support _ _).2
            (((hsu k).trans hu).symm ▸ by simp)))
    obtain ⟨θ, h0, h3, hθ⟩ := exists_arcPoint_eq (e.toHomeomorph (ψ (r k))) hjk
    change γ _ = _ at hθ
    rw [hθ, (arcParam_arcPoint h0 h3).2]
    rw [hθ] at hpos
    have hjn := j.isLt
    rw [hcs] at hi
    have hmod : i' = if i + 1 = 3 * n then 0 else i + 1 := by
      rw [hi', hcs]
      split_ifs with hh
      · rw [hh, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    have hmem : ∀ p q v : ℕ, ∀ x y : ℝ, 0 < (Pi.single p x + Pi.single q y : ℕ → ℝ) v →
        v = p ∨ v = q := fun p q v x y hv => by
      by_contra hh
      rw [not_or] at hh
      simp [hh.1, hh.2] at hv
    rcases le_total θ 1 with hθ1 | hθ1
    · rw [arcPoint_of_le_one h0.le hθ1] at hpos ⊢
      have hv := hmem _ _ _ _ _ hpos.1
      have hv' := hmem _ _ _ _ _ hpos.2
      have hij : i = 3 * (j : ℕ) := by split_ifs at hmod <;> omega
      have hij' : i' = 3 * (j : ℕ) + 1 := by rcases hv' with hv' | hv' <;> omega
      rw [hij', hij]
      simp
    rcases le_total θ 2 with hθ2 | hθ2
    · rw [arcPoint_of_mid hθ1 hθ2] at hpos ⊢
      have hv := hmem _ _ _ _ _ hpos.1
      have hv' := hmem _ _ _ _ _ hpos.2
      have hij : i = 3 * (j : ℕ) + 1 := by split_ifs at hmod <;> omega
      have hij' : i' = 3 * (j : ℕ) + 2 := by rcases hv' with hv' | hv' <;> omega
      rw [hij', hij]
      simp
    · rw [arcPoint_of_two_le hθ2 h3.le] at hpos ⊢
      have hm : ((j : ℕ) + 1) % n = if (j : ℕ) + 1 = n then 0 else (j : ℕ) + 1 := by
        split_ifs with hh
        · rw [hh, Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by omega)
      have hv := hmem _ _ _ _ _ hpos.1
      have hv' := hmem _ _ _ _ _ hpos.2
      have hij : i = 3 * (j : ℕ) + 2 := by split_ifs at hmod hm <;> omega
      have hij' : i' = 3 * (((j : ℕ) + 1) % n) := by
        rcases hv' with hv' | hv'
        · omega
        · exact hv'
      rw [hij', hij]
      simp [show 3 * (((j : ℕ) + 1) % n) ≠ 3 * (j : ℕ) + 2 by omega]
  have e0 : arcParam n j (γ t₀) - γ t₀ i' = (i : ℝ) - 3 * (j : ℕ) := hθ 0
  have e1 : arcParam n j (γ t₁) - γ t₁ i' = (i : ℝ) - 3 * (j : ℕ) := hθ 1
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := hanti (ht 0) (ht 1) hlt
    change arcParam n j (γ t₁) < arcParam n j (γ t₀) at this
    nlinarith
  · have := hanti (ht 1) (ht 0) hlt
    change arcParam n j (γ t₀) < arcParam n j (γ t₁) at this
    nlinarith

end DefectTQFT.StratifiedComplex
