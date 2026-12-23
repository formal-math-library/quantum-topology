import Canon.Jacobi.MarkedOpenDiagram
import Canon.Jacobi.WheelDiagram
import Canon.Jacobi.Wheeling
import Canon.Lemmas.Jacobi.TangleSpace
import Canon.Lemmas.Jacobi.TangleIso
import Canon.Lemmas.NumberTheory.ModifiedBernoulli
import Canon.Lemmas.Jacobi.SO3Weight

/-!
# Tests of marked open diagrams

The marked open diagrams of `Canon.Jacobi.MarkedOpenDiagram` are tested on the circle, the
diagram of the wheels formula, and on the empty graph.

* The circle marked by `c₀ + c₁ x + c₂ x² + ⋯` stands for the series of wheels
  `c₁ w₁ + c₂ w₂ + ⋯` (`expand_circle`): attaching `d` legs to the circle, all on one side, gives
  the wheel with `d` spokes. The circle marked by `x²` is the wheel `w₂`, and the circle marked
  by `1`, a circle without legs, stands for zero.
* The wheels element is the exponential of the circle marked by the series of the modified
  Bernoulli numbers (`wheelsElement_eq_exp_circle`), which is the wheels formula in this
  notation.
* The empty graph stands for the empty diagram (`expand_empty`).
* A trivalent graph has an even number of vertices (`even_card_V`) and, when it has no circles,
  three vertices for every two edges (`three_mul_card_V`).
* The expansion is linear in the mark of each edge (`expand_update_series_smul`,
  `expand_update_series_add`), and a graph marked by monomials stands for a single graph with
  legs (`expand_monomial`).
* A mark puts its legs on the right of its edge run from the end `0` to the end `1`
  (`attach_theta_side`, `attachFun_single_leg`), and a graph with vertices that receives no leg
  stands for zero (`expand_theta_one`).
* The side of a mark matters: the theta graph with the marks `x`, `x`, `1` stands for an open
  diagram that is not zero (`expand_theta_three_ne_zero`), and moving the mark of one edge to
  the other side changes its sign (`expand_thetaFlip`).
-/

noncomputable section

namespace Jacobi

namespace MarkedOpenDiagramTest

open MarkedOpenDiagram PowerSeries Diagram

/-! ### Circles -/

section Circle

variable {k : Type*} [CommRing k]

/-- The value of the rotation of `Fin n`. -/
theorem val_finRotate (n : ℕ) (i : Fin n) : ((finRotate n i : Fin n) : ℕ) = (i.1 + 1) % n := by
  have := i.neZero
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

/-- Along a circle the new vertices follow each other cyclically: the piece towards the end `1`
leads from each new vertex to the next one, and from the last one to the first. -/
theorem attachFun_circle_one {M : MarkedOpenDiagram k} {n : M.E → ℕ} {e : M.E}
    (he : M.glue (Sum.inr (e, 0)) = Sum.inr (e, 1)) (i : Fin (n e)) :
    attachFun M.glue n (Sum.inl (Sum.inr ⟨e, i⟩, 1)) =
      Sum.inl (Sum.inr ⟨e, finRotate (n e) i⟩, 2) := by
  have he1 : M.glue (Sum.inr (e, 1)) = Sum.inr (e, 0) := by rw [← he, M.glue_glue]
  by_cases h : i.1 + 1 < n e
  · have h1 : finRotate (n e) i = ⟨i.1 + 1, h⟩ :=
      Fin.ext (by rw [val_finRotate, Nat.mod_eq_of_lt h])
    rw [h1]
    simp [attachFun, h]
  · have h1 : finRotate (n e) i = ⟨0, i.pos⟩ := Fin.ext (by
      have h2 : i.1 + 1 = n e := by
        have := i.2
        omega
      rw [val_finRotate, h2, Nat.mod_self])
    rw [h1]
    simp [attachFun, h, across_of_end he1]

/-- Along a circle the piece towards the end `0` leads from each new vertex to the one before
it, and from the first one to the last. -/
theorem attachFun_circle_two {M : MarkedOpenDiagram k} {n : M.E → ℕ} {e : M.E}
    (he : M.glue (Sum.inr (e, 0)) = Sum.inr (e, 1)) (i : Fin (n e)) :
    attachFun M.glue n (Sum.inl (Sum.inr ⟨e, i⟩, 2)) =
      Sum.inl (Sum.inr ⟨e, (finRotate (n e)).symm i⟩, 1) := by
  have h := attachFun_circle_one he ((finRotate (n e)).symm i)
  rw [Equiv.apply_symm_apply] at h
  rw [← h, attachFun_attachFun]

/-- The circle marked by the series `f`: the graph with no vertex and one edge, whose two ends
are glued to each other. -/
abbrev circle (f : PowerSeries k) : MarkedOpenDiagram k where
  V := Empty
  E := Unit
  glue := Sum.elim (fun x => x.1.elim) fun x => Sum.inr ((), 1 - x.2)
  glue_glue := by decide
  glue_slot := by decide
  glue_end := by decide
  series := fun _ => f

/-- A circle is a marked open diagram: there is a graph with one edge and no vertex. -/
theorem exists_circle : ∃ M : MarkedOpenDiagram ℚ, IsEmpty M.V ∧ Nonempty M.E :=
  ⟨circle 0, inferInstanceAs (IsEmpty Empty), ⟨()⟩⟩

/-- The circle with `d` legs attached, all on one side, is the wheel with `d` spokes. -/
theorem iso_wheelDiagram_attach_circle (f : PowerSeries k) (d : ℕ)
    (h : (circle f).HasLegs fun _ => d) :
    TangleDiagram.Iso (fun _ : Unit => SiteKind.asterisk) (wheelDiagram d)
      ((circle f).attach (fun _ => d) h) := by
  refine TangleDiagram.Iso.of_pair (D := wheelDiagram d) (E := (circle f).attach (fun _ => d) h)
    ⟨fun i => Sum.inr ⟨(), i⟩, Sum.elim (fun x => x.elim) (fun p => p.2), fun _ => rfl, by
      rintro (x | ⟨⟨⟩, i⟩)
      · exact x.elim
      · rfl⟩
    ⟨fun i => ⟨(), i⟩, fun p => p.2, fun _ => rfl, fun ⟨⟨⟩, i⟩ => rfl⟩ ?_ ?_
  · rintro (⟨i, j⟩ | i)
    · fin_cases j
      · rfl
      · exact attachFun_circle_one (M := circle f) (n := fun _ => d) (e := ()) rfl i
      · exact attachFun_circle_two (M := circle f) (n := fun _ => d) (e := ()) rfl i
    · rfl
  · intro s
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
      ((List.nodup_finRange d).map fun a b hab => congrArg Sigma.snd hab)).mpr fun a => ?_
    obtain ⟨⟨⟩, i⟩ := a
    exact ⟨fun _ => List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩,
      fun _ => Finset.mem_toList.mpr (Finset.mem_univ _)⟩

/-- A circle that receives a leg leaves no component without legs. -/
theorem hasLegs_circle (f : PowerSeries k) {d : ℕ} (hd : d ≠ 0) :
    (circle f).HasLegs fun _ => d := by
  refine ⟨fun _ _ => Nat.pos_of_ne_zero hd, ?_⟩
  rintro (x | w)
  · exact x.elim
  · exact ⟨w, Relation.ReflTransGen.single ⟨Sum.inl (Sum.inr w, 0), rfl, rfl⟩⟩

/-- The circle marked by `c₀ + c₁ x + c₂ x² + ⋯` stands for the series of wheels
`c₁ w₁ + c₂ w₂ + ⋯`: its term of degree `d ≥ 1` is `c_d` times the wheel with `d` spokes. The
circle without legs is no open diagram, and the term of degree `0` is zero. -/
theorem expand_circle (f : PowerSeries k) (d : ℕ) :
    ((circle f).expand : ℕ → OpenSpace k) d = if d = 0 then 0 else coeff d f • wheel k d := by
  change ∑ n ∈ (Fintype.piFinset fun _ : Unit => Finset.range (d + 1)) with
      Fintype.card Empty / 2 + ∑ e, n e = d, (∏ e : Unit, coeff (n e) f) • (circle f).term n = _
  rw [Finset.sum_eq_single (fun _ => d)]
  · rw [Fintype.prod_unique]
    split_ifs with hd
    · subst hd
      rw [term, dif_neg fun h => absurd (h.1 () rfl) (lt_irrefl 0), smul_zero]
    · rw [term, dif_pos (hasLegs_circle f hd)]
      exact congrArg _ (TangleSpace.of_iso (iso_wheelDiagram_attach_circle f d _))
  · intro n hn hne
    refine absurd (funext fun u => ?_) hne
    have h := (Finset.mem_filter.mp hn).2
    simpa using h
  · intro hnot
    refine absurd (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ => ?_, ?_⟩) hnot
    · exact Finset.mem_range.mpr (Nat.lt_succ_self d)
    · simp

/-- The circle marked by `x²` stands for the wheel with two spokes, in degree `2`. -/
theorem expand_circle_X_sq :
    (({ V := Empty, E := Unit,
        glue := Sum.elim (fun x => x.1.elim) fun x => Sum.inr ((), 1 - x.2),
        glue_glue := by decide, glue_slot := by decide, glue_end := by decide,
        series := fun _ => (X : PowerSeries ℚ) ^ 2 } : MarkedOpenDiagram ℚ).expand :
      ℕ → OpenSpace ℚ) 2 = wheel ℚ 2 := by
  refine (expand_circle ((X : PowerSeries ℚ) ^ 2) 2).trans ?_
  rw [if_neg (by decide), coeff_X_pow_self, one_smul]

/-- A circle without legs is no open diagram: the constant term of the mark of a circle
contributes nothing, and the circle marked by the series `1` stands for zero. -/
theorem expand_circle_one :
    (({ V := Empty, E := Unit,
        glue := Sum.elim (fun x => x.1.elim) fun x => Sum.inr ((), 1 - x.2),
        glue_glue := by decide, glue_slot := by decide, glue_end := by decide,
        series := fun _ => (1 : PowerSeries ℚ) } : MarkedOpenDiagram ℚ).expand :
      ℕ → OpenSpace ℚ) 0 = 0 :=
  (expand_circle (1 : PowerSeries ℚ) 0).trans (if_pos rfl)

/-- The wheels formula in the notation of marked open diagrams: the wheels element `Ω` is the
exponential of the circle marked by the series `∑ b_m x ^ m` of the modified Bernoulli numbers,
the series of `(1 / 2) log (sinh (x / 2) / (x / 2))`. The series under the exponential in
`Jacobi.wheelsElement` has the terms of the expansion of this marked circle. -/
theorem wheelsElement_eq_exp_circle (k : Type*) [Field k] [CharZero k] :
    ∃ x : GradedCompletion (TangleSpace.degreePart k (fun _ : Unit => SiteKind.asterisk)),
      wheelsElement k = GradedCompletion.exp x ∧
      ∀ d, GradedCompletion.component _ d x =
        (({ V := Empty, E := Unit,
            glue := Sum.elim (fun x => x.1.elim) fun x => Sum.inr ((), 1 - x.2),
            glue_glue := by decide, glue_slot := by decide, glue_end := by decide,
            series := fun _ => PowerSeries.mk fun m => algebraMap ℚ k (modifiedBernoulli m) } :
          MarkedOpenDiagram k).expand : ℕ → OpenSpace k) d := by
  refine ⟨⟨PowerSeries.mk fun m => algebraMap ℚ k (modifiedBernoulli m) • wheel k m, fun m => by
    rw [PowerSeries.coeff_mk]
    exact Submodule.smul_mem _ _ (wheel_mem_degreePart k m)⟩, rfl, fun d => ?_⟩
  refine Eq.trans ?_ (expand_circle _ d).symm
  change coeff d (PowerSeries.mk fun m => algebraMap ℚ k (modifiedBernoulli m) • wheel k m) = _
  rw [coeff_mk, coeff_mk]
  split_ifs with hd
  · rw [hd, modifiedBernoulli_zero, map_zero, zero_smul]
  · rfl

end Circle

/-! ### The empty graph -/

/-- The empty graph, with no vertex and no edge. -/
abbrev emptyGraph : MarkedOpenDiagram ℚ where
  V := Empty
  E := Empty
  glue := Sum.elim (fun x => x.1.elim) fun x => x.1.elim
  glue_glue := by decide
  glue_slot := by decide
  glue_end := by decide
  series := fun e => e.elim

/-- The empty graph, with no edge to mark, stands for the empty diagram, the unit of the algebra
of open diagrams: the product of no coefficients is `1`. -/
theorem expand_empty (d : ℕ) :
    (({ V := Empty, E := Empty,
        glue := Sum.elim (fun x => x.1.elim) fun x => x.1.elim,
        glue_glue := by decide, glue_slot := by decide, glue_end := by decide,
        series := fun e => e.elim } : MarkedOpenDiagram ℚ).expand : ℕ → OpenSpace ℚ) d =
      if d = 0 then TangleSpace.of ℚ _ (TangleDiagram.empty Unit) else 0 := by
  change ∑ n ∈ (Fintype.piFinset fun _ : Empty => Finset.range (d + 1)) with
      Fintype.card Empty / 2 + ∑ e, n e = d, (∏ e : Empty, coeff (n e) (e.elim : PowerSeries ℚ)) •
        emptyGraph.term n = _
  split_ifs with hd
  · subst hd
    rw [Finset.sum_eq_single (fun e : Empty => e.elim)]
    · rw [Finset.prod_of_isEmpty, one_smul, term, dif_pos ⟨fun e => e.elim, fun w => by
        rcases w with x | ⟨e, -⟩
        · exact x.elim
        · exact e.elim⟩]
      refine TangleSpace.of_iso (TangleDiagram.Iso.of_pair (D := TangleDiagram.empty Unit)
        (Equiv.equivOfIsEmpty Empty (Empty ⊕ Σ e : Empty, Fin (Empty.elim e)))
        (Equiv.equivOfIsEmpty Empty (Σ e : Empty, Fin (Empty.elim e))) (fun x => ?_) fun _ => ?_)
      · rcases x with ⟨v, _⟩ | l
        · exact v.elim
        · exact l.elim
      · change List.Perm (Finset.univ : Finset (Σ e : Empty, Fin _)).toList ([].map _)
        rw [Finset.univ_eq_empty, Finset.toList_empty]
        exact List.Perm.refl _
    · intro n _ hne
      exact absurd (funext fun e => e.elim) hne
    · intro hnot
      refine absurd (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun e => e.elim, ?_⟩) hnot
      simp
  · refine Finset.sum_eq_zero fun n hn => absurd (Finset.mem_filter.mp hn).2 ?_
    simp only [Fintype.card_eq_zero, Finset.univ_eq_empty, Finset.sum_empty]
    omega

/-! ### The graph -/

section Graph

variable {k : Type*} [CommRing k]

/-- A trivalent graph has an even number of vertices: the half-edges at the vertices and the ends
of the edges are glued in pairs. -/
theorem even_card_V (M : MarkedOpenDiagram k) : Even (Fintype.card M.V) := by
  have h : ∑ _x : (M.V × Fin 3) ⊕ (M.E × Fin 2), (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun a _ => M.glue a) (fun _ _ => by decide) (fun a _ _ => ?_)
      (fun _ _ => Finset.mem_univ _) (fun a _ => M.glue_glue a)
    rcases a with x | ⟨e, i⟩
    · intro h
      exact M.glue_slot x x h
    · intro h
      exact (M.glue_end e i e i h).2 rfl
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  obtain ⟨r, hr⟩ := (ZMod.natCast_eq_zero_iff_even).1 h
  exact ⟨r - Fintype.card M.V - Fintype.card M.E, by omega⟩

/-- No marked open diagram has exactly one vertex. -/
theorem card_V_ne_one (M : MarkedOpenDiagram k) : Fintype.card M.V ≠ 1 := fun h => by
  have h1 := even_card_V M
  rw [h] at h1
  exact absurd h1 (by decide)

/-- A trivalent graph without circles has three half-edges at the vertices for every two ends of
edges: `3 |V| = 2 |E|`. -/
theorem three_mul_card_V (M : MarkedOpenDiagram k)
    (hM : ∀ y x, M.glue (Sum.inr y) ≠ Sum.inr x) :
    3 * Fintype.card M.V = 2 * Fintype.card M.E := by
  have h : (Finset.univ.filter fun z : (M.V × Fin 3) ⊕ (M.E × Fin 2) => z.isLeft).card =
      (Finset.univ.filter fun z : (M.V × Fin 3) ⊕ (M.E × Fin 2) => z.isRight).card := by
    refine Finset.card_nbij' M.glue M.glue ?_ ?_ (fun a _ => M.glue_glue a)
      fun a _ => M.glue_glue a
    · rintro (x | y) hz
      · cases hg : M.glue (Sum.inl x) with
        | inl x' => exact absurd hg (M.glue_slot x x')
        | inr y' => simp
      · simp at hz
    · rintro (x | y) hz
      · simp at hz
      · cases hg : M.glue (Sum.inr y) with
        | inl x' => simp
        | inr y' => exact absurd hg (hM y y')
  have h1 : (Finset.univ.filter fun z : (M.V × Fin 3) ⊕ (M.E × Fin 2) => z.isLeft).card =
      Fintype.card (M.V × Fin 3) := by
    rw [Finset.card_filter, Fintype.sum_sum_type]
    simp
  have h2 : (Finset.univ.filter fun z : (M.V × Fin 3) ⊕ (M.E × Fin 2) => z.isRight).card =
      Fintype.card (M.E × Fin 2) := by
    rw [Finset.card_filter, Fintype.sum_sum_type]
    simp
  rw [h1, h2, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  omega

/-- The expansion is linear in the mark of each edge: multiplying the series of one edge by a
scalar multiplies the series of open diagrams by this scalar. -/
theorem expand_update_series_smul (M : MarkedOpenDiagram k) (e : M.E) (c : k) :
    ({ M with series := Function.update M.series e (c • M.series e) } :
      MarkedOpenDiagram k).expand = c • M.expand := by
  refine Subtype.ext (funext fun d => ?_)
  have h1 : (({ M with series := Function.update M.series e (c • M.series e) } :
      MarkedOpenDiagram k).expand : ℕ → OpenSpace k) d =
      ∑ n ∈ (Fintype.piFinset fun _ : M.E => Finset.range (d + 1)) with
        Fintype.card M.V / 2 + ∑ e, n e = d,
        (∏ e', coeff (n e') (Function.update M.series e (c • M.series e) e')) • M.term n := rfl
  have h2 : (M.expand : ℕ → OpenSpace k) d =
      ∑ n ∈ (Fintype.piFinset fun _ : M.E => Finset.range (d + 1)) with
        Fintype.card M.V / 2 + ∑ e, n e = d, (∏ e', coeff (n e') (M.series e')) • M.term n := rfl
  rw [h1, Submodule.coe_smul, Pi.smul_apply, h2, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [smul_smul]
  congr 1
  rw [Fintype.prod_eq_mul_prod_compl (M := k) e
      (fun e' => coeff (n e') (Function.update M.series e (c • M.series e) e')),
    Fintype.prod_eq_mul_prod_compl (M := k) e (fun e' => coeff (n e') (M.series e')),
    Function.update_self, map_smul, smul_eq_mul, mul_assoc]
  refine congrArg (fun y => c * (coeff (n e) (M.series e) * y))
    (Finset.prod_congr rfl fun e' he' => ?_)
  rw [Function.update_of_ne (by simpa using he')]

/-- The expansion is additive in the mark of each edge: when the mark of one edge is a sum of two
series, the marked graph stands for the sum of the two series of open diagrams. With
`expand_update_series_smul`, the expansion is linear in each mark. -/
theorem expand_update_series_add (M : MarkedOpenDiagram k) (e : M.E) (f g : PowerSeries k) :
    ({ M with series := Function.update M.series e (f + g) } : MarkedOpenDiagram k).expand =
      ({ M with series := Function.update M.series e f } : MarkedOpenDiagram k).expand +
        ({ M with series := Function.update M.series e g } : MarkedOpenDiagram k).expand := by
  refine Subtype.ext (funext fun d => ?_)
  have h (f : PowerSeries k) : (({ M with series := Function.update M.series e f } :
      MarkedOpenDiagram k).expand : ℕ → OpenSpace k) d =
      ∑ n ∈ (Fintype.piFinset fun _ : M.E => Finset.range (d + 1)) with
        Fintype.card M.V / 2 + ∑ e, n e = d,
        (∏ e', coeff (n e') (Function.update M.series e f e')) • M.term n := rfl
  rw [Submodule.coe_add, Pi.add_apply, h, h, h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← add_smul]
  congr 1
  rw [Fintype.prod_eq_mul_prod_compl (M := k) e
      (fun e' => coeff (n e') (Function.update M.series e (f + g) e')),
    Fintype.prod_eq_mul_prod_compl (M := k) e
      (fun e' => coeff (n e') (Function.update M.series e f e')),
    Fintype.prod_eq_mul_prod_compl (M := k) e
      (fun e' => coeff (n e') (Function.update M.series e g e')),
    Function.update_self, Function.update_self, Function.update_self, map_add, add_mul]
  have h3 (f' : PowerSeries k) : ∏ e' ∈ {e}ᶜ, coeff (n e') (Function.update M.series e f' e') =
      ∏ e' ∈ {e}ᶜ, coeff (n e') (M.series e') :=
    Finset.prod_congr rfl fun e' he' => by rw [Function.update_of_ne (by simpa using he')]
  rw [h3, h3, h3]

/-- Edges marked by monomials: the graph whose edge `e` is marked by `x ^ m e` stands for the
single graph with `m e` legs attached along each edge `e`, in its degree. -/
theorem expand_monomial (M : MarkedOpenDiagram k) (m : M.E → ℕ)
    (hM : ∀ e, M.series e = X ^ m e) (d : ℕ) :
    (M.expand : ℕ → OpenSpace k) d =
      if Fintype.card M.V / 2 + ∑ e, m e = d then M.term m else 0 := by
  change ∑ n ∈ (Fintype.piFinset fun _ : M.E => Finset.range (d + 1)) with
      Fintype.card M.V / 2 + ∑ e, n e = d, (∏ e, coeff (n e) (M.series e)) • M.term n = _
  have hzero : ∀ n : M.E → ℕ, n ≠ m → (∏ e, coeff (n e) (M.series e)) • M.term n = 0 := by
    intro n hne
    obtain ⟨e, he⟩ : ∃ e, n e ≠ m e := by
      by_contra hcon
      exact hne (funext fun e => not_not.mp fun h => hcon ⟨e, h⟩)
    rw [Finset.prod_eq_zero (Finset.mem_univ e) (by rw [hM, coeff_X_pow, if_neg he]), zero_smul]
  split_ifs with hd
  · rw [Finset.sum_eq_single m (fun n _ hne => hzero n hne)]
    · rw [Finset.prod_eq_one fun e _ => by rw [hM, coeff_X_pow_self], one_smul]
    · intro hnot
      refine absurd (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun e => ?_, hd⟩) hnot
      have h1 : m e ≤ ∑ e, m e :=
        Finset.single_le_sum (fun i _ => Nat.zero_le (m i)) (Finset.mem_univ e)
      exact Finset.mem_range.mpr (by omega)
  · exact Finset.sum_eq_zero fun n hn =>
      hzero n fun h => hd (h ▸ (Finset.mem_filter.mp hn).2)

end Graph

/-! ### The theta graph and the side of a mark -/

/-- The theta graph marked by the series `f`: two vertices joined by three edges, the edge `j`
running from slot `j` of the vertex `0` to slot `j` of the vertex `1`. -/
abbrev theta (f : Fin 3 → PowerSeries ℚ) : MarkedOpenDiagram ℚ where
  V := Fin 2
  E := Fin 3
  glue := Sum.elim (fun x => Sum.inr (x.2, x.1)) fun y => Sum.inl (y.2, y.1)
  glue_glue := by decide
  glue_slot := by decide
  glue_end := by decide
  series := f

/-- The theta graph with the two ends of the edge `0` exchanged: the same graph with the same
marks, the mark of the edge `0` being on the other side. -/
abbrev thetaFlip (f : Fin 3 → PowerSeries ℚ) : MarkedOpenDiagram ℚ where
  V := Fin 2
  E := Fin 3
  glue := Sum.elim (fun x => Sum.inr (x.2, if x.2 = 0 then 1 - x.1 else x.1))
    fun y => Sum.inl (if y.1 = 0 then 1 - y.2 else y.2, y.1)
  glue_glue := by decide
  glue_slot := by decide
  glue_end := by decide
  series := f

/-- The new vertex on the edge `0` of the theta graph with one leg on each of the edges `0`
and `1`. -/
abbrev thetaVertex : Σ e : Fin 3, Fin (![1, 1, 0] e) := ⟨0, ⟨0, Nat.one_pos⟩⟩

/-- The side of a mark: at the new vertex of an edge with one leg the cyclic order is the leg,
then the piece towards the end `1`, then the piece towards the end `0`, so that with
counterclockwise orders the leg is on the right of the edge run from its end `0` to its end
`1`. -/
theorem attachFun_single_leg {k : Type*} [CommRing k] (M : MarkedOpenDiagram k) (n : M.E → ℕ)
    (e : M.E) (he : n e = 1) {x y : M.V × Fin 3} (hx : M.glue (Sum.inr (e, 0)) = Sum.inl x)
    (hy : M.glue (Sum.inr (e, 1)) = Sum.inl y) :
    let p : Σ e : M.E, Fin (n e) := ⟨e, ⟨0, by omega⟩⟩
    attachFun M.glue n (Sum.inl (Sum.inr p, 0)) = Sum.inr p ∧
      attachFun M.glue n (Sum.inl (Sum.inr p, 1)) = Sum.inl (Sum.inl y.1, y.2) ∧
      attachFun M.glue n (Sum.inl (Sum.inr p, 2)) = Sum.inl (Sum.inl x.1, x.2) := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [attachFun, he, across_of_slot hy]
  · simp [attachFun, across_of_slot hx]

/-- On the theta graph the new vertex on the edge `0` has in its cyclic order, after the leg, the
piece to the vertex `1` and then the piece to the vertex `0`. -/
theorem attach_theta_side (f : Fin 3 → PowerSeries ℚ) :
    ((theta f).attachGraph ![1, 1, 0]).pair (Sum.inl (Sum.inr thetaVertex, 1)) =
        Sum.inl (Sum.inl 1, 0) ∧
      ((theta f).attachGraph ![1, 1, 0]).pair (Sum.inl (Sum.inr thetaVertex, 2)) =
        Sum.inl (Sum.inl 0, 0) :=
  ⟨rfl, rfl⟩

/-- A graph with vertices that receives no leg is no open diagram: the theta graph marked by `1`
on all three edges stands for zero. -/
theorem expand_theta_one : (theta ![1, 1, 1]).expand = 0 := by
  refine Subtype.ext (funext fun d => ?_)
  have h1 : ∀ e : Fin 3, (![1, 1, 1] : Fin 3 → PowerSeries ℚ) e = X ^ (0 : ℕ) := fun e => by
    fin_cases e <;> simp
  rw [expand_monomial (theta ![1, 1, 1]) (fun _ => 0) h1 d, term, dif_neg, ite_self]
  · rfl
  · rintro ⟨-, h⟩
    obtain ⟨⟨e, i⟩, -⟩ := h (Sum.inl (0 : Fin 2))
    exact i.elim0

/-- Exchanging the two ends of the edge `0` of the theta graph reverses the cyclic order at the
new vertex on this edge: its leg passes to the other side. -/
theorem attachFun_thetaFlip : ∀ x : HalfEdge (Fin 2 ⊕ Σ e : Fin 3, Fin (![1, 1, 0] e))
      (Σ e : Fin 3, Fin (![1, 1, 0] e)),
    attachFun (Sum.elim (fun x => Sum.inr (x.2, if x.2 = 0 then 1 - x.1 else x.1))
      (fun y => Sum.inl (if y.1 = 0 then 1 - y.2 else y.2, y.1)) :
        (Fin 2 × Fin 3) ⊕ (Fin 3 × Fin 2) → (Fin 2 × Fin 3) ⊕ (Fin 3 × Fin 2)) ![1, 1, 0] x =
      Equiv.swap (Sum.inl (Sum.inr thetaVertex, 1)) (Sum.inl (Sum.inr thetaVertex, 2))
        (attachFun (Sum.elim (fun x => Sum.inr (x.2, x.1)) (fun y => Sum.inl (y.2, y.1)) :
          (Fin 2 × Fin 3) ⊕ (Fin 3 × Fin 2) → (Fin 2 × Fin 3) ⊕ (Fin 3 × Fin 2)) ![1, 1, 0]
          (Equiv.swap (Sum.inl (Sum.inr thetaVertex, 1)) (Sum.inl (Sum.inr thetaVertex, 2))
            x)) := by
  decide

/-- The theta graph with one leg on each of the edges `0` and `1` is an open diagram. -/
theorem hasLegs_theta (f : Fin 3 → PowerSeries ℚ) : (theta f).HasLegs ![1, 1, 0] := by
  refine ⟨fun e h => absurd h Sum.inl_ne_inr, ?_⟩
  rintro (v | ⟨e, i⟩)
  · refine ⟨thetaVertex, Relation.ReflTransGen.tail (Relation.ReflTransGen.single
      ⟨Sum.inl (Sum.inl v, 0), rfl, ?_⟩) ⟨Sum.inl (Sum.inr thetaVertex, 0), rfl, rfl⟩⟩
    fin_cases v <;> rfl
  · exact ⟨⟨e, i⟩, Relation.ReflTransGen.single ⟨Sum.inl (Sum.inr ⟨e, i⟩, 0), rfl, rfl⟩⟩

/-- So is the theta graph with the ends of the edge `0` exchanged. -/
theorem hasLegs_thetaFlip (f : Fin 3 → PowerSeries ℚ) : (thetaFlip f).HasLegs ![1, 1, 0] := by
  refine ⟨fun e h => absurd h Sum.inl_ne_inr, ?_⟩
  rintro (v | ⟨e, i⟩)
  · refine ⟨thetaVertex, Relation.ReflTransGen.tail (Relation.ReflTransGen.single
      ⟨Sum.inl (Sum.inl v, 0), rfl, ?_⟩) ⟨Sum.inl (Sum.inr thetaVertex, 0), rfl, rfl⟩⟩
    fin_cases v <;> rfl
  · exact ⟨⟨e, i⟩, Relation.ReflTransGen.single ⟨Sum.inl (Sum.inr ⟨e, i⟩, 0), rfl, rfl⟩⟩

/-- Moving the mark of the edge `0` to the other side changes the sign of the theta graph with
one leg on each of the edges `0` and `1`: by the antisymmetry relation a leg on the other side
of an edge costs a sign. -/
theorem term_thetaFlip (f : Fin 3 → PowerSeries ℚ) :
    (thetaFlip f).term ![1, 1, 0] = -(theta f).term ![1, 1, 0] := by
  rw [term, term, dif_pos (hasLegs_thetaFlip f), dif_pos (hasLegs_theta f),
    ← TangleSpace.of_swapSlots (k := ℚ) (κ := fun _ : Unit => SiteKind.asterisk)
      ((theta f).attach ![1, 1, 0] (hasLegs_theta f)) (Sum.inr thetaVertex)
      (i := 1) (j := 2) (by decide)]
  refine TangleSpace.of_iso (TangleDiagram.Iso.of_pair (Equiv.refl _) (Equiv.refl _) (fun x => ?_)
    fun s => List.Perm.of_eq (List.map_id _).symm)
  have hx : ∀ y : HalfEdge (Fin 2 ⊕ Σ e : Fin 3, Fin (![1, 1, 0] e))
      (Σ e : Fin 3, Fin (![1, 1, 0] e)),
      TangleDiagram.halfEdgeEquiv (Equiv.refl _) (Equiv.refl _) y = y := fun y => by
    rw [TangleDiagram.halfEdgeEquiv_refl]
    rfl
  exact (congrArg _ (hx x)).trans ((attachFun_thetaFlip x).trans (hx _).symm)

/-- The edge of the theta graph with one leg on each of the edges `0` and `1` to which a
half-edge belongs: the legs are the edges `0`, `1`, the two pieces of the edge `0` are `2`, `3`,
those of the edge `1` are `4`, `5`, and the edge `2` is `6`. -/
def thetaEdge : HalfEdge (Fin 2 ⊕ Σ e : Fin 3, Fin (![1, 1, 0] e))
    (Σ e : Fin 3, Fin (![1, 1, 0] e)) → Fin 7
  | Sum.inr l => ![0, 1, 0] l.1
  | Sum.inl (Sum.inl v, j) => ![![2, 4, 6], ![3, 5, 6]] v j
  | Sum.inl (Sum.inr p, j) => ![![0, 3, 2], ![1, 5, 4], ![0, 0, 0]] p.1 j

/-- Every edge of the theta graph with two legs has a half-edge. -/
theorem thetaEdge_surjective : Function.Surjective thetaEdge := by decide

set_option synthInstance.maxSize 1024 in
/-- Two half-edges of the theta graph with two legs lie on the same edge exactly when they are
equal or partners. -/
theorem thetaEdge_eq_iff : ∀ x y : HalfEdge (Fin 2 ⊕ Σ e : Fin 3, Fin (![1, 1, 0] e))
      (Σ e : Fin 3, Fin (![1, 1, 0] e)),
    thetaEdge x = thetaEdge y ↔ y = x ∨ y = attachFun (Sum.elim (fun x => Sum.inr (x.2, x.1))
      (fun y => Sum.inl (y.2, y.1)) : (Fin 2 × Fin 3) ⊕ (Fin 3 × Fin 2) →
        (Fin 2 × Fin 3) ⊕ (Fin 3 × Fin 2)) ![1, 1, 0] x := by
  decide

/-- The state sum of the theta graph with one leg on each of the edges `0` and `1` for the
structure constants of the cross product, both legs carrying the colour `0`, is `2`. -/
theorem stateSum_theta (f : Fin 3 → PowerSeries ℚ) :
    ((theta f).attachGraph ![1, 1, 0]).stateSum epsilonInt (fun _ => 0) = 2 := by
  rw [stateSum_eq_sum_comp epsilonInt _ _ thetaEdge thetaEdge_surjective thetaEdge_eq_iff]
  simp only [sum_fin_succ_fun, sum_fin_zero_fun]
  decide

/-- The theta graph with one leg on each of the edges `0` and `1` is not zero in the space of
open diagrams: the weight system of the cross product, with every leg evaluated on a unit
vector, takes the value `2` on it. -/
theorem term_theta_ne_zero (f : Fin 3 → PowerSeries ℚ) : (theta f).term ![1, 1, 0] ≠ 0 := by
  intro h
  rw [term, dif_pos (hasLegs_theta f)] at h
  have h2 := congrArg (so3Open ℚ ![1, 0, 0]) h
  rw [so3Open_of_intCast, map_zero, Finset.sum_eq_single (fun _ => (0 : Fin 3))] at h2
  · have h3 : ((theta f).attach ![1, 1, 0] (hasLegs_theta f)).graph.stateSum epsilonInt
        (fun _ => 0) = 2 := stateSum_theta f
    rw [h3] at h2
    simp at h2
  · intro c _ hc
    obtain ⟨l, hl⟩ : ∃ l, c l ≠ 0 := by
      by_contra hcon
      exact hc (funext fun l => not_not.mp fun h => hcon ⟨l, h⟩)
    refine mul_eq_zero_of_right _ (List.prod_eq_zero (List.mem_map.mpr
      ⟨l, Finset.mem_toList.mpr (Finset.mem_univ l), ?_⟩))
    generalize c l = a at hl
    fin_cases a
    · exact absurd rfl hl
    · rfl
    · rfl
  · exact fun hnot => absurd (Finset.mem_univ _) hnot

/-- The marks of the theta graph with the edges `0` and `1` marked by `x` and the edge `2`
marked by `1`. -/
theorem theta_series (e : Fin 3) :
    (![X, X, 1] : Fin 3 → PowerSeries ℚ) e = X ^ (![1, 1, 0] : Fin 3 → ℕ) e := by
  fin_cases e <;> simp

/-- The theta graph whose edges `0` and `1` are marked by `x` and whose third edge is marked
by `1` stands for a single open diagram of degree `3`, the theta graph with a leg on each of the
first two edges, and this open diagram is not zero. -/
theorem expand_theta_three_ne_zero :
    ((theta ![X, X, 1]).expand : ℕ → OpenSpace ℚ) 3 ≠ 0 := by
  rw [expand_monomial (theta ![X, X, 1]) ![1, 1, 0] theta_series 3, if_pos (by decide)]
  exact term_theta_ne_zero _

/-- The side of a mark is part of the data: moving the mark `x` of the edge `0` of the theta
graph to the other side of the edge changes the sign of the series of open diagrams that the
marked graph stands for, and by `expand_theta_three_ne_zero` this series is not zero. -/
theorem expand_thetaFlip :
    (thetaFlip ![X, X, 1]).expand = -(theta ![X, X, 1]).expand := by
  refine Subtype.ext (funext fun d => ?_)
  rw [Submodule.coe_neg, Pi.neg_apply, expand_monomial (thetaFlip ![X, X, 1]) ![1, 1, 0]
    theta_series d, expand_monomial (theta ![X, X, 1]) ![1, 1, 0] theta_series d]
  split_ifs
  · exact term_thetaFlip _
  · exact neg_zero.symm

end MarkedOpenDiagramTest

end Jacobi

end
