import Canon.Bordism.Higher.BoxBordismFamily
import Canon.Bordism.Higher.BoxBordism
import Canon.Bordism.Higher.PBordSimplex.Sanity
import Canon.Lemmas.Bordism.Higher.Box
import Canon.Lemmas.Bordism.Higher.Cap
import Canon.Lemmas.Bordism.Higher.SlidingInterval
import Canon.Lemmas.Bordism.Higher.Trivialisation
import Canon.Bordism.Higher.SpatialOperator
import Mathlib.Tactic.NormNum

/-!
# Tests for the families of bordisms embedded in boxes

* The families are exactly the simplices of the space of embedded bordisms: every simplex
  satisfies the condition of triviality away from the standard simplex, and the data determine
  the simplex. Over the one-point simplex they are the pairs embedded in a box.
* Examples: the cap of Example 5.2 of the source as a `0`-simplex and, constant in the
  parameter, as a simplex of every dimension; the square `(t, t + 1) × (0, 1)` sliding along the
  first of two box directions; the empty family over a sliding interval.
* Non-examples: a manifold that leaves its moving boxes; one that is not closed in its box; a point
  that runs off to infinity with the parameter; a point inside an interval, where it is not cut
  transversally; a manifold of the wrong dimension; intervals that jump with the parameter;
  intervals with empty interior; a member that exists on one side of the standard simplex only.
-/

namespace HigherBord

namespace BoxBordismFamilySanity

open scoped ContDiff

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-! ### The simplices of the space of embedded bordisms -/

/-- Every simplex of the space of embedded bordisms is a family of bordisms embedded in boxes:
it is trivial away from the standard simplex. -/
theorem isBoxBordismFamily_simplex (σ : PBordSimplex r n d k l) :
    IsBoxBordismFamily r n
      (fun s i => ((fun j => (σ.I i).a j s), (fun j => (σ.I i).b j s))) σ.M := by
  refine ⟨⟨σ, fun _ _ => rfl, rfl⟩, ?_⟩
  obtain ⟨Θ, Ψ, hΘ, hΨ, hinv, hsΘ, hsΨ⟩ := σ.exists_trivialization (ExtSimplex.vertex 0)
  refine ⟨{y | (y.1, y.2, ExtSimplex.vertex 0) ∈ σ.M}, Θ, Ψ, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, ⟨hx, hs⟩, rfl⟩
    obtain ⟨y, hy, he⟩ := hΘ ⟨x, hx, rfl⟩
    have h : y.2.2 = x.2.2 := by
      apply Subtype.ext
      exact (congrArg (fun e : Ambient r d l => e.2.2) he).trans (hsΘ _ ⟨x, hx, rfl⟩).2
    exact ⟨y, ⟨hy, h ▸ hs⟩, he⟩
  · rintro _ ⟨x, ⟨hx, hs⟩, rfl⟩
    obtain ⟨y, hy, he⟩ := hΨ ⟨x, hx, rfl⟩
    have h : y.2.2 = x.2.2 := by
      apply Subtype.ext
      exact (congrArg (fun e : Ambient r d l => e.2.2) he).trans (hsΨ _ ⟨x, hx, rfl⟩).2
    exact ⟨y, ⟨hy, h ▸ hs⟩, he⟩
  · exact hinv.mono (Set.image_mono fun x hx => hx.1) (Set.image_mono fun x hx => hx.1)
  · exact fun e he => hsΘ e (Set.image_mono (fun x hx => hx.1) he)
  · exact fun e he => hsΨ e (Set.image_mono (fun x hx => hx.1) he)

/-- The data of a family determine exactly one simplex, and every simplex gives a family. -/
theorem isBoxBordismFamily_iff
    (I : ExtSimplex l → ∀ i : Fin d, (Fin (k i + 1) → ℝ) × (Fin (k i + 1) → ℝ))
    (M : Set (Total r d l)) :
    IsBoxBordismFamily r n I M ↔ ∃! σ : PBordSimplex r n d k l,
      (∀ i s, ((fun j => (σ.I i).a j s), (fun j => (σ.I i).b j s)) = I s i) ∧ σ.M = M := by
  constructor
  · rintro ⟨⟨σ, hI, hM⟩, -⟩
    refine ⟨σ, ⟨hI, hM⟩, fun τ hτ => PBordSimplex.ext (funext fun i => ?_) (hτ.2.trans hM.symm)⟩
    have h := fun s => (hτ.1 i s).trans (hI i s).symm
    exact IntSimplex.ext
      (funext fun j => funext fun s => congrFun (congrArg Prod.fst (h s)) j)
      (funext fun j => funext fun s => congrFun (congrArg Prod.snd (h s)) j)
  · rintro ⟨σ, ⟨hI, rfl⟩, -⟩
    have h : I = fun s i => ((fun j => (σ.I i).a j s), (fun j => (σ.I i).b j s)) :=
      funext fun s => funext fun i => (hI i s).symm
    exact h ▸ isBoxBordismFamily_simplex σ

/-- Over the one-point extended simplex the families are the pairs embedded in a box, that is
the `0`-simplices of Definition 5.1 of the source. -/
theorem isBoxBordismFamily_zero_iff
    (I : ∀ i : Fin d, (Fin (k i + 1) → ℝ) × (Fin (k i + 1) → ℝ))
    (M : Set ((Fin r → ℝ) × (Fin d → ℝ))) :
    IsBoxBordismFamily r n (fun _ : ExtSimplex 0 => I) {x | (x.1, x.2.1) ∈ M} ↔
      IsBoxBordism r n I M := by
  rw [isBoxBordismFamily_iff]
  refine ⟨fun ⟨σ, h, _⟩ => ⟨σ, h⟩, fun ⟨σ, hI, hM⟩ => ?_⟩
  exact ⟨σ, ⟨hI, hM⟩, fun τ hτ => PBordSimplex.ext (funext fun i => IntSimplex.ext
    (funext fun j => funext fun s => (congrFun (congrArg Prod.fst (hτ.1 i s)) j).trans
      (congrFun (congrArg Prod.fst (hI i s)) j).symm)
    (funext fun j => funext fun s => (congrFun (congrArg Prod.snd (hτ.1 i s)) j).trans
      (congrFun (congrArg Prod.snd (hI i s)) j).symm)) (hτ.2.trans hM.symm)⟩

/-! ### Examples -/

/-- The cap of Example 5.2 of the source, held constant over `|Δ^l|_e`, is an `l`-simplex of the
level `3` of the space of `1`-dimensional bordisms embedded in `ℝ × ℝ`. For `l = 0` it is the
`0`-simplex of that example. -/
theorem isBoxBordismFamily_cap (l : ℕ) :
    IsBoxBordismFamily 1 1 (k := fun _ : Fin 1 => 3)
      (fun _ : ExtSimplex l => fun _ =>
        ((![0, 2, 4, 6] : Fin 4 → ℝ), (![1, 3, 5, 7] : Fin 4 → ℝ)))
      {x | x.2.1 0 = 3 / 2 - x.1 0 ^ 2 ∧ 0 < x.2.1 0} := by
  obtain ⟨σ, hI, hM⟩ := PBordSimplex.exists_cap
  have h := isBoxBordismFamily_simplex
    (σ.spatialOperator (OrderHom.const (Fin (l + 1)) (0 : Fin 1)))
  simpa [PBordSimplex.spatialOperator, hI, hM, capIntervals, capSet] using h

/-- In two box directions: the square `(t, t + 1) × (0, 1)`, sliding along the first direction
as `t` runs through `|Δ^1|_e`, is a `1`-simplex of the space of `2`-dimensional bordisms. -/
theorem isBoxBordismFamily_sliding_square :
    IsBoxBordismFamily 0 2 (k := fun _ : Fin 2 => 0)
      (fun (s : ExtSimplex 1) (i : Fin 2) =>
        if i = 0 then ((fun _ => s.1 1), (fun _ => s.1 1 + 1)) else ((fun _ => 0), (fun _ => 1)))
      {x | (x.2.2.1 1 < x.2.1 0 ∧ x.2.1 0 < x.2.2.1 1 + 1) ∧ 0 < x.2.1 1 ∧ x.2.1 1 < 1} := by
  have h := isBoxBordismFamily_simplex (PBordSimplex.box (k := fun _ : Fin 2 => 0)
    ![IntSimplex.sliding, IntSimplex.const 0 1 0 1 one_pos])
  convert h using 1
  · funext s i
    fin_cases i <;> rfl
  · ext x
    exact ⟨fun ⟨h0, h1⟩ i => by fin_cases i <;> assumption, fun h => ⟨h 0, h 1⟩⟩

/-- The empty family over the sliding interval `[t, t + 1]` is a `1`-simplex in every dimension
and every ambient space. -/
theorem isBoxBordismFamily_empty (r n : ℕ) :
    IsBoxBordismFamily r n (k := fun _ : Fin 1 => 0)
      (fun (s : ExtSimplex 1) _ => ((fun _ => s.1 1), (fun _ => s.1 1 + 1))) ∅ :=
  isBoxBordismFamily_simplex (PBordSimplex.empty r n fun _ => IntSimplex.sliding)

/-! ### Non-examples -/

/-- The manifold lies over the boxes of the intervals at its own parameter: the constant
interval `(0, 1)` is no family over the sliding intervals `[t, t + 1]`. -/
theorem not_isBoxBordismFamily_left_behind :
    ¬ IsBoxBordismFamily 0 1 (k := fun _ : Fin 1 => 0)
      (fun (s : ExtSimplex 1) _ => ((fun _ => s.1 1), (fun _ => s.1 1 + 1)))
      {x | 0 < x.2.1 0 ∧ x.2.1 0 < 1} := by
  rintro ⟨⟨σ, hI, hM⟩, -⟩
  have hx : (((fun i => i.elim0), (fun _ => 1 / 2), ExtSimplex.vertex 1) : Total 0 1 1) ∈ σ.M := by
    rw [hM]
    exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  have h := (σ.subset_box _ hx 0).1
  have ha : (σ.I 0).a 0 (ExtSimplex.vertex 1) = (ExtSimplex.vertex (l := 1) 1).1 1 :=
    congrFun (congrArg Prod.fst (hI 0 (ExtSimplex.vertex 1))) 0
  change (σ.I 0).a 0 (ExtSimplex.vertex 1) < 1 / 2 at h
  rw [ha] at h
  simp [ExtSimplex.vertex] at h
  norm_num at h

/-- The manifold is closed in the box, and compact over compact parts of it: the half `(0, 1/2)`
of the interval is no bordism in the box `(0, 1)`. -/
theorem not_isBoxBordismFamily_half :
    ¬ IsBoxBordismFamily 0 1 (k := fun _ : Fin 1 => 0)
      (fun (_ : ExtSimplex 0) _ => ((fun _ => 0), (fun _ => 1)))
      {x | 0 < x.2.1 0 ∧ x.2.1 0 < 1 / 2} := by
  rintro ⟨⟨σ, hI, hM⟩, -⟩
  have ha : (σ.I 0).a 0 (ExtSimplex.vertex 0) = 0 :=
    congrFun (congrArg Prod.fst (hI 0 (ExtSimplex.vertex 0))) 0
  have hb : (σ.I 0).b 0 (ExtSimplex.vertex 0) = 1 :=
    congrFun (congrArg Prod.snd (hI 0 (ExtSimplex.vertex 0))) 0
  let p : ℝ → Total 0 1 0 := fun t => (0, fun _ => t, ExtSimplex.vertex 0)
  have hp : Continuous p := by fun_prop
  have hcl : p (1 / 2) ∈ closure σ.M := by
    rw [hM]
    refine map_mem_closure hp (s := Set.Ioo 0 (1 / 2)) ?_ fun t ht => ht
    rw [closure_Ioo (by norm_num)]
    exact ⟨by norm_num, le_rfl⟩
  have h := σ.isClosed _ hcl fun i => by
    rw [Fin.fin_one_eq_zero i]
    change (σ.I 0).a 0 (ExtSimplex.vertex 0) < 1 / 2 ∧ 1 / 2 < (σ.I 0).b 0 (ExtSimplex.vertex 0)
    rw [ha, hb]
    norm_num
  rw [hM] at h
  exact lt_irrefl _ h.2

/-- The manifolds stay in a bounded part of `V`: the point `t ∈ ℝ` over the parameter
`t ∈ |Δ^1|_e` is no family. -/
theorem not_isBoxBordismFamily_runaway :
    ¬ IsBoxBordismFamily 1 0 (k := fun i : Fin 0 => i.elim0)
      (fun (_ : ExtSimplex 1) i => i.elim0) {x | x.1 0 = x.2.2.1 1} :=
  fun ⟨⟨σ, _, hM⟩, _⟩ => PBordSimplexSanity.not_exists_runaway ⟨σ, hM⟩

/-- The manifold is cut transversally over the intervals: a point inside the interval `[0, 1]` is
no bordism. -/
theorem not_isBoxBordismFamily_point :
    ¬ IsBoxBordismFamily 0 0 (k := fun _ : Fin 1 => 0)
      (fun (_ : ExtSimplex 0) _ => ((fun _ => 0), (fun _ => 1))) {x | x.2.1 0 = 1 / 2} := by
  rintro ⟨⟨σ, hI, hM⟩, -⟩
  have ha : (σ.I 0).a 0 (ExtSimplex.vertex 0) = 0 :=
    congrFun (congrArg Prod.fst (hI 0 (ExtSimplex.vertex 0))) 0
  have hb : (σ.I 0).b 0 (ExtSimplex.vertex 0) = 1 :=
    congrFun (congrArg Prod.snd (hI 0 (ExtSimplex.vertex 0))) 0
  exact PBordSimplexSanity.not_point_in_interval σ hM 0 (ExtSimplex.vertex 0)
    ⟨by rw [ha]; norm_num, by rw [hb]; norm_num⟩

/-- The members have the dimension `n`: the interval `(0, 1)` is no bordism of dimension zero. -/
theorem not_isBoxBordismFamily_dimension :
    ¬ IsBoxBordismFamily 0 0 (k := fun _ : Fin 1 => 0)
      (fun (_ : ExtSimplex 0) _ => ((fun _ => 0), (fun _ => 1)))
      {x | 0 < x.2.1 0 ∧ x.2.1 0 < 1} := by
  rintro ⟨⟨σ, -, hM⟩, -⟩
  have hx : ((0, fun _ => 1 / 2, ExtSimplex.vertex 0) : Total 0 1 0) ∈ σ.M := by
    rw [hM]
    exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  rw [PBordSimplexSanity.eq_empty_of_lt σ one_pos] at hx
  exact hx

/-- The intervals depend smoothly on the parameter: intervals that jump do not form a family,
even without a manifold. -/
theorem not_isBoxBordismFamily_jump :
    ¬ IsBoxBordismFamily 0 0 (k := fun _ : Fin 1 => 0)
      (fun (s : ExtSimplex 1) _ =>
        ((fun _ => if s.1 1 ≤ 0 then 0 else 1), (fun _ => 2))) ∅ := by
  rintro ⟨⟨σ, hI, -⟩, -⟩
  have hcont : Continuous ((σ.I 0).a 0) := by
    obtain ⟨G, hG, hGa⟩ := (σ.I 0).smooth_a 0
    rw [show (σ.I 0).a 0 = fun s : ExtSimplex 1 => G s.1 from funext fun s => (hGa s).symm]
    exact hG.continuous.comp continuous_subtype_val
  let p : ℝ → ExtSimplex 1 := fun t => ⟨![1 - t, t], by simp⟩
  have hp : Continuous p := Continuous.subtype_mk (by fun_prop) _
  have h := hcont.comp hp
  have ha : (σ.I 0).a 0 ∘ p = fun t : ℝ => if t ≤ 0 then (0 : ℝ) else 1 := by
    funext t
    exact congrFun (congrArg Prod.fst (hI 0 (p t))) 0
  rw [ha] at h
  have h0 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h1 : Filter.Tendsto (fun t : ℝ => if t ≤ 0 then (0 : ℝ) else 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t (ht : (0 : ℝ) < t) =>
      (if_neg (not_le.2 ht)).symm)
  exact absurd (tendsto_nhds_unique h0 h1) (by simp)

/-- The intervals have non-empty interior at every parameter: `[0, t]` is no family. -/
theorem not_isBoxBordismFamily_collapsed :
    ¬ IsBoxBordismFamily 0 0 (k := fun _ : Fin 1 => 0)
      (fun (s : ExtSimplex 1) _ => ((fun _ => 0), (fun _ => s.1 1))) ∅ := by
  rintro ⟨⟨σ, hI, -⟩, -⟩
  have h := (σ.I 0).lt 0 (ExtSimplex.vertex 0)
  have ha : (σ.I 0).a 0 (ExtSimplex.vertex 0) = 0 :=
    congrFun (congrArg Prod.fst (hI 0 (ExtSimplex.vertex 0))) 0
  have hb : (σ.I 0).b 0 (ExtSimplex.vertex 0) = (ExtSimplex.vertex (l := 1) 0).1 1 :=
    congrFun (congrArg Prod.snd (hI 0 (ExtSimplex.vertex 0))) 0
  rw [ha, hb] at h
  simp [ExtSimplex.vertex] at h

/-- A point that is present only on one side of the standard interval `|Δ^1|` is no family: it
is not trivial away from the standard simplex. -/
theorem not_isBoxBordismFamily_one_sided :
    ¬ IsBoxBordismFamily 0 0 (k := fun i : Fin 0 => i.elim0)
      (fun (_ : ExtSimplex 1) i => i.elim0) {x | 2 < x.2.2.1 1} := by
  rintro ⟨-, F, Θ, Ψ, hΘ, hΨ, -, -, hΨs⟩
  let z : Total 0 0 1 := (0, 0, ⟨![-2, 3], by simp; norm_num⟩)
  have hz : ∃ i, z.2.2.1 i < 0 := ⟨0, show (-2 : ℝ) < 0 by norm_num⟩
  obtain ⟨y, ⟨hy, -⟩, -⟩ := hΘ ⟨z, ⟨show (2 : ℝ) < 3 by norm_num, hz⟩, rfl⟩
  let w : Total 0 0 1 := (y.1, y.2.1, ⟨![2, -1], by simp; norm_num⟩)
  have hw : w.toAmbient ∈ Total.toAmbient '' {x : Total 0 0 1 | (x.1, x.2.1) ∈ F ∧
      ∃ i, x.2.2.1 i < 0} := ⟨w, ⟨hy, 1, show (-1 : ℝ) < 0 by norm_num⟩, rfl⟩
  obtain ⟨u, ⟨hu, -⟩, he⟩ := hΨ hw
  have h := congrArg (fun e : Ambient 0 0 1 => e.2.2 1) he
  change u.2.2.1 1 = (Ψ w.toAmbient).2.2 1 at h
  rw [(hΨs _ hw).2] at h
  change u.2.2.1 1 = -1 at h
  change (2 : ℝ) < u.2.2.1 1 at hu
  linarith

end BoxBordismFamilySanity

end HigherBord
