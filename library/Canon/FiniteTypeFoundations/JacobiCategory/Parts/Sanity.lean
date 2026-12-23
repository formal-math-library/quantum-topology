import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.PartsValues
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.Degree

/-!
# Tests for substantial diagrams and the parts of a series

Each part is tried on struts, tripods, the theta graph and disjoint unions of them, and compared
with the spans that the source uses.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

namespace JacobiCategoryPartsSanity

open DiagramSpace

universe u

variable {k : Type u} [CommRing k] {C : Type}

/-- The graph of a strut on two numbered legs. -/
def strutGraph : Diagram Empty (Fin 2) := SmallDiagram.strut.graph

/-- The series of a strut. -/
def strutSeries (x y : C) : JacobiSeries k C :=
  GradedCompletion.ofHomogeneous _ 1 ⟨strut k x y, strut_mem_degreePart x y⟩

/-- The series of a tripod. -/
def tripodSeries (col : Fin 3 → C) : JacobiSeries k C :=
  GradedCompletion.ofHomogeneous _ 2 ⟨of k Diagram.tripod col, of_mem_degreePart _ _ (by simp)⟩

/-- The series of the theta graph. -/
def thetaSeries : JacobiSeries k C :=
  GradedCompletion.ofHomogeneous _ 1
    ⟨of k Diagram.theta Empty.elim, of_mem_degreePart _ _ (by simp)⟩

/-- The series of a strut with a tripod beside it. -/
def strutTripodSeries (x y : C) (col : Fin 3 → C) : JacobiSeries k C :=
  GradedCompletion.ofHomogeneous _ (1 + 2) ⟨strut k x y * of k Diagram.tripod col,
    SetLike.mul_mem_graded (strut_mem_degreePart x y) (of_mem_degreePart _ _ (by simp))⟩

/-- A tripod with three different colours is not zero. -/
theorem tripod_ne_zero' : of ℚ Diagram.tripod (id : Fin 3 → Fin 3) ≠ 0 := by
  intro h
  have h' := congrArg (crossEval ℚ fun i a => if i = a then 1 else 0) h
  rw [map_zero, crossEval_tripod, Finset.sum_eq_single id] at h'
  · simp [epsilon, epsilonInt_zero_one_two] at h'
  · intro c _ hc
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hc
    rw [Finset.prod_eq_zero (Finset.mem_univ l) (if_neg fun e => hl e.symm), zero_mul]
  · exact fun hm => absurd (Finset.mem_univ _) hm

/-! ### Substantial diagrams -/

/-- A strut is substantial unless both of its colours are in the set. -/
theorem isSubstantial_strut :
    (¬ IsSubstantial ({0} : Set (Fin 2)) strutGraph ![0, 0]) ∧
      IsSubstantial ({0} : Set (Fin 2)) strutGraph ![0, 1] ∧
      IsSubstantial ({0} : Set (Fin 2)) strutGraph ![1, 1] := by
  simp only [strutGraph, isSubstantial_strut_iff]
  simp

/-- Two different colours of the set at the ends of a strut spoil it as well. -/
theorem not_isSubstantial_strut_two_colours :
    ¬ IsSubstantial (Set.univ : Set (Fin 2)) strutGraph ![0, 1] := by
  simp [strutGraph, isSubstantial_strut_iff]

/-- A graph whose legs all end at vertices is substantial for every set of colours. -/
theorem isSubstantial_tripod_univ (col : Fin 3 → C) :
    IsSubstantial Set.univ Diagram.tripod col :=
  DiagramSpace.isSubstantial_tripod _ col

/-- For no colour every graph is substantial. -/
theorem isSubstantial_empty {V L : Type} (G : Diagram V L) (col : L → C) :
    IsSubstantial ∅ G col :=
  fun _ _ _ h => h.1

/-- A strut beside a tripod spoils it. -/
theorem not_isSubstantial_strut_tripod :
    ¬ IsSubstantial ({0} : Set (Fin 2)) (strutGraph.sum Diagram.tripod)
      (Sum.elim ![0, 0] fun _ => 1) := fun h => by
  refine h (Sum.inl 0) (Sum.inl 1) ?_ ⟨rfl, rfl⟩
  show (strutGraph.sum Diagram.tripod).pair (Diagram.sumEquiv _ _ _ _ (Sum.inl (Sum.inr 0))) = _
  rw [Diagram.sum_pair_inl]
  rfl

/-- The span of the substantial diagrams is fixed by the projection onto them, and everything
that the projection gives lies in it. -/
theorem mem_substantialPart_iff (T : Set C) (x : DiagramSpace k C) :
    x ∈ substantialPart k T ↔ keep k (isSubstantial_stable T) x = x := by
  classical
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨n, m, G, col, hG, rfl⟩ := hy
      rw [keep_of, if_pos hG]
    | zero => exact map_zero _
    | add a b _ _ ha hb => rw [map_add, ha, hb]
    | smul r a _ ha => rw [map_smul, ha]
  · have h : (substantialPart k T).mkQ.comp (keep k (isSubstantial_stable T)) = 0 :=
      hom_ext fun n L _ _ G col => by
        rw [LinearMap.comp_apply, keep_of, LinearMap.zero_apply]
        split_ifs with hG
        · exact (Submodule.Quotient.mk_eq_zero _).mpr (of_mem_substantialPart hG)
        · exact map_zero _
    rw [← hx]
    exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun h x)

/-- A strut with both ends in the set is not in the span of the substantial diagrams. -/
theorem strut_notMem_substantialPart :
    strut ℚ (0 : Fin 2) 0 ∉ substantialPart ℚ ({0} : Set (Fin 2)) := by
  classical
  rw [mem_substantialPart_iff, keep_strut, if_neg (by simp [isSubstantial_strut_iff])]
  intro h
  have h' := congrArg (crossEval ℚ fun _ _ => 1) h
  rw [map_zero, crossEval_strut] at h'
  norm_num at h'

/-- A strut with one end outside the set is in it, and so is a tripod. -/
theorem mem_substantialPart_examples :
    strut ℚ (0 : Fin 2) 1 ∈ substantialPart ℚ ({0} : Set (Fin 2)) ∧
      of ℚ Diagram.tripod (fun _ => (0 : Fin 2)) ∈ substantialPart ℚ ({0} : Set (Fin 2)) :=
  ⟨of_mem_substantialPart (V := Empty) (L := Fin 2) (by simp [isSubstantial_strut_iff]),
    of_mem_substantialPart (DiagramSpace.isSubstantial_tripod _ _)⟩

/-- The substantial series are exactly the limits of substantial combinations: for every degree
some combination of substantial diagrams has the same terms below it. -/
theorem mem_substantial_iff_limit (T : Set C) (x : JacobiSeries k C) :
    x ∈ JacobiSeries.substantial k T ↔ ∀ N : ℕ, ∃ y ∈ substantialPart k T,
      ∀ d < N, degreeProj d y = GradedCompletion.component _ d x := by
  rw [JacobiSeries.mem_substantial]
  refine ⟨fun h N => ⟨∑ d ∈ Finset.range N, GradedCompletion.component _ d x,
    Submodule.sum_mem _ fun d _ => h d, fun d hd => ?_⟩, fun h d => ?_⟩
  · have hp : ∀ e, degreeProj d (GradedCompletion.component _ e x : DiagramSpace k C) =
        if e = d then (GradedCompletion.component _ e x : DiagramSpace k C) else 0 := fun e => by
      refine degreePart_induction (P := fun z => degreeProj d z = if e = d then z else 0)
        (GradedCompletion.component_mem e x) (by simp) (fun n L _ _ G col hn => ?_)
        (fun a b ha hb => by rw [map_add, ha, hb]; split_ifs <;> simp)
        (fun r a ha => by rw [map_smul, ha]; split_ifs <;> simp)
      rw [degreeProj_of]
      exact if_congr (by rw [Fintype.card_fin]; omega) rfl rfl
    simp only [map_sum, hp, Finset.sum_ite_eq', Finset.mem_range, hd, if_true]
  · obtain ⟨y, hy, hyd⟩ := h (d + 1)
    exact hyd d (Nat.lt_succ_self d) ▸ degreeProj_mem_substantialPart hy d

/-- The series of a strut with both ends in the set is not substantial; with one end it is. -/
theorem strutSeries_substantial :
    strutSeries (k := ℚ) (0 : Fin 2) 0 ∉ JacobiSeries.substantial ℚ ({0} : Set (Fin 2)) ∧
      strutSeries (k := ℚ) (0 : Fin 2) 1 ∈ JacobiSeries.substantial ℚ ({0} : Set (Fin 2)) := by
  refine ⟨fun h => strut_notMem_substantialPart ?_, JacobiSeries.mem_substantial.mpr fun d => ?_⟩
  · have h1 := JacobiSeries.mem_substantial.mp h 1
    rwa [strutSeries, GradedCompletion.component_ofHomogeneous_self] at h1
  · rw [strutSeries, GradedCompletion.component_ofHomogeneous]
    split_ifs
    · exact mem_substantialPart_examples.1
    · exact Submodule.zero_mem _

/-! ### The reductions -/

/-- A homogeneous element fixed by a projection gives a series fixed by it. -/
theorem series_kept {P : Condition C} (hP : P.Stable) {n : ℕ} (z : degreePart k C n)
    (h : keep k hP (z : DiagramSpace k C) = z) :
    GradedCompletion.mapL (keep k hP) (keep_mem_degreePart hP)
        (GradedCompletion.ofHomogeneous (degreePart k C) n z) =
      GradedCompletion.ofHomogeneous (degreePart k C) n z :=
  GradedCompletion.ext fun d => by
    rw [JacobiSeries.component_mapL_keep, GradedCompletion.component_ofHomogeneous, h]

/-- A homogeneous element killed by a projection gives a series killed by it. -/
theorem series_killed {P : Condition C} (hP : P.Stable) {n : ℕ} (z : degreePart k C n)
    (h : keep k hP (z : DiagramSpace k C) = 0) :
    GradedCompletion.mapL (keep k hP) (keep_mem_degreePart hP)
        (GradedCompletion.ofHomogeneous (degreePart k C) n z) = 0 :=
  GradedCompletion.ext fun d => by
    rw [JacobiSeries.component_mapL_keep, h, ite_self, map_zero]

/-- The strut beside the tripod as one graph. -/
theorem strut_mul_tripod (x y : C) (col : Fin 3 → C) :
    strut k x y * of k Diagram.tripod col =
      of k (strutGraph.sum Diagram.tripod) (Sum.elim ![x, y] col) :=
  of_mul_of strutGraph ![x, y] Diagram.tripod col

/-- The `s`-reduction keeps struts and kills tripods, the theta graph and their products with
struts. -/
theorem sPart_values (x y : C) (col : Fin 3 → C) :
    JacobiSeries.sPart k C (strutSeries x y) = strutSeries x y ∧
      JacobiSeries.sPart k C (tripodSeries col) = 0 ∧
      JacobiSeries.sPart k C thetaSeries = 0 ∧
      JacobiSeries.sPart k C (strutTripodSeries x y col) = 0 := by
  classical
  refine ⟨series_kept _ _ ?_, series_killed _ _ ?_, series_killed _ _ ?_, series_killed _ _ ?_⟩
  · exact (keep_strut _ x y).trans (if_pos (inferInstanceAs (IsEmpty Empty)))
  · exact (keep_of _ _ _).trans (if_neg (not_isEmpty_of_nonempty (Fin 1)))
  · exact (keep_of _ _ _).trans (if_neg (not_isEmpty_of_nonempty (Fin 2)))
  · exact (congrArg _ (strut_mul_tripod x y col)).trans
      ((keep_of _ _ _).trans (if_neg fun h => h.false (Sum.inr (0 : Fin 1))))

/-- The strut is not lost by the `s`-reduction. -/
theorem sPart_strut_ne_zero :
    GradedCompletion.component _ 1
      (JacobiSeries.sPart ℚ (Fin 2) (strutSeries 0 1)) ≠ 0 := by
  classical
  rw [JacobiSeries.sPart, strutSeries, JacobiSeries.component_mapL_keep, if_pos rfl, keep_strut,
    if_pos (inferInstanceAs (IsEmpty Empty))]
  intro h
  have h' := congrArg (crossEval ℚ fun _ _ => 1) h
  rw [map_zero, crossEval_strut] at h'
  norm_num at h'

/-- The `Y`-reduction keeps tripods and the theta graph and kills struts and their products with
other diagrams. -/
theorem yPart_values (x y : C) (col : Fin 3 → C) :
    JacobiSeries.yPart k C (tripodSeries col) = tripodSeries col ∧
      JacobiSeries.yPart k C thetaSeries = thetaSeries ∧
      JacobiSeries.yPart k C (strutSeries x y) = 0 ∧
      JacobiSeries.yPart k C (strutTripodSeries x y col) = 0 := by
  classical
  refine ⟨series_kept _ _ ?_, series_kept _ _ ?_, series_killed _ _ ?_, series_killed _ _ ?_⟩
  · exact (keep_of _ _ _).trans (if_pos (DiagramSpace.isSubstantial_tripod _ _))
  · exact (keep_of _ _ _).trans (if_pos fun (l : Empty) => l.elim)
  · refine (keep_strut _ x y).trans (if_neg ?_)
    simp [isSubstantial_strut_iff]
  · refine (congrArg _ (strut_mul_tripod x y col)).trans ((keep_of _ _ _).trans (if_neg fun h => ?_))
    refine h (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2)) ?_ ⟨Set.mem_univ _, Set.mem_univ _⟩
    show (strutGraph.sum Diagram.tripod).pair
      (Diagram.sumEquiv _ _ _ _ (Sum.inl (Sum.inr 0))) = _
    rw [Diagram.sum_pair_inl]
    rfl

/-- A tripod with three different colours survives the `Y`-reduction. -/
theorem yPart_tripod_ne_zero :
    GradedCompletion.component _ 2
      (JacobiSeries.yPart ℚ (Fin 3) (tripodSeries id)) ≠ 0 := by
  rw [(yPart_values (0 : Fin 3) 0 id).1, tripodSeries,
    GradedCompletion.component_ofHomogeneous_self]
  exact tripod_ne_zero'

/-- The connected part keeps one strut, one tripod and the theta graph, and kills the empty
diagram and a strut beside a tripod. -/
theorem connectedPart_values (x y : C) (col : Fin 3 → C) :
    JacobiSeries.connectedPart k C (strutSeries x y) = strutSeries x y ∧
      JacobiSeries.connectedPart k C (tripodSeries col) = tripodSeries col ∧
      JacobiSeries.connectedPart k C thetaSeries = thetaSeries ∧
      JacobiSeries.connectedPart k C 1 = 0 ∧
      JacobiSeries.connectedPart k C (strutTripodSeries x y col) = 0 := by
  classical
  refine ⟨series_kept _ _ ((keep_strut _ x y).trans (if_pos connected_strutGraph)),
    series_kept _ _ ((keep_of _ _ _).trans (if_pos connected_tripodGraph)),
    series_kept _ _ ((keep_of _ _ _).trans (if_pos connected_thetaGraph)),
    GradedCompletion.ext fun d => ?_, series_killed _ _ ?_⟩
  · rw [JacobiSeries.connectedPart, GradedCompletion.component_mapL,
      GradedCompletion.component_one, map_zero]
    split_ifs
    · rw [one_def, keep_of, if_neg fun h => ?_]
      obtain ⟨a⟩ := h.1
      rcases a with a | a <;> exact a.elim0
    · exact map_zero _
  · exact (congrArg _ (strut_mul_tripod x y col)).trans ((keep_of _ _ _).trans
      (if_neg (not_connected_sum_of_legs strutGraph Diagram.tripod (0 : Fin 2) (0 : Fin 3))))

/-- The connected part kills a component without legs beside a strut. -/
theorem connectedPart_theta_strut (x y : C) :
    JacobiSeries.connectedPart k C (GradedCompletion.ofHomogeneous (degreePart k C) 2
      ⟨of k (Diagram.theta.sum strutGraph) (Sum.elim Empty.elim ![x, y]),
        of_mem_degreePart _ _ (by simp)⟩) = 0 := by
  classical
  refine series_killed connected_stable _ ((keep_of _ _ _).trans (if_neg fun h => ?_))
  have := linked_sum_side Diagram.theta strutGraph
    (h.2 (Sum.inl (Sum.inl (0 : Fin 2))) (Sum.inr (Sum.inr (0 : Fin 2))))
  simp at this

/-- A single strut is connected and so is kept. -/
theorem connectedPart_strut_ne_zero :
    GradedCompletion.component _ 1
      (JacobiSeries.connectedPart ℚ (Fin 2) (strutSeries 0 1)) ≠ 0 := by
  rw [(connectedPart_values (0 : Fin 2) 1 fun _ => 0).1, strutSeries,
    GradedCompletion.component_ofHomogeneous_self]
  intro h
  have h' := congrArg (crossEval ℚ fun _ _ => 1) h
  rw [map_zero, crossEval_strut] at h'
  norm_num at h'

/-! ### Single values -/

/-- A strut with one end outside the set is substantial. -/
theorem isSubstantial_one_end :
    IsSubstantial ({0} : Set (Fin 2)) (V := Empty) (L := Fin 2) SmallDiagram.strut.graph ![0, 1] :=
  isSubstantial_strut.2.1

/-- The series of a strut with both ends in the set is not substantial. -/
theorem notMem_substantial_strut (h : strut ℚ (0 : Fin 2) 0 ∈ degreePart ℚ (Fin 2) 1) :
    GradedCompletion.ofHomogeneous (degreePart ℚ (Fin 2)) 1 ⟨strut ℚ 0 0, h⟩ ∉
      JacobiSeries.substantial ℚ ({0} : Set (Fin 2)) :=
  strutSeries_substantial.1

/-- The theta graph has no place in the `s`-reduction. -/
theorem sPart_theta
    (h : of ℚ Diagram.theta (Empty.elim : Empty → Fin 3) ∈ degreePart ℚ (Fin 3) 1) :
    JacobiSeries.sPart ℚ (Fin 3)
      (GradedCompletion.ofHomogeneous _ 1 ⟨of ℚ Diagram.theta Empty.elim, h⟩) = 0 :=
  (sPart_values (0 : Fin 3) 0 id).2.2.1

/-- A strut beside a tripod has no place in the `Y`-reduction. -/
theorem yPart_strut_tripod
    (h : strut ℚ (0 : Fin 3) 0 * of ℚ Diagram.tripod id ∈ degreePart ℚ (Fin 3) 3) :
    JacobiSeries.yPart ℚ (Fin 3)
      (GradedCompletion.ofHomogeneous _ 3 ⟨strut ℚ 0 0 * of ℚ Diagram.tripod id, h⟩) = 0 :=
  (yPart_values (0 : Fin 3) 0 id).2.2.2

/-- A tripod is connected, so it is kept. -/
theorem connectedPart_tripod (h : of ℚ Diagram.tripod id ∈ degreePart ℚ (Fin 3) 2) :
    JacobiSeries.connectedPart ℚ (Fin 3)
        (GradedCompletion.ofHomogeneous _ 2 ⟨of ℚ Diagram.tripod id, h⟩) =
      GradedCompletion.ofHomogeneous _ 2 ⟨of ℚ Diagram.tripod id, h⟩ :=
  (connectedPart_values (0 : Fin 3) 0 id).2.1

/-! ### The internal degree -/

/-- A tripod has internal degree one, a strut zero, the theta graph two, although their degrees
are two, one and one. -/
theorem iDegreePart_values (x y : C) (col : Fin 3 → C) :
    JacobiSeries.iDegreePart k C 1 (tripodSeries col) = tripodSeries col ∧
      JacobiSeries.iDegreePart k C 0 (strutSeries x y) = strutSeries x y ∧
      JacobiSeries.iDegreePart k C 2 thetaSeries = thetaSeries ∧
      JacobiSeries.iDegreePart k C 2 (tripodSeries col) = 0 ∧
      JacobiSeries.iDegreePart k C 1 (strutSeries x y) = 0 := by
  classical
  refine ⟨series_kept _ _ ((keep_of _ _ _).trans (if_pos Nat.card_unique)),
    series_kept _ _ ((keep_strut _ x y).trans (if_pos Nat.card_of_isEmpty)),
    series_kept _ _ ((keep_of _ _ _).trans (if_pos ?_)),
    series_killed _ _ ((keep_of _ _ _).trans (if_neg ?_)),
    series_killed _ _ ((keep_strut _ x y).trans (if_neg ?_))⟩ <;> simp

/-- The tripod has internal degree one. -/
theorem iDegreePart_tripod (h : of ℚ Diagram.tripod id ∈ degreePart ℚ (Fin 3) 2) :
    JacobiSeries.iDegreePart ℚ (Fin 3) 1
        (GradedCompletion.ofHomogeneous _ 2 ⟨of ℚ Diagram.tripod id, h⟩) =
      GradedCompletion.ofHomogeneous _ 2 ⟨of ℚ Diagram.tripod id, h⟩ :=
  (iDegreePart_values (0 : Fin 3) 0 id).1

/-- The parts of internal degree at most `2 d` make up the whole term of degree `d`. -/
theorem sum_iDegreePart (x : JacobiSeries k C) (d : ℕ) :
    (∑ m ∈ Finset.range (2 * d + 1),
      GradedCompletion.component _ d (JacobiSeries.iDegreePart k C m x)) =
      GradedCompletion.component _ d x := by
  classical
  simp only [JacobiSeries.iDegreePart, GradedCompletion.component_mapL]
  refine degreePart_induction (P := fun z => ∑ m ∈ Finset.range (2 * d + 1),
    keep k (vertexCount_stable m) z = z) (GradedCompletion.component_mem d x) (by simp)
    (fun n L _ _ G col hn => ?_)
    (fun a b ha hb => by simp only [map_add, Finset.sum_add_distrib, ha, hb])
    (fun r a ha => by simp only [map_smul, ← Finset.smul_sum, ha])
  simp only [keep_of, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega))]

/-- The theta graph has i-filter two and not three. -/
theorem theta_iFilter :
    thetaSeries (k := ℚ) (C := Fin 1) ∈ JacobiSeries.iFilter ℚ (Fin 1) 2 ∧
      thetaSeries (k := ℚ) (C := Fin 1) ∉ JacobiSeries.iFilter ℚ (Fin 1) 3 := by
  classical
  refine ⟨?_, fun h => ?_⟩
  · simp only [JacobiSeries.iFilter, Submodule.mem_iInf, LinearMap.mem_ker]
    intro m hm
    refine series_killed _ _ ((keep_of _ _ _).trans (if_neg ?_))
    have := Finset.mem_range.mp hm
    simp
    omega
  · simp only [JacobiSeries.iFilter, Submodule.mem_iInf, LinearMap.mem_ker] at h
    have h2 := h 2 (Finset.mem_range.mpr (by omega))
    rw [(iDegreePart_values (0 : Fin 1) 0 fun _ => 0).2.2.1] at h2
    have h' := congrArg (fun z => crossEval ℚ (fun _ _ => 0)
      (GradedCompletion.component _ 1 z)) h2
    simp only [thetaSeries, GradedCompletion.component_ofHomogeneous_self, map_zero,
      crossEval_theta] at h'
    norm_num at h'

/-- A series made of the theta graph alone has i-filter two. -/
theorem mem_iFilter_theta
    (h : of ℚ Diagram.theta (Empty.elim : Empty → Fin 1) ∈ degreePart ℚ (Fin 1) 1) :
    GradedCompletion.ofHomogeneous (degreePart ℚ (Fin 1)) 1 ⟨of ℚ Diagram.theta Empty.elim, h⟩ ∈
      JacobiSeries.iFilter ℚ (Fin 1) 2 :=
  theta_iFilter.1

/-- Every series has i-filter zero, and being of i-filter `n` is having all terms made of
diagrams with at least `n` trivalent vertices. -/
theorem mem_iFilter_iff (n : ℕ) (x : JacobiSeries k C) :
    x ∈ JacobiSeries.iFilter k C n ↔ ∀ d, GradedCompletion.component _ d x ∈
      Submodule.span k {z : DiagramSpace k C | ∃ (a b : ℕ) (G : Diagram (Fin a) (Fin b))
        (col : Fin b → C), n ≤ a ∧ z = of k G col} := by
  classical
  set S := Submodule.span k {z : DiagramSpace k C | ∃ (a b : ℕ) (G : Diagram (Fin a) (Fin b))
    (col : Fin b → C), n ≤ a ∧ z = of k G col} with hS
  simp only [JacobiSeries.iFilter, Submodule.mem_iInf, LinearMap.mem_ker]
  refine ⟨fun h d => ?_, fun h m hm => GradedCompletion.ext fun d => ?_⟩
  · rw [← sum_iDegreePart x d]
    refine Submodule.sum_mem _ fun m _ => ?_
    by_cases hm : m < n
    · rw [h m (Finset.mem_range.mpr hm), map_zero]
      exact Submodule.zero_mem _
    · rw [JacobiSeries.iDegreePart, GradedCompletion.component_mapL]
      have hz : S.mkQ.comp (keep k (vertexCount_stable m)) = 0 :=
        hom_ext fun a L _ _ G col => by
          rw [LinearMap.comp_apply, keep_of, LinearMap.zero_apply]
          split_ifs with ha
          · refine (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span
              ⟨a, Fintype.card L, _, col ∘ (Fintype.equivFin L).symm, ?_,
                (of_map G (Equiv.refl (Fin a)) (Fintype.equivFin L) col _ fun l => by simp).symm⟩)
            rw [Nat.card_eq_fintype_card, Fintype.card_fin] at ha
            omega
          · exact map_zero _
      exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun hz _)
  · rw [JacobiSeries.iDegreePart, GradedCompletion.component_mapL, map_zero]
    have hle : S ≤ LinearMap.ker (keep k (vertexCount_stable (C := C) m)) := by
      rw [hS, Submodule.span_le]
      rintro z ⟨a, b, G, col, hab, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, keep_of, if_neg]
      rw [Nat.card_eq_fintype_card, Fintype.card_fin]
      have := Finset.mem_range.mp hm
      omega
    exact LinearMap.mem_ker.mp (hle (h d))

/-! ### The reductions are the maps to the quotients -/

/-- A projection whose condition holds of two graphs side by side exactly when it holds of each
is multiplicative. -/
theorem keep_mul {P : Condition C} (hP : P.Stable)
    (hsum : ∀ (V W L M : Type) (G : Diagram V L) (H : Diagram W M) (col : L → C) (col' : M → C),
      P (V ⊕ W) (L ⊕ M) (G.sum H) (Sum.elim col col') ↔ P V L G col ∧ P W M H col')
    (a b : DiagramSpace k C) : keep k hP (a * b) = keep k hP a * keep k hP b := by
  classical
  have h : (LinearMap.mul k (DiagramSpace k C)).compr₂ (keep k hP) =
      (LinearMap.mul k (DiagramSpace k C)).compl₁₂ (keep k hP) (keep k hP) :=
    hom_ext fun n L _ _ G col => hom_ext fun m M _ _ H col' => by
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
        of_mul_of, keep_of, hsum]
      by_cases hG : P _ _ G col <;> by_cases hH : P _ _ H col' <;> simp [hG, hH, of_mul_of]
  exact LinearMap.congr_fun₂ h a b

/-- A projection done twice is the projection. -/
theorem keep_keep {P : Condition C} (hP : P.Stable) (a : DiagramSpace k C) :
    keep k hP (keep k hP a) = keep k hP a := by
  classical
  refine LinearMap.congr_fun (f := (keep k hP).comp (keep k hP)) (g := keep k hP)
    (hom_ext fun n L _ _ G col => ?_) a
  simp only [LinearMap.comp_apply, keep_of]
  split_ifs with h <;> simp [keep_of, h]

/-- A multiplicative projection is multiplicative on series. -/
theorem series_mul {P : Condition C} (hP : P.Stable)
    (hmul : ∀ a b : DiagramSpace k C, keep k hP (a * b) = keep k hP a * keep k hP b)
    (x y : JacobiSeries k C) :
    GradedCompletion.mapL (keep k hP) (keep_mem_degreePart hP) (x * y) =
      GradedCompletion.mapL (keep k hP) (keep_mem_degreePart hP) x *
        GradedCompletion.mapL (keep k hP) (keep_mem_degreePart hP) y :=
  GradedCompletion.ext fun d => by
    simp only [GradedCompletion.component_mapL, GradedCompletion.component_mul, map_sum, hmul]

/-- Two graphs side by side have no strut exactly when neither has one. -/
theorem isSubstantial_sum_iff (T : Set C) {V W L M : Type} (G : Diagram V L) (H : Diagram W M)
    (col : L → C) (col' : M → C) :
    IsSubstantial T (G.sum H) (Sum.elim col col') ↔
      IsSubstantial T G col ∧ IsSubstantial T H col' := by
  have hl : ∀ a, (G.sum H).pair (Sum.inr (Sum.inl a)) =
      Diagram.sumEquiv V W L M (Sum.inl (G.pair (Sum.inr a))) := fun a => by
    rw [← Diagram.sum_pair_inl G H]; rfl
  have hr : ∀ b, (G.sum H).pair (Sum.inr (Sum.inr b)) =
      Diagram.sumEquiv V W L M (Sum.inr (H.pair (Sum.inr b))) := fun b => by
    rw [← Diagram.sum_pair_inr G H]; rfl
  refine ⟨fun h => ⟨fun a a' ha => h (Sum.inl a) (Sum.inl a') ?_,
    fun b b' hb => h (Sum.inr b) (Sum.inr b') ?_⟩, fun h l l' hll => ?_⟩
  · rw [hl, ha, Diagram.sumEquiv_inl_inr]
  · rw [hr, hb, Diagram.sumEquiv_inr_inr]
  · rcases l with a | b
    · rw [hl] at hll
      rcases hp : G.pair (Sum.inr a) with v | a' <;> rw [hp] at hll
      · exact absurd hll Sum.inl_ne_inr
      · rw [Diagram.sumEquiv_inl_inr, Sum.inr.injEq] at hll
        subst hll
        exact h.1 a a' hp
    · rw [hr] at hll
      rcases hp : H.pair (Sum.inr b) with v | b' <;> rw [hp] at hll
      · exact absurd hll Sum.inl_ne_inr
      · rw [Diagram.sumEquiv_inr_inr, Sum.inr.injEq] at hll
        subst hll
        exact h.2 b b' hp

/-- The `Y`-reduction is the map of algebras to the quotient by the struts: it is idempotent and
respects products. -/
theorem yPart_mul (x y : JacobiSeries k C) :
    JacobiSeries.yPart k C (x * y) = JacobiSeries.yPart k C x * JacobiSeries.yPart k C y ∧
      JacobiSeries.yPart k C (JacobiSeries.yPart k C x) = JacobiSeries.yPart k C x :=
  ⟨series_mul _ (keep_mul _ fun _ _ _ _ => isSubstantial_sum_iff _) x y,
    GradedCompletion.ext fun d => by
      simp only [JacobiSeries.yPart, GradedCompletion.component_mapL, keep_keep]⟩

/-- The `s`-reduction is the map of algebras to the quotient by the internal vertices: it is
idempotent and respects products. -/
theorem sPart_mul (x y : JacobiSeries k C) :
    JacobiSeries.sPart k C (x * y) = JacobiSeries.sPart k C x * JacobiSeries.sPart k C y ∧
      JacobiSeries.sPart k C (JacobiSeries.sPart k C x) = JacobiSeries.sPart k C x :=
  ⟨series_mul _ (keep_mul _ fun _ _ _ _ _ _ _ _ => isEmpty_sum) x y,
    GradedCompletion.ext fun d => by
      simp only [JacobiSeries.sPart, GradedCompletion.component_mapL, keep_keep]⟩

/-- In the `Y`-reduction the part of internal degree `m` has no term of degree above `2 m`, so
there completion for the degree and for the internal degree agree. -/
theorem iDegreePart_yPart_finite (x : JacobiSeries k C) (m d : ℕ) (hd : 2 * m < d) :
    GradedCompletion.component _ d
      (JacobiSeries.iDegreePart k C m (JacobiSeries.yPart k C x)) = 0 := by
  classical
  simp only [JacobiSeries.iDegreePart, JacobiSeries.yPart, GradedCompletion.component_mapL]
  refine degreePart_induction (P := fun z => keep k (vertexCount_stable m)
      (keep k (isSubstantial_stable Set.univ) z) = 0) (GradedCompletion.component_mem d x)
    (by simp) (fun n L _ _ G col hn => ?_)
    (fun a b ha hb => by simp only [map_add, ha, hb, add_zero])
    (fun r a ha => by simp only [map_smul, ha, smul_zero])
  rw [keep_of]
  split_ifs with hG
  · rw [keep_of, if_neg]
    intro hm
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hm
    have hf : ∀ l : L, ∃ p : Fin n × Fin 3, G.pair (Sum.inr l) = Sum.inl p := fun l => by
      rcases h : G.pair (Sum.inr l) with p | l'
      · exact ⟨p, rfl⟩
      · exact absurd ⟨Set.mem_univ _, Set.mem_univ _⟩ (hG l l' h)
    choose f hf using hf
    have hle := Fintype.card_le_of_injective f fun a b h => Sum.inr_injective
      (G.pair.injective ((hf a).trans ((congrArg Sum.inl h).trans (hf b).symm)))
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hle
    omega
  · exact map_zero _

end JacobiCategoryPartsSanity

end FiniteTypeFoundations

end
