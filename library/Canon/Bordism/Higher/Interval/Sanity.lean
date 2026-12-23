import Canon.Bordism.Higher.Interval
import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.Bordism.Higher.IntervalKan
import Canon.Lemmas.Bordism.Higher.IntervalNotKan
import Canon.Lemmas.HigherCat.KanReplacement

/-!
# Tests for the simplicial space of closed intervals and its powers

For `HigherBord.Int`: the simplices of a level are the closed interval bundles; maps of `Δ` in
the spatial direction precompose with the induced maps of extended simplices, so that vertices
go to vertices; in the simplicial direction the face maps delete an interval and the degeneracy
maps double one, the source of a pair is not to the right of its target, a tuple is determined
by its intervals, two composable pairs have exactly one composite, while a path of intervals is
not determined by its end points; every level is weakly contractible, every simplicial
structure map is a weak homotopy equivalence, the Segal maps of `Int` are weak homotopy
equivalences, every arrow of `Int` is invertible up to homotopy, and the degeneracy map from the
level `0` is a weak homotopy equivalence onto the space of invertible arrows. The level `0` is a
Kan complex and the other levels are not; the inclusion of `Int` in the complete Segal space of
continuous families of intervals is a weak homotopy equivalence in every level, and every
replacement of the levels of `Int` by Kan complexes is a complete Segal space.

For `HigherBord.IntN`: the level `(k_1, …, k_n)` consists of the tuples of simplices of the
levels `k_1, …, k_n` of `Int`, with the maps of `Δ` acting factor by factor; the power `0` is a
point and the power `1` is `Int`; the box spanned by an element is non-empty; every level is
weakly contractible, the Segal maps of `Int^n` in each direction are weak homotopy equivalences,
`Int^n` is essentially constant behind an index `0`, and every replacement of its levels by Kan
complexes is a complete n-fold Segal space.
-/

namespace HigherBord

namespace IntervalSanity

open CategoryTheory Opposite Simplicial CartesianMonoidalCategory

variable {k l m n : ℕ}

/-! ### The simplicial space of intervals -/

/-- The `l`-simplices of the level `k` are the closed interval bundles with `k + 1`
subintervals over the extended `l`-simplex. -/
theorem Int_obj_obj (k l : ℕ) : (Int.obj (op ⦋k⦌)).obj (op ⦋l⦌) = IntSimplex k l :=
  rfl

/-- A map `f` of `Δ` acts in the spatial direction by precomposition with the map of extended
simplices induced by `f`. -/
theorem Int_spatial_apply (f : ⦋m⦌ ⟶ ⦋l⦌) (I : IntSimplex k l) (j : Fin (k + 1))
    (s : ExtSimplex m) :
    ((Int.obj (op ⦋k⦌)).map f.op I).a j s = I.a j (ExtSimplex.map f.toOrderHom s) ∧
      ((Int.obj (op ⦋k⦌)).map f.op I).b j s = I.b j (ExtSimplex.map f.toOrderHom s) :=
  ⟨rfl, rfl⟩

/-- The value of the restricted family at the vertex `i` is the value of the family at the
vertex `f i`. -/
theorem Int_spatial_vertex (f : ⦋m⦌ ⟶ ⦋l⦌) (I : IntSimplex k l) (j : Fin (k + 1))
    (i : Fin (m + 1)) :
    ((Int.obj (op ⦋k⦌)).map f.op I).a j (ExtSimplex.vertex i) =
        I.a j (ExtSimplex.vertex (f.toOrderHom i)) ∧
      ((Int.obj (op ⦋k⦌)).map f.op I).b j (ExtSimplex.vertex i) =
        I.b j (ExtSimplex.vertex (f.toOrderHom i)) :=
  ⟨congrArg (I.a j) (ExtSimplex.map_vertex _ i), congrArg (I.b j) (ExtSimplex.map_vertex _ i)⟩

/-- The two end points of a path of intervals are its values at the two vertices of the
extended `1`-simplex: the spatial face map `d_1` gives the value at the vertex `0` and `d_0`
the value at the vertex `1`. -/
theorem Int_spatial_face (I : IntSimplex k 1) (j : Fin (k + 1)) (s : ExtSimplex 0) :
    ((Int.obj (op ⦋k⦌)).map (SimplexCategory.δ 1).op I).a j s = I.a j (ExtSimplex.vertex 0) ∧
      ((Int.obj (op ⦋k⦌)).map (SimplexCategory.δ 0).op I).a j s =
        I.a j (ExtSimplex.vertex 1) := by
  have hs : s = ExtSimplex.vertex 0 := by
    apply ExtSimplex.ext
    funext i
    have h := s.2
    rw [Fin.sum_univ_one] at h
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [h]
    simp [ExtSimplex.vertex]
  subst hs
  exact ⟨congrArg (I.a j) (ExtSimplex.map_vertex _ 0), congrArg (I.a j) (ExtSimplex.map_vertex _ 0)⟩

/-- A map `g` of `Δ` acts in the simplicial direction by selecting the intervals
`I_{g 0} ≤ ⋯ ≤ I_{g k'}`. -/
theorem Int_simplicial_apply {k' : ℕ} (g : ⦋k'⦌ ⟶ ⦋k⦌) (I : IntSimplex k l) (j : Fin (k' + 1)) :
    ((Int.map g.op).app (op ⦋l⦌) I).a j = I.a (g.toOrderHom j) ∧
      ((Int.map g.op).app (op ⦋l⦌) I).b j = I.b (g.toOrderHom j) :=
  ⟨rfl, rfl⟩

/-- The `j`-th face map deletes the `j`-th interval. -/
theorem Int_face (j : Fin (k + 2)) (I : IntSimplex (k + 1) l) (i : Fin (k + 1)) :
    ((Int.map (SimplexCategory.δ j).op).app (op ⦋l⦌) I).a i = I.a (j.succAbove i) ∧
      ((Int.map (SimplexCategory.δ j).op).app (op ⦋l⦌) I).b i = I.b (j.succAbove i) :=
  ⟨rfl, rfl⟩

/-- The `j`-th degeneracy map doubles the `j`-th interval: the intervals of the result at the
places `j` and `j + 1` are both the `j`-th interval. -/
theorem Int_degeneracy (j : Fin (k + 1)) (I : IntSimplex k l) :
    ((Int.map (SimplexCategory.σ j).op).app (op ⦋l⦌) I).a j.castSucc = I.a j ∧
      ((Int.map (SimplexCategory.σ j).op).app (op ⦋l⦌) I).a j.succ = I.a j ∧
      ((Int.map (SimplexCategory.σ j).op).app (op ⦋l⦌) I).b j.castSucc = I.b j ∧
      ((Int.map (SimplexCategory.σ j).op).app (op ⦋l⦌) I).b j.succ = I.b j := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show I.a (j.predAbove j.castSucc) = I.a j
    rw [Fin.predAbove_castSucc_self]
  · show I.a (j.predAbove j.succ) = I.a j
    rw [Fin.predAbove_succ_self]
  · show I.b (j.predAbove j.castSucc) = I.b j
    rw [Fin.predAbove_castSucc_self]
  · show I.b (j.predAbove j.succ) = I.b j
    rw [Fin.predAbove_succ_self]

/-- The source of a pair `I_0 ≤ I_1` is `I_0` and its target is `I_1`: the face map `d_1`
deletes `I_1` and the face map `d_0` deletes `I_0`. -/
theorem Int_source_target (I : IntSimplex 1 l) :
    ((Int.map (SimplexCategory.δ 1).op).app (op ⦋l⦌) I).a 0 = I.a 0 ∧
      ((Int.map (SimplexCategory.δ 1).op).app (op ⦋l⦌) I).b 0 = I.b 0 ∧
      ((Int.map (SimplexCategory.δ 0).op).app (op ⦋l⦌) I).a 0 = I.a 1 ∧
      ((Int.map (SimplexCategory.δ 0).op).app (op ⦋l⦌) I).b 0 = I.b 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The source of a pair of intervals is not to the right of its target. -/
theorem Int_source_le_target (I : IntSimplex 1 l) (s : ExtSimplex l) :
    ((Int.map (SimplexCategory.δ 1).op).app (op ⦋l⦌) I).a 0 s ≤
        ((Int.map (SimplexCategory.δ 0).op).app (op ⦋l⦌) I).a 0 s ∧
      ((Int.map (SimplexCategory.δ 1).op).app (op ⦋l⦌) I).b 0 s ≤
        ((Int.map (SimplexCategory.δ 0).op).app (op ⦋l⦌) I).b 0 s :=
  ⟨I.a_mono 0 1 (by decide) s, I.b_mono 0 1 (by decide) s⟩

/-- The pair `[0, 1] ≤ [2, 3]` is a point of the level `1`; its target starts at `2` and its
source ends at `1`. -/
theorem Int_exists_pair :
    ∃ I : (Int.obj (op ⦋1⦌)).obj (op ⦋0⦌),
      (∀ s, I.a 0 s = 0 ∧ I.b 0 s = 1 ∧ I.a 1 s = 2 ∧ I.b 1 s = 3) ∧
      (∀ s, ((Int.map (SimplexCategory.δ 0).op).app (op ⦋0⦌) I).a 0 s = 2) ∧
      ∀ s, ((Int.map (SimplexCategory.δ 1).op).app (op ⦋0⦌) I).b 0 s = 1 := by
  refine ⟨⟨![fun _ => 0, fun _ => 2], ![fun _ => 1, fun _ => 3], ?_, ?_, ?_, ?_, ?_⟩,
    fun s => ⟨rfl, rfl, rfl, rfl⟩, fun s => rfl, fun s => rfl⟩
  · rw [Fin.forall_fin_two]
    exact ⟨ExtSimplex.isSmooth_const 0, ExtSimplex.isSmooth_const 2⟩
  · rw [Fin.forall_fin_two]
    exact ⟨ExtSimplex.isSmooth_const 1, ExtSimplex.isSmooth_const 3⟩
  · rw [Fin.forall_fin_two]
    refine ⟨fun s => ?_, fun s => ?_⟩
    · show (0 : ℝ) < 1
      norm_num
    · show (2 : ℝ) < 3
      norm_num
  · intro i j h s
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · show (0 : ℝ) ≤ 2
      norm_num
    · exact absurd h (by decide)
    · exact le_rfl
  · intro i j h s
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · show (1 : ℝ) ≤ 3
      norm_num
    · exact absurd h (by decide)
    · exact le_rfl

/-- No point of the level `1` has its second interval starting to the left of the first. -/
theorem Int_not_exists_decreasing :
    ¬ ∃ I : (Int.obj (op ⦋1⦌)).obj (op ⦋0⦌), ∃ s, I.a 1 s < I.a 0 s := by
  rintro ⟨I, s, h⟩
  exact absurd (I.a_mono 0 1 (by decide) s) (not_le.2 h)

/-- A tuple of intervals is determined by its intervals: two simplices of the level `k` with
the same images under the `k + 1` maps to the level `0` are equal. -/
theorem Int_eq_of_intervals (I J : IntSimplex k l)
    (h : ∀ j : Fin (k + 1), (Int.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ j).op).app (op ⦋l⦌) I =
      (Int.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ j).op).app (op ⦋l⦌) J) : I = J := by
  refine IntSimplex.ext (funext fun j => ?_) (funext fun j => ?_)
  · exact congrFun (congrArg IntSimplex.a (h j)) 0
  · exact congrFun (congrArg IntSimplex.b (h j)) 0

/-- Two pairs of intervals such that the target of the first is the source of the second have
exactly one composite: a triple whose last face is the first pair and whose zeroth face is the
second. -/
theorem Int_existsUnique_composite (I J : IntSimplex 1 l)
    (h : (Int.map (SimplexCategory.δ 0).op).app (op ⦋l⦌) I =
      (Int.map (SimplexCategory.δ 1).op).app (op ⦋l⦌) J) :
    ∃! K : IntSimplex 2 l, (Int.map (SimplexCategory.δ 2).op).app (op ⦋l⦌) K = I ∧
      (Int.map (SimplexCategory.δ 0).op).app (op ⦋l⦌) K = J := by
  have ha : I.a 1 = J.a 0 := congrFun (congrArg IntSimplex.a h) 0
  have hb : I.b 1 = J.b 0 := congrFun (congrArg IntSimplex.b h) 0
  have ha' : ∀ s, I.a 1 s ≤ J.a 1 s := fun s => by
    rw [ha]
    exact J.a_mono 0 1 (by decide) s
  have hb' : ∀ s, I.b 1 s ≤ J.b 1 s := fun s => by
    rw [hb]
    exact J.b_mono 0 1 (by decide) s
  refine ⟨⟨![I.a 0, I.a 1, J.a 1], ![I.b 0, I.b 1, J.b 1], ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro j
    fin_cases j
    · exact I.smooth_a 0
    · exact I.smooth_a 1
    · exact J.smooth_a 1
  · intro j
    fin_cases j
    · exact I.smooth_b 0
    · exact I.smooth_b 1
    · exact J.smooth_b 1
  · intro j s
    fin_cases j
    · exact I.lt 0 s
    · exact I.lt 1 s
    · exact J.lt 1 s
  · intro i j hij s
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact I.a_mono 0 1 (by decide) s
    · exact (I.a_mono 0 1 (by decide) s).trans (ha' s)
    · exact absurd hij (by decide)
    · exact le_rfl
    · exact ha' s
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact le_rfl
  · intro i j hij s
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact I.b_mono 0 1 (by decide) s
    · exact (I.b_mono 0 1 (by decide) s).trans (hb' s)
    · exact absurd hij (by decide)
    · exact le_rfl
    · exact hb' s
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact le_rfl
  · refine IntSimplex.ext (funext fun j => ?_) (funext fun j => ?_)
    · fin_cases j
      · rfl
      · rfl
    · fin_cases j
      · rfl
      · rfl
  · refine IntSimplex.ext (funext fun j => ?_) (funext fun j => ?_)
    · fin_cases j
      · exact ha
      · rfl
    · fin_cases j
      · exact hb
      · rfl
  · rintro K ⟨rfl, rfl⟩
    refine IntSimplex.ext (funext fun j => ?_) (funext fun j => ?_)
    · fin_cases j
      · rfl
      · rfl
      · rfl
    · fin_cases j
      · rfl
      · rfl
      · rfl

/-- In the spatial direction a simplex is not determined by its vertices: the constant path
at `[0, 1]` and the path `[0, 1 + (s_0 s_1)^2]` are different paths in the level `0` with the
same two end points. -/
theorem Int_exists_ne_same_faces :
    ∃ I J : (Int.obj (op ⦋0⦌)).obj (op ⦋1⦌), I ≠ J ∧
      ∀ i : Fin 2, (Int.obj (op ⦋0⦌)).map (SimplexCategory.δ i).op I =
        (Int.obj (op ⦋0⦌)).map (SimplexCategory.δ i).op J := by
  have hc : ExtSimplex.IsSmooth (fun s : ExtSimplex 1 => 1 + (s.1 0 * s.1 1) * (s.1 0 * s.1 1)) :=
    (ExtSimplex.isSmooth_const 1).add
      (((ExtSimplex.isSmooth_coord 0).mul (ExtSimplex.isSmooth_coord 1)).mul
        ((ExtSimplex.isSmooth_coord 0).mul (ExtSimplex.isSmooth_coord 1)))
  refine ⟨⟨fun _ _ => 0, fun _ _ => 1, fun _ => ExtSimplex.isSmooth_const 0,
    fun _ => ExtSimplex.isSmooth_const 1, fun _ _ => one_pos, fun _ _ _ _ => le_rfl,
    fun _ _ _ _ => le_rfl⟩,
    ⟨fun _ _ => 0, fun _ s => 1 + (s.1 0 * s.1 1) * (s.1 0 * s.1 1),
      fun _ => ExtSimplex.isSmooth_const 0, fun _ => hc, fun _ s => ?_, fun _ _ _ _ => le_rfl,
      fun _ _ _ _ => le_rfl⟩, ?_, ?_⟩
  · show (0 : ℝ) < 1 + (s.1 0 * s.1 1) * (s.1 0 * s.1 1)
    nlinarith [mul_self_nonneg (s.1 0 * s.1 1)]
  · intro h
    have h1 := congrFun (congrFun (congrArg IntSimplex.b h) 0)
      ⟨![2⁻¹, 2⁻¹], by rw [Fin.sum_univ_two]; norm_num⟩
    norm_num at h1
  · intro i
    refine IntSimplex.ext rfl (funext fun j => funext fun s => ?_)
    show (1 : ℝ) = 1 + ((ExtSimplex.map (SimplexCategory.δ i).toOrderHom s).1 0 *
      (ExtSimplex.map (SimplexCategory.δ i).toOrderHom s).1 1) *
      ((ExtSimplex.map (SimplexCategory.δ i).toOrderHom s).1 0 *
      (ExtSimplex.map (SimplexCategory.δ i).toOrderHom s).1 1)
    have hz : (ExtSimplex.map (SimplexCategory.δ i).toOrderHom s).1 0 *
        (ExtSimplex.map (SimplexCategory.δ i).toOrderHom s).1 1 = 0 := by
      rw [ExtSimplex.map_val, ExtSimplex.pushforward_apply, ExtSimplex.pushforward_apply]
      fin_cases i
      · refine mul_eq_zero.2 (Or.inl (Finset.sum_eq_zero fun x hx => ?_))
        obtain rfl : x = 0 := Subsingleton.elim (α := Fin 1) _ _
        simp [SimplexCategory.δ] at hx
      · refine mul_eq_zero.2 (Or.inr (Finset.sum_eq_zero fun x hx => ?_))
        obtain rfl : x = 0 := Subsingleton.elim (α := Fin 1) _ _
        simp [SimplexCategory.δ] at hx
    rw [hz]
    norm_num

/-- The smallest interval containing all intervals of a tuple: for every simplex of the level
`k` exactly one simplex of the level `0` starts where the first interval starts and ends where
the last interval ends. -/
theorem Int_existsUnique_box (I : IntSimplex k l) :
    ∃! J : (Int.obj (op ⦋0⦌)).obj (op ⦋l⦌), J.a 0 = I.a 0 ∧ J.b 0 = I.b (Fin.last k) := by
  refine ⟨⟨fun _ => I.a 0, fun _ => I.b (Fin.last k), fun _ => I.smooth_a 0,
    fun _ => I.smooth_b (Fin.last k),
    fun _ s => (I.a_mono 0 (Fin.last k) (Fin.zero_le _) s).trans_lt (I.lt (Fin.last k) s),
    fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl⟩, ⟨rfl, rfl⟩, ?_⟩
  rintro J ⟨ha, hb⟩
  refine IntSimplex.ext (funext fun j => ?_) (funext fun j => ?_)
  · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact ha
  · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact hb

/-- Every level of the simplicial space of intervals contracts to a point: its identity map is
homotopic to a constant map. -/
theorem Int_exists_homotopy_const (K : SimplexCategoryᵒᵖ) :
    ∃ c : (Int.obj K) _⦋0⦌, Nonempty (SSet.Homotopy (𝟙 (Int.obj K)) (SSet.const c)) :=
  ⟨Int.unit K, ⟨Int.homotopy K⟩⟩

/-- Every level of the simplicial space of intervals is weakly contractible: its map to the
point is a weak homotopy equivalence. -/
theorem Int_isWeakEquivalence_toUnit (K : SimplexCategoryᵒᵖ) :
    HigherCat.IsWeakEquivalence (toUnit (Int.obj K)) :=
  Int.isWeakEquivalence_toUnit K

/-- Every simplicial structure map of the simplicial space of intervals is a weak homotopy
equivalence; in particular so are the degeneracy maps from the level `0`. -/
theorem Int_isWeakEquivalence_map {K K' : SimplexCategoryᵒᵖ} (g : K ⟶ K') :
    HigherCat.IsWeakEquivalence (Int.map g) :=
  Int.isWeakEquivalence_map g

/-- The Segal maps of the simplicial space of intervals are weak homotopy equivalences: for all
`m` and `n` the Segal square commutes and its comparison map from the level `m + n` into the
homotopy fibre product of the levels `m` and `n` over the level `0` is a weak homotopy
equivalence. -/
theorem Int_exists_isWeakEquivalence_segal_lift (m n : ℕ) :
    ∃ w : Int.map (SimplexCategory.subinterval (n := m + n) 0 m (by omega)).op ≫
          Int.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op =
        Int.map (SimplexCategory.subinterval (n := m + n) m n le_rfl).op ≫
          Int.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op,
      HigherCat.IsWeakEquivalence (HigherCat.hoPullback.lift w) :=
  Int.exists_isWeakEquivalence_segal_lift m n

/-- Every arrow of the simplicial space of intervals is invertible up to homotopy. -/
theorem Int_isInvertible (e : (Int _⦋1⦌) _⦋0⦌) : HigherCat.IsInvertible Int e :=
  Int.isInvertible e

/-- The degeneracy map from the level `0` of the simplicial space of intervals factors through
the space of invertible arrows, by a weak homotopy equivalence, as completeness requires. -/
theorem Int_exists_isWeakEquivalence_invSpace :
    ∃ φ : Int _⦋0⦌ ⟶ (HigherCat.invSpace Int : SSet.{0}),
      φ ≫ (HigherCat.invSpace Int).ι = SimplicialObject.σ Int 0 ∧
        HigherCat.IsWeakEquivalence φ :=
  Int.exists_isWeakEquivalence_invSpace

/-- The space of single intervals is a Kan complex. -/
theorem Int_kanComplex_zero : SSet.KanComplex (Int.obj (op ⦋0⦌)) :=
  Int.kanComplex_zero

/-- The levels with at least two intervals are not Kan complexes. -/
theorem Int_not_kanComplex (hk : 0 < k) : ¬ SSet.KanComplex (Int.obj (op ⦋k⦌)) :=
  Int.not_kanComplex ⦋k⦌ hk

/-- The continuous families of ordered tuples of intervals form a complete Segal space, and the
inclusion of the smooth families is injective and a weak homotopy equivalence in every level. -/
theorem Int_toContinuous :
    HigherCat.IsCompleteSegalSpace intContinuous ∧
      ∀ K : SimplexCategoryᵒᵖ, HigherCat.IsWeakEquivalence (Int.toContinuous.app K) ∧
        ∀ L, Function.Injective ((Int.toContinuous.app K).app L) :=
  ⟨Int.isCompleteSegalSpace_of_isWeakEquivalence Int.toContinuous
      Int.isWeakEquivalence_toContinuous_app kanComplex_intContinuous_obj,
    fun K => ⟨Int.isWeakEquivalence_toContinuous_app K, Int.toContinuous_app_app_injective K⟩⟩

/-- Every simplicial space `Y` whose levels are Kan complexes weakly equivalent to those of `Int`,
by a map `Int ⟶ Y`, is a complete Segal space. -/
theorem Int_isCompleteSegalSpace_of_isWeakEquivalence {Y : SimplexCategoryᵒᵖ ⥤ SSet.{0}}
    (w : Int ⟶ Y) (hw : ∀ K, HigherCat.IsWeakEquivalence (w.app K))
    (hY : ∀ K, SSet.KanComplex (Y.obj K)) : HigherCat.IsCompleteSegalSpace Y :=
  Int.isCompleteSegalSpace_of_isWeakEquivalence w hw hY

/-! ### The powers of the simplicial space of intervals -/

/-- The simplices of the level `(k_1, …, k_n)` of the `n`-th power are the tuples of simplices
of the levels `k_1, …, k_n`. -/
theorem IntN_obj_obj (K : Fin n → SimplexCategory) (L : SimplexCategoryᵒᵖ) :
    ((IntN n).obj (op K)).obj L = ∀ i, (Int.obj (op (K i))).obj L :=
  rfl

/-- Every tuple of simplices of the levels `k_1, …, k_n` is a simplex of the level
`(k_1, …, k_n)`, and a simplex of that level is determined by its components. -/
theorem IntN_existsUnique_of_components (K : Fin n → SimplexCategory) (L : SimplexCategoryᵒᵖ)
    (J : ∀ i, (Int.obj (op (K i))).obj L) :
    ∃! I : ((IntN n).obj (op K)).obj L, ∀ i, I i = J i :=
  ⟨J, fun _ => rfl, fun _ h => funext h⟩

/-- Maps of `Δ` in the spatial direction act on every component. -/
theorem IntN_spatial_apply (K : Fin n → SimplexCategory) {L L' : SimplexCategoryᵒᵖ}
    (f : L ⟶ L') (I : ((IntN n).obj (op K)).obj L) (i : Fin n) :
    ((IntN n).obj (op K)).map f I i = (Int.obj (op (K i))).map f (I i) :=
  rfl

/-- A family of maps of `Δ`, one for each direction, acts component by component. -/
theorem IntN_simplicial_apply {K K' : Fin n → SimplexCategory} (g : K ⟶ K')
    (L : SimplexCategoryᵒᵖ) (I : ((IntN n).obj (op K')).obj L) (i : Fin n) :
    ((IntN n).map g.op).app L I i = (Int.map (g i).op).app L (I i) :=
  rfl

/-- The pair of face maps `(d_0, d_1)`, from the level `(1, 1)` of the second power to its level
`(0, 0)`, takes the target of the first component and the source of the second. -/
theorem IntN_faces_apply (I : ((IntN 2).obj (op fun _ => ⦋1⦌)).obj (op ⦋l⦌)) :
    (((IntN 2).map (Quiver.Hom.op (X := fun _ : Fin 2 => ⦋0⦌) (Y := fun _ : Fin 2 => ⦋1⦌)
        ![SimplexCategory.δ 0, SimplexCategory.δ 1])).app (op ⦋l⦌) I 0).a 0 = (I 0).a 1 ∧
      (((IntN 2).map (Quiver.Hom.op (X := fun _ : Fin 2 => ⦋0⦌) (Y := fun _ : Fin 2 => ⦋1⦌)
        ![SimplexCategory.δ 0, SimplexCategory.δ 1])).app (op ⦋l⦌) I 1).a 0 = (I 1).a 0 :=
  ⟨rfl, rfl⟩

/-- The power `0` is a point: its only level has exactly one simplex of each dimension. -/
theorem IntN_zero_exists_forall_eq (K : (Fin 0 → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ) :
    ∃ I : ((IntN 0).obj K).obj L, ∀ J : ((IntN 0).obj K).obj L, J = I :=
  ⟨fun i => i.elim0, fun _ => funext fun i => i.elim0⟩

/-- The power `1` is the simplicial space of intervals: taking the only component is a
bijection. -/
theorem IntN_one_bijective (K : SimplexCategory) (L : SimplexCategoryᵒᵖ) :
    Function.Bijective
      (fun I : ((IntN 1).obj (op fun _ => K)).obj L => (I 0 : (Int.obj (op K)).obj L)) := by
  refine ⟨fun I J h => funext fun i => ?_, fun J => ⟨fun _ => J, rfl⟩⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact h

/-- The level `(1, 0)` of the second power has a point whose first component consists of two
different intervals. -/
theorem IntN_exists_first_ne :
    ∃ I : ((IntN 2).obj (op ![⦋1⦌, ⦋0⦌])).obj (op ⦋0⦌), (I 0).a 0 ≠ (I 0).a 1 := by
  obtain ⟨P, hP, -⟩ := Int_exists_pair
  have hc : ∃ Q : IntSimplex 0 0, True :=
    ⟨⟨fun _ _ => 0, fun _ _ => 1, fun _ => ExtSimplex.isSmooth_const 0,
      fun _ => ExtSimplex.isSmooth_const 1, fun _ _ => one_pos, fun _ _ _ _ => le_rfl,
      fun _ _ _ _ => le_rfl⟩, trivial⟩
  obtain ⟨Q, -⟩ := hc
  refine ⟨fun i => match i with
    | 0 => P
    | 1 => Q, fun h => ?_⟩
  have h1 := congrFun h (ExtSimplex.vertex 0)
  have h2 := hP (ExtSimplex.vertex 0)
  change P.a 0 (ExtSimplex.vertex 0) = P.a 1 (ExtSimplex.vertex 0) at h1
  rw [h2.1, h2.2.2.1] at h1
  norm_num at h1

/-- No point of the level `(1, 0)` of the second power has a first component whose second
interval ends to the left of the end of its first interval. -/
theorem IntN_not_exists_decreasing :
    ¬ ∃ I : ((IntN 2).obj (op ![⦋1⦌, ⦋0⦌])).obj (op ⦋0⦌), ∃ s, (I 0).b 1 s < (I 0).b 0 s := by
  rintro ⟨I, s, h⟩
  exact absurd ((I 0).b_mono 0 1 (by decide) s) (not_le.2 h)

/-- The second component of a point of the level `(1, 0)` of the second power is a single
interval: it is determined by its two end points. -/
theorem IntN_second_eq_of_endpoints (I J : ((IntN 2).obj (op ![⦋1⦌, ⦋0⦌])).obj (op ⦋0⦌))
    (ha : (I 1).a 0 = (J 1).a 0) (hb : (I 1).b 0 = (J 1).b 0) : I 1 = J 1 := by
  refine IntSimplex.ext (funext fun j => ?_) (funext fun j => ?_)
  · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact ha
  · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact hb

/-- The box spanned by an element of a power is non-empty in every direction: the left end
point of the first interval is to the left of the right end point of the last. -/
theorem IntN_box_nonempty (K : Fin n → SimplexCategory)
    (I : ((IntN n).obj (op K)).obj (op ⦋l⦌)) (i : Fin n) (s : ExtSimplex l) :
    (I i).a 0 s < (I i).b (Fin.last _) s :=
  ((I i).a_mono 0 (Fin.last _) (Fin.zero_le _) s).trans_lt ((I i).lt (Fin.last _) s)

/-- Every level of a power of the simplicial space of intervals is weakly contractible. -/
theorem IntN_isWeakEquivalence_toUnit (K : (Fin n → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (toUnit ((IntN n).obj K)) :=
  IntN.isWeakEquivalence_toUnit n K

/-- The Segal maps of the `n`-th power of the simplicial space of intervals are weak homotopy
equivalences in each of its `n` directions: with all indices but the `i`-th fixed at `k`, every
Segal square commutes and its comparison map into the homotopy fibre product is a weak homotopy
equivalence. -/
theorem IntN_exists_isWeakEquivalence_segal_lift (n : ℕ) (i : Fin n)
    (k : Fin n → SimplexCategory) (m l : ℕ) :
    ∃ w : (HigherCat.NUpleSimplicialSpace.slice (IntN n) i k).map
            (SimplexCategory.subinterval (n := m + l) 0 m (by omega)).op ≫
          (HigherCat.NUpleSimplicialSpace.slice (IntN n) i k).map
            (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op =
        (HigherCat.NUpleSimplicialSpace.slice (IntN n) i k).map
            (SimplexCategory.subinterval (n := m + l) m l le_rfl).op ≫
          (HigherCat.NUpleSimplicialSpace.slice (IntN n) i k).map
            (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0).op,
      HigherCat.IsWeakEquivalence (HigherCat.hoPullback.lift w) :=
  IntN.exists_isWeakEquivalence_segal_lift n i k m l

/-- The `n`-th power of the simplicial space of intervals is globular: it is essentially
constant in the directions after an index `0`. -/
theorem IntN_isEssentiallyConstant_freeze (n : ℕ) (i : Fin n) (k : Fin n → SimplexCategory) :
    HigherCat.IsEssentiallyConstant
      ((HigherCat.freezeFunctor i k).op ⋙ IntN n) :=
  IntN.isEssentiallyConstant_freeze n i k

/-- The levels of the `n`-th power can be replaced by Kan complexes, and every such replacement is
a complete n-fold Segal space. -/
theorem IntN_isCompleteNFoldSegal (n : ℕ) :
    (∃ (Y : HigherCat.NUpleSimplicialSpace.{0} n) (w : IntN n ⟶ Y),
        (∀ K, HigherCat.IsWeakEquivalence (w.app K)) ∧ ∀ K, SSet.KanComplex (Y.obj K)) ∧
      ∀ (Y : HigherCat.NUpleSimplicialSpace.{0} n) (w : IntN n ⟶ Y),
        (∀ K, HigherCat.IsWeakEquivalence (w.app K)) → (∀ K, SSet.KanComplex (Y.obj K)) →
          HigherCat.IsCompleteNFoldSegal Y :=
  ⟨HigherCat.exists_isWeakEquivalence_app_kanComplex _,
    fun _ w hw hY => IntN.isCompleteNFoldSegal_of_isWeakEquivalence w hw hY⟩

end IntervalSanity

end HigherBord
