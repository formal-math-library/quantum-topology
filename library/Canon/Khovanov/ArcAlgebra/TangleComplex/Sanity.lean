/-
Tests of the complex of a tangle diagram.
-/
import Canon.Khovanov.ArcAlgebra.TangleComplex

/-!
# Tests of the tangle complex

The differential on the summand of a resolution is the signed sum of the saddles times
`(-1) ^ x`, the complex of the vertical segments is `Hⁿ` in degree zero, and the complex is
zero outside the degrees from `-x` to the number of crossings minus `x`; it depends on an
orientation only through the directions at the darts.  The inclusions of the summands commute with
both actions; a kinked cap and a crossing under a cup have different numbers of bottom and top
end points.
-/

namespace KhovanovArc.TangleComplexSanity

open CategoryTheory Limits TangleB RightGradedModuleCat

variable {m n : ℕ} (D : PD (2 * n) (2 * m)) (o : D.Orientation)

theorem isZero_of_out_of_range {i : ℤ}
    (hi : i + D.xCount o < 0 ∨ (D.numCrossings : ℤ) < i + D.xCount o) :
    IsZero ((tangleComplex D o).X i) := by
  have : IsEmpty {L : Finset D.Crossing // (L.card : ℤ) = i + D.xCount o} :=
    ⟨fun L => by
      have h1 := L.2
      have h2 : L.1.card ≤ D.numCrossings :=
        (Finset.card_le_univ _).trans (Fintype.card_fin _).le
      rcases hi with h | h <;> omega⟩
  exact (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun L => isEmptyElim L)

theorem xCount_eq_zero (h : D.numCrossings = 0) : D.xCount o = 0 :=
  Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun c => (Fin.cast h c).elim0)

theorem isZero_of_no_crossing (h : D.numCrossings = 0) {i : ℤ} (hi : i ≠ 0) :
    IsZero ((tangleComplex D o).X i) :=
  isZero_of_out_of_range D o (by rw [xCount_eq_zero D o h, h]; push_cast; omega)

theorem vertexInclusion_mem (L : Finset D.Crossing) {i : ℤ}
    (h : (L.card : ℤ) = i + D.xCount o) (v : Generator D (resolutionAt D L) → ℤ) (z : ℤ)
    (hv : ∀ g, v g ≠ 0 →
      g.degree = z - (2 * (D.xCount o : ℤ) - D.yCount o - L.card)) :
    vertexInclusion D o L h v ∈ ((tangleComplex D o).X i).deg z :=
  (biproduct.ι (fun K : {K : Finset D.Crossing // (K.card : ℤ) = i + D.xCount o} =>
    (tangleCube D (2 * (D.xCount o : ℤ) - D.yCount o)).obj K.1) ⟨L, h⟩).2.2.2 z v hv

theorem d_vertexInclusion (L : Finset D.Crossing) {i : ℤ}
    (h : (L.card : ℤ) = i + D.xCount o) :
    biproduct.ι (fun K : {K : Finset D.Crossing // (K.card : ℤ) = i + D.xCount o} =>
        (tangleCube D (2 * (D.xCount o : ℤ) - D.yCount o)).obj K.1) ⟨L, h⟩ ≫
          (tangleCube D (2 * (D.xCount o : ℤ) - D.yCount o)).totalComplex.d
            (i + D.xCount o) (i + D.xCount o + 1) =
      ∑ a : {a : D.Crossing // a ∉ L},
        (cubeSign D L a.1 • cubeEdge D (2 * (D.xCount o : ℤ) - D.yCount o) a.1 a.2 rfl) ≫
          biproduct.ι (fun K : {K : Finset D.Crossing // (K.card : ℤ) = i + D.xCount o + 1} =>
              (tangleCube D (2 * (D.xCount o : ℤ) - D.yCount o)).obj K.1)
            ⟨insert a.1 L, by rw [Finset.card_insert_of_notMem a.2]; push_cast; omega⟩ := by
  unfold KhovanovB.SkewCube.totalComplex
  dsimp only [CochainComplex.of]
  rw [CochainComplex.of_d]
  exact biproduct.ι_desc _ _

theorem cubeEdge_apply (e : ℤ) {L : Finset D.Crossing} (a : D.Crossing) (ha : a ∉ L)
    (v : Generator D (resolutionAt D L) → ℤ) :
    (cubeEdge D e a ha rfl).1 v =
      saddleMap D (resolutionAt D L) (resolutionAt D (insert a L)) a v :=
  rfl

theorem d_eq_negOnePow (i j : ℤ) : (tangleComplex D o).d i j =
    (D.xCount o : ℤ).negOnePow • (tangleCube D (2 * (D.xCount o : ℤ) - D.yCount o)).totalComplex.d
      (i + D.xCount o) (j + D.xCount o) :=
  rfl

/-- The directions of the closed components without crossings play no role. -/
theorem tangleComplex_congr_out (o' : D.Orientation) (h : o.out = o'.out) :
    tangleComplex D o = tangleComplex D o' := by
  obtain ⟨out, _, _, l⟩ := o
  obtain ⟨out', _, _, l'⟩ := o'
  subst h
  rfl

theorem d_vertexInclusion_of_eq (L : Finset D.Crossing) {i j : ℤ}
    (h : (L.card : ℤ) = i + D.xCount o) (hj : j = i + D.xCount o + 1) :
    biproduct.ι (fun K : {K : Finset D.Crossing // (K.card : ℤ) = i + D.xCount o} =>
        (tangleCube D (2 * (D.xCount o : ℤ) - D.yCount o)).obj K.1) ⟨L, h⟩ ≫
          (tangleCube D (2 * (D.xCount o : ℤ) - D.yCount o)).totalComplex.d
            (i + D.xCount o) j =
      ∑ a : {a : D.Crossing // a ∉ L},
        (cubeSign D L a.1 • cubeEdge D (2 * (D.xCount o : ℤ) - D.yCount o) a.1 a.2 rfl) ≫
          biproduct.ι (fun K : {K : Finset D.Crossing // (K.card : ℤ) = j} =>
              (tangleCube D (2 * (D.xCount o : ℤ) - D.yCount o)).obj K.1)
            ⟨insert a.1 L, by rw [Finset.card_insert_of_notMem a.2]; push_cast; omega⟩ := by
  subst hj
  exact d_vertexInclusion D o L h

/-- The differential of `F(D)` on the summand of a resolution is `(-1) ^ x` times the sum over
the crossings with the `0`-resolution of the saddle with the sign of the edge. -/
theorem tangleComplex_d_apply (L : Finset D.Crossing) {i : ℤ}
    (h : (L.card : ℤ) = i + D.xCount o) (v : Generator D (resolutionAt D L) → ℤ) :
    ((tangleComplex D o).d i (i + 1)).1 (vertexInclusion D o L h v) =
      ((D.xCount o : ℤ).negOnePow : ℤ) • ∑ a : {a : D.Crossing // a ∉ L}, cubeSign D L a.1 •
        vertexInclusion D o (insert a.1 L) (i := i + 1)
          (by rw [Finset.card_insert_of_notMem a.2]; push_cast; omega)
          (saddleMap D (resolutionAt D L) (resolutionAt D (insert a.1 L)) a.1 v) := by
  let ev : ((tangleCube D (2 * (D.xCount o : ℤ) - D.yCount o)).obj L ⟶
      (tangleComplex D o).X (i + 1)) →+ ((tangleComplex D o).X (i + 1)).carrier :=
    AddMonoidHom.mk' (fun φ => φ.1 v) fun _ _ => rfl
  rw [d_eq_negOnePow]
  refine congrArg (((D.xCount o : ℤ).negOnePow : ℤ) • ·)
    ((congrArg ev (d_vertexInclusion_of_eq D o L h (add_right_comm i 1 _))).trans ?_)
  exact (map_sum ev _ _).trans (Finset.sum_congr rfl fun a _ =>
    (congrArg ev (Preadditive.zsmul_comp _ _ _)).trans (map_zsmul ev _ _))

theorem cubeSign_first (L : Finset D.Crossing) (a : D.Crossing) (h : ∀ b ∈ L, a < b) :
    cubeSign D L a = 1 := by
  have : L.filter (· < a) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun b hb => not_lt.2 (h b hb).le
  simp [cubeSign, this]

theorem cubeSign_last (L : Finset D.Crossing) (a : D.Crossing) (h : ∀ b ∈ L, b < a) :
    cubeSign D L a = (-1) ^ L.card := by
  rw [cubeSign, Finset.filter_true_of_mem h]

/-- The complex of the vertical segments is `Hⁿ` in degree zero: the inclusion of the only
summand is bijective, and the internal degree of `Hⁿ` is kept. -/
theorem vertical_complex (n : ℕ) (o : (vertical n).Orientation)
    (h : ((∅ : Finset (vertical n).Crossing).card : ℤ) = 0 + (vertical n).xCount o) :
    Function.Bijective (vertexInclusion (vertical n) o ∅ h) ∧
      (∀ v z, (∀ g, v g ≠ 0 → g.degree = z) →
        vertexInclusion (vertical n) o ∅ h v ∈ ((tangleComplex (vertical n) o).X 0).deg z) ∧
      ∀ i ≠ 0, IsZero ((tangleComplex (vertical n) o).X i) := by
  let f := fun K : {K : Finset (vertical n).Crossing // (K.card : ℤ) = 0 + (vertical n).xCount o} =>
    (tangleCube (vertical n) (2 * ((vertical n).xCount o : ℤ) - (vertical n).yCount o)).obj K.1
  let K₀ : {K : Finset (vertical n).Crossing // (K.card : ℤ) = 0 + (vertical n).xCount o} := ⟨∅, h⟩
  have hu : ∀ K, K = K₀ := fun K => Subtype.ext (Finset.ext fun c => c.elim0)
  have hl : biproduct.π f K₀ ≫ biproduct.ι f K₀ = 𝟙 _ := by
    refine biproduct.hom_ext' _ _ fun K => ?_
    obtain rfl := hu K
    rw [biproduct.ι_π_self_assoc, Category.comp_id]
  refine ⟨⟨fun v w e => ?_, fun u => ⟨(biproduct.π f K₀).1 u, congrArg (fun g => g.1 u) hl⟩⟩,
    fun v z hv => ?_, fun i hi => isZero_of_no_crossing _ o rfl hi⟩
  · have hr : ∀ x, (biproduct.π f K₀).1 ((biproduct.ι f K₀).1 x) = x :=
      fun x => congrArg (fun g => g.1 x) (biproduct.ι_π_self f K₀)
    exact (hr v).symm.trans ((congrArg (biproduct.π f K₀).1 e).trans (hr w))
  · refine vertexInclusion_mem _ o ∅ h v z fun g hg => ?_
    have hy : (vertical n).yCount o = 0 :=
      Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun c => c.elim0)
    rw [hv g hg, xCount_eq_zero _ o rfl, hy, Finset.card_empty]
    simp

/-- A diagram of the unknot with one crossing, in front along `1` and `3` when `t` is true. -/
def oneCrossing (t : Bool) : PD (2 * 0) (2 * 0) where
  numCrossings := 1
  edge := Sum.map (fun x => (x.1, if x.2 = 0 ∨ x.2 = 2 then x.2 + 1 else x.2 - 1)) id
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun _ => t
  loops := 0

/-- Its direction, for which it is positive when `t` is true. -/
def oneCrossingOrientation (t : Bool) : (oneCrossing t).Orientation where
  out := Sum.elim (fun x => x.2 == 1 || x.2 == 2) (Sum.elim Fin.elim0 Fin.elim0)
  out_edge := by revert t; decide
  out_opp := by revert t; decide
  loopDir l := l.elim0

/-- A summand with a basis vector is not zero. -/
theorem not_isZero_of_generator (L : Finset D.Crossing) {i : ℤ}
    (h : (L.card : ℤ) = i + D.xCount o) (v : Generator D (resolutionAt D L)) :
    ¬IsZero ((tangleComplex D o).X i) := by
  intro hz
  let f := fun K : {K : Finset D.Crossing // (K.card : ℤ) = i + D.xCount o} =>
    (tangleCube D (2 * (D.xCount o : ℤ) - D.yCount o)).obj K.1
  have e : biproduct.ι f ⟨L, h⟩ = 0 := hz.eq_of_tgt _ _
  have e' : 𝟙 (f ⟨L, h⟩) = 0 :=
    (biproduct.ι_π_self f ⟨L, h⟩).symm.trans (by rw [e, zero_comp])
  have := congrFun (congrArg (fun g : f ⟨L, h⟩ ⟶ f ⟨L, h⟩ => g.1 (Pi.single v (1 : ℤ))) e') v
  have h' : (Pi.single v (1 : ℤ) : Generator D (resolutionAt D L) → ℤ) v = 0 := this
  rw [Pi.single_eq_same] at h'
  exact one_ne_zero h'

/-- The complex of the positive curl stands in the degrees `0` and `1`, that of the negative one
in the degrees `-1` and `0`. -/
theorem degrees_oneCrossing :
    (¬IsZero ((tangleComplex (oneCrossing true) (oneCrossingOrientation true)).X 0) ∧
      ¬IsZero ((tangleComplex (oneCrossing true) (oneCrossingOrientation true)).X 1) ∧
      IsZero ((tangleComplex (oneCrossing true) (oneCrossingOrientation true)).X (-1))) ∧
    (¬IsZero ((tangleComplex (oneCrossing false) (oneCrossingOrientation false)).X (-1)) ∧
      ¬IsZero ((tangleComplex (oneCrossing false) (oneCrossingOrientation false)).X 0) ∧
      IsZero ((tangleComplex (oneCrossing false) (oneCrossingOrientation false)).X 1)) := by
  have hp : (oneCrossing true).xCount (oneCrossingOrientation true) = 0 := by decide
  have hn : (oneCrossing false).xCount (oneCrossingOrientation false) = 1 := by decide
  have g : ∀ t (L : Finset (oneCrossing t).Crossing),
      Nonempty (Generator (oneCrossing t) (resolutionAt (oneCrossing t) L)) := fun t L =>
    ⟨⟨(⟨Sum.elim (fun i => i.elim0) fun j => j.elim0, by decide⟩,
      ⟨Sum.elim (fun i => i.elim0) fun j => j.elim0, by decide⟩), fun _ => false⟩⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact not_isZero_of_generator _ _ ∅ (by rw [hp]; rfl) (g true ∅).some
  · exact not_isZero_of_generator _ _ Finset.univ (by rw [hp]; rfl) (g true _).some
  · exact isZero_of_out_of_range _ _ (by rw [hp]; norm_num)
  · exact not_isZero_of_generator _ _ ∅ (by rw [hn]; rfl) (g false ∅).some
  · exact not_isZero_of_generator _ _ Finset.univ (by rw [hn]; rfl) (g false _).some
  · exact isZero_of_out_of_range _ _ (by rw [hn]; exact Or.inr (by show (1 : ℤ) < 1 + 1; norm_num))

/-- Before the curl is switched on, a labelling of degree `d` stands in the degree `d - 1` of
the positive and `d + 2` of the negative curl. -/
theorem degree_shift_oneCrossing :
    (∀ g : Generator (oneCrossing true) (resolutionAt (oneCrossing true) ∅),
      ∀ h : ((∅ : Finset (oneCrossing true).Crossing).card : ℤ) =
          0 + (oneCrossing true).xCount (oneCrossingOrientation true),
        vertexInclusion (oneCrossing true) (oneCrossingOrientation true) ∅ h (Pi.single g 1) ∈
          ((tangleComplex (oneCrossing true) (oneCrossingOrientation true)).X 0).deg
            (g.degree - 1)) ∧
    ∀ g : Generator (oneCrossing false) (resolutionAt (oneCrossing false) ∅),
      ∀ h : ((∅ : Finset (oneCrossing false).Crossing).card : ℤ) =
          -1 + (oneCrossing false).xCount (oneCrossingOrientation false),
        vertexInclusion (oneCrossing false) (oneCrossingOrientation false) ∅ h (Pi.single g 1) ∈
          ((tangleComplex (oneCrossing false) (oneCrossingOrientation false)).X (-1)).deg
            (g.degree + 2) := by
  have cp : (oneCrossing true).xCount (oneCrossingOrientation true) = 0 ∧
      (oneCrossing true).yCount (oneCrossingOrientation true) = 1 := by decide
  have cn : (oneCrossing false).xCount (oneCrossingOrientation false) = 1 ∧
      (oneCrossing false).yCount (oneCrossingOrientation false) = 0 := by decide
  constructor <;> intro g h <;> refine vertexInclusion_mem _ _ ∅ h _ _ fun g' hg' => ?_
  all_goals
    rcases eq_or_ne g' g with rfl | hne
    · simp [cp.1, cp.2, cn.1, cn.2]
    · exact absurd (Pi.single_eq_of_ne hne 1) hg'

theorem vertexInclusion_congr {L L' : Finset D.Crossing} (e : L = L') {i : ℤ}
    (h : (L.card : ℤ) = i + D.xCount o) (h' : (L'.card : ℤ) = i + D.xCount o)
    (g : ∀ K : Finset D.Crossing, Generator D (resolutionAt D K) → ℤ) :
    vertexInclusion D o L h (g L) = vertexInclusion D o L' h' (g L') := by
  subst e
  rfl

/-- At the positive curl the differential is the saddle, with a coefficient `1`. -/
theorem d_oneCrossing : ∀ (h₀ : ((∅ : Finset (oneCrossing true).Crossing).card : ℤ) =
      0 + (oneCrossing true).xCount (oneCrossingOrientation true))
    (h₁ : ((Finset.univ : Finset (oneCrossing true).Crossing).card : ℤ) =
      1 + (oneCrossing true).xCount (oneCrossingOrientation true)),
    ∃ (g : Generator (oneCrossing true) (resolutionAt (oneCrossing true) ∅))
      (u : Generator (oneCrossing true) (resolutionAt (oneCrossing true) Finset.univ))
      (w : Generator (oneCrossing true) (resolutionAt (oneCrossing true) Finset.univ) → ℤ),
      ((tangleComplex (oneCrossing true) (oneCrossingOrientation true)).d 0 1).1
          (vertexInclusion (oneCrossing true) (oneCrossingOrientation true) ∅ h₀ (Pi.single g 1)) =
        vertexInclusion (oneCrossing true) (oneCrossingOrientation true) Finset.univ h₁ w ∧
      w u = 1 := by
  intro h₀ h₁
  let C := oneCrossing true
  obtain ⟨g, u, hgu⟩ : ∃ g : Generator C (resolutionAt C ∅),
      ∃ u : Generator C (resolutionAt C Finset.univ),
        saddleMap C (resolutionAt C ∅) (resolutionAt C Finset.univ) (0 : Fin 1) (Pi.single g 1) u =
          1 := by
    decide +kernel
  refine ⟨g, u, saddleMap C (resolutionAt C ∅) (resolutionAt C Finset.univ) (0 : Fin 1)
    (Pi.single g 1), ?_, hgu⟩
  refine (tangleComplex_d_apply C (oneCrossingOrientation true) ∅ h₀ (Pi.single g 1)).trans ?_
  have hx : ((C.xCount (oneCrossingOrientation true) : ℤ).negOnePow : ℤ) = 1 := by
    rw [show C.xCount (oneCrossingOrientation true) = 0 by decide]
    simp
  have hs : cubeSign C ∅ (0 : Fin 1) = 1 :=
    cubeSign_first C ∅ _ fun b hb => absurd hb (Finset.notMem_empty b)
  rw [hx, one_smul]
  refine (Fintype.sum_eq_single ⟨(0 : Fin 1), Finset.notMem_empty _⟩
    fun b hb => absurd (Subtype.ext (Fin.fin_one_eq_zero b.1)) hb).trans ?_
  refine ((congrArg (· • _) hs).trans (one_smul ℤ _)).trans ?_
  exact vertexInclusion_congr C (oneCrossingOrientation true)
    (Finset.ext fun b =>
      iff_of_true (Finset.mem_insert.2 (Or.inl (Fin.fin_one_eq_zero b))) (Finset.mem_univ b)) _ _
    fun K => saddleMap C (resolutionAt C ∅) (resolutionAt C K) (0 : Fin 1) (Pi.single g 1)

/-- The inclusion of a summand has no kernel. -/
theorem vertexInclusion_eq_zero (L : Finset D.Crossing) {i : ℤ}
    (h : (L.card : ℤ) = i + D.xCount o) (v : Generator D (resolutionAt D L) → ℤ)
    (e : vertexInclusion D o L h v = 0) : v = 0 := by
  let f := fun K : {K : Finset D.Crossing // (K.card : ℤ) = i + D.xCount o} =>
    (tangleCube D (2 * (D.xCount o : ℤ) - D.yCount o)).obj K.1
  have e' := (congrArg (fun φ : f ⟨L, h⟩ ⟶ f ⟨L, h⟩ => φ.1 v)
    (biproduct.ι_π_self f ⟨L, h⟩)).symm.trans
      ((congrArg (biproduct.π f ⟨L, h⟩).1 e).trans (map_zero _))
  exact e'

/-- The positive curl starts from its 0-resolution, which has two circles and so a generator in
the degree `2 - 1`; the 1-resolution at the other end has one circle and none in that degree. -/
theorem oriented_resolution_oneCrossing :
    (∃ v ∈ ((tangleComplex (oneCrossing true) (oneCrossingOrientation true)).X 0).deg 1, v ≠ 0) ∧
      ∀ g : Generator (oneCrossing true) (resolutionAt (oneCrossing true) Finset.univ),
        g.degree - 1 - 1 ≠ 1 := by
  refine ⟨?_, by decide +kernel⟩
  obtain ⟨g, hg⟩ : ∃ g : Generator (oneCrossing true) (resolutionAt (oneCrossing true) ∅),
      g.degree - 1 = 1 := by decide +kernel
  have h : ((∅ : Finset (oneCrossing true).Crossing).card : ℤ) =
      0 + (oneCrossing true).xCount (oneCrossingOrientation true) := by
    rw [show (oneCrossing true).xCount (oneCrossingOrientation true) = 0 by decide]
    rfl
  have hm := degree_shift_oneCrossing.1 g h
  rw [hg] at hm
  refine ⟨_, hm, fun e => ?_⟩
  exact Pi.single_ne_zero_iff.2 one_ne_zero
    (vertexInclusion_eq_zero (oneCrossing true) (oneCrossingOrientation true) ∅ h _ e)

/-- A degree of the complex in which a single resolution stands is that resolution's group. -/
theorem nonempty_equiv_of_unique (L : Finset D.Crossing) {i : ℤ}
    (h : (L.card : ℤ) = i + D.xCount o)
    (hu : ∀ K : Finset D.Crossing, (K.card : ℤ) = i + D.xCount o → K = L) :
    Nonempty (((tangleComplex D o).X i).carrier ≃+ (Generator D (resolutionAt D L) → ℤ)) := by
  let f := fun K : {K : Finset D.Crossing // (K.card : ℤ) = i + D.xCount o} =>
    (tangleCube D (2 * (D.xCount o : ℤ) - D.yCount o)).obj K.1
  let K₀ : {K : Finset D.Crossing // (K.card : ℤ) = i + D.xCount o} := ⟨L, h⟩
  have hl : biproduct.π f K₀ ≫ biproduct.ι f K₀ = 𝟙 _ := by
    refine biproduct.hom_ext' _ _ fun K => ?_
    obtain rfl : K = K₀ := Subtype.ext (hu K.1 K.2)
    rw [biproduct.ι_π_self_assoc, Category.comp_id]
  exact ⟨{ toFun := (biproduct.π f K₀).1
           invFun := (biproduct.ι f K₀).1
           left_inv := fun u => congrArg (fun g => g.1 u) hl
           right_inv := fun x => congrArg (fun g => g.1 x) (biproduct.ι_π_self f K₀)
           map_add' := fun x y => map_add (biproduct.π f K₀).1 x y }⟩

/-- The resolution with no crossing switched is the 0-resolution: it closes the positive curl to
two circles and the negative one to a single circle, so the first stands in degree `0` as
`A ⊗ A` before the `A` in degree `1`, the second in degree `-1` as `A` before `A ⊗ A`. -/
theorem rank_oneCrossing :
    let P := tangleComplex (oneCrossing true) (oneCrossingOrientation true)
    let N := tangleComplex (oneCrossing false) (oneCrossingOrientation false)
    (Nonempty ((P.X 0).carrier ≃+ (Fin 4 → ℤ)) ∧ Nonempty ((P.X 1).carrier ≃+ (Fin 2 → ℤ))) ∧
      Nonempty ((N.X (-1)).carrier ≃+ (Fin 2 → ℤ)) ∧ Nonempty ((N.X 0).carrier ≃+ (Fin 4 → ℤ)) := by
  have hp : (oneCrossing true).xCount (oneCrossingOrientation true) = 0 := by decide
  have hn : (oneCrossing false).xCount (oneCrossingOrientation false) = 1 := by decide
  have key : ∀ (t : Bool) (i : ℤ) (L : Finset (oneCrossing t).Crossing) (k : ℕ),
      (L.card : ℤ) = i + (oneCrossing t).xCount (oneCrossingOrientation t) →
      Fintype.card (Generator (oneCrossing t) (resolutionAt (oneCrossing t) L)) = k →
      Nonempty (((tangleComplex (oneCrossing t) (oneCrossingOrientation t)).X i).carrier ≃+
        (Fin k → ℤ)) := by
    intro t i L k h hk
    obtain ⟨e⟩ := nonempty_equiv_of_unique _ (oneCrossingOrientation t) L h fun K hK => by
      have hc : K.card = L.card := by omega
      have h1 : ∀ t, ∀ A B : Finset (oneCrossing t).Crossing, A.card = B.card → A = B := by
        decide
      exact h1 t K L hc
    exact ⟨e.trans (AddEquiv.arrowCongr (Fintype.equivFinOfCardEq hk) (AddEquiv.refl ℤ))⟩
  refine ⟨⟨key true 0 ∅ 4 (by rw [hp]; rfl) ?_, key true 1 Finset.univ 2 (by rw [hp]; rfl) ?_⟩,
    key false (-1) ∅ 2 (by rw [hn]; rfl) ?_, key false 0 Finset.univ 4 (by rw [hn]; rfl) ?_⟩
  all_goals decide +kernel

/-- Both arc algebras act on a summand of the complex as they act on the bimodule of its
resolution. -/
theorem vertexInclusion_smul (L : Finset D.Crossing) {i : ℤ}
    (h : (L.card : ℤ) = i + D.xCount o) (x : ArcAlgebra m) (y : ArcAlgebra n)
    (v : Generator D (resolutionAt D L) → ℤ) :
    vertexInclusion D o L h (leftMul D (resolutionAt D L) x v) =
        x • vertexInclusion D o L h v ∧
      vertexInclusion D o L h (rightMul D (resolutionAt D L) v y) =
        MulOpposite.op y • vertexInclusion D o L h v :=
  ⟨(biproduct.ι (fun K : {K : Finset D.Crossing // (K.card : ℤ) = i + D.xCount o} =>
      (tangleCube D (2 * (D.xCount o : ℤ) - D.yCount o)).obj K.1) ⟨L, h⟩).2.1 x v,
    (biproduct.ι (fun K : {K : Finset D.Crossing // (K.card : ℤ) = i + D.xCount o} =>
      (tangleCube D (2 * (D.xCount o : ℤ) - D.yCount o)).obj K.1) ⟨L, h⟩).2.2.1
        (MulOpposite.op y) v⟩

/-- A cap with a positive kink: two end points below, none above, one crossing whose ends `2` and
`3` are joined. -/
def kinkedCap : PD (2 * 1) (2 * 0) where
  numCrossings := 1
  edge := Sum.elim
    (fun x => if x.2 = 0 then Sum.inr (Sum.inl 0) else if x.2 = 1 then Sum.inr (Sum.inl 1)
      else Sum.inl (x.1, if x.2 = 2 then 3 else 2))
    (Sum.elim (fun i => Sum.inl (0, if i = 0 then 0 else 1)) Fin.elim0)
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun _ => true
  loops := 0

/-- The strand of the kinked cap runs from the left end point to the right one. -/
def kinkedCapOrientation : kinkedCap.Orientation where
  out := Sum.elim (fun x => x.2 == 1 || x.2 == 2) (Sum.elim (fun i => i == 0) Fin.elim0)
  out_edge := by decide
  out_opp := by decide
  loopDir l := l.elim0

/-- Value with different numbers of end points. The complex of a cap with a positive kink has
`A ⊗ A` in degree `0`, in the internal degrees `-2`, `0`, `0`, `2`, and `A` in degree `1`, in
`-2`, `0`, and the saddle maps onto the latter: what is left is the cap's `H¹` in `0` and `2`. -/
theorem kinkedCap_complex :
    (kinkedCap.xCount kinkedCapOrientation = 0 ∧ kinkedCap.yCount kinkedCapOrientation = 1) ∧
    (∀ (h : ((∅ : Finset kinkedCap.Crossing).card : ℤ) = 0 + kinkedCap.xCount kinkedCapOrientation)
      (g : Generator kinkedCap (resolutionAt kinkedCap ∅)),
      vertexInclusion kinkedCap kinkedCapOrientation ∅ h (Pi.single g 1) ∈
          ((tangleComplex kinkedCap kinkedCapOrientation).X 0).deg (g.degree - 1) ∧
        g.degree - 1 ∈ ({-2, 0, 2} : Finset ℤ)) ∧
    (∀ (h : ((Finset.univ : Finset kinkedCap.Crossing).card : ℤ) =
          1 + kinkedCap.xCount kinkedCapOrientation)
      (g : Generator kinkedCap (resolutionAt kinkedCap Finset.univ)),
      vertexInclusion kinkedCap kinkedCapOrientation Finset.univ h (Pi.single g 1) ∈
          ((tangleComplex kinkedCap kinkedCapOrientation).X 1).deg (g.degree - 2) ∧
        g.degree - 2 ∈ ({-2, 0} : Finset ℤ)) ∧
    Fintype.card (Generator kinkedCap (resolutionAt kinkedCap ∅)) = 4 ∧
    Fintype.card (Generator kinkedCap (resolutionAt kinkedCap Finset.univ)) = 2 ∧
    ∀ w : Generator kinkedCap (resolutionAt kinkedCap Finset.univ),
      ∃ v : Generator kinkedCap (resolutionAt kinkedCap ∅),
        saddleMap kinkedCap (resolutionAt kinkedCap ∅) (resolutionAt kinkedCap Finset.univ)
          (0 : Fin 1) (Pi.single v 1) = Pi.single w 1 := by
  have c : kinkedCap.xCount kinkedCapOrientation = 0 ∧
      kinkedCap.yCount kinkedCapOrientation = 1 := by decide
  refine ⟨c, fun h g => ⟨?_, ?_⟩, fun h g => ⟨?_, ?_⟩, by decide +kernel, by decide +kernel,
    by decide +kernel⟩
  · refine vertexInclusion_mem _ _ ∅ h _ _ fun g' hg' => ?_
    rcases eq_or_ne g' g with rfl | hne
    · simp [c.1, c.2]
    · exact absurd (Pi.single_eq_of_ne hne 1) hg'
  · revert g; decide +kernel
  · refine vertexInclusion_mem _ _ Finset.univ h _ _ fun g' hg' => ?_
    rcases eq_or_ne g' g with rfl | hne
    · rw [c.1, c.2, show (Finset.univ : Finset kinkedCap.Crossing).card = 1 from rfl]
      omega
    · exact absurd (Pi.single_eq_of_ne hne 1) hg'
  · revert g; decide +kernel

/-- A crossing of two upward strands under a cup: two end points below, four above. -/
def crossingUnderCup : PD (2 * 1) (2 * 2) where
  numCrossings := 1
  edge := Sum.elim
    (fun x => if x.2 = 0 then Sum.inr (Sum.inl 0) else if x.2 = 1 then Sum.inr (Sum.inl 1)
      else if x.2 = 2 then Sum.inr (Sum.inr 3) else Sum.inr (Sum.inr 0))
    (Sum.elim (fun i => Sum.inl (0, if i = 0 then 0 else 1))
      fun j => if j = 0 then Sum.inl (0, 3) else if j = 3 then Sum.inl (0, 2)
        else Sum.inr (Sum.inr (if j = 1 then 2 else 1)))
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun _ => false
  loops := 0

/-- Its directions. -/
def crossingUnderCupOrientation : crossingUnderCup.Orientation where
  out := Sum.elim (fun x => x.2 == 2 || x.2 == 3) (Sum.elim (fun _ => true) fun j => j == 1)
  out_edge := by decide
  out_opp := by decide
  loopDir l := l.elim0

/-- The only matching of two points. -/
abbrev onePair : Matching 1 :=
  ⟨Sum.elim (fun i => i.elim0) ![Sum.inr 1, Sum.inr 0], by decide⟩

/-- The matchings of four points: one arc inside the other, and two side by side. -/
abbrev nestedPairs : Matching 2 :=
  ⟨Sum.elim (fun i => i.elim0) ![Sum.inr 3, Sum.inr 2, Sum.inr 1, Sum.inr 0], by decide⟩

/-- Two arcs side by side. -/
abbrev adjacentPairs : Matching 2 :=
  ⟨Sum.elim (fun i => i.elim0) ![Sum.inr 1, Sum.inr 0, Sum.inr 3, Sum.inr 2], by decide⟩

/-- Value of the two actions with one crossing and different numbers of end points. The
0-resolution closed by the nested matching is two circles; `1 ⊗ 1` stands there in the degree
`-2`, is sent by the element `1` of `H²` to the `1` of the closure by the adjacent matching, a
single circle, in the degree `-1`, and `X` of `H¹` sends that to `X`, in the degree `1`. -/
theorem actions_crossingUnderCup
    (h : ((∅ : Finset crossingUnderCup.Crossing).card : ℤ) =
      0 + crossingUnderCup.xCount crossingUnderCupOrientation) :
    let D := crossingUnderCup
    let s := resolutionAt D ∅
    let x : Generator (vertical 2) (verticalState 2) :=
      ⟨(nestedPairs, adjacentPairs), fun _ => false⟩
    let y : Generator (vertical 1) (verticalState 1) := ⟨(onePair, onePair), fun _ => true⟩
    let v : Generator D s := ⟨(onePair, nestedPairs), fun _ => false⟩
    let w : Generator D s := ⟨(onePair, adjacentPairs), fun _ => false⟩
    let w' : Generator D s := ⟨(onePair, adjacentPairs), fun _ => true⟩
    let ι := vertexInclusion D crossingUnderCupOrientation ∅ h
    ι (Pi.single v 1) ∈ ((tangleComplex D crossingUnderCupOrientation).X 0).deg (-2) ∧
      (show ArcAlgebra 2 from Pi.single x 1) • ι (Pi.single v 1) = ι (Pi.single w 1) ∧
      MulOpposite.op (show ArcAlgebra 1 from Pi.single y 1) • ι (Pi.single w 1) =
        ι (Pi.single w' 1) ∧
      w'.degree - 1 = 1 := by
  intro D s x y v w w' ι
  have c : D.xCount crossingUnderCupOrientation = 0 ∧
      D.yCount crossingUnderCupOrientation = 1 := by decide
  have hiff : ∀ (t : Bool) (u : Generator D s),
      u = ⟨(onePair, adjacentPairs), fun _ => t⟩ ↔
        u.1 = (onePair, adjacentPairs) ∧ ∀ C, u.2 C = t := by
    rintro t ⟨p, ℓ⟩
    constructor
    · intro e
      cases e
      exact ⟨rfl, fun _ => rfl⟩
    · rintro ⟨e : p = (onePair, adjacentPairs), hC : ∀ C, ℓ C = t⟩
      subst e
      exact congrArg (Sigma.mk _) (funext hC)
  have hleft : ∀ p : Generator (vertical 2) (verticalState 2),
      p.1 = (nestedPairs, adjacentPairs) → (∀ C, p.2 C = false) → ∀ q : Generator D s,
      q.1 = (onePair, nestedPairs) → (∀ C, q.2 C = false) → ∀ u : Generator D s,
      leftCoeff D s p q u =
        if u.1 = (onePair, adjacentPairs) ∧ ∀ C, u.2 C = false then 1 else 0 := by
    decide +kernel
  have hright : ∀ q : Generator D s, q.1 = (onePair, adjacentPairs) → (∀ C, q.2 C = false) →
      ∀ p : Generator (vertical 1) (verticalState 1), p.1 = (onePair, onePair) →
      (∀ C, p.2 C = true) → ∀ u : Generator D s, rightCoeff D s q p u =
        if u.1 = (onePair, adjacentPairs) ∧ ∀ C, u.2 C = true then 1 else 0 := by
    decide +kernel
  have hl : leftMul D s (Pi.single x 1) (Pi.single v 1) = Pi.single w 1 := by
    funext u
    rw [leftMul, show bilinearOfCoeff (leftCoeff D s) (Pi.single x 1) (Pi.single v 1) u =
      leftCoeff D s x v u by simp [bilinearOfCoeff, Pi.single_apply], Pi.single_apply, hleft x rfl (fun _ => rfl) v rfl (fun _ => rfl) u]
    exact if_congr (hiff false u).symm rfl rfl
  have hr : rightMul D s (Pi.single w 1) (Pi.single y 1) = Pi.single w' 1 := by
    funext u
    rw [rightMul, show bilinearOfCoeff (rightCoeff D s) (Pi.single w 1) (Pi.single y 1) u =
      rightCoeff D s w y u by simp [bilinearOfCoeff, Pi.single_apply], Pi.single_apply, hright w rfl (fun _ => rfl) y rfl (fun _ => rfl) u]
    exact if_congr (hiff true u).symm rfl rfl
  refine ⟨vertexInclusion_mem _ _ ∅ h _ _ fun g hg => ?_, ?_, ?_, by decide +kernel⟩
  · rcases eq_or_ne g v with rfl | hne
    · rw [show v.degree = -1 by decide +kernel, c.1, c.2]
      rfl
    · exact absurd (Pi.single_eq_of_ne (M := fun _ : Generator D s => ℤ) hne 1) hg
  · exact ((vertexInclusion_smul D crossingUnderCupOrientation ∅ h (Pi.single x 1) 0
      (Pi.single v 1)).1).symm.trans (congrArg ι hl)
  · exact ((vertexInclusion_smul D crossingUnderCupOrientation ∅ h 0 (Pi.single y 1)
      (Pi.single w 1)).2).symm.trans (congrArg ι hr)

end KhovanovArc.TangleComplexSanity
