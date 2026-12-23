import Canon.Lemmas.ComplementaryLemmas.TotTower.PathComplex
import Canon.Lemmas.ComplementaryLemmas.TotTower.Stage

/-!
# Loops and the first stages of the tower of paths

For the cosimplicial spectrum of loops, paths and points of a spectrum `Z`, the stage of index `0`
of the tower of total spectra is the loop spectrum of `Z`, and it is a retract of the stage of index
`1`.
-/

universe u

open CategoryTheory SequentialSpectrum
open scoped Simplicial unitInterval

noncomputable section

namespace ComplementaryLemmas.PathComplex

section Weight

variable {l m n : ℕ}

/-- The weight at a vertex depends continuously on the point of the simplex. -/
theorem continuous_weight (f : Fin (n + 1) → Fin (m + 1)) (j : Fin (m + 1)) :
    Continuous fun z : stdSimplex ℝ (Fin (n + 1)) => stdSimplex.map f z j :=
  (continuous_apply j).comp (continuous_subtype_val.comp (stdSimplex.continuous_map f))

/-- The weight that the image of a point of `Δⁿ` under a map of vertices has at the vertex `j`. -/
def weight (f : Fin (n + 1) → Fin (m + 1)) (j : Fin (m + 1)) : C(stdSimplex ℝ (Fin (n + 1)), I) :=
  ⟨fun z => ⟨stdSimplex.map f z j, stdSimplex.zero_le _ _, stdSimplex.le_one _ _⟩,
    Continuous.subtype_mk (continuous_weight f j) _⟩

/-- The weight for a composite map of vertices. -/
theorem weight_comp (f : Fin (l + 1) → Fin (n + 1)) (g : Fin (n + 1) → Fin (m + 1))
    (j : Fin (m + 1)) (z : stdSimplex ℝ (Fin (l + 1))) :
    weight g j (stdSimplex.map f z) = weight (g ∘ f) j z :=
  Subtype.ext (congrArg (fun w : stdSimplex ℝ (Fin (m + 1)) => w j)
    (stdSimplex.map_comp_apply f g z))

/-- The weight at a vertex that is not in the image is `0`. -/
theorem weight_eq_zero {f : Fin (n + 1) → Fin (m + 1)} {j : Fin (m + 1)} (h : ∀ i, f i ≠ j)
    (z : stdSimplex ℝ (Fin (n + 1))) : weight f j z = 0 :=
  Subtype.ext ((FunOnFinite.linearMap_apply_apply ℝ ℝ _ _ _).trans
    (Finset.sum_eq_zero fun i hi => (h i (Finset.mem_filter.1 hi).2).elim))

/-- The weight at the only vertex in the image is `1`. -/
theorem weight_eq_one {f : Fin (n + 1) → Fin (m + 1)} {j : Fin (m + 1)} (h : ∀ i, f i = j)
    (z : stdSimplex ℝ (Fin (n + 1))) : weight f j z = 1 := by
  refine Subtype.ext ((FunOnFinite.linearMap_apply_apply ℝ ℝ _ _ _).trans ?_)
  rw [Finset.filter_true_of_mem fun i _ => h i]
  exact stdSimplex.sum_eq_one z

/-- The weight depends only on the vertices that are sent to the vertex `j`. -/
theorem weight_congr {f : Fin (n + 1) → Fin (m + 1)} {g : Fin (n + 1) → Fin (l + 1)}
    {j : Fin (m + 1)} {j' : Fin (l + 1)} (h : ∀ i, f i = j ↔ g i = j')
    (z : stdSimplex ℝ (Fin (n + 1))) : weight f j z = weight g j' z :=
  Subtype.ext ((FunOnFinite.linearMap_apply_apply ℝ ℝ _ _ _).trans
    ((Finset.sum_congr (Finset.filter_congr fun i _ => h i) fun _ _ => rfl).trans
      (FunOnFinite.linearMap_apply_apply ℝ ℝ _ _ _).symm))

end Weight

/-- The map of vertices of a map in the simplex category. -/
def vertexMap {n m : ℕ} (g : ⦋n⦌ ⟶ ⦋m⦌) (i : Fin (n + 1)) : Fin (m + 1) := g.toOrderHom i

section Family

variable {n : ℕ} {W : Type*} [TopologicalSpace W] {w : W} (l : Path w w)
  (z : stdSimplex ℝ (Fin (n + 1)))

/-- The paths at a point of a simplex that a loop defines: the parts of the loop up to the weight at
the vertex `1`. -/
def initialPart (g : ⦋n⦌ ⟶ ⦋1⦌) : C(I, W) :=
  ⟨fun s => l (weight (vertexMap g) 1 z * s),
    l.continuous.comp (continuous_const.mul continuous_id)⟩

/-- The points at a point of a simplex that a loop defines: the end points of the parts of the loop
on the face opposite to `0`, and the base point elsewhere. -/
def endPoint (g : ⦋n⦌ ⟶ ⦋2⦌) : W :=
  if vertexMap g 0 = 0 then w else l (weight (vertexMap g) 2 z)

/-- The parts of a loop and their end points are compatible. -/
theorem isCompatible_initialPart : IsCompatible w (initialPart l z) (endPoint l z) where
  start g := (congrArg l (mul_zero _)).trans l.source
  const s := (congrArg l ((congrArg (· * s) (weight_eq_zero (fun _ => zero_ne_one) z)).trans
    (zero_mul s))).trans l.source
  face g := by
    have h (i : Fin (n + 1)) : vertexMap (g ≫ SimplexCategory.δ 0) i = (vertexMap g i).succ := rfl
    refine (if_neg ((h 0).trans_ne (Fin.succ_ne_zero _))).trans (congrArg l ?_)
    refine (weight_congr (fun i => ?_) z).trans (mul_one _).symm
    rw [h i]
    exact Fin.succ_inj (b := 1)
  other g i := by
    by_cases h : vertexMap g 0 = 0
    · refine if_pos ?_
      change i.succ.succAbove (vertexMap g 0) = 0
      rw [h]
      rfl
    · have h' (j : Fin (n + 1)) : vertexMap g j = 1 :=
        Fin.eq_one_of_ne_zero _ fun e => h (Fin.le_zero_iff.1 (e ▸ g.toOrderHom.monotone j.zero_le))
      have e (j : Fin (n + 1)) : vertexMap (g ≫ SimplexCategory.δ i.succ) j =
          i.succ.succAbove 1 := congrArg i.succ.succAbove (h' j)
      refine (if_neg ((e 0).trans_ne (Fin.succAbove_ne_zero i.succ_ne_zero (by decide)))).trans ?_
      fin_cases i
      · exact (congrArg l (weight_eq_one (f := vertexMap _) (j := 2) e z)).trans l.target
      · exact (congrArg l (weight_eq_zero (fun j hj => absurd ((e j).symm.trans hj) (by decide))
          z)).trans l.source

/-- The path of the constant map at `1` is the loop. -/
theorem initialPart_const_one (s : I) : initialPart l z (SimplexCategory.const _ _ 1) s = l s :=
  congrArg l ((congrArg (· * s) (weight_eq_one (fun _ => rfl) z)).trans (one_mul s))

end Family

/-- The weights of the vertex of a simplex of dimension `0` are end points of the interval. -/
theorem apply_weight_eq {m : ℕ} {W : Type*} [TopologicalSpace W] {w : W} (l : Path w w)
    (f : Fin 1 → Fin (m + 1)) (j : Fin (m + 1)) (z : stdSimplex ℝ (Fin 1)) :
    l (weight f j z) = w := by
  have e (i : Fin 1) : f i = f 0 := congrArg f (Subsingleton.elim i 0)
  by_cases h : f 0 = j
  · exact (congrArg l (weight_eq_one (fun i => (e i).trans h) z)).trans l.target
  · exact (congrArg l (weight_eq_zero (fun i => (e i).trans_ne h) z)).trans l.source

variable (Z : SequentialSpectrum.{u})

/-- The parts of the loops of a spectrum, as a map in the loop and in the point of the simplex. -/
def loopFamily (k n : ℕ) :
    C(Path (Z.base k) (Z.base k) × stdSimplex ℝ (Fin (n + 1)), (level Z ⦋n⦌).space k) :=
  ⟨fun x => ⟨(initialPart x.1 x.2, endPoint x.1 x.2), isCompatible_initialPart x.1 x.2⟩, by
    refine Continuous.subtype_mk ((continuous_pi fun g => ?_).prodMk (continuous_pi fun g => ?_)) _
    · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      exact continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
        (((weight (vertexMap g) 1).continuous.comp
          (continuous_snd.comp continuous_fst)).mul continuous_snd))
    · unfold endPoint
      split_ifs
      · exact continuous_const
      · exact continuous_eval.comp (continuous_fst.prodMk
          ((weight (vertexMap g) 2).continuous.comp continuous_snd))⟩

/-- The map of the loop spectrum to the stage of index `1` of the tower. -/
def ofLoop : Z.loop ⟶ totSpectrum (object Z) 2 where
  app k := ⟨fun l => ⟨fun n => (loopFamily Z k n.1).curry l, fun n h i z => by
      obtain rfl : n = 0 := by
        have h : n + 1 < 2 := Nat.cast_lt.1 h
        omega
      refine Subtype.ext (Prod.ext (funext fun g => ContinuousMap.ext fun s => ?_)
        (funext fun g => ?_))
      · exact congrArg (fun a => l (a * s)) (weight_comp _ _ 1 z)
      · refine Eq.trans (b := Z.base k) ?_ ?_
        · refine ite_eq_left_iff.2 fun _ => ?_
          exact (congrArg l (weight_comp _ _ 2 z)).trans (apply_weight_eq l _ 2 z)
        · exact (ite_eq_left_iff.2 fun _ => apply_weight_eq l _ 2 z).symm⟩,
    Continuous.subtype_mk (continuous_pi fun n => (loopFamily Z k n.1).curry.continuous) _⟩
  app_base k := by
    refine Subtype.ext (funext fun n => ContinuousMap.ext fun z => Subtype.ext
      (Prod.ext (funext fun g => ContinuousMap.ext fun s => ?_) (funext fun g => ?_)))
    · rfl
    · exact ite_self _
  app_structMap k t l := by
    refine Subtype.ext (funext fun n => ContinuousMap.ext fun z => Subtype.ext
      (Prod.ext (funext fun g => ContinuousMap.ext fun s => ?_) (funext fun g => ?_)))
    · rfl
    · change endPoint _ z g = Z.structMap k (t, endPoint l z g)
      unfold endPoint
      split_ifs
      exacts [(Z.structMap_base k t).symm, rfl]

/-- In a family over `⦋0⦌` all points are the base point. -/
theorem point_eq_base {W : Type*} [TopologicalSpace W] {w : W} {p : (⦋0⦌ ⟶ ⦋1⦌) → C(I, W)}
    {q : (⦋0⦌ ⟶ ⦋2⦌) → W} (h : IsCompatible w p q) (g : ⦋0⦌ ⟶ ⦋2⦌) : q g = w := by
  rw [SimplexCategory.eq_const_of_zero g]
  generalize g.toOrderHom 0 = j
  fin_cases j
  exacts [h.other (SimplexCategory.const _ _ 0) 0, h.other (SimplexCategory.const _ _ 1) 1,
    h.other (SimplexCategory.const _ _ 1) 0]

/-- The loop of a family over `⦋0⦌`: its path for the constant map at `1`. -/
def loopOfPoint : level Z ⦋0⦌ ⟶ Z.loop where
  app _ := ⟨fun y => ⟨y.1.1 (SimplexCategory.const _ _ 1), y.2.start _,
    (y.2.face _).symm.trans (point_eq_base y.2 _)⟩, continuous_induced_rng.2 (continuous_path _)⟩
  app_base _ := rfl
  app_structMap _ _ _ := rfl

/-- The value of a family at the vertex of the simplex of dimension `0`. -/
def atVertex (N : ℕ∞) (h : 0 < N) : totSpectrum (object Z) N ⟶ level Z ⦋0⦌ where
  app k := ⟨fun f => f.1 ⟨0, h⟩ (default : stdSimplex ℝ (Fin 1)),
    (continuous_eval_const (default : stdSimplex ℝ (Fin 1))).comp
      (TotStage.continuous_level (Y := cosimplicialLevel (object Z) k) ⟨0, h⟩)⟩
  app_base _ := rfl
  app_structMap _ _ _ := rfl

/-- The loop of a family over the simplices of small dimension. -/
def toLoop (N : ℕ∞) (h : 0 < N) : totSpectrum (object Z) N ⟶ Z.loop :=
  atVertex Z N h ≫ loopOfPoint Z

/-- The loop spectrum is a retract of the stage of index `1`. -/
theorem ofLoop_toLoop : ofLoop Z ≫ toLoop Z 2 two_pos = 𝟙 _ :=
  hom_ext fun _ l => Path.ext (funext fun s =>
    initialPart_const_one l (default : stdSimplex ℝ (Fin 1)) s)

/-- A family over `⦋0⦌` is determined by its loop. -/
theorem loopFamily_loopOfPoint (k : ℕ) (y : (level Z ⦋0⦌).space k) (z : stdSimplex ℝ (Fin 1)) :
    loopFamily Z k 0 (Hom.app (loopOfPoint Z) k y, z) = y := by
  refine Subtype.ext (Prod.ext (funext fun g => ContinuousMap.ext fun s => ?_) (funext fun g =>
    (point_eq_base (isCompatible_initialPart _ z) g).trans (point_eq_base y.2 g).symm))
  rw [SimplexCategory.eq_const_of_zero g]
  generalize g.toOrderHom 0 = j
  fin_cases j
  exacts [((isCompatible_initialPart _ z).const s).trans (y.2.const s).symm,
    initialPart_const_one _ z s]

/-- The stage of index `0` is the loop spectrum. -/
theorem toLoop_ofLoop : toLoop Z 1 one_pos ≫ ofLoop Z ≫
    totSpectrumMap (object Z) one_le_two = 𝟙 _ := by
  refine hom_ext fun k f => Subtype.ext (funext fun n => ContinuousMap.ext fun z => ?_)
  obtain ⟨n, hn⟩ := n
  obtain rfl : n = 0 := by
    have h : n < 1 := Nat.cast_lt.1 hn
    omega
  obtain rfl : z = (default : stdSimplex ℝ (Fin 1)) :=
    Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _
  exact loopFamily_loopOfPoint Z k _ _

end ComplementaryLemmas.PathComplex
