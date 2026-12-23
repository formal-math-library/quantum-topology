import Canon.DerivedGeometry.PointPrestack
import Canon.LanglandsStatement.HeckeActionOperad.Composition
import Canon.LanglandsStatement.HeckeActionOperad.Sanity
import Canon.LanglandsStatement.LocalSystemPoints
import Canon.Lemmas.ClassicalLanglands.DisjointPoints
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLineChart
import Canon.Lemmas.DerivedGeometry.ReducedPiZeroDiscrete
import Canon.Lemmas.InfinityCat.ElementsVertices
import Canon.Lemmas.LanglandsTheory.GraphUnion.Incidence
import Canon.Lemmas.LanglandsTheory.RepresentationObject.FieldValues
import Canon.Lemmas.LanglandsSpectral.SL.Ran.TupleSubsets
import Canon.Lemmas.LanglandsStatement.CentralTwistFixtures
import Canon.Lemmas.LanglandsStatement.LocalSystemPoints.DistinctPoints
import Canon.Lemmas.LanglandsStatement.LocalSystemPoints.Evaluation
import Canon.Lemmas.FurtherNotions.MovingPoints.AffineLine
import Canon.Lemmas.SatakeTheory.OneLabel.Incidence
import Mathlib.Algebra.DualNumber

/-!
# Tests of the spectral spaces over the operations of Hecke actions

* every family of points is a tuple over a module output, a scalar output has one tuple, and two
  clusters keep their points apart: distinct points of the projective line form a tuple with one
  cluster for each of them, and the one-point scheme has no such pair;
* along a colour that acts a tuple of the module keeps its points, those of the labels where it
  acts; two tuples are united to the tuple of all their points, along a surjection of labels a tuple
  is taken by the diagonal, and along a map of algebras the coordinates are mapped;
* on the affine line the tuples over an animated algebra are the families of functions on its
  reduced components, with invertible differences between clusters; a fat point has one tuple;
* the supports are the full simplicial subset of all pairs on those whose point counts, at a Hecke
  colour those whose graph lies in the union of the graphs: on a line where the product of the
  differences of the coordinates vanishes, while it is a unit off the graphs, over a field the
  entries of the tuple, and for disjoint points the locally constant choices of a label;
* over a module the points of `X` count also without labels, over a scalar or a base colour none
  does and over a Hecke colour only those in the graphs: of two rational points, not the other;
* with values in the point the spaces are the tuples; where a point of `X` counts it gives a value
  in `W`, so over a module there are no local systems in a prestack without points, and two constant
  ones in that of two points; over a scalar or a base colour a point is its tuple, whatever `W`;
* over a Hecke colour with one cluster the tuples are `(X^ι)_dR` and cover the Ran space, the points
  that count are the incidences and the spaces are `W_Ran`, pulled back to tuples; over the module
  they are the local systems with a tuple: restriction is a trivial fibration onto these;
* over distinct rational points of a Hecke colour the space is the power of `W`;
* from the module to a colour that acts local systems restrict as by `ev`, and from united colours
  to one of them as by `res`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement.HeckeActionOperad

namespace LanglandsStatement.LocalSystemPointsSanity

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-! ## Operations -/

/-- A module colour with `m` labels and nothing else. -/
def moduleObj (m : ℕ) : HeckeActionOperad.{u + 1} where
  points := ⟨FinPtd.of 0, fun a => Fin.elim0 a⟩
  scalars := MarkedFin.of 0
  size := m

/-- A scalar colour and a module without labels. -/
def scalarObj : HeckeActionOperad.{u + 1} where
  points := ⟨FinPtd.of 0, fun a => Fin.elim0 a⟩
  scalars := MarkedFin.of 1
  size := 0

/-- One colour of the factorisation part and a module without labels. -/
def colourObj (c : FactorisationColour.{u + 1}) : HeckeActionOperad.{u + 1} where
  points := ⟨FinPtd.of 1, fun _ => c⟩
  scalars := MarkedFin.of 0
  size := 0

/-- The identity with the module as its output. -/
abbrev moduleOperation (m : ℕ) : HeckeOperation.{u} :=
  ⟨moduleObj m, moduleObj m, 𝟙 _, (0 : Fin 1)⟩

/-- The identity with the scalar as its output. -/
abbrev scalarOperation : HeckeOperation.{u} :=
  ⟨scalarObj, scalarObj, 𝟙 _, (0 : Fin 2)⟩

/-- The identity with the colour as its output. -/
abbrev colourOperation (c : FactorisationColour.{u + 1}) : HeckeOperation.{u} :=
  ⟨colourObj c, colourObj c, 𝟙 _, (0 : Fin 2)⟩

/-- A colour with `n + 1` labels in one cluster acts on the module, which gets these labels. -/
def acts (n : ℕ) : colourObj.{u} (.whole n true) ⟶ moduleObj (n + 1) where
  points :=
    { index := fun _ => none
      label := fun _ _ h => nomatch h
      reflects := fun _ _ h => nomatch h
      isHecke_eq_false := fun _ _ h => nomatch h
      exists_eq_label := fun b => Fin.elim0 b
      before := fun b => Fin.elim0 b
      before_congr := fun b => Fin.elim0 b
      meets_of_before := fun b => Fin.elim0 b
      acyclic := fun _ h =>
        (Relation.TransGen.head'_iff.1 h).elim fun _ hs => Fin.elim0 hs.1.choose
      before_trans := fun b => Fin.elim0 b
      before_total := fun b => Fin.elim0 b }
  scalars := fun i => Fin.elim0 i
  act _ := some id
  index_of_act _ _ := rfl
  cluster_of_act _ _ _ _ := trivial
  label := Fin.elim0
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total a a' _ _ h := absurd (Subsingleton.elim (α := Fin 1) a a') h

/-- The Hecke operation. -/
abbrev heckeOperation (n : ℕ) : HeckeOperation.{u} :=
  ⟨colourObj (.whole n true), moduleObj (n + 1), acts n, (0 : Fin 1)⟩

/-- The colour is a part of the Hecke operation. -/
def colourPart (n : ℕ) : heckeOperation.{u} n ⟶ colourOperation (.whole n true) where
  pre := 𝟙 _
  post := acts n
  fac := by simp
  map_root := rfl

/-- Two Hecke colours with `m + 1` and `n + 1` labels and a module without labels. -/
def pairObj (m n : ℕ) : HeckeActionOperad.{u + 1} where
  points := ⟨FinPtd.of 2, fun a => .whole (![m, n] a) true⟩
  scalars := MarkedFin.of 0
  size := 0

/-- The labels of the first colour, followed by those of the second. -/
def unitedLabel (m n : ℕ) : (a : Fin 2) → Fin (![m, n] a + 1) → Fin (m + 1 + n + 1) :=
  Fin.cons (α := fun a => Fin (![m, n] a + 1) → Fin (m + 1 + n + 1)) (Fin.castAdd (n + 1))
    fun b => match b with | 0 => Fin.natAdd (m + 1)

/-- The two colours are united to one with the labels of both, in any clusters. -/
def unite (m n : ℕ) (s : Setoid (Fin (m + 1 + n + 1))) :
    pairObj.{u} m n ⟶ colourObj ⟨m + 1 + n, s, true⟩ where
  points :=
    { index := fun _ => some (0 : Fin 1)
      label := fun a _ _ => unitedLabel m n a
      reflects := fun _ _ _ _ _ _ => trivial
      isHecke_eq_false := fun _ _ _ h => nomatch h
      exists_eq_label := fun b _ j => by
        refine Fin.addCases (m := m + 1) (n := n + 1) (fun i => ?_) (fun i => ?_) j
        · exact ⟨(0 : Fin 2), congrArg some (Subsingleton.elim (α := Fin 1) _ b), i, rfl, rfl⟩
        · exact ⟨(1 : Fin 2), congrArg some (Subsingleton.elim (α := Fin 1) _ b), i, rfl, rfl⟩
      before := fun _ j a a' => (a : Fin 2) < a' ∧ (∃ i, s (unitedLabel m n a i) j) ∧
        ∃ i, s (unitedLabel m n a' i) j
      before_congr := fun _ j j' h => by
        funext a a'
        have key (x : Fin 2) : (∃ i, s (unitedLabel m n x i) j) ↔
            ∃ i, s (unitedLabel m n x i) j' :=
          exists_congr fun i => ⟨fun e => s.trans e h, fun e => s.trans e (s.symm h)⟩
        exact propext (and_congr_right fun _ => and_congr (key a) (key a'))
      meets_of_before := fun b _ _ _ h =>
        have e : some (0 : Fin 1) = some b := congrArg some (Subsingleton.elim (α := Fin 1) _ b)
        ⟨⟨rfl, e, h.2.1⟩, rfl, e, h.2.2⟩
      acyclic := fun a h => by
        have key (b : Fin 2) (h : Relation.TransGen (fun a a' : Fin 2 => ∃ (_ : Fin 1) (j : _),
            a < a' ∧ (∃ i, s (unitedLabel m n a i) j) ∧ ∃ i, s (unitedLabel m n a' i) j) a b) :
            (a : Fin 2) < b := by
          induction h with
          | single h => exact h.choose_spec.choose_spec.1
          | tail _ h ih => exact ih.trans h.choose_spec.choose_spec.1
        exact lt_irrefl _ (key a h)
      before_trans := fun b j a a' a'' h h' => ⟨h.1.trans h'.1, h.2.1, h'.2.2⟩
      before_total := fun _ _ _ _ h h' hne => (lt_or_gt_of_ne hne).imp
        (fun e => ⟨e, h.2.choose_spec, h'.2.choose_spec⟩)
        fun e => ⟨e, h'.2.choose_spec, h.2.choose_spec⟩ }
  scalars := fun i => Fin.elim0 i
  act _ := none
  index_of_act _ h := nomatch h
  cluster_of_act _ h := nomatch h
  label := Fin.elim0
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total _ _ h := nomatch h.1

/-- The operation that unites two colours. -/
abbrev uniteOperation (m n : ℕ) (s : Setoid (Fin (m + 1 + n + 1))) : HeckeOperation.{u} :=
  ⟨pairObj m n, colourObj ⟨m + 1 + n, s, true⟩, unite m n s, (0 : Fin 2)⟩

/-- One of the two colours, as a part of their union. -/
abbrev pairOperation (m n : ℕ) (a : Fin 3) : HeckeOperation.{u} :=
  ⟨pairObj m n, pairObj m n, 𝟙 _, a⟩

/-- The first colour is a part of the union. -/
def firstPart (m n : ℕ) (s : Setoid (Fin (m + 1 + n + 1))) :
    uniteOperation.{u} m n s ⟶ pairOperation m n 0 where
  pre := 𝟙 _
  post := unite m n s
  fac := by simp
  map_root := rfl

/-- The second colour is a part of the union. -/
def secondPart (m n : ℕ) (s : Setoid (Fin (m + 1 + n + 1))) :
    uniteOperation.{u} m n s ⟶ pairOperation m n 1 where
  pre := 𝟙 _
  post := unite m n s
  fac := by simp
  map_root := rfl

/-! ## Points of the projective line -/

variable {R : CommAlgCat.{u} k}

/-- The point of the projective line with a given coordinate. -/
def linePoint (c : R) : testScheme R ⟶ projectiveLine k :=
  testHom (CommAlgCat.ofHom (MvPolynomial.aeval fun _ : Fin 1 => c)) ≫
    Over.homMk (U := testScheme (CommAlgCat.of k (MvPolynomial (Fin 1) k)))
      (projectiveLine.chart k 0) (projectiveLine.chart_hom k 0)

/-- Two points agree at a point of the base exactly when their coordinates do. -/
theorem residue_linePoint_iff (c d : R) (t : Spec (CommRingCat.of R)) :
    (Spec (CommRingCat.of R)).fromSpecResidueField t ≫ (linePoint d).left =
      (Spec (CommRingCat.of R)).fromSpecResidueField t ≫ 𝟙 _ ≫ (linePoint c).left ↔
        d - c ∈ t.asIdeal := by
  refine (Eq.congr_right (congrArg (_ ≫ ·) (Category.id_comp _))).trans ?_
  have := t.isPrime
  let q (a : R) : CommRingCat.of (MvPolynomial (Fin 1) k) ⟶ CommRingCat.of R :=
    CommRingCat.ofHom (MvPolynomial.aeval fun _ : Fin 1 => a).toRingHom
  have h (a : R) : (q a ≫ CommRingCat.ofHom (algebraMap R t.asIdeal.ResidueField)).hom
      (MvPolynomial.X 0) = algebraMap R _ a :=
    congrArg (algebraMap R t.asIdeal.ResidueField) (MvPolynomial.aeval_X (fun _ => a) 0)
  change _ ≫ Spec.map (q d) ≫ projectiveLine.chart k 0 =
    _ ≫ Spec.map (q c) ≫ projectiveLine.chart k 0 ↔ _
  rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (CommRingCat.of R) t,
    Category.assoc, Category.assoc, cancel_epi, ← Category.assoc, ← Category.assoc, cancel_mono,
    ← Spec.map_comp, ← Spec.map_comp, Spec.map_inj, ← Ideal.algebraMap_residueField_eq_zero,
    map_sub, sub_eq_zero]
  refine ⟨fun e => (h d).symm.trans
    ((congrArg (fun φ => φ.hom (MvPolynomial.X 0)) e).trans (h c)), fun e => ?_⟩
  refine CommRingCat.hom_ext (MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_)
  · exact congrArg (algebraMap R t.asIdeal.ResidueField)
      ((MvPolynomial.aeval_C _ r).trans (MvPolynomial.aeval_C _ r).symm)
  · exact Subsingleton.elim i 0 ▸ (h d).trans (e.trans (h c).symm)

/-- Over a reduced algebra a point lies in the graphs of others exactly when the product of the
differences of the coordinates vanishes. -/
theorem liesInGraphs_linePoint_iff [_root_.IsReduced R] {ι : Type*} [Fintype ι] (v : ι → R)
    (w : R) : LiesInGraphs (fun i => (linePoint (v i)).left) (𝟙 _) (linePoint w).left ↔
      ∏ i, (w - v i) = 0 := by
  have h (t : Spec (CommRingCat.of R)) : (∃ i, (Spec (CommRingCat.of R)).fromSpecResidueField t ≫
      (linePoint w).left = (Spec (CommRingCat.of R)).fromSpecResidueField t ≫ 𝟙 _ ≫
        (linePoint (v i)).left) ↔ ∏ i, (w - v i) ∈ t.asIdeal :=
    (exists_congr fun i => residue_linePoint_iff (v i) w t).trans (by simp [t.isPrime.prod_mem_iff])
  rw [← isNilpotent_iff_eq_zero, nilpotent_iff_mem_prime]
  exact ⟨fun h' J hJ => (h ⟨J, hJ⟩).1 (h' ⟨J, hJ⟩), fun h' t => (h t).2 (h' _ t.isPrime)⟩

/-- A point lies off the graphs of others exactly when the product of the differences of the
coordinates is a unit. -/
theorem liesOffGraphs_linePoint_iff {ι : Type*} [Fintype ι] (v : ι → R) (w : R) :
    LiesOffGraphs (fun i => (linePoint (v i)).left) (𝟙 _) (linePoint w).left ↔
      IsUnit (∏ i, (w - v i)) := by
  have h (t : Spec (CommRingCat.of R)) : (∀ i, (Spec (CommRingCat.of R)).fromSpecResidueField t ≫
      (linePoint w).left ≠ (Spec (CommRingCat.of R)).fromSpecResidueField t ≫ 𝟙 _ ≫
        (linePoint (v i)).left) ↔ ∏ i, (w - v i) ∉ t.asIdeal :=
    (forall_congr' fun i => (residue_linePoint_iff (v i) w t).not).trans
      (by simp [t.isPrime.prod_mem_iff])
  refine (forall_congr' h).trans ⟨fun h' => ?_, fun hu t ht =>
    t.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ht hu)⟩
  by_contra hu
  obtain ⟨m, hm, hc⟩ := exists_max_ideal_of_mem_nonunits hu
  exact h' ⟨m, hm.isPrime⟩ hc

/-! ## Tuples -/

/-- Over a module every family of points is a tuple, equal points included. -/
theorem module_tuples (m : ℕ) (R : CommAlgCat.{u} k) (x : Fin m → (testScheme R ⟶ X)) :
    ∃ y : HeckeTuple X (moduleOperation.{u} m, R), y.1 = x :=
  ⟨⟨x, fun _ _ h => absurd trivial h⟩, rfl⟩

/-- A scalar has exactly one tuple. -/
theorem scalar_tuple (R : CommAlgCat.{u} k) :
    ∃! _y : HeckeTuple X (scalarOperation.{u}, R), True :=
  ⟨⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, trivial,
    fun _ _ => Subtype.ext (funext fun i => Fin.elim0 i)⟩

/-- The one-point scheme has no two points in distinct clusters. -/
theorem isEmpty_apart_tuples (R : CommAlgCat.{u} k) [Nontrivial R] :
    IsEmpty (HeckeTuple (Over.mk (𝟙 (Spec (CommRingCat.of k))))
      (colourOperation.{u} ⟨1, ⊥, true⟩, R)) := by
  refine ⟨fun y => ?_⟩
  refine y.2 (0 : Fin 2) (1 : Fin 2) (fun e : (0 : Fin 2) = 1 => nomatch congrArg Fin.val e)
    (Classical.arbitrary (PrimeSpectrum R)) PUnit.unit ?_
  simp only [Category.id_comp]
  exact congrArg _ ((Category.comp_id _).symm.trans ((Over.w (y.1 _)).trans
    ((Over.w (y.1 _)).symm.trans (Category.comp_id _))))

/-- Points of the projective line form a tuple at a colour exactly when the coordinates of points
of different clusters differ by a unit. -/
theorem exists_line_tuple_iff (c : FactorisationColour.{u + 1}) (v : c.Label → R) :
    (∃ y : HeckeTuple (projectiveLine k) (colourOperation.{u} c, R),
      y.1 = fun i => linePoint (v i)) ↔ ∀ i j, ¬ c.cluster i j → IsUnit (v j - v i) := by
  have h (i j : c.Label) : LiesOffGraphs (fun _ : PUnit.{1} => (linePoint (v i)).left) (𝟙 _)
      (linePoint (v j)).left ↔ IsUnit (v j - v i) :=
    (liesOffGraphs_linePoint_iff (fun _ => v i) (v j)).trans (by simp)
  refine ⟨fun ⟨y, hy⟩ i j hij => (h i j).1 ?_, fun hv =>
    ⟨⟨fun i => linePoint (v i), fun i j hij => (h i j).2 (hv i j hij)⟩, rfl⟩⟩
  have := y.2 i j hij
  rwa [hy] at this

/-- Distinct rational points of the projective line form a tuple in which each of them is a
cluster of its own. -/
theorem exists_distinct_tuple (n : ℕ) (v : Fin (n + 1) → k) (hv : Function.Injective v) :
    ∃ y : HeckeTuple (projectiveLine k) (colourOperation.{u} ⟨n, ⊥, true⟩, CommAlgCat.of k k),
      y.1 = fun i => linePoint (R := CommAlgCat.of k k) (v i) :=
  (exists_line_tuple_iff ⟨n, ⊥, true⟩ (R := CommAlgCat.of k k) v).2 fun _ _ h =>
    (sub_ne_zero.2 fun e => h (hv e).symm).isUnit

/-- Over an infinite field the projective line has tuples with any number of clusters. -/
theorem nonempty_apart_tuples [Infinite k] (n : ℕ) :
    Nonempty (HeckeTuple (projectiveLine k)
      (colourOperation.{u} ⟨n, ⊥, true⟩, CommAlgCat.of k k)) :=
  (exists_distinct_tuple n (fun i => Infinite.natEmbedding k i) fun _ _ h =>
    Fin.ext ((Infinite.natEmbedding k).injective h)).nonempty

/-! ## Restriction -/

/-- A colour in one cluster gets the points of the module that it acts on. -/
theorem colourPart_tuple (n : ℕ) (R : CommAlgCat.{u} k)
    (y : HeckeTuple X (heckeOperation.{u} n, R)) :
    (HeckeTuple.map X ((colourPart.{u} n, 𝟙 R) :
      ((heckeOperation n, R) : HeckeOperationWithAlgebra k) ⟶ (colourOperation _, R)) y).1 =
        y.1 := by
  funext i
  change (algSpec _).map (𝟙 R).op ≫ y.1 i = y.1 i
  simp

/-- A colour that acts at the second of two labels of the module sees the point of that label. -/
theorem secondLabel_tuple (R : CommAlgCat.{u} k)
    (y : HeckeTuple X ((⟨Sanity.obj.{u + 1} 1 true 0 2, Sanity.obj 0 true 0 2, Sanity.thenActs,
      (0 : Fin 1)⟩ : HeckeOperation.{u}), R)) :
    (HeckeTuple.map X
      (((⟨𝟙 _, Sanity.thenActs, by simp, rfl⟩ :
        (⟨Sanity.obj.{u + 1} 1 true 0 2, Sanity.obj 0 true 0 2, Sanity.thenActs,
          (0 : Fin 1)⟩ : HeckeOperation.{u}) ⟶
        ⟨Sanity.obj 1 true 0 2, Sanity.obj 1 true 0 2, 𝟙 _, (0 : Fin 2)⟩), 𝟙 R) :
        ((⟨Sanity.obj.{u + 1} 1 true 0 2, Sanity.obj 0 true 0 2, Sanity.thenActs,
          (0 : Fin 1)⟩, R) : HeckeOperationWithAlgebra k) ⟶
        (⟨Sanity.obj 1 true 0 2, Sanity.obj 1 true 0 2, 𝟙 _, (0 : Fin 2)⟩, R)) y).1 (0 : Fin 1) =
      y.1 (1 : Fin 2) := by
  change (algSpec _).map (𝟙 R).op ≫ y.1 (1 : Fin 2) = y.1 (1 : Fin 2)
  simp

/-- Restriction to a part, over the same algebra. -/
abbrev restrict {ρ ρ' : HeckeOperation.{u}} (f : ρ ⟶ ρ') {R : CommAlgCat.{u} k}
    (y : HeckeTuple X (ρ, R)) : HeckeTuple X (ρ', R) :=
  HeckeTuple.map X ((f, 𝟙 R) : ((ρ, R) : HeckeOperationWithAlgebra k) ⟶ (ρ', R)) y

/-- The parts of a united tuple carry its first and its last points. -/
theorem restrict_unite {m n : ℕ} {s : Setoid (Fin (m + 1 + n + 1))} {R : CommAlgCat.{u} k}
    (z : HeckeTuple X (uniteOperation.{u} m n s, R)) :
    (restrict X (firstPart m n s) z).1 = (fun i => z.1 (Fin.castAdd (n + 1) i)) ∧
      (restrict X (secondPart m n s) z).1 = fun i => z.1 (Fin.natAdd (m + 1) i) := by
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩
  · change (algSpec _).map (𝟙 R).op ≫ z.1 (Fin.castAdd (n + 1) i) = _
    simp
  · change (algSpec _).map (𝟙 R).op ≫ z.1 (Fin.natAdd (m + 1) i) = _
    simp

/-- The labels of a Hecke colour in one cluster are identified along a surjection. -/
abbrev diagonalOperation {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1)) (hp : Function.Surjective p) :
    HeckeOperation.{u} :=
  ⟨heckeObject n, heckeObject m, colourDiagonal p hp, (0 : Fin 2)⟩

/-- The colour with all its labels is a part. -/
def diagonalPart {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1)) (hp : Function.Surjective p) :
    diagonalOperation.{u} p hp ⟶ ⟨heckeObject n, heckeObject n, 𝟙 _, (0 : Fin 2)⟩ where
  pre := 𝟙 _
  post := colourDiagonal p hp
  fac := by simp
  map_root := rfl

/-- **Along a surjection `p` of label sets a tuple is taken by the diagonal** `X^J → X^I` (4.1.2):
its point at `i` is that at `p i`, and as a finite set of points it stays the same. -/
theorem restrict_diagonal {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1)) (hp : Function.Surjective p)
    {R : CommAlgCat.{u} k} (y : HeckeTuple X (diagonalOperation.{u} p hp, R)) :
    (restrict X (diagonalPart p hp) y).1 = (fun i => y.1 (p i)) ∧
      Set.range (restrict X (diagonalPart p hp) y).1 = Set.range y.1 := by
  have h : (restrict X (diagonalPart p hp) y).1 = fun i => y.1 (p i) := by
    funext i
    change (algSpec _).map (𝟙 R).op ≫ y.1 (p i) = _
    simp
  exact ⟨h, h ▸ hp.range_comp y.1⟩

/-- The points of a united tuple are those of its parts: the union of finite sets. -/
theorem range_unite {m n : ℕ} {s : Setoid (Fin (m + 1 + n + 1))} {R : CommAlgCat.{u} k}
    (z : HeckeTuple X (uniteOperation.{u} m n s, R)) :
    Set.range z.1 = Set.range (restrict X (firstPart m n s) z).1 ∪
      Set.range (restrict X (secondPart m n s) z).1 := by
  rw [(restrict_unite X z).1, (restrict_unite X z).2]
  refine Set.Subset.antisymm (Set.range_subset_iff.2 fun j => ?_)
    (Set.union_subset (Set.range_subset_iff.2 fun _ => ⟨_, rfl⟩)
      (Set.range_subset_iff.2 fun _ => ⟨_, rfl⟩))
  exact Fin.addCases (m := m + 1) (n := n + 1) (fun i => .inl ⟨i, rfl⟩) (fun i => .inr ⟨i, rfl⟩) j

/-- Two tuples have exactly one union when its points of different clusters are disjoint, and else
none. -/
theorem existsUnique_unite_iff (m n : ℕ) (s : Setoid (Fin (m + 1 + n + 1))) (R : CommAlgCat.{u} k)
    (x : Fin (m + 1) → (testScheme R ⟶ X)) (y : Fin (n + 1) → (testScheme R ⟶ X)) :
    (∃! z : HeckeTuple X (uniteOperation.{u} m n s, R),
      (restrict X (firstPart m n s) z).1 = x ∧ (restrict X (secondPart m n s) z).1 = y) ↔
      ∀ i j, ¬ s i j → LiesOffGraphs (fun _ : PUnit.{1} => (Fin.append x y i).left) (𝟙 _)
        (Fin.append x y j).left := by
  let w : Fin (m + 1 + (n + 1)) → (testScheme R ⟶ X) := Fin.append x y
  have key (z : HeckeTuple X (uniteOperation.{u} m n s, R)) :
      ((restrict X (firstPart m n s) z).1 = x ∧ (restrict X (secondPart m n s) z).1 = y) ↔
        z.1 = w := by
    rw [(restrict_unite X z).1, (restrict_unite X z).2]
    refine ⟨fun h => funext fun j => ?_, fun h => ⟨funext fun i => ?_, funext fun i => ?_⟩⟩
    · exact Fin.addCases (m := m + 1) (n := n + 1)
        (fun i => (congrFun h.1 i).trans (Fin.append_left x y i).symm)
        (fun i => (congrFun h.2 i).trans (Fin.append_right x y i).symm) j
    · exact (congrFun h _).trans (Fin.append_left x y i)
    · exact (congrFun h _).trans (Fin.append_right x y i)
  refine ⟨fun ⟨z, hz, _⟩ i j h => ?_, fun h => ⟨⟨w, h⟩, (key _).2 rfl,
    fun z hz => Subtype.ext ((key z).1 hz)⟩⟩
  have := z.2 i j h
  rwa [(key z).1 hz] at this

/-- Moved along a map of algebras, a point has the image of its coordinate. -/
theorem map_linePoint (ρ : HeckeOperation.{u}) {R' : CommAlgCat.{u} k} (φ : R ⟶ R')
    (y : HeckeTuple (projectiveLine k) (ρ, R)) (v : Fin (outputSlot ρ).labels → R)
    (hy : y.1 = fun i => linePoint (v i)) :
    (HeckeTuple.map (projectiveLine k)
      ((𝟙 ρ, φ) : ((ρ, R) : HeckeOperationWithAlgebra k) ⟶ (ρ, R')) y).1 =
        fun i => linePoint (φ.hom (v i)) := by
  funext i
  change testHom φ ≫ y.1 (slotLabel (𝟙 ρ.tgt) _ _ _ i) = _
  rw [slotLabel_id, hy]
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  rw [← Functor.map_comp]
  refine congrArg (fun f => testHom f) (CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun j => ?_))
  exact (congrArg φ.hom (MvPolynomial.aeval_X (fun _ => v i) j)).trans
    (MvPolynomial.aeval_X (fun _ => φ.hom (v i)) j).symm

/-! ## Tuples over animated algebras -/

/-- The reduced components of an animated algebra. -/
abbrev reducedAlgebra (A : (animatedAlgebras k) _⦋0⦌) : CommAlgCat.{u} k :=
  ((animatedAlgebras.reducedPiZero k).app _ A).obj 0

/-- An operation and an algebra, as a point of the base. -/
abbrev basePoint (ρ : HeckeOperation.{u}) (A : (animatedAlgebras k) _⦋0⦌) :
    (nerve HeckeOperation.{u} ⊗ animatedAlgebras k) _⦋0⦌ :=
  (ComposableArrows.mk₀ ρ, A)

/-- A tuple, as a point of the tuples. -/
abbrev tuplePoint (ρ : HeckeOperation.{u}) (A : (animatedAlgebras k) _⦋0⦌)
    (y : HeckeTuple X (ρ, reducedAlgebra A)) : (heckeTuples X).left _⦋0⦌ :=
  elementsOverMk reducedHeckeChains (heckeTupleFunctor X) (basePoint ρ A) (ULift.up y)

/-- The points over an operation and an algebra are the tuples over its reduced components, each
once. -/
theorem nonempty_tuples_equiv (ρ : HeckeOperation.{u}) (A : (animatedAlgebras k) _⦋0⦌) :
    Nonempty (HeckeTuple X (ρ, reducedAlgebra A) ≃
      {P : (heckeTuples X).left _⦋0⦌ // (heckeTuples X).hom.app _ P = basePoint ρ A}) := by
  refine ⟨Equiv.ofBijective (fun y => ⟨tuplePoint X ρ A y, fst_elementsOverMk _ _ _⟩)
    ⟨fun y y' h => congrArg ULift.down (elementsOverMk_injective _ (congrArg Subtype.val h)), ?_⟩⟩
  rintro ⟨P, hP⟩
  obtain ⟨σ, a, rfl⟩ := exists_elementsOverMk reducedHeckeChains P
  obtain rfl : σ = basePoint ρ A := (fst_elementsOverMk _ σ a).symm.trans hP
  exact ⟨a.down, Subtype.ext rfl⟩

/-- The graphs of two points of the affine line are disjoint exactly when the difference of the
coordinates is invertible. -/
theorem liesOffGraphs_affineLine_iff {R : CommAlgCat.{u} k} (a b : R) :
    LiesOffGraphs (fun _ : PUnit.{1} => (ClassicalLanglands.linePoint a).left) (𝟙 _)
      (ClassicalLanglands.linePoint b).left ↔ IsUnit (b - a) := by
  have h (t : PrimeSpectrum R) := (Eq.congr_right (congrArg
    ((Spec (CommRingCat.of R)).fromSpecResidueField t ≫ ·) (Category.id_comp _))).trans
      (fromSpecResidueField_linePoint_eq_iff t a b)
  refine ⟨fun h' => ?_, fun hu t _ ht => t.2.ne_top (Ideal.eq_top_of_isUnit_mem _ ((h t).1 ht) hu)⟩
  by_contra hu
  obtain ⟨m, hm, hc⟩ := exists_max_ideal_of_mem_nonunits hu
  exact h' (⟨m, hm.isPrime⟩ : PrimeSpectrum R) PUnit.unit ((h ⟨m, hm.isPrime⟩).2 hc)

/-- **On the affine line** the tuples at a colour are the families of functions on the reduced
components whose differences are invertible between different clusters: an open subset of the affine
space, and all of it for one cluster. -/
theorem nonempty_tuples_affineLine_equiv (c : FactorisationColour.{u + 1})
    (A : (animatedAlgebras k) _⦋0⦌) :
    Nonempty ({a : c.Label → reducedAlgebra A // ∀ i j, ¬ c.cluster i j → IsUnit (a j - a i)} ≃
      {P : (heckeTuples (affineLine k)).left _⦋0⦌ //
        (heckeTuples (affineLine k)).hom.app _ P = basePoint (colourOperation.{u} c) A}) :=
  let e : {a : c.Label → reducedAlgebra A // ∀ i j, ¬ c.cluster i j → IsUnit (a j - a i)} ≃
      HeckeTuple (affineLine k) (colourOperation.{u} c, reducedAlgebra A) :=
    Equiv.subtypeEquiv
      (Equiv.piCongrRight fun _ => Equiv.ofBijective _ bijective_linePoint) fun a =>
      forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ =>
        (liesOffGraphs_affineLine_iff (a i) (a j)).symm
  (nonempty_tuples_equiv (affineLine k) (colourOperation c) A).map e.trans

/-- Nilpotent functions do not matter: a fat point has exactly one tuple over each algebra, however
many labels there are. -/
theorem existsUnique_fat_tuple (m : ℕ) (A : (animatedAlgebras k) _⦋0⦌) :
    ∃! P : (heckeTuples (testScheme (CommAlgCat.of k (DualNumber k)))).left _⦋0⦌,
      (heckeTuples _).hom.app _ P = basePoint (moduleOperation.{u} m) A := by
  have : _root_.IsReduced (reducedAlgebra A) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  let D := CommAlgCat.of k (DualNumber k)
  have : Subsingleton (testScheme (reducedAlgebra A) ⟶ testScheme D) := ⟨fun x y => by
    obtain ⟨f, rfl⟩ := (algSpec.fullyFaithful (R := CommRingCat.of k)).map_surjective x
    obtain ⟨g, rfl⟩ := (algSpec.fullyFaithful (R := CommRingCat.of k)).map_surjective y
    have h (f : DualNumber k →ₐ[k] reducedAlgebra A) : f DualNumber.eps = 0 :=
      IsReduced.eq_zero _ ⟨2, by rw [pow_two, ← map_mul, DualNumber.eps_mul_eps, map_zero]⟩
    exact congrArg _ (Quiver.Hom.unop_inj (CommAlgCat.hom_ext (DualNumber.algHom_ext
      ((h f.unop.hom).trans (h g.unop.hom).symm))))⟩
  obtain ⟨e⟩ := nonempty_tuples_equiv (testScheme D) (moduleOperation.{u} m) A
  let x : testScheme (reducedAlgebra A) ⟶ testScheme D :=
    testHom (CommAlgCat.ofHom ((Algebra.ofId k _).comp (TrivSqZeroExt.fstHom k k k)))
  refine ⟨(e ⟨fun _ => x, fun _ _ h => absurd trivial h⟩).1, (e _).2, fun P hP => ?_⟩
  exact congrArg Subtype.val ((e.apply_symm_apply ⟨P, hP⟩).symm.trans (congrArg e
    (Subtype.ext (funext fun _ => Subsingleton.elim _ _))))

/-! ## The points that count -/

/-- The simplicial set of all pairs of a tuple and a point of `X`. -/
abbrev heckePairs : Over (nerve HeckeOperation.{u} ⊗ animatedAlgebras k) :=
  nerveElements reducedHeckeChains (heckePairFunctor X)

/-- A vertex of a simplex of pairs, as a tuple with a point. -/
def vertexPair {n : SimplexCategory} (σ : (heckePairs X).left.obj (op n)) (i : Fin (n.len + 1)) :
    (heckePairFunctor X).Elements :=
  ((pullback.snd reducedHeckeChains (nerveMap (CategoryOfElements.π (heckePairFunctor X)))).app
    _ σ : ComposableArrows _ n.len).obj i

/-- The supports among all pairs. -/
def toPairs : (heckeSupport X).left ⟶ (heckePairs X).left :=
  pullback.lift (pullback.fst reducedHeckeChains
      (nerveMap ((heckeSupportProperty X).ι ⋙ CategoryOfElements.π (heckePairFunctor X))))
    (pullback.snd _ _ ≫ nerveMap (heckeSupportProperty X).ι) (pullback.condition.trans rfl)

theorem toPairs_fst : toPairs X ≫ pullback.fst reducedHeckeChains
    (nerveMap (CategoryOfElements.π (heckePairFunctor X))) = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

theorem toPairs_snd : toPairs X ≫ pullback.snd reducedHeckeChains
    (nerveMap (CategoryOfElements.π (heckePairFunctor X))) =
      pullback.snd _ _ ≫ nerveMap (heckeSupportProperty X).ι :=
  pullback.lift_snd _ _ _

/-- The tuple of a point of the supports is that of its pair. -/
theorem toPairs_tuple :
    toPairs X ≫ (elementsOverMap reducedHeckeChains (heckePairTuple X)).left =
      (heckeSupport X).hom := by
  refine pullback.hom_ext ?_ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg _ (elementsOverMap_fst _ _)).trans
      ((toPairs_fst X).trans (pullback.lift_fst _ _ _).symm))
  · exact (Category.assoc _ _ _).trans ((congrArg _ (elementsOverMap_snd _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (toPairs_snd X)).trans
        (pullback.lift_snd _ _ _).symm)))

/-- The supports are a simplicial subset of the pairs. -/
theorem mono_toPairs : Mono (toPairs X) where
  right_cancellation f g h := by
    have : Mono (nerveMap (heckeSupportProperty X).ι) := by
      refine (NatTrans.mono_iff_mono_app _).2 fun n => (mono_iff_injective _).2 fun a b h => ?_
      have hobj : ∀ j, a.obj j = b.obj j := fun j =>
        ObjectProperty.FullSubcategory.ext (Functor.congr_obj h j)
      refine CategoryTheory.Functor.ext hobj fun j l g =>
        (heckeSupportProperty X).ι.map_injective ?_
      have := Functor.congr_hom h g
      rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
      exact this
    have h₁ := congrArg (· ≫ pullback.fst _ _) h
    have h₂ := congrArg (· ≫ pullback.snd _ _) h
    simp only [Category.assoc, toPairs_fst] at h₁
    simp only [Category.assoc, toPairs_snd] at h₂
    exact pullback.hom_ext h₁ ((cancel_mono (nerveMap (heckeSupportProperty X).ι)).1
      ((Category.assoc _ _ _).trans (h₂.trans (Category.assoc _ _ _).symm)))

/-- A simplex of the pairs belongs to the supports exactly when all its vertices count. -/
theorem mem_range_toPairs_iff {n : SimplexCategory} (σ : (heckePairs X).left.obj (op n)) :
    σ ∈ Set.range ((toPairs X).app _) ↔ ∀ i, heckeSupportProperty X (vertexPair X σ i) := by
  constructor
  · rintro ⟨τ, rfl⟩ i
    have h : vertexPair X ((toPairs X).app _ τ) i = _ :=
      congrArg (fun c : ComposableArrows (heckePairFunctor X).Elements n.len => c.obj i)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (toPairs_snd X) (op n)) τ)
    exact h ▸ ObjectProperty.FullSubcategory.property _
  · intro h
    have ev {S T : SSet.{u + 1}} (g : S ⟶ T) (x : S.obj (op n)) :
        SSet.yonedaEquiv.symm x ≫ g = SSet.yonedaEquiv.symm (g.app _ x) :=
      SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
        ((congrArg (g.app _) (Equiv.apply_symm_apply _ _)).trans (Equiv.apply_symm_apply _ _).symm))
    let d : (nerve (heckeSupportProperty X).FullSubcategory).obj (op n) :=
      (heckeSupportProperty X).lift _ h
    let l : SSet.stdSimplex.obj n ⟶ (heckeSupport X).left :=
      pullback.lift (SSet.yonedaEquiv.symm σ ≫ (heckePairs X).hom) (SSet.yonedaEquiv.symm d)
        ((Category.assoc _ _ _).trans ((congrArg _ pullback.condition).trans
          ((ev _ σ).trans (ev (nerveMap ((heckeSupportProperty X).ι ⋙
            CategoryOfElements.π (heckePairFunctor X))) d).symm)))
    have hl : l ≫ toPairs X = SSet.yonedaEquiv.symm σ := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, toPairs_fst]
        exact pullback.lift_fst _ _ _
      · rw [Category.assoc, toPairs_snd]
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans
          ((ev _ d).trans (ev _ σ).symm))
    exact ⟨SSet.yonedaEquiv l, (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg _ hl).trans (Equiv.apply_symm_apply _ _))⟩

/-- A tuple and a point of `X`, as a point of the pairs. -/
abbrev pairPoint {ρ : HeckeOperation.{u}} {A : (animatedAlgebras k) _⦋0⦌}
    (y : HeckeTuple X (ρ, reducedAlgebra A)) (z : testScheme (reducedAlgebra A) ⟶ X) :
    (heckePairs X).left _⦋0⦌ :=
  elementsOverMk reducedHeckeChains (heckePairFunctor X) (basePoint ρ A) ⟨(y, z)⟩

/-- A point of `X` counts over a tuple when the two are a point of the supports. -/
def Counts {ρ : HeckeOperation.{u}} {A : (animatedAlgebras k) _⦋0⦌}
    (y : HeckeTuple X (ρ, reducedAlgebra A)) (z : testScheme (reducedAlgebra A) ⟶ X) : Prop :=
  pairPoint X y z ∈ Set.range ((toPairs X).app _)

variable {X} in
/-- Which points count is decided by the colour of the output. -/
theorem counts_iff {ρ : HeckeOperation.{u}} {A : (animatedAlgebras k) _⦋0⦌}
    (y : HeckeTuple X (ρ, reducedAlgebra A)) (z : testScheme (reducedAlgebra A) ⟶ X) :
    Counts X y z ↔ slotSupports X (outputSlot ρ) y.1 z := by
  have h : vertexPair X (pairPoint X y z) (0 : Fin 1) = ⟨(ρ, reducedAlgebra A), ⟨(y, z)⟩⟩ :=
    (congrArg (fun c : ComposableArrows (heckePairFunctor X).Elements 0 => c.obj 0)
      (snd_elementsOverMk reducedHeckeChains (basePoint ρ A) _)).trans
        (liftElements_obj_zero (heckePairFunctor X) (reducedHeckeChains.app _ (basePoint ρ A)) _)
  exact (mem_range_toPairs_iff X _).trans
    (Fin.forall_fin_one.trans (iff_of_eq (congrArg (heckeSupportProperty X) h)))

variable {X} in
/-- The points of the supports over a tuple are the points of `X` that count. -/
theorem hom_eq_tuplePoint_iff {ρ : HeckeOperation.{u}} {A : (animatedAlgebras k) _⦋0⦌}
    {y : HeckeTuple X (ρ, reducedAlgebra A)} {Q : (heckeSupport X).left _⦋0⦌} :
    (heckeSupport X).hom.app _ Q = tuplePoint X ρ A y ↔
      ∃ z, (toPairs X).app _ Q = pairPoint X y z := by
  have key : (heckeSupport X).hom.app _ Q = (elementsOverMap reducedHeckeChains
      (heckePairTuple X)).left.app _ ((toPairs X).app _ Q) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (toPairs_tuple X) _) Q).symm
  constructor
  · intro h
    obtain ⟨σ, a, e⟩ := exists_elementsOverMk reducedHeckeChains ((toPairs X).app _ Q)
    have h' : elementsOverMk reducedHeckeChains (heckeTupleFunctor X) σ
        ((heckePairTuple X).app _ a) =
          elementsOverMk reducedHeckeChains (heckeTupleFunctor X) (basePoint ρ A) (ULift.up y) :=
      (elementsOverMap_mk reducedHeckeChains (heckePairTuple X) σ a).symm.trans
        ((congrArg _ e.symm).trans (key.symm.trans h))
    obtain rfl : σ = basePoint ρ A := by
      have h₁ := congrArg ((pullback.fst reducedHeckeChains (nerveMap
        (CategoryOfElements.π (heckeTupleFunctor X)))).app _) h'
      rw [fst_elementsOverMk] at h₁
      exact h₁.trans (fst_elementsOverMk reducedHeckeChains (basePoint ρ A) _)
    have ha := elementsOverMk_injective reducedHeckeChains (F := heckeTupleFunctor X)
      (σ := basePoint ρ A) (a' := ULift.up y) h'
    exact ⟨a.down.2, e.trans (congrArg (elementsOverMk reducedHeckeChains (heckePairFunctor X)
      (basePoint ρ A)) (ULift.ext _ _ (Prod.ext (congrArg ULift.down ha) rfl)))⟩
  · rintro ⟨z, h⟩
    exact key.trans ((congrArg _ h).trans (elementsOverMap_mk _ _ _ _))

/-- Over a module without labels a rational point counts. -/
theorem exists_support_module (s : Over.mk (𝟙 _) ⟶ X) (A : (animatedAlgebras k) _⦋0⦌)
    (y : HeckeTuple X (moduleOperation.{u} 0, reducedAlgebra A)) :
    ∃ Q : (heckeSupport X).left _⦋0⦌,
      (heckeSupport X).hom.app _ Q = tuplePoint X (moduleOperation 0) A y :=
  ((counts_iff y (Over.homMk (V := Over.mk (𝟙 (Spec (CommRingCat.of k))))
    (testScheme (reducedAlgebra A)).hom (Category.comp_id _) ≫ s)).2 trivial).imp
      fun _ h => hom_eq_tuplePoint_iff.2 ⟨_, h⟩

/-- Over a scalar no point counts. -/
theorem not_exists_support_scalar (A : (animatedAlgebras k) _⦋0⦌)
    (y : HeckeTuple X (scalarOperation.{u}, reducedAlgebra A)) :
    ¬ ∃ Q : (heckeSupport X).left _⦋0⦌,
      (heckeSupport X).hom.app _ Q = tuplePoint X scalarOperation A y :=
  fun ⟨Q, hQ⟩ => (hom_eq_tuplePoint_iff.1 hQ).elim fun z h => (counts_iff y z).1 ⟨Q, h⟩

/-- The neighbourhood of one point of a separated scheme is a single point over every reduced
algebra: the de Rham stack of a formal disc. -/
theorem existsUnique_disc [IsSeparated X.hom] (A : (animatedAlgebras k) _⦋0⦌)
    (y : HeckeTuple X (colourOperation.{u} (.whole 0 true), reducedAlgebra A)) :
    ∃! Q : (heckeSupport X).left _⦋0⦌, (heckeSupport X).hom.app _ Q = tuplePoint X _ A y := by
  have : _root_.IsReduced (reducedAlgebra A) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  obtain ⟨Q, hQ⟩ := (counts_iff y (y.1 (0 : Fin 1))).2
    ⟨rfl, fun t => ⟨(0 : Fin 1), congrArg (_ ≫ ·) (Category.id_comp _).symm⟩⟩
  refine ⟨Q, hom_eq_tuplePoint_iff.2 ⟨_, hQ⟩, fun Q' hQ' => ?_⟩
  obtain ⟨z, hz⟩ := hom_eq_tuplePoint_iff.1 hQ'
  obtain rfl : z = y.1 (0 : Fin 1) := SatakeTheory.OneLabel.eq_of_liesInGraphs
    (fun _ => congrArg y.1 (Subsingleton.elim (α := Fin 1) _ _)) ((counts_iff y z).1 ⟨Q', hz⟩).2
  have := mono_toPairs X
  exact (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app (toPairs X)).1 this _)
    (hz.trans hQ.symm)

/-- Over a base colour no point counts, not even one of the tuple. -/
theorem not_counts_base (n : ℕ) (A : (animatedAlgebras k) _⦋0⦌)
    (y : HeckeTuple X (colourOperation.{u} (.whole n false), reducedAlgebra A))
    (z : testScheme (reducedAlgebra A) ⟶ X) : ¬ Counts X y z :=
  fun h => Bool.false_ne_true ((counts_iff y z).1 h).1

/-- On the projective line the neighbourhood of points with coordinates `v i` is where the product
of the `w - v i` vanishes, and off their graphs the product is a unit. -/
theorem counts_line_iff (n : ℕ) (s : Setoid (Fin (n + 1))) (A : (animatedAlgebras k) _⦋0⦌)
    (v : Fin (n + 1) → reducedAlgebra A) (w : reducedAlgebra A)
    (y : HeckeTuple (projectiveLine k) (colourOperation.{u} ⟨n, s, true⟩, reducedAlgebra A))
    (hy : y.1 = fun i => linePoint (v i)) :
    (Counts (projectiveLine k) y (linePoint w) ↔ ∏ i, (w - v i) = 0) ∧
      (LiesOffGraphs (fun i => (linePoint (v i)).left) (𝟙 _) (linePoint w).left ↔
        IsUnit (∏ i, (w - v i))) := by
  have : _root_.IsReduced (reducedAlgebra A) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  refine ⟨(counts_iff y _).trans ?_, liesOffGraphs_linePoint_iff v w⟩
  rw [hy]
  exact (and_iff_right rfl).trans (liesInGraphs_linePoint_iff v w)

/-- The points of the supports over a tuple are the points of `X` that count, each once. -/
theorem nonempty_support_equiv {ρ : HeckeOperation.{u}} {A : (animatedAlgebras k) _⦋0⦌}
    (y : HeckeTuple X (ρ, reducedAlgebra A)) :
    Nonempty ({z : testScheme (reducedAlgebra A) ⟶ X //
        heckeSupportProperty X ⟨(ρ, reducedAlgebra A), ⟨(y, z)⟩⟩} ≃
      {Q : (heckeSupport X).left _⦋0⦌ // (heckeSupport X).hom.app _ Q = tuplePoint X ρ A y}) := by
  obtain ⟨e⟩ := nonempty_elementsWith_equiv reducedHeckeChains (heckePairTuple X)
    (heckeSupportProperty X) (basePoint ρ A) (ULift.up y)
  refine ⟨Equiv.trans ?_ e⟩
  exact
    { toFun := fun z => ⟨⟨(y, z.1)⟩, z.2, rfl⟩
      invFun := fun b => ⟨b.1.down.2, by
        obtain ⟨⟨⟨y', z⟩⟩, hb, h⟩ := b
        obtain rfl : y' = y := congrArg ULift.down h
        exact hb⟩
      left_inv := fun z => rfl
      right_inv := fun b => by
        obtain ⟨⟨⟨y', z⟩⟩, hb, h⟩ := b
        obtain rfl : y' = y := congrArg ULift.down h
        rfl }

variable {X} in
/-- The graph of a point of `X` over an algebra `R`, in the product of `X` with `Spec R`. -/
abbrev graph {R : CommAlgCat.{u} k} (z : testScheme R ⟶ X) :
    (testScheme R).left ⟶ pullback X.hom (testScheme R).hom :=
  pullback.lift z.left (𝟙 _) ((Over.w z).trans (Category.id_comp _).symm)

/-- **At a Hecke colour the points that count are those whose graph lies in the union `Γ_x` of the
graphs of the tuple** (4.1.3). -/
theorem property_iff_range_subset {c : FactorisationColour.{u + 1}} (hc : c.isHecke = true)
    {R : CommAlgCat.{u} k} (y : HeckeTuple X (colourOperation.{u} c, R)) (z : testScheme R ⟶ X) :
    heckeSupportProperty X ⟨(colourOperation.{u} c, R), ⟨(y, z)⟩⟩ ↔
      Set.range (graph z) ⊆ ⋃ i, Set.range (graph (y.1 i)) :=
  (and_iff_right hc).trans (LanglandsTheory.GraphUnion.liesInGraphs_iff_range_subset y.1 z)

/-- **`Γ_x` is closed** (4.1.3), so the part of the product off the tuple, where no point counts, is
open. -/
theorem exists_closeds_property_iff [IsSeparated X.hom] {c : FactorisationColour.{u + 1}}
    (hc : c.isHecke = true) {R : CommAlgCat.{u} k} (y : HeckeTuple X (colourOperation.{u} c, R)) :
    ∃ Γ : TopologicalSpace.Closeds (pullback X.hom (testScheme R).hom :),
      (Γ : Set _) = ⋃ i, Set.range (graph (y.1 i)) ∧ ∀ z : testScheme R ⟶ X,
        heckeSupportProperty X ⟨(colourOperation.{u} c, R), ⟨(y, z)⟩⟩ ↔
          Set.range (graph z) ⊆ Γ := by
  refine ⟨⟨_, isClosed_iUnion_of_finite fun i => ?_⟩, rfl, property_iff_range_subset X hc y⟩
  have : IsClosedImmersion (graph (y.1 i) ≫ pullback.snd X.hom (testScheme R).hom) := by
    rw [pullback.lift_snd]
    infer_instance
  have := IsClosedImmersion.of_comp (graph (y.1 i)) (pullback.snd _ _)
  exact (graph (y.1 i)).isClosedEmbedding.isClosed_range

/-- They are the points of the formal neighbourhood `D_x` of this union: their graph factors through
an infinitesimal neighbourhood. -/
theorem property_iff_formalNeighbourhood [IsSeparated X.hom] {c : FactorisationColour.{u + 1}}
    (hc : c.isHecke = true) {R : CommAlgCat.{u} k} [_root_.IsReduced R]
    (y : HeckeTuple X (colourOperation.{u} c, R)) (z : testScheme R ⟶ X) :
    heckeSupportProperty X ⟨(colourOperation.{u} c, R), ⟨(y, z)⟩⟩ ↔
      ∃ n : ℕ, graphsIdeal y.1 ^ (n + 1) ≤ (graph z).ker :=
  have : IsReduced (testScheme R).left := inferInstanceAs (IsReduced (Spec (CommRingCat.of R)))
  (and_iff_right hc).trans (LanglandsTheory.GraphUnion.liesInGraphs_iff_exists_pow_le_ker y.1 z)

/-- Over a field the points that count at a Hecke colour are the entries of the tuple. -/
theorem property_field_iff {c : FactorisationColour.{u + 1}} (hc : c.isHecke = true)
    {R : CommAlgCat.{u} k} (hR : IsField R) (y : HeckeTuple X (colourOperation.{u} c, R))
    (z : testScheme R ⟶ X) :
    heckeSupportProperty X ⟨(colourOperation.{u} c, R), ⟨(y, z)⟩⟩ ↔ z ∈ Set.range y.1 := by
  refine (and_iff_right hc).trans ⟨fun h => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := LanglandsTheory.FieldValues.exists_eq_of_liesInGraphs hR _ z h
    exact ⟨i, hi.symm⟩
  · rintro ⟨i, rfl⟩ t
    exact ⟨i, congrArg (_ ≫ ·) (Category.id_comp _).symm⟩

/-- On the affine line these are the functions `b` for which the product of the `b - a i` vanishes,
over points with the coordinates `a i`. -/
theorem property_affineLine_iff {c : FactorisationColour.{u + 1}} (hc : c.isHecke = true)
    {R : CommAlgCat.{u} k} [_root_.IsReduced R] (a : c.Label → R) (b : R)
    (y : HeckeTuple (affineLine k) (colourOperation.{u} c, R))
    (hy : y.1 = fun i => ClassicalLanglands.linePoint (a i)) :
    heckeSupportProperty (affineLine k) ⟨(colourOperation.{u} c, R),
      ⟨(y, ClassicalLanglands.linePoint b)⟩⟩ ↔ ∏ i, (b - a i) = 0 := by
  refine (and_iff_right hc).trans ?_
  rw [← isNilpotent_iff_eq_zero, ← liesInGraphs_linePoint]
  exact iff_of_eq (congrArg (fun x => LiesInGraphs (fun i => (x i).left) (𝟙 _) _) hy)

/-- **The neighbourhood of points of the affine line** with the coordinates `a i`: its points are
the functions `b` for which the product of the `b - a i` vanishes. -/
theorem nonempty_support_affineLine_equiv {c : FactorisationColour.{u + 1}}
    (hc : c.isHecke = true) (A : (animatedAlgebras k) _⦋0⦌) (a : c.Label → reducedAlgebra A)
    (y : HeckeTuple (affineLine k) (colourOperation.{u} c, reducedAlgebra A))
    (hy : y.1 = fun i => ClassicalLanglands.linePoint (a i)) :
    Nonempty ({b : reducedAlgebra A // ∏ i, (b - a i) = 0} ≃
      {Q : (heckeSupport (affineLine k)).left _⦋0⦌ //
        (heckeSupport (affineLine k)).hom.app _ Q = tuplePoint _ _ A y}) := by
  have : _root_.IsReduced (reducedAlgebra A) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  exact (nonempty_support_equiv _ y).map (Equiv.trans ((Equiv.ofBijective _
    bijective_linePoint).subtypeEquiv fun b => (property_affineLine_iff hc a b y hy).symm))

/-- **The neighbourhood of disjoint points is a disjoint union of points** (4.2.2): when every label
is a cluster of its own, its points are the locally constant choices of a label. -/
theorem nonempty_support_apart_equiv [IsSeparated X.hom] (n : ℕ) (A : (animatedAlgebras k) _⦋0⦌)
    (y : HeckeTuple X (colourOperation.{u} ⟨n, ⊥, true⟩, reducedAlgebra A)) :
    Nonempty (LocallyConstant (PrimeSpectrum (reducedAlgebra A)) (Fin (n + 1)) ≃
      {Q : (heckeSupport X).left _⦋0⦌ // (heckeSupport X).hom.app _ Q = tuplePoint X _ A y}) := by
  have : IsReduced (testScheme (reducedAlgebra A)).left :=
    have : _root_.IsReduced (reducedAlgebra A) :=
      (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
    inferInstanceAs (IsReduced (Spec (CommRingCat.of (reducedAlgebra A))))
  obtain ⟨e⟩ := nonempty_locallyConstant_equiv (ι := Fin (n + 1)) y.1 fun i j h => y.2 i j h
  obtain ⟨e'⟩ := nonempty_support_equiv X y
  exact ⟨(e.trans (Equiv.subtypeEquivRight fun z => (and_iff_right rfl).symm)).trans e'⟩

/-- Two rational points. -/
abbrev twoPoints (k : Type u) [Field k] : Over (Spec (CommRingCat.of k)) :=
  testScheme (CommAlgCat.of k (k × k))

/-- One of the two rational points, an algebra map read as a point. -/
abbrev pointOf (f : k × k →ₐ[k] k) : testScheme (CommAlgCat.of k k) ⟶ twoPoints k :=
  (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom f).op

/-- Of two rational points, one does not count over the other, and each over itself. -/
theorem support_colour :
    ¬ slotSupports (twoPoints k) (outputSlot (colourOperation.{u} (.whole 0 true)))
        (fun _ => pointOf (AlgHom.fst k k k)) (pointOf (AlgHom.snd k k k)) ∧
      slotSupports (twoPoints k) (outputSlot (colourOperation.{u} (.whole 0 true)))
        (fun _ => pointOf (AlgHom.fst k k k)) (pointOf (AlgHom.fst k k k)) := by
  refine ⟨fun h => ?_,
    rfl, fun t => ⟨(0 : Fin 1), congrArg (_ ≫ ·) (Category.id_comp _).symm⟩⟩
  let t : (testScheme (CommAlgCat.of k k)).left := (⊥ : PrimeSpectrum k)
  obtain ⟨i, hi⟩ := h.2 t
  rw [Category.id_comp] at hi
  have e := congrArg (fun φ => φ default) hi
  simp only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] at e
  have hm : ((0 : k), (1 : k)) ∈
      ((pointOf (AlgHom.fst k k k)).left t : PrimeSpectrum (k × k)).asIdeal :=
    (Ideal.zero_mem _ : (0 : k) ∈ (⊥ : PrimeSpectrum k).asIdeal)
  rw [← e] at hm
  exact one_ne_zero (α := k) hm

/-- As pairs: a point of the tuple counts at a Hecke colour and the other rational point does
not. -/
theorem property_colour :
    ¬ heckeSupportProperty (twoPoints k) ⟨(colourOperation.{u} (.whole 0 true), CommAlgCat.of k k),
        ⟨(⟨fun _ => pointOf (AlgHom.fst k k k), fun _ _ h => absurd trivial h⟩,
          pointOf (AlgHom.snd k k k))⟩⟩ ∧
      heckeSupportProperty (twoPoints k) ⟨(colourOperation.{u} (.whole 0 true), CommAlgCat.of k k),
        ⟨(⟨fun _ => pointOf (AlgHom.fst k k k), fun _ _ h => absurd trivial h⟩,
          pointOf (AlgHom.fst k k k))⟩⟩ :=
  support_colour

/-- As pairs: over the module every point counts, with or without labels. -/
theorem property_module (m : ℕ) (R : CommAlgCat.{u} k)
    (y : HeckeTuple X (moduleOperation.{u} m, R)) (z : testScheme R ⟶ X) :
    heckeSupportProperty X ⟨(moduleOperation.{u} m, R), ⟨(y, z)⟩⟩ :=
  trivial

/-- As pairs: over a base colour or a scalar no point counts. -/
theorem not_property_base (n : ℕ) (R : CommAlgCat.{u} k)
    (y : HeckeTuple X (colourOperation.{u} (.whole n false), R)) (z : testScheme R ⟶ X) :
    ¬ heckeSupportProperty X ⟨(colourOperation.{u} (.whole n false), R), ⟨(y, z)⟩⟩ :=
  fun h => Bool.false_ne_true h.1

theorem not_property_scalar (R : CommAlgCat.{u} k) (y : HeckeTuple X (scalarOperation.{u}, R))
    (z : testScheme R ⟶ X) : ¬ heckeSupportProperty X ⟨(scalarOperation.{u}, R), ⟨(y, z)⟩⟩ :=
  id

/-- Over a base colour no point counts, not even one of the tuple. -/
theorem support_base (n : ℕ) (R : CommAlgCat.{u} k) (z : testScheme R ⟶ X) :
    ¬ slotSupports X (outputSlot (colourOperation.{u} (.whole n false))) (fun _ => z) z :=
  fun h => Bool.false_ne_true h.1

/-! ## The spaces -/

/-- With values in the point the spaces are the tuples. -/
theorem isIso_point : IsIso (localSystemPoints X (Prestack.point k)).hom := by
  have key : ∀ {U : Over (heckeTuples X).left}
      (a b : U ⟶ (Over.pullback (heckeTuples.toAlgebras X)).obj (Prestack.point k).obj), a = b := by
    have : ∀ {U : Over (heckeTuples X).left}
        (a : U ⟶ (Over.pullback (heckeTuples.toAlgebras X)).obj (Prestack.point k).obj),
        a.left ≫ pullback.fst _ _ = U.hom ≫ heckeTuples.toAlgebras X := fun {U} a =>
      (congrArg (a.left ≫ ·) (Category.comp_id _).symm).trans ((congrArg (a.left ≫ ·)
        pullback.condition).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w a))))
    intro U a b
    exact Over.OverMorphism.ext (pullback.hom_ext ((this a).trans (this b).symm)
      ((Over.w a).trans (Over.w b).symm))
  have : ∀ n, IsIso ((localSystemPoints X (Prestack.point k)).hom.app n) := fun n =>
    (isIso_iff_bijective _).2 ⟨fun (x : MappingSimplex _ _ n) (y : MappingSimplex _ _ n)
        (h : SSet.yonedaEquiv x.base = SSet.yonedaEquiv y.base) =>
      MappingSimplex.eq_of_map_eq (SSet.yonedaEquiv.injective h) (key _ _),
      fun σ => ⟨MappingSimplex.mk (SSet.yonedaEquiv.symm σ)
        (Over.homMk (pullback.lift (((arrowsOut _).obj _).hom ≫ heckeTuples.toAlgebras X)
          ((arrowsOut _).obj _).hom (Category.comp_id _)) (pullback.lift_snd _ _ _)),
        Equiv.apply_symm_apply _ _⟩⟩
  exact NatIso.isIso_of_isIso_app (localSystemPoints X (Prestack.point k)).hom

/-- Over a module without labels a point has a value in `W` at every rational point, so a
prestack without points receives none. -/
theorem isEmpty_module (s : Over.mk (𝟙 _) ⟶ X) (W : Prestack k) (hW : IsEmpty (W.points _⦋0⦌))
    (A : (animatedAlgebras k) _⦋0⦌)
    (y : HeckeTuple X (moduleOperation.{u} 0, reducedAlgebra A)) :
    ¬ ∃ P : (localSystemPoints X W).left _⦋0⦌,
      (localSystemPoints X W).hom.app _ P = tuplePoint X (moduleOperation 0) A y := by
  rintro ⟨P, hP⟩
  let x : MappingSimplex (heckeSupport X)
    ((Over.pullback (heckeTuples.toAlgebras X)).obj W.obj) (op ⦋0⦌) := P
  obtain ⟨Q, hQ⟩ := exists_support_module X s A y
  have hz : SSet.yonedaEquiv.symm Q ≫ (heckeSupport X).hom = x.base :=
    SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hQ.trans hP.symm)
  exact hW.false ((pullback.fst W.proj (heckeTuples.toAlgebras X)).app _
    (mappingFibration.evalSimplex x (SSet.yonedaEquiv.symm Q) hz))

/-- A part of an operation with scalar output has scalar output: nothing counts there. -/
theorem not_supports_of_part {ρ : HeckeOperation.{u}} (f : scalarOperation.{u} ⟶ ρ)
    {R : CommAlgCat.{u} k} (x : Fin (outputSlot ρ).labels → (testScheme R ⟶ X))
    (z : testScheme R ⟶ X) : ¬ slotSupports X (outputSlot ρ) x z := by
  have h : slotMap f.post (outputSlot ρ) =
      some (Slot.scalar (0 : Fin 1) : Slot scalarObj.{u}) := slotMap_outputSlot f
  revert x h
  generalize outputSlot ρ = s
  intro x h
  rcases s with a | i | _
  · simp only [slotMap] at h
    split at h
    · cases h
    · rcases hb : Hom.points f.post |>.index a with _ | c <;> rw [hb] at h <;> cases h
  · exact id
  · cases h

/-- The operation of a point of the tuples. -/
abbrev tupleOperation : (heckeTuples X).left ⟶ nerve HeckeOperation.{u} :=
  (heckeTuples X).hom ≫ fst _ _

/-- A part of an operation with a base colour as output has such an output or a scalar: nothing
counts there. -/
theorem not_supports_of_part_base {m : ℕ} {ρ : HeckeOperation.{u}}
    (f : colourOperation.{u} (.whole m false) ⟶ ρ) {R : CommAlgCat.{u} k}
    (x : Fin (outputSlot ρ).labels → (testScheme R ⟶ X)) (z : testScheme R ⟶ X) :
    ¬ slotSupports X (outputSlot ρ) x z := by
  have h : slotMap f.post (outputSlot ρ) =
      some (Slot.colour (0 : Fin 1) : Slot (colourObj.{u} (.whole m false))) :=
    slotMap_outputSlot f
  revert x h
  generalize outputSlot ρ = s
  intro x h
  rcases s with a | i | _
  · simp only [slotMap] at h
    split at h
    · cases h
    · rcases hb : Hom.points f.post |>.index a with _ | c <;> rw [hb] at h
      · cases h
      · exact fun h' => Bool.false_ne_true
          (((Hom.points f.post).isHecke_eq_false a c hb rfl).symm.trans h'.1)
  · exact id
  · cases h

section NoSupport

variable {ρ : HeckeOperation.{u}} (hρ : ∀ {ρ' : HeckeOperation.{u}}, (ρ ⟶ ρ') →
  ∀ {R : CommAlgCat.{u} k} (x : Fin (outputSlot ρ').labels → (testScheme R ⟶ X))
    (z : testScheme R ⟶ X), ¬ slotSupports X (outputSlot ρ') x z)

include hρ

/-- When no point counts at the parts of an operation, nothing lies over the maps out of its
tuples. -/
theorem isEmpty_triples (A : (animatedAlgebras k) _⦋0⦌) (y : HeckeTuple X (ρ, reducedAlgebra A))
    (n : SimplexCategoryᵒᵖ) :
    IsEmpty ((pullback (pullback.snd (SSet.yonedaEquiv.symm (tuplePoint X ρ A y))
      (arrowSource (heckeTuples X).left) ≫ arrowTarget (heckeTuples X).left)
        (heckeSupport X).hom : SSet.{u + 1}).obj n) := by
  let T := (heckeTuples X).left
  let N := heckeSupport X
  let σ : Δ[0] ⟶ T := SSet.yonedaEquiv.symm (tuplePoint X ρ A y)
  let U := pullback (pullback.snd σ (arrowSource T) ≫ arrowTarget T) N.hom
  refine ⟨fun (p : U.obj n) => ?_⟩
  let v : Δ[0] ⟶ U :=
    SSet.yonedaEquiv.symm (U.map (SimplexCategory.const ⦋0⦌ n.unop 0).op p)
  let a : Δ[0] ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj T :=
    v ≫ pullback.fst _ _ ≫ pullback.snd _ _
  let Q : N.left _⦋0⦌ := SSet.yonedaEquiv (v ≫ pullback.snd _ _)
  let G : (Δ[1] : SSet.{u + 1}) ⟶ T :=
    lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ MonoidalClosed.uncurry a
  have key : ∀ i : Fin 2, a ≫ SSet.evalAt T (SSet.stdSimplex.obj₀Equiv.symm i) =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) ≫ G := fun i => by
    rw [SSet.evalAt, comp_lift_assoc, comp_lift_assoc, MonoidalClosed.uncurry_eq,
      lift_whiskerLeft_assoc, SSet.comp_const, Category.comp_id, Category.comp_id,
      SSet.stdSimplex.isTerminalObj₀.hom_ext
        (SSet.const _ ≫ SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _), Category.id_comp]
  let g : ComposableArrows HeckeOperation.{u} 1 :=
    (tupleOperation X).app _ (SSet.yonedaEquiv G)
  have val : ∀ (i : Fin 2) (t : T _⦋0⦌),
      a ≫ SSet.evalAt T (SSet.stdSimplex.obj₀Equiv.symm i) = SSet.yonedaEquiv.symm t →
      g.obj i = ((tupleOperation X).app _ t : ComposableArrows HeckeOperation.{u} 0).obj 0 := by
    intro i t e
    have h : T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op (SSet.yonedaEquiv G) = t :=
      ((NatTrans.naturality_apply G (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op _).symm.trans rfl).trans
        ((congrArg SSet.yonedaEquiv ((key i).symm.trans e)).trans (Equiv.apply_symm_apply _ _))
    rw [← h, NatTrans.naturality_apply]
    rfl
  have h₀ : g.obj 0 = ρ := by
    refine (val 0 _ ?_).trans (congrArg
      (fun b : (nerve HeckeOperation.{u} ⊗ animatedAlgebras k) _⦋0⦌ =>
        (b.1 : ComposableArrows HeckeOperation.{u} 0).obj 0)
      (fst_elementsOverMk reducedHeckeChains (basePoint ρ A) (ULift.up y)))
    rw [Category.assoc, Category.assoc, ← InfinityCat.arrowSource_eq, ← pullback.condition,
      ← Category.assoc, ← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext
        ((v ≫ pullback.fst _ _) ≫ pullback.fst σ _) (𝟙 _), Category.id_comp]
    rfl
  have h₁ : g.obj 1 = ((tupleOperation X).app _ (N.hom.app _ Q) :
      ComposableArrows HeckeOperation.{u} 0).obj 0 := by
    refine val 1 _ (SSet.yonedaEquiv.injective ((congrArg SSet.yonedaEquiv ?_).trans
      (SSet.yonedaEquiv_comp (v ≫ pullback.snd _ _) N.hom |>.trans
        (Equiv.apply_symm_apply _ _).symm)))
    rw [Category.assoc, Category.assoc, ← InfinityCat.arrowTarget_eq, pullback.condition,
      ← Category.assoc]
  let c : ComposableArrows (heckeSupportProperty X).FullSubcategory 0 :=
    (pullback.snd reducedHeckeChains
      (nerveMap ((heckeSupportProperty X).ι ⋙ CategoryOfElements.π (heckePairFunctor X)))).app _ Q
  have h₂ : ((tupleOperation X).app _ (N.hom.app _ Q) :
      ComposableArrows HeckeOperation.{u} 0).obj 0 = (c.obj 0).1.1.1 := by
    have hfst : N.hom ≫ (heckeTuples X).hom = pullback.fst _ _ := pullback.lift_fst _ _ _
    exact (congrArg (fun b : (nerve HeckeOperation.{u} ⊗ animatedAlgebras k) _⦋0⦌ =>
        (b.1 : ComposableArrows HeckeOperation.{u} 0).obj 0)
        (ConcreteCategory.congr_hom (NatTrans.congr_app hfst _) Q)).trans
      (congrArg (fun d : ComposableArrows (HeckeOperationWithAlgebra k) 0 => (d.obj 0).1)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
          (f := reducedHeckeChains) (g := nerveMap ((heckeSupportProperty X).ι ⋙
            CategoryOfElements.π (heckePairFunctor X)))) _) Q))
  exact hρ
    (eqToHom h₀.symm ≫ g.map' 0 1 ≫ eqToHom (h₁.trans h₂)) _ _ (c.obj 0).2

/-- Then a point is no more than its tuple. -/
theorem existsUnique_of_not_supports (W : Prestack k) (A : (animatedAlgebras k) _⦋0⦌)
    (y : HeckeTuple X (ρ, reducedAlgebra A)) :
    ∃! P : (localSystemPoints X W).left _⦋0⦌,
      (localSystemPoints X W).hom.app _ P = tuplePoint X ρ A y := by
  have hU := isEmpty_triples X hρ A y
  refine ⟨MappingSimplex.mk (SSet.yonedaEquiv.symm (tuplePoint X ρ A y)) (Over.homMk
    { app n := ↾fun p => ((hU n).false p).elim
      naturality n m θ := ConcreteCategory.hom_ext _ _ fun p => ((hU n).false p).elim }
    (NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun p =>
      ((hU n).false p).elim))), Equiv.apply_symm_apply _ _, fun ⟨b, f⟩ hP => ?_⟩
  obtain rfl := SSet.yonedaEquiv.injective (hP.trans (Equiv.apply_symm_apply _ _).symm)
  exact congrArg (MappingSimplex.mk _) (Over.OverMorphism.ext (NatTrans.ext (funext fun n =>
    ConcreteCategory.hom_ext _ _ fun p => ((hU n).false p).elim)))

end NoSupport

/-- Over a scalar a point is no more than its tuple, whatever `W`. -/
theorem existsUnique_scalar (W : Prestack k) (A : (animatedAlgebras k) _⦋0⦌)
    (y : HeckeTuple X (scalarOperation.{u}, reducedAlgebra A)) :
    ∃! P : (localSystemPoints X W).left _⦋0⦌,
      (localSystemPoints X W).hom.app _ P = tuplePoint X scalarOperation A y :=
  existsUnique_of_not_supports X (not_supports_of_part X) W A y

/-- So it is over a base colour. -/
theorem existsUnique_base (W : Prestack k) (m : ℕ) (A : (animatedAlgebras k) _⦋0⦌)
    (y : HeckeTuple X (colourOperation.{u} (.whole m false), reducedAlgebra A)) :
    ∃! P : (localSystemPoints X W).left _⦋0⦌,
      (localSystemPoints X W).hom.app _ P = tuplePoint X _ A y :=
  existsUnique_of_not_supports X (not_supports_of_part_base X) W A y

/-- Over a scalar there is nothing more than the tuple, whatever `W`. -/
theorem exists_scalar (W : Prestack k) (A : (animatedAlgebras k) _⦋0⦌)
    (y : HeckeTuple X (scalarOperation.{u}, reducedAlgebra A)) :
    ∃ P : (localSystemPoints X W).left _⦋0⦌,
      (localSystemPoints X W).hom.app _ P = tuplePoint X scalarOperation A y :=
  (existsUnique_scalar X W A y).exists

/-- Where some point counts the values matter: the constant maps to the prestack of two points are
two points over one tuple. -/
theorem exists_two_points {ρ : HeckeOperation.{u}} {A : (animatedAlgebras k) _⦋0⦌}
    (y : HeckeTuple X (ρ, reducedAlgebra A)) {z : testScheme (reducedAlgebra A) ⟶ X}
    (hz : Counts X y z) :
    ∃ P : Bool → (localSystemPoints X (CentralTwistFixtures.twoPoints k)).left _⦋0⦌,
      Function.Injective P ∧ ∀ b, (localSystemPoints X _).hom.app _ (P b) = tuplePoint X ρ A y := by
  obtain ⟨Q, hQ⟩ := hz
  refine ⟨CentralTwistFixtures.constantPoint (heckeSupport X) (heckeTuples.toAlgebras X)
    (SSet.yonedaEquiv.symm (tuplePoint X ρ A y)),
    CentralTwistFixtures.constantPoint_injective _ _ _ (SSet.yonedaEquiv.symm Q)
      (SSet.yonedaEquiv.injective ?_), fun _ => Equiv.apply_symm_apply _ _⟩
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact hom_eq_tuplePoint_iff.2 ⟨z, hQ⟩

/-- In particular a scheme with a rational point has two constant local systems with two values. -/
theorem exists_two_module (s : Over.mk (𝟙 _) ⟶ X) (A : (animatedAlgebras k) _⦋0⦌)
    (y : HeckeTuple X (moduleOperation.{u} 0, reducedAlgebra A)) :
    ∃ P : Bool → (localSystemPoints X (CentralTwistFixtures.twoPoints k)).left _⦋0⦌,
      Function.Injective P ∧ ∀ b, (localSystemPoints X _).hom.app _ (P b) = tuplePoint X _ A y :=
  exists_two_points X y ((counts_iff y
    (Over.homMk (U := testScheme (reducedAlgebra A)) (testScheme _).hom (Category.comp_id _) ≫
      s)).2 trivial)

/-- So has the neighbourhood of one point. -/
theorem exists_two_disc (A : (animatedAlgebras k) _⦋0⦌)
    (y : HeckeTuple X (colourOperation.{u} (.whole 0 true), reducedAlgebra A)) :
    ∃ P : Bool → (localSystemPoints X (CentralTwistFixtures.twoPoints k)).left _⦋0⦌,
      Function.Injective P ∧ ∀ b, (localSystemPoints X _).hom.app _ (P b) = tuplePoint X _ A y :=
  exists_two_points X y ((counts_iff y (y.1 (0 : Fin 1))).2
    ⟨rfl, fun _ => ⟨(0 : Fin 1), congrArg (_ ≫ ·) (Category.id_comp _).symm⟩⟩)

/-- The projections forget the tuple and the map. -/
theorem toAlgebras_module (W : Prestack k) (A : (animatedAlgebras k) _⦋0⦌)
    (y : HeckeTuple X (moduleOperation.{u} 0, reducedAlgebra A))
    (P : (localSystemPoints X W).left _⦋0⦌)
    (hP : (localSystemPoints X W).hom.app _ P = tuplePoint X (moduleOperation 0) A y) :
    (localSystemPoints.toAlgebras X W).app _ P = A ∧
      (localSystemPoints.toOperation X W).app _ P = ComposableArrows.mk₀ (moduleOperation 0) := by
  have h : (heckeTuples X).hom.app _ ((localSystemPoints X W).hom.app _ P) =
      basePoint (moduleOperation.{u} 0) A :=
    (congrArg _ hP).trans (fst_elementsOverMk _ _ _)
  exact ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩

/-! ## The source's spaces -/

section Source

open LocalSystemPoints LanglandsSpectral

/-- The tuples of `n + 1` points, over the Hecke colour with as many labels in one cluster. -/
abbrev colourTuples (n : ℕ) : (tuplesDeRham X (ULift.{u} (Fin (n + 1)))).points ⟶
    (heckeTuples X).left :=
  outputTuples X (ρ := colourOperation (.whole n true)) fun _ _ => trivial

/-- **Over a Hecke colour with one cluster the tuples are `(X^(n + 1))_dR`.** -/
theorem isPullback_colourTuples (n : ℕ) :
    IsPullback (colourTuples X n) (tuplesDeRham X (ULift.{u} (Fin (n + 1)))).proj
      (heckeTuples X).hom (atOperation k (colourOperation (.whole n true))) :=
  isPullback_labelledTuples X _ _

/-- **These tuples cover the Ran space**: a non-empty finite set of points is the set of entries of
a tuple `t` over one of the colours. -/
theorem exists_colourTuple (S : (Prestack.ranSpace X).points _⦋0⦌) :
    ∃ (t : (heckeTuples X).left _⦋0⦌) (n : ℕ)
      (s : (tuplesDeRham X (ULift.{u} (Fin (n + 1)))).points _⦋0⦌), (colourTuples X n).app _ s = t ∧
        (Prestack.Hom.points (tupleRange X (ULift.{u} (Fin (n + 1))))).app _ s = S := by
  obtain ⟨T, s, hs, -⟩ := exists_universal_tuple X S
  obtain ⟨n, hn⟩ : ∃ n, Nat.card (ULift.down T).carrier = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero Nat.card_pos.ne'
  let φ : ULift.{u} (Fin (n + 1)) ≃ (ULift.down T).carrier :=
    Equiv.ulift.trans ((Finite.equivFin _).trans (finCongr hn)).symm
  refine ⟨_, n, (Prestack.Hom.points (tuplesDiagonal X φ)).app _ s, rfl, Eq.trans ?_ hs⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (congrArg Prestack.Hom.points (tuplesDiagonal_tupleRange X φ.surjective)) _) s

/-- **Over a Hecke colour with one cluster the points that count are those in the graphs of the
tuple**, for all animated algebras and their maps. -/
theorem isPullback_colourSupport (n : ℕ) :
    IsPullback (incidenceSupport X (ρ := colourOperation (.whole n true)) (fun _ _ => trivial)
        ⟨_, rfl, rfl⟩)
      (incidenceDeRham X (ULift.{u} (Fin (n + 1)))).hom (heckeSupport X).hom (colourTuples X n) :=
  isPullback_incidenceSupport X _ _

local instance (n : ℕ) : Nonempty (OutputLabels (colourOperation.{u} (.whole n true))) :=
  inferInstanceAs (Nonempty (ULift.{u} (Fin (n + 1))))

/-- **Over a Hecke colour the spaces are `W_Ran`**, the maps to `W` from the de Rham stack of the
formal neighbourhood of a point of the Ran space, pulled back to tuples: restriction to the formal
neighbourhood is a trivial fibration. -/
theorem trivialFibrations_colour (W : Prestack k) (n : ℕ)
    {f : (Over.pullback (colourTuples X n)).obj (localSystemPoints X W) ⟶
      (Over.pullback (Prestack.Hom.points (tupleRange X (ULift.{u} (Fin (n + 1)))))).obj
        (mappingFibration (ranIncidence X) (targetOverRan X W))}
    (hf : f = ranRestriction X (ρ := colourOperation (.whole n true)) (fun _ _ => trivial)
      ⟨_, rfl, rfl⟩ W) : SSet.trivialFibrations f.left :=
  hf ▸ trivialFibrations_ranRestriction X _ _ W

/-- **Over the module the spaces are local systems with a tuple**, the points of
`Maps(X_dR, W) × (X^m)_dR`: restriction to the curve is a trivial fibration. -/
theorem trivialFibrations_module (W : Prestack k) (m : ℕ)
    {f : (Over.pullback (curveTuples X (ρ := moduleOperation m) rfl)).obj (localSystemPoints X W) ⟶
      (Over.pullback (tuplesDeRham X (ULift.{u} (Fin m))).proj).obj (localSystems X W).obj}
    (hf : f = curveRestriction X (ρ := moduleOperation m) rfl W) : SSet.trivialFibrations f.left :=
  hf ▸ trivialFibrations_curveRestriction X _ W

variable {W : Prestack k}

/-- **Over distinct rational points of a Hecke colour the space is the power of `W`** (4.2.2), by
the values at the points. -/
theorem exists_isPointwiseEquivalence_distinct [CharZero k] [IsSeparated X.hom] {n : ℕ}
    {x : ULift.{u} (Fin (n + 1)) → (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)}
    (hx : Function.Injective x) {B F : Prestack k} (hW : IsDerivedStack W.obj)
    {p : ULift.{u} (Fin (n + 1)) → (B ⟶ W)} (hB : IsLimit (Fan.mk B p))
    {a : F.points ⟶ pullback (localSystemPoints X W).hom (colourTuples X n)}
    (sq : IsPullback a F.proj (pullback.snd _ _)
      (Prestack.Hom.points (SatakeTheory.Tori.rationalTuple x))) :
    ∃ v : F ⟶ B, Prestack.IsPointwiseEquivalence v ∧ ∀ i, Prestack.Hom.points (v ≫ p i) =
      (a ≫ (neighbourhoodRestriction X (ρ := colourOperation (.whole n true)) (fun _ _ => trivial)
        ⟨_, rfl, rfl⟩ W).left) ≫ Prestack.Hom.points (SatakeTheory.Tori.entryValue X W i) :=
  exists_isPointwiseEquivalence _ _ hx hW hB sq

/-- The tuples of `n + 1` points, over the operation by which a colour acts on the module. -/
abbrev actedTuples (n : ℕ) : (tuplesDeRham X (ULift.{u} (Fin (n + 1)))).points ⟶
    (heckeTuples X).left :=
  curveTuples X (ρ := heckeOperation n) rfl

variable {n : ℕ} {K : SSet.{u + 1}}
  (x : K ⟶ pullback (localSystemPoints X W).hom (actedTuples X n))

/-- Where a colour acts, a local system with a tuple moves to the colour. -/
theorem exists_moved :
    ∃ y, MovesTo X (colourPart n) (fun _ _ => trivial) (fun _ _ => trivial) x y :=
  exists_movesTo X _ _ _ x

variable {X x} in
/-- **It moves as by `ev`**: on the formal neighbourhood of the tuple the new point is the
restriction of the local system, up to a homotopy over the tuples. -/
theorem verticallyHomotopic_moved
    {y : K ⟶ pullback (localSystemPoints X W).hom (colourTuples X n)}
    (h : MovesTo X (colourPart n) (fun _ _ => trivial) (fun _ _ => trivial) x y) :
    SSet.VerticallyHomotopic
      (Prestack.Hom.points (spreadProj X W (ULift.{u} (Fin (n + 1))))) (y ≫ pullback.snd _ _)
      ((x ≫ (curveRestriction X (ρ := heckeOperation n) rfl W).left) ≫
        Prestack.Hom.points (restrictToTuple X W (ULift.{u} (Fin (n + 1)))))
      (y ≫ (neighbourhoodRestriction X (ρ := colourOperation (.whole n true))
        (fun _ _ => trivial) ⟨_, rfl, rfl⟩ W).left) := by
  have e : tupleChange X W (partLabel (colourPart.{u} n)) ≫
      restrictToTuple X W (ULift.{u} (Fin (n + 1))) = restrictToTuple X W _ :=
    (congrArg (· ≫ _) (tupleChange_id (ι := ULift.{u} (Fin (n + 1))) X W)).trans
      (Category.id_comp _)
  exact e ▸ h.verticallyHomotopic_module ⟨_, rfl, rfl⟩ rfl

/-- The tuples of two united colours, in one cluster. -/
abbrev unitedTuples (m n : ℕ) : (tuplesDeRham X (ULift.{u} (Fin (m + 1 + n + 1)))).points ⟶
    (heckeTuples X).left :=
  outputTuples X (ρ := uniteOperation m n ⊤) fun _ _ => trivial

/-- The tuples of the first of them. -/
abbrev firstTuples (m n : ℕ) : (tuplesDeRham X (ULift.{u} (Fin (m + 1)))).points ⟶
    (heckeTuples X).left :=
  outputTuples X (ρ := pairOperation m n 0) fun _ _ => trivial

variable {X} in
/-- **Moved to the first of two united colours, a map out of `D_{x' ∪ x''}` is restricted to
`D_x'`** (4.2.3), up to a homotopy over the tuples. -/
theorem verticallyHomotopic_first {m n : ℕ}
    {x : K ⟶ pullback (localSystemPoints X W).hom (unitedTuples X m n)}
    {y : K ⟶ pullback (localSystemPoints X W).hom (firstTuples X m n)}
    (h : MovesTo X (firstPart m n ⊤) (fun _ _ => trivial) (fun _ _ => trivial) x y) :
    SSet.VerticallyHomotopic
      (Prestack.Hom.points (spreadProj X W (ULift.{u} (Fin (m + 1))))) (y ≫ pullback.snd _ _)
      ((x ≫ (neighbourhoodRestriction X (ρ := uniteOperation m n ⊤)
        (fun _ _ => trivial) ⟨_, rfl, rfl⟩ W).left) ≫ Prestack.Hom.points
          (spreadDiagonal X W fun i : ULift.{u} (Fin (m + 1)) => ⟨Fin.castAdd (n + 1) i.down⟩))
      (y ≫ (neighbourhoodRestriction X (ρ := pairOperation m n 0)
        (fun _ _ => trivial) ⟨_, rfl, rfl⟩ W).left) :=
  h.verticallyHomotopic_colour ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩

/-- The tuples of the second. -/
abbrev secondTuples (m n : ℕ) : (tuplesDeRham X (ULift.{u} (Fin (n + 1)))).points ⟶
    (heckeTuples X).left :=
  outputTuples X (ρ := pairOperation m n 1) fun _ _ => trivial

variable {X} in
/-- **Moved to the second, it is restricted to `D_x''`** (4.2.3). -/
theorem verticallyHomotopic_second {m n : ℕ}
    {x : K ⟶ pullback (localSystemPoints X W).hom (unitedTuples X m n)}
    {y : K ⟶ pullback (localSystemPoints X W).hom (secondTuples X m n)}
    (h : MovesTo X (secondPart m n ⊤) (fun _ _ => trivial) (fun _ _ => trivial) x y) :
    SSet.VerticallyHomotopic
      (Prestack.Hom.points (spreadProj X W (ULift.{u} (Fin (n + 1))))) (y ≫ pullback.snd _ _)
      ((x ≫ (neighbourhoodRestriction X (ρ := uniteOperation m n ⊤)
        (fun _ _ => trivial) ⟨_, rfl, rfl⟩ W).left) ≫ Prestack.Hom.points
          (spreadDiagonal X W fun i : ULift.{u} (Fin (n + 1)) => ⟨Fin.natAdd (m + 1) i.down⟩))
      (y ≫ (neighbourhoodRestriction X (ρ := pairOperation m n 1)
        (fun _ _ => trivial) ⟨_, rfl, rfl⟩ W).left) :=
  h.verticallyHomotopic_colour ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩

end Source

end LanglandsStatement.LocalSystemPointsSanity

end
