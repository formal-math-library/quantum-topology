import Canon.LanglandsStatement.SatakeFunctor.ClusterTuple
import Canon.Lemmas.LanglandsStatement.RepresentationPointsFixtures
import Canon.Lemmas.ClassicalLanglands.DiscSubtuple

/-!
# Tests for tuples with disjoint clusters

With one cluster every tuple is allowed; two clusters allow two different points of the line and
not two equal ones, nor two families of points that are different as maps but meet at one point of
the base.  In general the condition is that the graphs of points of different clusters have no
common point.
-/

namespace LanglandsStatement.ClusterTupleSanity

universe u w

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ClassicalLanglands RepresentationPointsFixtures

noncomputable section

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- With one cluster no disjointness is asked. -/
theorem isClusterDisjoint_whole (n : ℕ) (b : Bool) {R : CommAlgCat.{u} k}
    (x : (FactorisationColour.whole.{u + 1} n b).Label → (testScheme R ⟶ X)) :
    IsClusterDisjoint X (FactorisationColour.whole n b) x :=
  fun _ _ h => absurd trivial h

/-- Equal points in two clusters are not allowed. -/
theorem not_isClusterDisjoint_equal (p : testScheme (CommAlgCat.of k k) ⟶ X) :
    ¬ IsClusterDisjoint X apart.{u} (fun _ => p) := fun h =>
  h (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one (nonempty_point (k := k)).some PUnit.unit (by simp)

/-- Two different points of the line in two clusters are allowed. -/
theorem isClusterDisjoint_line :
    IsClusterDisjoint (line k) apart.{u}
      (fun i => linePoint ((![0, 1] : Fin 2 → k) i)) := by
  intro i j hij t _ h
  have := isIso_residue (k := k) t
  have e := linePoint_left_injective (by simpa [cancel_epi] using h :
    (linePoint ((![0, 1] : Fin 2 → k) j)).left = (linePoint ((![0, 1] : Fin 2 → k) i)).left)
  have hne : i ≠ j := hij
  have key : ∀ i j : Fin 2, (![0, 1] : Fin 2 → k) j = ![0, 1] i → i = j := by
    intro i j e
    match i, j with
    | 0, 0 => rfl
    | 1, 1 => rfl
    | 0, 1 => exact absurd e (by simp)
    | 1, 0 => exact absurd e (by simp)
  exact hne (key i j e)

/-- Points of two different clusters are disjoint from each other in either order. -/
theorem symm (c : FactorisationColour.{w})
    {R : CommAlgCat.{u} k} {x : c.Label → (testScheme R ⟶ X)} (hx : IsClusterDisjoint X c x)
    {i j : c.Label} (h : ¬ c.cluster i j) :
    LiesOffGraphs (fun _ : PUnit.{1} => (x i).left) (𝟙 _) (x j).left ∧
      LiesOffGraphs (fun _ : PUnit.{1} => (x j).left) (𝟙 _) (x i).left :=
  ⟨hx i j h, hx j i fun e => h (c.cluster.symm e)⟩

/-- Rational points are allowed when those of different clusters have different coordinates. -/
theorem line_allows (c : FactorisationColour.{w}) (v : c.Label → k)
    (hv : ∀ i j, ¬ c.cluster i j → v i ≠ v j) :
    IsClusterDisjoint (line k) c fun i => linePoint (v i) := by
  intro i j hij t _ h
  have := isIso_residue (k := k) t
  exact hv i j hij (linePoint_left_injective (by simpa [cancel_epi] using h :
    (linePoint (v j)).left = (linePoint (v i)).left)).symm

/-- Three labels of which the last is a cluster of its own. -/
def lastApart : FactorisationColour.{w} where
  size := 2
  cluster := Setoid.ker fun i : Fin 3 => decide (i = 2)
  isHecke := true

/-- Two equal points in one cluster and another one in the second are allowed. -/
theorem lastApart_allows :
    IsClusterDisjoint (line k) lastApart.{w}
      fun i => linePoint ((fun i : Fin 3 => if i = 2 then (1 : k) else 0) i) :=
  line_allows _ _ (show ∀ i j : Fin 3, ¬ (decide (i = 2) = decide (j = 2)) →
      (if i = 2 then (1 : k) else 0) ≠ if j = 2 then (1 : k) else 0 by
    intro i j hij
    by_cases hi : i = 2 <;> by_cases hj : j = 2 <;> simp_all)

variable (k) in
/-- The moving point of the line over the line. -/
def movingPoint : testScheme (CommAlgCat.of k (Polynomial k)) ⟶ line k :=
  𝟙 _

variable (k) in
/-- The constant point `0` of the line over the line. -/
def zeroPoint : testScheme (CommAlgCat.of k (Polynomial k)) ⟶ line k :=
  (algSpec (CommRingCat.of k)).map
    (CommAlgCat.ofHom ((Algebra.ofId k (Polynomial k)).comp (Polynomial.aeval (0 : k)))).op

/-- At `0` both families give the point `0`. -/
theorem linePoint_zero_comp_zeroPoint (a : k) : linePoint a ≫ zeroPoint k = linePoint (0 : k) := by
  refine ((algSpec (CommRingCat.of k)).map_comp _ _).symm.trans
    (congrArg (algSpec (CommRingCat.of k)).map (congrArg Quiver.Hom.op ?_))
  refine CommAlgCat.hom_ext (Polynomial.algHom_ext ?_)
  simp

/-- The two families differ. -/
theorem movingPoint_ne_zeroPoint : movingPoint k ≠ zeroPoint k := fun h => by
  have e : (linePoint (1 : k) : testScheme (CommAlgCat.of k k) ⟶ line k) = linePoint 0 :=
    (Category.comp_id _).symm.trans
      ((congrArg (linePoint (1 : k) ≫ ·) h).trans (linePoint_zero_comp_zeroPoint 1))
  exact one_ne_zero (linePoint_left_injective (congrArg (fun f => f.left) e))

/-- Two maps of affine schemes that agree after a point agree on its residue field. -/
theorem residue_eq {A B : CommRingCat.{u}} {K : Scheme.{u}} (s : K ⟶ Spec B) (f g : Spec B ⟶ Spec A)
    (h : s ≫ f = s ≫ g) (p : K) :
    (Spec B).fromSpecResidueField (s p) ≫ f = (Spec B).fromSpecResidueField (s p) ≫ g := by
  obtain ⟨α, hα⟩ := Spec.map_surjective ((Spec B).fromSpecResidueField (s p) ≫ f)
  obtain ⟨β, hβ⟩ := Spec.map_surjective ((Spec B).fromSpecResidueField (s p) ≫ g)
  have e := congrArg (K.fromSpecResidueField p ≫ ·) h
  simp only [← Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField] at e
  simp only [Category.assoc] at e
  rw [← hα, ← hβ, ← Spec.map_comp, ← Spec.map_comp] at e
  rw [← hα, ← hβ, CommRingCat.hom_ext (RingHom.ext fun a => (s.residueFieldMap p).hom.injective
    (congrArg (fun φ => φ.hom a) (Spec.map_injective e)) : α.hom = β.hom)]

/-- A moving point that runs through `0` may not be in another cluster than the point `0`. -/
theorem apart_refuses_crossing :
    ¬ IsClusterDisjoint (line k) apart.{u}
      (fun i => (![zeroPoint k, movingPoint k] :
        Fin 2 → (testScheme (CommAlgCat.of k (Polynomial k)) ⟶ line k)) i) := by
  intro h
  refine h (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one
    ((linePoint (0 : k)).left (nonempty_point (k := k)).some) PUnit.unit ?_
  refine (residue_eq (linePoint (0 : k)).left (movingPoint k).left (zeroPoint k).left ?_ _).trans
    (congrArg (_ ≫ ·) (Category.id_comp _).symm)
  refine (Category.comp_id _).trans ?_
  exact (congrArg (fun f => f.left) (linePoint_zero_comp_zeroPoint (0 : k))).symm

/-- The graph of a point in `X × S`. -/
def graph {R : CommAlgCat.{u} k} (p : testScheme R ⟶ X) :
    (testScheme R).left ⟶ pullback X.hom (testScheme R).hom :=
  pullback.lift p.left (𝟙 _) ((Over.w p).trans (Category.id_comp _).symm)

lemma graph_fst {R : CommAlgCat.{u} k} (p : testScheme R ⟶ X) :
    graph X p ≫ pullback.fst X.hom (testScheme R).hom = p.left :=
  pullback.lift_fst _ _ _

lemma graph_snd {R : CommAlgCat.{u} k} (p : testScheme R ⟶ X) :
    graph X p ≫ pullback.snd X.hom (testScheme R).hom = 𝟙 _ :=
  pullback.lift_snd _ _ _

/-- The condition is that in `X × S` the graphs of two points of different clusters have no
common point. -/
theorem isClusterDisjoint_iff_graphs (c : FactorisationColour.{w}) {R : CommAlgCat.{u} k}
    (x : c.Label → (testScheme R ⟶ X)) :
    IsClusterDisjoint X c x ↔
      ∀ i j, ¬ c.cluster i j → Disjoint (Set.range (graph X (x i))) (Set.range (graph X (x j))) := by
  refine forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ => ⟨fun h => ?_,
    fun h t _ e => ?_⟩
  · rw [Set.disjoint_left]
    rintro z ⟨t, rfl⟩ ⟨t', ht'⟩
    obtain rfl : t' = t := by
      have := congrArg (fun z => pullback.snd X.hom (testScheme R).hom z) ht'
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, graph_snd, graph_snd] at this
      exact this
    refine h t' PUnit.unit ?_
    rw [Category.id_comp]
    have key : (testScheme R).left.fromSpecResidueField t' ≫ graph X (x j) =
        (testScheme R).left.fromSpecResidueField t' ≫ graph X (x i) :=
      fromSpecResidueField_comp_eq_of_sections (π := pullback.snd X.hom (testScheme R).hom)
        (graph_snd X _) (graph_snd X _) ht'
    have := congrArg (· ≫ pullback.fst X.hom (testScheme R).hom) key
    simp only [Category.assoc, graph_fst] at this
    exact this
  · rw [Category.id_comp] at e
    have key : (testScheme R).left.fromSpecResidueField t ≫ graph X (x j) =
        (testScheme R).left.fromSpecResidueField t ≫ graph X (x i) := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, graph_fst, graph_fst]; exact e
      · rw [Category.assoc, Category.assoc, graph_snd, graph_snd]
    have hz : graph X (x j) t = graph X (x i) t := by
      have hp : ∀ p, (testScheme R).left.fromSpecResidueField t p = t := fun p => by simp
      obtain ⟨p⟩ : Nonempty (Spec ((testScheme R).left.residueField t)) := inferInstance
      have := congrArg (fun φ => φ p) key
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hp p] at this
      exact this
    exact Set.disjoint_left.1 h ⟨t, rfl⟩ ⟨t, hz⟩

/-- For the colour of a surjection of the labels the tuples allowed are those of the source's open
locus: points with different images have graphs with no common point. -/
theorem isClusterDisjoint_ker_iff {n m : ℕ} (φ : Fin (n + 1) → Fin m) (s : Bool)
    {R : CommAlgCat.{u} k} (x : Fin (n + 1) → (testScheme R ⟶ X)) :
    IsClusterDisjoint X (⟨n, Setoid.ker φ, s⟩ : FactorisationColour.{w}) x ↔
      ∀ i j, φ i ≠ φ j → Disjoint (Set.range (graph X (x i))) (Set.range (graph X (x j))) :=
  isClusterDisjoint_iff_graphs X (⟨n, Setoid.ker φ, s⟩ : FactorisationColour.{w}) x

end

end LanglandsStatement.ClusterTupleSanity
