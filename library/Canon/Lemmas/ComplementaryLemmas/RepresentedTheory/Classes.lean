import Canon.Lemmas.ComplementaryLemmas.RepresentedTheory.Natural

/-!
# Classes of maps to a space

Let `K` be a space with a point, and suppose that a cohomology theory `E` has a class of degree `n`
for every map from a pair to `K`, compatible with composition. If these classes identify `Eⁿ(X)`
with the homotopy classes of maps `X → K` for CW complexes `X`, then natural maps `Eⁿ → Fⁿ` are the
same as such classes in the theory `F`.

## Main definition

* `ComplementaryLemmas.MapsOfTheories.Classes E n K a`: classes in `E` of the maps to the space `K` with
  the point `a`.

## Main results

* `ComplementaryLemmas.MapsOfTheories.Classes.toDouble_cls`: the class of a map of a pair, as a class on
  the double.
* `ComplementaryLemmas.MapsOfTheories.Classes.exists_natural`: the natural maps that classes in `F` give.
-/

universe v u

open CategoryTheory Opposite TopPair GeneralizedCohomologyTheory unitInterval

namespace ComplementaryLemmas.MapsOfTheories

/-- The CW approximation of a space: the realisation of its singular simplicial set. -/
noncomputable def approx (X : TopCat.{u}) : SSet.toTop.obj (TopCat.toSSet.obj X) ⟶ X :=
  sSetTopAdj.counit.app X

/-- The approximation is natural. -/
theorem approx_naturality {X Y : TopCat.{u}} (g : X ⟶ Y) :
    SSet.toTop.map (TopCat.toSSet.map g) ≫ approx Y = approx X ≫ g :=
  sSetTopAdj.counit.naturality g

/-- A space has the same classes as its CW approximation. -/
theorem bijective_approx (E : CohomologyTheory.{u}) (n : ℤ) (X : TopCat.{u}) :
    Function.Bijective (pull E n (approx X)) := by
  have : IsIso ((E.A n).map (incl.map (approx X)).op) :=
    E.weakEquiv n _ (FoundationalLemmas.OmegaExamples.isWeakHomotopyEquiv_counit X)
  exact ConcreteCategory.bijective_of_isIso ((E.A n).map (incl.map (approx X)).op)

/-- Natural maps commute with all suspensions if they do on CW complexes. -/
theorem Natural.app_sus_of_cw {E F : CohomologyTheory.{u}} {n : ℤ} {s : Natural E F n}
    {s' : Natural E F (n + 1)} (h : ∀ X : TopCat.{u}, Topology.HasCWHomotopyType X → ∀ x,
      s'.app (cylinder X) (sus E n X x) = sus F n X (s.app (incl.obj X) x)) (X : TopCat.{u}) (x) :
    s'.app (cylinder X) (sus E n X x) = sus F n X (s.app (incl.obj X) x) := by
  obtain ⟨w, hw⟩ := (bijective_sus F n X).2 (s'.app (cylinder X) (sus E n X x))
  rw [← hw]
  refine congrArg _ ((bijective_approx F n X).1 ((bijective_sus F n _).1 ?_))
  rw [← map_sus, hw, ← s'.app_map, map_sus, ← s.app_pull]
  exact h _ (hasCWHomotopyType_toTop _) _

/-- The maps from a pair to a space `K` that send the subspace to the point `a`. -/
abbrev RelMap (K : Type v) [TopologicalSpace K] (a : K) (P : TopPair.{u}) : Type max u v :=
  {f : C(P.fst, K) // ∀ y, f (P.map y) = a}

/-- Classes of degree `n` for the maps from pairs to a space `K` with a point `a`. -/
structure Classes (E : CohomologyTheory.{u}) (n : ℤ) (K : Type v) [TopologicalSpace K] (a : K) where
  /-- The class of a map. -/
  cls {P : TopPair.{u}} : RelMap K a P → (E.A n).obj (op P)
  /-- The class of a composite is the pullback of the class. -/
  map_cls {P Q : TopPair.{u}} (g : P ⟶ Q) (f : RelMap K a Q) (f' : RelMap K a P) :
    (∀ x, f'.1 x = f.1 (Hom.fst g x)) → ((E.A n).map g.op).hom (cls f) = cls f'

namespace Classes

variable {E F : CohomologyTheory.{u}} {n : ℤ} {K : Type v} [TopologicalSpace K] {a : K}
  (c : Classes E n K a)

/-- Homotopic maps have the same class. -/
theorem cls_eq_of_homotopic {X : TopCat.{u}} {f g : RelMap K a (incl.obj X)}
    (h : f.1.Homotopic g.1) : c.cls f = c.cls g := by
  obtain ⟨H⟩ := h
  let k : RelMap K a (incl.obj (cylinder X).fst) :=
    ⟨⟨fun q => H (q.2, q.1), H.continuous.comp continuous_swap⟩, fun y => y.elim⟩
  refine (c.map_cls (incl.map (slice X false ≫ (cylinder X).map)) k f fun x =>
    (H.map_zero_left x).symm).symm.trans (.trans ?_ (c.map_cls (incl.map
      (slice X true ≫ (cylinder X).map)) k g fun x => (H.map_one_left x).symm))
  exact (pull_eq_of_homotopic E n (homotopic_slice X) (c.cls k)).symm

/-- The constant map at the point has the class zero. -/
theorem cls_eq_zero {X : TopCat.{u}} (f : RelMap K a (incl.obj X)) (hf : ∀ x, f.1 x = a) :
    c.cls f = 0 := by
  let P : TopPair.{u} := TopPair.of (𝟙 X) .id
  have h := (E.exact_left n P _).2 ⟨c.cls ⟨f.1, hf⟩, rfl⟩
  rw [c.map_cls (j P) _ f fun _ => rfl] at h
  exact (SphereClass.pull_id E n _).symm.trans h

/-- A map of a pair extends to the double, by the point on the second copy. -/
noncomputable def extend {P : TopPair.{u}} (p : RelMap K a P) : RelMap K a (incl.obj (double P)) :=
  open Classical in
  ⟨⟨fun q => if q.1.2 = 1 then a else p.1 q.1.1, continuous_iff_continuousAt.2 fun q => by
    have h : Continuous fun q : double P => q.1.2 := by fun_prop
    by_cases hq : q.1.2 = 1
    · refine (continuousAt_const (y := a)).congr ?_
      filter_upwards [(isOpen_lt continuous_const h).mem_nhds
        (zero_lt_one.trans_eq hq.symm : (0 : I) < q.1.2)] with q' hq'
      obtain h' | h' | ⟨y, hy⟩ := q'.2
      · exact absurd h' (ne_of_gt hq')
      · exact (if_pos h').symm
      · rw [← hy, p.2 y, ite_self]
    · refine (show Continuous fun q : double P => p.1 q.1.1 by fun_prop).continuousAt.congr ?_
      filter_upwards [(isClosed_eq h continuous_const).isOpen_compl.mem_nhds hq] with q' hq'
      exact (if_neg hq').symm⟩, fun y => y.elim⟩

/-- The class of a map of a pair, as a class on the double, is the class of the extension. -/
theorem toDouble_cls {P : TopPair.{u}} (p : RelMap K a P) :
    toDouble E n P (c.cls p) = c.cls (extend p) := by
  let p' : RelMap K a (ofSubset (upper P)) := ⟨(extend p).1, fun q => by
    obtain h' | h' | ⟨y, hy⟩ := q.1.2
    · exact absurd h' (ne_of_gt (half_pos.trans_le q.2))
    · exact if_pos h'
    · exact ite_eq_left_iff.2 fun _ => (congrArg p.1 hy.symm).trans (p.2 y)⟩
  obtain ⟨z, hz, hz'⟩ := exists_toDouble_eq E n P (c.cls p)
  have h : z = c.cls p' := (bijective_exc E n P).1 (hz.trans ((c.map_cls (toPair P) p
    ⟨p'.1.comp (Hom.fst (exc P)).hom, fun y => p'.2 (Hom.snd (exc P) y)⟩ fun q =>
      if_neg q.2).trans (c.map_cls (exc P) p' _ fun _ => rfl).symm))
  exact hz'.trans ((congrArg _ h).trans (c.map_cls _ p' (extend p) fun _ => rfl))

/-- If the classes `c` of degree `n` identify the groups `Eⁿ(X)` of CW complexes `X` with the
homotopy classes of maps `X → K`, then all classes `c'` are the images of `c` under natural maps. -/
theorem exists_natural (c' : Classes F n K a)
    (hs : ∀ X : TopCat.{u}, Topology.HasCWHomotopyType X → ∀ x : (E.A n).obj (op (incl.obj X)),
      ∃ f, c.cls f = x)
    (hh : ∀ X : TopCat.{u}, Topology.HasCWHomotopyType X → ∀ f g : RelMap K a (incl.obj X),
      c.cls f = c.cls g → f.1.Homotopic g.1) :
    ∃ s : Natural E F n, ∀ {P : TopPair.{u}} (p : RelMap K a P),
      s.app P (c.cls p) = c'.cls p := by
  let r {X Y : TopCat.{u}} (g : X ⟶ Y) (p : RelMap K a (incl.obj Y)) : RelMap K a (incl.obj X) :=
    ⟨p.1.comp g.hom, fun y => y.elim⟩
  have hr {G : CohomologyTheory.{u}} (c : Classes G n K a) {X Y : TopCat.{u}} (g : X ⟶ Y) (p) :
      pull G n g (c.cls p) = c.cls (r g p) := c.map_cls (incl.map g) p (r g p) fun _ => rfl
  choose f hf using fun X x => hs _ (hasCWHomotopyType_toTop _) (pull E n (approx X) x)
  choose t ht using fun X x => (bijective_approx F n X).2 (c'.cls (f X x))
  have key (X : TopCat.{u}) (x) (p) (h : c.cls p = pull E n (approx X) x) :
      pull F n (approx X) (t X x) = c'.cls p :=
    (ht X x).trans (c'.cls_eq_of_homotopic
      (hh _ (hasCWHomotopyType_toTop _) _ _ ((hf X x).trans h.symm)))
  have hn {X Y : TopCat.{u}} (g : X ⟶ Y) (x) : t X (pull E n g x) = pull F n g (t Y x) := by
    refine (bijective_approx F n X).1 ((key X _
      (r (SSet.toTop.map (TopCat.toSSet.map g)) (f Y x)) ?_).trans ?_)
    · rw [← hr c, hf, pull_pull, pull_pull, approx_naturality]
    · rw [← hr c', ← ht, pull_pull, pull_pull, approx_naturality]
  have h₀ (X) : t X 0 = 0 := by
    refine (bijective_approx F n X).1 ((key X 0 ⟨.const _ a, fun y => y.elim⟩ ?_).trans ?_)
    · rw [cls_eq_zero _ _ fun _ => rfl, map_zero]
    · rw [cls_eq_zero _ _ fun _ => rfl, map_zero]
  obtain ⟨s, hs'⟩ := Natural.exists_extension t hn h₀
  refine ⟨s, fun {P} p => toDouble_injective F n P ?_⟩
  rw [← Natural.app_toDouble, toDouble_cls, toDouble_cls, hs']
  exact (bijective_approx F n _).1 ((key _ _ _ (hr c _ _).symm).trans (hr c' _ _).symm)

end Classes

end ComplementaryLemmas.MapsOfTheories
