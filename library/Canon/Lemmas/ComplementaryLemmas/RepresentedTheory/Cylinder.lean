import Canon.Lemmas.ComplementaryLemmas.RepresentedTheory.MapsOfTheories

/-!
# Suspension in a cohomology theory

The connecting homomorphism of the cylinder `(X × I, X × {0, 1})` gives an isomorphism of `Eⁿ(X)`
and the group of this pair in degree `n + 1`, the suspension.

## Main definitions

* `ComplementaryLemmas.MapsOfTheories.cylinder X`: the cylinder with its two ends.
* `ComplementaryLemmas.MapsOfTheories.sus`: suspension.

## Main results

* `ComplementaryLemmas.MapsOfTheories.existsUnique_parts`: the classes of a disjoint union of two spaces.
* `ComplementaryLemmas.MapsOfTheories.bijective_sus`, `ComplementaryLemmas.MapsOfTheories.map_sus`: suspension is
  bijective and natural.
-/

universe u

open CategoryTheory Opposite TopPair GeneralizedCohomologyTheory unitInterval

namespace ComplementaryLemmas.MapsOfTheories

variable (E : CohomologyTheory.{u}) (n : ℤ)

/-- If a space consists of two disjoint open parts, its classes are the pairs of classes of the
parts. -/
theorem existsUnique_parts {X Y Z : TopCat.{u}} {i : X ⟶ Z} {i' : Y ⟶ Z}
    (h : Topology.IsOpenEmbedding i) (h' : Topology.IsOpenEmbedding i')
    (hc : IsCompl (Set.range i) (Set.range i')) (a : (incl.op ⋙ E.A n).obj (op X))
    (a' : (incl.op ⋙ E.A n).obj (op Y)) : ∃! c, pull E n i c = a ∧ pull E n i' c = a' := by
  let S : ULift.{u} Bool → TopCat.{u} := fun b => bif b.down then Y else X
  let k : ∀ b, S b ⟶ Z := fun
    | ⟨false⟩ => i
    | ⟨true⟩ => i'
  let g : TopCat.of (Σ b, S b) ⟶ Z :=
    TopCat.ofHom ⟨fun q => k q.1 q.2, continuous_sigma fun b => (k b).hom.continuous⟩
  have hg : IsIso g := by
    refine TopCat.isIso_of_bijective_of_isOpenMap g ⟨?_, fun z => ?_⟩ (isOpenMap_sigma.2 ?_)
    · rintro ⟨⟨_ | _⟩, x⟩ ⟨⟨_ | _⟩, y⟩ e
      · exact congrArg _ (h.injective e)
      · exact (Set.disjoint_left.1 hc.disjoint ⟨x, rfl⟩ ⟨y, e.symm⟩).elim
      · exact (Set.disjoint_left.1 hc.disjoint ⟨y, rfl⟩ ⟨x, e⟩).elim
      · exact congrArg _ (h'.injective e)
    · obtain ⟨x, hx⟩ | ⟨y, hy⟩ := hc.sup_eq_top.ge (Set.mem_univ z)
      · exact ⟨⟨⟨false⟩, x⟩, hx⟩
      · exact ⟨⟨⟨true⟩, y⟩, hy⟩
    · rintro ⟨_ | _⟩
      · exact h.isOpenMap
      · exact h'.isOpenMap
  have hb := (E.additive n _ S).comp
    (ConcreteCategory.bijective_of_isIso ((incl.op ⋙ E.A n).map g.op))
  have hk (c) (b) : pull E n (TopCat.sigmaι.{u, u} S b) (pull E n g c) = pull E n (k b) c :=
    pull_pull E n (TopCat.sigmaι.{u, u} S b) g c
  obtain ⟨c, hc⟩ := hb.2 fun
    | ⟨false⟩ => a
    | ⟨true⟩ => a'
  refine ⟨c, ⟨(hk c ⟨false⟩).symm.trans (congrFun hc _),
    (hk c ⟨true⟩).symm.trans (congrFun hc _)⟩, fun d hd => hb.1 ((funext ?_).trans hc.symm)⟩
  rintro ⟨_ | _⟩
  · exact (hk d _).trans hd.1
  · exact (hk d _).trans hd.2

/-! ### Cylinders -/

/-- The ends of the interval. -/
def ends (b : Bool) : I := if b then 1 else 0

/-- The ends are two points. -/
theorem isEmbedding_ends : Topology.IsEmbedding ends :=
  (continuous_of_discreteTopology.isClosedEmbedding fun a b h => by
    cases a <;> cases b <;> simp_all [ends]).isEmbedding

/-- The cylinder with its two ends. -/
abbrev cylinder (X : TopCat.{u}) : TopPair.{u} :=
  TopPair.of (A := TopCat.of (X × Bool)) (X := TopCat.of (X × I))
    (TopCat.ofHom ⟨fun q => (q.1, ends q.2), by
      have := isEmbedding_ends.continuous
      fun_prop⟩) (.prodMap .id isEmbedding_ends)

variable (X : TopCat.{u})

/-- The inclusion of an end. -/
def slice (b : Bool) : X ⟶ (cylinder X).snd := TopCat.ofHom ⟨fun x => (x, b), by fun_prop⟩

/-- The projection of the cylinder. -/
def proj : (cylinder X).fst ⟶ X := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

/-- The two ends are homotopic. -/
theorem homotopic_slice : (slice X true ≫ (cylinder X).map).hom.Homotopic
    (slice X false ≫ (cylinder X).map).hom :=
  ⟨⟨⟨fun q => (q.2, σ q.1), by fun_prop⟩, fun _ => Prod.ext rfl symm_zero,
    fun _ => Prod.ext rfl symm_one⟩⟩

theorem range_slice (b : Bool) : Set.range (slice X b) = {q | q.2 = b} :=
  Set.ext fun q => ⟨fun ⟨_, h⟩ => h ▸ rfl, fun h => ⟨q.1, Prod.ext rfl h.symm⟩⟩

theorem isOpenEmbedding_slice (b : Bool) : Topology.IsOpenEmbedding (slice X b) :=
  ⟨Function.LeftInverse.isEmbedding (f := Prod.fst) (fun _ => rfl) continuous_fst
    (slice X b).hom.continuous, range_slice X b ▸ (isOpen_discrete {b}).preimage continuous_snd⟩

/-- A class on the two ends is a pair of classes. -/
theorem existsUnique_ends (a b : (incl.op ⋙ E.A n).obj (op X)) :
    ∃! c, pull E n (slice X false) c = a ∧ pull E n (slice X true) c = b := by
  refine existsUnique_parts E n (isOpenEmbedding_slice X _) (isOpenEmbedding_slice X _) ?_ a b
  rw [range_slice, range_slice]
  exact ⟨Set.disjoint_left.2 fun q h h' => Bool.false_ne_true (Eq.trans (Eq.symm h) h'),
    codisjoint_iff.2 (Set.eq_univ_of_forall fun q => (Bool.eq_false_or_eq_true q.2).symm)⟩

/-- The connecting homomorphism of a pair. -/
abbrev bd (P : TopPair.{u}) : (incl.op ⋙ E.A n).obj (op P.snd) →+ (E.A (n + 1)).obj (op P) :=
  ((E.δ n).app (op P)).hom

/-- The connecting homomorphism is natural. -/
theorem map_bd {P Q : TopPair.{u}} (q : P ⟶ Q) (y : (incl.op ⋙ E.A n).obj (op Q.snd)) :
    ((E.A (n + 1)).map q.op).hom (bd E n Q y) = bd E n P (pull E n (Hom.snd q) y) :=
  (congrArg (fun r => r.hom y) ((E.δ n).naturality q.op)).symm

variable {X}

/-- A class on the ends extends to the cylinder if both ends have the same class. -/
theorem bd_eq_zero_iff (c : (incl.op ⋙ E.A n).obj (op (cylinder X).snd)) :
    bd E n (cylinder X) c = 0 ↔ pull E n (slice X true) c = pull E n (slice X false) c := by
  refine (E.exact_mid n (cylinder X) c).trans ⟨?_, fun h => ?_⟩
  · rintro ⟨z, rfl⟩
    exact (pull_pull E n (slice X true) (cylinder X).map z).trans ((pull_eq_of_homotopic E n
      (homotopic_slice X) z).trans (pull_pull E n (slice X false) (cylinder X).map z).symm)
  · have key (b : Bool) : pull E n (slice X b) (pull E n ((cylinder X).map ≫ proj X)
        (pull E n (slice X false) c)) = pull E n (slice X false) c :=
      (pull_pull E n (slice X b) _ _).trans (SphereClass.pull_id E n _)
    refine ⟨pull E n (proj X) (pull E n (slice X false) c), (pull_pull E n _ _ _).trans ?_⟩
    exact (existsUnique_ends E n X _ _).unique ⟨key false, key true⟩ ⟨rfl, h⟩

/-- Every class of the cylinder relative to its ends is a boundary. -/
theorem exists_bd_eq (v : (E.A (n + 1)).obj (op (cylinder X))) :
    ∃ c, bd E n (cylinder X) c = v := by
  refine (E.exact_right n (cylinder X) v).1 (SphereClass.eq_zero_of_pull_eq_zero E (n + 1)
    (p := proj X) (s := slice X false ≫ (cylinder X).map) (t := slice X false ≫ (cylinder X).map)
    ⟨⟨⟨fun q => (q.2.1, q.1 * q.2.2), by fun_prop⟩, fun q => Prod.ext rfl (zero_mul _),
      fun q => Prod.ext rfl (one_mul _)⟩⟩ rfl _ ?_)
  refine (pull_pull E (n + 1) _ _ _).symm.trans ((congrArg _
    ((E.exact_left (n + 1) (cylinder X) _).2 ⟨v, rfl⟩)).trans (map_zero _))

variable (X)

/-- The suspension of a class: the boundary of the class that vanishes on the lower end. -/
noncomputable def sus (x : (incl.op ⋙ E.A n).obj (op X)) : (E.A (n + 1)).obj (op (cylinder X)) :=
  bd E n (cylinder X) (existsUnique_ends E n X 0 x).choose

/-- The boundary of a class on the ends is the suspension of the difference. -/
theorem bd_eq_sus (c : (incl.op ⋙ E.A n).obj (op (cylinder X).snd)) :
    bd E n (cylinder X) c =
      sus E n X (pull E n (slice X true) c - pull E n (slice X false) c) := by
  have h := (existsUnique_ends E n X 0
    (pull E n (slice X true) c - pull E n (slice X false) c)).choose_spec.1
  rw [sus, ← sub_eq_zero, ← map_sub, bd_eq_zero_iff, map_sub, map_sub, h.1, h.2, sub_sub_cancel,
    sub_zero]

/-- The suspension of zero. -/
theorem sus_zero : sus E n X 0 = 0 := by
  simpa using (bd_eq_sus E n X 0).symm

/-- Suspension is bijective. -/
theorem bijective_sus : Function.Bijective (sus E n X) := by
  refine ⟨fun x y h => ?_, fun v => ?_⟩
  · have hx := (existsUnique_ends E n X 0 x).choose_spec.1
    have hy := (existsUnique_ends E n X 0 y).choose_spec.1
    rw [sus, sus, ← sub_eq_zero, ← map_sub, bd_eq_zero_iff, map_sub, map_sub, hx.1, hx.2, hy.1,
      hy.2, sub_zero] at h
    exact sub_eq_zero.1 h
  · obtain ⟨c, rfl⟩ := exists_bd_eq E n v
    exact ⟨_, (bd_eq_sus E n X c).symm⟩

/-- The map of cylinders that is induced by a map of spaces. -/
def cylinderMap {X Y : TopCat.{u}} (f : X ⟶ Y) : cylinder X ⟶ cylinder Y :=
  TopPair.ofHom (TopCat.ofHom ⟨fun q => (f q.1, q.2), by fun_prop⟩)
    (TopCat.ofHom ⟨fun q => (f q.1, q.2), by fun_prop⟩)

/-- Suspension is natural. -/
theorem map_sus (E : CohomologyTheory.{u}) (n : ℤ) {X Y : TopCat.{u}} (f : X ⟶ Y)
    (y : (incl.op ⋙ E.A n).obj (op Y)) :
    ((E.A (n + 1)).map (cylinderMap f).op).hom (sus E n Y y) = sus E n X (pull E n f y) := by
  have h := (existsUnique_ends E n Y 0 y).choose_spec.1
  have e (b : Bool) (c) : pull E n (slice X b) (pull E n (Hom.snd (cylinderMap f)) c) =
      pull E n f (pull E n (slice Y b) c) :=
    (pull_pull E n _ _ _).trans (pull_pull E n f (slice Y b) c).symm
  rw [sus, map_bd, bd_eq_sus, e, e, h.1, h.2, map_zero, sub_zero]

end ComplementaryLemmas.MapsOfTheories
