import Canon.Lemmas.ComplementaryLemmas.RepresentedTheory.Double
import Canon.Lemmas.ComplementaryLemmas.RepresentedTheory.Gap

/-!
# Natural maps between the groups of two cohomology theories

Natural maps `Eⁿ → Fⁿ` in the degrees from some degree on that commute with suspension come from a
map of cohomology theories: they commute with all connecting homomorphisms, they are additive, and
they extend to all degrees.

## Main definition

* `ComplementaryLemmas.MapsOfTheories.Natural E F n`: natural maps in degree `n`, perhaps not additive.

## Main results

* `ComplementaryLemmas.MapsOfTheories.Natural.app_bd`: the connecting homomorphisms.
* `ComplementaryLemmas.MapsOfTheories.Natural.exists_extension`: natural maps on spaces extend to pairs.
* `ComplementaryLemmas.MapsOfTheories.Natural.app_add`: additivity.
* `ComplementaryLemmas.MapsOfTheories.Natural.exists_maps`: the map of theories.
-/

universe u

open CategoryTheory Opposite TopPair GeneralizedCohomologyTheory unitInterval

namespace ComplementaryLemmas.MapsOfTheories

/-- Maps `Eⁿ(P) → Fⁿ(P)` for all pairs `P`, natural in `P`. They need not be additive. -/
structure Natural (E F : CohomologyTheory.{u}) (n : ℤ) where
  /-- The map of a pair. -/
  app (P : TopPair.{u}) : (E.A n).obj (op P) → (F.A n).obj (op P)
  /-- Naturality. -/
  app_map {P Q : TopPair.{u}} (q : P ⟶ Q) (x : (E.A n).obj (op Q)) :
    app P (((E.A n).map q.op).hom x) = ((F.A n).map q.op).hom (app Q x)
  /-- Zero goes to zero. -/
  app_zero (P : TopPair.{u}) : app P 0 = 0

namespace Natural

variable {E F : CohomologyTheory.{u}} {n : ℤ}

/-- Naturality on spaces. -/
theorem app_pull (s : Natural E F n) {X Y : TopCat.{u}} (f : X ⟶ Y)
    (x : (incl.op ⋙ E.A n).obj (op Y)) :
    s.app (incl.obj X) (pull E n f x) = pull F n f (s.app (incl.obj Y) x) :=
  s.app_map (incl.map f) x

/-- Natural maps that commute with suspension commute with all connecting homomorphisms. -/
theorem app_bd (s : Natural E F n) (s' : Natural E F (n + 1))
    (h : ∀ X x, s'.app (cylinder X) (sus E n X x) = sus F n X (s.app (incl.obj X) x))
    (P : TopPair.{u}) (y : (incl.op ⋙ E.A n).obj (op P.snd)) :
    s'.app P (bd E n P y) = bd F n P (s.app (incl.obj P.snd) y) := by
  have hr : Continuous fun q : (ofSubset (gap P)).snd => q.1.1.1.2 := by fun_prop
  let i : (lowerPair P).snd ⟶ (ofSubset (gap P)).snd :=
    TopCat.ofHom ⟨fun q => ⟨q.1, .inr q.2⟩, by fun_prop⟩
  let i' : TopCat.of {q : (lowerPair P).fst // q.1.1.2 ≤ quarter} ⟶ (ofSubset (gap P)).snd :=
    TopCat.ofHom ⟨fun q => ⟨q.1, .inl q.2⟩, by fun_prop⟩
  have hi : Set.range i = {q | quarter < q.1.1.1.2} := Set.ext fun q =>
    ⟨fun ⟨p, hp⟩ => hp ▸ quarter_lt_half.trans_le p.2, fun h =>
      ⟨⟨q.1, q.2.resolve_left (not_le.2 h)⟩, rfl⟩⟩
  have hi' : Set.range i' = {q | q.1.1.1.2 < half} := Set.ext fun q =>
    ⟨fun ⟨p, hp⟩ => hp ▸ p.2.trans_lt quarter_lt_half, fun h =>
      ⟨⟨q.1, q.2.resolve_right (not_le.2 h)⟩, rfl⟩⟩
  obtain ⟨c, ⟨hc, hc'⟩, -⟩ := existsUnique_parts E n (i := i) (i' := i')
    ⟨.inclusion fun _ => .inr, hi ▸ isOpen_lt continuous_const hr⟩
    ⟨.inclusion fun _ => .inl, hi' ▸ isOpen_lt hr continuous_const⟩
    (hi ▸ hi' ▸ ⟨Set.disjoint_left.2 fun q h h' => q.2.elim (not_le.2 h) (not_le.2 h'),
      codisjoint_iff.2 (Set.eq_univ_of_forall fun q => q.2.elim
        (fun h => .inr (h.trans_lt quarter_lt_half)) fun h => .inl (quarter_lt_half.trans_le h))⟩)
    (pull E n (Hom.snd (toPair P)) y) 0
  have key : s'.app (ofSubset (gap P)) (bd E n _ c) =
      bd F n _ (s.app (incl.obj (ofSubset (gap P)).snd) c) := by
    have e (b : Bool) (y) : (Hom.snd (toGap P) (slice P.snd b y)).1.1.1 =
        (P.map y, if b then half else quarter) := by
      refine Eq.trans (congrArg (fun q => q.1.1) (Hom.w_apply (toGap P) (y, b))) ?_
      exact Prod.ext rfl (ramp_ends b)
    have h₀ : pull E n (slice P.snd false) (pull E n (Hom.snd (toGap P)) c) = 0 := by
      let k : P.snd ⟶ TopCat.of {q : (lowerPair P).fst // q.1.1.2 ≤ quarter} :=
        TopCat.ofHom ⟨fun y => ⟨(Hom.snd (toGap P) (slice P.snd false y)).1,
          (congrArg Prod.snd (e false y)).le⟩, by fun_prop⟩
      rw [pull_pull, show slice P.snd false ≫ Hom.snd (toGap P) = k ≫ i' from rfl, ← pull_pull,
        hc', map_zero]
    have h₁ : pull E n (slice P.snd true) (pull E n (Hom.snd (toGap P)) c) = y := by
      rw [pull_pull, show slice P.snd true ≫ Hom.snd (toGap P) = middle P ≫ i from ?_, ← pull_pull,
        hc, pull_pull, show middle P ≫ Hom.snd (toPair P) = 𝟙 P.snd from ?_]
      · exact SphereClass.pull_id E n y
      · ext y
        exact P.isEmbedding_map.injective (mem_range P (middle P y)).choose_spec
      · ext y
        exact Subtype.ext (Subtype.ext (Subtype.ext (e true y)))
    refine injective_toGap P F (n + 1) ?_
    rw [← s'.app_map, map_bd, map_bd, ← s.app_pull, bd_eq_sus, bd_eq_sus, h, ← s.app_pull,
      ← s.app_pull, h₀, h₁, s.app_zero, sub_zero, sub_zero]
  refine injective_toPair P F (n + 1) ?_
  let l : lowerPair P ⟶ ofSubset (gap P) := TopPair.ofHom (𝟙 _) i
  have hl := congrArg ((F.A (n + 1)).map l.op).hom key
  rw [← s'.app_map, map_bd, map_bd, ← s.app_pull] at hl ⊢
  exact hc ▸ hl

/-- Natural maps are compatible with the passage from a pair to its double. -/
theorem app_toDouble (s : Natural E F n) (P : TopPair.{u}) (v : (E.A n).obj (op P)) :
    s.app (incl.obj (double P)) (toDouble E n P v) = toDouble F n P (s.app P v) := by
  obtain ⟨z, hz, hz'⟩ := exists_toDouble_eq E n P v
  obtain ⟨w, hw, hw'⟩ := exists_toDouble_eq F n P (s.app P v)
  rw [hz', hw']
  refine (s.app_map (j (ofSubset (upper P))) z).trans (congrArg _ ((bijective_exc F n P).1 ?_))
  rw [← s.app_map, hz, hw, s.app_map]

/-- Natural maps on spaces that send zero to zero extend to pairs. -/
theorem exists_extension (t : ∀ X : TopCat.{u}, (incl.op ⋙ E.A n).obj (op X) →
      (incl.op ⋙ F.A n).obj (op X))
    (ht : ∀ {X Y : TopCat.{u}} (f : X ⟶ Y) x, t X (pull E n f x) = pull F n f (t Y x))
    (h₀ : ∀ X, t X 0 = 0) : ∃ s : Natural E F n, ∀ X x, s.app (incl.obj X) x = t X x := by
  have h (P : TopPair.{u}) (v : (E.A n).obj (op P)) :
      ∃ w, toDouble F n P w = t (double P) (toDouble E n P v) :=
    exists_toDouble F n P _ (by rw [← ht, pull_secondCopy_toDouble, h₀])
  choose s hs using h
  refine ⟨⟨s, fun {P Q} q x => toDouble_injective F n P ?_, fun P => toDouble_injective F n P ?_⟩,
    fun X x => ?_⟩
  · rw [hs, ← pull_doubleMap_toDouble, ht, ← hs, pull_doubleMap_toDouble]
  · rw [hs, map_zero, h₀, map_zero]
  · have e : j (incl.obj X) = 𝟙 _ := pairHom_ext rfl
    have he (G : CohomologyTheory.{u}) (x : (G.A n).obj (op (incl.obj X))) :
        ((G.A n).map (j (incl.obj X)).op).hom x = x := by
      rw [e]
      exact SphereClass.pull_id G n x
    have := (pull_firstCopy_toDouble F n (incl.obj X) (s _ x)).symm
    rw [he, hs, ← ht, pull_firstCopy_toDouble, he] at this
    exact this

/-- Natural maps in one degree induce natural maps in the next lower degree. -/
theorem exists_descent (s' : Natural E F (n + 1)) : ∃ s : Natural E F n,
    ∀ P y, s'.app P (bd E n P y) = bd F n P (s.app (incl.obj P.snd) y) := by
  choose t ht using fun X x => (bijective_sus F n X).2 (s'.app (cylinder X) (sus E n X x))
  obtain ⟨s, hs⟩ := exists_extension t (fun {X Y} f x => (bijective_sus F n X).1 (by
    rw [ht, ← map_sus, ← map_sus, ht, s'.app_map])) fun X => (bijective_sus F n X).1 (by
      rw [ht, sus_zero, sus_zero, s'.app_zero])
  exact ⟨s, s.app_bd s' fun X x => by rw [hs, ht]⟩

/-- Natural maps that commute with the connecting homomorphisms commute with suspension. -/
theorem app_sus {s : Natural E F n} {s' : Natural E F (n + 1)}
    (h : ∀ P y, s'.app P (bd E n P y) = bd F n P (s.app (incl.obj P.snd) y)) (X : TopCat.{u}) (x) :
    s'.app (cylinder X) (sus E n X x) = sus F n X (s.app (incl.obj X) x) := by
  have hc := (existsUnique_ends E n X 0 x).choose_spec.1
  rw [sus, h, bd_eq_sus, ← s.app_pull, ← s.app_pull, hc.1, hc.2, s.app_zero, sub_zero]

/-- Natural maps that commute with the connecting homomorphisms are additive. -/
theorem app_add {s : Natural E F n} {s' : Natural E F (n + 1)}
    (h : ∀ P y, s'.app P (bd E n P y) = bd F n P (s.app (incl.obj P.snd) y)) (P : TopPair.{u})
    (x y : (E.A n).obj (op P)) : s.app P (x + y) = s.app P x + s.app P y := by
  have key (X : TopCat.{u}) (x y : (incl.op ⋙ E.A n).obj (op X)) :
      s.app (incl.obj X) (x + y) = s.app (incl.obj X) x + s.app (incl.obj X) y := by
    obtain ⟨c, ⟨hc, hc'⟩, -⟩ := existsUnique_ends E n X x (x + y)
    obtain ⟨d, ⟨hd, hd'⟩, -⟩ := existsUnique_ends E n X 0 y
    have e := h (cylinder X) c
    rw [bd_eq_sus, hc, hc', add_sub_cancel_left, ← sub_zero y, ← hd, ← hd', ← bd_eq_sus, h,
      bd_eq_sus, bd_eq_sus] at e
    have := (bijective_sus F n X).1 e
    rw [← s.app_pull, ← s.app_pull, ← s.app_pull, ← s.app_pull, hc, hc', hd, hd', s.app_zero,
      sub_zero] at this
    rw [this, add_sub_cancel]
  refine toDouble_injective F n P ?_
  rw [map_add, ← app_toDouble, ← app_toDouble, ← app_toDouble, map_add]
  exact key _ _ _

/-- The natural maps of a map of theories. -/
def ofMaps (f : ∀ n, E.A n ⟶ F.A n) (n : ℤ) : Natural E F n :=
  ⟨fun P => ((f n).app (op P)).hom, MapsOfTheories.app_map f n, fun _ => map_zero _⟩

/-- The natural maps `s` from degree `N` on, with those that they induce in lower degrees. -/
noncomputable def descend (N : ℤ) (s : ∀ n, Natural E F n) (n : ℤ) : Natural E F n :=
  if N ≤ n then s n else (exists_descent (descend N s (n + 1))).choose
termination_by (N - n).toNat

/-- Natural maps in the degrees from `N` on that commute with the connecting homomorphisms extend to
all degrees. -/
theorem exists_maps (N : ℤ) (s : ∀ n, Natural E F n) (hs : ∀ n, N ≤ n → ∀ P y,
      (s (n + 1)).app P (bd E n P y) = bd F n P ((s n).app (incl.obj P.snd) y)) :
    ∃ f : ∀ n, E.A n ⟶ F.A n,
      (∀ n, E.δ n ≫ f (n + 1) = Functor.whiskerLeft (proj₂.op ⋙ incl.op) (f n) ≫ F.δ n) ∧
        ∀ n, N ≤ n → ∀ P x, ((f n).app (op P)).hom x = (s n).app P x := by
  have e (n) (h : N ≤ n) : descend N s n = s n := by rw [descend, if_pos h]
  have hd (n P y) : (descend N s (n + 1)).app P (bd E n P y) =
      bd F n P ((descend N s n).app (incl.obj P.snd) y) := by
    by_cases h : N ≤ n
    · rw [e n h, e (n + 1) (by omega), hs n h]
    · rw [descend.eq_def N s n, if_neg h]
      exact (exists_descent (descend N s (n + 1))).choose_spec P y
  refine ⟨fun n => { app P := AddCommGrpCat.ofHom (.mk' ((descend N s n).app P.unop)
    (app_add (hd n) P.unop)), naturality P Q q := ?_ }, fun n => ?_, fun n h P x => ?_⟩
  · ext x
    exact (descend N s n).app_map q.unop x
  · ext P x
    exact hd n P.unop x
  · exact congrArg (fun q => q.app P x) (e n h)

end ComplementaryLemmas.MapsOfTheories.Natural
