/-
Tests for dotted cobordisms, their identities and their composition.
-/
import Canon.BarNatan.DottedCobordism
import Canon.BarNatan.Cobordism.Sanity
import Canon.Lemmas.BarNatan.DottedComp
import Canon.Lemmas.BarNatan.DegreeEuler
import Canon.Lemmas.BarNatan.DottedKhovanov
import Canon.Lemmas.BarNatan.DottedMatrix

/-!
# Tests for dotted cobordisms

The disk and the singly-dotted disk bounded by a loop, dotted tubes, saddles and closed surfaces.
A dotted cobordism is a cobordism with a number of dots on each component: the dotted cobordisms
without boundary are the multisets of pairs of a genus and a number of dots, and those from the
empty smoothing to a loop are given by the genus and the number of dots of the component of the
loop and by such a multiset; the cobordisms are the dotted cobordisms without dots.  The dots
of a composite are the dots of its two factors: spheres, tori and tubes made of dotted pieces,
the compatibility with the replacement of every dot by a fixed number of handles, the unit laws
and the associativity.  Every dot has degree `-2`, and the degrees add up under composition.
Modulo the local relations the composition is the one induced by the composition of dotted
cobordisms: a disk atop a disk is the identity of the empty smoothing if exactly one of the two
has a dot, and zero otherwise.  In Khovanov's topological field theory over any commutative
ring the disk is `v₊` and the singly-dotted disk is `v₋`: disks capping the loops of a
smoothing, dotted on the loops of a set `S`, are the basis vector of the state `S`.

The surfaces are abstract: an annulus may pass by a curtain that stands between its boundary
circles.  Modulo the local relations it is a combination of dotted disks.
-/

namespace BarNatan

namespace DottedCobordismSanity

open CobordismSanity

/-- The connected dotted cobordism of genus `g` with `d` dots between two smoothings. -/
def wholeDot {k : ℕ} (O O' : Smoothing k) (g d : ℕ) : DottedCobordism O O' where
  rel := ⊤
  decRel := fun _ _ => isTrue trivial
  rel_pair := fun _ => trivial
  rel_pair' := fun _ => trivial
  genus := fun _ => g
  genus_congr := fun _ _ _ => rfl
  dots := fun _ => d
  dots_congr := fun _ _ _ => rfl
  closed := 0

/-- The disk bounded by a loop, as a dotted cobordism from the empty smoothing, without dots. -/
def plainCup : DottedCobordism (loops 0) (loops 1) := DottedCobordism.ofCobordism cup

/-- The singly-dotted disk bounded by a loop, as a dotted cobordism from the empty smoothing. -/
def dotCup : DottedCobordism (loops 0) (loops 1) := wholeDot (loops 0) (loops 1) 0 1

/-- The disk bounded by a loop, as a dotted cobordism to the empty smoothing, without dots. -/
def plainCap : DottedCobordism (loops 1) (loops 0) := DottedCobordism.ofCobordism cap

/-- The singly-dotted disk bounded by a loop, as a dotted cobordism to the empty smoothing. -/
def dotCap : DottedCobordism (loops 1) (loops 0) := wholeDot (loops 1) (loops 0) 0 1

/-- The tube over a loop with one dot. -/
def dotTube : DottedCobordism (loops 1) (loops 1) := wholeDot (loops 1) (loops 1) 0 1

/-- The closed connected surface of genus `g` with `d` dots, as a dotted cobordism from the
empty smoothing to itself. -/
def closedSurface (g d : ℕ) : DottedCobordism (loops 0) (loops 0) :=
  (DottedCobordism.id (loops 0)).addClosed g d

/-- Two disks bounded by two loops, the first with `a` dots and the second with `b` dots. -/
def twoCups (a b : ℕ) : DottedCobordism (loops 0) (loops 2) where
  rel := ⊥
  decRel := fun x y => inferInstanceAs (Decidable (x = y))
  rel_pair := fun i => i.elim0
  rel_pair' := fun i => i.elim0
  genus := fun _ => 0
  genus_congr := fun _ _ _ => rfl
  dots := fun x => Sum.elim (fun i => i.elim0) (Sum.elim (fun l => l.elim0) ![a, b]) x
  dots_congr := fun _ _ h => congrArg _ h
  closed := 0

/-- Two disks bounded by two loops, as a dotted cobordism to the empty smoothing, the first with
`a` dots and the second with `b` dots. -/
def twoCaps (a b : ℕ) : DottedCobordism (loops 2) (loops 0) where
  rel := ⊥
  decRel := fun x y => inferInstanceAs (Decidable (x = y))
  rel_pair := fun i => i.elim0
  rel_pair' := fun i => i.elim0
  genus := fun _ => 0
  genus_congr := fun _ _ _ => rfl
  dots := fun x => Sum.elim (fun i => i.elim0) (Sum.elim ![a, b] fun l => l.elim0) x
  dots_congr := fun _ _ h => congrArg _ h
  closed := 0

/-- The dotted cobordism without boundary whose closed components are listed by `s`, each by
its genus and its number of dots. -/
def ofClosed (s : Multiset (ℕ × ℕ)) : DottedCobordism (loops 0) (loops 0) :=
  { DottedCobordism.id (loops 0) with closed := s }

/-- The dotted cobordism from the empty smoothing to a loop made of a surface of genus `c.1`
with `c.2` dots bounded by the loop, and of the closed components listed by `s`. -/
def ofDisk (c : ℕ × ℕ) (s : Multiset (ℕ × ℕ)) : DottedCobordism (loops 0) (loops 1) :=
  { wholeDot (loops 0) (loops 1) c.1 c.2 with closed := s }

/-! ### Dotted cobordisms -/

/-- The disk and the singly-dotted disk are dotted cobordisms with the same surface, and they are
different. -/
theorem dotCup_ne_plainCup : dotCup ≠ plainCup ∧ dotCup.toCobordism = plainCup.toCobordism := by
  decide

/-- The disk without dots is a cobordism: forgetting its dots, of which there are none, gives
the disk, and the disk regarded as a dotted cobordism is the connected surface of genus `0`
without dots. -/
theorem plainCup_eq : plainCup.toCobordism = cup ∧ plainCup = wholeDot (loops 0) (loops 1) 0 0 ∧
    plainCup.dots (top 0) = 0 ∧ dotCup.dots (top 0) = 1 := by
  decide

/-- A dot moves freely within its component: the number of dots is the same at all the ports of
a component. -/
theorem dots_eq_of_rel {k : ℕ} {O O' : Smoothing k} (C : DottedCobordism O O')
    (x y : Port O O') (h : C.rel.r x y) : C.dots x = C.dots y :=
  C.dots_congr x y h

/-- The two arcs at a boundary point lie on one component: so do the points reached by following
an arc of the bottom smoothing and then an arc of the top smoothing. -/
theorem rel_turn {k : ℕ} {O O' : Smoothing k} (C : DottedCobordism O O') (i : Fin k) :
    C.rel.r (Sum.inl i) (Sum.inl (O'.pair (O.pair i))) :=
  C.rel.trans (C.rel_pair i) (C.rel_pair' (O.pair i))

/-- A dotted cobordism between the two smoothings of a crossing is connected: two curtains over
the arcs of one smoothing are not a dotted cobordism to the other. -/
theorem rel_of_crossing (C : DottedCobordism sideways upright) (x y : Port sideways upright) :
    C.rel.r x y := by
  have h01 : C.rel.r (Sum.inl 0) (Sum.inl 1) := C.rel_pair 0
  have h03 : C.rel.r (Sum.inl 0) (Sum.inl 3) := C.rel_pair' 0
  have h32 : C.rel.r (Sum.inl 3) (Sum.inl 2) := C.rel_pair 3
  have h0 : ∀ z : Port sideways upright, C.rel.r (Sum.inl 0) z := fun z =>
    match z with
    | Sum.inl ⟨0, _⟩ => C.rel.refl _
    | Sum.inl ⟨1, _⟩ => h01
    | Sum.inl ⟨2, _⟩ => C.rel.trans h03 h32
    | Sum.inl ⟨3, _⟩ => h03
    | Sum.inr (Sum.inl l) => l.elim0
    | Sum.inr (Sum.inr l) => l.elim0
  exact C.rel.trans (C.rel.symm (h0 x)) (h0 y)

/-- A dotted cobordism between the two smoothings of a crossing has one number of dots: the dots
at any two boundary points are those of the one component. -/
theorem dots_of_crossing (C : DottedCobordism sideways upright) (i j : Fin 4) :
    C.dots (Sum.inl i) = C.dots (Sum.inl j) :=
  C.dots_congr _ _ (rel_of_crossing C _ _)

/-- Forgetting the dots of a cobordism regarded as a dotted cobordism gives the cobordism
back. -/
theorem toCobordism_ofCobordism {k : ℕ} {O O' : Smoothing k} (C : Cobordism O O') :
    (DottedCobordism.ofCobordism C).toCobordism = C :=
  Cobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl)
    ((Multiset.map_map _ _ _).trans (Multiset.map_id C.closed))

/-- Different cobordisms are different dotted cobordisms. -/
theorem ofCobordism_injective {k : ℕ} {O O' : Smoothing k} :
    Function.Injective (DottedCobordism.ofCobordism : Cobordism O O' → DottedCobordism O O') :=
  fun C D h => by
    rw [← toCobordism_ofCobordism C, h, toCobordism_ofCobordism]

/-- The cobordisms are the dotted cobordisms without dots: a dotted cobordism is a cobordism
regarded as a dotted cobordism exactly when no component, closed or not, carries a dot. -/
theorem ofCobordism_toCobordism_iff {k : ℕ} {O O' : Smoothing k} (C : DottedCobordism O O') :
    DottedCobordism.ofCobordism C.toCobordism = C ↔
      (∀ x, C.dots x = 0) ∧ ∀ c ∈ C.closed, c.2 = 0 := by
  constructor
  · intro h
    refine ⟨fun x => ?_, fun c hc => ?_⟩
    · rw [← h]
      rfl
    · rw [← h] at hc
      obtain ⟨g, -, rfl⟩ := Multiset.mem_map.1 hc
      rfl
  · rintro ⟨hd, hc⟩
    refine DottedCobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) (fun x => (hd x).symm) ?_
    refine (Multiset.map_map _ _ _).trans ((Multiset.map_congr rfl fun c hmem => ?_).trans
      (Multiset.map_id C.closed))
    exact Prod.ext rfl (hc c hmem).symm

/-- A surface of genus one regarded as a dotted cobordism has no dot, and a closed torus
regarded as a dotted cobordism is the closed surface of genus one without dots; forgetting the
dots of a closed surface of genus three with two dots gives the closed surface of genus
three. -/
theorem ofCobordism_handle : (DottedCobordism.ofCobordism handle).dots (top 0) = 0 ∧
    (DottedCobordism.ofCobordism handle).genus (top 0) = 1 ∧
    DottedCobordism.ofCobordism ((Cobordism.id (loops 0)).addClosed 1) = closedSurface 1 0 ∧
    (closedSurface 3 2).toCobordism = (Cobordism.id (loops 0)).addClosed 3 := by
  decide

/-- The dots of a closed component count: a sphere with one dot is not a sphere without dots,
nor a sphere with two dots, nor a torus. -/
theorem closedSurface_ne : closedSurface 0 1 ≠ closedSurface 0 0 ∧
    closedSurface 0 1 ≠ closedSurface 0 2 ∧ closedSurface 0 1 ≠ closedSurface 1 0 := by
  decide

/-- A dotted cobordism is a cobordism regarded as a dotted cobordism only if it has no dots: the
singly-dotted disk is none. -/
theorem dotCup_ne_ofCobordism (C : Cobordism (loops 0) (loops 1)) :
    DottedCobordism.ofCobordism C ≠ dotCup := fun h =>
  absurd (congrArg (fun D : DottedCobordism (loops 0) (loops 1) => D.dots (top 0)) h)
    (show (0 : ℕ) ≠ 1 by decide)

/-- A component carries any number of dots. -/
theorem exists_dots_eq (n : ℕ) :
    ∃ C : DottedCobordism (loops 0) (loops 1), C.dots (top 0) = n ∧ C.toCobordism = cup :=
  ⟨wholeDot (loops 0) (loops 1) 0 n, rfl, Cobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) rfl⟩

/-- The dotted cobordisms without boundary are the multisets of pairs of a genus and a number of
dots: one pair for each closed component. -/
def closedEquiv : DottedCobordism (loops 0) (loops 0) ≃ Multiset (ℕ × ℕ) where
  toFun C := C.closed
  invFun := ofClosed
  left_inv C := DottedCobordism.ext'
    (fun x => (Sum.elim (fun i => i.elim0) (Sum.elim (fun l => l.elim0) fun l => l.elim0) x :
      ∀ y, (ofClosed C.closed).rel.r x y ↔ C.rel.r x y))
    (fun x => Sum.elim (fun i => i.elim0) (Sum.elim (fun l => l.elim0) fun l => l.elim0) x)
    (fun x => Sum.elim (fun i => i.elim0) (Sum.elim (fun l => l.elim0) fun l => l.elim0) x) rfl
  right_inv _ := rfl

/-- The closed surface of genus `g` with `d` dots is the dotted cobordism without boundary with
the one closed component `(g, d)`. -/
theorem closedEquiv_closedSurface (g d : ℕ) : closedEquiv (closedSurface g d) = {(g, d)} :=
  rfl

/-- The dotted cobordisms from the empty smoothing to a loop are given by the genus and the
number of dots of the component bounded by the loop, and by the closed components. -/
def diskEquiv : DottedCobordism (loops 0) (loops 1) ≃ (ℕ × ℕ) × Multiset (ℕ × ℕ) where
  toFun C := ((C.genus (top 0), C.dots (top 0)), C.closed)
  invFun p := ofDisk p.1 p.2
  left_inv C := by
    have h : ∀ x : Port (loops 0) (loops 1), x = top 0 := fun x =>
      match x with
      | Sum.inl i => i.elim0
      | Sum.inr (Sum.inl l) => l.elim0
      | Sum.inr (Sum.inr ⟨0, _⟩) => rfl
    refine DottedCobordism.ext' (fun x y => ?_) (fun x => ?_) (fun x => ?_) rfl
    · rw [h x, h y]
      exact ⟨fun _ => C.rel.refl _, fun _ => trivial⟩
    · rw [h x]
      rfl
    · rw [h x]
      rfl
  right_inv _ := rfl

/-- A tube over a loop on which at most one dot is marked is the identity of the loop or the tube
with one dot: it does not matter at which of its two boundary circles the dot is. -/
theorem eq_id_or_eq_dotTube (C : DottedCobordism (loops 1) (loops 1)) (hr : C.rel = ⊤)
    (hg : ∀ x, C.genus x = 0) (hd : ∀ x, C.dots x ≤ 1) (hc : C.closed = 0) :
    C = DottedCobordism.id (loops 1) ∨ C = dotTube := by
  have hC : C = wholeDot (loops 1) (loops 1) 0 (C.dots (top 0)) :=
    DottedCobordism.ext' (fun x y => by rw [hr]; rfl) hg
      (fun x => C.dots_congr x (top 0) (by rw [hr]; trivial)) hc
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hd (top 0)) with h | h
  · rw [h] at hC
    exact Or.inl (hC.trans (by decide))
  · rw [h] at hC
    exact Or.inr hC

/-- The disk and the singly-dotted disk are the dotted cobordisms from the empty smoothing to a
loop with one component of genus `0` carrying no dot, respectively one dot. -/
theorem diskEquiv_cup : diskEquiv plainCup = ((0, 0), 0) ∧ diskEquiv dotCup = ((0, 1), 0) := by
  decide

/-- A dotted cobordism is determined by the cobordisms obtained by replacing every dot by `N`
handles, for all `N`. -/
theorem eq_of_weigh_eq {k : ℕ} {O O' : Smoothing k} {C D : DottedCobordism O O'}
    (h : ∀ N, C.weigh N = D.weigh N) : C = D :=
  DottedCobordism.eq_of_weigh_eq h

/-- Replacing the dot of the singly-dotted disk by one handle gives the surface of genus one
with one boundary circle; replacing it by no handle gives the disk. -/
theorem weigh_dotCup : (dotCup.weigh 1).genus (top 0) = 1 ∧ dotCup.weigh 0 = cup ∧
    plainCup.weigh 1 = cup := by
  decide

/-! ### The identity -/

/-- The identity dotted cobordism is the product cobordism. -/
theorem toCobordism_id {k : ℕ} (O : Smoothing k) :
    (DottedCobordism.id O).toCobordism = Cobordism.id O :=
  toCobordism_ofCobordism _

/-- The identity dotted cobordism carries no dot and has no closed component. -/
theorem id_dots {k : ℕ} (O : Smoothing k) :
    (∀ x, (DottedCobordism.id O).dots x = 0) ∧ (DottedCobordism.id O).closed = 0 :=
  ⟨fun _ => rfl, rfl⟩

/-- The identity of a loop is the tube without dots; the tube with one dot is not the identity,
and placed atop itself it is the tube with two dots. -/
theorem id_loop : DottedCobordism.id (loops 1) = wholeDot (loops 1) (loops 1) 0 0 ∧
    dotTube ≠ DottedCobordism.id (loops 1) ∧
    dotTube.comp dotTube = wholeDot (loops 1) (loops 1) 0 2 := by
  decide

/-- The identity of a smoothing of a crossing with a loop consists of two curtains and a tube:
the two arcs lie on different components, the loop at the bottom lies on the component of the
loop at the top, and not on a curtain. -/
theorem id_rel : ¬ (DottedCobordism.id sidewaysLoop).rel.r (Sum.inl 0) (Sum.inl 2) ∧
    (DottedCobordism.id sidewaysLoop).rel.r (Sum.inl 0) (Sum.inl 1) ∧
    (DottedCobordism.id sidewaysLoop).rel.r (Sum.inr (Sum.inl (0 : Fin 1)))
      (Sum.inr (Sum.inr (0 : Fin 1))) ∧
    ¬ (DottedCobordism.id sidewaysLoop).rel.r (Sum.inl 0) (Sum.inr (Sum.inl (0 : Fin 1))) := by
  decide

/-- The identity is a left unit of the composition. -/
theorem id_comp {k : ℕ} {O O' : Smoothing k} (C : DottedCobordism O O') :
    (DottedCobordism.id O).comp C = C :=
  DottedCobordism.id_comp C

/-- The identity is a right unit of the composition. -/
theorem comp_id {k : ℕ} {O O' : Smoothing k} (C : DottedCobordism O O') :
    C.comp (DottedCobordism.id O') = C :=
  DottedCobordism.comp_id C

/-- The unit laws on the singly-dotted disk and on the singly-dotted saddle. -/
theorem id_comp_dotCup : (DottedCobordism.id (loops 0)).comp dotCup = dotCup ∧
    dotCup.comp (DottedCobordism.id (loops 1)) = dotCup ∧
    (DottedCobordism.id sideways).comp (wholeDot sideways upright 0 1) =
      wholeDot sideways upright 0 1 := by
  decide

/-! ### The composition -/

/-- The dots of the two factors are kept: two disks glued along their boundary loop give a
sphere that carries the dots of both. -/
theorem cup_comp_cap : plainCup.comp plainCap = closedSurface 0 0 ∧
    dotCup.comp plainCap = closedSurface 0 1 ∧ plainCup.comp dotCap = closedSurface 0 1 ∧
    dotCup.comp dotCap = closedSurface 0 2 := by
  decide

/-- Two tubes with one and with three dots, glued along both boundary loops, give a torus with
four dots; glued along one loop they give a tube with four dots. -/
theorem tube_comp_tube :
    (wholeDot (loops 0) (loops 2) 0 1).comp (wholeDot (loops 2) (loops 0) 0 3) =
      closedSurface 1 4 ∧
    (wholeDot (loops 1) (loops 1) 0 1).comp (wholeDot (loops 1) (loops 1) 0 3) =
      wholeDot (loops 1) (loops 1) 0 4 := by
  decide

/-- The dots of different components are not mixed: two disks with `2` and `5` dots followed by
the identity stay two disks with `2` and `5` dots; capped by two disks with `1` and with no dot
they give two spheres with `3` and `5` dots; a pair of pants joins them to one disk with all
`7` dots. -/
theorem twoCups_comp : (twoCups 2 5).comp (DottedCobordism.id (loops 2)) = twoCups 2 5 ∧
    (twoCups 2 5).comp (wholeDot (loops 2) (loops 1) 0 0) = wholeDot (loops 0) (loops 1) 0 7 ∧
    (twoCups 2 5).comp (twoCaps 1 0) = ofClosed {(0, 3), (0, 5)} := by
  decide

/-- Two saddles with one dot each, the second read backwards, give a tube between the two arcs
with two dots. -/
theorem saddle_comp_saddle :
    (wholeDot sideways upright 0 1).comp (wholeDot upright sideways 0 1) =
      wholeDot sideways sideways 0 2 := by
  decide

/-- The closed components of the two factors are closed components of the composite, with
their dots. -/
theorem closed_comp : (closedSurface 1 2).comp (closedSurface 0 1) =
    ofClosed {(1, 2), (0, 1)} ∧
    ((dotCup.addClosed 3 1).comp dotCap).closed = {(3, 1), (0, 2)} := by
  decide

/-- Forgetting the dots is compatible with the composition. -/
theorem toCobordism_comp {k : ℕ} {O O' O'' : Smoothing k} (C : DottedCobordism O O')
    (C' : DottedCobordism O' O'') :
    (C.comp C').toCobordism = C.toCobordism.comp C'.toCobordism :=
  DottedCobordism.toCobordism_comp C C'

/-- The composite of two cobordisms regarded as dotted cobordisms is their composite regarded as
a dotted cobordism: no dots appear. -/
theorem ofCobordism_comp {k : ℕ} {O O' O'' : Smoothing k} (C : Cobordism O O')
    (C' : Cobordism O' O'') :
    (DottedCobordism.ofCobordism C).comp (DottedCobordism.ofCobordism C') =
      DottedCobordism.ofCobordism (C.comp C') :=
  (DottedCobordism.ofCobordism_comp C C').symm

/-- Replacing every dot by `N` handles is compatible with the composition: the dots of a glued
component are the dots of its pieces, as the handles are. -/
theorem weigh_comp {k : ℕ} {O O' O'' : Smoothing k} (N : ℕ) (C : DottedCobordism O O')
    (C' : DottedCobordism O' O'') : (C.comp C').weigh N = (C.weigh N).comp (C'.weigh N) :=
  DottedCobordism.weigh_comp N C C'

/-- The composition is associative. -/
theorem comp_assoc {k : ℕ} {O₀ O₁ O₂ O₃ : Smoothing k} (C : DottedCobordism O₀ O₁)
    (C' : DottedCobordism O₁ O₂) (C'' : DottedCobordism O₂ O₃) :
    (C.comp C').comp C'' = C.comp (C'.comp C'') :=
  DottedCobordism.comp_assoc C C' C''

/-- Associativity on a dotted torus made of a disk, a pair of pants and a tube. -/
theorem comp_assoc_torus :
    (dotCup.comp (wholeDot (loops 1) (loops 2) 0 1)).comp (wholeDot (loops 2) (loops 0) 0 1) =
      closedSurface 1 3 ∧
    dotCup.comp ((wholeDot (loops 1) (loops 2) 0 1).comp (wholeDot (loops 2) (loops 0) 0 1)) =
      closedSurface 1 3 := by
  decide

/-! ### The grading -/

/-- Every dot has degree `-2`: the disk has degree `1` and the singly-dotted disk degree `-1`,
the tube with one dot has degree `-2`, and a dot on a closed sphere lowers its degree by `2`. -/
theorem deg_dot : plainCup.deg = 1 ∧ dotCup.deg = plainCup.deg - 2 ∧
    dotTube.deg = (DottedCobordism.id (loops 1)).deg - 2 ∧
    (closedSurface 0 1).deg = (closedSurface 0 0).deg - 2 ∧
    (wholeDot sideways upright 0 3).deg = (wholeDot sideways upright 0 0).deg - 6 := by
  decide

/-- A cobordism regarded as a dotted cobordism keeps its degree. -/
theorem deg_ofCobordism {k : ℕ} {O O' : Smoothing k} (C : Cobordism O O') :
    (DottedCobordism.ofCobordism C).deg = C.deg := by
  unfold DottedCobordism.deg DottedCobordism.totalDots
  rw [DottedCobordism.sum_dots_ofCobordism, toCobordism_ofCobordism, Nat.cast_zero, mul_zero,
    sub_zero]

/-- The identity has degree `0`. -/
theorem deg_id {k : ℕ} (O : Smoothing k) : (DottedCobordism.id O).deg = 0 :=
  (deg_ofCobordism (Cobordism.id O)).trans
    ((Cobordism.id O).degree_eq_sub.symm.trans (Cobordism.degree_id O))

/-- The degrees add up under composition: the dots of both factors are kept, each once. -/
theorem deg_comp {k : ℕ} {O O' O'' : Smoothing k} (C : DottedCobordism O O')
    (C' : DottedCobordism O' O'') : (C.comp C').deg = C.deg + C'.deg := by
  have h : ∀ {O₁ O₂ : Smoothing k} (D : Cobordism O₁ O₂), D.deg = D.degree :=
    fun D => D.degree_eq_sub.symm
  unfold DottedCobordism.deg DottedCobordism.totalDots
  rw [DottedCobordism.sum_dots_comp, DottedCobordism.toCobordism_comp, h, h, h,
    Cobordism.degree_comp]
  push_cast
  ring

/-! ### Composition modulo the local relations -/

section Quotient

open CategoryTheory

/-- In the category of the dotted cobordisms modulo the local relations, over any commutative
ring, the composition is induced by the composition of dotted cobordisms: the composite of the
classes of two dotted cobordisms is the class of their composite, and the class of the identity
is the identity. -/
theorem homMk_comp (R : Type) [CommRing R] {k : ℕ} {O O' O'' : Smoothing k}
    (C : DottedCobordism O O') (C' : DottedCobordism O' O'') :
    Cob3Dotl.homMk R C ≫ Cob3Dotl.homMk R C' = Cob3Dotl.homMk R (C.comp C') ∧
      Cob3Dotl.homMk R (DottedCobordism.id O) = 𝟙 (Cob3Dotl.of R O) :=
  ⟨Cob3Dotl.homMk_comp R C C', Cob3Dotl.homMk_id R O⟩

/-- A disk atop a disk, modulo the local relations: the dots of the two disks add up on the
sphere that they form, and the composite is the identity of the empty smoothing if exactly one
of the disks has a dot, and zero if none or both have one. -/
theorem homMk_cup_comp_homMk_cap (R : Type) [CommRing R] :
    Cob3Dotl.homMk R plainCup ≫ Cob3Dotl.homMk R dotCap = 𝟙 (Cob3Dotl.of R (loops 0)) ∧
      Cob3Dotl.homMk R dotCup ≫ Cob3Dotl.homMk R plainCap = 𝟙 (Cob3Dotl.of R (loops 0)) ∧
      Cob3Dotl.homMk R plainCup ≫ Cob3Dotl.homMk R plainCap = 0 ∧
      Cob3Dotl.homMk R dotCup ≫ Cob3Dotl.homMk R dotCap = 0 := by
  have h01 : plainCup.comp dotCap = closedSurface 0 1 := by decide
  have h10 : dotCup.comp plainCap = closedSurface 0 1 := by decide
  have h00 : ((0, 0) : ℕ × ℕ) ∈ (plainCup.comp plainCap).closed := by decide
  have h11 : ((0, 2) : ℕ × ℕ) ∈ (dotCup.comp dotCap).closed := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Cob3Dotl.homMk_comp, h01]
    exact (Cob3Dotl.homMk_addClosed_zero_one R _).trans (Cob3Dotl.homMk_id R _)
  · rw [Cob3Dotl.homMk_comp, h10]
    exact (Cob3Dotl.homMk_addClosed_zero_one R _).trans (Cob3Dotl.homMk_id R _)
  · rw [Cob3Dotl.homMk_comp]
    exact Cob3Dotl.homMk_eq_zero_of_sphere R _ h00
  · rw [Cob3Dotl.homMk_comp]
    exact Cob3Dotl.homMk_eq_zero_of_two_le_closed R _ _ h11 le_rfl

end Quotient

/-! ### Abstract surfaces -/

/-- Three nested arcs. -/
def nested : Smoothing 6 :=
  hex ![5, 4, 3, 2, 1, 0] (by decide) (by decide) (by decide)

/-- Over three nested arcs, the curtain over the middle arc and an annulus that joins the outer arcs
with the inner ones. -/
def aroundMiddle : DottedCobordism nested nested where
  rel := Setoid.ker fun x => decide (x = Sum.inl 1 ∨ x = Sum.inl 4)
  decRel := fun _ _ => inferInstanceAs (Decidable (_ = _))
  rel_pair := fun i => by revert i; simp only [Setoid.ker_def]; decide
  rel_pair' := fun i => by revert i; simp only [Setoid.ker_def]; decide
  genus := fun _ => 0
  genus_congr := fun _ _ _ => rfl
  dots := fun _ => 0
  dots_congr := fun _ _ _ => rfl
  closed := 0

/-- The insides of the cobordisms are abstract surfaces, as Section 11.3 allows, so this annulus
passes by the curtain between its two boundary circles.  Modulo the local relations it is a
combination of disks with at most one dot. -/
theorem aroundMiddle_mem_span (R : Type) [CommRing R] :
    ¬ aroundMiddle.IsDisks ∧ Cob3Dotl.homMk R aroundMiddle ∈ Submodule.span R
      {f | ∃ C : DottedCobordism nested nested, C.IsDisks ∧ f = Cob3Dotl.homMk R C} :=
  ⟨by decide, Cob3Dotl.homMk_mem_span_isDisks R _⟩

/-! ### The disk and the dotted disk in Khovanov's field theory -/

section FieldTheory

open CategoryTheory ChangeOfRings

/-- **Disks with dots are the basis vectors of Khovanov's field theory.**  Let `R` be a
commutative ring and `O₀` the empty smoothing.  The `R`-module of the morphisms from `O₀` to a
smoothing `O'` without boundary points, in the category of the dotted cobordisms modulo the
local relations, is Khovanov's module of `O'` with its scalars extended from `ℤ` to `R`, the
free module on the sets `S` of loops of `O'`: there is an isomorphism, natural for the
cobordisms without dots, that sends the dotted cobordism made of disks capping the loops of
`O'`, with one dot on the disks of the loops in `S` and none on the others, to the basis vector
of `S`, the pure tensor with `v₋` on the loops of `S` and `v₊` on the others. -/
theorem exists_iso_khovanovTQFT_disks (R : Type) [CommRing R] (O₀ : Smoothing 0)
    (hO₀ : IsEmpty O₀.Loop) :
    ∃ e : Cob3.toDotl R 0 ⋙ (linearCoyoneda R (Cob3Dotl R 0)).obj
            (Opposite.op (Cob3Dotl.of R O₀)) ≅
          Cob3.toCob3l 0 ⋙ (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) ⋙
            ModuleCat.extendScalars (Int.castRingHom R),
        ∀ (O' : Smoothing 0) (C : DottedCobordism O₀ O'), C.IsDisks →
          e.hom.app O' (Cob3Dotl.homMk R (O := O₀) (O' := O') C) =
            (1 : R) ⊗ₜ[ℤ, Int.castRingHom R]
              (Pi.single (Finset.univ.filter fun l : O'.Loop =>
                C.dots (Sum.inr (Sum.inr l)) = 1) 1 : Finset O'.Loop → ℤ) :=
  exists_khovanovCobIso R O₀ hO₀

/-- **The disk is `v₊` and the singly-dotted disk is `v₋`.**  Under an isomorphism of the
morphisms from the empty smoothing with Khovanov's field theory over `R`, the disk bounded by a
loop goes to the basis vector of the empty set of loops, which is `v₊`, and the disk with one
dot to the basis vector of the set of the one loop, which is `v₋`. -/
theorem exists_iso_plainCup_dotCup (R : Type) [CommRing R] :
    ∃ e : Cob3.toDotl R 0 ⋙ (linearCoyoneda R (Cob3Dotl R 0)).obj
            (Opposite.op (Cob3Dotl.of R (loops 0))) ≅
          Cob3.toCob3l 0 ⋙ (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) ⋙
            ModuleCat.extendScalars (Int.castRingHom R),
        e.hom.app (loops 1) (Cob3Dotl.homMk R (O := loops 0) (O' := loops 1) plainCup) =
            (1 : R) ⊗ₜ[ℤ, Int.castRingHom R]
              (Pi.single ∅ 1 : Finset (loops 1).Loop → ℤ) ∧
          e.hom.app (loops 1) (Cob3Dotl.homMk R (O := loops 0) (O' := loops 1) dotCup) =
            (1 : R) ⊗ₜ[ℤ, Int.castRingHom R]
              (Pi.single Finset.univ 1 : Finset (loops 1).Loop → ℤ) := by
  obtain ⟨e, he⟩ := exists_iso_khovanovTQFT_disks R (loops 0) (inferInstanceAs (IsEmpty (Fin 0)))
  refine ⟨e, ?_, ?_⟩
  · rw [he (loops 1) plainCup (by decide)]
    congr 2
  · rw [he (loops 1) dotCup (by decide)]
    congr 2

end FieldTheory

end DottedCobordismSanity

end BarNatan
