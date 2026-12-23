/-
Dotted cobordisms between smoothings.
-/
import Canon.BarNatan.Cob3

/-!
# Dotted cobordisms

The morphisms of the category `Cob³•` of Section 11.2 of Bar-Natan's paper: cobordisms between
smoothings on which finitely many dots are marked, a dot being free to move within the component
of the surface that carries it.  As for `BarNatan.Cobordism`, the surface is un-embedded and is
known by the way its boundary circles are distributed among its components and by the genus of
each component; a dotted cobordism records, in addition, the number of dots on each component.

## Main definitions

* `BarNatan.DottedCobordism O O'`: the dotted cobordisms from the smoothing `O` to the smoothing
  `O'`.
* `BarNatan.DottedCobordism.toCobordism`, `BarNatan.DottedCobordism.ofCobordism`: the cobordism
  left when the dots are forgotten, and a cobordism regarded as a dotted cobordism without dots.
* `BarNatan.DottedCobordism.id`, `BarNatan.DottedCobordism.comp`: the product cobordism, without
  dots, and a dotted cobordism placed atop another; a glued component carries the dots of all
  the components it is made of.
* `BarNatan.Cobordism.capOn`: the cobordisms from a smoothing `O` to `O` with `n` further loops
  made of the product `O × I` and of surfaces bounded by the new loops; among them the disks
  `BarNatan.Cobordism.disksOn` and the annulus `BarNatan.Cobordism.neckOn`.
* `BarNatan.DottedCobordism.neck`, `BarNatan.DottedCobordism.caps`: the tube and the disks with
  prescribed numbers of dots, the two sides of the neck-cutting relation.

## Implementation notes

The unit laws and the associativity of the composition of dotted cobordisms are proved in
`Canon.Lemmas.BarNatan.DottedComp`, by replacing every dot by a fixed number of handles, which
reduces them to those of cobordisms.
-/

namespace BarNatan

variable {k : ℕ}

namespace Smoothing

variable (O : Smoothing k) {n : ℕ}

/-- A loop of `O` as a loop of `O` with `n` further loops. -/
def oldLoop (n : ℕ) (l : O.Loop) : (O.addLoops n).Loop := Sum.inl l

/-- The new loop `j` of `O` with `n` further loops. -/
def newLoop (j : Fin n) : (O.addLoops n).Loop := Sum.inr j

/-- A loop of `O` with `n` further loops is a loop of `O` or a new loop. -/
def splitLoop (m : (O.addLoops n).Loop) : O.Loop ⊕ Fin n := m

@[simp] theorem splitLoop_oldLoop (l : O.Loop) : O.splitLoop (O.oldLoop n l) = Sum.inl l := rfl

@[simp] theorem splitLoop_newLoop (j : Fin n) : O.splitLoop (O.newLoop j) = Sum.inr j := rfl

theorem addLoops_cases (m : (O.addLoops n).Loop) :
    (∃ l, m = O.oldLoop n l) ∨ ∃ j, m = O.newLoop j :=
  Sum.casesOn (motive := fun m : O.Loop ⊕ Fin n =>
    (∃ l, m = Sum.inl l) ∨ ∃ j, m = Sum.inr j) m (fun l => Or.inl ⟨l, rfl⟩)
    fun j => Or.inr ⟨j, rfl⟩

end Smoothing

namespace Cobordism

variable {O O' : Smoothing k} {n : ℕ}

/-- The component of a cap cobordism through a port: as in the product cobordism for the ports
of `O`; the new loop `j` lies on the component named `lab j`. -/
def capLabel (O : Smoothing k) (lab : Fin n → Fin n) :
    Port O (O.addLoops n) → Fin k ⊕ O.Loop ⊕ Fin n
  | Sum.inl i => Sum.inl (min i (O.pair i))
  | Sum.inr (Sum.inl l) => Sum.inr (Sum.inl l)
  | Sum.inr (Sum.inr m) => Sum.inr (Sum.map id lab (O.splitLoop m))

@[simp] theorem capLabel_inl (O : Smoothing k) (lab : Fin n → Fin n) (i : Fin k) :
    capLabel O lab (Sum.inl i) = Sum.inl (min i (O.pair i)) := rfl

@[simp] theorem capLabel_inr_inl (O : Smoothing k) (lab : Fin n → Fin n) (l : O.Loop) :
    capLabel O lab (Sum.inr (Sum.inl l)) = Sum.inr (Sum.inl l) := rfl

@[simp] theorem capLabel_oldLoop (O : Smoothing k) (lab : Fin n → Fin n) (l : O.Loop) :
    capLabel O lab (Sum.inr (Sum.inr (O.oldLoop n l))) = Sum.inr (Sum.inl l) := rfl

@[simp] theorem capLabel_newLoop (O : Smoothing k) (lab : Fin n → Fin n) (j : Fin n) :
    capLabel O lab (Sum.inr (Sum.inr (O.newLoop j))) = Sum.inr (Sum.inr (lab j)) := rfl

theorem capLabel_pair (O : Smoothing k) (lab : Fin n → Fin n) (i : Fin k) :
    capLabel O lab (Sum.inl i) = capLabel O lab (Sum.inl (O.pair i)) :=
  congrArg Sum.inl ((congrArg (min (O.pair i)) (O.pair_pair i)).trans (min_comm _ _)).symm

/-- The genus of the component of a cap cobordism through a port: `g (lab j)` for the new loop
`j`, and `0` on the product `O × I`. -/
def capGenus (O : Smoothing k) (lab : Fin n → Fin n) (g : Fin n → ℕ) :
    Port O (O.addLoops n) → ℕ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr m) => Sum.elim (fun _ => 0) (fun j => g (lab j)) (O.splitLoop m)

/-- Every port of a cobordism from `O` to `O` with `n` further loops is a boundary point, a loop
of the bottom, the top copy of a loop of `O`, or a new loop. -/
theorem capPort_cases (x : Port O (O.addLoops n)) :
    (∃ i, x = Sum.inl i) ∨ (∃ l, x = Sum.inr (Sum.inl l)) ∨
      (∃ l, x = Sum.inr (Sum.inr (O.oldLoop n l))) ∨ ∃ j, x = Sum.inr (Sum.inr (O.newLoop j)) := by
  rcases x with i | l | m
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr (Or.inl ⟨l, rfl⟩)
  · rcases O.addLoops_cases m with ⟨l, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨j, rfl⟩))

/-- The cap cobordism from `O` to `O` with `n` further loops: the product `O × I`, and for every
value `a` of `lab` a surface of genus `g a` bounded by the new loops `j` with `lab j = a`. -/
def capOn (O : Smoothing k) (lab : Fin n → Fin n) (g : Fin n → ℕ) :
    Cobordism O (O.addLoops n) where
  rel := Setoid.ker (capLabel O lab)
  decRel := fun x y => inferInstanceAs (Decidable (capLabel O lab x = capLabel O lab y))
  rel_pair := capLabel_pair O lab
  rel_pair' := capLabel_pair O lab
  genus := capGenus O lab g
  genus_congr := fun x y h => by
    have h' : capLabel O lab x = capLabel O lab y := h
    rcases capPort_cases x with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨j, rfl⟩ <;>
      rcases capPort_cases y with ⟨i', rfl⟩ | ⟨l', rfl⟩ | ⟨l', rfl⟩ | ⟨j', rfl⟩ <;>
      simp only [capLabel_inl, capLabel_inr_inl, capLabel_oldLoop, capLabel_newLoop,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h' <;>
      first | rfl | exact congrArg g h'
  closed := 0

/-- The cobordism from `O` to `O` with `n` further loops made of the product `O × I` and, for
every new loop `j`, of a surface of genus `g j` bounded by it. -/
abbrev disksOn (O : Smoothing k) (g : Fin n → ℕ) : Cobordism O (O.addLoops n) :=
  capOn O id g

/-- The cobordism from `O` to `O` with two further loops made of the product `O × I` and of an
annulus bounded by the two new loops. -/
abbrev neckOn (O : Smoothing k) : Cobordism O (O.addLoops 2) :=
  capOn O (fun _ => 0) fun _ => 0

end Cobordism

/-- A **dotted cobordism** from the smoothing `O` to the smoothing `O'`, a morphism of the
category `Cob³•`: a cobordism from `O` to `O'` on which finitely many dots are marked.  A dot may
be moved freely within the component of the surface that carries it, so two markings of one
surface that put equally many dots on every component give the same dotted cobordism, and a
dotted cobordism is known by the number of dots on each component of its surface.  The surface
is un-embedded, as for `BarNatan.Cobordism`: its boundary is the closed curve made of `O`, of
`O'` and of the vertical lines over the boundary points, and its inside is an abstract compact
oriented surface, taken up to homeomorphism relative to the boundary.

* `rel` relates two ports that lie on the same component of the surface; the two arcs that end
  at a boundary point lie on the component of its vertical line.
* `genus x` is the genus of the component through the port `x`.
* `dots x` is the number of dots on the component through the port `x`.
* `closed` lists the components without boundary, each by its genus and its number of dots.

Convention: the surface is un-embedded (Section 11.3, p.51) and recorded by its components and their genera, as in `BarNatan.Cobordism`; since a dot moves freely within its component, the dots are recorded by their number on each component, any natural number.

See more: standard textbooks
See more: bar-natan-tangles-cobordisms p.51 -/
structure DottedCobordism (O O' : Smoothing k) where
  /-- Two ports are related when they lie on the same component. -/
  rel : Setoid (Port O O')
  [decRel : DecidableRel rel.r]
  rel_pair : ∀ i, rel.r (Sum.inl i) (Sum.inl (O.pair i))
  rel_pair' : ∀ i, rel.r (Sum.inl i) (Sum.inl (O'.pair i))
  /-- The genus of the component through a port. -/
  genus : Port O O' → ℕ
  genus_congr : ∀ x y, rel.r x y → genus x = genus y
  /-- The number of dots on the component through a port. -/
  dots : Port O O' → ℕ
  dots_congr : ∀ x y, rel.r x y → dots x = dots y
  /-- The genera and the numbers of dots of the components without boundary. -/
  closed : Multiset (ℕ × ℕ)

namespace DottedCobordism

variable {O O' O'' : Smoothing k}

instance instDecidableRelRel (C : DottedCobordism O O') : DecidableRel C.rel.r := C.decRel

/-- Two dotted cobordisms with the same components, the same genera, the same dots and the same
closed components are equal. -/
theorem ext' {C D : DottedCobordism O O'} (hr : ∀ x y, C.rel.r x y ↔ D.rel.r x y)
    (hg : ∀ x, C.genus x = D.genus x) (hd : ∀ x, C.dots x = D.dots x)
    (hc : C.closed = D.closed) : C = D := by
  obtain ⟨r, _, _, g, _, d, _, c⟩ := C
  obtain ⟨r', _, _, g', _, d', _, c'⟩ := D
  have h1 : r = r' := Setoid.ext hr
  have h2 : g = g' := funext hg
  have h3 : d = d' := funext hd
  simp only at hc
  subst h1 h2 h3 hc
  congr

instance instDecidableEq : DecidableEq (DottedCobordism O O') := fun C D =>
  decidable_of_iff ((∀ x y, C.rel.r x y ↔ D.rel.r x y) ∧ (∀ x, C.genus x = D.genus x) ∧
      (∀ x, C.dots x = D.dots x) ∧ C.closed = D.closed)
    ⟨fun h => ext' h.1 h.2.1 h.2.2.1 h.2.2.2,
      fun h => by subst h; exact ⟨fun _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl, rfl⟩⟩

/-- The cobordism that a dotted cobordism becomes when its dots are forgotten. -/
def toCobordism (C : DottedCobordism O O') : Cobordism O O' where
  rel := C.rel
  decRel := C.decRel
  rel_pair := C.rel_pair
  rel_pair' := C.rel_pair'
  genus := C.genus
  genus_congr := C.genus_congr
  closed := C.closed.map Prod.fst

/-- A cobordism regarded as a dotted cobordism that carries no dot. -/
def ofCobordism (C : Cobordism O O') : DottedCobordism O O' where
  rel := C.rel
  decRel := C.decRel
  rel_pair := C.rel_pair
  rel_pair' := C.rel_pair'
  genus := C.genus
  genus_congr := C.genus_congr
  dots := fun _ => 0
  dots_congr := fun _ _ _ => rfl
  closed := C.closed.map fun g => (g, 0)

/-- The identity dotted cobordism of a smoothing `O`: the product cobordism `O × I`, a curtain
over each arc and a cylinder over each loop, carrying no dot.

See more: standard textbooks -/
protected def id (O : Smoothing k) : DottedCobordism O O :=
  ofCobordism (Cobordism.id O)

/-- The number of dots on the component of the glued surface with set of ports `K`: the sum of
the numbers of dots of the components of `C` and of `C'` it is made of. -/
def glueDots (C : DottedCobordism O O') (C' : DottedCobordism O' O'')
    (K : Finset (Cobordism.Mid O O' O'')) : ℕ :=
  (((Finset.univ.filter fun p => Cobordism.lowPort O'' p ∈ K).image C.toCobordism.cls).sum
      fun r => r.sup C.dots) +
    (((Finset.univ.filter fun p => Cobordism.upPort O p ∈ K).image C'.toCobordism.cls).sum
      fun r => r.sup C'.dots)

/-- The composite of two dotted cobordisms: `C'` placed atop `C`.  The surfaces are glued as in
`BarNatan.Cobordism.comp`, and the dots of the two cobordisms are kept on the glued surface: a
glued component carries the dots of all the components of `C` and of `C'` it is made of, whether
it meets the boundary or has become a closed component.

See more: standard textbooks -/
def comp (C : DottedCobordism O O') (C' : DottedCobordism O' O'') : DottedCobordism O O'' where
  rel := (C.toCobordism.comp C'.toCobordism).rel
  decRel := (C.toCobordism.comp C'.toCobordism).decRel
  rel_pair := (C.toCobordism.comp C'.toCobordism).rel_pair
  rel_pair' := (C.toCobordism.comp C'.toCobordism).rel_pair'
  genus := (C.toCobordism.comp C'.toCobordism).genus
  genus_congr := (C.toCobordism.comp C'.toCobordism).genus_congr
  dots := fun x => C.glueDots C'
    (C.toCobordism.glueCls C'.toCobordism (Cobordism.keepPort O' x))
  dots_congr := fun _ _ h => congrArg (C.glueDots C') (Finset.filter_congr fun _ _ =>
    ⟨fun hz => (C.toCobordism.glue C'.toCobordism).trans
        ((C.toCobordism.glue C'.toCobordism).symm h) hz,
      fun hz => (C.toCobordism.glue C'.toCobordism).trans h hz⟩)
  closed := C.closed + C'.closed +
    (((Finset.univ.image (C.toCobordism.glueCls C'.toCobordism)).filter
      fun K => ∀ x, Cobordism.keepPort O' x ∉ K).val.map
      fun K => (C.toCobordism.glueGenus C'.toCobordism K, C.glueDots C' K))

/-- The dotted cobordism `C` together with one more closed component, of genus `g` and with `d`
dots. -/
def addClosed (C : DottedCobordism O O') (g d : ℕ) : DottedCobordism O O' :=
  { C with closed := (g, d) ::ₘ C.closed }

/-- The dotted cobordism from `O` to `O` with two further loops made of the product `O × I` and
of a tube (an annulus) bounded by the two new loops, without dots. -/
def neck (O : Smoothing k) : DottedCobordism O (O.addLoops 2) :=
  ofCobordism (Cobordism.neckOn O)

/-- The number of dots on the component of `DottedCobordism.caps O d` through a port: `d j` on
the disk bounded by the new loop `j`, none on the product `O × I`. -/
def capDots (O : Smoothing k) {n : ℕ} (d : Fin n → ℕ) : Port O (O.addLoops n) → ℕ :=
  Cobordism.capGenus O id d

/-- The number of dots of `DottedCobordism.caps O d` is the same at all the ports of a
component. -/
theorem capDots_congr (O : Smoothing k) {n : ℕ} (d : Fin n → ℕ) (x y : Port O (O.addLoops n))
    (h : (Cobordism.disksOn O fun _ => 0).rel.r x y) : capDots O d x = capDots O d y :=
  (Cobordism.disksOn O d).genus_congr x y h

/-- The dotted cobordism from `O` to `O` with `n` further loops made of the product `O × I` and
of a disk bounded by each new loop, the disk of the new loop `j` carrying `d j` dots. -/
def caps (O : Smoothing k) {n : ℕ} (d : Fin n → ℕ) : DottedCobordism O (O.addLoops n) where
  rel := (Cobordism.disksOn O fun _ => 0).rel
  decRel := (Cobordism.disksOn O fun _ => 0).decRel
  rel_pair := (Cobordism.disksOn O fun _ => 0).rel_pair
  rel_pair' := (Cobordism.disksOn O fun _ => 0).rel_pair'
  genus := fun _ => 0
  genus_congr := fun _ _ _ => rfl
  dots := capDots O d
  dots_congr := capDots_congr O d
  closed := 0

end DottedCobordism

end BarNatan
