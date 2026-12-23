import Canon.DefectTQFT.TrivialRT.Ribbonisation
import Canon.Lemmas.RibbonDiagram.CouponGraph

/-!
# The ribbon graph dual to a decorated complex

The surfaces and lines of a decorated complex with two ends, for the labels of the trivial
Reshetikhin–Turaev theory, have a dual ribbon graph, with coupons at the triangles and edges of the
surfaces and at the edges and vertices of the lines.  The Reshetikhin–Turaev functor of vector
spaces takes it to the value of the complex, up to the factor of the regions.

## Main definitions

* `DefectTQFT.Ribbonisation.dualGraph`: the ribbon graph dual to a decorated complex.

## Main results

* `DefectTQFT.Ribbonisation.contraction_apply_single`: the entries of the value of a decorated
  complex are those of the Reshetikhin–Turaev value of its dual ribbon graph, times the factor of
  the regions.
* `DefectTQFT.Ribbonisation.exists_value_eq_eval`: the same for decorated bordisms, without
  coordinates.
-/

universe u

open Finset CategoryTheory RibbonDiagramB RibbonDiagramB.VectorSpaces

noncomputable section

namespace DefectTQFT.Ribbonisation

variable {k : Type u} [Field k] {P : Type (u + 1)}
  {K : StratifiedComplex (trivialRTLabels k P) 0} {M N : StratifiedComplex (trivialRTLabels k P) 1}

namespace DualGraph

variable (K N) in
/-- The strands of the dual graph: one for every triangle of a surface with one of its edges, one
for every half of an edge of a line, and one for every edge and point of the outgoing end. -/
abbrev DualStrand : Type (u + 1) :=
  Strand K ⊕ SurfaceCell N ⊕ (LineCell K × Fin 2) ⊕ LineCell N

variable (K M N) in
/-- The incoming ends and the ends of the strands of the dual graph. -/
abbrev End : Type (u + 1) :=
  (SurfaceCell M ⊕ LineCell M) ⊕ DualStrand K N × Bool

variable (K N) in
/-- The colours of the strands: the algebras of the surfaces and the multimodules of the lines. -/
def colour : DualStrand K N → FGModuleCat.{u} k
  | .inl q => .of k q.1.label.carrier
  | .inr (.inl s) => .of k s.label.carrier
  | .inr (.inr (.inl e)) => .of k e.1.label.carrier
  | .inr (.inr (.inr p)) => .of k p.label.carrier

section

variable (f g : ℕ → ℕ)

open Classical in
variable (K M) in
/-- The signed colours of the incoming ends: a multimodule counts as itself where its line leaves
the incoming surface and as its dual where the line arrives. -/
def inColour : SurfaceCell M ⊕ LineCell M → FGModuleCat.{u} k × Bool
  | .inl s => (.of k s.label.carrier, true)
  | .inr p => (.of k p.label.carrier, decide (∃ e : LineCell K, p.cell.image f = {vertex e 0}))

open Classical in
variable (K) in
/-- A line arrives at a point of the outgoing surface: there the strand to this point ends with its
multimodule, and else with the dual. -/
def arrives (p : LineCell N) : Bool :=
  decide (∃ e : LineCell K, p.cell.image g = {vertex e 1})

/-- The incoming end at an edge of the incoming surface. -/
abbrev inEdge (s : SurfaceCell M) : End K M N := .inl (.inl s)

/-- The incoming end at a point of the incoming surface. -/
abbrev inPoint (p : LineCell M) : End K M N := .inl (.inr p)

/-- The end of a strand at the edge of a triangle. -/
abbrev flag (q : Strand K) : End K M N := .inr (.inl q, false)

/-- The end of an outgoing strand at an edge. -/
abbrev outEdge (s : SurfaceCell N) : End K M N := .inr (.inr (.inl s), false)

/-- The end in the middle of an edge of a line of the strand to its tail or head. -/
abbrev inner (e : LineCell K) (i : Fin 2) : End K M N :=
  .inr (.inr (.inr (.inl (e, i))), i = 0)

/-- The end at the tail or head of an edge of a line of the strand from its middle. -/
abbrev outer (e : LineCell K) (i : Fin 2) : End K M N :=
  .inr (.inr (.inr (.inl (e, i))), i ≠ 0)

/-- The end of an outgoing strand at a point. -/
abbrev outPoint (p : LineCell N) : End K M N := .inr (.inr (.inr (.inr p)), !arrives K g p)

end

variable (f g : ℕ → ℕ)

/-- The edge or vertex of an end of a strand. -/
def site : End K M N → Finset ℕ
  | .inl (.inl s) => s.cell.image f
  | .inl (.inr p) => p.cell.image f
  | .inr (.inl q, _) => q.2.1
  | .inr (.inr (.inl s), _) => s.cell.image g
  | .inr (.inr (.inr (.inl e)), b) => if b = decide (e.2 = 0) then e.1.cell else {vertex e.1 e.2}
  | .inr (.inr (.inr (.inr p)), _) => p.cell.image g

variable (K M N) in
/-- The edges and vertices at which strands end. -/
abbrev Site : Type (u + 1) := ULift.{u + 1} (Set.range (site f g : End K M N → Finset ℕ))

/-- The edge or vertex of an end. -/
def toSite (h : End K M N) : Site K M N f g := ⟨⟨site f g h, h, rfl⟩⟩

theorem toSite_eq {h h' : End K M N} : toSite f g h = toSite f g h' ↔ site f g h = site f g h' :=
  ⟨fun e => congrArg (fun r => (ULift.down r).1) e, fun e => congrArg ULift.up (Subtype.ext e)⟩

theorem toSite_flag {q q' : Strand K} (h : q.2.1 = q'.2.1) :
    toSite f g (flag q : End K M N) = toSite f g (flag q') :=
  (toSite_eq f g).2 h

theorem toSite_outEdge {s : SurfaceCell N} {q : Strand K} (h : s.cell.image g = q.2.1) :
    toSite f g (outEdge s : End K M N) = toSite f g (flag q) :=
  (toSite_eq f g).2 h

/-- Where the ends of the strands lie: at a triangle, at an edge or vertex, or in the outgoing
surface. -/
def place : End K M N → (SurfaceCell K ⊕ Site K M N f g) ⊕ (SurfaceCell N ⊕ LineCell N)
  | .inr (.inl q, true) => .inl (.inl q.1)
  | .inr (.inr (.inl s), true) => .inr (.inl s)
  | .inl i => .inl (.inr (toSite f g (.inl i)))
  | .inr (.inl q, false) => .inl (.inr (toSite f g (.inr (.inl q, false))))
  | .inr (.inr (.inl s), false) => .inl (.inr (toSite f g (.inr (.inr (.inl s), false))))
  | .inr (.inr (.inr (.inl e)), b) => .inl (.inr (toSite f g (.inr (.inr (.inr (.inl e)), b))))
  | .inr (.inr (.inr (.inr p)), b) =>
    if b = arrives K g p then .inr (.inr p)
    else .inl (.inr (toSite f g (.inr (.inr (.inr (.inr p)), b))))

variable (K M) in
/-- The ends in the outgoing surface. -/
def outEnd : SurfaceCell N ⊕ LineCell N → End K M N
  | .inl s => .inr (.inr (.inl s), true)
  | .inr p => .inr (.inr (.inr (.inr p)), arrives K g p)

theorem place_eq_inr (h : End K M N) (o : SurfaceCell N ⊕ LineCell N) :
    place f g h = .inr o ↔ h = outEnd K M g o := by
  constructor
  · rcases h with (s | p) | ⟨q | s | e | p, b⟩
    case mp.inr.inr.inr.inr =>
      intro e
      by_cases hb : b = arrives K g p
      · cases (if_pos hb).symm.trans e
        exact hb ▸ rfl
      · exact absurd ((if_neg hb).symm.trans e) Sum.inl_ne_inr
    all_goals try cases b
    all_goals first
      | exact fun e => absurd (show Sum.inl _ = Sum.inr o from e) Sum.inl_ne_inr
      | exact fun e => Sum.inr_injective e ▸ rfl
  · rintro rfl
    cases o
    exacts [rfl, if_pos rfl]

variable {f g}

instance (t : SurfaceCell K) : Finite {e : Finset ℕ // e ⊆ t.cell ∧ e.card = 2} :=
  Finite.of_injective (fun e => (⟨e.1, mem_powerset.2 e.2.1⟩ : t.cell.powerset))
    fun _ _ h => Subtype.ext (congrArg (fun e => e.1) h)

/-- The coupon at a triangle, as a function of the indices at its edges. -/
def triangleEntry (E : Set (Finset ℕ)) (t : SurfaceCell K)
    (i : {e : Finset ℕ // e ⊆ t.cell ∧ e.card = 2} → ℕ) : k :=
  let u := List.ofFn fun j : Fin 3 => t.label.vec (i ⟨t.cell.erase
    (t.cell.orderEmbOfFin t.card_eq j), erase_subset _ _, (card_erase_of_mem
      (orderEmbOfFin_mem _ _ _)).trans (congrArg (· - 1) t.card_eq)⟩)
  t.label.frobenius.counit (insertion E t * (if K.orient t.cell = 1 then u else u.reverse).prod)

theorem triangleCoupon_eq (E : Set (Finset ℕ)) (c : ∀ q : Strand K, Fin q.1.label.rank)
    (t : SurfaceCell K) : triangleCoupon E c t = triangleEntry E t fun e => c ⟨t, e⟩ :=
  rfl

variable {μ : EndFraming M} {ν : EndFraming N} (d : Framing K f g μ ν)

/-- The coupon at an edge of a line, as a function of the indices at its sheets, its tail and its
head. -/
def lineEntry (e : LineCell K) (n : {t : SurfaceCell K // e.cell ⊆ t.cell} → ℕ) (i j : ℕ) : k :=
  e.label.coord j (e.label.rotation (d.1 e).2 (d.2.1 e)
    ((List.ofFn fun i => e.label.act i ((e.label.sheet i).surface.copairingVec
      (n ((d.1 e).1.number.symm i)))).prod (e.label.vec i)))

theorem lineCoupon_eq (c : ∀ q : Strand K, Fin q.1.label.rank) (e : LineCell K) (i j : ℕ) :
    lineCoupon d c e i j = lineEntry d e (fun t => c ⟨t.1, e.cell, t.2, e.card_eq⟩) i j :=
  rfl

variable (K) in
/-- The pairs of strands that meet at an edge inside a surface. -/
abbrev Pair : Type (u + 1) :=
  {q : Strand K × Strand K // q.1.2.1 = q.2.2.1 ∧
    (∃ σ, K.label q.1.2.1 = some ⟨2, σ⟩) ∧ toColex q.1.1.cell < toColex q.2.1.cell}

variable (K N g) in
/-- The pairs of an outgoing strand and a strand that meet at an edge of the outgoing surface. -/
abbrev OutPair : Type (u + 1) :=
  {q : SurfaceCell N × Strand K // q.1.cell.image g = q.2.2.1}

/-- The basis indices at the ends of strands at an edge or vertex. -/
abbrev SiteIndex (r : Site K M N f g) : Type (u + 1) :=
  ∀ h : {h : End K M N // place f g h = .inl (.inr r)},
    Fin (dim (Sum.elim (inColour K M f) (fun s : DualStrand K N × Bool => (colour K N s.1, s.2))
      h.1))

variable (f g) in
/-- The end `h` lies at the edge or vertex `r`. -/
abbrev LiesAt (r : Site K M N f g) (h : End K M N) : Prop := place f g h = .inl (.inr r)

theorem liesAt_flag {r : Site K M N f g} {q : Strand K} :
    LiesAt f g r (flag q) ↔ toSite f g (flag q) = r :=
  ⟨fun h => Sum.inr_injective (Sum.inl_injective h), fun h => congrArg (Sum.inl ∘ Sum.inr) h⟩

theorem liesAt_inEdge {r : Site K M N f g} {s : SurfaceCell M} :
    LiesAt f g r (inEdge s) ↔ toSite f g (inEdge s) = r :=
  ⟨fun h => Sum.inr_injective (Sum.inl_injective h), fun h => congrArg (Sum.inl ∘ Sum.inr) h⟩

theorem liesAt_inPoint {r : Site K M N f g} {p : LineCell M} :
    LiesAt f g r (inPoint p) ↔ toSite f g (inPoint p) = r :=
  ⟨fun h => Sum.inr_injective (Sum.inl_injective h), fun h => congrArg (Sum.inl ∘ Sum.inr) h⟩

theorem liesAt_outEdge {r : Site K M N f g} {s : SurfaceCell N} :
    LiesAt f g r (outEdge s) ↔ toSite f g (outEdge s) = r :=
  ⟨fun h => Sum.inr_injective (Sum.inl_injective h), fun h => congrArg (Sum.inl ∘ Sum.inr) h⟩

theorem liesAt_outPoint {r : Site K M N f g} {p : LineCell N} :
    LiesAt f g r (outPoint g p) ↔ toSite f g (outPoint g p) = r := by
  have h : place f g (outPoint g p : End K M N) = .inl (.inr (toSite f g (outPoint g p))) :=
    if_neg (Bool.not_ne_self _)
  rw [LiesAt, h]
  exact ⟨fun h => Sum.inr_injective (Sum.inl_injective h), fun h => congrArg (Sum.inl ∘ Sum.inr) h⟩

theorem liesAt_inner {r : Site K M N f g} {e : LineCell K} {i : Fin 2} :
    LiesAt f g r (inner e i) ↔ toSite f g (inner e i) = r :=
  ⟨fun h => Sum.inr_injective (Sum.inl_injective h), fun h => congrArg (Sum.inl ∘ Sum.inr) h⟩

theorem liesAt_outer {r : Site K M N f g} {e : LineCell K} {i : Fin 2} :
    LiesAt f g r (outer e i) ↔ toSite f g (outer e i) = r :=
  ⟨fun h => Sum.inr_injective (Sum.inl_injective h), fun h => congrArg (Sum.inl ∘ Sum.inr) h⟩

variable (M N f g) in
/-- The coupon at a triangle. -/
def cellEntry (t : SurfaceCell K) (x : ∀ h : {h : End K M N // place f g h = .inl (.inl t)},
    Fin (dim (Sum.elim (inColour K M f) (fun s : DualStrand K N × Bool => (colour K N s.1, s.2))
      h.1))) : k :=
  triangleEntry (ends M N f g) t fun e => (x ⟨.inr (.inl ⟨t, e⟩, true), rfl⟩).val

/-- The indices of the strands that go on at an edge or vertex agree: an incoming strand goes on
into the triangles at its edge or the lines at its point, and lines go on at their vertices. -/
def GoesOn (r : Site K M N f g) (x : SiteIndex r) : Prop :=
  (∀ (s : SurfaceCell M) (q : Strand K) (hs : toSite f g (inEdge s) = r)
    (hq : toSite f g (flag q) = r),
      (x ⟨flag q, liesAt_flag.2 hq⟩ : ℕ) = x ⟨inEdge s, liesAt_inEdge.2 hs⟩) ∧
  (∀ (e : LineCell K) (i : Fin 2) (p : LineCell M) (he : toSite f g (outer e i) = r)
    (hp : toSite f g (inPoint p) = r),
      (x ⟨outer e i, liesAt_outer.2 he⟩ : ℕ) = x ⟨inPoint p, liesAt_inPoint.2 hp⟩) ∧
  (∀ (e : LineCell K) (i : Fin 2) (p : LineCell N) (he : toSite f g (outer e i) = r)
    (hp : toSite f g (outPoint g p) = r),
      (x ⟨outer e i, liesAt_outer.2 he⟩ : ℕ) = x ⟨outPoint g p, liesAt_outPoint.2 hp⟩) ∧
  ∀ (e e' : LineCell K) (i i' : Fin 2) (he : toSite f g (outer e i) = r)
    (he' : toSite f g (outer e' i') = r),
      (x ⟨outer e i, liesAt_outer.2 he⟩ : ℕ) = x ⟨outer e' i', liesAt_outer.2 he'⟩

open Classical in
/-- The coupon at an edge or vertex: it joins the strands that meet there inside a surface and in
the outgoing surface, lets the sheets of a line act, and lets other strands go on. -/
def siteEntry (r : Site K M N f g) (x : SiteIndex r) : k :=
  (∏ᶠ q : {q : Pair K // toSite f g (flag q.1.1) = r}, strandCoupon q.1.1.1.1.label
    (x ⟨flag q.1.1.1, liesAt_flag.2 q.2⟩)
    (x ⟨flag q.1.1.2, liesAt_flag.2 ((toSite_flag f g q.1.2.1.symm).trans q.2)⟩)) *
  (∏ᶠ q : {q : OutPair K N g // toSite f g (flag q.1.2) = r}, strandCoupon q.1.1.2.1.label
    (x ⟨flag q.1.1.2, liesAt_flag.2 q.2⟩)
    (x ⟨outEdge q.1.1.1, liesAt_outEdge.2 ((toSite_outEdge f g q.1.2).trans q.2)⟩)) *
  (∏ᶠ e : {e : LineCell K // toSite f g (inner e 0) = r}, lineEntry d e.1
    (fun t => x ⟨flag ⟨t.1, e.1.cell, t.2, e.1.card_eq⟩, liesAt_flag.2 e.2⟩)
    (x ⟨inner e.1 0, liesAt_inner.2 e.2⟩) (x ⟨inner e.1 1, liesAt_inner.2 e.2⟩)) *
  if GoesOn r x then 1 else 0

end DualGraph

open DualGraph

variable {f g : ℕ → ℕ} {μ : EndFraming M} {ν : EndFraming N} (d : Framing K f g μ ν)

/-- **The ribbon graph dual to a decorated complex** with two ends: a coupon at every triangle of a
surface, edge and vertex of a line, joined by strands. -/
def dualGraph : CouponGraph.{u + 1} k where
  In := SurfaceCell M ⊕ LineCell M
  Out := SurfaceCell N ⊕ LineCell N
  Strand := DualStrand K N
  Coupon := SurfaceCell K ⊕ Site K M N f g
  inColour := inColour K M f
  colour := colour K N
  outEnd := outEnd K M g
  place := place f g
  place_eq_inr := place_eq_inr f g
  entry
    | .inl t => cellEntry M N f g t
    | .inr r => siteEntry d r

/-- The basis indices of the incoming ends. -/
def inIndex (a : EndColouring M) : ∀ i, Fin (dim ((dualGraph d).inColour i))
  | .inl s => a.1 s
  | .inr p => a.2 p

/-- The basis indices of the outgoing ends. -/
def outIndex (b : EndColouring N) :
    ∀ o, Fin (dim ((dualGraph d).col ((dualGraph d).outEnd o)))
  | .inl s => b.1 s
  | .inr p => b.2 p

namespace DualGraph

variable (K) in
/-- Basis indices on the strands and along the lines, with no condition. -/
abbrev Indices : Type (u + 1) :=
  (∀ q : Strand K, Fin q.1.label.rank) × ∀ e : LineCell K, Fin 2 → Fin e.label.rank

variable (f g) in
/-- The conditions on a colouring. -/
def Fits (a : EndColouring M) (b : EndColouring N) (c : Indices K) : Prop :=
  (∀ (s : SurfaceCell M) (q : Strand K), s.cell.image f = q.2.1 → (c.1 q : ℕ) = a.1 s) ∧
    (∀ e s (p : LineCell M), p.cell.image f = {vertex e s} → (c.2 e s : ℕ) = a.2 p) ∧
    (∀ e s (p : LineCell N), p.cell.image g = {vertex e s} → (c.2 e s : ℕ) = b.2 p) ∧
    ∀ e e' s s', vertex e s = vertex e' s' → (c.2 e s : ℕ) = c.2 e' s'

/-- The basis indices at all ends. -/
def endIndex (a : EndColouring M) (b : EndColouring N) (c : Indices K) :
    ∀ h, Fin (dim ((dualGraph d).col h))
  | .inl (.inl s) => a.1 s
  | .inl (.inr p) => a.2 p
  | .inr (.inl q, _) => c.1 q
  | .inr (.inr (.inl s), _) => b.1 s
  | .inr (.inr (.inr (.inl e)), _) => c.2 e.1 e.2
  | .inr (.inr (.inr (.inr p)), _) => b.2 p

theorem isColouring_endIndex (a : EndColouring M) (b : EndColouring N) (c : Indices K) :
    (dualGraph d).IsColouring (inIndex d a) (outIndex d b) (endIndex d a b c) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (s | p) <;> rfl
  · rintro (q | s | e | p) <;> rfl
  · rintro (s | p) <;> rfl

theorem bijective_endIndex (a : EndColouring M) (b : EndColouring N) :
    Function.Bijective fun c : Indices K =>
      (⟨endIndex d a b c, isColouring_endIndex d a b c⟩ :
        {x // (dualGraph d).IsColouring (inIndex d a) (outIndex d b) x}) := by
  refine ⟨fun c c' h => ?_, fun ⟨x, hi, hs, ho⟩ => ?_⟩
  · have h (e : End K M N) : endIndex d a b c e = endIndex d a b c' e :=
      congrFun (congrArg Subtype.val h) e
    exact Prod.ext (funext fun q => h (.inr (.inl q, true)))
      (funext fun e => funext fun i => h (.inr (.inr (.inr (.inl (e, i))), true)))
  · refine ⟨(fun q => x (.inr (.inl q, true)),
      fun e i => x (.inr (.inr (.inr (.inl (e, i))), true))), Subtype.ext (funext fun e => ?_)⟩
    have key (s : DualStrand K N) (i j : Bool) : x (.inr (s, i)) = x (.inr (s, j)) := by
      cases i <;> cases j
      exacts [rfl, (hs s).symm, hs s, rfl]
    rcases e with (s | p) | ⟨q | s | e | p, i⟩
    · exact (hi (.inl s)).symm
    · exact (hi (.inr p)).symm
    · exact key (.inl q) _ _
    · exact (ho (.inl s)).symm.trans (key (.inr (.inl s)) _ _)
    · exact key (.inr (.inr (.inl e))) _ _
    · exact (ho (.inr p)).symm.trans (key (.inr (.inr (.inr p))) _ _)

theorem site_inner (e : LineCell K) (i : Fin 2) :
    site f g (inner e i : End K M N) = e.cell :=
  if_pos rfl

theorem site_outer (e : LineCell K) (i : Fin 2) :
    site f g (outer e i : End K M N) = {vertex e i} :=
  if_neg fun h => by
    by_cases hi : i = 0 <;> simp [hi] at h

theorem finprod_fiber {I R : Type (u + 1)} [Finite I] [Finite R] (π : I → R) (F : I → k) :
    ∏ᶠ r, ∏ᶠ i : {i // π i = r}, F i = ∏ᶠ i, F i := by
  classical
  have := Fintype.ofFinite I
  have := Fintype.ofFinite R
  simp only [finprod_eq_prod_of_fintype]
  exact Fintype.prod_fiberwise π F

theorem forall_goesOn_iff (a : EndColouring M) (b : EndColouring N) (c : Indices K) :
    (∀ r : Site K M N f g, GoesOn r fun h => endIndex d a b c h.1) ↔ Fits f g a b c := by
  constructor
  · intro h
    refine ⟨fun s q e => ?_, fun e i p h' => ?_, fun e i p h' => ?_, fun e e' i i' h' => ?_⟩
    · exact (h (toSite f g (flag q))).1 s q ((toSite_eq f g).2 e) rfl
    · exact (h (toSite f g (inPoint p))).2.1 e i p
        ((toSite_eq f g).2 ((site_outer e i).trans h'.symm)) rfl
    · exact (h (toSite f g (outPoint g p))).2.2.1 e i p
        ((toSite_eq f g).2 ((site_outer e i).trans h'.symm)) rfl
    · exact (h (toSite f g (outer e i))).2.2.2 e e' i i' rfl
        ((toSite_eq f g).2 ((site_outer e' i').trans
          ((congrArg singleton h'.symm).trans (site_outer e i).symm)))
  · rintro ⟨h₁, h₂, h₃, h₄⟩ r
    refine ⟨fun s q hs hq => ?_, fun e i p he hp => ?_, fun e i p he hp => ?_,
      fun e e' i i' he he' => ?_⟩
    · exact h₁ s q ((toSite_eq f g).1 (hs.trans hq.symm))
    · exact h₂ e i p (((toSite_eq f g).1 (hp.trans he.symm)).trans (site_outer e i))
    · exact h₃ e i p (((toSite_eq f g).1 (hp.trans he.symm)).trans (site_outer e i))
    · exact h₄ e e' i i' (singleton_injective ((site_outer e i).symm.trans
        (((toSite_eq f g).1 (he.trans he'.symm)).trans (site_outer e' i'))))

open Classical in
/-- The product over the coupons is that of the formula, zero unless the indices fit. -/
theorem finprod_entry (a : EndColouring M) (b : EndColouring N) (c : Indices K) :
    ∏ᶠ q, (dualGraph d).entry q (fun h => endIndex d a b c h.1) =
      (∏ᶠ t : SurfaceCell K, triangleCoupon (ends M N f g) c.1 t) *
      (∏ᶠ q : Pair K, strandCoupon q.1.1.1.label (c.1 q.1.1) (c.1 q.1.2)) *
      (∏ᶠ q : OutPair K N g, strandCoupon q.1.2.1.label (c.1 q.1.2) (b.1 q.1.1)) *
      (∏ᶠ e : LineCell K, lineCoupon d c.1 e (c.2 e 0) (c.2 e 1)) *
      if Fits f g a b c then 1 else 0 := by
  have := Fintype.ofFinite (SurfaceCell K)
  have := Fintype.ofFinite (Site K M N f g)
  have hs : ∏ᶠ r : Site K M N f g, siteEntry d r (fun h => endIndex d a b c h.1) =
      (∏ᶠ q : Pair K, strandCoupon q.1.1.1.label (c.1 q.1.1) (c.1 q.1.2)) *
      (∏ᶠ q : OutPair K N g, strandCoupon q.1.2.1.label (c.1 q.1.2) (b.1 q.1.1)) *
      (∏ᶠ e : LineCell K, lineCoupon d c.1 e (c.2 e 0) (c.2 e 1)) *
      if Fits f g a b c then 1 else 0 := by
    have h₁ := finprod_fiber (fun q : Pair K => toSite f g (flag q.1.1 : End K M N))
      fun q => strandCoupon q.1.1.1.label (c.1 q.1.1) (c.1 q.1.2)
    have h₂ := finprod_fiber (fun q : OutPair K N g => toSite f g (flag q.1.2 : End K M N))
      fun q => strandCoupon q.1.2.1.label (c.1 q.1.2) (b.1 q.1.1)
    have h₃ := finprod_fiber (fun e : LineCell K => toSite f g (inner e 0 : End K M N))
      fun e => lineCoupon d c.1 e (c.2 e 0) (c.2 e 1)
    have h₄ : ∏ᶠ r : Site K M N f g,
        (if GoesOn r (fun h => endIndex d a b c h.1) then (1 : k) else 0) =
          if Fits f g a b c then 1 else 0 := by
      rw [finprod_eq_prod_of_fintype]
      by_cases h : Fits f g a b c
      · rw [if_pos h]
        exact prod_eq_one fun r _ => if_pos ((forall_goesOn_iff d a b c).2 h r)
      · obtain ⟨r, hr⟩ := not_forall.1 (mt (forall_goesOn_iff d a b c).1 h)
        rw [if_neg h]
        exact prod_eq_zero (mem_univ r) (if_neg hr)
    rw [← h₁, ← h₂, ← h₃, ← h₄, ← finprod_mul_distrib (Set.toFinite _) (Set.toFinite _),
      ← finprod_mul_distrib (Set.toFinite _) (Set.toFinite _),
      ← finprod_mul_distrib (Set.toFinite _) (Set.toFinite _)]
    rfl
  have h : ∏ᶠ q, (dualGraph d).entry q (fun h => endIndex d a b c h.1) =
      (∏ᶠ t : SurfaceCell K, triangleCoupon (ends M N f g) c.1 t) *
        ∏ᶠ r : Site K M N f g, siteEntry d r (fun h => endIndex d a b c h.1) := by
    let _ : Fintype (dualGraph d).Coupon := instFintypeSum (SurfaceCell K) (Site K M N f g)
    rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
    exact Fintype.prod_sum_type fun q : SurfaceCell K ⊕ Site K M N f g =>
      (dualGraph d).entry q fun h => endIndex d a b c h.1
  rw [h, hs]
  simp only [mul_assoc]

end DualGraph

open Classical in
/-- **The value of a decorated complex is the Reshetikhin–Turaev value of its dual ribbon graph**,
times the factor of the regions. -/
theorem contraction_apply_single (a : EndColouring M) (b : EndColouring N) :
    value.contraction d (Pi.single a 1) b = regionFactor K (ends M N f g) *
      matrix (eval (Iso.refl (𝟭 (FGModuleCat k))) (dualGraph d).diagram)
        (index (outIndex d b) (dualGraph d).outs) (index (inIndex d a) (dualGraph d).ins) := by
  have := finite_endColouring M
  let _ := Fintype.ofFinite (EndColouring M)
  have h (A : Matrix (EndColouring N) (EndColouring M) k) : A.mulVecLin (Pi.single a 1) b = A b a :=
    congrFun (Matrix.mulVec_single_one A a) b
  refine (h _).trans (congrArg (regionFactor K (ends M N f g) * ·) ?_)
  rw [CouponGraph.matrix_eval_diagram, ← finsum_eq_of_bijective _ (bijective_endIndex d a b)
    fun c => (finprod_entry d a b c).symm]
  refine (finsum_subtype_eq_finsum_cond (Fits f g a b) (f := fun c : Indices K =>
    (∏ᶠ t : SurfaceCell K, triangleCoupon (ends M N f g) c.1 t) *
      (∏ᶠ q : Pair K, strandCoupon q.1.1.1.label (c.1 q.1.1) (c.1 q.1.2)) *
      (∏ᶠ q : OutPair K N g, strandCoupon q.1.2.1.label (c.1 q.1.2) (b.1 q.1.1)) *
      ∏ᶠ e : LineCell K, lineCoupon d c.1 e (c.2 e 0) (c.2 e 1))).trans
    (finsum_congr fun c => (finsum_eq_if).trans ?_)
  rw [mul_ite, mul_one, mul_zero]

theorem bijective_inIndex :
    Function.Bijective fun a : EndColouring M =>
      (index (inIndex d a) (dualGraph d).ins : Index (dualGraph d).source) := by
  let _ := Fintype.ofFinite (dualGraph d).In
  refine (bijective_index (CouponGraph.nodup_list _) CouponGraph.mem_list).comp
    (⟨fun a a' h => ?_, fun x => ?_⟩ : Function.Bijective (inIndex d))
  · exact Prod.ext (funext fun s => congrFun h (.inl s)) (funext fun p => congrFun h (.inr p))
  · exact ⟨(fun s => x (.inl s), fun p => x (.inr p)), funext fun i => by cases i <;> rfl⟩

theorem bijective_outIndex :
    Function.Bijective fun b : EndColouring N =>
      (index (outIndex d b) (dualGraph d).outs : Index (dualGraph d).target) := by
  let _ := Fintype.ofFinite (dualGraph d).Out
  refine (bijective_index (CouponGraph.nodup_list _) CouponGraph.mem_list).comp
    (⟨fun a a' h => ?_, fun x => ?_⟩ : Function.Bijective (outIndex d))
  · exact Prod.ext (funext fun s => congrFun h (.inl s)) (funext fun p => congrFun h (.inr p))
  · exact ⟨(fun s => x (.inl s), fun p => x (.inr p)), funext fun i => by cases i <;> rfl⟩

open Classical in
/-- **The value of a decorated complex is the Reshetikhin–Turaev value of its dual ribbon graph**,
times the factor of the regions, under the isomorphisms of the spaces of the ends that take basis
vectors to basis vectors. -/
theorem exists_contraction_eq_eval :
    ∃ (S : (EndColouring M → k) ≃ₗ[k] (obj (dualGraph d).source : FGModuleCat k))
      (T : (EndColouring N → k) ≃ₗ[k] (obj (dualGraph d).target : FGModuleCat k)),
      (∀ a, S (Pi.single a 1) = basis _ (index (inIndex d a) (dualGraph d).ins)) ∧
      (∀ b, T (Pi.single b 1) = basis _ (index (outIndex d b) (dualGraph d).outs)) ∧
      ∀ v, T (value.contraction d v) = regionFactor K (ends M N f g) •
        (eval (Iso.refl (𝟭 (FGModuleCat k))) (dualGraph d).diagram).hom.hom (S v) := by
  have := finite_endColouring M
  have := finite_endColouring N
  let _ := Fintype.ofFinite (EndColouring M)
  let _ := Fintype.ofFinite (EndColouring N)
  let e := Equiv.ofBijective _ (bijective_inIndex d)
  let e' := Equiv.ofBijective _ (bijective_outIndex d)
  let S := (Pi.basisFun k (EndColouring M)).equiv (basis (dualGraph d).source) e
  let T := (Pi.basisFun k (EndColouring N)).equiv (basis (dualGraph d).target) e'
  have hS (a : EndColouring M) : S (Pi.single a 1) = basis _ (e a) := by
    rw [← Pi.basisFun_apply]
    exact Module.Basis.equiv_apply ..
  have hT (b : EndColouring N) : T (Pi.single b 1) = basis _ (e' b) := by
    rw [← Pi.basisFun_apply]
    exact Module.Basis.equiv_apply ..
  have hT' (w : EndColouring N → k) (b : EndColouring N) :
      (basis (dualGraph d).target).repr (T w) (e' b) = w b := by
    refine (DFunLike.congr_fun ((basis (dualGraph d).target).repr.apply_symm_apply
      (Finsupp.domLCongr (R := k) e' ((Pi.basisFun k (EndColouring N)).repr w))) (e' b)).trans ?_
    simp [Finsupp.domLCongr_apply]
  let F : (obj (dualGraph d).source : FGModuleCat k) →ₗ[k]
      (obj (dualGraph d).target : FGModuleCat k) :=
    (eval (Iso.refl (𝟭 (FGModuleCat k))) (dualGraph d).diagram).hom.hom
  suffices h : T.toLinearMap ∘ₗ value.contraction d =
      regionFactor K (ends M N f g) • F ∘ₗ S.toLinearMap from
    ⟨S, T, hS, hT, LinearMap.congr_fun h⟩
  refine (Pi.basisFun k (EndColouring M)).ext fun a =>
    (basis (dualGraph d).target).ext_elem fun j => ?_
  obtain ⟨b, rfl⟩ := e'.surjective j
  rw [Pi.basisFun_apply]
  refine (hT' _ b).trans ((contraction_apply_single d a b).trans ?_)
  have h : (basis (dualGraph d).target).repr
      ((eval (Iso.refl (𝟭 (FGModuleCat k))) (dualGraph d).diagram).hom.hom (S (Pi.single a 1)))
      (e' b) = matrix (eval (Iso.refl (𝟭 (FGModuleCat k))) (dualGraph d).diagram) (e' b) (e a) := by
    rw [hS]
    exact (LinearMap.toMatrix_apply ..).symm
  refine (congrArg (regionFactor K (ends M N f g) * ·) h.symm).trans ?_
  exact (DFunLike.congr_fun (map_smul (basis (dualGraph d).target).repr
    (regionFactor K (ends M N f g)) _) (e' b)).symm

open Classical in
/-- **The value of a decorated bordism is the Reshetikhin–Turaev value of its dual ribbon graph**,
times the factor of the regions, under the isomorphisms of the spaces of the ends that take basis
vectors to basis vectors. -/
theorem exists_value_eq_eval {X Y : DefectObj (eulerRTData k)} {W : DefectBordism X Y}
    {μ : EndFraming X.complex} {ν : EndFraming Y.complex}
    (d : Framing W.complex W.inMap W.outMap μ ν) :
    ∃ (S : (EndColouring X.complex → k) ≃ₗ[k] (obj (dualGraph d).source : FGModuleCat k))
      (T : (EndColouring Y.complex → k) ≃ₗ[k] (obj (dualGraph d).target : FGModuleCat k)),
      (∀ a, S (Pi.single a 1) = basis _ (index (inIndex d a) (dualGraph d).ins)) ∧
      (∀ b, T (Pi.single b 1) = basis _ (index (outIndex d b) (dualGraph d).outs)) ∧
      ∀ v, T (value d v) = regionFactor W.complex (ends X.complex Y.complex W.inMap W.outMap) •
        (eval (Iso.refl (𝟭 (FGModuleCat k))) (dualGraph d).diagram).hom.hom (S v) :=
  exists_contraction_eq_eval d

end DefectTQFT.Ribbonisation
