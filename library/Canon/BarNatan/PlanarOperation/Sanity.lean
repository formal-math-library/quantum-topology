import Canon.BarNatan.PlanarOperation
import Canon.Lemmas.BarNatan.PlanarDegree
import Canon.Lemmas.BarNatan.PlanarOperation
import Canon.Lemmas.BarNatan.PlanarUnit
import Canon.Lemmas.BarNatan.PlanarOperationAssoc
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the operation of a planar arc diagram on the categories `Cob3l`

The values of `BarNatan.ArcDiagram.coblOp` on smoothings, on cobordisms and on formal combinations
of cobordisms; its uniqueness; the additivity of the degree; the relations `S` and `T` in a hole;
the radial diagrams; the associativity law for diagrams placed into the holes of a diagram; a
saddle and a backward saddle in a closed crossing; handles along a strand; closed components of
the pieces; closed arcs of the diagram.
-/

namespace BarNatan

namespace PlanarOperationSanity

open CategoryTheory ArcDiagram

section General

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}

/-- On smoothings, the operation places them into the holes of the diagram. -/
theorem coblOp_obj_of (D : ArcDiagram ι ks k) (hD : D.IsDrawable) (P : ∀ i, Smoothing (ks i)) :
    (D.coblOp hD).obj (fun i => Cob3l.of (P i)) = Cob3l.of (D.smoothing P) :=
  rfl

/-- The smoothing that the value of the operation at any family of objects is. -/
theorem coblOp_obj_smoothing (D : ArcDiagram ι ks k) (hD : D.IsDrawable) (X : ∀ i, Cob3l (ks i)) :
    ((D.coblOp hD).obj X).smoothing = D.smoothing fun i => (X i).smoothing :=
  rfl

/-- On cobordisms, the operation places them into the cylinders over the holes. -/
theorem coblOp_map_homMk (D : ArcDiagram ι ks k) (hD : D.IsDrawable) {P P' : ∀ i, Smoothing (ks i)}
    (C : ∀ i, Cobordism (P i) (P' i)) :
    (D.coblOp hD).map (X := fun i => Cob3l.of (P i)) (Y := fun i => Cob3l.of (P' i))
      (fun i => Cob3l.homMk (C i)) = Cob3l.homMk (D.map C) :=
  D.coblOp_map hD C

/-- The degree of a cobordism: its Euler characteristic minus half the number of its boundary
points.  Each component with boundary contributes its weight, and each closed component of genus
`g` contributes `2 - 2 * g`. -/
def degree {k : ℕ} {O O' : Smoothing k} (C : Cobordism O O') : ℤ :=
  ∑ K ∈ Finset.univ.image C.cls, partWeight O O' (K.sup C.genus) K +
    (C.closed.map fun g : ℕ => 2 - 2 * (g : ℤ)).sum

/-- Degrees are additive under planar operations: the operation sends cobordisms placed into the
holes to the class of the cobordism glued from them, whose degree is the sum of their degrees. -/
theorem coblOp_map_degree (D : ArcDiagram ι ks k) (hD : D.IsDrawable) {P P' : ∀ i, Smoothing (ks i)}
    (C : ∀ i, Cobordism (P i) (P' i)) :
    (D.coblOp hD).map (X := fun i => Cob3l.of (P i)) (Y := fun i => Cob3l.of (P' i))
        (fun i => Cob3l.homMk (C i)) = Cob3l.homMk (D.map C) ∧
      degree (D.map C) = ∑ i, degree (C i) :=
  ⟨D.coblOp_map hD C, D.degree_map hD C⟩

/-- The operation is additive in the morphism placed into one hole. -/
theorem coblOp_map_update_add (D : ArcDiagram ι ks k) (hD : D.IsDrawable) {X Y : ∀ i, Cob3l (ks i)}
    (f : ∀ i, X i ⟶ Y i) (i : ι) (g h : X i ⟶ Y i) :
    (D.coblOp hD).map (Function.update f i (g + h) : X ⟶ Y) =
      (D.coblOp hD).map (Function.update f i g : X ⟶ Y) +
        (D.coblOp hD).map (Function.update f i h : X ⟶ Y) :=
  D.isSlotAdditive_coblOp hD X Y f i g h

/-- The zero morphism in one hole gives the zero morphism. -/
theorem coblOp_map_update_zero (D : ArcDiagram ι ks k) (hD : D.IsDrawable) {X Y : ∀ i, Cob3l (ks i)}
    (f : ∀ i, X i ⟶ Y i) (i : ι) :
    (D.coblOp hD).map (Function.update f i 0 : X ⟶ Y) = 0 :=
  (D.isSlotAdditive_coblOp hD).map_update_zero f i

/-- The operation is the only functor, additive in each hole, with these values on smoothings
and on cobordisms. -/
theorem coblOp_unique (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (F : (∀ i, Cob3l (ks i)) ⥤ Cob3l k) (hF : IsSlotAdditive F)
    (hobj : ∀ X : ∀ i, Cob3l (ks i), F.obj X = Cob3l.of (D.smoothing fun i => (X i).smoothing))
    (hmap : ∀ (P P' : ∀ i, Smoothing (ks i)) (C : ∀ i, Cobordism (P i) (P' i)),
      F.map (X := fun i => Cob3l.of (P i)) (Y := fun i => Cob3l.of (P' i))
        (fun i => Cob3l.homMk (C i)) =
        eqToHom (hobj _) ≫ Cob3l.homMk (D.map C) ≫ eqToHom (hobj _).symm) :
    F = D.coblOp hD :=
  (show F = D.cobLift hD from
    multiLift_unique (fun i => localRel (ks i)) (D.cobQuot hD) (D.killsRel_cobQuot hD) F hF hobj
      fun P P' C => hmap P P' C).trans (D.coblOp_eq_cobLift hD).symm

/-- The relation `S` in a hole: a cobordism with a closed sphere, placed into a hole, gives
zero. -/
theorem coblOp_map_sphere (D : ArcDiagram ι ks k) (hD : D.IsDrawable) {P P' : ∀ i, Smoothing (ks i)}
    (C : ∀ i, Cobordism (P i) (P' i)) (i₀ : ι) (h : 0 ∈ (C i₀).closed) :
    (D.coblOp hD).map (X := fun i => Cob3l.of (P i)) (Y := fun i => Cob3l.of (P' i))
      (fun i => Cob3l.homMk (C i)) = 0 :=
  (D.coblOp_map hD C).trans (Cob3l.homMk_eq_zero_of_sphere _ (D.zero_mem_closed_map C i₀ h))

/-- The relation `T` in a hole: a closed torus next to a cobordism in a hole doubles the
result. -/
theorem coblOp_map_torus (D : ArcDiagram ι ks k) (hD : D.IsDrawable) {P P' : ∀ i, Smoothing (ks i)}
    (C : ∀ i, Cobordism (P i) (P' i)) (i₀ : ι) (C₀ : Cobordism (P i₀) (P' i₀)) :
    (D.coblOp hD).map (X := fun i => Cob3l.of (P i)) (Y := fun i => Cob3l.of (P' i))
      (fun i => Cob3l.homMk (Function.update C i₀ (C₀.addClosed 1) i)) =
      2 • (D.coblOp hD).map (X := fun i => Cob3l.of (P i)) (Y := fun i => Cob3l.of (P' i))
        (fun i => Cob3l.homMk (Function.update C i₀ C₀ i)) :=
  (D.coblOp_map hD _).trans ((congrArg Cob3l.homMk (D.map_update_addClosed C i₀ C₀ 1)).trans
    ((Cob3l.homMk_addClosed_one _).trans ((two_nsmul _).symm.trans
      (congrArg (fun m => 2 • m) (D.coblOp_map hD _).symm))))

/-- Placing cobordisms into the holes commutes with vertical composition, in `Cob3l`. -/
theorem homMk_map_comp (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {P P' P'' : ∀ i, Smoothing (ks i)} (C : ∀ i, Cobordism (P i) (P' i))
    (C' : ∀ i, Cobordism (P' i) (P'' i)) :
    Cob3l.homMk (D.map fun i => (C i).comp (C' i)) =
      Cob3l.homMk (D.map C) ≫ Cob3l.homMk (D.map C') := by
  rw [← D.coblOp_map hD C, ← D.coblOp_map hD C', ← D.coblOp_map hD]
  have h : (fun i => Cob3l.homMk ((C i).comp (C' i))) =
      fun i => Cob3l.homMk (C i) ≫ Cob3l.homMk (C' i) :=
    funext fun i => (Cob3l.homMk_comp (C i) (C' i)).symm
  rw [h]
  exact (D.coblOp hD).map_comp (X := fun i => Cob3l.of (P i)) (Y := fun i => Cob3l.of (P' i))
    (Z := fun i => Cob3l.of (P'' i)) (fun i => Cob3l.homMk (C i)) (fun i => Cob3l.homMk (C' i))

/-- The radial diagram acts as the identity, up to the renaming of the loops: its operation is
naturally isomorphic to the identity on smoothings and cobordisms. -/
theorem coblOp_radial (k : ℕ) (h : (radial k).IsDrawable) :
    ∃ θ : ∀ O : Smoothing k, ((radial k).coblOp h).obj (fun _ => Cob3l.of O) ≅ Cob3l.of O,
      ∀ (O O' : Smoothing k) (C : Cobordism O O'),
        ((radial k).coblOp h).map (X := fun _ => Cob3l.of O) (Y := fun _ => Cob3l.of O')
          (fun _ => Cob3l.homMk C) ≫ (θ O').hom = (θ O).hom ≫ Cob3l.homMk C := by
  obtain ⟨ρ, ρ', h₁, h₂, h₃⟩ := exists_radial_map_iso k
  refine ⟨fun O => ⟨Cob3l.homMk (ρ O), Cob3l.homMk (ρ' O), ?_, ?_⟩, fun O O' C => ?_⟩
  · exact (Cob3l.homMk_comp _ _).trans ((congrArg Cob3l.homMk (h₁ O)).trans (Cob3l.homMk_id _))
  · exact (Cob3l.homMk_comp _ _).trans ((congrArg Cob3l.homMk (h₂ O)).trans (Cob3l.homMk_id _))
  · refine (congrArg (· ≫ Cob3l.homMk (ρ O')) ((radial k).coblOp_map h fun _ => C)).trans ?_
    exact (Cob3l.homMk_comp _ _).trans ((congrArg Cob3l.homMk (h₃ O O' C).symm).trans
      (Cob3l.homMk_comp _ _).symm)

/-- The operation is not additive in the family as a whole: multiplying the morphism in every
hole by `2` multiplies the result by `2` for each hole. -/
theorem coblOp_map_two_zsmul (D : ArcDiagram ι ks k) (hD : D.IsDrawable) {X Y : ∀ i, Cob3l (ks i)}
    (f : ∀ i, X i ⟶ Y i) :
    (D.coblOp hD).map (fun i => (2 : ℤ) • f i : X ⟶ Y) =
      (2 : ℤ) ^ Fintype.card ι • (D.coblOp hD).map (f : X ⟶ Y) := by
  rw [(D.isSlotAdditive_coblOp hD).map_zsmul (fun _ => (2 : ℤ)) f, Finset.prod_const,
    Finset.card_univ]

end General

section Associativity

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}

/-- The associativity law of the planar algebra of cobordisms: for planar arc diagrams `E i`
placed into the holes of a planar arc diagram `D`, placing morphisms into the holes of the `E i`
and the results into the holes of `D` is, through isomorphisms natural in all families of
morphisms, the operation of the diagram `D.subst E` obtained by the substitution. -/
theorem coblOp_subst (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (hE : ∀ i, (E i).IsDrawable)
    (h : (D.subst E).IsDrawable) :
    ∃ ψ : ∀ X : ∀ x : Σ i, κ i, Cob3l (ls x.1 x.2),
        (D.coblOp hD).obj (fun i => ((E i).coblOp (hE i)).obj fun j => X ⟨i, j⟩) ≅
          ((D.subst E).coblOp h).obj X,
      ∀ (X Y : ∀ x : Σ i, κ i, Cob3l (ls x.1 x.2)) (f : ∀ x, X x ⟶ Y x),
        (D.coblOp hD).map (X := fun i => ((E i).coblOp (hE i)).obj fun j => X ⟨i, j⟩)
            (Y := fun i => ((E i).coblOp (hE i)).obj fun j => Y ⟨i, j⟩)
            (fun i => ((E i).coblOp (hE i)).map (X := fun j => X ⟨i, j⟩)
              (Y := fun j => Y ⟨i, j⟩) fun j => f ⟨i, j⟩) ≫ (ψ Y).hom =
          (ψ X).hom ≫ ((D.subst E).coblOp h).map (f : X ⟶ Y) :=
  D.exists_coblOp_subst_iso hD E hE h

/-- The diagram obtained by the substitution of planar arc diagrams into a planar arc diagram is
planar, so that the associativity law applies to all planar arc diagrams. -/
theorem subst_isDrawable (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (hE : ∀ i, (E i).IsDrawable) :
    (D.subst E).IsDrawable :=
  hD.subst hE

end Associativity

section Examples

/-- The connected cobordism of genus `g` between two smoothings. -/
def whole {k : ℕ} (O O' : Smoothing k) (g : ℕ) : Cobordism O O' where
  rel := ⊤
  decRel := fun _ _ => isTrue trivial
  rel_pair := fun _ => trivial
  rel_pair' := fun _ => trivial
  genus := fun _ => g
  genus_congr := fun _ _ _ => rfl
  closed := 0

/-- The saddle from the `0`-smoothing to the `1`-smoothing of a crossing. -/
def saddle : Cobordism (crossingSmoothing false false) (crossingSmoothing false true) :=
  whole _ _ 0

/-- The saddle read backwards. -/
def saddleBack : Cobordism (crossingSmoothing false true) (crossingSmoothing false false) :=
  whole _ _ 0

/-- The arc diagram that closes a crossing: one hole with four marked points, no marked point on
the outer circle, and two arcs outside the hole joining the darts `0`, `1` and the darts `2`,
`3`. -/
def closure : ArcDiagram (Fin 1) (fun _ => 4) 0 where
  pair x := Sum.elim Fin.elim0 (fun y => Sum.inr ⟨y.1, ![1, 0, 3, 2] y.2⟩) x
  pair_pair := by decide
  pair_ne := by decide
  loops := 0

/-- The diagram that closes a crossing is planar. -/
theorem closure_isDrawable : closure.IsDrawable := by decide

/-- A saddle followed by the backward saddle, both placed into the closed crossing, compose in
`Cob3l 0` to the connected surface of genus `1` between the closed `0`-smoothing and itself: the
loop gets a handle. -/
theorem coblOp_closure_saddle :
    (closure.coblOp closure_isDrawable).map (X := fun _ => Cob3l.of (crossingSmoothing false false))
        (Y := fun _ => Cob3l.of (crossingSmoothing false true)) (fun _ => Cob3l.homMk saddle) ≫
      (closure.coblOp closure_isDrawable).map (X := fun _ => Cob3l.of (crossingSmoothing false true))
        (Y := fun _ => Cob3l.of (crossingSmoothing false false))
        (fun _ => Cob3l.homMk saddleBack) =
      Cob3l.homMk (whole (closure.smoothing fun _ => crossingSmoothing false false)
        (closure.smoothing fun _ => crossingSmoothing false false) 1) :=
  have h : closure.map (fun _ => saddle.comp saddleBack) = whole _ _ 1 :=
    Cobordism.ext' (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (congrArg₂ (· ≫ ·) (closure.coblOp_map closure_isDrawable fun _ => saddle)
    (closure.coblOp_map closure_isDrawable fun _ => saddleBack)).trans
    ((homMk_map_comp closure closure_isDrawable (fun _ => saddle) (fun _ => saddleBack)).symm.trans
      (congrArg Cob3l.homMk h))

/-- The saddle placed into the closed crossing is the pair of pants: the connected surface of
genus `0` between the loop of the closed `0`-smoothing and the two loops of the closed
`1`-smoothing. -/
theorem coblOp_closure_saddle_pants :
    (closure.coblOp closure_isDrawable).map (X := fun _ => Cob3l.of (crossingSmoothing false false))
        (Y := fun _ => Cob3l.of (crossingSmoothing false true)) (fun _ => Cob3l.homMk saddle) =
      Cob3l.homMk (whole (closure.smoothing fun _ => crossingSmoothing false false)
        (closure.smoothing fun _ => crossingSmoothing false true) 0) :=
  (closure.coblOp_map closure_isDrawable fun _ => saddle).trans (congrArg Cob3l.homMk
    (Cobordism.ext' (by decide +kernel) (by decide +kernel) (by decide +kernel)))

/-- The saddle has degree `-1`; placed into the closed crossing it gives the class of a cobordism
of degree `-1`, the pair of pants. -/
theorem coblOp_closure_saddle_degree :
    degree saddle = -1 ∧
      ∃ E, (closure.coblOp closure_isDrawable).map
          (X := fun _ => Cob3l.of (crossingSmoothing false false))
          (Y := fun _ => Cob3l.of (crossingSmoothing false true))
          (fun _ => Cob3l.homMk saddle) = Cob3l.homMk E ∧ degree E = -1 :=
  have h : degree saddle = -1 := by decide
  ⟨h, closure.map fun _ => saddle, closure.coblOp_map closure_isDrawable fun _ => saddle,
    ((coblOp_map_degree closure closure_isDrawable fun _ => saddle).2.trans
      (Fin.sum_univ_one _)).trans h⟩

/-- The smoothing with two boundary points: one arc. -/
def arc : Smoothing 2 := ⟨![1, 0], by decide, by decide, by decide, Fin 0⟩

/-- A strand through two holes, next to a closed arc: the outer point `q` is joined to the point
`q` of the hole `q`, and the two remaining points of the holes are joined to each other. -/
def strand : ArcDiagram (Fin 2) (fun _ => 2) 2 where
  pair x := Sum.elim (fun q => Sum.inr ⟨q, q⟩)
    (fun y => if y.1 = y.2 then Sum.inl y.1 else Sum.inr ⟨y.2, y.1⟩) x
  pair_pair := by decide
  pair_ne := by decide
  loops := 1

/-- The strand next to a closed arc is planar. -/
theorem strand_isDrawable : strand.IsDrawable := by decide

/-- The cobordism with two components: a surface of genus `g` that contains all the vertical
lines over the boundary points, and a surface of genus `0` that contains all the loops. -/
def split {k : ℕ} (O O' : Smoothing k) (g : ℕ) : Cobordism O O' where
  rel := Setoid.ker fun x : Port O O' => x.isLeft
  decRel := fun x y => inferInstanceAs (Decidable (x.isLeft = y.isLeft))
  rel_pair := fun _ => rfl
  rel_pair' := fun _ => rfl
  genus := fun x => if x.isLeft then g else 0
  genus_congr := fun x y (h : x.isLeft = y.isLeft) => by rw [h]
  closed := 0

/-- Curtains with one and with two handles placed along the strand form a curtain with three
handles, and the closed arc of the diagram gives a cylinder of genus `0` apart from it. -/
theorem coblOp_strand_handles :
    (strand.coblOp strand_isDrawable).map (X := fun _ => Cob3l.of arc) (Y := fun _ => Cob3l.of arc)
        (fun i => Cob3l.homMk (whole arc arc (i.val + 1))) =
      Cob3l.homMk (split (strand.smoothing fun _ => arc) (strand.smoothing fun _ => arc) 3) :=
  (strand.coblOp_map strand_isDrawable fun i => whole arc arc (i.val + 1)).trans (congrArg Cob3l.homMk
    (Cobordism.ext' (by decide +kernel) (by decide +kernel) (by decide +kernel)))

/-- The smoothing without boundary points and without loops. -/
def empty : Smoothing 0 :=
  ⟨fun i => i, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, Fin 0⟩

/-- The cobordism made of a connected surface of genus `0` through all the ports and of closed
components of the given genera. -/
def withClosed {k : ℕ} (O O' : Smoothing k) (c : Multiset ℕ) : Cobordism O O' where
  rel := ⊤
  decRel := fun _ _ => isTrue trivial
  rel_pair := fun _ => trivial
  rel_pair' := fun _ => trivial
  genus := fun _ => 0
  genus_congr := fun _ _ _ => rfl
  closed := c

/-- The arc diagram with two holes without marked points, and no arcs. -/
def bare : ArcDiagram (Fin 2) (fun _ => 0) 0 where
  pair x := x
  pair_pair := fun _ => rfl
  pair_ne := fun x => (Sum.elim Fin.elim0 (fun y => y.2.elim0) x : _)
  loops := 0

/-- Two holes without marked points form a planar diagram. -/
theorem bare_isDrawable : bare.IsDrawable := by decide

/-- The closed components of the result are those of the pieces: closed surfaces of genera `0`,
`5` in one hole and of genera `1`, `5` in the other give closed surfaces of genera `0`, `5`,
`1`, `5`. -/
theorem coblOp_bare_closed :
    (bare.coblOp bare_isDrawable).map (X := fun _ => Cob3l.of empty) (Y := fun _ => Cob3l.of empty)
        (fun i => Cob3l.homMk (withClosed empty empty {i.val, 5})) =
      Cob3l.homMk (withClosed (bare.smoothing fun _ => empty) (bare.smoothing fun _ => empty)
        {0, 5, 1, 5}) :=
  (bare.coblOp_map bare_isDrawable fun i => withClosed empty empty {i.val, 5}).trans
    (congrArg Cob3l.homMk
      (Cobordism.ext' (by decide +kernel) (by decide +kernel) (by decide +kernel)))

/-- The diagram without holes and without marked points that consists of `n` closed arcs. -/
def loopsOnly (n : ℕ) : ArcDiagram (Fin 0) (fun i => i.elim0) 0 where
  pair := id
  pair_pair := fun _ => rfl
  pair_ne := fun x => Sum.elim (fun q => q.elim0) (fun y => y.1.elim0) x
  loops := n

/-- Closed arcs form a planar diagram. -/
theorem loopsOnly_isDrawable (n : ℕ) : (loopsOnly n).IsDrawable :=
  (isDrawable_setLoops_iff (loopsOnly 0) n).2 (by decide)

/-- The closed arcs of the diagram are loops of the result: the operation of the diagram made of
two closed arcs gives a smoothing with two loops. -/
theorem coblOp_loopsOnly :
    Fintype.card
      (((loopsOnly 2).coblOp (loopsOnly_isDrawable 2)).obj fun i => i.elim0).smoothing.Loop = 2 := by
  decide +kernel

end Examples

end PlanarOperationSanity

end BarNatan
