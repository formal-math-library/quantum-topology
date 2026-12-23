/-
The local relations of dotted cobordisms in a hole of an arc diagram: spheres and dots.
-/
import Canon.BarNatan.DottedPlanar
import Canon.Lemmas.BarNatan.DottedComp
import Canon.Lemmas.BarNatan.DottedRelations
import Canon.Lemmas.BarNatan.PlanarGenus

/-!
# Spheres and dots in a hole of an arc diagram

A dotted cobordism placed into a hole of an arc diagram, next to dotted cobordisms in the other
holes, keeps its closed components, and each of its components with boundary lies on a component
of the glued surface, which carries at least its dots.  So three of the local relations of
`Cob3Dotl` in a hole hold in the glued surface: a closed sphere without dots in a hole makes the
glued cobordism zero, a closed sphere with one dot in a hole may be removed, and a component
with two dots in a hole makes the glued cobordism zero.

## Main results

* `BarNatan.ArcDiagram.dotMap_update_addClosed`: a further closed component in a hole is a
  further closed component of the glued dotted cobordism.
* `BarNatan.ArcDiagram.le_dots_dotMap`: a component of the glued surface carries at least the
  dots of each of its pieces.
* `BarNatan.ArcDiagram.homMk_dotMap_update_sphere`,
  `BarNatan.ArcDiagram.homMk_dotMap_update_addClosed`,
  `BarNatan.ArcDiagram.homMk_dotMap_update_two_dots`: the relations in a hole.
-/

namespace BarNatan

namespace ArcDiagram

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
  {O O' : ∀ i, Smoothing (ks i)}

/-- The glued dotted cobordism depends on the closed components of the dotted cobordisms in the
holes through its own closed components only. -/
theorem dotMap_closed_congr (D : ArcDiagram ι ks k) (c : ∀ i, DottedCobordism (O i) (O' i))
    (m : ι → Multiset (ℕ × ℕ)) :
    D.dotMap (fun i => { c i with closed := m i }) = { D.dotMap c with closed := ∑ i, m i } :=
  DottedCobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl) rfl

/-- The closed components of the glued dotted cobordism, when the hole `i₀` holds `C`: those of
`C` and those of the dotted cobordisms in the other holes. -/
theorem closed_dotMap_update (D : ArcDiagram ι ks k) (c : ∀ i, DottedCobordism (O i) (O' i))
    (i₀ : ι) (C : DottedCobordism (O i₀) (O' i₀)) :
    (D.dotMap (Function.update c i₀ C)).closed =
      C.closed + ∑ i ∈ Finset.univ.erase i₀, (c i).closed := by
  change ∑ i, (Function.update c i₀ C i).closed = _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- A further closed component of the dotted cobordism in a hole is a further closed component of
the glued dotted cobordism. -/
theorem dotMap_update_addClosed (D : ArcDiagram ι ks k) (c : ∀ i, DottedCobordism (O i) (O' i))
    (i₀ : ι) (C : DottedCobordism (O i₀) (O' i₀)) (g d : ℕ) :
    D.dotMap (Function.update c i₀ (C.addClosed g d)) =
      (D.dotMap (Function.update c i₀ C)).addClosed g d := by
  have h : Function.update c i₀ (C.addClosed g d) = fun i =>
      { Function.update c i₀ C i with
        closed := (Function.update c i₀ (C.addClosed g d) i).closed } := by
    funext i
    by_cases hi : i = i₀
    · subst hi
      rw [Function.update_self, Function.update_self]
      rfl
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]
  rw [h, dotMap_closed_congr]
  refine DottedCobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl) ?_
  change ∑ i, (Function.update c i₀ (C.addClosed g d) i).closed =
    (g, d) ::ₘ (D.dotMap (Function.update c i₀ C)).closed
  have h1 := D.closed_dotMap_update c i₀ (C.addClosed g d)
  have h2 := D.closed_dotMap_update c i₀ C
  change ∑ i, (Function.update c i₀ (C.addClosed g d) i).closed = _ at h1
  rw [h1, h2]
  exact Multiset.cons_add _ _ _

/-- A component of the glued surface carries at least the dots of each component of the dotted
cobordisms in the holes that lies on it. -/
theorem le_dots_dotMap (D : ArcDiagram ι ks k) (c : ∀ i, DottedCobordism (O i) (O' i)) (i : ι)
    (p : Port (O i) (O' i)) (x : Port (D.smoothing O) (D.smoothing O'))
    (h : (D.mapGlue fun i => (c i).toCobordism).r (D.holePort O O' i p) (D.outPort O O' x)) :
    (c i).dots p ≤ (D.dotMap c).dots x := by
  change _ ≤ D.mapDots c (D.mapCls (fun i => (c i).toCobordism) (D.outPort O O' x))
  unfold mapDots
  refine le_trans ?_ (Finset.single_le_sum (f := fun i =>
    ((Finset.univ.filter fun p => D.holePort O O' i p ∈
      D.mapCls (fun i => (c i).toCobordism) (D.outPort O O' x)).image
        (c i).toCobordism.cls).sum fun r => r.sup (c i).dots)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have hp : (c i).toCobordism.cls p ∈ (Finset.univ.filter fun p => D.holePort O O' i p ∈
      D.mapCls (fun i => (c i).toCobordism) (D.outPort O O' x)).image (c i).toCobordism.cls :=
    Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (D.mem_mapCls _).2 ((D.mapGlue _).symm h)⟩, rfl⟩
  refine le_trans ?_ (Finset.single_le_sum (f := fun r : Finset (Port (O i) (O' i)) =>
    r.sup (c i).dots) (fun _ _ => Nat.zero_le _) hp)
  exact ((c i).sup_dots_cls p).ge

variable (R : Type) [CommRing R]

/-- **A sphere in a hole.**  A dotted cobordism with a closed sphere without dots, placed into a
hole of an arc diagram next to dotted cobordisms in the other holes, is glued to a dotted
cobordism that is zero in `Cob3Dotl R k`. -/
theorem homMk_dotMap_update_sphere (D : ArcDiagram ι ks k)
    (c : ∀ i, DottedCobordism (O i) (O' i)) (i₀ : ι) (C : DottedCobordism (O i₀) (O' i₀))
    (h : (0, 0) ∈ C.closed) :
    Cob3Dotl.homMk R (D.dotMap (Function.update c i₀ C)) = 0 := by
  refine Cob3Dotl.homMk_eq_zero_of_sphere R _ ?_
  rw [closed_dotMap_update]
  exact Multiset.mem_add.2 (Or.inl h)

/-- **A dotted sphere in a hole.**  A closed sphere with one dot may be removed from the dotted
cobordism in a hole of an arc diagram without changing the class in `Cob3Dotl R k` of the glued
dotted cobordism. -/
theorem homMk_dotMap_update_addClosed (D : ArcDiagram ι ks k)
    (c : ∀ i, DottedCobordism (O i) (O' i)) (i₀ : ι) (C : DottedCobordism (O i₀) (O' i₀)) :
    Cob3Dotl.homMk R (D.dotMap (Function.update c i₀ (C.addClosed 0 1))) =
      Cob3Dotl.homMk R (D.dotMap (Function.update c i₀ C)) := by
  rw [dotMap_update_addClosed]
  exact Cob3Dotl.homMk_addClosed_zero_one R _

/-- **Two dots in a hole.**  A dotted cobordism with a component, closed or not, that carries
more than one dot, placed into a hole of an arc diagram next to dotted cobordisms in the other
holes, is glued to a dotted cobordism that is zero in `Cob3Dotl R k`. -/
theorem homMk_dotMap_update_two_dots (D : ArcDiagram ι ks k)
    (c : ∀ i, DottedCobordism (O i) (O' i)) (i₀ : ι) (C : DottedCobordism (O i₀) (O' i₀))
    (h : (∃ p, 1 < C.dots p) ∨ ∃ e ∈ C.closed, 1 < e.2) :
    Cob3Dotl.homMk R (D.dotMap (Function.update c i₀ C)) = 0 := by
  rcases h with ⟨p, hp⟩ | ⟨e, he, h2⟩
  · obtain ⟨x, hx⟩ := D.exists_mapGlue_outPort
      (fun i => (Function.update c i₀ C i).toCobordism) (D.holePort O O' i₀ p)
    have h1 := D.le_dots_dotMap (Function.update c i₀ C) i₀ p x hx
    rw [Function.update_self] at h1
    exact Cob3Dotl.homMk_eq_zero_of_two_le_dots R _ x (le_trans hp h1)
  · refine Cob3Dotl.homMk_eq_zero_of_two_le_closed R _ e ?_ h2
    rw [closed_dotMap_update]
    exact Multiset.mem_add.2 (Or.inl he)

end ArcDiagram

end BarNatan
