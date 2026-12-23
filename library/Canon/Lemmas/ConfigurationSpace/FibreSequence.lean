import Canon.Lemmas.ConfigurationSpace.Asphericity
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Forgetting the last point, on fundamental groups

For a configuration `q` of `n` points and a further point, the loops of the further point in the
complement of `q` give the kernel of forgetting the last point, and injectively: a null homotopy
of the first points is followed by the last one, and every null homotopy of the constant loop of
the first points is itself null homotopic, the second homotopy group being trivial.

## Main definitions

* `ConfigurationSpace.Fibre q`: the plane without the points of `q`.
* `ConfigurationSpace.insertLast q`: the inclusion of the fibre.

## Main results

* `ConfigurationSpace.map_insertLast_injective`: injectivity.
* `ConfigurationSpace.mem_range_of_map_init_eq_one`: the kernel is the image.
-/

open Set
open scoped unitInterval Topology Topology.Homotopy

namespace ConfigurationSpace

variable {n : ℕ}

/-- The plane without the points of a configuration. -/
abbrev Fibre (q : Tuples n) : Type := {w : ℂ // ∀ k, w ≠ q.1 k}

/-- The configurations over `q`. -/
def insertLast (q : Tuples n) : C(Fibre q, Tuples (n + 1)) :=
  ⟨fun w => snoc q w.1 w.2, continuous_snoc continuous_const continuous_subtype_val _⟩

/-- The first points of a configuration over `q`. -/
theorem initMap_insertLast (q : Tuples n) (w : Fibre q) : initMap n (insertLast q w) = q :=
  Subtype.ext (Fin.init_snoc (α := fun _ => ℂ) _ _)

/-- The last point of a configuration over `q`. -/
theorem insertLast_last (q : Tuples n) (w : Fibre q) :
    (insertLast q w).1 (Fin.last n) = w.1 :=
  Fin.snoc_last (α := fun _ => ℂ) _ _

/-- The edge of the square as the boundary of the cube with two coordinates. -/
theorem mem_boundary_two {v : Fin 2 → I} :
    v ∈ Cube.boundary (Fin 2) ↔ (v 0 = 0 ∨ v 0 = 1) ∨ (v 1 = 0 ∨ v 1 = 1) := by
  refine ⟨fun ⟨i, hi⟩ => ?_, fun h => h.elim (fun h => ⟨0, h⟩) (fun h => ⟨1, h⟩)⟩
  fin_cases i
  exacts [Or.inl hi, Or.inr hi]

/-- **Injectivity.** A loop in the fibre that is null homotopic among the configurations is null
homotopic in the fibre. -/
theorem map_insertLast_injective (q : Tuples n) (w : Fibre q) :
    Function.Injective (FundamentalGroup.map (insertLast q) w) := by
  refine (injective_iff_map_eq_one _).2 fun p => ?_
  induction p using Path.Homotopic.Quotient.ind with
  | mk γ =>
  intro hp
  obtain ⟨G⟩ : (γ.map (insertLast q).continuous).Homotopic (Path.refl _) :=
    Path.Homotopic.Quotient.eq.1 (hp.trans (Path.Homotopic.Quotient.mk_refl _).symm)
  let bd : Set (I × I) := {p | (p.1 = 0 ∨ p.1 = 1) ∨ (p.2 = 0 ∨ p.2 = 1)}
  have hside : ∀ p ∈ bd, initMap n (G p) = q := by
    rintro ⟨s, t⟩ ((rfl | rfl) | ht)
    · rw [G.apply_zero]
      exact initMap_insertLast q (γ t)
    · rw [G.apply_one]
      exact initMap_insertLast q w
    · rw [G.eq_fst s (x := t) ht]
      exact initMap_insertLast q (γ t)
  let g : Ω^ (Fin 2) (Tuples n) q :=
    ⟨⟨fun v => initMap n (G (v 0, v 1)), (initMap n).continuous.comp (G.continuous.comp
      ((continuous_apply 0).prodMk (continuous_apply 1)))⟩,
      fun v hv => hside _ (mem_boundary_two.1 hv)⟩
  obtain ⟨K⟩ := HomotopyGroup.subsingleton_iff.1 (subsingleton_homotopyGroup (Fin 2) n q) g
  let H : C(I × (I × I), Tuples n) :=
    ⟨fun p => K (p.1, ![p.2.1, p.2.2]), K.continuous.comp (continuous_fst.prodMk
      (continuous_pi fun i => by fin_cases i <;> fun_prop))⟩
  have hH : ∀ (u : I), ∀ p ∈ bd, H (u, p) = q := fun u p hp =>
    K.eq_snd u (mem_boundary_two.2 hp)
  have hH0 : ∀ p, H (0, p) = initMap n (G p) := fun p => K.apply_zero _
  obtain ⟨W, hW0, hW, hrest⟩ := exists_transport (Y := I × I) H
    ⟨fun p => (G p).1 (Fin.last n),
      (continuous_apply _).comp (continuous_subtype_val.comp G.continuous)⟩
    fun p k => by
      rw [hH0 p]
      exact last_ne (G p) k
  have hbd : ∀ p ∈ bd, W (1, p) = (G p).1 (Fin.last n) := fun p hp =>
    hrest p (fun u => (hH u p hp).trans (hH 0 p hp).symm) 1
  refine (Path.Homotopic.Quotient.eq.2 ⟨{
    toFun := fun p => (⟨W (1, p), fun k => ?_⟩ : Fibre q)
    continuous_toFun := Continuous.subtype_mk (by fun_prop) _
    map_zero_left := fun t => ?_
    map_one_left := fun t => ?_
    prop' := fun s t ht => ?_ }⟩).trans (Path.Homotopic.Quotient.mk_refl w)
  · have := hW (1, p) k
    rwa [show H (1, p) = q from K.apply_one _] at this
  · refine Subtype.ext ((hbd (0, t) (Or.inl (Or.inl rfl))).trans ?_)
    rw [G.apply_zero]
    exact insertLast_last q (γ t)
  · refine Subtype.ext ((hbd (1, t) (Or.inl (Or.inr rfl))).trans ?_)
    rw [G.apply_one]
    exact insertLast_last q w
  · refine Subtype.ext ((hbd (s, t) (Or.inr ht)).trans ?_)
    rw [G.eq_fst s (x := t) ht]
    exact insertLast_last q (γ t)

/-- **Exactness.** A loop of configurations whose first points give a null homotopic loop is
homotopic to a loop of the last point alone. -/
theorem mem_range_of_map_init_eq_one (q : Tuples n) (w : Fibre q)
    (p : FundamentalGroup (Tuples (n + 1)) (insertLast q w))
    (hp : FundamentalGroup.map (initMap n) (insertLast q w) p = 1) :
    ∃ p', FundamentalGroup.map (insertLast q) w p' = p := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk γ =>
  obtain ⟨K⟩ : (γ.map (initMap n).continuous).Homotopic (Path.refl _) :=
    Path.Homotopic.Quotient.eq.1 (hp.trans (Path.Homotopic.Quotient.mk_refl _).symm)
  have hbase : ∀ s t : I, t = 0 ∨ t = 1 → K (s, t) = q := fun s t ht =>
    (K.eq_snd s (x := t) ht).trans (initMap_insertLast q w)
  obtain ⟨W, hW0, hW, hrest⟩ := exists_transport (Y := I) K.toContinuousMap
    ⟨fun t => (γ t).1 (Fin.last n),
      (continuous_apply _).comp (continuous_subtype_val.comp γ.continuous)⟩
    fun t k => by
      rw [show K.toContinuousMap (0, t) = initMap n (γ t) from K.apply_zero t]
      exact last_ne (γ t) k
  have hbd : ∀ (s t : I), t = 0 ∨ t = 1 → W (s, t) = w.1 := fun s t ht => by
    refine (hrest t (fun u => (hbase u t ht).trans (hbase 0 t ht).symm) s).trans ?_
    have hγ : γ t = insertLast q w := by
      rcases ht with rfl | rfl
      exacts [γ.source, γ.target]
    show (γ t).1 (Fin.last n) = _
    rw [hγ, insertLast_last]
  let δ : Path w w :=
    { toFun := fun t => ⟨W (1, t), fun k => by
        have := hW (1, t) k
        rwa [show K.toContinuousMap (1, t) = q from
          (K.apply_one t).trans (initMap_insertLast q w)] at this⟩
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      source' := Subtype.ext (hbd 1 0 (Or.inl rfl))
      target' := Subtype.ext (hbd 1 1 (Or.inr rfl)) }
  refine ⟨Path.Homotopic.Quotient.mk δ, Path.Homotopic.Quotient.eq.2 ⟨{
    toFun := fun p => snoc (K (unitInterval.symm p.1, p.2)) (W (unitInterval.symm p.1, p.2))
      fun k => hW _ k
    continuous_toFun := continuous_snoc (K.continuous.comp (by fun_prop))
      (W.continuous.comp (by fun_prop)) _
    map_zero_left := fun t => ?_
    map_one_left := fun t => ?_
    prop' := fun s t ht => ?_ }⟩⟩
  · refine Subtype.ext ?_
    show Fin.snoc (α := fun _ => ℂ) (K (unitInterval.symm 0, t)).1 (W (unitInterval.symm 0, t)) =
      Fin.snoc (α := fun _ => ℂ) q.1 (W (1, t))
    rw [unitInterval.symm_zero,
      show K (1, t) = q from (K.apply_one t).trans (initMap_insertLast q w)]
  · refine (Subtype.ext ?_).trans (snoc_init (γ t) (last_ne (γ t)))
    show Fin.snoc (α := fun _ => ℂ) (K (unitInterval.symm 1, t)).1 (W (unitInterval.symm 1, t)) =
      Fin.snoc (α := fun _ => ℂ) (init (γ t)).1 ((γ t).1 (Fin.last n))
    rw [unitInterval.symm_one, show K (0, t) = init (γ t) from K.apply_zero t, hW0 t]
    rfl
  · refine Subtype.ext ?_
    show Fin.snoc (α := fun _ => ℂ) (K (unitInterval.symm s, t)).1 (W (unitInterval.symm s, t)) =
      Fin.snoc (α := fun _ => ℂ) q.1 (δ t).1
    rw [hbase _ t ht, hbd _ t ht,
      show δ t = w by rcases ht with rfl | rfl; exacts [δ.source, δ.target]]

end ConfigurationSpace
