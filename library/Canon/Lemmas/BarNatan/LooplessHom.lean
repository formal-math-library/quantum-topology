/-
Homogeneous dotted cobordisms between smoothings without loops.
-/
import Canon.Lemmas.BarNatan.Bend.Mirror
import Canon.BarNatan.ElementaryCobordism
import Canon.Lemmas.BarNatan.DottedDegreePart
import Canon.Lemmas.BarNatan.DottedPlanarFunctor
import Canon.Lemmas.BarNatan.DottedRepresentable
import Canon.Lemmas.BarNatan.DottedSpan

/-!
# Homogeneous dotted cobordisms between smoothings without loops

A component of a cobordism between two smoothings `A` and `B` without loops meets at least two of
the boundary points, so a cobordism without closed components has degree at most `0`, and one of
degree `0` is made of curtains over the arcs of `A`, which are the arcs of `B`.  Hence the
homogeneous morphisms of `BarNatan.Cob3Dotl R k` between `A` and `B` vanish in positive degrees,
and in degree `0` unless the arcs agree; the endomorphisms of `A` of degree `0` are the multiples of
the identity, and no two of these are equal.

## Main results

* `BarNatan.Cob3Dotl.mem_span_isDisks_of_mem_homDeg`: homogeneous morphisms are combinations of
  dotted disks of the same degree.
* `BarNatan.Cob3Dotl.eq_zero_of_mem_homDeg`, `BarNatan.Cob3Dotl.exists_eq_smul_id`: the homogeneous
  morphisms between smoothings without loops.
* `BarNatan.Cob3Dotl.eq_zero_of_smul_id_eq_zero`: the identities have no torsion.
-/

open CategoryTheory Finset

namespace BarNatan

variable {k : ℕ} {A B : Smoothing k}

namespace Cobordism

variable [IsEmpty A.Loop] [IsEmpty B.Loop]

/-- In a cobordism between two smoothings without loops, a component has weight at most `0`. -/
theorem partWeight_nonpos_of_isEmpty (C : Cobordism A B) (x : Port A B) :
    partWeight A B (C.genus x) (C.cls x) ≤ 0 := by
  rcases x with i | l | l
  · have h1 := C.one_le_circleCount_cls i
    have h2 := C.one_le_pointCount_cls_div_two i
    unfold partWeight
    omega
  · exact isEmptyElim l
  · exact isEmptyElim l

/-- A cobordism between two smoothings without loops that has no closed components has degree at
most `0`. -/
theorem degree_nonpos_of_isEmpty (C : Cobordism A B) (hc : C.closed = 0) : C.degree ≤ 0 := by
  unfold degree
  rw [hc, Multiset.map_zero, Multiset.sum_zero, add_zero]
  refine sum_nonpos fun r hr => ?_
  obtain ⟨x, -, rfl⟩ := mem_image.1 hr
  rw [sup_genus_cls]
  exact C.partWeight_nonpos_of_isEmpty x

/-- Two smoothings without loops between which there is a cobordism of degree `0` without closed
components have the same arcs. -/
theorem pair_eq_of_degree_eq_zero (C : Cobordism A B) (hc : C.closed = 0) (hd : C.degree = 0) :
    B.pair = A.pair := by
  funext i
  unfold degree at hd
  rw [hc, Multiset.map_zero, Multiset.sum_zero, add_zero] at hd
  have h := (sum_eq_zero_iff_of_nonpos fun r hr => by
    obtain ⟨x, -, rfl⟩ := mem_image.1 hr
    rw [sup_genus_cls]
    exact C.partWeight_nonpos_of_isEmpty x).1 hd (C.cls (Sum.inl i))
      (mem_image_of_mem _ (mem_univ _))
  rw [sup_genus_cls] at h
  have h1 := C.one_le_circleCount_cls i
  have h2 := C.one_le_pointCount_cls_div_two i
  have h3 := C.even_pointCount_cls (Sum.inl i)
  unfold partWeight at h
  have h4 : pointCount (C.cls (Sum.inl i)) = 2 := by
    obtain ⟨m, hm⟩ := h3
    omega
  have h5 : ({i, A.pair i} : Finset (Fin k)) =
      univ.filter fun j : Fin k => (Sum.inl j : Port A B) ∈ C.cls (Sum.inl i) := by
    refine eq_of_subset_of_card_le (fun j hj => ?_) ?_
    · rw [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact mem_filter.2 ⟨mem_univ _, (mem_cls C).2 (C.rel.refl _)⟩
      · exact mem_filter.2 ⟨mem_univ _, (mem_cls C).2 (C.rel_pair i)⟩
    · rw [card_pair fun h => A.pair_ne i h.symm]
      exact h4.le
  have h6 : B.pair i ∈ ({i, A.pair i} : Finset (Fin k)) := by
    rw [h5]
    exact mem_filter.2 ⟨mem_univ _, (mem_cls C).2 (C.rel_pair' i)⟩
  rw [mem_insert, mem_singleton] at h6
  exact h6.resolve_left (B.pair_ne i)

end Cobordism

namespace Cob3Dotl

variable (R : Type) [CommRing R] {O O' : Smoothing k}

/-- A homogeneous morphism of `Cob3Dotl R k` of degree `d` is a combination of dotted cobordisms of
degree `d` all of whose components are disks that carry at most one dot. -/
theorem mem_span_isDisks_of_mem_homDeg {d : ℤ} {f : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O'}
    (hf : f ∈ homDeg R O O' d) : f ∈ Submodule.span R
      {f | ∃ C : DottedCobordism O O', C.IsDisks ∧ C.degree = d ∧ f = Cob3Dotl.homMk R C} := by
  have h := Submodule.mem_map_of_mem (f := degPart R d) (mem_span_isDisks R f)
  rw [Submodule.map_span, degPart_of_mem R hf] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨_, ⟨C, hC, rfl⟩, rfl⟩
  by_cases hd : C.degree = d
  · rw [degPart_of_mem R (hd ▸ homMk_mem_homDeg R C)]
    exact Submodule.subset_span ⟨C, hC, hd, rfl⟩
  · rw [degPart_of_mem_of_ne R (homMk_mem_homDeg R C) hd]
    exact zero_mem _

/-- Between two smoothings without loops there are no nonzero morphisms of positive degree, and
none of degree `0` when their arcs differ. -/
theorem eq_zero_of_mem_homDeg [IsEmpty A.Loop] [IsEmpty B.Loop] {d : ℤ}
    (hd : 0 ≤ d) (h : d = 0 → B.pair ≠ A.pair) {f : Cob3Dotl.of R A ⟶ Cob3Dotl.of R B}
    (hf : f ∈ homDeg R A B d) : f = 0 := by
  have h1 := mem_span_isDisks_of_mem_homDeg R hf
  have h2 : {f | ∃ C : DottedCobordism A B, C.IsDisks ∧ C.degree = d ∧ f = Cob3Dotl.homMk R C} =
      (∅ : Set (Cob3Dotl.of R A ⟶ Cob3Dotl.of R B)) := by
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro _ ⟨C, hC, rfl, -⟩
    have hc : (C.weigh 1).closed = 0 := Multiset.map_eq_zero.2 hC.1
    have h0 : C.degree = 0 := ((C.weigh 1).degree_nonpos_of_isEmpty hc).antisymm hd
    exact h h0 ((C.weigh 1).pair_eq_of_degree_eq_zero hc h0)
  rw [h2, Submodule.span_empty] at h1
  exact (Submodule.mem_bot R).1 h1

/-- The endomorphisms of degree `0` of a smoothing without loops are the multiples of the
identity. -/
theorem exists_eq_smul_id [IsEmpty A.Loop] {f : Cob3Dotl.of R A ⟶ Cob3Dotl.of R A}
    (hf : f ∈ homDeg R A A 0) : ∃ r : R, r • 𝟙 (Cob3Dotl.of R A) = f := by
  refine Submodule.mem_span_singleton.1
    (Submodule.span_mono ?_ (mem_span_isDisks_of_mem_homDeg R hf))
  rintro _ ⟨C, hC, hd, rfl⟩
  have hc : (C.weigh 1).closed = 0 := Multiset.map_eq_zero.2 hC.1
  have h1 : C.weigh 1 = Cobordism.id A :=
    (C.weigh 1).eq_id_of_degree_eq_zero hd fun g hg => by simp [hc] at hg
  have h2 : ∀ x, C.genus x = 0 ∧ C.dots x = 0 := fun x => by
    have h3 : C.genus x + 1 * C.dots x = 0 := congrArg (fun E => E.genus x) h1
    omega
  have h4 : C = DottedCobordism.id A :=
    DottedCobordism.ext' (fun x y => iff_of_eq (congrArg (fun E => E.rel.r x y) h1))
      (fun x => (h2 x).1) (fun x => (h2 x).2) hC.1
  rw [Set.mem_singleton_iff, h4, homMk_id]

/-- No nonzero element of the ground ring annihilates the identity of a smoothing. -/
theorem eq_zero_of_smul_id_eq_zero (O : Smoothing k) {r : R}
    (h : r • 𝟙 (Cob3Dotl.of R O) = 0) : r = 0 := by
  let D := ArcDiagram.joining (ks := fun _ => k) (Fin.revPerm : Equiv.Perm (Fin k))
  have hD : D.IsDrawable := ArcDiagram.isDrawable_joining _ ArcDiagram.finRotate_rev_finRotate
  let Q := D.smoothing fun _ => O
  have h1 : r • 𝟙 (Cob3Dotl.of R Q) = 0 := by
    have h2 := (D.dotlMultilinear R hD (fun _ => Cob3Dotl.of R O)
      fun _ => Cob3Dotl.of R O).map_update_smul (fun _ => 𝟙 (Cob3Dotl.of R O)) 0 r (𝟙 _)
    rw [h, MultilinearMap.map_update_zero, Function.update_eq_self] at h2
    exact (congrArg (r • ·) (D.dotlMap_id R hD fun _ => Cob3Dotl.of R O).symm).trans h2.symm
  have : IsEmpty (Smoothing.circles 0).Loop := inferInstanceAs (IsEmpty (Fin 0))
  let b := dottedDisksBasis R (Smoothing.circles 0) Q
  have h2 : r • b ∅ = 0 := by
    rw [← Category.comp_id (b ∅), ← Linear.comp_smul, h1, Limits.comp_zero]
  have h3 := congrArg (fun x => b.repr x ∅) h2
  simpa using h3

end Cob3Dotl

end BarNatan
