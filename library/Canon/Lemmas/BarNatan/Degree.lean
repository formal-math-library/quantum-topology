/-
The degree of a cobordism, and the cobordisms of degree zero between pairings.
-/
import Canon.Lemmas.BarNatan.CompAssoc
import Canon.Lemmas.BarNatan.CompId

/-!
# The degree of a cobordism

The degree of a cobordism between two smoothings with `k` boundary points is its Euler
characteristic minus `k / 2` (Bar-Natan, *Khovanov's homology for tangles and cobordisms*,
Definition 6.2).  It is additive under composition, and the product cobordisms have degree `0`.

A cobordism of degree `0` from a smoothing without loops to itself, all of whose closed
components have genus at least two, is the product cobordism: every component that meets the
boundary has Euler characteristic at most that of a disk bounded by one circle.  This is the
counting step in the proof that pairings have no automorphisms but plus and minus the identity
(Lemma 8.6 of the same paper).

## Main definitions and results

* `BarNatan.Cobordism.degree`, `BarNatan.Cobordism.degree_comp`, `BarNatan.Cobordism.degree_id`.
* `BarNatan.Cobordism.eq_id_of_degree_eq_zero`: the cobordisms of degree `0` of a pairing.
-/

namespace BarNatan

variable {k : ℕ}

/-- On the closed curve made of two copies of a smoothing, a boundary point lies on the same
circle as itself and as the other end of its arc only. -/
theorem Smoothing.sameCircle_self_iff (T : Smoothing k) (i j : Fin k) :
    T.SameCircle T i j ↔ j = i ∨ j = T.pair i := by
  have hfix : ∀ n : ℕ, (T.turn T)^[n] i = i := fun n =>
    Function.iterate_fixed (show T.turn T i = i from T.pair_pair i) n
  constructor
  · rintro ⟨n, h | h⟩
    · exact Or.inl ((hfix n).symm.trans h).symm
    · rw [hfix] at h
      exact Or.inr h.symm
  · rintro (rfl | rfl)
    · exact ⟨j, Or.inl (hfix _)⟩
    · exact ⟨i, Or.inr (by rw [hfix])⟩

namespace Cobordism

open Finset

variable {O O' O'' : Smoothing k}

/-- The degree of a cobordism: its Euler characteristic minus half the number of its boundary
points.  A saddle has degree `-1`, a disk bounded by a loop has degree `1`, a product cobordism
has degree `0`, and a closed component of genus `g` contributes `2 - 2 * g`. -/
def degree (C : Cobordism O O') : ℤ :=
  ∑ r ∈ univ.image C.cls, partWeight O O' (r.sup C.genus) r +
    (C.closed.map fun g : ℕ => 2 - 2 * (g : ℤ)).sum

/-- A product cobordism has degree `0`. -/
theorem degree_id (O : Smoothing k) : (Cobordism.id O).degree = 0 := by
  unfold degree
  rw [sum_partWeight_id]
  rfl

/-- The weights of the components of a cobordism add up to the total mass of its ports. -/
theorem sum_partWeight_univ (C : Cobordism O O') :
    ∑ r ∈ univ.image C.cls, partWeight O O' (r.sup C.genus) r = ∑ p, C.mass p :=
  C.sum_partWeight_eq_sum_mass univ fun _ _ y _ => mem_univ y

/-- The weights of all the glued components of a stack of two cobordisms add up to the weights
of the components of the two cobordisms. -/
theorem sum_glueWeight (C : Cobordism O O') (C' : Cobordism O' O'') :
    ∑ K ∈ univ.image (C.glueCls C'), C.glueWeight C' K =
      ∑ r ∈ univ.image C.cls, partWeight O O' (r.sup C.genus) r +
        ∑ r ∈ univ.image C'.cls, partWeight O' O'' (r.sup C'.genus) r := by
  have h1 : ∑ K ∈ univ.image (C.glueCls C'), C.glueWeight C' K =
      ∑ z : Mid O O' O'', (fibreSum (lowPort O'') C.mass z + fibreSum (upPort O) C'.mass z) := by
    refine sum_image' _ fun z _ => ?_
    rw [glueWeight_eq_sum C C' _ (mem_glueCls_of_glue C C' z)]
    refine (sum_congr ?_ fun _ _ => rfl).symm
    ext w
    rw [mem_filter, glueCls_eq_iff, mem_glueCls]
    exact ⟨fun h => (C.glue C').symm h.2, fun h => ⟨mem_univ _, (C.glue C').symm h⟩⟩
  rw [h1, sum_add_distrib, sum_fibreSum, sum_fibreSum, sum_partWeight_univ, sum_partWeight_univ]
  congr 1 <;> exact sum_congr (filter_true_of_mem fun _ _ => mem_univ _) fun _ _ => rfl

/-- **The degree is additive under composition.** -/
theorem degree_comp (C : Cobordism O O') (C' : Cobordism O' O'') :
    (C.comp C').degree = C.degree + C'.degree := by
  have hkept : ∑ r ∈ univ.image (C.comp C').cls,
      partWeight O O'' (r.sup (C.comp C').genus) r =
      ∑ K ∈ (univ.image (C.glueCls C')).filter fun K => ¬ ∀ x, keepPort O' x ∉ K,
        C.glueWeight C' K := by
    rw [image_cls_comp, sum_image fun K₁ h₁ K₂ h₂ h => C.keptPorts_injOn C' h₁ h₂ h]
    refine sum_congr rfl fun K hK => ?_
    simp only [mem_image, mem_univ, true_and, mem_filter, not_forall, not_not] at hK
    obtain ⟨⟨z, rfl⟩, x, hx⟩ := hK
    have hK' : C.glueCls C' z = C.glueCls C' (keepPort O' x) :=
      (C.glueCls_eq_iff C').2 ((C.mem_glueCls C').1 hx)
    have hcls : keptPorts O' (C.glueCls C' z) = (C.comp C').cls x := by
      rw [cls_comp, hK']
      rfl
    rw [hcls, sup_genus_cls, hK']
    exact C.weight_comp C' x
  have hclosed : ((C.comp C').closed.map fun g : ℕ => 2 - 2 * (g : ℤ)).sum =
      (C.closed.map fun g : ℕ => 2 - 2 * (g : ℤ)).sum +
        (C'.closed.map fun g : ℕ => 2 - 2 * (g : ℤ)).sum +
        ∑ K ∈ (univ.image (C.glueCls C')).filter fun K => ∀ x, keepPort O' x ∉ K,
          C.glueWeight C' K := by
    change ((C.closed + C'.closed +
      ((univ.image (C.glueCls C')).filter fun K => ∀ x, keepPort O' x ∉ K).val.map
        (C.glueGenus C')).map fun g : ℕ => 2 - 2 * (g : ℤ)).sum = _
    rw [Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add,
      Multiset.map_map]
    congr 1
    refine sum_congr rfl fun K hK => ?_
    rw [mem_filter, mem_image] at hK
    obtain ⟨⟨z, -, rfl⟩, hz⟩ := hK
    have h := C.two_mul_glueGenus C' z
    have hp : pointCount (C.glueCls C' z) = 0 := by
      unfold pointCount
      rw [card_eq_zero, filter_eq_empty_iff]
      intro i _ hi
      exact hz (Sum.inl i) hi
    have he : (univ.filter fun x => keepPort O' x ∈ C.glueCls C' z) = ∅ :=
      filter_eq_empty_iff.2 fun x _ hx => hz x hx
    have hcc : circleCount O O'' (∅ : Finset (Port O O'')) = 0 := by
      unfold circleCount
      simp
    rw [hp, he, hcc] at h
    rw [Function.comp_apply]
    omega
  have hs := sum_glueWeight C C'
  have hsplit := sum_filter_add_sum_filter_not (univ.image (C.glueCls C'))
    (fun K => ∀ x, keepPort O' x ∉ K) (C.glueWeight C')
  unfold degree
  rw [hkept, hclosed]
  omega

/-- The cobordism `C` with its closed components replaced by closed components of genera `c`. -/
def withClosed (C : Cobordism O O') (c : Multiset ℕ) : Cobordism O O' :=
  { C with closed := c }

/-- Replacing the closed components by the same closed components changes nothing. -/
theorem withClosed_closed (C : Cobordism O O') : C.withClosed C.closed = C := rfl

/-- The degree of a cobordism with other closed components. -/
theorem degree_withClosed (C : Cobordism O O') (c : Multiset ℕ) :
    (C.withClosed c).degree = ∑ r ∈ univ.image C.cls, partWeight O O' (r.sup C.genus) r +
      (c.map fun g : ℕ => 2 - 2 * (g : ℤ)).sum := rfl

/-- A component through a vertical line is bounded by at least one circle. -/
theorem one_le_circleCount_cls (C : Cobordism O O') (i : Fin k) :
    1 ≤ circleCount O O' (C.cls (Sum.inl i)) := by
  have hi : i ∈ univ.filter fun j : Fin k => (Sum.inl j : Port O O') ∈ C.cls (Sum.inl i) :=
    mem_filter.2 ⟨mem_univ _, (mem_cls C).2 (C.rel.refl _)⟩
  exact (card_pos.2 ⟨_, mem_image_of_mem _ hi⟩).trans_le (Nat.le_add_right _ _)

/-- A component through a vertical line contains at least two vertical lines. -/
theorem one_le_pointCount_cls_div_two (C : Cobordism O O') (i : Fin k) :
    1 ≤ pointCount (C.cls (Sum.inl i)) / 2 := by
  have hsub : ({i, O.pair i} : Finset (Fin k)) ⊆
      univ.filter fun j : Fin k => (Sum.inl j : Port O O') ∈ C.cls (Sum.inl i) := by
    intro j hj
    rw [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact mem_filter.2 ⟨mem_univ _, (mem_cls C).2 (C.rel.refl _)⟩
    · exact mem_filter.2 ⟨mem_univ _, (mem_cls C).2 (C.rel_pair i)⟩
  have h2 := card_le_card hsub
  rw [card_pair (fun h => O.pair_ne i h.symm)] at h2
  exact (Nat.le_div_iff_mul_le (by decide)).2 h2

section Pairing

variable {T : Smoothing k}

/-- In a cobordism from a smoothing without loops to itself, a component has weight at most
`0`. -/
theorem partWeight_cls_nonpos [IsEmpty T.Loop] (C : Cobordism T T) (x : Port T T) :
    partWeight T T (C.genus x) (C.cls x) ≤ 0 := by
  rcases x with i | l | l
  · have h1 := C.one_le_circleCount_cls i
    have h2 := C.one_le_pointCount_cls_div_two i
    unfold partWeight
    omega
  · exact isEmptyElim l
  · exact isEmptyElim l

/-- In a cobordism from a smoothing without loops to itself, a component of weight `0` is a
disk bounded by one circle: a curtain over an arc. -/
theorem curtain_of_partWeight_eq_zero [IsEmpty T.Loop] (C : Cobordism T T) (i : Fin k)
    (h : partWeight T T (C.genus (Sum.inl i)) (C.cls (Sum.inl i)) = 0) :
    C.genus (Sum.inl i) = 0 ∧ ∀ j, C.rel.r (Sum.inl i) (Sum.inl j) → j = i ∨ j = T.pair i := by
  have h1 := C.one_le_circleCount_cls i
  have h2 := C.one_le_pointCount_cls_div_two i
  unfold partWeight at h
  refine ⟨by omega, fun j hj => ?_⟩
  have hc : circleCount T T (C.cls (Sum.inl i)) = 1 := by omega
  have hcard : ((univ.filter fun j : Fin k => (Sum.inl j : Port T T) ∈ C.cls (Sum.inl i)).image
      fun j => univ.filter (T.SameCircle T j)).card ≤ 1 := by
    unfold circleCount at hc
    omega
  have hi : i ∈ univ.filter fun j : Fin k => (Sum.inl j : Port T T) ∈ C.cls (Sum.inl i) :=
    mem_filter.2 ⟨mem_univ _, (mem_cls C).2 (C.rel.refl _)⟩
  have hj' : j ∈ univ.filter fun j : Fin k => (Sum.inl j : Port T T) ∈ C.cls (Sum.inl i) :=
    mem_filter.2 ⟨mem_univ _, (mem_cls C).2 hj⟩
  have heq : univ.filter (T.SameCircle T i) = univ.filter (T.SameCircle T j) :=
    card_le_one.1 hcard _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj')
  have hmem : j ∈ univ.filter (T.SameCircle T i) := by
    rw [heq]
    exact mem_filter.2 ⟨mem_univ _, (Smoothing.sameCircle_equivalence T T).refl j⟩
  exact (T.sameCircle_self_iff i j).1 (mem_filter.1 hmem).2

/-- A cobordism from a smoothing without loops to itself that has no closed components and
whose components all have weight `0` is the product cobordism. -/
theorem eq_id_of_partWeight_eq_zero [IsEmpty T.Loop] (C : Cobordism T T) (hc : C.closed = 0)
    (hw : ∀ x, partWeight T T (C.genus x) (C.cls x) = 0) : C = Cobordism.id T := by
  refine ext' (fun x y => ?_) (fun x => ?_) hc
  · rcases x with i | l | l
    · rcases y with j | m | m
      · rw [id_rel_inl_iff]
        refine ⟨(C.curtain_of_partWeight_eq_zero i (hw _)).2 j, ?_⟩
        rintro (rfl | rfl)
        · exact C.rel.refl _
        · exact C.rel_pair i
      · exact isEmptyElim m
      · exact isEmptyElim m
    · exact isEmptyElim l
    · exact isEmptyElim l
  · rcases x with i | l | l
    · exact (C.curtain_of_partWeight_eq_zero i (hw _)).1
    · exact isEmptyElim l
    · exact isEmptyElim l

/-- A cobordism of degree `0` from a smoothing without loops to itself, all of whose closed
components have genus at least `2`, is the product cobordism. -/
theorem eq_id_of_degree_eq_zero [IsEmpty T.Loop] (C : Cobordism T T) (hd : C.degree = 0)
    (hc : ∀ g ∈ C.closed, 2 ≤ g) : C = Cobordism.id T := by
  have h1 : ∑ r ∈ univ.image C.cls, partWeight T T (r.sup C.genus) r ≤ 0 :=
    sum_nonpos fun r hr => by
      obtain ⟨x, -, rfl⟩ := mem_image.1 hr
      rw [sup_genus_cls]
      exact C.partWeight_cls_nonpos x
  have h2 : (C.closed.map fun g : ℕ => 2 - 2 * (g : ℤ)).sum ≤
      Multiset.card C.closed • (-2 : ℤ) := by
    have := Multiset.sum_le_card_nsmul (C.closed.map fun g : ℕ => 2 - 2 * (g : ℤ)) (-2)
      (fun y hy => by
        obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 hy
        have := hc g hg
        omega)
    rwa [Multiset.card_map] at this
  unfold degree at hd
  have h3 : Multiset.card C.closed = 0 := by
    rw [nsmul_eq_mul] at h2
    omega
  have hclosed : C.closed = 0 := Multiset.card_eq_zero.1 h3
  rw [hclosed, Multiset.map_zero, Multiset.sum_zero, add_zero] at hd
  have h4 := (sum_eq_zero_iff_of_nonpos fun r hr => by
    obtain ⟨x, -, rfl⟩ := mem_image.1 hr
    rw [sup_genus_cls]
    exact C.partWeight_cls_nonpos x).1 hd
  refine C.eq_id_of_partWeight_eq_zero hclosed fun x => ?_
  have := h4 (C.cls x) (mem_image_of_mem _ (mem_univ x))
  rwa [sup_genus_cls] at this

end Pairing

end Cobordism

end BarNatan
