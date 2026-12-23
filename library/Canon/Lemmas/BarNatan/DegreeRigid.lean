import Canon.Lemmas.BarNatan.CompSearch
import Canon.Lemmas.BarNatan.PlanarMapLabel

/-!
# Cobordisms determined by their degree

The degree of a cobordism without closed components is twice the number of its components, minus
twice the sum of their genera, minus a number that depends on the two smoothings only
(`BarNatan.Cobordism.boundaryNum`).  A cobordism of large degree therefore has many components,
all of genus `0`, so that a few connections between its ports determine it.

* `BarNatan.Cobordism.rel_iff_of_card_le`: if every port is joined to its image under a map `r`
  of the ports, and the degree is that of a cobordism with as many components as `r` has values,
  then the components are the fibres of `r` and have genus `0`.
* `BarNatan.Cobordism.eq_of_rel_le`: a cobordism is `D` as soon as it has the connections and the
  degree of `D`.
* `BarNatan.Cobordism.eq_of_neg_one_le_degree`: between two smoothings without loops there is at
  most one cobordism of degree at least `-1` without closed components.
* `BarNatan.Cobordism.zero_mem_closed_of_degree_pos`: a cobordism of positive degree between
  smoothings without loops has a closed sphere.

The identities between composites of cobordisms that the proofs of invariance of the Khovanov
bracket need follow from these statements, the degree being additive under composition.
-/

namespace BarNatan

open Finset

variable {k : ℕ}

/-- The values of a function are as many as its fibres. -/
theorem card_image_filter_eq_card_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → β) :
    (s.image fun x => s.filter fun y => f x = f y).card = (s.image f).card := by
  rw [show (fun x => s.filter fun y => f x = f y) = (fun v => s.filter fun y => v = f y) ∘ f from
    rfl, ← image_image]
  refine card_image_of_injOn fun v hv w _ hvw => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_coe.1 hv)
  have h : x ∈ s.filter fun y => w = f y :=
    (show (s.filter fun y => f x = f y) = s.filter fun y => w = f y from hvw) ▸
      mem_filter.2 ⟨hx, rfl⟩
  exact (mem_filter.1 h).2.symm

/-- Two points have the same smaller point of their pair under an involution exactly when they form
a pair or are equal. -/
theorem min_apply_eq_iff {p : Fin k → Fin k} (hp : ∀ i, p (p i) = i) (i j : Fin k) :
    min i (p i) = min j (p j) ↔ j = i ∨ j = p i := by
  constructor
  · intro h
    rcases min_choice i (p i) with h' | h' <;> rcases min_choice j (p j) with h'' | h'' <;>
      rw [h', h''] at h
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, hp])
    · exact Or.inr h.symm
    · exact Or.inl (by rw [← hp j, ← h, hp])
  · rintro (rfl | rfl)
    · rfl
    · rw [hp, min_comm]

namespace Cobordism

variable {O O' O'' : Smoothing k}

/-- The number of circles and loops of the boundary curve of a cobordism from `O` to `O'`, plus
half the number of boundary points. -/
def boundaryNum (O O' : Smoothing k) : ℕ :=
  circleNum O O' + (Fintype.card O.Loop + Fintype.card O'.Loop) +
    (univ.filter fun i : Fin k => Even (i : ℕ)).card

/-- The degree of a cobordism without closed components, by the number of its components and their
genera. -/
theorem degree_eq_card (C : Cobordism O O') (hC : C.closed = 0) :
    C.degree = 2 * ((univ.image C.cls).card : ℤ) -
      2 * ((∑ r ∈ univ.image C.cls, r.sup C.genus : ℕ) : ℤ) - boundaryNum O O' := by
  unfold degree boundaryNum
  rw [hC, sum_partWeight_eq_circleNum, Multiset.map_zero, Multiset.sum_zero]
  push_cast
  ring

/-- The degree of a cobordism of genus `0` without closed components whose components are the sets
of ports with the same label. -/
theorem degree_eq_card_labels (C : Cobordism O O') {L : Type*} [DecidableEq L]
    (f : Port O O' → L) (hf : ∀ x y, C.rel.r x y ↔ f x = f y) (hg : ∀ x, C.genus x = 0)
    (hC : C.closed = 0) : C.degree = 2 * ((univ.image f).card : ℤ) - boundaryNum O O' := by
  have h0 : ∑ r ∈ univ.image C.cls, r.sup C.genus = 0 :=
    sum_eq_zero fun r _ => (Finset.sup_eq_bot_iff _ _).2 fun p _ => hg p
  have h1 : (univ.image C.cls).card = (univ.image f).card := by
    rw [← card_image_filter_eq_card_image univ f]
    exact congrArg (fun u => (univ.image u).card)
      (funext fun x => filter_congr fun y _ => hf x y)
  rw [C.degree_eq_card hC, h0, h1]
  simp

/-- **The components of a cobordism by its degree and some of its connections.**  If every port of
a cobordism without closed components lies on the component of its image under `r`, and the degree
is at least that of a cobordism of genus `0` with as many components as `r` has values, then the
components are the sets of ports with the same image, and their genus is `0`. -/
theorem rel_iff_of_card_le (C : Cobordism O O') (hC : C.closed = 0) (r : Port O O' → Port O O')
    (hr : ∀ x, C.rel.r x (r x))
    (hd : 2 * ((univ.image r).card : ℤ) ≤ C.degree + boundaryNum O O') :
    (∀ x y, C.rel.r x y ↔ r x = r y) ∧ ∀ x, C.genus x = 0 := by
  have himg : univ.image C.cls = (univ.image r).image C.cls := by
    rw [image_image]
    exact image_congr fun x _ => C.cls_eq_of_rel (hr x)
  have hle : (univ.image C.cls).card ≤ (univ.image r).card := himg ▸ card_image_le
  rw [C.degree_eq_card hC] at hd
  have h1 : (univ.image C.cls).card = (univ.image r).card := by omega
  have h2 : ∑ K ∈ univ.image C.cls, K.sup C.genus = 0 := by omega
  have hinj := injOn_of_card_image_eq (himg ▸ h1)
  refine ⟨fun x y => ⟨fun h => ?_, fun h => ?_⟩, fun x => ?_⟩
  · exact hinj (mem_coe.2 (mem_image_of_mem _ (mem_univ x)))
      (mem_coe.2 (mem_image_of_mem _ (mem_univ y)))
      (C.cls_eq_of_rel (C.rel.trans (C.rel.symm (hr x)) (C.rel.trans h (hr y))))
  · exact C.rel.trans (hr x) (h ▸ C.rel.symm (hr y))
  · exact (Finset.sup_eq_bot_iff _ _).1
      (sum_eq_zero_iff.1 h2 _ (mem_image_of_mem _ (mem_univ x))) x ((mem_cls C).2 (C.rel.refl x))

/-- Two cobordisms of the same degree without closed components agree if they share enough
connections. -/
theorem eq_of_card_le (C D : Cobordism O O') (hC : C.closed = 0) (hD : D.closed = 0)
    (r : Port O O' → Port O O') (hrC : ∀ x, C.rel.r x (r x)) (hrD : ∀ x, D.rel.r x (r x))
    (hdC : 2 * ((univ.image r).card : ℤ) ≤ C.degree + boundaryNum O O')
    (hdD : 2 * ((univ.image r).card : ℤ) ≤ D.degree + boundaryNum O O') : C = D := by
  obtain ⟨h1, h2⟩ := C.rel_iff_of_card_le hC r hrC hdC
  obtain ⟨h3, h4⟩ := D.rel_iff_of_card_le hD r hrD hdD
  exact ext' (fun x y => (h1 x y).trans (h3 x y).symm) (fun x => (h2 x).trans (h4 x).symm)
    (hC.trans hD.symm)

/-- **A cobordism is determined by its degree and some of its connections.**  If every component
of the cobordism `D`, of genus `0`, lies in a component of `C`, neither of them has closed
components, and the degree of `C` is at least that of `D`, then `C` is `D`. -/
theorem eq_of_rel_le (C D : Cobordism O O') (hC : C.closed = 0) (hD : D.closed = 0)
    (hg : ∀ x, D.genus x = 0) (hr : ∀ x y, D.rel.r x y → C.rel.r x y)
    (hd : D.degree ≤ C.degree) : C = D := by
  let r : Port O O' → Port O O' := fun x => (Quotient.mk D.rel x).out
  have hrD : ∀ x, D.rel.r x (r x) := fun x => D.rel.symm (Quotient.mk_out x)
  have h := D.degree_eq_card_labels r (fun x y => ⟨fun h => congrArg Quotient.out
    (Quotient.sound h), fun h => D.rel.trans (hrD x) (h ▸ D.rel.symm (hrD y))⟩) hg hD
  exact C.eq_of_card_le D hC hD r (fun x => hr _ _ (hrD x)) hrD (by omega) (by omega)

/-- Every circle through boundary points passes through one of even number. -/
theorem circleNum_le (O O' : Smoothing k) :
    circleNum O O' ≤ (univ.filter fun i : Fin k => Even (i : ℕ)).card := by
  rw [circleNum_eq, show (univ.image fun i => univ.filter (O.SameCircle O' i)) =
    (univ.filter fun i : Fin k => Even (i : ℕ)).image fun i => univ.filter (O.SameCircle O' i) from
    Subset.antisymm (fun K hK => ?_) (image_subset_image (filter_subset _ _))]
  · exact card_image_le
  obtain ⟨i, -, rfl⟩ := mem_image.1 hK
  by_cases hi : Even (i : ℕ)
  · exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ i, hi⟩)
  · refine mem_image.2 ⟨O.pair i, mem_filter.2 ⟨mem_univ _, (O.even_pair_iff i).2 hi⟩, ?_⟩
    have heq := Smoothing.sameCircle_equivalence O O'
    exact filter_congr fun j _ => ⟨heq.trans (O.sameCircle_pair O' i),
      heq.trans (heq.symm (O.sameCircle_pair O' i))⟩

/-- A point of the circle or loop through a port, the same for all ports of one circle. -/
noncomputable def circlePort (O O' : Smoothing k) : Port O O' → Port O O' :=
  Sum.map (fun i => (Quotient.mk ⟨_, Smoothing.sameCircle_equivalence O O'⟩ i).out) id

/-- The point of the circle through a port lies on its component. -/
theorem rel_circlePort (C : Cobordism O O') (x : Port O O') : C.rel.r x (circlePort O O' x) := by
  rcases x with i | l
  · exact C.rel_of_sameCircle ((Smoothing.sameCircle_equivalence O O').symm (Quotient.mk_out
      (s := ⟨_, Smoothing.sameCircle_equivalence O O'⟩) i))
  · exact C.rel.refl _

/-- The circles and loops of the boundary curve are as many as their chosen points. -/
theorem card_image_circlePort (O O' : Smoothing k) :
    (univ.image (circlePort O O')).card =
      circleNum O O' + (Fintype.card O.Loop + Fintype.card O'.Loop) := by
  have h : univ.image (circlePort O O') = (univ.image fun i : Fin k =>
      (Quotient.mk ⟨_, Smoothing.sameCircle_equivalence O O'⟩ i).out).disjSum
        (univ : Finset (O.Loop ⊕ O'.Loop)) := by
    ext x
    rcases x with x | l <;> simp [circlePort]
  rw [h, card_disjSum, card_univ, Fintype.card_sum, circleNum_eq,
    ← card_image_filter_eq_card_image]
  refine congrArg (fun u : Fin k → Finset (Fin k) => (univ.image u).card + _)
    (funext fun i => filter_congr fun j _ => ?_)
  exact ⟨fun h => Quotient.exact (s := ⟨_, Smoothing.sameCircle_equivalence O O'⟩)
    (Quotient.out_injective h), fun h => congrArg Quotient.out (Quotient.sound h)⟩

/-- Two boundary points have the same chosen point exactly when they lie on the same circle. -/
theorem circlePort_inl_eq_iff (O O' : Smoothing k) (i j : Fin k) :
    circlePort O O' (Sum.inl i) = circlePort O O' (Sum.inl j) ↔ O.SameCircle O' i j := by
  refine ⟨fun h => ?_, fun h => congrArg (fun i => Sum.inl (Quotient.out i)) (Quotient.sound h)⟩
  exact Quotient.exact (s := ⟨_, Smoothing.sameCircle_equivalence O O'⟩)
    (Quotient.out_injective (Sum.inl_injective h))

/-- There is at most one cobordism without closed components whose degree is at least that of the
cobordism made of disks, one bounded by each circle and loop of the boundary curve. -/
theorem eq_of_circleNum_le (C D : Cobordism O O') (hC : C.closed = 0) (hD : D.closed = 0)
    (hdC : ((circleNum O O' + (Fintype.card O.Loop + Fintype.card O'.Loop) : ℕ) : ℤ) ≤
      C.degree + (univ.filter fun i : Fin k => Even (i : ℕ)).card)
    (hdD : ((circleNum O O' + (Fintype.card O.Loop + Fintype.card O'.Loop) : ℕ) : ℤ) ≤
      D.degree + (univ.filter fun i : Fin k => Even (i : ℕ)).card) : C = D := by
  have h := card_image_circlePort O O'
  refine C.eq_of_card_le D hC hD _ C.rel_circlePort D.rel_circlePort ?_ ?_ <;>
    unfold boundaryNum <;> omega

/-- **Two disks joined.**  Let `p` and `q` be ports on two different circles of the boundary curve.
There is at most one cobordism without closed components that joins `p` and `q` and whose degree
is at least that of the cobordism made of a disk on each of the other circles and an annulus
bounded by these two. -/
theorem eq_of_rel_of_circleNum_le (C D : Cobordism O O') (hC : C.closed = 0) (hD : D.closed = 0)
    {p q : Port O O'} (hpq : circlePort O O' p ≠ circlePort O O' q) (hpC : C.rel.r p q)
    (hpD : D.rel.r p q)
    (hdC : ((circleNum O O' + (Fintype.card O.Loop + Fintype.card O'.Loop) : ℕ) : ℤ) ≤
      C.degree + (univ.filter fun i : Fin k => Even (i : ℕ)).card + 2)
    (hdD : ((circleNum O O' + (Fintype.card O.Loop + Fintype.card O'.Loop) : ℕ) : ℤ) ≤
      D.degree + (univ.filter fun i : Fin k => Even (i : ℕ)).card + 2) : C = D := by
  classical
  let r : Port O O' → Port O O' := fun x =>
    if circlePort O O' x = circlePort O O' p then circlePort O O' q else circlePort O O' x
  have hr : ∀ E : Cobordism O O', E.rel.r p q → ∀ x, E.rel.r x (r x) := fun E hE x => by
    change E.rel.r x (if _ then _ else _)
    split_ifs with h
    · exact E.rel.trans (h ▸ E.rel_circlePort x : E.rel.r x (circlePort O O' p))
        (E.rel.trans (E.rel.symm (E.rel_circlePort p)) (E.rel.trans hE (E.rel_circlePort q)))
    · exact E.rel_circlePort x
  have h1 : univ.image r ⊆ (univ.image (circlePort O O')).erase (circlePort O O' p) := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := mem_image.1 hy
    change (if _ then _ else _) ∈ _
    split_ifs with h
    · exact mem_erase.2 ⟨hpq.symm, mem_image_of_mem _ (mem_univ q)⟩
    · exact mem_erase.2 ⟨h, mem_image_of_mem _ (mem_univ x)⟩
  have h2 := card_le_card h1
  rw [card_erase_of_mem (mem_image_of_mem _ (mem_univ p))] at h2
  have h3 := card_pos.2 ⟨_, mem_image_of_mem (circlePort O O') (mem_univ p)⟩
  have h4 := card_image_circlePort O O'
  refine C.eq_of_card_le D hC hD r (hr C hpC) (hr D hpD) ?_ ?_ <;> unfold boundaryNum <;> omega

/-- A cobordism has at most as many components as its boundary curve has circles and loops. -/
theorem card_image_cls_le (C : Cobordism O O') : (univ.image C.cls).card ≤
    circleNum O O' + (Fintype.card O.Loop + Fintype.card O'.Loop) := by
  rw [← card_image_circlePort, show univ.image C.cls = (univ.image (circlePort O O')).image C.cls by
    rw [image_image]
    exact image_congr fun x _ => C.cls_eq_of_rel (C.rel_circlePort x)]
  exact card_image_le

/-- **Between two smoothings without loops there is at most one cobordism of degree at least `-1`
without closed components.** -/
theorem eq_of_neg_one_le_degree [IsEmpty O.Loop] [IsEmpty O'.Loop] (C D : Cobordism O O')
    (hC : C.closed = 0) (hD : D.closed = 0) (hdC : -1 ≤ C.degree) (hdD : -1 ≤ D.degree) :
    C = D := by
  have key : ∀ E : Cobordism O O', E.closed = 0 → -1 ≤ E.degree →
      ((circleNum O O' + (Fintype.card O.Loop + Fintype.card O'.Loop) : ℕ) : ℤ) ≤
        E.degree + (univ.filter fun i : Fin k => Even (i : ℕ)).card := by
    intro E hE hd
    have h1 := circleNum_le O O'
    rw [E.degree_eq_card hE] at hd ⊢
    unfold boundaryNum at hd ⊢
    simp only [Fintype.card_eq_zero] at hd ⊢
    omega
  exact C.eq_of_circleNum_le D hC hD (key C hC hdC) (key D hD hdD)

/-- A cobordism of positive degree between smoothings without loops has a closed sphere. -/
theorem zero_mem_closed_of_degree_pos [IsEmpty O.Loop] [IsEmpty O'.Loop] (C : Cobordism O O')
    (hd : 0 < C.degree) : 0 ∈ C.closed := by
  by_contra h0
  have h1 := circleNum_le O O'
  have h2 := C.card_image_cls_le
  have h3 := Multiset.sum_le_card_nsmul (C.closed.map fun g : ℕ => 2 - 2 * (g : ℤ)) 0
    fun y hy => by
      obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 hy
      have : g ≠ 0 := fun h => h0 (h ▸ hg)
      omega
  rw [smul_zero] at h3
  unfold degree at hd
  rw [sum_partWeight_eq_circleNum] at hd
  simp only [Fintype.card_eq_zero] at hd h2
  omega

/-- The number of circles of two smoothings depends on their arcs only. -/
theorem circleNum_congr {O₁ O₁' O₂ O₂' : Smoothing k} (h : ∀ q, O₁.pair q = O₂.pair q)
    (h' : ∀ q, O₁'.pair q = O₂'.pair q) : circleNum O₁ O₁' = circleNum O₂ O₂' := by
  rw [circleNum_eq, circleNum_eq]
  exact congrArg (fun u : Fin k → Finset (Fin k) => (univ.image u).card)
    (funext fun i => filter_congr fun j _ => Smoothing.sameCircle_congr h h' i j)

/-- Two smoothings with the same arcs have one circle for each arc. -/
theorem circleNum_eq_of_pair_eq (h : ∀ q, O.pair q = O'.pair q) :
    circleNum O O' = (univ.filter fun i : Fin k => Even (i : ℕ)).card := by
  let T : Smoothing k := ⟨O.pair, O.pair_pair, O.pair_ne, O.noncrossing, Fin 0⟩
  have hT : IsEmpty T.Loop := (inferInstance : IsEmpty (Fin 0))
  have h1 := circleNum_le O O'
  have h2 := (Cobordism.id T).card_image_cls_le
  have h3 := (Cobordism.id T).degree_eq_card rfl
  have h4 : circleNum T T = circleNum O O' := circleNum_congr (fun _ => rfl) h
  rw [degree_id] at h3
  unfold boundaryNum at h3
  rw [h4, Fintype.card_eq_zero] at h2 h3
  omega

/-- Between smoothings without loops, a saddle has one circle less than there are arcs. -/
theorem circleNum_add_one_eq [IsEmpty O.Loop] [IsEmpty O'.Loop] (C : Cobordism O O')
    (hC : C.closed = 0) (hd : C.degree = -1) :
    circleNum O O' + 1 = (univ.filter fun i : Fin k => Even (i : ℕ)).card := by
  have h1 := circleNum_le O O'
  have h2 := C.card_image_cls_le
  have h3 := C.degree_eq_card hC
  unfold boundaryNum at h3
  rw [Fintype.card_eq_zero, Fintype.card_eq_zero] at h2 h3
  omega

/-- **Saddles between smoothings without loops** are given by every labelling with one label less
than there are arcs. -/
theorem eq_ofLabel_of_degree (C : Cobordism O O') (hC : C.closed = 0) (hd : C.degree = -1)
    (h₀ : Fintype.card O.Loop + Fintype.card O'.Loop = 0) {L : Type} [DecidableEq L]
    (f : Port O O' → L) (h : ∀ i, f (Sum.inl i) = f (Sum.inl (O.pair i)))
    (h' : ∀ i, f (Sum.inl i) = f (Sum.inl (O'.pair i)))
    (hf : (univ.filter fun i : Fin k => Even (i : ℕ)).card ≤
      (univ.image fun i => f (Sum.inl i)).card + 1) : C = ofLabel f h h' := by
  have := Fintype.card_eq_zero_iff.1 (Nat.eq_zero_of_add_eq_zero_right h₀)
  have := Fintype.card_eq_zero_iff.1 (Nat.eq_zero_of_add_eq_zero_left h₀)
  refine eq_of_neg_one_le_degree _ _ hC rfl hd.ge ?_
  have h1 := (ofLabel f h h').degree_eq_card_labels f (fun _ _ => Iff.rfl) (fun _ => rfl) rfl
  have h2 : (univ.image fun i => f (Sum.inl i)) ⊆ univ.image f := fun x hx => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    exact mem_image_of_mem f (mem_univ _)
  have h3 := card_le_card h2
  have h4 := C.circleNum_add_one_eq hC hd
  unfold boundaryNum at h1
  omega

/-- **Saddles that create or merge a loop** are given by every labelling with as many labels as
there are arcs, as soon as they join the loop to a boundary point with the label of the loop. -/
theorem eq_ofLabel_of_rel (C : Cobordism O O') (hC : C.closed = 0) (hd : C.degree = -1)
    (h₀ : Fintype.card O.Loop + Fintype.card O'.Loop = 1) {L : Type} [DecidableEq L]
    (f : Port O O' → L) (h : ∀ i, f (Sum.inl i) = f (Sum.inl (O.pair i)))
    (h' : ∀ i, f (Sum.inl i) = f (Sum.inl (O'.pair i)))
    (hf : (univ.filter fun i : Fin k => Even (i : ℕ)).card ≤
      (univ.image fun i => f (Sum.inl i)).card) {m : O.Loop ⊕ O'.Loop} {i : Fin k}
    (hm : C.rel.r (Sum.inr m) (Sum.inl i)) (hm' : f (Sum.inr m) = f (Sum.inl i)) :
    C = ofLabel f h h' := by
  have h1 := (ofLabel f h h').degree_eq_card_labels f (fun _ _ => Iff.rfl) (fun _ => rfl) rfl
  have h2 : (univ.image fun i => f (Sum.inl i)) ⊆ univ.image f := fun x hx => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    exact mem_image_of_mem f (mem_univ _)
  have h3 := card_le_card h2
  have h4 := circleNum_le O O'
  unfold boundaryNum at h1
  refine eq_of_rel_of_circleNum_le _ _ hC rfl (p := Sum.inr m) (q := Sum.inl i)
    (fun h => nomatch h) hm hm' ?_ ?_ <;> omega

/-- A composite has no closed components if the two cobordisms have none and every loop of the
middle smoothing is joined to a port of the composite. -/
theorem closed_comp_eq_zero (C : Cobordism O O') (C' : Cobordism O' O'') (hC : C.closed = 0)
    (hC' : C'.closed = 0) (h : ∀ l : O'.Loop, ∃ x : Port O O'',
      (C.glue C').r (Sum.inr (Sum.inr (Sum.inl l))) (keepPort O' x)) :
    (C.comp C').closed = 0 := by
  have hempty : ((univ.image (C.glueCls C')).filter fun K => ∀ x, keepPort O' x ∉ K) = ∅ := by
    refine filter_eq_empty_iff.2 fun K hK hx => ?_
    obtain ⟨z, -, rfl⟩ := mem_image.1 hK
    rcases z with i | l | l | l
    · exact hx (Sum.inl i) ((mem_glueCls C C').2 ((C.glue C').refl _))
    · exact hx (Sum.inr (Sum.inl l)) ((mem_glueCls C C').2 ((C.glue C').refl _))
    · obtain ⟨x, hl⟩ := h l
      exact hx x ((mem_glueCls C C').2 hl)
    · exact hx (Sum.inr (Sum.inr l)) ((mem_glueCls C C').2 ((C.glue C').refl _))
  change C.closed + C'.closed + _ = _
  rw [hempty, hC, hC']
  simp

end Cobordism

end BarNatan
