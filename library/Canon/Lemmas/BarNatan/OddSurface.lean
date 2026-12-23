import Canon.Lemmas.BarNatan.KhovanovFunctor
import Canon.Lemmas.BarNatan.LoadMatrix
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.Tactic.IntervalCases

/-!
# Closed surfaces of odd genus modulo the local relations

Modulo the relations `S`, `T` and `4Tu` a closed surface of genus `0` is zero and one of genus `1`
is twice the empty surface.  A closed surface of genus `3` remains: in the topological field theory
of the free module on `1` and `x` with `x ^ 2 = 1` it has the value `8`, and this theory satisfies
the three relations (Bar-Natan, *Khovanov's homology for tangles and cobordisms*, Section 9.2).

## Main results

* `BarNatan.oddTheory`: the topological field theory, as a functor to integral matrices.
* `BarNatan.Cob3l.zsmul_addClosed_eq_zero_iff`: no multiple of a closed surface of odd genus
  vanishes in `Cob3l 0`.
-/

namespace BarNatan

open CategoryTheory Finset

namespace Cobordism

variable {O O' : Smoothing 0}

/-- A component has at most as many marks as ports. -/
theorem markCount_le_card (S : Finset O.Loop) (S' : Finset O'.Loop) (r : Finset (Port O O')) :
    markCount S S' r ≤ r.card := by
  rw [markCount, ← card_disjSum]
  refine card_le_card_of_injOn Sum.inr (fun x hx => ?_) Sum.inr_injective.injOn
  rcases mem_disjSum.1 hx with ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩
  · exact (mem_filter.1 hl).2
  · exact (mem_filter.1 hl).2

/-- On a cobordism made of disks and cylinders the matrix entries are Khovanov's, if the values `X`
at `0`, `1` and `2` are. -/
theorem loadEntry_eq_khovanovEntry {X : ℕ → ℤ} (hX : ∀ m ≤ 2, X m = markFactor 0 m)
    (C : Cobordism O O') (hg : ∀ x, C.genus x = 0) (hc : C.closed = 0)
    (hC : ∀ x, (C.cls x).card ≤ 2) (S : Finset O.Loop) (S' : Finset O'.Loop) :
    loadEntry X C S S' = khovanovEntry C S S' := by
  rw [loadEntry, khovanovEntry, hc, Multiset.map_zero, Multiset.map_zero]
  congr 1
  refine prod_congr rfl fun r hr => ?_
  obtain ⟨x, -, rfl⟩ := mem_image.1 hr
  rw [sup_genus_cls, hg, pow_zero, one_mul, zero_add,
    hX _ ((markCount_le_card S S' _).trans (hC x))]

/-- The component of a port is the fibre of its label. -/
theorem card_cls_le_two {L : Type*} [DecidableEq L] (C : Cobordism O O') (f : Port O O' → L)
    (hf : ∀ x y, C.rel.r x y ↔ f x = f y) (x y z : Port O O') (h : ∀ w, f w = f x → w = y ∨ w = z) :
    (C.cls x).card ≤ 2 := by
  refine (card_le_card fun w hw => ?_).trans (card_le_two (a := y) (b := z))
  rw [cls_eq_filter_of_label C f hf, mem_filter] at hw
  exact mem_insert.2 ((h w hw.2).imp_right mem_singleton.2)

/-- The components of a product cobordism are cylinders. -/
theorem card_cls_id_le_two (O : Smoothing 0) (x : Port O O) :
    ((Cobordism.id O).cls x).card ≤ 2 := by
  have h : (Cobordism.id O).cls x ∈ univ.image (Cobordism.id O).cls :=
    mem_image_of_mem _ (mem_univ x)
  rw [image_cls_id] at h
  obtain ⟨l, -, hl⟩ := mem_image.1 h
  rw [← hl]
  exact card_le_two

/-- The components of a product with a tube and two disks are cylinders and disks. -/
theorem card_cls_tube_le_two (O : Smoothing 0) (a b : Fin 4) (x : Port O (O.addLoops 4)) :
    ((Cobordism.tube O a b).cls x).card ≤ 2 := by
  rcases x with i | l | l | j
  · exact i.elim0
  · refine card_cls_le_two _ (tubeLabel O a b) (fun _ _ => Iff.rfl) _ (Sum.inr (Sum.inl l))
      (Sum.inr (Sum.inr (Sum.inl l))) ?_
    rintro (i | l' | l' | j') h
    · exact i.elim0
    all_goals simp_all [tubeLabel]
  · refine card_cls_le_two _ (tubeLabel O a b) (fun _ _ => Iff.rfl) _ (Sum.inr (Sum.inl l))
      (Sum.inr (Sum.inr (Sum.inl l))) ?_
    rintro (i | l' | l' | j') h
    · exact i.elim0
    all_goals simp_all [tubeLabel]
  · refine card_cls_le_two _ (tubeLabel O a b) (fun _ _ => Iff.rfl) _
      (Sum.inr (Sum.inr (Sum.inr (if j = b then a else j)))) (Sum.inr (Sum.inr (Sum.inr b))) ?_
    rintro (i | l' | l' | j') h
    · exact i.elim0
    · simp_all [tubeLabel]
    · simp_all [tubeLabel]
    · have h' : (if j' = b then a else j') = if j = b then a else j := by simpa [tubeLabel] using h
      by_cases hj : j' = b
      · exact Or.inr (by rw [hj])
      · rw [if_neg hj] at h'
        exact Or.inl (by rw [h'])

end Cobordism

/-- The remainder of a natural number modulo two, as an integer. -/
def parity (n : ℕ) : ℤ := (n % 2 : ℕ)

theorem parity_mul_add (m n : ℕ) :
    parity (m + 1) * parity n + parity m * parity (n + 1) = parity (m + n) := by
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;> simp [parity, Nat.add_mod, hm, hn]

theorem parity_eq_markFactor {m : ℕ} (hm : m ≤ 2) : parity m = Cobordism.markFactor 0 m := by
  interval_cases m <;> rfl

/-- The topological field theory of the free module on `1` and `x` with `x ^ 2 = 1` and the counit
`1 ↦ 0`, `x ↦ 1`: a collection of circles goes to the free module on its states, a state being the
set of its circles that carry `x`, and a cobordism to its matrix. -/
noncomputable def oddTheory : Cob3 0 ⥤ Mat ℤ where
  obj O := FintypeCat.of (Finset (Cob3.smoothing O).Loop)
  map C := fun S S' => (Cob3.cob C).loadEntry parity S S'
  map_id O := by
    refine Mat.hom_ext _ _ fun S S' => Eq.trans ?_ (Mat.id_apply ℤ _ S S').symm
    refine (Cobordism.loadEntry_eq_khovanovEntry (fun m hm => parity_eq_markFactor hm)
      (Cobordism.id (Cob3.smoothing O)) (fun _ => rfl) rfl
      (Cobordism.card_cls_id_le_two _) S S').trans ?_
    rw [Cobordism.khovanovEntry_id]
    congr
  map_comp C C' := by
    refine Mat.hom_ext _ _ fun S S' => Eq.trans ?_ (Mat.comp_apply ℤ _ _ S S').symm
    refine (Cobordism.loadEntry_comp (Cob3.cob C) (Cob3.cob C') parity_mul_add S S').trans ?_
    exact sum_congr (by ext; simp) fun _ _ => rfl

/-- The theory on the formal combinations of cobordisms. -/
noncomputable def oddFree : Free ℤ (Cob3 0) ⥤ Mat ℤ := Free.lift ℤ oddTheory

instance oddFree_additive : oddFree.Additive := Free.lift_additive ℤ oddTheory

/-- The matrix entry of a formal combination of cobordisms. -/
noncomputable def oddEntry {O O' : Smoothing 0} (S : Finset O.Loop) (S' : Finset O'.Loop) :
    (Cob3.freeOf O ⟶ Cob3.freeOf O') →+ ℤ where
  toFun f := oddFree.map f S S'
  map_zero' := congrFun (congrFun (oddFree.map_zero (Cob3.freeOf O) (Cob3.freeOf O')) S) S'
  map_add' _ _ := congrFun (congrFun oddFree.map_add S) S'

theorem oddEntry_freeMk {O O' : Smoothing 0} (C : Cobordism O O') (S : Finset O.Loop)
    (S' : Finset O'.Loop) : oddEntry S S' (Cob3.freeMk C) = C.loadEntry parity S S' := by
  have h : oddFree.map (Cob3.freeMk C) = (1 : ℤ) • oddTheory.map (Cob3.homMk C) :=
    Free.lift_map_single ℤ oddTheory (Cob3.homMk C) 1
  rw [one_smul] at h
  exact congrFun (congrFun h S) S'

/-- One more closed component of genus `g` multiplies the matrix by its value. -/
theorem Cobordism.loadEntry_addClosed {O O' : Smoothing 0} (C : Cobordism O O') (g : ℕ)
    (S : Finset O.Loop) (S' : Finset O'.Loop) :
    (C.addClosed g).loadEntry parity S S' = 2 ^ g * parity g * C.loadEntry parity S S' := by
  change (∏ r ∈ univ.image C.cls, _) * ((g ::ₘ C.closed).map fun g => 2 ^ g * parity g).prod = _
  rw [Multiset.map_cons, Multiset.prod_cons, Cobordism.loadEntry]
  exact mul_left_comm _ _ _

/-- The relation `4Tu`, for the four tubes followed by a cobordism. -/
theorem Cobordism.loadEntry_fourTu {O O' : Smoothing 0} (D : Cobordism (O.addLoops 4) O')
    (S : Finset O.Loop) (S' : Finset O'.Loop) :
    ((Cobordism.tube O 0 1).comp D).loadEntry parity S S' +
        ((Cobordism.tube O 2 3).comp D).loadEntry parity S S' =
      ((Cobordism.tube O 0 2).comp D).loadEntry parity S S' +
        ((Cobordism.tube O 1 3).comp D).loadEntry parity S S' := by
  have h (a b : Fin 4) (T : Finset (O.addLoops 4).Loop) :
      (Cobordism.tube O a b).loadEntry parity S T = (Cobordism.tube O a b).khovanovEntry S T :=
    Cobordism.loadEntry_eq_khovanovEntry (fun m hm => parity_eq_markFactor hm) _ (fun _ => rfl) rfl
      (Cobordism.card_cls_tube_le_two O a b) S T
  simp only [Cobordism.loadEntry_comp _ D parity_mul_add, ← sum_add_distrib, ← add_mul, h]
  refine sum_congr rfl fun T _ => ?_
  rw [Cobordism.khovanovEntry_fourTu (Equiv.refl (O.Loop ⊕ Fin 4)) (fun a b => Cobordism.tube O a b)
    (fun a b x y => ?_) (fun _ _ _ => rfl) (fun _ _ => rfl)]
  change tubeLabel O a b x = tubeLabel O a b y ↔ _
  rw [tubeLabel_eq_inr_tubeLab, tubeLabel_eq_inr_tubeLab]
  exact Sum.inr_injective.eq_iff

/-- The theory respects the local relations. -/
theorem oddEntry_eq_zero {O O' : Smoothing 0} {x : Cob3.freeOf O ⟶ Cob3.freeOf O'}
    (hx : x ∈ localGen O O') (S : Finset O.Loop) (S' : Finset O'.Loop) : oddEntry S S' x = 0 := by
  rcases hx with ⟨C, hC, rfl⟩ | ⟨C, rfl⟩ | ⟨D, rfl⟩
  · rw [oddEntry_freeMk]
    exact mul_eq_zero_of_right _ (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨0, hC, rfl⟩))
  · rw [map_sub, map_add, oddEntry_freeMk, oddEntry_freeMk, Cobordism.loadEntry_addClosed]
    change (2 : ℤ) * _ - _ = 0
    ring
  · simp only [fourTuTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      one_smul, neg_smul, map_add, map_neg, oddEntry_freeMk]
    have := Cobordism.loadEntry_fourTu D S S'
    omega

/-- Formal combinations of cobordisms that are related by the local relations have the same
matrix. -/
theorem oddFree_map_eq_of_localRel {X Y : Free ℤ (Cob3 0)} {f g : X ⟶ Y} (h : localRel 0 f g) :
    oddFree.map f = oddFree.map g := by
  rw [← sub_eq_zero, ← Functor.map_sub]
  refine AddSubgroup.closure_induction (p := fun y _ => oddFree.map y = 0) ?_ ?_ ?_ ?_ h
  · rintro y ⟨P, P', a, x, b, hx, rfl⟩
    have h0 : oddFree.map x = 0 := Mat.hom_ext _ _ fun S S' => oddEntry_eq_zero hx S S'
    rw [Functor.map_comp, Functor.map_comp, h0, Limits.zero_comp, Limits.comp_zero]
  · exact oddFree.map_zero _ _
  · intro y z _ _ hy hz
    rw [Functor.map_add, hy, hz, add_zero]
  · intro y _ hy
    rw [Functor.map_neg, hy, neg_zero]

/-- **Closed surfaces of odd genus**: no multiple of the identity of a collection of circles
together with a closed surface of odd genus vanishes in `Cob3l 0`. -/
theorem Cob3l.zsmul_addClosed_eq_zero_iff (O : Smoothing 0) {g : ℕ} (hg : Odd g) (n : ℤ) :
    n • Cob3l.homMk ((Cobordism.id O).addClosed g) = 0 ↔ n = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
  have h1 : (Cob3l.quotient 0).map (n • Cob3.freeMk ((Cobordism.id O).addClosed g)) =
      (Cob3l.quotient 0).map 0 := by
    rw [Functor.map_zsmul, Functor.map_zero]
    exact h
  have h2 := oddFree_map_eq_of_localRel
    ((CategoryTheory.Quotient.functor_map_eq_iff (localRel 0) _ _).1 h1)
  have h3 : oddEntry ∅ ∅ (n • Cob3.freeMk ((Cobordism.id O).addClosed g)) = oddEntry ∅ ∅ 0 :=
    congrFun (congrFun h2 _) _
  have h4 : (Cobordism.id O).loadEntry parity ∅ ∅ = 1 := by
    rw [Cobordism.loadEntry_eq_khovanovEntry (fun m hm => parity_eq_markFactor hm)
      (Cobordism.id O) (fun _ => rfl) rfl (Cobordism.card_cls_id_le_two _),
      Cobordism.khovanovEntry_id, if_pos rfl]
  rw [map_zsmul, map_zero, oddEntry_freeMk, Cobordism.loadEntry_addClosed, h4, parity,
    Nat.odd_iff.1 hg] at h3
  simpa using h3

end BarNatan
