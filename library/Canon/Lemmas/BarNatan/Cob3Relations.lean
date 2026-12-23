/-
The local relations of Bar-Natan's cobordism category as rewrite lemmas.
-/
import Canon.BarNatan.Cob3
import Canon.Lemmas.BarNatan.Degree

/-!
# The local relations in `Cob³/l`

The relations `S`, `T` and `4Tu` that hold in `BarNatan.Cob3l k` by construction, in the form of
equations between the morphisms `Cob3l.homMk C`, and the fact that every morphism of `Cob3l k`
is an integral combination of cobordisms.

## Main results

* `BarNatan.Cob3l.homMk_eq_zero_of_sphere`: the relation `S`.
* `BarNatan.Cob3l.homMk_addClosed_one`: the relation `T`.
* `BarNatan.Cob3l.homMk_fourTu`: the relation `4Tu`.
* `BarNatan.Cob3l.exists_eq_sum_homMk`, `BarNatan.Cob3l.hom_induction`: the morphisms of
  `Cob3l k` are the integral combinations of cobordisms.
* `BarNatan.Cob3l.homogeneous`: the morphisms that are combinations of cobordisms of a given
  degree; they are closed under composition, the degrees adding up.
* `BarNatan.Cob3l.exists_eq_zsmul_id_of_mem_homogeneous`: a morphism of degree `0` from a
  smoothing without loops to itself is an integer multiple of the identity (the algebraic part
  of Lemma 8.6 of the source).
-/

open CategoryTheory

namespace BarNatan

namespace Cob3l

variable {k : ℕ} {O O' : Smoothing k}

/-- The functor from the `ℤ`-linear envelope of `Cob3 k` to `Cob3l k` is additive. -/
instance functor_additive : (CategoryTheory.Quotient.functor (localRel k)).Additive :=
  CategoryTheory.Quotient.functor_additive (localRel k) localRel_add

/-- A formal combination of cobordisms listed in `localGen` vanishes in `Cob3l k`. -/
theorem map_eq_zero_of_mem_localGen {x : Cob3.freeOf O ⟶ Cob3.freeOf O'}
    (hx : x ∈ localGen O O') : (CategoryTheory.Quotient.functor (localRel k)).map x = 0 := by
  have h : localRel k x 0 := by
    refine AddSubgroup.subset_closure ⟨O, O', 𝟙 _, x, 𝟙 _, hx, ?_⟩
    rw [sub_zero, Category.comp_id, Category.id_comp]
  exact (CategoryTheory.Quotient.sound (localRel k) h).trans
    ((CategoryTheory.Quotient.functor (localRel k)).map_zero _ _)

/-- The relation `S`: a cobordism with a closed sphere is zero. -/
theorem homMk_eq_zero_of_sphere (C : Cobordism O O') (h : 0 ∈ C.closed) : Cob3l.homMk C = 0 :=
  map_eq_zero_of_mem_localGen (Or.inl ⟨C, h, rfl⟩)

/-- The relation `S`: adding a closed sphere to a cobordism gives zero. -/
theorem homMk_addClosed_zero (C : Cobordism O O') : Cob3l.homMk (C.addClosed 0) = 0 :=
  homMk_eq_zero_of_sphere _ (Multiset.mem_cons_self 0 C.closed)

/-- The relation `T`: a closed torus may be traded for a factor of two. -/
theorem homMk_addClosed_one (C : Cobordism O O') :
    Cob3l.homMk (C.addClosed 1) = Cob3l.homMk C + Cob3l.homMk C := by
  have h := map_eq_zero_of_mem_localGen (k := k) (O := O) (O' := O') (Or.inr (Or.inl ⟨C, rfl⟩))
  rw [Functor.map_sub, Functor.map_add, sub_eq_zero] at h
  exact h

/-- The relation `4Tu`: for a cobordism `D` with four further loops in its bottom boundary,
joining the loops `0`, `1` or the loops `2`, `3` by a tube and capping the other two by disks
gives, in total, the same as joining the loops `0`, `2` or the loops `1`, `3`. -/
theorem homMk_fourTu (D : Cobordism (O.addLoops 4) O') :
    Cob3l.homMk ((Cobordism.tube O 0 1).comp D) + Cob3l.homMk ((Cobordism.tube O 2 3).comp D) =
      Cob3l.homMk ((Cobordism.tube O 0 2).comp D) +
        Cob3l.homMk ((Cobordism.tube O 1 3).comp D) := by
  have h := map_eq_zero_of_mem_localGen (k := k) (O := O) (O' := O') (Or.inr (Or.inr ⟨D, rfl⟩))
  simp only [fourTuTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    one_smul, neg_smul, Functor.map_add, Functor.map_neg] at h
  have h' : Cob3l.homMk ((Cobordism.tube O 0 1).comp D) +
      (Cob3l.homMk ((Cobordism.tube O 2 3).comp D) +
        (-Cob3l.homMk ((Cobordism.tube O 0 2).comp D) +
          -Cob3l.homMk ((Cobordism.tube O 1 3).comp D))) = 0 := h
  rw [← sub_eq_zero, ← h']
  abel

/-- The morphism of `Cob3l k` given by a formal combination of cobordisms. -/
theorem map_eq_sum_homMk (c : Cobordism O O' →₀ ℤ) :
    (CategoryTheory.Quotient.functor (localRel k)).map (X := Cob3.freeOf O) (Y := Cob3.freeOf O')
      c = c.sum fun C n => n • Cob3l.homMk C := by
  induction c using Finsupp.induction_linear with
  | zero =>
    rw [Finsupp.sum_zero_index]
    exact (CategoryTheory.Quotient.functor (localRel k)).map_zero _ _
  | add f g hf hg =>
    rw [Finsupp.sum_add_index' (h := fun C n => n • Cob3l.homMk C) (fun _ => zero_smul ℤ _)
      fun _ _ _ => add_smul _ _ _, ← hf, ← hg]
    exact (CategoryTheory.Quotient.functor (localRel k)).map_add
  | single C n =>
    rw [Finsupp.sum_single_index (h := fun C n => n • Cob3l.homMk C) (zero_smul ℤ _)]
    have h1 : (Finsupp.single C n : Cobordism O O' →₀ ℤ) = n • Finsupp.single C (1 : ℤ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1]
    exact (CategoryTheory.Quotient.functor (localRel k)).map_zsmul (X := Cob3.freeOf O)
      (Y := Cob3.freeOf O') (f := Cob3.freeMk C) (r := n)

/-- Every morphism of `Cob3l k` is an integral combination of cobordisms. -/
theorem exists_eq_sum_homMk (f : Cob3l.of O ⟶ Cob3l.of O') :
    ∃ c : Cobordism O O' →₀ ℤ, f = c.sum fun C n => n • Cob3l.homMk C := by
  obtain ⟨c, rfl⟩ := (CategoryTheory.Quotient.functor (localRel k)).map_surjective
    (X := Cob3.freeOf O) (Y := Cob3.freeOf O') f
  exact ⟨c, map_eq_sum_homMk c⟩

/-- To prove a property of all morphisms of `Cob3l k` between two smoothings, it suffices to
prove it for zero, for the cobordisms, for sums and for negatives. -/
theorem hom_induction {P : (Cob3l.of O ⟶ Cob3l.of O') → Prop} (zero : P 0)
    (homMk : ∀ C : Cobordism O O', P (Cob3l.homMk C))
    (add : ∀ f g, P f → P g → P (f + g)) (neg : ∀ f, P f → P (-f))
    (f : Cob3l.of O ⟶ Cob3l.of O') : P f := by
  obtain ⟨c, rfl⟩ := exists_eq_sum_homMk f
  have hsmul : ∀ (n : ℤ) (C : Cobordism O O'), P (n • Cob3l.homMk C) := by
    intro n C
    induction n using Int.induction_on with
    | zero =>
      rw [zero_smul]
      exact zero
    | succ n ih =>
      rw [add_smul, one_smul]
      exact add _ _ ih (homMk C)
    | pred n ih =>
      rw [sub_smul, one_smul, sub_eq_add_neg]
      exact add _ _ ih (neg _ (homMk C))
  induction c using Finsupp.induction_linear with
  | zero =>
    rw [Finsupp.sum_zero_index]
    exact zero
  | add f g hf hg =>
    rw [Finsupp.sum_add_index' (h := fun C n => n • Cob3l.homMk C) (fun _ => zero_smul ℤ _)
      fun _ _ _ => add_smul _ _ _]
    exact add _ _ hf hg
  | single C n =>
    rw [Finsupp.sum_single_index (h := fun C n => n • Cob3l.homMk C) (zero_smul ℤ _)]
    exact hsmul n C

/-! ### The grading -/

variable {O'' : Smoothing k}

/-- One more closed component of genus `g` on a cobordism with prescribed closed components. -/
theorem withClosed_cons (C : Cobordism O O') (g : ℕ) (c : Multiset ℕ) :
    C.withClosed (g ::ₘ c) = (C.withClosed c).addClosed g := rfl

/-- Closed tori may be traded for factors of two. -/
theorem homMk_withClosed_replicate_one_add (C : Cobordism O O') (m : ℕ) (c : Multiset ℕ) :
    Cob3l.homMk (C.withClosed (Multiset.replicate m 1 + c)) =
      (2 ^ m : ℤ) • Cob3l.homMk (C.withClosed c) := by
  induction m with
  | zero => rw [Multiset.replicate_zero, zero_add, pow_zero, one_smul]
  | succ m ih =>
    rw [Multiset.replicate_succ, Multiset.cons_add, withClosed_cons, homMk_addClosed_one, ih,
      ← add_smul]
    congr 1
    ring

/-- In `Cob3l k`, a cobordism of degree `0` from a smoothing without loops to itself is an
integer multiple of the identity: its closed spheres make it vanish, its closed tori give factors
of two, and what remains is the product cobordism. -/
theorem exists_homMk_eq_zsmul_id {T : Smoothing k} [IsEmpty T.Loop] (C : Cobordism T T)
    (hd : C.degree = 0) : ∃ n : ℤ, Cob3l.homMk C = n • 𝟙 (Cob3l.of T) := by
  by_cases h0 : 0 ∈ C.closed
  · exact ⟨0, by rw [zero_smul]; exact homMk_eq_zero_of_sphere C h0⟩
  · have hsplit : C.closed =
        Multiset.replicate (C.closed.count 1) 1 + C.closed.filter (· ≠ 1) := by
      rw [← Multiset.filter_eq', Multiset.filter_add_not]
    have hC : Cob3l.homMk C = Cob3l.homMk (C.withClosed
        (Multiset.replicate (C.closed.count 1) 1 + C.closed.filter (· ≠ 1))) := by
      rw [← hsplit, Cobordism.withClosed_closed]
    have hdeg : (C.withClosed (C.closed.filter (· ≠ 1))).degree = 0 := by
      rw [Cobordism.degree_withClosed]
      have h := hd
      unfold Cobordism.degree at h
      rw [hsplit, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
        Multiset.sum_replicate] at h
      simpa using h
    have hge : ∀ g ∈ (C.withClosed (C.closed.filter (· ≠ 1))).closed, 2 ≤ g := by
      intro g hg
      have hg' : g ∈ C.closed.filter (· ≠ 1) := hg
      rw [Multiset.mem_filter] at hg'
      have hne : g ≠ 0 := fun h => h0 (h ▸ hg'.1)
      have := hg'.2
      omega
    refine ⟨2 ^ C.closed.count 1, ?_⟩
    rw [hC, homMk_withClosed_replicate_one_add, Cobordism.eq_id_of_degree_eq_zero _ hdeg hge,
      Cob3l.homMk_id]

/-- The morphisms of `Cob3l k` from `O` to `O'` that are homogeneous of degree `d`: the integral
combinations of cobordisms of degree `d`. -/
noncomputable def homogeneous (O O' : Smoothing k) (d : ℤ) :
    AddSubgroup (Cob3l.of O ⟶ Cob3l.of O') :=
  AddSubgroup.closure {f | ∃ C : Cobordism O O', C.degree = d ∧ f = Cob3l.homMk C}

/-- A cobordism is homogeneous of its degree. -/
theorem homMk_mem_homogeneous (C : Cobordism O O') :
    Cob3l.homMk C ∈ homogeneous O O' C.degree :=
  AddSubgroup.subset_closure ⟨C, rfl, rfl⟩

/-- The identity of a smoothing is homogeneous of degree `0`. -/
theorem id_mem_homogeneous (O : Smoothing k) : 𝟙 (Cob3l.of O) ∈ homogeneous O O 0 :=
  AddSubgroup.subset_closure ⟨Cobordism.id O, Cobordism.degree_id O, (Cob3l.homMk_id O).symm⟩

/-- The composite of two homogeneous morphisms is homogeneous, and the degrees add up. -/
theorem comp_mem_homogeneous {d d' : ℤ} {f : Cob3l.of O ⟶ Cob3l.of O'}
    {g : Cob3l.of O' ⟶ Cob3l.of O''} (hf : f ∈ homogeneous O O' d)
    (hg : g ∈ homogeneous O' O'' d') : f ≫ g ∈ homogeneous O O'' (d + d') := by
  refine AddSubgroup.closure_induction (p := fun f _ => f ≫ g ∈ homogeneous O O'' (d + d'))
    ?_ ?_ ?_ ?_ hf
  · rintro f ⟨C, hC, rfl⟩
    refine AddSubgroup.closure_induction
      (p := fun g _ => Cob3l.homMk C ≫ g ∈ homogeneous O O'' (d + d')) ?_ ?_ ?_ ?_ hg
    · rintro g ⟨C', hC', rfl⟩
      rw [Cob3l.homMk_comp]
      exact AddSubgroup.subset_closure
        ⟨C.comp C', by rw [Cobordism.degree_comp, hC, hC'], rfl⟩
    · rw [Limits.comp_zero]
      exact zero_mem _
    · intro x y _ _ hx hy
      rw [Preadditive.comp_add]
      exact add_mem hx hy
    · intro x _ hx
      rw [Preadditive.comp_neg]
      exact neg_mem hx
  · rw [Limits.zero_comp]
    exact zero_mem _
  · intro x y _ _ hx hy
    rw [Preadditive.add_comp]
    exact add_mem hx hy
  · intro x _ hx
    rw [Preadditive.neg_comp]
    exact neg_mem hx

/-- **Pairings have no endomorphisms of degree `0` but the multiples of the identity**
(Bar-Natan, Lemma 8.6): in `Cob3l k`, a homogeneous morphism of degree `0` from a smoothing
without loops to itself is an integer multiple of the identity. -/
theorem exists_eq_zsmul_id_of_mem_homogeneous {T : Smoothing k} [IsEmpty T.Loop]
    {f : Cob3l.of T ⟶ Cob3l.of T} (hf : f ∈ homogeneous T T 0) :
    ∃ n : ℤ, f = n • 𝟙 (Cob3l.of T) := by
  refine AddSubgroup.closure_induction (p := fun f _ => ∃ n : ℤ, f = n • 𝟙 (Cob3l.of T))
    ?_ ?_ ?_ ?_ hf
  · rintro f ⟨C, hC, rfl⟩
    exact exists_homMk_eq_zsmul_id C hC
  · exact ⟨0, (zero_smul _ _).symm⟩
  · rintro x y _ _ ⟨n, rfl⟩ ⟨m, rfl⟩
    exact ⟨n + m, (add_smul _ _ _).symm⟩
  · rintro x _ ⟨n, rfl⟩
    exact ⟨-n, (neg_smul _ _).symm⟩

end Cob3l

end BarNatan
