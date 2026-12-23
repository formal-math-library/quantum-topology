/-
The morphisms of Cob³/l between empty smoothings.
-/
import Canon.Lemmas.BarNatan.FlipNeck
import Canon.Lemmas.BarNatan.MarkedComponent.Basis

/-!
# Closed surfaces modulo the local relations

A cobordism between smoothings without boundary points and without loops is a closed surface.  The
morphisms of `BarNatan.Cob3l 0` between them are the combinations of the empty surface and of the
connected surfaces of genus at least two; the surfaces of even genus have order two, and there are
no other relations.

## Main results

* `BarNatan.Cob3l.mem_span_closedSurfaces`: the combinations are all morphisms.
* `BarNatan.Cob3l.add_self_of_even`: the surfaces of even genus have order two.
* `BarNatan.Cob3l.eq_zero_of_closedSurfaces`: there are no other relations.
-/

open CategoryTheory Finset Polynomial Published3 KhovanovB
open scoped QuadraticAlgebra

namespace BarNatan

open ComparisonTheorems.WehrliEmbedded Cobordism

variable {O O' : Smoothing 0} [IsEmpty O.Loop] [IsEmpty O'.Loop]

/-! ### Counting connected surfaces modulo two -/

/-- The closed components of the composite of a tube of `4Tu` and a surface without other loops. -/
theorem Cobordism.closed_tube_comp {M : Type} [DecidableEq M] {a b : Fin 4} (hab : a ≠ b)
    (F : (O.addLoops 4).Loop ⊕ O'.Loop → M) (Γ : M → ℕ) (cl : Multiset ℕ) :
    ((tube O a b).comp (surf F Γ cl)).closed = cl +
      (univ.image fun j : Fin 4 => if F (tubeNew O O' j) = F (tubeNew O O' b) then
        F (tubeNew O O' a) else F (tubeNew O O' j)).val.map fun m =>
          if m = F (tubeNew O O' a) then if F (tubeNew O O' a) = F (tubeNew O O' b) then
            Γ (F (tubeNew O O' a)) + 1 else Γ (F (tubeNew O O' a)) + Γ (F (tubeNew O O' b))
          else Γ m := by
  rw [tube_comp_surf hab F Γ cl (fun m => if m = F (tubeNew O O' b) then F (tubeNew O O' a) else m)
    (fun x => isEmptyElim x) (fun m => if m = F (tubeNew O O' a) then
      if F (tubeNew O O' a) = F (tubeNew O O' b) then Γ (F (tubeNew O O' a)) + 1
        else Γ (F (tubeNew O O' a)) + Γ (F (tubeNew O O' b)) else Γ m) (fun x => isEmptyElim x)]
  · change cl + _ = _
    rw [filter_true_of_mem fun q _ x => isEmptyElim x]
  · simp
  · intro u u' h
    split_ifs at h with h1 h2 h2
    · exact Or.inl (h1.trans h2.symm)
    · exact Or.inr (Or.inr ⟨h1, h.symm⟩)
    · exact Or.inr (Or.inl ⟨h, h2⟩)
    · exact Or.inl h
  · intro u
    by_cases h1 : F u = F (tubeNew O O' b)
    · simp [h1]
    · simp [h1]

/-- One for a connected surface of genus `g`, zero for the other closed surfaces. -/
def isGenus (g : ℕ) (C : Cobordism O O') : ZMod 2 := if C.closed = {g} then 1 else 0

/-- The number for the composite of a tube of `4Tu` and a surface. -/
theorem isGenus_tube_comp {M : Type} [DecidableEq M] {a b : Fin 4} (hab : a ≠ b) (g : ℕ)
    (F : (O.addLoops 4).Loop ⊕ O'.Loop → M) (Γ : M → ℕ) (cl : Multiset ℕ) :
    isGenus g ((tube O a b).comp (surf F Γ cl)) = if cl = 0 ∧ (∀ j : Fin 4,
      F (tubeNew O O' j) = F (tubeNew O O' a) ∨ F (tubeNew O O' j) = F (tubeNew O O' b)) ∧
      (if F (tubeNew O O' a) = F (tubeNew O O' b) then Γ (F (tubeNew O O' a)) + 1 else
        Γ (F (tubeNew O O' a)) + Γ (F (tubeNew O O' b))) = g then 1 else 0 := by
  rw [isGenus, closed_tube_comp hab]
  refine if_congr ?_ rfl rfl
  set φ : Fin 4 → M := fun j => F (tubeNew O O' j)
  set I := univ.image fun j : Fin 4 => if φ j = φ b then φ a else φ j with hI
  have ha : φ a ∈ I := mem_image.2 ⟨a, mem_univ a, by split_ifs <;> rfl⟩
  constructor
  · intro h
    have hcard := congrArg Multiset.card h
    rw [Multiset.card_add, Multiset.card_map, Multiset.card_singleton] at hcard
    have h1 : 0 < I.val.card := card_pos.2 ⟨_, ha⟩
    have hcl : cl = 0 := Multiset.card_eq_zero.1 (by omega)
    have hI1 : I = {φ a} := by
      obtain ⟨x, hx⟩ := card_eq_one.1 (show I.card = 1 by change I.val.card = 1; omega)
      rw [hx, mem_singleton] at ha
      rw [hx, ha]
    refine ⟨hcl, fun j => ?_, ?_⟩
    · have hj : (if φ j = φ b then φ a else φ j) ∈ I := mem_image_of_mem _ (mem_univ j)
      rw [hI1, mem_singleton] at hj
      split_ifs at hj with h2
      exacts [Or.inr h2, Or.inl hj]
    · rw [hcl, hI1, zero_add, singleton_val, Multiset.map_singleton, if_pos rfl] at h
      exact Multiset.singleton_inj.1 h
  · rintro ⟨hcl, h1, h2⟩
    have hI1 : I = {φ a} := by
      refine eq_singleton_iff_unique_mem.2 ⟨ha, fun x hx => ?_⟩
      obtain ⟨j, -, rfl⟩ := mem_image.1 hx
      split_ifs with h3
      · rfl
      · exact (h1 j).resolve_right h3
    rw [hcl, hI1, zero_add, singleton_val, Multiset.map_singleton, if_pos rfl]
    exact congrArg _ h2

/-- The relation between the four ways of joining the values of a function of four numbers. -/
theorem add_eq_add_of_four_values {M : Type} [DecidableEq M] (φ : Fin 4 → M) (Γ : M → ℕ) (P : Prop)
    [Decidable P] (g : ℕ) (T : Fin 4 → Fin 4 → ZMod 2)
    (hT : ∀ a b, a ≠ b → T a b = if P ∧ (∀ j, φ j = φ a ∨ φ j = φ b) ∧
      (if φ a = φ b then Γ (φ a) + 1 else Γ (φ a) + Γ (φ b)) = g then 1 else 0) :
    T 0 1 + T 2 3 = T 0 2 + T 1 3 := by
  have h2 : (1 : ZMod 2) + 1 = 0 := rfl
  have hall : ∀ a b, (∀ j, φ j = φ a ∨ φ j = φ b) ↔ (φ 0 = φ a ∨ φ 0 = φ b) ∧
      (φ 1 = φ a ∨ φ 1 = φ b) ∧ (φ 2 = φ a ∨ φ 2 = φ b) ∧ (φ 3 = φ a ∨ φ 3 = φ b) := fun a b =>
    ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun h j => by
      fin_cases j
      exacts [h.1, h.2.1, h.2.2.1, h.2.2.2]⟩
  rw [hT 0 1 (by decide), hT 2 3 (by decide), hT 0 2 (by decide), hT 1 3 (by decide)]
  simp only [hall]
  generalize φ 0 = a, φ 1 = b, φ 2 = c, φ 3 = d
  clear hall hT
  by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases had : a = d <;>
    by_cases hbc : b = c <;> by_cases hbd : b = d <;> by_cases hcd : c = d <;> grind

/-- **The parity of the number of connected surfaces of genus `g`** respects the local relations,
for `g` at least two. -/
theorem respectsFourTube_isGenus {g : ℕ} (hg : 2 ≤ g) :
    RespectsFourTube (isGenus g : Cobordism O O' → ZMod 2) where
  sphere C hC := if_neg fun h => by
    rw [h, Multiset.mem_singleton] at hC
    omega
  torus C := by
    have h : (C.addClosed 1).closed ≠ {g} := fun h => by
      have h1 : 1 ∈ (C.addClosed 1).closed := Multiset.mem_cons_self 1 _
      rw [h, Multiset.mem_singleton] at h1
      omega
    rw [isGenus, if_neg h]
    exact (CharTwo.add_self_eq_zero _).symm
  fourTube D := by
    rw [D.exists_eq_surf]
    exact add_eq_add_of_four_values _ _ _ g (fun a b => isGenus g ((tube O a b).comp _))
      fun a b hab => isGenus_tube_comp hab g _ _ _

/-! ### The values of closed surfaces -/

/-- The square of the handle. -/
theorem two_mul_omega_sub_sq {R : Type*} [CommRing R] (h : R) :
    (2 * ω - algebraMap R (QuadraticAlgebra R 0 h) h) ^ 2 = algebraMap R _ (h ^ 2) := by
  have hω : (ω : QuadraticAlgebra R 0 h) * ω = algebraMap R _ h * ω := by
    rw [QuadraticAlgebra.omega_mul_omega_eq_add]
    simp [Algebra.smul_def]
  rw [map_pow]
  linear_combination 4 * hω

/-- The value of a closed surface of even genus vanishes. -/
theorem componentValue_even {R : Type*} [CommRing R] (h : R) (n : ℕ) :
    componentValue h 0 (2 * n) 0 0 = 0 := by
  rw [componentValue, pow_zero, pow_zero, one_mul, mul_one, pow_mul, two_mul_omega_sub_sq,
    ← map_pow, Algebra.algebraMap_eq_smul_one, map_smul]
  simp [rankTwoCounit]

/-- The value of a closed surface of odd genus. -/
theorem componentValue_odd {R : Type*} [CommRing R] (h : R) (n : ℕ) :
    componentValue h 0 (2 * n + 1) 0 0 = 2 * h ^ (2 * n) := by
  have h1 : rankTwoCounit h 0 (2 * ω - algebraMap R _ h) = 2 := by
    simp [rankTwoCounit]
  rw [componentValue, pow_zero, pow_zero, one_mul, mul_one, pow_succ, pow_mul, two_mul_omega_sub_sq,
    ← map_pow, ← Algebra.smul_def, map_smul, h1, smul_eq_mul, mul_comm, pow_mul]

/-! ### The morphisms -/

/-- The closed surface with components of the genera `c`, between smoothings without loops. -/
def Cobordism.closedOnly (O O' : Smoothing 0) (c : Multiset ℕ) : Cobordism O O' :=
  (gather ∅ 0).withClosed c

/-- There are no ports. -/
instance : IsEmpty (Port O O') := ⟨by
  rintro (i | l | l)
  exacts [i.elim0, isEmptyElim l, isEmptyElim l]⟩

/-- There are no other cobordisms. -/
theorem Cobordism.eq_closedOnly (C : Cobordism O O') : C = closedOnly O O' C.closed :=
  ext' (fun x => isEmptyElim x) (fun x => isEmptyElim x) rfl

/-- There is one circle above a single loop. -/
theorem Cobordism.circleOf_eq_new (x : Port (O.addLoops 1) O') :
    circleOf x = circleOf (newPort O O' (0 : Fin 1)) := by
  rcases exists_oldPort_or_newPort x with ⟨x, rfl⟩ | ⟨j, rfl⟩
  · exact isEmptyElim x
  · rw [Subsingleton.elim j 0]

/-- Closing the one circle by a disk. -/
theorem Cobordism.disksOn_comp_gather {s : Finset (BoundaryCircle (O.addLoops 1) O')}
    (hs : circleOf (newPort O O' (0 : Fin 1)) ∈ s) (n : ℕ) :
    (disksOn O fun _ : Fin 1 => 0).comp (gather s n) = closedOnly O O' {n} := by
  have h : gather s n = (closedOnly O O' 0).beside n := by
    refine ext' (fun x y => ?_) (fun x => ?_) rfl
    · rw [gather_rel]
      refine iff_of_true (Or.inl ((circleOf_eq_new x).trans (circleOf_eq_new y).symm)) ?_
      exact ((closedOnly O O' 0).beside n).rel_of_circleOf_eq
        ((circleOf_eq_new x).trans (circleOf_eq_new y).symm)
    · rw [gather_genus, if_pos (circleOf_eq_new x ▸ hs)]
      rcases exists_oldPort_or_newPort x with ⟨x, rfl⟩ | ⟨j, rfl⟩
      exacts [isEmptyElim x, (beside_genus_new _ n j).symm]
  rw [h, disksOn_comp_beside]
  rfl

namespace Cob3l

/-- **The morphisms between empty smoothings are combinations of the empty surface and of the
connected surfaces.** -/
theorem mem_span_closedSurfaces (f : Cob3l.of O ⟶ Cob3l.of O') :
    f ∈ Submodule.span ℤ (insert (Cob3l.homMk (closedOnly O O' 0))
      (Set.range fun g : ℕ => Cob3l.homMk (closedOnly O O' {g}))) := by
  refine hom_induction (P := fun f => f ∈ Submodule.span ℤ _) (zero_mem _) (fun C => ?_)
    (fun _ _ => add_mem) (fun _ => neg_mem) f
  rw [C.eq_closedOnly]
  induction C.closed using Multiset.induction with
  | empty => exact Submodule.subset_span (Set.mem_insert _ _)
  | cons b c ih =>
    have h1 : closedOnly O O' (b ::ₘ c) =
        (disksOn O fun _ : Fin 1 => 0).comp ((closedOnly O O' c).beside b) := by
      rw [disksOn_comp_beside]
      rfl
    have h2 : gathered (circleOf (newPort O O' (0 : Fin 1))) ≤
        (Submodule.span ℤ (insert (Cob3l.homMk (closedOnly O O' 0))
          (Set.range fun g : ℕ => Cob3l.homMk (closedOnly O O' {g})))).comap
          (Preadditive.leftComp (Cob3l.of O')
            (Cob3l.homMk (disksOn O fun _ : Fin 1 => 0))).toIntLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨p, rfl⟩
      refine Submodule.subset_span (Set.mem_insert_of_mem _ ⟨p.2, ?_⟩)
      exact ((homMk_comp _ _).trans (congrArg Cob3l.homMk
        (disksOn_comp_gather (mem_insert_self _ p.1.1) p.2))).symm
    have h3 : Cob3l.homMk ((closedOnly O O' c).beside b) ∈
        gathered (circleOf (newPort O O' (0 : Fin 1))) := by
      rw [gathered_eq_top]
      exact Submodule.mem_top
    rw [h1, ← homMk_comp]
    exact h2 h3

/-- A component of a surface with two components may be replaced by handles on the other one. -/
theorem homMk_closedOnly_pair_succ (a b : ℕ) :
    Cob3l.homMk (closedOnly O O' {b + 1, a}) + Cob3l.homMk (closedOnly O O' {b, a + 1}) =
      Cob3l.homMk (closedOnly O O' {a + b}) + Cob3l.homMk (closedOnly O O' {a + b}) := by
  have h := congrArg (Cob3l.homMk (disksOn O fun _ : Fin 1 => 0) ≫ ·)
    (homMk_gather_addClosed_succ (mem_singleton_self (circleOf (newPort O O' (0 : Fin 1)))) a b)
  simp only [Preadditive.comp_add, homMk_comp, Cobordism.comp_addClosed,
    disksOn_comp_gather (mem_singleton_self (circleOf (newPort O O' (0 : Fin 1))))] at h
  exact h

/-- A surface with two components vanishes when one of them has an even genus. -/
theorem homMk_closedOnly_pair (n a : ℕ) : Cob3l.homMk (closedOnly O O' {2 * n, a}) = 0 := by
  induction n generalizing a with
  | zero => exact homMk_eq_zero_of_sphere _ (Multiset.mem_cons_self 0 {a})
  | succ n ih =>
    have h1 := homMk_closedOnly_pair_succ (O := O) (O' := O') a (2 * n + 1)
    have h2 := homMk_closedOnly_pair_succ (O := O) (O' := O') (a + 1) (2 * n)
    rw [ih, add_zero] at h2
    rw [h2, add_right_comm a 1, add_assoc a (2 * n) 1] at h1
    exact add_eq_right.1 h1

/-- **The surfaces of even genus have order two.** -/
theorem add_self_of_even {g : ℕ} (hg : Even g) :
    Cob3l.homMk (closedOnly O O' {g}) + Cob3l.homMk (closedOnly O O' {g}) = 0 := by
  obtain ⟨n, rfl⟩ := even_iff_exists_two_mul.1 hg
  rw [← homMk_addClosed_one, ← homMk_closedOnly_pair (O := O) (O' := O') n 1]
  exact congrArg (fun c => Cob3l.homMk (closedOnly O O' c)) (Multiset.cons_swap 1 (2 * n) 0)

/-- **There are no other relations.** -/
theorem eq_zero_of_closedSurfaces (a : ℤ) (c : ℕ →₀ ℤ) (h0 : c 0 = 0) (h1 : c 1 = 0)
    (h : a • Cob3l.homMk (closedOnly O O' 0) +
      c.sum (fun g n => n • Cob3l.homMk (closedOnly O O' {g})) = 0) :
    a = 0 ∧ ∀ g, (Odd g → c g = 0) ∧ Even (c g) := by
  have hval : ∀ s : Multiset ℕ, closeValue ∅ (closedOnly O O' s) =
      (s.map fun c => componentValue (X : ℤ[X]) 0 c 0 0).prod := fun s => by
    rw [closeValue_eq_prod ∅ (closedOnly O O' s) id (fun _ => 0) (fun x => isEmptyElim x)
      fun x => isEmptyElim x, univ_eq_empty, image_empty, prod_empty, one_mul]
    rfl
  have hcl : ∀ s, (closedOnly O O' s).closed = s := fun _ => rfl
  have hcoeff : ∀ n g : ℕ, (componentValue (X : ℤ[X]) 0 g 0 0).coeff (2 * n) =
      if g = 2 * n + 1 then 2 else 0 := fun n g => by
    obtain ⟨m, rfl | rfl⟩ := g.even_or_odd'
    · rw [componentValue_even, coeff_zero, if_neg (by omega)]
    · rw [componentValue_odd]
      rw [coeff_ofNat_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      exact if_congr (by omega) rfl rfl
  have hodd : ∀ n : ℕ, (if n = 0 then a else 0) + c (2 * n + 1) * 2 = 0 := fun n => by
    obtain ⟨φ, hφ⟩ := (respectsFourTube_closeValue (O := O) (O' := O') ∅).exists_addMonoidHom
    have h2 := congrArg (fun f => (φ f).coeff (2 * n)) h
    simp only [map_add, map_zsmul, Finsupp.sum, map_sum, hφ, hval, Multiset.map_zero,
      Multiset.prod_zero, Multiset.map_singleton, Multiset.prod_singleton, coeff_add,
      finsetSum_coeff, coeff_smul, hcoeff, map_zero, coeff_zero, coeff_one, smul_eq_mul,
      mul_ite, mul_zero, mul_one, sum_ite_eq', Finsupp.mem_support_iff] at h2
    refine (congrArg₂ (· + ·) (if_congr (by omega) rfl rfl) ?_).trans h2
    split_ifs with h3
    · rfl
    · rw [not_not.1 h3, zero_mul]
  have ha : a = 0 := by
    have h2 := hodd 0
    rwa [if_pos rfl, mul_zero, zero_add, h1, zero_mul, add_zero] at h2
  have hodd' : ∀ g, Odd g → c g = 0 := fun g hg => by
    obtain ⟨n, rfl⟩ := hg
    have h2 := hodd n
    rw [ha, ite_self, zero_add] at h2
    exact (mul_eq_zero.1 h2).resolve_right two_ne_zero
  refine ⟨ha, fun g => ⟨hodd' g, ?_⟩⟩
  rcases g.even_or_odd with hg | hg
  · by_cases hg0 : g = 0
    · rw [hg0, h0]
      exact Even.zero
    obtain ⟨φ, hφ⟩ := (respectsFourTube_isGenus (O := O) (O' := O')
      (show 2 ≤ g by obtain ⟨n, rfl⟩ := hg; omega)).exists_addMonoidHom
    have h2 := congrArg φ h
    simp only [map_add, map_zsmul, Finsupp.sum, map_sum, hφ, isGenus, hcl, map_zero,
      Multiset.singleton_inj, smul_ite, smul_zero, sum_ite_eq', zero_add,
      if_neg (Multiset.zero_ne_singleton g), Finsupp.mem_support_iff] at h2
    by_cases h3 : c g = 0
    · rw [h3]
      exact Even.zero
    · rw [if_pos h3, zsmul_one] at h2
      exact even_iff_two_dvd.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd (c g) 2).1 h2)
  · rw [hodd' g hg]
    exact Even.zero

end Cob3l

end BarNatan
