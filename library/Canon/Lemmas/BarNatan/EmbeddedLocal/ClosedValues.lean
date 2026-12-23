/-
The morphisms of Cob³/l between smoothings without ports.
-/
import Canon.Lemmas.BarNatan.Cob3DegreePart
import Canon.Lemmas.BarNatan.EmbeddedLocal.Independent

/-!
# Closed surfaces modulo the local relations

Between smoothings without ports the cobordisms are closed surfaces.  Modulo `S`, `T` and `4Tu` the
morphisms are spanned by the empty surface and the connected surfaces of genus at least two; those
of even genus have order two, and there are no other relations.  The even genera are told apart by
the number, modulo two, of connected surfaces of a given genus.

## Main results

* `BarNatan.Cobordism.isLocal_closed_eq_singleton`: this number respects the relations.
* `BarNatan.Cob3l.span_closed_eq_top`: the closed surfaces that span the morphisms.
* `BarNatan.Cob3l.dvd_of_sum_closed_eq_zero`: the relations between them.
-/

open CategoryTheory Finset Polynomial Published3 ComparisonTheorems.WehrliEmbedded

namespace BarNatan

variable {k : ℕ} {O O' : Smoothing k}

namespace Cobordism

/-- Of the four ways of `4Tu` to join two of four labels, an even number leaves one label. -/
theorem fourTu_parity {α : Type*} [DecidableEq α] (L : Fin 4 → α) :
    ((if ∀ i, L 0 = L i ∨ L 1 = L i then (1 : ZMod 2) else 0) +
      if ∀ i, L 2 = L i ∨ L 3 = L i then 1 else 0) =
    (if ∀ i, L 0 = L i ∨ L 2 = L i then 1 else 0) +
      if ∀ i, L 1 = L i ∨ L 3 = L i then 1 else 0 := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin 4 → Fin 4, ∀ i j, L i = L j ↔ σ i = σ j := by
    refine ⟨fun i => Function.invFun L (L i), fun i j => ⟨fun h => congrArg _ h, fun h => ?_⟩⟩
    have h1 := fun i => Function.invFun_eq (f := L) ⟨i, rfl⟩
    exact (h1 i).symm.trans ((congrArg L h).trans (h1 j))
  simp only [hσ]
  clear hσ
  revert σ
  decide +kernel

variable [IsEmpty (Port O O')]

/-- A surface without boundary is connected exactly when it has one closed component. -/
theorem closed_eq_singleton_iff (C : Cobordism O O') (m : ℕ) :
    C.closed = {m} ↔ C.closed.card = 1 ∧ C.degree = 2 - 2 * (m : ℤ) := by
  have hdeg : C.degree = (C.closed.map fun g : ℕ => 2 - 2 * (g : ℤ)).sum := by
    unfold degree
    rw [univ_eq_empty, image_empty, sum_empty, zero_add]
  rw [hdeg]
  constructor
  · intro h
    rw [h]
    simp
  · rintro ⟨h1, h2⟩
    obtain ⟨g, hg⟩ := Multiset.card_eq_one.1 h1
    rw [hg, Multiset.map_singleton, Multiset.sum_singleton] at h2
    rw [hg, show g = m by omega]

/-- A tube and two disks below four loops leave a connected surface exactly when the tube joins all
components. -/
theorem card_closed_tube_comp (D : Cobordism (O.addLoops 4) O') (a b : Fin 4) :
    ((tube O a b).comp D).closed.card = 1 ↔ D.closed = 0 ∧
      ∀ i, D.cls (newPort O O' a) = D.cls (newPort O O' i) ∨
        D.cls (newPort O O' b) = D.cls (newPort O O' i) := by
  have hcard : ((tube O a b).comp D).closed.card =
      D.closed.card + #(univ.image ((tube O a b).glueCls D)) := by
    change Multiset.card ((tube O a b).closed + D.closed + Multiset.map _ (Finset.val _)) = _
    rw [filter_true_of_mem fun K _ x => isEmptyElim x, Multiset.card_add, Multiset.card_add,
      Multiset.card_map, card_val]
    exact congrArg (· + _) (zero_add _)
  have hpos : 0 < #(univ.image ((tube O a b).glueCls D)) :=
    card_pos.2 ⟨_, mem_image_of_mem _ (mem_univ (upPort O (newPort O O' a)))⟩
  have hglue : ∀ z w, (tube O a b).glueCls D z = (tube O a b).glueCls D w ↔
      (capMerge D fun j => if j = b then a else j).r (dropCap z) (dropCap w) := fun z w => by
    rw [glueCls_eq_iff, tube_eq_capOn, glue_capOn_iff]
  rw [hcard]
  constructor
  · intro h
    refine ⟨Multiset.card_eq_zero.1 (by omega), fun i => ?_⟩
    have h1 := (hglue (upPort O (newPort O O' a)) (upPort O (newPort O O' i))).1
      (card_le_one.1 (by omega) _ (mem_image_of_mem _ (mem_univ _)) _
        (mem_image_of_mem _ (mem_univ _)))
    rw [dropCap_upPort, dropCap_upPort] at h1
    have h2 : (capMerge D fun j => if j = b then a else j) ≤
        (D.attach (newPort O O' a) (newPort O O' b)).rel := by
      refine Setoid.eqvGen_le fun p q hpq => (attach_rel _ _ _ p q).2 ?_
      rcases hpq with hpq | ⟨j, j', rfl, rfl, hj⟩
      · exact Or.inl hpq
      · refine ((tube_join_iff a b j j').2 hj).imp (fun h : j = j' => h ▸ D.rel.refl _) fun h =>
          ⟨h.1.imp (fun h => ?_) fun h => ?_, h.2.imp (fun h => ?_) fun h => ?_⟩ <;>
        exact h ▸ D.rel.refl _
    rcases (attach_rel _ _ _ _ _).1 (h2 h1) with h3 | ⟨-, h3⟩
    · exact Or.inl (D.cls_eq_of_rel h3)
    · exact h3.imp D.cls_eq_of_rel D.cls_eq_of_rel
  · rintro ⟨h0, h⟩
    have hrel : ∀ {p q}, D.cls p = D.cls q → (capMerge D fun j => if j = b then a else j).r p q :=
      fun h => capMerge_of_rel D _ ((mem_cls D).1 (h ▸ (mem_cls D).2 (D.rel.refl _)))
    have h1 : ∀ p, (capMerge D fun j => if j = b then a else j).r (newPort O O' a) p := fun p => by
      rcases exists_oldPort_or_newPort p with ⟨x, -⟩ | ⟨i, rfl⟩
      · exact isEmptyElim x
      · refine (h i).elim hrel fun h => (capMerge D _).trans
          (Relation.EqvGen.rel _ _ (Or.inr ⟨a, b, rfl, rfl, ?_⟩)) (hrel h)
        simp
    rw [h0, Multiset.card_zero, zero_add]
    refine le_antisymm (card_le_one.2 fun K hK K' hK' => ?_) hpos
    obtain ⟨z, -, rfl⟩ := mem_image.1 hK
    obtain ⟨w, -, rfl⟩ := mem_image.1 hK'
    exact (hglue z w).2 ((capMerge D _).trans ((capMerge D _).symm (h1 _)) (h1 _))

/-- The number of connected closed surfaces of genus `m ≥ 2`, modulo two, respects the relations. -/
theorem isLocal_closed_eq_singleton {m : ℕ} (hm : 2 ≤ m) :
    IsLocal fun C : Cobordism O O' => if C.closed = {m} then (1 : ZMod 2) else 0 where
  sphere C hC := if_neg fun h => by
    rw [h, Multiset.mem_singleton] at hC
    omega
  torus C := by
    rw [if_neg fun h => ?_]
    · split_ifs <;> rfl
    · have h1 : 1 ∈ (C.addClosed 1).closed := Multiset.mem_cons_self 1 C.closed
      rw [h, Multiset.mem_singleton] at h1
      omega
  fourTu D := by
    have hdeg : ∀ a b : Fin 4, a ≠ b → ((tube O a b).comp D).degree = 2 + D.degree := by
      intro a b hab
      obtain ⟨c, d, h1, h2, h3, h4, h5⟩ : ∃ c d, c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ c ≠ d := by
        revert a b
        decide
      rw [degree_comp, degree_tube O hab h1 h2 h3 h4 h5]
    have key : ∀ a b : Fin 4, a ≠ b → (((tube O a b).comp D).closed = {m} ↔
        (D.closed = 0 ∧ 2 + D.degree = 2 - 2 * (m : ℤ)) ∧
          ∀ i, D.cls (newPort O O' a) = D.cls (newPort O O' i) ∨
            D.cls (newPort O O' b) = D.cls (newPort O O' i)) := fun a b hab => by
      rw [closed_eq_singleton_iff, card_closed_tube_comp, hdeg a b hab]
      tauto
    by_cases h : D.closed = 0 ∧ 2 + D.degree = 2 - 2 * (m : ℤ)
    · simp only [key 0 1 (by decide), key 2 3 (by decide), key 0 2 (by decide), key 1 3 (by decide),
        h, and_self, true_and]
      exact fourTu_parity fun i => D.cls (newPort O O' i)
    · simp only [key 0 1 (by decide), key 2 3 (by decide), key 0 2 (by decide), key 1 3 (by decide),
        h, false_and, if_false]

open scoped QuadraticAlgebra in
omit [IsEmpty (Port O O')] in
/-- The value of a closed surface when `t = 0`. -/
theorem componentValue_zero_zero {R : Type*} [CommRing R] (h : R) (g : ℕ) :
    componentValue h 0 g 0 0 = if Odd g then 2 * h ^ (g - 1) else 0 := by
  have h1 : (2 * ω - algebraMap R (QuadraticAlgebra R 0 h) h) ^ 2 = algebraMap R _ (h ^ 2) := by
    have := QuadraticAlgebra.omega_mul_omega_eq_algebraMap (R := R) (a := 0) (b := h)
    rw [map_zero, zero_add] at this
    rw [map_pow]
    linear_combination 4 * this
  rcases Nat.even_or_odd' g with ⟨m, rfl | rfl⟩
  · rw [if_neg (by simp), componentValue, pow_mul, h1, ← map_pow, pow_zero, one_mul, pow_zero,
      mul_one]
    exact QuadraticAlgebra.algebraMap_im (a := 0) (b := h) ((h ^ 2) ^ m)
  · rw [if_pos (by simp), componentValue, pow_succ _ (2 * m), pow_mul, h1, ← map_pow, pow_zero,
      one_mul, pow_zero, mul_one, ← Algebra.smul_def, map_smul, Nat.add_sub_cancel, pow_mul]
    simp [KhovanovB.rankTwoCounit, two_mul, one_add_one_eq_two, mul_comm]

/-- The value of a surface without boundary. -/
theorem closedValue_of_isEmpty {R : Type*} [CommRing R] (h t : R) (C : Cobordism O O') :
    closedValue h t ∅ (DottedCobordism.ofCobordism C) =
      (C.closed.map fun g => componentValue h t g 0 0).prod := by
  have := (circlesEquiv O O').isEmpty
  unfold closedValue dottedEntry
  rw [univ_eq_empty, image_empty, prod_empty, one_mul]
  exact congrArg Multiset.prod (Multiset.map_map _ _ C.closed)

/-- A surface bounded by one further loop becomes a connected closed surface when it is capped. -/
theorem closed_capOff_one {C : Cobordism (O.addLoops 1) O'} (hC : C.closed = 0) :
    (C.capOff fun _ => 0).closed = {C.genus (newPort O O' 0)} := by
  have hport : ∀ p : Port (O.addLoops 1) O', p = newPort O O' 0 := fun p => by
    rcases exists_oldPort_or_newPort p with ⟨x, -⟩ | ⟨i, rfl⟩
    · exact isEmptyElim x
    · rw [Subsingleton.elim i 0]
  have himg : univ.image C.cls = {C.cls (newPort O O' 0)} := by
    ext K
    simp only [mem_image, mem_univ, true_and, mem_singleton]
    exact ⟨fun ⟨p, hp⟩ => hp ▸ congrArg C.cls (hport p), fun h => ⟨_, h.symm⟩⟩
  change C.closed + Multiset.map _ (Finset.val _) = _
  rw [hC, zero_add, himg, filter_true_of_mem fun K _ x => isEmptyElim x, singleton_val,
    Multiset.map_singleton, C.sup_genus_cls]
  exact congrArg (fun n => {_ + n}) sum_const_zero

end Cobordism

namespace Cob3l

open Cobordism

/-- **Relations between closed surfaces.**  Between smoothings without ports, the empty surface and
the connected surfaces of odd genus at least three are free, and those of even genus have order two
and no other relation. -/
theorem dvd_of_sum_closed_eq_zero [IsEmpty (Port O O')] (C : Cobordism O O') {t : Finset ℕ}
    (ht : ∀ g ∈ t, 2 ≤ g) {n : ℤ} {c : ℕ → ℤ} (h : n • Cob3l.homMk (C.withClosed 0) +
      ∑ g ∈ t, c g • Cob3l.homMk (C.withClosed {g}) = 0) :
    n = 0 ∧ ∀ g ∈ t, 2 ∣ c g ∧ (Odd g → c g = 0) := by
  have hcl : ∀ c, (C.withClosed c).closed = c := fun _ => rfl
  obtain ⟨φ, hφ⟩ := (isLocal_closedValue (O := O) (O' := O') (X : ℤ[X]) 0 ∅).exists_addMonoidHom
  have h1 : ∀ m, n * (if m = 0 then 1 else 0) +
      ∑ g ∈ t, c g * (if Odd g ∧ m = g - 1 then 2 else 0) = 0 := fun m => by
    have h1 := congrArg (fun f => (φ f).coeff m) h
    simp only [map_add, map_sum, map_zsmul, hφ, closedValue_of_isEmpty, map_zero, hcl,
      Multiset.map_zero, Multiset.prod_zero, Multiset.map_singleton, Multiset.prod_singleton,
      componentValue_zero_zero, coeff_add, coeff_smul, finsetSum_coeff, coeff_one, coeff_zero,
      smul_eq_mul] at h1
    refine (congrArg (_ + ·) (sum_congr rfl fun g _ => congrArg (c g * ·) ?_)).trans h1
    by_cases hg : Odd g
    · rw [if_pos hg, coeff_ofNat_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      exact if_congr (and_iff_right hg) rfl rfl
    · rw [if_neg hg, if_neg fun h => hg h.1, coeff_zero]
  have h0 : n = 0 := by
    have h2 := h1 0
    rw [if_pos rfl, mul_one, sum_eq_zero fun g hg => ?_, add_zero] at h2
    · exact h2
    · have := ht g hg
      rw [if_neg (by omega), mul_zero]
  refine ⟨h0, fun g hg => ⟨?_, fun hodd => ?_⟩⟩
  · obtain ⟨ψ, hψ⟩ :=
      (isLocal_closed_eq_singleton (O := O) (O' := O') (ht g hg)).exists_addMonoidHom
    have h2 := congrArg ψ h
    simp only [map_sum, map_zsmul, hψ, map_zero, hcl, h0, zero_smul, zero_add,
      Multiset.singleton_inj, zsmul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq',
      if_pos hg] at h2
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (c g) 2).1 h2
  · have h2 := h1 (g - 1)
    rw [h0, zero_mul, zero_add, sum_eq_single g (fun g' hg' hne => ?_) fun h => absurd hg h,
      if_pos ⟨hodd, rfl⟩] at h2
    · omega
    · have := ht g hg
      have := ht g' hg'
      rw [if_neg (by omega), mul_zero]

/-- **Closed surfaces span.**  Between smoothings without ports, the morphisms are spanned by the
empty surface and the connected surfaces of genus at least two. -/
theorem span_closed_eq_top [IsEmpty (Port O O')] :
    Submodule.span ℤ {f : Cob3l.of O ⟶ Cob3l.of O' | ∃ C : Cobordism O O',
      (C.closed = 0 ∨ ∃ g, 2 ≤ g ∧ C.closed = {g}) ∧ Cob3l.homMk C = f} = ⊤ := by
  set V := Submodule.span ℤ {f : Cob3l.of O ⟶ Cob3l.of O' | ∃ C : Cobordism O O',
    (C.closed = 0 ∨ ∃ g, 2 ≤ g ∧ C.closed = {g}) ∧ Cob3l.homMk C = f}
  have h1 : ∀ f : Cob3l.of (O.addLoops 1) ⟶ Cob3l.of O',
      Cob3l.homMk (disksOn O fun _ : Fin 1 => 0) ≫ f ∈ V := fun f => by
    have hf : f ∈ starSpan (newPort O O' (0 : Fin 1)) :=
      starSpan_eq_top (newPort O O' (0 : Fin 1)) ▸ trivial
    induction hf using Submodule.span_induction with
    | zero =>
      rw [Limits.comp_zero]
      exact zero_mem _
    | add f g _ _ hf hg =>
      rw [Preadditive.comp_add]
      exact add_mem hf hg
    | smul c f _ hf =>
      rw [Preadditive.comp_zsmul]
      exact Submodule.smul_mem _ c hf
    | mem f hf =>
      obtain ⟨C, hC, rfl⟩ := hf
      rw [Cob3l.homMk_comp, disksOn_comp]
      have h := closed_capOff_one hC.closed
      generalize C.capOff (fun _ => 0) = E at h
      generalize C.genus _ = m at h
      rcases m with - | - | m
      · rw [homMk_eq_zero_of_sphere E (h ▸ Multiset.mem_singleton_self 0)]
        exact zero_mem _
      · have hE : Cob3l.homMk (E.withClosed 0) ∈ V := Submodule.subset_span ⟨_, Or.inl rfl, rfl⟩
        rw [show E = (E.withClosed 0).addClosed 1 from ext' (fun _ _ => Iff.rfl) (fun _ => rfl) h,
          homMk_addClosed_one]
        exact add_mem hE hE
      · exact Submodule.subset_span ⟨E, Or.inr ⟨m + 2, by omega, h⟩, rfl⟩
  refine top_unique fun f _ => ?_
  induction f using Cob3l.hom_induction with
  | zero => exact zero_mem _
  | homMk C =>
    by_cases h : C.closed = 0
    · exact Submodule.subset_span ⟨C, Or.inl h, rfl⟩
    · obtain ⟨g, hg⟩ := Multiset.exists_mem_of_ne_zero h
      obtain ⟨c, hc⟩ := Multiset.exists_cons_of_mem hg
      rw [← C.capOff_withLoops_one hc, ← disksOn_comp, ← Cob3l.homMk_comp]
      exact h1 _
  | add f g hf hg => exact add_mem (hf trivial) (hg trivial)
  | neg f hf => exact neg_mem (hf trivial)

end Cob3l

end BarNatan
