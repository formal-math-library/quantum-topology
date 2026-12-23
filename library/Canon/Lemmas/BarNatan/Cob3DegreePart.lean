/-
The homogeneous parts of the morphisms of the category of cobordisms modulo the local relations.
-/
import Canon.Lemmas.BarNatan.Cob3Relations
import Canon.Lemmas.BarNatan.CubeCob
import Canon.Lemmas.BarNatan.FreeSpan
import Canon.Lemmas.BarNatan.PlanarTube

/-!
# The homogeneous parts of a morphism of `Cob³/l`

The local relations `S`, `T` and `4Tu` are homogeneous, so a morphism of `Cob3l k` has a part of
every degree, additive in the morphism and compatible with the composition with a homogeneous
morphism.  In particular a morphism that is homogeneous of two degrees is zero.

## Main results

* `BarNatan.Cobordism.degree_tube`: the cobordisms of the relation `4Tu` have degree `2`.
* `BarNatan.Cob3l.degPart`, `BarNatan.Cob3l.degPart_of_mem`,
  `BarNatan.Cob3l.degPart_of_mem_of_ne`, `BarNatan.Cob3l.comp_degPart`,
  `BarNatan.Cob3l.degPart_comp`: the parts of a morphism.
-/

open CategoryTheory Finset

namespace BarNatan

variable {k : ℕ} {O O' O'' : Smoothing k}

namespace Cobordism

/-- A further closed component of genus `g` raises the degree by `2 - 2 * g`. -/
theorem degree_addClosed (C : Cobordism O O') (g : ℕ) :
    (C.addClosed g).degree = C.degree + (2 - 2 * (g : ℤ)) := by
  change _ + ((g ::ₘ C.closed).map fun g : ℕ => 2 - 2 * (g : ℤ)).sum = _ + _ + _
  rw [Multiset.map_cons, Multiset.sum_cons, add_comm (2 - 2 * (g : ℤ)), ← add_assoc]
  rfl

/-- The cobordism with a tube between the new loops `a` and `b` and disks on the new loops `c`
and `d` has degree `2`: every disk adds `1`, the tube and the product nothing. -/
theorem degree_tube (O : Smoothing k) {a b c d : Fin 4} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (hda : d ≠ a) (hdb : d ≠ b) (hcd : c ≠ d) : (tube O a b).degree = 2 := by
  have h4 : ∀ j : Fin 4, j = a ∨ j = b ∨ j = c ∨ j = d := by
    revert hab hca hcb hda hdb hcd
    revert a b c d
    decide
  rw [← tubeN_four]
  set C := tubeN O 4 a b
  let P : Fin 4 → Port O (O.addLoops 4) := fun j => Sum.inr (Sum.inr (Sum.inr j))
  have hw : ∀ j : Fin 4, j ≠ a → j ≠ b → C.weight (P j) = 1 := fun j ha hb =>
    tubeN_weight_disk O 4 a b j (fun h => ha (Fin.ext h)) fun h => hb (Fin.ext h)
  have hne : C.cls (P c) ≠ C.cls (P d) := by
    intro h
    have h' : C.rel.r (P c) (P d) := (mem_cls C).1 (h ▸ (mem_cls C).2 (C.rel.refl _))
    have h'' : tubeNLabel O 4 a b (P c) = tubeNLabel O 4 a b (P d) := h'
    simp only [P, tubeNLabel, Fin.val_inj, if_neg hcb, if_neg hdb, Sum.inr.injEq] at h''
    exact hcd h''
  have hinr : ∀ l, C.weight (Sum.inr l) =
      2 - ((univ.filter fun m : O.Loop ⊕ (O.addLoops 4).Loop =>
        tubeNLabel O 4 a b (Sum.inr l) = tubeNLabel O 4 a b (Sum.inr m)).card : ℤ) := fun l =>
    weight_ofLabel_inr _ _ (fun _ => rfl)
      (fun l => by rcases l with l | l | j <;> exact ⟨_, rfl⟩) l
  have hzero : ∀ r ∈ univ.image C.cls, r ∉ ({C.cls (P c), C.cls (P d)} : Finset _) →
      partWeight O (O.addLoops 4) (r.sup C.genus) r = 0 := by
    intro r hr hr'
    obtain ⟨x, -, rfl⟩ := mem_image.1 hr
    rw [sup_genus_cls]
    change C.weight x = 0
    simp only [mem_insert, mem_singleton, not_or] at hr'
    rcases x with i | l
    · exact weight_ofLabel_inl _ _ (fun _ => rfl)
        (fun l => by rcases l with l | l | j <;> exact ⟨_, rfl⟩) i
    suffices h : (univ.filter fun m : O.Loop ⊕ (O.addLoops 4).Loop =>
        tubeNLabel O 4 a b (Sum.inr l) = tubeNLabel O 4 a b (Sum.inr m)).card = 2 by
      rw [hinr, h]
      rfl
    rw [card_eq_two]
    rcases l with l | l | j
    iterate 2
      refine ⟨Sum.inl l, Sum.inr (Sum.inl l), Sum.inl_ne_inr, Finset.ext fun m =>
        ⟨fun h => ?_, fun h => mem_filter.2 ⟨mem_univ _, ?_⟩⟩⟩
      · have h' := (mem_filter.1 h).2
        rcases m with m | m | i
        · rw [Sum.inl_injective (Sum.inr_injective h')]
          exact mem_insert_self _ _
        · rw [Sum.inl_injective (Sum.inr_injective h')]
          exact mem_insert_of_mem (mem_singleton_self _)
        · exact absurd (Sum.inr_injective h') Sum.inl_ne_inr
      · rcases mem_insert.1 h with rfl | h
        · rfl
        · obtain rfl := mem_singleton.1 h
          rfl
    have hj : j = a ∨ j = b := by
      rcases h4 j with h | h | rfl | rfl
      exacts [Or.inl h, Or.inr h, absurd rfl hr'.1, absurd rfl hr'.2]
    have hja : (if (j : ℕ) = b then (a : ℕ) else j) = a := by
      rcases hj with rfl | rfl <;> simp
    refine ⟨Sum.inr (Sum.inr a), Sum.inr (Sum.inr b),
      fun h => hab (Sum.inr_injective (Sum.inr_injective h)), Finset.ext fun m =>
        ⟨fun h => ?_, fun h => mem_filter.2 ⟨mem_univ _, ?_⟩⟩⟩
    · have h' := (mem_filter.1 h).2
      rcases m with m | m | i
      · exact absurd (Sum.inr_injective h') Sum.inr_ne_inl
      · exact absurd (Sum.inr_injective h') Sum.inr_ne_inl
      · have h2 : (if (j : ℕ) = b then (a : ℕ) else j) = if (i : ℕ) = b then (a : ℕ) else i :=
          Sum.inr_injective (Sum.inr_injective h')
        rw [hja] at h2
        by_cases hib : i = b
        · rw [hib]
          exact mem_insert_of_mem (mem_singleton_self _)
        · rw [if_neg fun h => hib (Fin.ext h)] at h2
          rw [← Fin.ext h2]
          exact mem_insert_self _ _
    · rcases mem_insert.1 h with rfl | h
      · exact congrArg (fun n => Sum.inr (Sum.inr n)) (hja.trans (by simp))
      · rw [mem_singleton.1 h]
        exact congrArg (fun n => Sum.inr (Sum.inr n)) (hja.trans (by simp))
  unfold degree
  rw [show C.closed = 0 from rfl, Multiset.map_zero, Multiset.sum_zero, add_zero,
    ← sum_subset (s₁ := ({C.cls (P c), C.cls (P d)} : Finset _)) (fun r hr => ?_) hzero,
    sum_pair hne, sup_genus_cls, sup_genus_cls]
  · change C.weight (P c) + C.weight (P d) = 2
    rw [hw c hca hcb, hw d hda hdb]
    rfl
  · simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl <;> exact mem_image_of_mem _ (mem_univ _)

end Cobordism

namespace Cob3

variable {P Q : Smoothing k}

open Classical in
/-- The part of degree `d` of a formal combination of cobordisms, modulo the local relations. -/
noncomputable def degClass (d : ℤ) :
    (Cob3.freeOf O ⟶ Cob3.freeOf O') →+ (Cob3l.of O ⟶ Cob3l.of O') :=
  weightSum fun C => if C.degree = d then Cob3l.homMk C else 0

open Classical in
/-- The part of degree `d` of a single cobordism. -/
theorem degClass_freeMk (d : ℤ) (C : Cobordism O O') :
    degClass d (Cob3.freeMk C) = if C.degree = d then Cob3l.homMk C else 0 :=
  weightSum_freeMk _ C

/-- The part of degree `d` of a composite of a local relation with two cobordisms vanishes. -/
theorem degClass_freeMk_comp_eq_zero (d : ℤ) (A : Cobordism P O) (B : Cobordism O' Q)
    {x : Cob3.freeOf O ⟶ Cob3.freeOf O'} (hx : x ∈ localGen O O') :
    degClass d (Cob3.freeMk A ≫ x ≫ Cob3.freeMk B) = 0 := by
  classical
  have key : ∀ C : Cobordism O O', degClass d (Cob3.freeMk A ≫ Cob3.freeMk C ≫ Cob3.freeMk B) =
      if A.degree + C.degree + B.degree = d then
        Cob3l.homMk A ≫ Cob3l.homMk C ≫ Cob3l.homMk B else 0 := by
    intro C
    rw [Cob3.freeMk_comp, Cob3.freeMk_comp, degClass_freeMk, Cob3l.homMk_comp, Cob3l.homMk_comp,
      Cobordism.degree_comp, Cobordism.degree_comp, add_assoc]
  rcases hx with ⟨C, hC, rfl⟩ | ⟨C, rfl⟩ | ⟨D, rfl⟩
  · rw [key, Cob3l.homMk_eq_zero_of_sphere C hC]
    simp
  · simp only [Preadditive.sub_comp, Preadditive.add_comp, Preadditive.comp_sub,
      Preadditive.comp_add, map_sub, map_add, key, Cobordism.degree_addClosed]
    norm_num
    split_ifs with h
    · rw [Cob3l.homMk_addClosed_one, Preadditive.add_comp, Preadditive.comp_add, sub_self]
    · simp
  · simp only [fourTuTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      one_smul, neg_smul, Preadditive.add_comp, Preadditive.neg_comp, Preadditive.comp_add,
      Preadditive.comp_neg, map_add, map_neg, key, Cobordism.degree_comp]
    rw [Cobordism.degree_tube O (a := 0) (b := 1) (c := 2) (d := 3) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide),
      Cobordism.degree_tube O (a := 2) (b := 3) (c := 0) (d := 1) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide),
      Cobordism.degree_tube O (a := 0) (b := 2) (c := 1) (d := 3) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide),
      Cobordism.degree_tube O (a := 1) (b := 3) (c := 0) (d := 2) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)]
    split_ifs with h
    · have h4 := congrArg (fun f => Cob3l.homMk A ≫ f ≫ Cob3l.homMk B) (Cob3l.homMk_fourTu D)
      simp only [Preadditive.add_comp, Preadditive.comp_add] at h4
      rw [← add_assoc, h4]
      abel
    · simp

/-- Formal combinations with the same class have the same part of every degree. -/
theorem degClass_eq_zero_of_map_eq_zero (d : ℤ) (x : Cob3.freeOf O ⟶ Cob3.freeOf O')
    (hx : (CategoryTheory.Quotient.functor (localRel k)).map x = 0) : degClass d x = 0 := by
  have h : localRel k x 0 := (CategoryTheory.Quotient.functor_map_eq_iff _ x 0).1
    (hx.trans ((CategoryTheory.Quotient.functor (localRel k)).map_zero _ _).symm)
  change x - 0 ∈ AddSubgroup.closure _ at h
  rw [sub_zero] at h
  refine weightSum_eq_zero_of_mem_closure _ (fun y hy => ?_) h
  obtain ⟨R, R', a, z, b, hz, rfl⟩ := hy
  refine weightSum_eq_zero_of_mem_closure _ (fun y hy => hy)
    (comp_mem_closure (S := {z}) (T := {y | degClass d y = 0}) (fun A B y hy => ?_) a b
      (AddSubgroup.subset_closure (Set.mem_singleton z)))
  rw [Set.mem_singleton_iff.1 hy]
  exact AddSubgroup.subset_closure (degClass_freeMk_comp_eq_zero d A B hz)

end Cob3

namespace Cob3l

/-- The homogeneous part of degree `d` of a morphism of `Cob3l k`. -/
noncomputable def degPart (d : ℤ) : (Cob3l.of O ⟶ Cob3l.of O') →+ (Cob3l.of O ⟶ Cob3l.of O') :=
  AddMonoidHom.liftOfSurjective
    ((CategoryTheory.Quotient.functor (localRel k)).mapAddHom (X := Cob3.freeOf O)
      (Y := Cob3.freeOf O'))
    ((CategoryTheory.Quotient.functor (localRel k)).map_surjective)
    ⟨Cob3.degClass d, fun x hx => Cob3.degClass_eq_zero_of_map_eq_zero d x hx⟩

/-- The part of degree `d` of the class of a cobordism. -/
theorem degPart_homMk (d : ℤ) (C : Cobordism O O') :
    degPart d (Cob3l.homMk C) = if C.degree = d then Cob3l.homMk C else 0 := by
  refine (AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ (Cob3.freeMk C)).trans ?_
  exact (Cob3.degClass_freeMk d C).trans (by split_ifs <;> rfl)

/-- The part of degree `d` is homogeneous of degree `d`. -/
theorem degPart_mem (d : ℤ) (f : Cob3l.of O ⟶ Cob3l.of O') : degPart d f ∈ homogeneous O O' d := by
  refine hom_induction (P := fun f => degPart d f ∈ homogeneous O O' d) ?_ ?_ ?_ ?_ f
  · rw [map_zero]
    exact zero_mem _
  · intro C
    rw [degPart_homMk]
    split_ifs with h
    · exact h ▸ homMk_mem_homogeneous C
    · exact zero_mem _
  · intro f g hf hg
    rw [map_add]
    exact add_mem hf hg
  · intro f hf
    rw [map_neg]
    exact neg_mem hf

/-- A morphism of degree `d` is its part of degree `d`. -/
theorem degPart_of_mem {d : ℤ} {f : Cob3l.of O ⟶ Cob3l.of O'} (hf : f ∈ homogeneous O O' d) :
    degPart d f = f :=
  AddMonoidHom.eqOn_closure (g := AddMonoidHom.id _)
    (by rintro _ ⟨C, hC, rfl⟩; exact (degPart_homMk d C).trans (if_pos hC)) hf

/-- A homogeneous morphism has no part of another degree. -/
theorem degPart_of_mem_of_ne {d e : ℤ} {f : Cob3l.of O ⟶ Cob3l.of O'}
    (hf : f ∈ homogeneous O O' e) (h : e ≠ d) : degPart d f = 0 :=
  AddMonoidHom.eqOn_closure (g := 0)
    (by rintro _ ⟨C, hC, rfl⟩; exact (degPart_homMk d C).trans (if_neg (hC.trans_ne h))) hf

/-- The part of degree `a + b` of `f ≫ g`, for `f` homogeneous of degree `a`, is `f` composed
with the part of degree `b` of `g`. -/
theorem comp_degPart {a : ℤ} {f : Cob3l.of O ⟶ Cob3l.of O'} (hf : f ∈ homogeneous O O' a)
    (g : Cob3l.of O' ⟶ Cob3l.of O'') (b : ℤ) : degPart (a + b) (f ≫ g) = f ≫ degPart b g := by
  refine hom_induction (P := fun g => degPart (a + b) (f ≫ g) = f ≫ degPart b g) ?_ ?_ ?_ ?_ g
  · simp
  · intro C
    have hC := homMk_mem_homogeneous C
    by_cases h : C.degree = b
    · rw [degPart_homMk, if_pos h, degPart_of_mem (h ▸ comp_mem_homogeneous hf hC)]
    · rw [degPart_homMk, if_neg h,
        degPart_of_mem_of_ne (comp_mem_homogeneous hf hC) fun h' => h (add_left_cancel h'),
        Limits.comp_zero]
  · intro g₁ g₂ h₁ h₂
    rw [Preadditive.comp_add, map_add, map_add, Preadditive.comp_add, h₁, h₂]
  · intro g h
    rw [Preadditive.comp_neg, map_neg, map_neg, Preadditive.comp_neg, h]

/-- The part of degree `a + b` of `f ≫ g`, for `g` homogeneous of degree `b`, is the part of
degree `a` of `f` composed with `g`. -/
theorem degPart_comp (f : Cob3l.of O ⟶ Cob3l.of O') {b : ℤ} {g : Cob3l.of O' ⟶ Cob3l.of O''}
    (hg : g ∈ homogeneous O' O'' b) (a : ℤ) : degPart (a + b) (f ≫ g) = degPart a f ≫ g := by
  refine hom_induction (P := fun f => degPart (a + b) (f ≫ g) = degPart a f ≫ g) ?_ ?_ ?_ ?_ f
  · simp
  · intro C
    have hC := homMk_mem_homogeneous C
    by_cases h : C.degree = a
    · rw [degPart_homMk, if_pos h, degPart_of_mem (h ▸ comp_mem_homogeneous hC hg)]
    · rw [degPart_homMk, if_neg h,
        degPart_of_mem_of_ne (comp_mem_homogeneous hC hg) fun h' => h (add_right_cancel h'),
        Limits.zero_comp]
  · intro f₁ f₂ h₁ h₂
    rw [Preadditive.add_comp, map_add, map_add, Preadditive.add_comp, h₁, h₂]
  · intro f h
    rw [Preadditive.neg_comp, map_neg, map_neg, Preadditive.neg_comp, h]

end Cob3l

end BarNatan
