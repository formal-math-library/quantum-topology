/-
Cobordisms that are disks but for the component through one port are linearly independent.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.Functions
import Canon.Lemmas.BarNatan.EmbeddedLocal.StarSpan
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.DiscBasisValues

/-!
# A basis of the morphisms of `Cob³/l`

Let `s` be a port of the cobordisms from `O` to `O'`.  The stars at `s`, the cobordisms without
closed components in which every component but the one through `s` is a disk, form a basis of the
morphisms of `Cob³/l` from `O` to `O'` over the integers.

For the independence the boundary circles are closed by disks, some of them with dots, and the
closed surface is evaluated by the field theory of the Frobenius algebra `ℤ[h][X]/(X² - hX)`.

## Main definitions and results

* `BarNatan.Cobordism.closedValue h t S C`: the value of the closed surface.
* `BarNatan.Cob3l.linearIndependent_isStar`: the stars at `s` are linearly independent.
* `BarNatan.Cob3l.starBasis`: the basis.
-/

open CategoryTheory Finset Polynomial Published3 ComparisonTheorems.WehrliEmbedded

namespace BarNatan

variable {k : ℕ} {O O' : Smoothing k}

namespace Cobordism

section Value

variable {R : Type*} [CommRing R] (h t : R) (S : Finset (portCircles O O').Loop)

/-- The value of the closed surface that is left of the dotted cobordism `C` when its boundary
circles are closed by disks, with one dot for each port in `S` on its component, in the field theory
of `R[X]/(X² - hX - t)`. -/
noncomputable def closedValue (C : DottedCobordism O O') : R :=
  dottedEntry h t (reread (circlesEquiv O O') C) S ∅

/-- The value of a surface with a neck. -/
theorem closedValue_neckOff (D : DottedCobordism (O.addLoops 2) O') :
    closedValue h t S D.neckOff = closedValue h t S (D.capOff ![1, 0]) +
      closedValue h t S (D.capOff ![0, 1]) - h * closedValue h t S (D.capOff ![0, 0]) := by
  have hold : ∀ x, circlesEquivTwo O O' (oldPort 2 x) = oldPort 2 (circlesEquiv O O' x) := by
    rintro (i | x | i)
    · exact i.elim0
    · rfl
    · exact Fin.elim0 i
  have hnew : ∀ j, circlesEquivTwo O O' (newPort _ _ j) = newPort O O' j := fun _ => rfl
  unfold closedValue
  rw [← neckOff_reread _ _ hold hnew, ← capOff_reread _ _ hold hnew, ← capOff_reread _ _ hold hnew,
    ← capOff_reread _ _ hold hnew, ← DottedCobordism.neck_comp, ← DottedCobordism.caps_comp,
    ← DottedCobordism.caps_comp, ← DottedCobordism.caps_comp]
  exact dottedEntry_neck_comp h t _ S ∅

/-- The value of a surface with one of the tubes of `4Tu`. -/
theorem closedValue_tube_comp {a b : Fin 4} (hab : a ≠ b) (D : DottedCobordism (O.addLoops 4) O') :
    closedValue h t S ((DottedCobordism.ofCobordism (tube O a b)).comp D) =
      closedValue h t S (D.capOff fun j => if j = a then 1 else 0) +
        closedValue h t S (D.capOff fun j => if j = b then 1 else 0) -
          h * closedValue h t S (D.capOff fun _ => 0) := by
  have hcap : ∀ d : Fin 2 → ℕ, ((DottedCobordism.ofCobordism (spread O a b)).comp D).capOff d =
      D.capOff fun j => if j = a then d 0 else if j = b then d 1 else 0 := fun d => by
    rw [← DottedCobordism.caps_comp, ← DottedCobordism.comp_assoc,
      DottedCobordism.caps_comp_spread O hab, DottedCobordism.caps_comp]
  have h1 : (fun j => if j = a then (![1, 0] : Fin 2 → ℕ) 0 else if j = b then ![1, 0] 1 else 0) =
      fun j => if j = a then 1 else 0 := by
    funext j
    simp
  have h2 : (fun j => if j = a then (![0, 1] : Fin 2 → ℕ) 0 else if j = b then ![0, 1] 1 else 0) =
      fun j => if j = b then 1 else 0 := by
    funext j
    by_cases hj : j = a
    · simp [hj, hab]
    · simp [hj]
  have h3 : (fun j => if j = a then (![0, 0] : Fin 2 → ℕ) 0 else if j = b then ![0, 0] 1 else 0) =
      fun _ => 0 := by
    funext j
    simp
  rw [← DottedCobordism.neck_comp_spread O hab, DottedCobordism.comp_assoc,
    DottedCobordism.neck_comp, closedValue_neckOff, hcap, hcap, hcap, h1, h2, h3]

/-- The value respects the relations `S`, `T` and `4Tu`. -/
theorem isLocal_closedValue :
    IsLocal fun C : Cobordism O O' => closedValue h t S (DottedCobordism.ofCobordism C) where
  sphere C hC := dottedEntry_eq_zero_of_mem_closed h t _ (Multiset.mem_map_of_mem _ hC) _ _
  torus C := by
    have h1 : componentValue h t 1 0 0 = 2 := by
      simp [componentValue, KhovanovB.rankTwoCounit, two_mul, one_add_one_eq_two]
    rw [DottedCobordism.ofCobordism_addClosed]
    exact (dottedEntry_addClosed h t (reread (circlesEquiv O O') (DottedCobordism.ofCobordism C))
      1 0 S ∅).trans ((congrArg (· * _) h1).trans (two_mul _))
  fourTu D := by
    simp only [DottedCobordism.ofCobordism_comp]
    rw [closedValue_tube_comp h t S (by decide), closedValue_tube_comp h t S (by decide),
      closedValue_tube_comp h t S (by decide), closedValue_tube_comp h t S (by decide)]
    ring

/-- The value as a product over the components. -/
theorem closedValue_eq_prod (S : Finset (Port O O')) {C : Cobordism O O'} (hC : C.closed = 0) :
    closedValue h t S (DottedCobordism.ofCobordism C) =
      ∏ K ∈ univ.image C.cls, componentValue h t (K.sup C.genus) #{x ∈ S | C.cls x = K} 0 := by
  have key := dottedEntry_eq_prod_label h t
    (reread (circlesEquiv O O') (DottedCobordism.ofCobordism C))
    (fun x => C.cls (circlesEquiv O O' x)) (fun K => K.sup C.genus) (fun _ => 0) (fun x y => ?_)
    (fun x => (C.sup_genus_cls _).symm) (fun _ => rfl) S ∅
  · have hcl : (reread (circlesEquiv O O') (DottedCobordism.ofCobordism C)).closed = 0 :=
      (congrArg (Multiset.map _) hC).trans (Multiset.map_zero _)
    have himg : (univ.image fun x => C.cls (circlesEquiv O O' x)) = univ.image C.cls := by
      ext K
      simp only [mem_image, mem_univ, true_and]
      exact (circlesEquiv O O').exists_congr_left.trans (by simp)
    unfold closedValue
    rw [key, hcl, Multiset.map_zero, Multiset.prod_zero, mul_one, himg]
    refine prod_congr rfl fun K _ => ?_
    have h0 : ∀ s : Finset (Smoothing.circles 0).Loop, s.card = 0 := fun s =>
      card_eq_zero.2 (eq_empty_of_forall_notMem fun l => Fin.elim0 l)
    rw [h0, zero_add]
    rfl
  · exact ⟨C.cls_eq_of_rel, fun h => C.rel.symm ((mem_cls C).1 ((cls_eq_iff_mem C).1 h))⟩

open scoped QuadraticAlgebra in
/-- The value of a component with a dot when `t = 0`. -/
theorem componentValue_succ (g m : ℕ) : componentValue h 0 g (m + 1) 0 = h ^ (g + m) := by
  have h1 : (ω : QuadraticAlgebra R 0 h) * ω = algebraMap R _ h * ω := by
    rw [QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_add]
  have h2 : ∀ m, (ω : QuadraticAlgebra R 0 h) ^ (m + 1) = algebraMap R _ (h ^ m) * ω := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, mul_assoc, h1, ← mul_assoc, ← map_mul, ← pow_succ]
  have h3 : ∀ g, (ω : QuadraticAlgebra R 0 h) * (2 * ω - algebraMap R _ h) ^ g =
      algebraMap R _ (h ^ g) * ω := fun g => by
    induction g with
    | zero => simp
    | succ g ih =>
      rw [pow_succ, ← mul_assoc, ih, pow_succ, map_mul]
      linear_combination 2 * algebraMap R (QuadraticAlgebra R 0 h) (h ^ g) * h1
  rw [componentValue, h2, mul_assoc, mul_assoc, pow_zero, mul_one, h3, ← mul_assoc, ← map_mul,
    ← pow_add, add_comm m, ← Algebra.smul_def, map_smul]
  simp [KhovanovB.rankTwoCounit]

end Value

/-- The ports at which the boundary circles of a star are closed by a disk with dots, to find the
star `C` at `s`: those on the circle of `s`, and those off the component of `s`. -/
def marks (s : Port O O') (C : Cobordism O O') : Finset (Port O O') :=
  univ.filter fun x => C.rel.r s x → O.OnCircle O' s x

variable {s : Port O O'} {C C' : Cobordism O O'}

/-- The value of a star is zero unless its component through `s` contains that of `C'`. -/
theorem IsStar.closedValue_eq_zero (hC : C.IsStar s) {x : Port O O'} (hx : ¬ C.rel.r s x)
    (hx' : C'.rel.r s x) :
    closedValue (X : ℤ[X]) 0 (marks s C') (DottedCobordism.ofCobordism C) = 0 := by
  rw [closedValue_eq_prod X 0 (marks s C') hC.closed]
  refine prod_eq_zero (mem_image_of_mem C.cls (mem_univ x)) ?_
  rw [C.sup_genus_cls, hC.genus_eq_zero x hx,
    card_eq_zero.2 (filter_eq_empty_iff.2 fun y hy h => ?_), componentValue_zero_zero_zero]
  have h1 := hC.onCircle x y hx ((mem_cls C).1 ((cls_eq_iff_mem C).1 h))
  exact hx (C.rel_of_onCircle (O.onCircle_trans O' ((mem_filter.1 hy).2
    (C'.rel.trans hx' (C'.rel_of_onCircle h1))) (O.onCircle_symm O' h1)))

/-- The value of a star with the components of `C'`. -/
theorem IsStar.exists_closedValue_eq (s : Port O O') (C' : Cobordism O O') :
    ∃ n, ∀ C : Cobordism O O', C.IsStar s → (∀ x y, C.rel.r x y ↔ C'.rel.r x y) →
      closedValue (X : ℤ[X]) 0 (marks s C') (DottedCobordism.ofCobordism C) =
        X ^ (C.genus s + n) := by
  refine ⟨∑ K ∈ univ.image C'.cls, (#{x ∈ marks s C' | C'.cls x = K} - 1), fun C hC h => ?_⟩
  have hcls : C.cls = C'.cls := funext fun x => ext fun y => by rw [mem_cls, mem_cls, h]
  have hpos : ∀ x, 0 < #{y ∈ marks s C' | C'.cls y = C'.cls x} := fun x => by
    refine card_pos.2 ?_
    by_cases hx : C'.rel.r s x
    · exact ⟨s, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ s, fun _ => O.onCircle_refl O' s⟩,
        C'.cls_eq_of_rel hx⟩⟩
    · exact ⟨x, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ x, fun h => absurd h hx⟩, rfl⟩⟩
  have hgenus : ∑ K ∈ univ.image C'.cls, K.sup C.genus = C.genus s := by
    rw [← hcls, sum_eq_single (C.cls s) (fun K hK hKs => ?_)
      fun h => absurd (mem_image_of_mem C.cls (mem_univ s)) h, C.sup_genus_cls]
    obtain ⟨x, -, rfl⟩ := mem_image.1 hK
    rw [C.sup_genus_cls]
    exact hC.genus_eq_zero x fun hx => hKs (C.cls_eq_of_rel hx).symm
  rw [closedValue_eq_prod X 0 (marks s C') hC.closed, hcls, ← hgenus, ← sum_add_distrib,
    ← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun K hK => ?_
  obtain ⟨x, -, rfl⟩ := mem_image.1 hK
  rw [← componentValue_succ, Nat.sub_add_cancel (hpos x)]

/-- The components of a star are known from the one through `s`. -/
theorem IsStar.rel_iff (hC : C.IsStar s) (x y : Port O O') :
    C.rel.r x y ↔ C.rel.r s x ∧ C.rel.r s y ∨ O.OnCircle O' x y := by
  refine ⟨fun h => ?_, fun h => h.elim (fun h => C.rel.trans (C.rel.symm h.1) h.2)
    C.rel_of_onCircle⟩
  by_cases hx : C.rel.r s x
  · exact Or.inl ⟨hx, C.rel.trans hx h⟩
  · exact Or.inr (hC.onCircle x y hx h)

/-- A star is known from its component through `s`. -/
theorem IsStar.ext (hC : C.IsStar s) (hC' : C'.IsStar s) (h : ∀ x, C.rel.r s x ↔ C'.rel.r s x)
    (hg : C.genus s = C'.genus s) : C = C' := by
  refine ext' (fun x y => by rw [hC.rel_iff, hC'.rel_iff, h, h]) (fun x => ?_)
    (hC.closed.trans hC'.closed.symm)
  by_cases hx : C.rel.r s x
  · rw [← C.genus_congr s x hx, ← C'.genus_congr s x ((h x).1 hx), hg]
  · rw [hC.genus_eq_zero x hx, hC'.genus_eq_zero x fun hx' => hx ((h x).2 hx')]

end Cobordism

namespace Cob3l

open Cobordism

/-- **Stars at a port are linearly independent.** -/
theorem linearIndependent_isStar (s : Port O O') :
    LinearIndependent ℤ fun C : {C : Cobordism O O' // C.IsStar s} => Cob3l.homMk C.1 := by
  refine linearIndependent_iff'.2 fun t g h => ?_
  by_contra hg
  push Not at hg
  -- a star in the relation with the largest component through `s`
  obtain ⟨C', hC', hmax⟩ := (t.filter fun C => g C ≠ 0).exists_max_image (fun C => #(C.1.cls s))
    (hg.imp fun C hC => mem_filter.2 hC)
  obtain ⟨φ, hφ⟩ := (isLocal_closedValue (X : ℤ[X]) 0 (marks s C'.1)).exists_addMonoidHom
  obtain ⟨n, hn⟩ := IsStar.exists_closedValue_eq s C'.1
  refine (mem_filter.1 hC').2 ?_
  have key : ∀ C ∈ t, g C * (φ (Cob3l.homMk C.1)).coeff (C'.1.genus s + n) =
      if C = C' then g C' else 0 := fun C hC => by
    by_cases h0 : g C = 0
    · rw [h0, zero_mul]
      split_ifs with e
      exacts [(e ▸ h0).symm, rfl]
    rw [hφ]
    by_cases hs : ∀ x, C'.1.rel.r s x → C.1.rel.r s x
    · have hcls : C'.1.cls s = C.1.cls s := eq_of_subset_of_card_le
        (fun x hx => (mem_cls _).2 (hs x ((mem_cls _).1 hx))) (hmax C (mem_filter.2 ⟨hC, h0⟩))
      have hrel : ∀ x, C.1.rel.r s x ↔ C'.1.rel.r s x := fun x => by
        rw [← mem_cls, ← mem_cls, hcls]
      rw [hn C.1 C.2 fun x y => by rw [C.2.rel_iff, C'.2.rel_iff, hrel, hrel], coeff_X_pow]
      by_cases e : C = C'
      · rw [if_pos e, e, if_pos rfl, mul_one]
      · rw [if_neg e, if_neg fun h => e (Subtype.ext (C.2.ext C'.2 hrel (by omega))), mul_zero]
    · push Not at hs
      obtain ⟨x, hx', hx⟩ := hs
      rw [C.2.closedValue_eq_zero hx hx', coeff_zero, mul_zero,
        if_neg fun e : C = C' => hx (e ▸ hx')]
  have h1 := congrArg (fun f => (φ f).coeff (C'.1.genus s + n)) h
  simp only [map_sum, map_zsmul, map_zero, finsetSum_coeff, coeff_smul, coeff_zero,
    smul_eq_mul] at h1
  rwa [sum_congr rfl key, sum_ite_eq', if_pos (mem_filter.1 hC').1] at h1

/-- **The basis of the morphisms of `Cob³/l`** from the stars at a port. -/
noncomputable def starBasis (s : Port O O') :
    Module.Basis {C : Cobordism O O' // C.IsStar s} ℤ (Cob3l.of O ⟶ Cob3l.of O') :=
  Module.Basis.mk (linearIndependent_isStar s) <| by
    rw [← starSpan_eq_top s, starSpan]
    refine Submodule.span_mono ?_
    rintro _ ⟨C, hC, rfl⟩
    exact ⟨⟨C, hC⟩, rfl⟩

/-- The members of the basis. -/
theorem starBasis_apply (s : Port O O') (C : {C : Cobordism O O' // C.IsStar s}) :
    starBasis s C = Cob3l.homMk C.1 :=
  Module.Basis.mk_apply _ _ C

end Cob3l

end BarNatan
