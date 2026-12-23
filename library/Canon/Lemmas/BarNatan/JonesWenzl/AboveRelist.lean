/-
Relisting the slots of the operation on complexes bounded above.
-/
import Canon.BarNatan.BoundedAboveOperation
import Canon.Lemmas.BarNatan.JonesWenzl.SummandCorrespondence
import Canon.Lemmas.BarNatan.JonesWenzl.StackExchange
import Canon.Lemmas.BarNatan.ComplexOperation

/-!
# Relisting slots

The operation of a functor of several slots on complexes bounded above does not depend on the
order in which the slots are listed.  A choice of summands of degrees `d` is multiplied by `-1` to
the sum of the products `d c * d c'` over the pairs of slots that change their order.

## Main results

* `BarNatan.boundedAboveOperation_d_eq`: all entries of the differential.
* `BarNatan.nonempty_boundedAboveOperation_relist`: the isomorphism, for naturally isomorphic
  functors of relisted slots.
-/

open CategoryTheory Limits

namespace BarNatan

universe v v' u u'

variable {ι ι' : Type} [Fintype ι] [LinearOrder ι] [Fintype ι'] [LinearOrder ι']
variable {C : ι → Type u} [∀ a, Category.{v} (C a)] [∀ a, Preadditive (C a)]
variable {E : Type u'} [Category.{v'} E] [Preadditive E] {c : ComplexShape ℤ}

/-- Between any two degrees the entries of the differential of the operation are the entries
between the choices of summands. -/
theorem boundedAboveOperation_d_eq {F : (∀ a, C a) ⥤ E} (hF : IsSlotAdditive F)
    (hc : StepsByOne c) {Ω : ∀ a, HomologicalComplex (Mat_ (C a)) c}
    (hΩ : ∀ a, boundedAbove (Ω a)) {r s : ℤ} (x : AboveIndex Ω r) (y : AboveIndex Ω s) :
    (boundedAboveOperation F hF hc Ω hΩ).d r s x y = aboveEntry F Ω x.1 y.1 := by
  classical
  by_cases h : c.Rel r s
  · have e : (boundedAboveOperation F hF hc Ω hΩ).d r s = aboveD F Ω hΩ r s := if_pos h
    rw [e]
    rfl
  · obtain ⟨e, -, he⟩ := hc.exists_rel_iff
    rw [(boundedAboveOperation F hF hc Ω hΩ).shape r s h]
    by_contra hne
    refine h ((he r s).2 ?_)
    have := aboveEntry_ne_zero hF (fun i j => (he i j).1) (Ne.symm hne)
    rwa [x.2, y.2] at this

/-- The pairs of slots that change their order under the relisting `f`. -/
def inversionCount (f : ι' ≃ ι) (i j : ι') : ℤ := if i < j ∧ f j < f i then 1 else 0

/-- The sum of the products of the degrees over the pairs of slots that change their order. -/
def inversionDegree (f : ι' ≃ ι) (d : ι' → ℤ) : ℤ := ∑ i, ∑ j, inversionCount f i j * (d i * d j)

omit [Fintype ι] in
/-- A change of the degree in the slot `a` changes the exponent of the sign by that change times
the degrees of the slots that change their order with `a`. -/
theorem inversionDegree_add_single (f : ι' ≃ ι) (d : ι' → ℤ) (a : ι') (e : ℤ) :
    inversionDegree f (d + Pi.single a e) = inversionDegree f d +
      e * ∑ i, (inversionCount f a i + inversionCount f i a) * d i := by
  have h0 : inversionCount f a a = 0 := if_neg fun h => lt_irrefl a h.1
  simp only [inversionDegree, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib,
    Pi.single_apply, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, h0, Finset.mul_sum]
  simp only [add_zero, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The signs of a slot in the two orders differ by the degrees of the slots that change their
order with it. -/
theorem negOnePow_inversionDegree_mul (f : ι' ≃ ι) (d : ι → ℤ) (a : ι') {e : ℤ} (he : Odd e) :
    (operationSign d (f a) : ℤ) *
        ((inversionDegree f ((fun i => d (f i)) + Pi.single a e)).negOnePow : ℤ) =
      ((inversionDegree f fun i => d (f i)).negOnePow : ℤ) *
        operationSign (fun i => d (f i)) a := by
  rw [inversionDegree_add_single, operationSign, operationSign, neg_one_pow_natAbs,
    neg_one_pow_natAbs, ← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add,
    ← Int.negOnePow_add]
  refine congrArg Units.val ((Int.negOnePow_eq_iff _ _).2 ?_)
  rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp f]
  have key : Even (∑ i, ((if f i < f a then d (f i) else 0) - (if i < a then d (f i) else 0) +
      e * ((inversionCount f a i + inversionCount f i a) * d (f i)))) := by
    obtain ⟨u, rfl⟩ := he
    refine Finset.even_sum _ fun i _ => ?_
    rcases lt_trichotomy i a with hi | rfl | hi
    · rcases lt_or_gt_of_ne (f.injective.ne hi.ne) with hf | hf
      · simp [inversionCount, hi, hi.not_gt, hf, hf.not_gt]
      · refine ⟨u * d (f i), ?_⟩
        simp [inversionCount, hi, hi.not_gt, hf, hf.not_gt]
        ring
    · simp [inversionCount]
    · rcases lt_or_gt_of_ne (f.injective.ne hi.ne) with hf | hf
      · simp [inversionCount, hi, hi.not_gt, hf, hf.not_gt]
      · refine ⟨(u + 1) * d (f i), ?_⟩
        simp [inversionCount, hi, hi.not_gt, hf, hf.not_gt]
        ring
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at key
  obtain ⟨w, hw⟩ := key
  exact ⟨w, by linarith⟩

omit [Fintype ι] [LinearOrder ι] [Fintype ι'] [LinearOrder ι'] in
/-- The composite of multiples is the multiple of the composite. -/
theorem zsmul_comp_zsmul {X Y Z : E} (a b : ℤ) (g : X ⟶ Y) (h : Y ⟶ Z) :
    (a • g) ≫ (b • h) = (a * b) • (g ≫ h) := by
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul]

/-- **Relisting the slots does not change the operation on complexes bounded above**: functors
that agree naturally after a bijection of the slots have isomorphic operations on the relisted
complexes. -/
theorem nonempty_boundedAboveOperation_relist (f : ι' ≃ ι) {F : (∀ a, C a) ⥤ E}
    {H : (∀ i, C (f i)) ⥤ E} (α : F ≅ slotComp f H) (hF : IsSlotAdditive F)
    (hH : IsSlotAdditive H) (hc : StepsByOne c) (Ω : ∀ a, HomologicalComplex (Mat_ (C a)) c)
    (hΩ : ∀ a, boundedAbove (Ω a)) :
    Nonempty (boundedAboveOperation F hF hc Ω hΩ ≅
      boundedAboveOperation H hH hc (fun i => Ω (f i)) fun i => hΩ (f i)) := by
  classical
  obtain ⟨e, ho, he⟩ := hc.exists_rel_iff
  let d : ∀ r, AboveIndex (fun i => Ω (f i)) r → ι' → ℤ := fun _ x i => (x.1 i).1
  let ρ : ∀ r, AboveIndex Ω r → AboveIndex (fun i => Ω (f i)) r := fun r x =>
    ⟨fun i => x.1 (f i), (Equiv.sum_comp f fun a => ((x.1 a).1 : ℤ)).trans x.2⟩
  have hρ : ∀ r, Function.Bijective (ρ r) := fun r => by
    refine ⟨fun x y h => Subtype.ext (funext fun a => ?_), fun z => ?_⟩
    · obtain ⟨i, rfl⟩ := f.surjective a
      exact congrFun (congrArg Subtype.val h) i
    · let w := Equiv.piCongrLeft (fun a => ComplexSummand (Ω a)) f z.1
      have hw : ∀ i, w (f i) = z.1 i := fun i =>
        Equiv.piCongrLeft_apply_apply (fun a => ComplexSummand (Ω a)) f z.1 i
      refine ⟨⟨w, ?_⟩, Subtype.ext (funext hw)⟩
      rw [← Equiv.sum_comp f]
      simp only [hw]
      exact z.2
  refine ⟨HomologicalComplex.isoOfSummandCorrespondence
    (T := fun r => AboveIndex (fun i => Ω (f i)) r)
    (O := fun r t => H.obj fun i => ((Ω (f i)).X (t.1 i).1).X (t.1 i).2) ρ (fun r t => t)
    (fun r => (hρ r).1) (fun r => Function.injective_id)
    (fun r x => signedIso (inversionDegree f (d r (ρ r x)))
      (α.app fun a => ((Ω a).X (x.1 a).1).X (x.1 a).2)) (fun r t => Iso.refl _)
    (fun r t ht => ?_) (fun r t ht => ?_)
    (fun r s t t' => aboveEntry H (fun i => Ω (f i)) t.1 t'.1)
    (fun r s hrs x y => ?_) (fun r s hrs x y => ?_)⟩
  · obtain ⟨x, hx⟩ := (hρ r).2 t
    exact absurd hx (ht x)
  · exact absurd rfl (ht t)
  · rw [boundedAboveOperation_d_eq hF hc hΩ x y]
    change (∑ a, _) ≫ (((inversionDegree f (d s (ρ s y))).negOnePow : ℤ) • α.hom.app _) =
      (((inversionDegree f (d r (ρ r x))).negOnePow : ℤ) • α.hom.app _) ≫ (∑ i, _)
    refine (Preadditive.sum_comp _ _ _).trans ((Equiv.sum_comp f _).symm.trans
      (Eq.trans ?_ (Preadditive.comp_sum _ _ _).symm))
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (zsmul_comp_zsmul _ _ _ _).trans
      (Eq.trans ?_ (zsmul_comp_zsmul _ _ _ _).symm)
    refine (congrArg (_ • ·) (α.hom.naturality _)).trans ?_
    by_cases hdeg : ((x.1 (f i)).1 : ℤ) + e = (y.1 (f i)).1 ∧
        ∀ j, j ≠ i → x.1 (f j) = y.1 (f j)
    · refine congrArg₂ (· • ·) ?_ (congrArg (_ ≫ ·) ?_)
      · have hd : d s (ρ s y) = d r (ρ r x) + Pi.single i e := by
          funext j
          by_cases hj : j = i
          · subst hj
            simp only [Pi.add_apply, Pi.single_eq_same]
            exact hdeg.1.symm
          · simp only [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero]
            exact congrArg (fun w : ComplexSummand (Ω (f j)) => (w.1 : ℤ)) (hdeg.2 j hj).symm
        rw [hd]
        exact negOnePow_inversionDegree_mul f (fun a => ((x.1 a).1 : ℤ)) i ho
      · refine congrArg H.map (funext fun j => ?_)
        by_cases hj : j = i
        · subst hj
          exact (if_pos rfl).trans (if_pos rfl).symm
        · exact (if_neg (f.injective.ne hj)).trans (if_neg hj).symm
    · have hz : ∃ j, (if j = i then summandD (Ω (f j)) (x.1 (f j)) (y.1 (f j))
          else summandId (Ω (f j)) (x.1 (f j)) (y.1 (f j))) = 0 := by
        rw [not_and_or, not_forall] at hdeg
        rcases hdeg with h | ⟨j, h⟩
        · refine ⟨i, (if_pos rfl).trans ?_⟩
          rw [summandD, (Ω (f i)).shape _ _ fun hr => h ((he _ _).1 hr).symm]
          rfl
        · rw [Classical.not_imp] at h
          exact ⟨j, (if_neg h.1).trans (dif_neg h.2)⟩
      obtain ⟨j, hj⟩ := hz
      have h1 : H.map ((fun l => if l = i then summandD (Ω (f l)) (x.1 (f l)) (y.1 (f l))
          else summandId (Ω (f l)) (x.1 (f l)) (y.1 (f l)) :
          ∀ l, ((Ω (f l)).X (x.1 (f l)).1).X (x.1 (f l)).2 ⟶
            ((Ω (f l)).X (y.1 (f l)).1).X (y.1 (f l)).2) :
          (fun l => ((Ω (f l)).X (x.1 (f l)).1).X (x.1 (f l)).2) ⟶
            (fun l => ((Ω (f l)).X (y.1 (f l)).1).X (y.1 (f l)).2)) = 0 :=
        hH.map_eq_zero _ j hj
      refine (congrArg (_ • ·) ((congrArg (_ ≫ ·) ?_).trans comp_zero)).trans
        ((smul_zero _).trans ((smul_zero _).symm.trans
          (congrArg (_ • ·) ((congrArg (_ ≫ ·) h1).trans comp_zero).symm)))
      refine hH.map_eq_zero _ j ?_
      refine Eq.trans ?_ hj
      by_cases hji : j = i
      · subst hji
        exact (if_pos rfl).trans (if_pos rfl).symm
      · exact (if_neg (f.injective.ne hji)).trans (if_neg hji).symm
  · exact (Category.comp_id _).trans
      ((boundedAboveOperation_d_eq hH hc (fun i => hΩ (f i)) x y).trans
        (Category.id_comp _).symm)

end BarNatan
