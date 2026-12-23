/-
Slope one for one red strand from resolutions over the corner.
-/
import Canon.Bridge.Proofs.QuantumLie.Datum
import Canon.Bridge.Proofs.Stendhal.Equiv
import Canon.FoamCategories.Webster.Proofs.OneRed.CornerResolved
import Canon.FoamCategories.Webster.Proofs.OneRed.LowFinite
import Canon.FoamCategories.Webster.Proofs.OneRed.QuotientCovers
import Canon.FoamCategories.Webster.Proofs.OneRed.RedFirstResolution
import Canon.FoamCategories.Webster.Proofs.OneRed.ShiftBound
import Canon.Lemmas.FloerLinks.Webster.Proofs.ProjectiveSpan

/-!
# Slope one from the corner

With one red strand and a black one the corner of the triples that end black maps onto the
cyclotomic quotient. Resolutions of slope `D` over the corner give resolutions in `C↑` of the
block, as the kernel of the quotient map is resolved by cut right ideals of the corner.

## Main definitions

* `FloerLinks.Webster.OneRed.cornerQuotient`: the quotient map of the corner.

## Main results

* `FloerLinks.Webster.OneRed.hasUpperResolutions_of_splice`
* `FloerLinks.Webster.OneRed.hasUpperResolutions_of_hasCornerResolutions`
-/

noncomputable section

universe u v w

open CategoryTheory Limits

open scoped Classical

attribute [local instance] IsIdempotentElem.Corner.instModule IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.OneRed

open Canon Canon.Stendhal IsIdempotentElem.Corner

section Quotient

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  (lam : Fin 1 → I → ℕ) {ν : I →₀ ℕ}

/-- With a black strand the idempotent of the triples that end black is one in the quotient. -/
theorem ofStendhal_endsBlack (hν : ν ≠ 0) :
    Canon.TensorProductAlgebra.ofStendhal P lam ν (endsBlack P lam ν) = 1 := by
  rw [endsBlack, map_sum, Finset.sum_subset (Finset.filter_subset _ _) fun w _ hw => ?_,
    ← map_sum, StendhalAlgebra.sum_e, map_one]
  have hlast : w.1.getLast? = some none := by simpa using hw
  refine Canon.TensorProductAlgebra.e_eq_zero_of_isViolated P lam ?_
  obtain ⟨l, hl⟩ : ∃ l, w.1 = l ++ [none] := ⟨_, (List.dropLast_append_getLast? _ hlast).symm⟩
  rcases l with _ | ⟨a, l⟩
  · exfalso
    have h := w.length_eq
    simp only [hl, List.nil_append, List.length_singleton, KLR.size] at h
    have h0 : Finsupp.toMultiset ν = 0 := Multiset.card_eq_zero.1 (by omega)
    exact hν (by simpa using congrArg Multiset.toFinsupp h0)
  · rcases a with _ | i
    · exfalso
      have h := w.redCount_eq
      simp [hl, redCount, redCount_append] at h
    · exact ⟨i, _, hl⟩

/-- The quotient map of the corner of the triples that end black. -/
def cornerQuotient (hν : ν ≠ 0) :
    CornerRing P lam ν →+* Canon.TensorProductAlgebra P lam ν where
  toFun a := Canon.TensorProductAlgebra.ofStendhal P lam ν a.val
  map_one' := ofStendhal_endsBlack P lam hν
  map_mul' a b := map_mul (Canon.TensorProductAlgebra.ofStendhal P lam ν) a.val b.val
  map_zero' := map_zero _
  map_add' a b := map_add (Canon.TensorProductAlgebra.ofStendhal P lam ν) a.val b.val

/-- The quotient map of the corner is onto. -/
theorem cornerQuotient_surjective (hν : ν ≠ 0) :
    Function.Surjective (cornerQuotient P lam hν) := fun z => by
  obtain ⟨r, rfl⟩ := RingQuot.mkAlgHom_surjective k (StendhalAlgebra.violatedRel P lam ν) z
  refine ⟨mk' (isIdempotentElem_endsBlack P lam ν) r, ?_⟩
  show Canon.TensorProductAlgebra.ofStendhal P lam ν (endsBlack P lam ν * r * endsBlack P lam ν) =
    Canon.TensorProductAlgebra.ofStendhal P lam ν r
  rw [map_mul, map_mul, ofStendhal_endsBlack P lam hν, one_mul, mul_one]

end Quotient

section Block

open KLR KLR.CupCap QuantumGroup FoamCat.Webster

variable {I : Type u} [Fintype I] [DecidableEq I] {C : QuantumGroup.CartanDatum I} {k : Type v}
  [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [NeZero D]
  [Fact (IsParameterPolynomials C Q)]

omit [DecidableEq I] in
/-- Scaling the symmetrisers keeps finite type. -/
theorem isFiniteType_scaledDatum (hC : C.IsFiniteType) : (scaledDatum C D).IsFiniteType :=
  fun β hβ => by
    have h : (scaledDatum C D).rootNorm β = (D : ℤ) * C.rootNorm β := by
      simp only [QuantumGroup.CartanDatum.rootNorm, QuantumGroup.CartanDatum.form, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      show β i * ((D * C.d i : ℕ) * C.toWeight β i) = _
      push_cast
      ring
    rw [h]
    exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)) (hC β hβ)

variable (hQ : IsParameterPolynomials C Q) (lam : Fin 1 → I → ℕ) (μ : I →₀ ℕ)

/-- **Slope one from the corner.** Resolutions of slope `D` over the corner and, at idempotents
that sum to one in the block, kernels resolved by cut ideals of the corner that die in the block
except at the last place, shifted there at least twice the reversal, give resolutions in `C↑`. -/
theorem hasUpperResolutions_of_splice (hC : C.IsFiniteType) (hμ : μ ≠ 0)
    (hres : HasCornerResolutions (isParameterPolynomials_scaledDatum (D := D) hQ).toOther lam μ D)
    {σ : Type w}
    {e' : σ → CornerRing (isParameterPolynomials_scaledDatum (D := D) hQ).toOther lam μ}
    (he : ∀ w, e' w * e' w = e' w) (he0 : ∀ w, e' w ∈ cornerDegree _ lam μ 0)
    {J : Type u} [Fintype J] {zz : J → σ}
    (hone : Canon.TensorProductAlgebra.ofStendhal
      (isParameterPolynomials_scaledDatum (D := D) hQ).toOther lam μ
        (∑ j, (e' (zz j)).val) = 1)
    (L : List I) (hL : (L : Multiset I) = Finsupp.toMultiset μ)
    (hsplice : ∀ j, ∃ n, IsResolved e' (cornerDegree _ lam μ) n
      (fun p t c => (p + 1 ≠ 2 * Canon.KLR.size μ - 1 →
          Canon.TensorProductAlgebra.ofStendhal _ lam μ (e' t).val = 0) ∧
        (p + 1 = 2 * Canon.KLR.size μ - 1 →
          reversalShift (scaledDatum C D).toOther lam L +
            reversalShift (scaledDatum C D).toOther lam L ≤ c))
      (fun _ : Unit => 0) (asColumn
        {r | e' (zz j) * r = r ∧ Canon.TensorProductAlgebra.ofStendhal _ lam μ r.val = 0})) :
    HasUpperResolutions C Q D lam (Finsupp.toMultiset μ) := by
  let hQ' := isParameterPolynomials_scaledDatum (D := D) hQ
  rcases subsingleton_or_nontrivial (Canon.TensorProductAlgebra hQ'.toOther lam μ) with hA | hA
  · refine ⟨0, fun m M _ => isResolvable_of_isZero (isLow_of_isZero C Q D lam _) _ ?_⟩
    refine isZero_of_deg_eq_bot C Q D lam _ M fun j => (AddSubgroup.eq_bot_iff_forall _).2
      fun x _ => ?_
    have h1 : (1 : TensorProductAlgebra Q lam (Finsupp.toMultiset μ)) = 0 :=
      (TensorProductAlgebra.otherEquiv hQ' lam (rfl : Finsupp.toMultiset μ = _)).injective
        (Subsingleton.elim _ _)
    rw [← one_smul (TensorProductAlgebra Q lam (Finsupp.toMultiset μ)) x, h1, zero_smul]
  let α := TensorProductAlgebra.otherEquiv hQ' lam (rfl : Finsupp.toMultiset μ = _)
  let φ : CornerRing hQ'.toOther lam μ →+* TensorProductAlgebra Q lam (Finsupp.toMultiset μ) :=
    α.symm.toAlgHom.toRingHom.comp (cornerQuotient hQ'.toOther lam hμ)
  have hzero : ∀ r, φ r = 0 ↔ Canon.TensorProductAlgebra.ofStendhal hQ'.toOther lam μ r.val = 0 :=
    fun r => map_eq_zero_iff α.symm α.symm.injective
  have hφ : ∀ n, ∀ a ∈ cornerDegree hQ'.toOther lam μ n,
      φ a ∈ TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q lam
        (Finsupp.toMultiset μ) n := fun n a ha => by
    show α.symm (Canon.TensorProductAlgebra.ofStendhal hQ'.toOther lam μ a.val) ∈ _
    have h := TensorProductAlgebra.otherEquiv_symm_mem_grading hQ' (lam := lam)
      (z := Canon.TensorProductAlgebra.ofStendhal hQ'.toOther lam μ a.val)
      (rfl : Finsupp.toMultiset μ = _) ⟨a.val, ha, rfl⟩
    simpa only [scaledDatum_pairing, scaledDatum_d] using h
  have hk : ∀ (c : k) a, φ (c • a) = c • φ a := fun c a => by
    show α.symm (Canon.TensorProductAlgebra.ofStendhal hQ'.toOther lam μ (c • a.val)) = _
    rw [map_smul, map_smul]
    rfl
  have hsize : 1 ≤ Canon.KLR.size μ := by
    rw [Canon.KLR.size]
    exact Multiset.card_pos.2 fun h => hμ (by simpa using congrArg Multiset.toFinsupp h)
  have hshift : (D : ℤ) * Canon.KLR.size μ ≤ reversalShift (scaledDatum C D).toOther lam L :=
    mul_size_le_of_nontrivial hQ'.toOther lam
      (QuantumGroup.CartanDatum.isFiniteType_toOther _ (isFiniteType_scaledDatum hC)) L hL
      fun i => by
        show (D : ℤ) ≤ ((D * C.d i : ℕ) : ℤ)
        exact_mod_cast Nat.le_mul_of_pos_right D (C.d_pos i)
  choose n hn using hsplice
  obtain ⟨c, hc⟩ := hres
  refine hasUpperResolutions_of_isResolved C Q D lam (Finsupp.toMultiset μ) φ hφ hk
    ((α.symm.surjective).comp (cornerQuotient_surjective hQ'.toOther lam hμ)) he he0 (zz := zz)
    (n := n) ?_ (L := 2 * Canon.KLR.size μ - 1)
    (s := reversalShift (scaledDatum C D).toOther lam L +
      reversalShift (scaledDatum C D).toOther lam L) (by omega) (fun j => ?_) ?_
    (Low := IsLowFinite (cornerDegree hQ'.toOther lam μ)) (fun n P h => h) (c := c) hc
  · show α.symm (Canon.TensorProductAlgebra.ofStendhal hQ'.toOther lam μ
      (∑ j, e' (zz j)).val) = 1
    rw [val_sum, hone, map_one]
  · rw [show {r | e' (zz j) * r = r ∧ φ r = 0} = {r | e' (zz j) * r = r ∧
        Canon.TensorProductAlgebra.ofStendhal hQ'.toOther lam μ r.val = 0} from
      Set.ext fun r => and_congr_right fun _ => hzero r]
    exact (hn j).imp fun p _ t c h => ⟨fun hp => (hzero _).2 (h.1 hp), h.2⟩
  · rw [show ((2 * Canon.KLR.size μ - 1 + 1 : ℕ) : ℤ) = 2 * (Canon.KLR.size μ : ℤ) by omega]
    linarith

omit [Fintype I] [DecidableEq I] in
/-- A triple with one red strand, leftmost, lists the colours of the block. -/
theorem exists_colours_of_head {ν : I →₀ ℕ} (z : Triple ν 1) (hz : z.1.head? = some none) :
    ∃ l : List I, z.1 = none :: l.map some ∧ (l : Multiset I) = Finsupp.toMultiset ν := by
  obtain ⟨w, hw⟩ : ∃ w, z.1 = none :: w := by
    rcases h : z.1 with _ | ⟨a, w⟩
    · simp [h] at hz
    · exact ⟨w, by simpa [h] using hz⟩
  have hm := z.2
  rw [hw, Multiset.replicate_one, ← Multiset.cons_coe, add_comm, Multiset.singleton_add,
    Multiset.cons_inj_right] at hm
  have hall : ∀ a ∈ w, ∃ i, some i = a := fun a ha => by
    have h : a ∈ (w : Multiset (Option I)) := ha
    rw [hm, Multiset.mem_map] at h
    exact h.imp fun i hi => hi.2
  obtain ⟨l, rfl⟩ : ∃ l : List I, l.map some = w := by
    refine ⟨w.reduceOption, ?_⟩
    clear hm hw
    induction w with
    | nil => rfl
    | cons a w ih =>
      obtain ⟨i, rfl⟩ := hall a (List.mem_cons_self)
      exact congrArg (some i :: ·) (ih fun b hb => hall b (List.mem_cons_of_mem _ hb))
  exact ⟨l, hw, Multiset.map_injective (Option.some_injective I) (by simpa using hm)⟩

/-- **Slope one for one red strand from the corner.** Resolutions of slope `D` over the corner
give resolutions in `C↑` of a block with a black strand. -/
theorem hasUpperResolutions_of_hasCornerResolutions (hC : C.IsFiniteType) (hμ : μ ≠ 0)
    (h : HasCornerResolutions (isParameterPolynomials_scaledDatum (D := D) hQ).toOther lam μ D) :
    HasUpperResolutions C Q D lam (Finsupp.toMultiset μ) := by
  let P := (isParameterPolynomials_scaledDatum (D := D) hQ).toOther
  let eC : Triple μ 1 → CornerRing P lam μ := fun w =>
    mk' (isIdempotentElem_endsBlack P lam μ) (StendhalAlgebra.e P lam w)
  have hcomm : ∀ w : Triple μ 1, StendhalAlgebra.e P lam w * endsBlack P lam μ =
      endsBlack P lam μ * StendhalAlgebra.e P lam w := fun w => by
    rw [endsBlack, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rcases eq_or_ne w y with rfl | hwy
    · rfl
    · rw [StendhalAlgebra.e_mul_of_ne P lam hwy, StendhalAlgebra.e_mul_of_ne P lam hwy.symm]
  have hval : ∀ w, Canon.TensorProductAlgebra.ofStendhal P lam μ (eC w).val =
      Canon.TensorProductAlgebra.e P lam w := fun w => by
    rw [val_mk', map_mul, map_mul, ofStendhal_endsBlack P lam hμ, one_mul, mul_one]
    rfl
  have hkill : ∀ w : Triple μ 1, w.1.head? ≠ some none →
      Canon.TensorProductAlgebra.e P lam w = 0 := fun w hw => by
    refine Canon.TensorProductAlgebra.e_eq_zero_of_isViolated P lam ?_
    rcases hw' : w.1 with _ | ⟨_ | i, l⟩
    · have := w.length_eq
      simp [hw'] at this
    · simp [hw'] at hw
    · exact ⟨i, l, hw'⟩
  refine hasUpperResolutions_of_splice hQ lam μ hC hμ h (e' := eC) (fun w => ?_) (fun w => ?_)
    (J := {z : Triple μ 1 // z.1.head? = some none}) (zz := Subtype.val) ?_
    (Finsupp.toMultiset μ).toList (Multiset.coe_toList _) fun j => ?_
  · show mk' _ _ * mk' _ _ = _
    rw [← mk'_mul (hcomm w), StendhalAlgebra.e_mul_self]
  · rw [mem_cornerPiece, val_mk']
    have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded (endsBlack_mem_degreePiece P lam μ)
      (Submodule.subset_span (Stendhal.HasDegree.e w) :
        StendhalAlgebra.e P lam w ∈ StendhalAlgebra.degreePiece P lam μ 0))
      (endsBlack_mem_degreePiece P lam μ)
    rwa [add_zero, add_zero] at h
  · rw [map_sum, ← map_one (Canon.TensorProductAlgebra.ofStendhal P lam μ),
      ← StendhalAlgebra.sum_e P lam, map_sum, ← Finset.sum_subtype
        (Finset.univ.filter fun w : Triple μ 1 => w.1.head? = some none) (by simp)
        fun w => Canon.TensorProductAlgebra.ofStendhal P lam μ (eC w).val,
      Finset.sum_congr rfl fun w _ => hval w]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun w _ hw => hkill w (by simpa using hw)
  · obtain ⟨l, hjl, hlm⟩ := exists_colours_of_head j.1 j.2
    have hne : l ≠ [] := fun h0 => hμ (by
      subst h0
      simpa using congrArg Multiset.toFinsupp hlm.symm)
    have hsize : Canon.KLR.size μ = l.length := by
      rw [Canon.KLR.size, ← hlm, Multiset.coe_card]
    have hrev : reversalShift (scaledDatum C D).toOther lam (Finsupp.toMultiset μ).toList =
        reversalShift (scaledDatum C D).toOther lam l :=
      reversalShift_perm _ _ (Multiset.coe_eq_coe.1 ((Multiset.coe_toList _).trans hlm.symm))
    have hlast : j.1.1.getLast? ≠ some none := by
      obtain ⟨i, l', rfl⟩ := List.exists_cons_of_ne_nil hne
      rw [hjl, List.map_cons, List.getLast?_cons_cons]
      intro hs
      obtain ⟨i', -, hi'⟩ := List.mem_map.1 (List.mem_of_getLast? hs : none ∈ (i :: l').map some)
      exact Option.some_ne_none i' hi'
    refine ⟨2 * l.length - 1, ?_⟩
    rw [show {r | eC j.1 * r = r ∧ Canon.TensorProductAlgebra.ofStendhal P lam μ r.val = 0} =
        {r : CornerRing P lam μ | r.val ∈ violatedPart P lam j.1} from Set.ext fun r =>
      and_congr_left fun _ => by
        show eC j.1 * r = r ↔ StendhalAlgebra.e P lam j.1 * r.val = r.val
        rw [← val_injective.eq_iff, val_mul, val_mk', (endsBlack_mul_e P lam hlast).1,
          (endsBlack_mul_e P lam hlast).2]]
    refine (isResolved_corner P lam μ hne hjl (isResolved_violatedPart P lam l j.1 hjl)).imp
      fun p _ t c hp => ?_
    rw [hsize]
    split_ifs at hp with hp'
    · exact ⟨fun h => absurd hp' h, fun _ => by rw [hp.2, hrev]; linarith⟩
    · exact ⟨fun _ => (hval _).trans (hkill _ hp), fun h => absurd h hp'⟩

end Block

end FloerLinks.Webster.OneRed

end
