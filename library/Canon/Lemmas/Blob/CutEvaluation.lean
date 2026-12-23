import Canon.Lemmas.Blob.CutChains
import Canon.Lemmas.Blob.DegreeHomology
import Mathlib.Data.Finset.Sort

/-!
# From cut points to a simplicial module

An evaluation `η` of fields at each finite decreasing tuple of cut points, compatible with the
deletion of a point, turns the chains of cut points without blobs into strict chains with
coefficients in a simplicial module. With cone points and exact columns this identifies the
homology of the blob chains with the homology of the simplicial module.

## Main results

* `BlobComplex.exists_homologyEquiv_faceSum`: the homology of blob chains is that of the face
  complex.
-/

namespace BlobComplex

open Finsupp Blob.StrictChains

variable {k β O F : Type*} [CommRing k] [LinearOrder β] [LinearOrder O] [AddCommGroup F]
  [Module k F] {X : ℕ → Type*} [∀ n, AddCommGroup (X n)] [∀ n, Module k (X n)]

/-- The cut points of a set, in decreasing order. -/
def cutTuple {n : ℕ} (Q : Finset Oᵒᵈ) (h : Q.card = n + 1) : Fin (n + 1) → O :=
  fun i => OrderDual.ofDual (Q.orderEmbOfFin h i)

/-- The tuple of a set of cut points decreases strictly. -/
theorem strictAnti_cutTuple {n : ℕ} (Q : Finset Oᵒᵈ) (h : Q.card = n + 1) :
    StrictAnti (cutTuple Q h) := fun _ _ hij => (Q.orderEmbOfFin h).strictMono hij

/-- The set of cut points of a tuple. -/
def cutSet {n : ℕ} (v : Fin (n + 1) → O) : Finset Oᵒᵈ :=
  Finset.univ.image fun i => OrderDual.toDual (v i)

theorem card_cutSet {n : ℕ} {v : Fin (n + 1) → O} (hv : StrictAnti v) :
    (cutSet v).card = n + 1 := by
  rw [cutSet, Finset.card_image_of_injective _ fun i j h => hv.injective
    (OrderDual.toDual.injective h)]
  simp

theorem cutTuple_cutSet {n : ℕ} {v : Fin (n + 1) → O} (hv : StrictAnti v)
    (h : (cutSet v).card = n + 1) : cutTuple (cutSet v) h = v := by
  have e := Finset.orderEmbOfFin_unique h (f := fun i => OrderDual.toDual (v i))
    (fun i => Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩) hv
  funext i
  rw [cutTuple, ← congrFun e i]
  rfl

theorem cutSet_cutTuple {n : ℕ} (Q : Finset Oᵒᵈ) (h : Q.card = n + 1) :
    cutSet (cutTuple Q h) = Q := by
  simp [cutSet, cutTuple, Finset.image_orderEmbOfFin_univ]

/-- Deleting the point numbered `i` from a set of cut points deletes that entry of its tuple. -/
theorem cutTuple_erase {n : ℕ} (Q : Finset Oᵒᵈ) (h : Q.card = n + 2) (i : Fin (n + 2))
    (h' : (Q.erase (Q.orderEmbOfFin h i)).card = n + 1) :
    cutTuple (Q.erase (Q.orderEmbOfFin h i)) h' = cutTuple Q h ∘ i.succAbove := by
  have e := Finset.orderEmbOfFin_unique h' (f := Q.orderEmbOfFin h ∘ i.succAbove)
    (fun j => Finset.mem_erase.2 ⟨fun he => Fin.succAbove_ne i j
      ((Q.orderEmbOfFin h).injective he), Q.orderEmbOfFin_mem h _⟩)
    ((Q.orderEmbOfFin h).strictMono.comp (Fin.strictMono_succAbove i))
  funext j
  simp only [cutTuple, Function.comp_apply]
  rw [← congrFun e j]
  rfl

/-- The sign of the place of a cut point is the sign of its index. -/
theorem placeSign_orderEmbOfFin {n : ℕ} (Q : Finset Oᵒᵈ) (h : Q.card = n) (i : Fin n) :
    placeSign k Q (Q.orderEmbOfFin h i) = (-1 : k) ^ (i : ℕ) := by
  have e : Q.filter (· < Q.orderEmbOfFin h i) = (Finset.Iio i).image (Q.orderEmbOfFin h) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iio]
    constructor
    · rintro ⟨hx, hlt⟩
      obtain ⟨j, rfl⟩ : ∃ j, Q.orderEmbOfFin h j = x := by
        rw [← Set.mem_range, Finset.range_orderEmbOfFin]
        exact hx
      exact ⟨j, (Q.orderEmbOfFin h).lt_iff_lt.1 hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Q.orderEmbOfFin_mem h j, (Q.orderEmbOfFin h).lt_iff_lt.2 hj⟩
  rw [placeSign, e, Finset.card_image_of_injective _ (Q.orderEmbOfFin h).injective, Fin.card_Iio]

variable (η : ∀ n, (Fin (n + 1) → O) → F →ₗ[k] X n)

/-- The evaluation on one set of cut points. -/
noncomputable def evalSet (n : ℕ) (Q : Finset Oᵒᵈ) : F →ₗ[k] strictModule (k := k) (X := X) O n :=
  if h : Q.card = n + 1 then LinearMap.codRestrict _
    ((Finsupp.lsingle (cutTuple Q h)).comp (η n (cutTuple Q h))) fun _ =>
      mem_strictModule.2 (isStrict_single (strictAnti_cutTuple Q h) _)
  else 0

variable (β) in
/-- The evaluation of the chains without blobs. -/
noncomputable def evalChains (n : ℕ) :
    (Finset β →₀ Finset Oᵒᵈ →₀ F) →ₗ[k] strictModule (k := k) (X := X) O n :=
  (Finsupp.lsum k fun Q => evalSet η n Q).comp (Finsupp.lapply ∅)

omit [LinearOrder β] in
theorem evalChains_single (n : ℕ) (Q : Finset Oᵒᵈ) (x : F) :
    evalChains β η n (single ∅ (single Q x)) = evalSet η n Q x := by
  simp [evalChains]

omit [LinearOrder β] in
theorem evalChains_single_of_ne (n : ℕ) {S : Finset β} (hS : S ≠ ∅) (e : Finset Oᵒᵈ →₀ F) :
    evalChains β η n (single S e) = 0 := by
  classical
  simp [evalChains, hS.symm]

theorem coe_evalSet (n : ℕ) (Q : Finset Oᵒᵈ) (h : Q.card = n + 1) (x : F) :
    (evalSet η n Q x : Chains O X n) = single (cutTuple Q h) (η n (cutTuple Q h) x) := by
  rw [evalSet, dif_pos h]
  rfl

/-- The component of an evaluated chain at a strict tuple. -/
theorem evalChains_apply (n : ℕ) (e : Finset β →₀ Finset Oᵒᵈ →₀ F) {v : Fin (n + 1) → O}
    (hv : StrictAnti v) : (evalChains β η n e).1 v = η n v (e ∅ (cutSet v)) := by
  classical
  induction e using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single S c =>
    by_cases hS : S = ∅
    · subst hS
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb =>
        rw [Finsupp.single_add, map_add, Submodule.coe_add, Finsupp.add_apply, ha, hb]
        simp
      | single Q x =>
        rw [evalChains_single, Finsupp.single_eq_same]
        by_cases hQ : Q = cutSet v
        · subst hQ
          rw [coe_evalSet η n _ (card_cutSet hv), cutTuple_cutSet hv, Finsupp.single_eq_same,
            Finsupp.single_eq_same]
        · rw [Finsupp.single_eq_of_ne (Ne.symm hQ), map_zero]
          by_cases h : Q.card = n + 1
          · rw [coe_evalSet η n Q h]
            exact Finsupp.single_eq_of_ne fun e => hQ (by rw [e, cutSet_cutTuple])
          · simp [evalSet, h]
    · rw [evalChains_single_of_ne η n hS, Finsupp.single_eq_of_ne (Ne.symm hS)]
      simp

variable {C : Finset β → Finset Oᵒᵈ → Submodule k F} (S : FaceData k X)

/-- With cone points, exact columns and an evaluation commuting with the faces, the blob chains
have the homology of the face complex. -/
theorem exists_homologyEquiv_faceSum [Nonempty O] [NoMaxOrder O]
    (hS : ∀ S Q, ∀ b ∈ S, C S Q ≤ C (S.erase b) Q)
    (hQ : ∀ S Q, ∀ q ∈ Q, C S Q ≤ C S (Q.erase q))
    (cone : ∀ (S : Finset β) (c : Finset Oᵒᵈ →₀ F), (∀ Q, c Q ∈ C S Q) →
      ∃ v, ∀ Q, v ∈ Q ∨ c Q ∈ C S (insert v Q))
    (hface : ∀ n (v : Fin (n + 2) → O), StrictAnti v → ∀ x ∈ C ∅ (cutSet v), ∀ i,
      S.d n i (η (n + 1) v x) = η n (v ∘ Fin.succAbove i) x)
    (hkill : ∀ n (v : Fin (n + 1) → O), StrictAnti v → ∀ (b : β), ∀ x ∈ C {b} (cutSet v),
      η n v x = 0)
    (hsurj : ∀ n (v : Fin (n + 1) → O), StrictAnti v → ∀ y, ∃ x ∈ C ∅ (cutSet v), η n v x = y)
    (column : ∀ (n : ℕ) (v : Fin (n + 1) → O), StrictAnti v → ∀ c : Finset β →₀ F,
      (∀ S, c S ∈ C S (cutSet v)) → boundary k β F c = 0 → η n v (c ∅) = 0 →
      ∃ y : Finset β →₀ F, (∀ S, y S ∈ C S (cutSet v)) ∧ boundary k β F y = c)
    (n : ℕ) :
    Nonempty (BlobHomology C n ≃ₗ[k] DegreeHomology (faceSum S) n) := by
  classical
  obtain ⟨e₂⟩ := Blob.StrictChains.exists_homologyEquiv S O n
  let R : Finset Oᵒᵈ → Submodule k F := fun Q =>
    ⨅ (m : ℕ) (h : Q.card = m + 1), LinearMap.ker (η m (cutTuple Q h))
  have hR : ∀ {m : ℕ} {v : Fin (m + 1) → O}, StrictAnti v → ∀ {x : F},
      x ∈ R (cutSet v) → η m v x = 0 := fun {m v} hv {x} hx => by
    have h1 := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hx m) (card_cutSet hv)
    rwa [LinearMap.mem_ker, cutTuple_cutSet hv] at h1
  refine (@BlobComplex.exists_homologyEquiv k β Oᵒᵈ F _ _ (OrderDual.instLinearOrder O) _ _ C
    hS hQ cone R (fun Q c hQne hc hd h0 => by
    obtain ⟨m, hm⟩ : ∃ m, Q.card = m + 1 := ⟨Q.card - 1, by have := hQne.card_pos; omega⟩
    have hv := strictAnti_cutTuple Q hm
    have := column m _ hv c (by simpa [cutSet_cutTuple] using hc) hd
      (hR hv (by rwa [cutSet_cutTuple]))
    simpa [cutSet_cutTuple] using this)
    (fun i => strictModule (k := k) (X := X) O i) _ _ (strictBd S O) (fun i => evalChains β η i)
    (fun i e he => ?_) (fun i g => ?_) (fun i e he => ?_) n).map fun e₁ => e₁.trans e₂
  · have hsum : e = ∑ T ∈ e.support, ∑ Q ∈ (e T).support, single T (single Q (e T Q)) := by
      conv_lhs => rw [← Finsupp.sum_single e]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [← Finsupp.single_finsetSum]
      exact congrArg _ (Finsupp.sum_single (e T)).symm
    rw [hsum]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun Q hQs => ?_
    have hx := (he T Q).1
    have hn : T.card + Q.card = i + 1 + 1 := by
      by_contra h
      exact Finsupp.mem_support_iff.1 hQs ((he T Q).2 h)
    have htot : totalBoundary k β Oᵒᵈ F (single T (single Q (e T Q))) =
        boundary k β _ (single T (single Q (e T Q))) +
          single T (((-1 : k) ^ T.card) • boundary k Oᵒᵈ F (single Q (e T Q))) := by
      simp [totalBoundary]
    rw [htot, map_add, boundary_single, boundary_single, map_sum]
    by_cases hT : T = ∅
    · subst hT
      simp only [Finset.sum_empty, Finset.card_empty, pow_zero, one_smul, zero_add]
      have hQ' : Q.card = i + 2 := by simpa using hn
      rw [Finsupp.single_finsetSum, map_sum, evalChains_single]
      refine Subtype.ext ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      change _ = bd S i (evalSet η (i + 1) Q (e ∅ Q)).1
      rw [coe_evalSet η (i + 1) Q hQ', bd_single]
      refine (Finset.sum_bij (fun j _ => Q.orderEmbOfFin hQ' j)
        (fun j _ => Q.orderEmbOfFin_mem hQ' j)
        (fun a _ b _ h => (Q.orderEmbOfFin hQ').injective h)
        (fun b hb => ?_) fun j _ => ?_).symm
      · have hb' : b ∈ Set.range (Q.orderEmbOfFin hQ') := by
          rw [Finset.range_orderEmbOfFin]
          exact hb
        obtain ⟨j, hj⟩ := hb'
        exact ⟨j, Finset.mem_univ j, hj⟩
      symm
      have h' : (Q.erase (Q.orderEmbOfFin hQ' j)).card = i + 1 := by
        rw [Finset.card_erase_of_mem (Q.orderEmbOfFin_mem hQ' j), hQ']
        rfl
      rw [evalChains_single, coe_evalSet η i _ h', cutTuple_erase Q hQ' j h',
        placeSign_orderEmbOfFin, map_smul, ← Finsupp.smul_single,
        hface i _ (strictAnti_cutTuple Q hQ') _ (by rwa [cutSet_cutTuple]) j]
    · rw [evalChains_single_of_ne η (i + 1) hT, map_zero, evalChains_single_of_ne η i hT,
        add_zero]
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [Finsupp.smul_single]
      by_cases hb' : T.erase b = ∅
      · have hTb : T = {b} := by
          rw [← Finset.insert_erase hb, hb']
          rfl
        rw [hb', evalChains_single, map_smul]
        by_cases h : Q.card = i + 1
        · have : η i (cutTuple Q h) (e T Q) = 0 :=
            hkill i _ (strictAnti_cutTuple Q h) b _ (by rwa [cutSet_cutTuple, ← hTb])
          refine (smul_eq_zero_of_right _ (Subtype.ext ?_))
          rw [coe_evalSet η i Q h, this, Finsupp.single_zero]
          rfl
        · simp [evalSet, h]
      · rw [evalChains_single_of_ne η i hb']
  · have hg : IsStrict i g.1 := mem_strictModule.1 g.2
    choose! x hx hxy using fun v (hv : StrictAnti v) => hsurj i v hv (g.1 v)
    refine ⟨∑ v ∈ g.1.support, single ∅ (single (cutSet v) (x v)),
      sum_mem fun v hv => single_mem_cutChains (hx v (hg v (Finsupp.mem_support_iff.1 hv)))
        (by rw [card_cutSet (hg v (Finsupp.mem_support_iff.1 hv))]; simp), Subtype.ext ?_⟩
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
    conv_rhs => rw [← Finsupp.sum_single g.1]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv' := hg v (Finsupp.mem_support_iff.1 hv)
    rw [evalChains_single, coe_evalSet η i _ (card_cutSet hv'), cutTuple_cutSet hv', hxy v hv']
  · constructor
    · intro h Q hQne
      refine (Submodule.mem_iInf _).2 fun m => (Submodule.mem_iInf _).2 fun hm => ?_
      rw [LinearMap.mem_ker]
      by_cases hmi : m = i
      · subst hmi
        have := evalChains_apply η m e (strictAnti_cutTuple Q hm)
        rw [h, cutSet_cutTuple] at this
        exact this.symm
      · rw [(he ∅ Q).2 (by simp only [Finset.card_empty]; omega), map_zero]
    · intro h
      refine Subtype.ext (Finsupp.ext fun v => ?_)
      by_cases hv : StrictAnti v
      · rw [evalChains_apply η i e hv]
        exact hR hv (h _ (Finset.univ_nonempty.image _))
      · by_contra hne
        exact hv (mem_strictModule.1 (evalChains β η i e).2 v hne)

end BlobComplex
