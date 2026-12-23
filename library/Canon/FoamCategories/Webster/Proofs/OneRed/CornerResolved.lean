/-
The kernel at a triple with the red strand leftmost, resolved over the corner.
-/
import Canon.FoamCategories.Webster.Proofs.OneRed.CornerResolutions
import Canon.FoamCategories.Webster.Proofs.OneRed.ResolvedTransfer
import Canon.FoamCategories.Webster.Proofs.OneRed.ReversalShift
import Canon.FoamCategories.Webster.Proofs.OneRed.Reverse

/-!
# Resolved kernels over the corner

A set resolved with all summands in a corner is resolved over the corner. Where the last summands
are copies of one ideal outside, and all of that ideal is resolved over the corner, the steps are
continued by that resolution. So over the corner of the triples that end black the kernel at a
triple with the red strand leftmost is resolved in `2 n - 1` steps.

## Main statements

* `FloerLinks.Webster.OneRed.IsResolved.splice`
* `FloerLinks.Webster.OneRed.isResolved_corner`
-/

noncomputable section

namespace FloerLinks.Webster.OneRed

open Matrix

universe u v w

variable {k : Type u} {T : Type v} [CommRing k] [Ring T] [Algebra k T] {σ : Type w}
  {e : σ → T} {deg : ℤ → Submodule k T}

section Splice

attribute [local instance] IsIdempotentElem.Corner.instModule IsIdempotentElem.Corner.instAlgebra

open IsIdempotentElem

variable [GradedAlgebra deg] {e₀ : T} (he₀ : IsIdempotentElem e₀) (h₀ : e₀ ∈ deg 0)

/-- The idempotents of the corner. -/
abbrev cornerIdems (e : σ → T) : σ → he₀.Corner := fun s => Corner.mk' he₀ (e s)

/-- The columns of corner elements that lie in a set. -/
def cornerColumns {ι : Type} (K : Set (ι → T)) : Set (ι → he₀.Corner) :=
  {v | (fun a => (v a).val) ∈ K}

/-- A product of a resolved set by an injective homogeneous matrix. -/
theorem IsResolved.mulVec_image {n : ℕ} {S : ℕ → σ → ℤ → Prop} {ι κ : Type}
    [Fintype κ] {c : ι → ℤ} {b : κ → ℤ} {d : Matrix ι κ T} {K : Set (κ → T)}
    (hd : ∀ a x, d a x ∈ deg (b x - c a)) (hinj : ∀ v ∈ K, d *ᵥ v = 0 → v = 0)
    (hK : IsResolved e deg n S b K) : IsResolved e deg n S c ((d *ᵥ ·) '' K) := by
  cases n with
  | zero =>
    have hK0 : K = {0} := hK
    subst hK0
    show (d *ᵥ ·) '' ({0} : Set (κ → T)) = ({0} : Set (ι → T))
    rw [Set.image_singleton, mulVec_zero]
  | succ n =>
    obtain ⟨κ', _, t, b', d', hS, hd', hr, rfl, hker⟩ := hK
    refine ⟨κ', inferInstance, t, b', d * d', hS, fun a y => sum_mem fun x _ => ?_, fun a y => ?_,
      Set.ext fun v => ⟨?_, ?_⟩, ?_⟩
    · convert SetLike.GradedMul.mul_mem (hd a x) (hd' x y) using 2
      ring
    · rw [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by rw [mul_assoc, hr]
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w, hw, (mulVec_mulVec _ _ _).symm⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨_, ⟨w, hw, rfl⟩, mulVec_mulVec _ _ _⟩
    · convert hker using 1
      refine Set.ext fun v => ⟨fun hv => ⟨hv.1, hinj _ ⟨v, hv.1, rfl⟩ ?_⟩, fun hv => ⟨hv.1, ?_⟩⟩
      · rw [mulVec_mulVec]
        exact hv.2
      · rw [← mulVec_mulVec, hv.2, mulVec_zero]

omit [GradedAlgebra deg] in
/-- Corner values of a product with a matrix cut to the corner. -/
theorem val_corner_mulVec {ι κ : Type} [Fintype κ] {d : Matrix ι κ T} {v : κ → he₀.Corner}
    (hd : ∀ a b, e₀ * d a b * e₀ = d a b) (a : ι) :
    ((d.map (Corner.mk' he₀) *ᵥ v) a).val = (d *ᵥ fun b => (v b).val) a := by
  simp [mulVec, dotProduct, hd]

/-- The step into the corner. -/
theorem cornerColumns_image {ι κ : Type} [Fintype κ] {t : κ → σ} {d : Matrix ι κ T}
    (ht : ∀ b, e₀ * e (t b) = e (t b) ∧ e (t b) * e₀ = e (t b))
    (hd : ∀ a b, e₀ * d a b * e₀ = d a b) :
    cornerColumns he₀ ((d *ᵥ ·) '' cutColumns e t) =
      (d.map (Corner.mk' he₀) *ᵥ ·) '' cutColumns (cornerIdems he₀ e) t := by
  refine Set.ext fun v => ⟨?_, ?_⟩
  · rintro ⟨w, hw, hwv⟩
    have hl : ∀ b, e₀ * w b = w b := fun b => by rw [← hw b, ← mul_assoc, (ht b).1]
    refine ⟨fun b => Corner.mk' he₀ (w b), fun b => Corner.val_injective ?_, funext fun a =>
      Corner.val_injective ?_⟩
    · simp only [Corner.val_mul, Corner.val_mk', (ht b).1, (ht b).2]
      rw [← mul_assoc, ← mul_assoc, (ht b).2, hw b, hl b]
    · rw [val_corner_mulVec he₀ hd]
      show ∑ b, d a b * (e₀ * w b * e₀) = _
      simp only [hl, ← mul_assoc, ← Finset.sum_mul]
      rw [show ∑ b, d a b * w b = (v a).val from congrFun hwv a, Corner.val_mul_self]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨fun b => (w b).val, fun b => ?_, funext fun a => (val_corner_mulVec he₀ hd a).symm⟩
    have h := congrArg Corner.val (hw b)
    simpa [(ht b).1, (ht b).2] using h

omit [GradedAlgebra deg] in
/-- The kernel of the step in the corner. -/
theorem cornerColumns_cycles {ι κ : Type} [Fintype κ] {t : κ → σ} {d : Matrix ι κ T}
    (ht : ∀ b, e₀ * e (t b) = e (t b) ∧ e (t b) * e₀ = e (t b))
    (hd : ∀ a b, e₀ * d a b * e₀ = d a b) :
    cornerColumns he₀ {v | v ∈ cutColumns e t ∧ d *ᵥ v = 0} =
      {v | v ∈ cutColumns (cornerIdems he₀ e) t ∧ d.map (Corner.mk' he₀) *ᵥ v = 0} := by
  refine Set.ext fun v => ⟨fun ⟨hv, hv0⟩ => ⟨fun b => Corner.val_injective ?_, funext fun a =>
    Corner.val_injective ((val_corner_mulVec he₀ hd a).trans (congrFun hv0 a))⟩,
    fun ⟨hv, hv0⟩ => ⟨fun b => ?_, funext fun a => ?_⟩⟩
  · simpa [(ht b).1, (ht b).2] using hv b
  · simpa [(ht b).1, (ht b).2] using congrArg Corner.val (hv b)
  · rw [← val_corner_mulVec he₀ hd, hv0]
    rfl

/-- Cutting to the corner keeps the degree. -/
theorem mk'_mem_cornerPiece {r : T} {i : ℤ} (hr : r ∈ deg i) :
    Corner.mk' he₀ r ∈ cornerPiece deg he₀ h₀ i := by
  rw [mem_cornerPiece, Corner.val_mk']
  simpa using SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem h₀ hr) h₀

/-- A resolution whose summands lie in the corner is one over the corner. -/
theorem IsResolved.toCorner (he : ∀ s, e s * e s = e s) {n : ℕ} :
    ∀ {S : ℕ → σ → ℤ → Prop} {ι : Type} {c : ι → ℤ} {K : Set (ι → T)},
      (∀ p, p < n → ∀ s a, S p s a → e₀ * e s = e s ∧ e s * e₀ = e s) →
      (∀ v ∈ K, ∀ a, e₀ * v a = v a) → IsResolved e deg n S c K →
        IsResolved (cornerIdems he₀ e) (cornerPiece deg he₀ h₀) n S c (cornerColumns he₀ K) := by
  induction n with
  | zero =>
    intro S ι c K _ _ h
    have hK0 : K = {0} := h
    subst hK0
    exact Set.ext fun v => ⟨fun hv => funext fun a => Corner.val_injective (congrFun hv a),
      fun hv => funext fun a => by rw [congrFun hv a]; rfl⟩
  | succ n ih =>
    intro S ι c K hS₀ hleft h
    classical
    obtain ⟨κ, _, t, c', d, hS, hd, hr, rfl, hker⟩ := h
    have ht : ∀ b, e₀ * e (t b) = e (t b) ∧ e (t b) * e₀ = e (t b) :=
      fun b => hS₀ 0 n.succ_pos _ _ (hS b)
    have hd₀ : ∀ a b, e₀ * d a b * e₀ = d a b := fun a b => by
      have hl := hleft _ ⟨_, single_mem_cutColumns he b, rfl⟩ a
      simp only [mulVec_single_idem hr b] at hl
      rw [hl, ← hr a b, mul_assoc, (ht b).2]
    refine ⟨κ, inferInstance, t, c', d.map (Corner.mk' he₀), hS,
      fun a b => mk'_mem_cornerPiece he₀ h₀ (hd a b), fun a b => Corner.val_injective ?_,
      cornerColumns_image he₀ ht hd₀, ?_⟩
    · simp [hd₀, (ht b).1, (ht b).2, hr]
    · rw [← cornerColumns_cycles he₀ ht hd₀]
      exact ih (fun p hp => hS₀ (p + 1) (Nat.succ_lt_succ hp))
        (fun v hv b => by rw [← hv.1 b, ← mul_assoc, (ht b).1]) hker

/-- **The splice.** A resolution whose last summands are copies of one ideal, continued over a
corner in which the whole of that ideal is resolved. -/
theorem IsResolved.splice (he : ∀ s, e s * e s = e s) {z' : σ} {δ : ℤ} {m : ℕ}
    {S' : ℕ → σ → ℤ → Prop} {K' : Set T}
    (hK' : IsResolved e deg m S' (fun _ => 0) (asColumn K'))
    (hS' : ∀ p, p < m → ∀ s a, S' p s a → e₀ * e s = e s ∧ e s * e₀ = e s)
    (hK'z : ∀ u ∈ K', e z' * u = u)
    (hK'e : ∀ u, e z' * u = u → u * e₀ = u → u ∈ K') {n : ℕ} :
    ∀ {S : ℕ → σ → ℤ → Prop} {ι : Type} {c : ι → ℤ} {K : Set (ι → T)},
      (∀ p, p < n → ∀ s a, S p s a → e₀ * e s = e s ∧ e s * e₀ = e s) →
      (∀ s a, S n s a → s = z' ∧ a = δ) →
      (∀ v ∈ K, ∀ a, e₀ * v a = v a) → IsResolved e deg (n + 1) S c K →
        IsResolved (cornerIdems he₀ e) (cornerPiece deg he₀ h₀) (n + m)
          (fun p s a => if p < n then S p s a else S' (p - n) s (a - δ)) c
          (cornerColumns he₀ K) := by
  induction n with
  | zero =>
    intro S ι c K _ hlast hleft h
    classical
    obtain ⟨κ, _, t, c', d, hS, hd, hr, rfl, hker⟩ := h
    have ht : ∀ b, t b = z' ∧ c' b = δ := fun b => hlast _ _ (hS b)
    have hker0 : ∀ w, w ∈ cutColumns e t → d *ᵥ w = 0 → w = 0 := fun w hw h0 =>
      (hker.le ⟨hw, h0⟩ :)
    -- the last ideal is resolved summand by summand
    have hpi := (IsResolved.pi (β := κ) (K := fun _ => asColumn K') fun _ => hK').shift δ
    let D : Matrix ι (Σ _ : κ, Unit) T := fun a x => d a x.1
    have hDv : ∀ v : (Σ _ : κ, Unit) → T, D *ᵥ v = d *ᵥ fun b => v ⟨b, ()⟩ := fun v =>
      funext fun a => by simp [D, mulVec, dotProduct, Fintype.sum_sigma]
    have hkey := hpi.mulVec_image (d := D) (c := c)
      (fun a x => by simpa [D, (ht x.1).2] using hd a x.1)
      (fun v (hv : ∀ b, v ⟨b, ()⟩ ∈ K') h0 => funext fun x =>
        congrFun (hker0 (fun b => v ⟨b, ()⟩) (fun b => (ht b).1.symm ▸ hK'z _ (hv b))
          ((hDv v).symm.trans h0)) x.1)
    have hcorner := hkey.toCorner he₀ h₀ he (fun p hp s a => hS' p hp s _) fun v hv a => by
      obtain ⟨w, -, rfl⟩ := hv
      show e₀ * (D *ᵥ w) a = (D *ᵥ w) a
      simp only [mulVec, dotProduct, Finset.mul_sum, ← mul_assoc]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hl := hleft _ ⟨_, single_mem_cutColumns he x.1, rfl⟩ a
      simp only [mulVec_single_idem hr x.1] at hl
      exact congrArg (· * w x) hl
    convert hcorner.imp (S' := fun p s a => if p < 0 then S p s a else S' (p - 0) s (a - δ))
      (fun p _ s a h => by simpa using h) using 1
    · rw [zero_add]
    refine Set.ext fun v => ⟨?_, ?_⟩
    · rintro ⟨w, hw, hwv⟩
      refine ⟨fun x => w x.1 * e₀, fun b => hK'e _ ?_ (by rw [mul_assoc, he₀.eq]), ?_⟩
      · rw [← mul_assoc, ← (ht b).1, hw b]
      · refine funext fun a => ?_
        show (D *ᵥ fun x => w x.1 * e₀) a = (v a).val
        rw [hDv]
        simp only [mulVec, dotProduct, ← mul_assoc, ← Finset.sum_mul]
        rw [show ∑ b, d a b * w b = (v a).val from congrFun hwv a, Corner.val_mul_self]
    · rintro ⟨w, hw, hwv⟩
      exact ⟨fun b => w ⟨b, ()⟩, fun b => (ht b).1.symm ▸ hK'z _ (hw b),
        (hDv w).symm.trans hwv⟩
  | succ n ih =>
    intro S ι c K hS₀ hlast hleft h
    classical
    obtain ⟨κ, _, t, c', d, hS, hd, hr, rfl, hker⟩ := h
    have ht : ∀ b, e₀ * e (t b) = e (t b) ∧ e (t b) * e₀ = e (t b) :=
      fun b => hS₀ 0 n.succ_pos _ _ (hS b)
    have hd₀ : ∀ a b, e₀ * d a b * e₀ = d a b := fun a b => by
      have hl := hleft _ ⟨_, single_mem_cutColumns he b, rfl⟩ a
      simp only [mulVec_single_idem hr b] at hl
      rw [hl, ← hr a b, mul_assoc, (ht b).2]
    rw [show n + 1 + m = n + m + 1 by omega]
    refine ⟨κ, inferInstance, t, c', d.map (Corner.mk' he₀), fun b => by
        show if 0 < n + 1 then S 0 (t b) (c' b) else _
        rw [if_pos n.succ_pos]
        exact hS b,
      fun a b => mk'_mem_cornerPiece he₀ h₀ (hd a b), fun a b => Corner.val_injective ?_,
      cornerColumns_image he₀ ht hd₀, ?_⟩
    · simp [hd₀, (ht b).1, (ht b).2, hr]
    · rw [← cornerColumns_cycles he₀ ht hd₀]
      refine (ih (fun p hp => hS₀ (p + 1) (Nat.succ_lt_succ hp)) hlast
        (fun v hv b => by rw [← hv.1 b, ← mul_assoc, (ht b).1]) hker).imp fun p _ s a hp => ?_
      show if p + 1 < n + 1 then S (p + 1) s a else S' (p + 1 - (n + 1)) s (a - δ)
      simpa using hp

end Splice

section Webster

attribute [local instance] IsIdempotentElem.Corner.instModule IsIdempotentElem.Corner.instAlgebra

open IsIdempotentElem Canon Canon.Stendhal
open scoped Classical

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  (lam : Fin 1 → I → ℕ) (ν : I →₀ ℕ)

/-- The corner read from the right is killed in the quotient. -/
theorem ofStendhal_revFlip_endsBlack_eq_zero :
    TensorProductAlgebra.ofStendhal P lam ν (revFlip ν P lam (endsBlack P lam ν)) = 0 := by
  simp only [endsBlack, map_sum, revFlip_e]
  refine Finset.sum_eq_zero fun w hw => TensorProductAlgebra.e_eq_zero_of_isViolated P lam ?_
  rcases hl : w.1.getLast? with - | p
  · exact absurd (congrArg List.length (List.getLast?_eq_none_iff.1 hl)) (by simp)
  obtain ⟨m, hm⟩ := List.getLast?_eq_some_iff.1 hl
  rcases p with - | i
  · exact absurd hl (Finset.mem_filter.1 hw).2
  · exact ⟨i, m.reverse, by simp [tripleRev, hm]⟩

/-- **The kernel over the corner.** If the kernel at a triple with the red strand leftmost is
resolved in as many steps as there are black strands, the last into the reversed triple, then over
the corner it is resolved in `2 n - 1` steps, the last into the triple again. -/
theorem isResolved_corner {l : List I} (hl : l ≠ []) {z : Triple ν 1}
    (hz : z.1 = none :: l.map some)
    (h : IsResolved (StendhalAlgebra.e P lam) (StendhalAlgebra.degreePiece P lam ν) l.length
      (fun p t c => if p + 1 = l.length then t = tripleRev z ∧ c = reversalShift D lam l
        else t.1.head? ≠ some none ∧ t.1.getLast? ≠ some none)
      (fun _ : Unit => 0)
      (asColumn {r | StendhalAlgebra.e P lam z * r = r ∧
        TensorProductAlgebra.ofStendhal P lam ν r = 0})) :
    IsResolved
      (fun w => Corner.mk' (isIdempotentElem_endsBlack P lam ν) (StendhalAlgebra.e P lam w))
      (cornerDegree P lam ν) (2 * l.length - 1)
      (fun p t c => if p + 1 = 2 * l.length - 1 then t = z ∧ c = 2 * reversalShift D lam l
        else t.1.head? ≠ some none)
      (fun _ : Unit => 0)
      (asColumn {r | r.val ∈ {r | StendhalAlgebra.e P lam z * r = r ∧
        TensorProductAlgebra.ofStendhal P lam ν r = 0}}) := by
  obtain ⟨i, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  have hzlast : z.1.getLast? ≠ some none := by
    rw [hz, List.map_cons, List.getLast?_cons_cons, ← List.map_cons, List.getLast?_map]
    simp [List.getLast?_cons]
  let ψ : Canon.StendhalAlgebra P lam ν ≃ₐ[k] Canon.StendhalAlgebra P lam ν :=
    AlgEquiv.ofAlgHom (revFlip ν P lam) (revFlip ν P lam)
      (AlgHom.ext revFlip_revFlip) (AlgHom.ext revFlip_revFlip)
  have hflip := h.image (ext := tripleRev) (e' := StendhalAlgebra.e P lam)
    (deg' := StendhalAlgebra.degreePiece P lam ν) ψ (fun w => revFlip_e w)
    fun n a ha => revFlip_mem_degreePiece ha
  rw [image_asColumn] at hflip
  have hS : ∀ p, p < (i :: l').length → ∀ s c, extBound tripleRev (fun p t c =>
      if p + 1 = (i :: l').length then t = tripleRev z ∧ c = reversalShift D lam (i :: l')
        else t.1.head? ≠ some none ∧ t.1.getLast? ≠ some none) p s c →
      endsBlack P lam ν * StendhalAlgebra.e P lam s = StendhalAlgebra.e P lam s ∧
        StendhalAlgebra.e P lam s * endsBlack P lam ν = StendhalAlgebra.e P lam s := by
    rintro p - _ c ⟨t, rfl, ht⟩
    refine endsBlack_mul_e P lam ?_
    split_ifs at ht
    · rwa [ht.1, tripleRev_tripleRev]
    · rw [tripleRev, List.getLast?_reverse]
      exact ht.1
  have hsp := IsResolved.splice (isIdempotentElem_endsBlack P lam ν)
    (endsBlack_mem_degreePiece P lam ν) (StendhalAlgebra.e_mul_self P lam) (z' := tripleRev z)
    (δ := reversalShift D lam (i :: l')) hflip hS
    (fun u hu => ?_) (fun u hu hu0 => ?_) (n := l'.length) (fun p hp s a hs => ?_)
    (fun s a hs => ?_) (fun v hv a => ?_) h
  · have e₁ : (i :: l').length = l'.length + 1 := rfl
    have e₂ : 2 * (i :: l').length - 1 = l'.length + (i :: l').length := by omega
    rw [e₂]
    refine hsp.imp fun p hp t c hpt => ?_
    by_cases hpl : p < l'.length
    · rw [if_pos hpl, if_neg (by omega)] at hpt
      rw [if_neg (by omega)]
      exact hpt.1
    · rw [if_neg hpl] at hpt
      obtain ⟨t', rfl, ht⟩ := hpt
      by_cases hlast : p + 1 = l'.length + (i :: l').length
      · rw [if_pos (by omega)] at ht
        rw [if_pos hlast]
        exact ⟨by rw [ht.1, tripleRev_tripleRev], by linarith [ht.2]⟩
      · rw [if_neg (by omega)] at ht
        rw [if_neg hlast, tripleRev, List.head?_reverse]
        exact ht.2
  · obtain ⟨u, hu, rfl⟩ := hu
    show StendhalAlgebra.e P lam (tripleRev z) * revFlip ν P lam u = revFlip ν P lam u
    rw [← revFlip_e, ← map_mul, hu.1]
  · refine ⟨revFlip ν P lam u, ⟨?_, ?_⟩, revFlip_revFlip u⟩
    · rw [← congrArg (revFlip ν P lam) hu, map_mul, revFlip_e, tripleRev_tripleRev, ← mul_assoc,
        StendhalAlgebra.e_mul_self]
    · rw [← congrArg (revFlip ν P lam) hu0, map_mul, map_mul, ofStendhal_revFlip_endsBlack_eq_zero,
        mul_zero]
  · rw [if_neg (by simp only [List.length_cons]; omega)] at hs
    exact endsBlack_mul_e P lam hs.2
  · rw [if_pos (by simp)] at hs
    exact hs
  · rw [← hv.1, ← mul_assoc, (endsBlack_mul_e P lam hzlast).1]

end Webster

end FloerLinks.Webster.OneRed

end
