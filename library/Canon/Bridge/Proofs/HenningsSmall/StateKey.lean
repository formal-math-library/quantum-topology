/-
Values of closed intertwiners in the framing of one component.
-/
import Canon.Bridge.Proofs.HenningsSmall.State
import Canon.Lemmas.HenningsSmall.ComponentCut
import Canon.Lemmas.HenningsSmall.Difference

/-!
# The framing of one component

The value of a closed intertwiner is affine in every framing in steps of `ℓ`, and when a component
is linked with no other one the functional of that component sees the image of a central element of
the graded algebra times a power of the ribbon element.

## Main results

* `HenningsSmall.Closed.isAffineStep_value`: the value is affine in steps of `ℓ`.
* `HenningsSmall.Closed.exists_central_value`: the value through a central element.
* `HenningsSmall.Closed.key_value`: the relation between the steps and the diagonal entry.
-/

noncomputable section

open scoped TensorProduct
open Matrix Function Canon.BraidBeads

namespace HenningsSmall

section Orbit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A strand in the list of a cycle is the last one or is followed by the strand after it. -/
theorem orbitList_adjacent {σ : Equiv.Perm ι} {x t : ι} (ht : t ∈ orbitList σ x) :
    (σ t = x ∧ ∃ l, orbitList σ x = l ++ [t]) ∨
      ∃ l₁ l₂, orbitList σ x = l₁ ++ t :: σ t :: l₂ := by
  have h0 : ∃ L, orbitList σ x = x :: L := by
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le' (minimalPeriod_pos σ x)
    exact ⟨_, by rw [orbitList, hi, List.range_succ_eq_map, List.map_cons]; rfl⟩
  obtain ⟨L, hL⟩ := h0
  obtain ⟨l₁, l₂, h⟩ := List.append_of_mem ht
  have hm := orbitList_map σ x
  rw [hL, List.rotate_cons_succ, List.rotate_zero, ← hL, h, List.map_append, List.map_cons] at hm
  rcases l₂ with _ | ⟨y, l₂⟩
  · refine Or.inl ⟨?_, l₁, h⟩
    rw [List.map_nil] at hm
    exact (List.append_inj' hm rfl).2 |> List.singleton_inj.1
  · refine Or.inr ⟨l₁, l₂, ?_⟩
    have hget := congrArg (·[l₁.length]?) hm
    have hlen : l₁.length < L.length := by
      have := congrArg List.length (hL.symm.trans h)
      simp only [List.length_cons, List.length_append] at this
      omega
    simp only [List.map_cons, List.length_map, le_refl, List.getElem?_append_right, Nat.sub_self,
      List.getElem?_cons_zero, List.getElem?_append_left hlen] at hget
    have hy := congrArg (·[l₁.length + 1]?) (hL.symm.trans h)
    simp only [List.getElem?_cons_succ, ← hget, le_add_iff_nonneg_right, zero_le,
      List.getElem?_append_right, Nat.add_sub_cancel_left, List.getElem?_cons_zero,
      Option.some.injEq] at hy
    rw [hy]
    exact h

end Orbit

variable {k A H : Type*} [Field k] [Ring A] [HopfAlgebra k A] [Ring H] [HopfAlgebra k H] {q : kˣ}
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {D : CartanGrading q 𝒜} {ℓ : ℕ} [NeZero ℓ] {n m : ℕ}
  {r : CrossingReduction D H ℓ} {R : H ⊗[k] H} {v : H} {hv : Canon.IsRibbonElement R v}

namespace Closed

variable (S : Closed D n m)

/-- The strands along the components, read against the order from the chosen ones. -/
def paths (rep : Fin n → Fin m) (hrep : ∀ c, S.cmp (rep c) = c) : Paths (Fin m) (Fin n) where
  cmp := S.cmp
  path c := (orbitList S.perm (rep c)).reverse
  nodup c := List.nodup_reverse.2 (nodup_orbitList _ _)
  mem_path p c := by
    rw [List.mem_reverse, mem_orbitList, ← S.cmp_eq_iff, hrep]
    exact eq_comm

/-- The evaluation along the cycles as a product over the components. -/
theorem cycleTrace_eq_prodForm {μ : H →ₗ[k] k} (hμ : ∀ x y, μ (x * y) = μ (y * x))
    (rep : Fin n → Fin m) (hrep : ∀ c, S.cmp (rep c) = c) (x : ⨂[k] _ : Fin m, H) :
    cycleTrace μ S.perm x = prodForm (fun _ : Fin n => μ)
      (PiTensorProduct.lift ((S.paths rep hrep).mergeMul k H) x) := by
  have hC : IsCycleList S.perm ((List.finRange n).map fun c => orbitList S.perm (rep c)) := by
    refine ⟨List.nodup_flatten.2 ⟨fun l hl => ?_, ?_⟩, fun p => ?_, fun l hl => ?_, fun l hl => ?_⟩
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hl
      exact nodup_orbitList _ _
    · refine List.pairwise_map.2 ((List.nodup_finRange n).imp fun {c d} hne p hp hp' => hne ?_)
      rw [← hrep c, ← hrep d]
      exact (S.cmp_eq_iff _ _).2 ((mem_orbitList.1 hp).trans (mem_orbitList.1 hp').symm)
    · exact List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨S.cmp p, List.mem_finRange _, rfl⟩,
        mem_orbitList.2 ((S.cmp_eq_iff _ _).1 (hrep _))⟩
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hl
      exact List.ne_nil_of_mem (mem_orbitList.2 (Equiv.Perm.SameCycle.refl _ _))
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hl
      exact orbitList_map _ _
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul_tprod e f =>
    rw [map_smul, map_smul, map_smul, hC.cycleTrace_eq hμ, PiTensorProduct.lift.tprod,
      Paths.mergeMul_apply, prodForm_tprod]
    congr 1
    rw [listsValue, List.map_map, Fin.prod_univ_def]
    refine congrArg List.prod (List.map_congr_left fun c _ => ?_)
    simp [listWord, paths, List.map_reverse]

/-- The closing beads are the image of the Cartan factors. -/
theorem closingBeads_eq (hr : IsBraidReduction r hv) :
    closingBeads hv (Fin m) = r.redPi (Fin m) (D.KzVec fun _ => -1) := by
  rw [closingBeads, CartanGrading.KzVec, r.redPi_tprod]
  refine congrArg _ (funext fun _ => ?_)
  refine left_inv_eq_right_inv
    (Canon.isPivotalElement_balancedElement hv).isGroupLikeElem.antipode_mul_cancel ?_
  rw [hr.balanced_eq, ← map_mul, ← D.Kz_add]
  simp [D.Kz_zero]

/-- The value at a framing changed on one component, at a chosen strand of it. -/
theorem value_add_single (μ : H →ₗ[k] k) (g : Fin n → ℤ) (p : Fin m) (z : ℤ) :
    S.value r hv μ (g + Pi.single (S.cmp p) z) = cycleTrace μ S.perm
      (closingBeads hv _ * frameBeads hv (S.weights g) * single k p (frameBead hv z) *
        S.W.ev r.toCartanReduction) := by
  rw [← frameBeads_single, mul_assoc (closingBeads hv _), ← frameBeads_add]
  refine S.valueAt_congr r hv μ fun c => ?_
  rw [S.fibreInd_weights, dotProduct_add, S.fibreInd_weights, dotProduct_single, Pi.add_apply]
  rcases eq_or_ne c (S.cmp p) with rfl | hc
  · simp [fibreInd]
  · simp [fibreInd, hc, hc.symm]

/-- The value is affine in every framing in steps of `ℓ` when `(v ^ (-ℓ) - 1)² = 0`. -/
theorem isAffineStep_value (μ : H →ₗ[k] k)
    (hN : (frameBead hv (ℓ : ℤ) - 1) * (frameBead hv (ℓ : ℤ) - 1) = 0) :
    IsAffineStep (ℓ : ℤ) (S.value r hv μ) := by
  intro c g
  obtain ⟨p, rfl⟩ := S.surjective c
  let F : H →ₗ[k] k := cycleTrace μ S.perm ∘ₗ
    LinearMap.mulRight k (S.W.ev r.toCartanReduction) ∘ₗ
    LinearMap.mulLeft k (closingBeads hv _ * frameBeads hv (S.weights g)) ∘ₗ
    (single k p).toLinearMap
  have hF : ∀ z, S.value r hv μ (g + Pi.single (S.cmp p) z) = F (frameBead hv z) := fun z => by
    simp [F, S.value_add_single, mul_assoc]
  have h0 : S.value r hv μ g = F 1 := by simpa [frameBead_zero] using hF 0
  rw [hF, hF, h0, two_mul (ℓ : ℤ), frameBead_add]
  have h := congrArg F hN
  rw [sub_mul, mul_sub, one_mul, mul_one, map_zero, map_sub, map_sub, map_sub] at h
  linear_combination h

omit [NeZero ℓ] in
/-- A product of twisted central elements. -/
theorem twisted_mul {ζ ξ : A} {f g : ℤ}
    (hζ : ∀ (d : ℤ) (a : A), a ∈ 𝒜 d →
      a * ζ = ζ * (qp q (-(f * d * d)) • (a * D.Kz (-(f * d)))))
    (hξ : ∀ (d : ℤ) (a : A), a ∈ 𝒜 d →
      a * ξ = ξ * (qp q (-(g * d * d)) • (a * D.Kz (-(g * d))))) (d : ℤ) (a : A) (ha : a ∈ 𝒜 d) :
    a * (ζ * ξ) = ζ * ξ * (qp q (-((f + g) * d * d)) • (a * D.Kz (-((f + g) * d)))) := by
  have hb : a * D.Kz (-(f * d)) ∈ 𝒜 d := by simpa using SetLike.mul_mem_graded ha (D.Kz_mem _)
  rw [← mul_assoc, hζ d a ha, mul_assoc, smul_mul_assoc, hξ d _ hb]
  simp only [mul_smul_comm, smul_smul, mul_assoc, ← D.Kz_add, ← qp_add]
  ring_nf

/-- A component linked with no other one has the value of its functional on the image of a central
element times the power of the ribbon element of its diagonal entry and framing. -/
theorem exists_central_value (hr : IsBraidReduction r hv) {μ : H →ₗ[k] k}
    (hμ : ∀ x y, μ (x * y) = μ (y * x)) {c : Fin n} (hrow : ∀ d, d ≠ c → S.B c d = 0) :
    ∃ x : A, (∀ y, Commute x y) ∧ ∀ z : ℤ, S.value r hv μ (Pi.single c z) =
      μ (r.red (D.Kz (-1)) * (r.red x * frameBead hv (S.B c c + z))) := by
  classical
  obtain ⟨p, rfl⟩ := S.surjective c
  have hperm : S.top.Perm (S.top.erase p ++ [p]) :=
    (List.perm_cons_erase (S.mem_top p)).trans (List.perm_append_singleton p _).symm
  obtain ⟨T, htop, hB, hperm', hcmp, hval⟩ := S.exists_top_perm hr hperm
  rw [← hB] at hrow ⊢
  obtain ⟨bl, b, hbot, hbl, hb⟩ := List.map_eq_append_iff.1 (T.map_bot.trans htop)
  obtain ⟨s, b, rfl, hs, hb⟩ := List.map_eq_cons_iff.1 hb
  obtain rfl := List.map_eq_nil_iff.1 hb
  set tl := S.top.erase p
  let W : Intertwiner D (tl ++ [p]) (bl ++ [s]) :=
    { Θ := T.W.Θ
      X := T.W.X
      isSymm := T.W.isSymm
      intertwines := fun a => by rw [← htop, ← hbot]; exact T.W.intertwines a }
  set j := S.cmp p
  have hpj : T.cmp p = j := by rw [hcmp]
  let rep : Fin n → Fin m := update (surjInv T.surjective) j p
  have hrep : ∀ d, T.cmp (rep d) = d := fun d => by
    rcases eq_or_ne d j with rfl | hd
    · simp [rep, hpj]
    · simp [rep, hd, surjInv_eq T.surjective d]
  let P := T.paths rep hrep
  have hnd : (tl ++ [p]).Nodup := htop ▸ T.nodup_top
  have hpath : P.path j = (orbitList T.perm p).reverse := by simp [P, paths, rep]
  have hsj : T.cmp s = j := by rw [← T.cmp_perm s, hs, hpj]
  have hsp : s ∈ orbitList T.perm p := mem_orbitList.2 ((T.cmp_eq_iff _ _).1 (hpj.trans hsj.symm))
  have hfirst : ∃ l, P.path j = s :: l := by
    rcases orbitList_adjacent hsp with ⟨-, l, h⟩ | ⟨l₁, l₂, h⟩
    · exact ⟨l.reverse, by rw [hpath, h, List.reverse_append]; rfl⟩
    · have hn := nodup_orbitList T.perm p
      have h0 : (orbitList T.perm p)[0]? = some p := by
        simp [orbitList, minimalPeriod_pos]
      rw [h, hs] at h0 hn
      rcases l₁ with _ | ⟨y, l₁⟩
      · simp only [List.nil_append, List.getElem?_cons_zero, Option.some.injEq] at h0
        subst h0
        simp at hn
      · simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at h0
        subst h0
        simp at hn
  have hlast : ∃ l, P.path j = l ++ [p] := by
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le' (minimalPeriod_pos T.perm p)
    rw [hpath, orbitList, hi, List.range_succ_eq_map, List.map_cons, List.reverse_cons]
    exact ⟨_, rfl⟩
  have hcyc : ∀ sp ∈ bl.zip tl, (∃ d l₁ l₂, P.path d = l₁ ++ sp.2 :: sp.1 :: l₂) ∨
      ∃ d, d ≠ j ∧ (∃ l, P.path d = sp.1 :: l) ∧ ∃ l, P.path d = l ++ [sp.2] := by
    intro sp hsp
    have h2 : T.perm sp.1 = sp.2 := by
      rw [← hbl, ← List.map_prod_left_eq_zip, List.mem_map] at hsp
      obtain ⟨x, -, rfl⟩ := hsp
      rfl
    set d := T.cmp sp.1
    have hmem : sp.1 ∈ orbitList T.perm (rep d) :=
      mem_orbitList.2 ((T.cmp_eq_iff _ _).1 (hrep d))
    rcases orbitList_adjacent hmem with ⟨e, l, h⟩ | ⟨l₁, l₂, h⟩
    · refine Or.inr ⟨d, fun hd => ?_, ⟨l.reverse, by simp [P, paths, h]⟩, ?_⟩
      · rw [h2, hd] at e
        have hmem2 := (List.of_mem_zip hsp).2
        rw [e, show rep j = p by simp [rep]] at hmem2
        exact (List.nodup_append.1 hnd).2.2 p hmem2 p (by simp) rfl
      · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le' (minimalPeriod_pos T.perm (rep d))
        refine ⟨((List.map Nat.succ (List.range i)).map fun j => T.perm^[j] (rep d)).reverse, ?_⟩
        show (orbitList T.perm (rep d)).reverse = _
        rw [← h2, e, orbitList, hi, List.range_succ_eq_map, List.map_cons, List.reverse_cons]
        rfl
    · rw [h2] at h
      exact Or.inl ⟨d, l₂.reverse, l₁.reverse, by simp [P, paths, h]⟩
  have hX : ∀ d, P.pushMatrix W.X j d = 2 * T.B j d := fun d => T.two_mul_B j d
  obtain ⟨ζ, hζ, hcut⟩ := r.exists_cut P hμ W hnd (hbot ▸ T.nodup_bot)
    (by simpa using (congrArg List.length hbl).symm) hfirst hlast hcyc fun d hd => by
      rw [hX, hrow d hd, mul_zero]
  rw [hX] at hζ hcut
  set f := T.B j j
  -- kinks make the twisted central element central
  have hκ : ∀ (o : Bool) (N : ℕ) (d : ℤ) (a : A), a ∈ 𝒜 d → a * r.κ o ^ N =
      r.κ o ^ N * (qp q (-(2 * sgn o * N * d * d)) • (a * D.Kz (-(2 * sgn o * N * d)))) := by
    intro o N
    induction N with
    | zero => intro d a _; simp [D.Kz_zero, qp]
    | succ N ih =>
      intro d a ha
      rw [pow_succ, twisted_mul ih (fun d a ha => by
        rw [mul_smul_comm]; exact (r.κ_intertwines o d a ha).symm) d a ha]
      push_cast
      ring_nf
  obtain ⟨o, N, hN⟩ : ∃ (o : Bool) (N : ℕ), sgn o * N = -f := by
    rcases Int.natAbs_eq f with h | h
    · exact ⟨false, f.natAbs, by simp [sgn]; omega⟩
    · exact ⟨true, f.natAbs, by simp [sgn]; omega⟩
  refine ⟨ζ * r.κ o ^ N, fun y => ?_, fun z => ?_⟩
  · induction y using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => exact Commute.zero_right _
    | add a b ha hb => exact ha.add_right hb
    | homogeneous a =>
      rename_i d
      refine Eq.symm ((twisted_mul hζ (hκ o N) d a a.2).trans ?_)
      rw [show 2 * f + 2 * sgn o * N = 0 by linear_combination 2 * hN]
      simp [D.Kz_zero, qp]
  · have hredκ : r.red (r.κ o) = r.curl o * r.cartanFactor (-(2 * sgn o)) := by
      rw [← r.curl_eq o, ← r.cartanFactor_two_mul, mul_assoc, r.cartanFactor_mul, add_neg_cancel,
        r.cartanFactor_zero, mul_one]
    have hpow : ∀ N : ℕ, r.red (r.κ o) ^ N =
        frameBead hv (sgn o * N) * r.cartanFactor (-(2 * sgn o) * N) := by
      intro N
      induction N with
      | zero => simp [frameBead_zero, CartanReduction.cartanFactor_zero]
      | succ N ih =>
        rw [pow_succ, ih, hredκ, hr.curl_eq, curlBead_eq_frameBead, mul_assoc,
          ← mul_assoc (r.cartanFactor _), ← (commute_frameBead hv _ _).eq,
          mul_assoc (frameBead hv (sgn o)), r.cartanFactor_mul, ← mul_assoc, ← frameBead_add]
        push_cast
        ring_nf
    have hfac : r.red ζ * r.cartanFactor (2 * f) =
        r.red (ζ * r.κ o ^ N) * frameBead hv f := by
      rw [map_mul, map_pow, hpow, hN, show -(2 * sgn o) * (N : ℤ) = 2 * f by
        linear_combination -2 * hN, mul_assoc, mul_assoc, ← (commute_frameBead hv f _).eq,
        ← mul_assoc (frameBead hv (-f)), ← frameBead_add, neg_add_cancel, frameBead_zero, one_mul]
    rw [show Pi.single j z = (0 : Fin n → ℤ) + Pi.single (T.cmp p) z by rw [hpj, zero_add]]
    have hvals : S.value r hv μ ((0 : Fin n → ℤ) + Pi.single (T.cmp p) z) =
        T.value r hv μ (0 + Pi.single (T.cmp p) z) := by
      rw [value, ← hval μ hμ]
      exact T.valueAt_congr r hv μ fun d => by
        rw [T.fibreInd_weights, hcmp, S.fibreInd_weights]
    rw [hvals, T.value_add_single]
    have h0 : frameBeads hv (T.weights 0) = 1 := by
      rw [show T.weights 0 = 0 from funext fun t => by simp [weights], frameBeads_zero]
    rw [h0, mul_one, T.cycleTrace_eq_prodForm hμ rep hrep, mul_assoc, closingBeads_eq hr]
    show r.closedValue P μ (bead k p (frameBead hv z) * W.ev r.toCartanReduction) = _
    rw [hcut _ (commute_frameBead hv z), hfac, mul_assoc, mul_assoc, ← frameBead_add]

/-- The relation between the value, its step and the diagonal entry of an unlinked component. -/
theorem key_value (hr : IsBraidReduction r hv) {μ : H →ₗ[k] k}
    (hμ : ∀ x y, μ (x * y) = μ (y * x))
    (hkey : ∀ x : A, (∀ y, Commute x y) → ∀ f : ℤ,
      (ℓ : k) * μ (r.red (D.Kz (-1)) * (r.red x * frameBead hv f)) =
        (f : k) * (μ (r.red (D.Kz (-1)) * (r.red x * frameBead hv (f + ℓ))) -
          μ (r.red (D.Kz (-1)) * (r.red x * frameBead hv f))))
    (c : Fin n) (g : Fin n → ℤ) (hrow : ∀ d, d ≠ c → S.B c d = 0) :
    (ℓ : k) * S.value r hv μ g =
      ((S.B c c + g c : ℤ) : k) *
        (S.value r hv μ (g + Pi.single c (ℓ : ℤ)) - S.value r hv μ g) := by
  obtain ⟨T, hB, hV⟩ := S.exists_shift hr g
  obtain ⟨x, hx, hval⟩ := T.exists_central_value hr hμ (c := c) fun d hd => by
    simp [hB, hrow d hd, Ne.symm hd]
  have e₀ : S.value r hv μ g = μ (r.red (D.Kz (-1)) * (r.red x * frameBead hv (T.B c c))) := by
    have h := hval 0
    rwa [Pi.single_zero, hV, zero_add, add_zero] at h
  have e₁ : S.value r hv μ (g + Pi.single c (ℓ : ℤ)) =
      μ (r.red (D.Kz (-1)) * (r.red x * frameBead hv (T.B c c + ℓ))) := by
    have h := hval ℓ
    rwa [hV, add_comm] at h
  rw [e₀, e₁, hkey x hx, hB]
  simp

end Closed

end HenningsSmall
