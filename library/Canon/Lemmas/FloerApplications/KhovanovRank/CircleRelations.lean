/-
Lemmas only: generators of the kernel of the deformed circles before pinning, in arc variables.
-/
import Canon.Lemmas.FloerApplications.KhovanovRank.CirclePin

/-!
# The kernel of the circles in the variables of the arcs

Let the arcs `E` lie on circles `circ : E → Option C`, the arc `p` on the marked circle `none`,
let `eps` be parities, and let the scalars `y` of the arcs and `T` generate `K[X_s : s ∈ σ]`,
with `ψ (y e) = X_(circ e) + eps e * T`, where `X_none = 0`.  With the arcs lifted to
`y e + X_none` the preimage of the relations before pinning is spanned by the forms
`y e + y e' + (eps e + eps e') * T` of two arcs on one circle and the differences of the
`y e * (y e + T)` (`FarFloer.KhovanovRank.unpinnedIdeal_eq_span`).

## Main declarations

* `FarFloer.KhovanovRank.arcLift`, `FarFloer.KhovanovRank.unpinnedIdeal_eq_span`.
-/

open MvPolynomial Dowlin

namespace FarFloer.KhovanovRank

variable {K : Type*} [Field K] [CharP K 2] {σ C E : Type*}

/-- The scalar of an arc before pinning. -/
noncomputable def arcLift (y : MvPolynomial σ K) : MvPolynomial (Option σ) K :=
  rename some y + X none

variable (ψ : MvPolynomial σ K →ₐ[K] MvPolynomial (Option C) K) (circ : E → Option C)
  (eps : E → Bool) (y : E → MvPolynomial σ K) (T : MvPolynomial σ K) (p : E)
  (hψT : ψ T = X none)
  (hψy : ∀ e, ψ (y e) =
    (circ e).elim 0 (fun c => X (some c)) + if eps e then X none else 0)
  (hcirc : Function.Surjective circ) (hp : circ p = none) (heps : eps p = false) (hyp : y p = 0)
  (hgen : Algebra.adjoin K (insert T (Set.range y)) = ⊤)

include hψT hψy hcirc hp heps hyp hgen in
/-- **The kernel of the circles before pinning, in the arcs.** -/
theorem unpinnedIdeal_eq_span :
    unpinnedIdeal ψ = Ideal.span
      ({x | ∃ e e', circ e = circ e' ∧ x = arcLift (y e) + arcLift (y e') +
          ((if eps e then rename some T else 0) + if eps e' then rename some T else 0)} ∪
        Set.range fun e => arcLift (y e) * (arcLift (y e) + rename some T) +
          arcLift (y p) * (arcLift (y p) + rename some T)) := by
  have hzp : arcLift (y p) = (X none : MvPolynomial (Option σ) K) := by simp [arcLift, hyp]
  have hlift : ∀ e, unpinnedMap ψ (arcLift (y e)) = rename some ((circ e).elim 0
      (fun c => X (some c)) + if eps e then X none else 0) + X none := fun e => by
    simp [arcLift, hψy]
  have hT' : unpinnedMap ψ (rename some T) = X (some none) := by simp [hψT]
  refine le_antisymm (fun f hf => ?_) (Ideal.span_le.2 ?_)
  · choose r hr using fun c => hcirc (some c)
    set I := Ideal.span
      ({x | ∃ e e', circ e = circ e' ∧ x = arcLift (y e) + arcLift (y e') +
          ((if eps e then rename some T else 0) + if eps e' then rename some T else 0)} ∪
        Set.range fun e => arcLift (y e) * (arcLift (y e) + rename some T) +
          arcLift (y p) * (arcLift (y p) + rename some T)) with hI
    let θ : MvPolynomial (Option (Option C)) K →ₐ[K] MvPolynomial (Option σ) K :=
      aeval fun a => a.elim (X none) fun b => b.elim (rename some T) fun c =>
        arcLift (y (r c)) + X none + if eps (r c) then rename some T else 0
    let q : MvPolynomial (Option σ) K →ₐ[K] MvPolynomial (Option σ) K ⧸ I := Ideal.Quotient.mkₐ K I
    have key : (q.comp (θ.comp (unpinnedMap ψ))).comp (rename some) = q.comp (rename some) := by
      refine AlgHom.ext fun x => ?_
      have hx : x ∈ Algebra.adjoin K (insert T (Set.range y)) := hgen ▸ trivial
      refine AlgHom.eqOn_adjoin_iff.2 ?_ hx
      rintro _ (rfl | ⟨e, rfl⟩)
      · simp [θ, hψT]
      refine Ideal.Quotient.eq.2 ?_
      -- the arcs of one circle are congruent
      obtain ⟨e', he', hθ⟩ : ∃ e', circ e = circ e' ∧ θ (rename some ((circ e).elim 0
          fun c => X (some c))) =
          arcLift (y e') + X none + if eps e' then rename some T else 0 := by
        rcases h : circ e with _ | c
        · exact ⟨p, hp.symm, by simp [θ, hzp, heps, CharTwo.add_self_eq_zero]⟩
        · exact ⟨r c, (hr c).symm, by simp [θ]⟩
      have hmem : arcLift (y e) + arcLift (y e') +
          ((if eps e then rename some T else 0) + if eps e' then rename some T else 0) ∈ I :=
        Ideal.subset_span (Or.inl ⟨e, e', he', rfl⟩)
      show θ (unpinnedMap ψ (rename some (y e))) - rename some (y e) ∈ I
      convert hmem using 1
      have hθT : θ (rename some (if eps e then X none else 0)) =
          if eps e then rename some T else 0 := by split_ifs <;> simp [θ]
      simp only [unpinnedMap_rename, hψy, map_add, hθ, hθT, CharTwo.sub_eq_add, arcLift]
      linear_combination
    have hall : q.comp (θ.comp (unpinnedMap ψ)) = q := algHom_ext fun a => by
      rcases a with _ | s
      · simp [θ]
      · rw [← rename_X some s]
        exact AlgHom.congr_fun key (X s)
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk K, ← AlgHom.congr_fun hall f]
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, q, Ideal.Quotient.eq_zero_iff_mem]
    rw [unpinnedIdeal, Ideal.mem_comap, map_rename_deformedIdeal] at hf
    refine (Ideal.span_le (I := I.comap θ)).2 ?_ hf
    rintro _ ⟨c, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    have hmem : arcLift (y (r c)) * (arcLift (y (r c)) + rename some T) +
        arcLift (y p) * (arcLift (y p) + rename some T) ∈ I :=
      Ideal.subset_span (Or.inr ⟨r c, rfl⟩)
    convert hmem using 1
    simp only [θ, map_add, map_pow, map_mul, aeval_X, Option.elim, hzp]
    have h2 := CharTwo.two_eq_zero (R := MvPolynomial (Option σ) K)
    generalize arcLift (y (r c)) = a
    cases eps (r c) <;> simp only [Bool.false_eq_true, if_false, if_true, add_zero]
    · linear_combination (a * X none) * h2
    · linear_combination
        (a * X none + a * rename some T + X none * rename some T + rename some T ^ 2) * h2
  · rintro x (⟨e, e', hee, rfl⟩ | ⟨e, rfl⟩) <;>
      rw [SetLike.mem_coe, unpinnedIdeal, Ideal.mem_comap]
    · have hε : ∀ b : Bool, unpinnedMap ψ (if b then rename some T else 0) =
          rename some (if b then X none else 0) := fun b => by cases b <;> simp [hψT]
      have h0 : unpinnedMap ψ (arcLift (y e) + arcLift (y e') +
          ((if eps e then rename some T else 0) + if eps e' then rename some T else 0)) = 0 := by
        simp only [map_add, hlift, hee, hε]
        abel_nf
        simp [CharTwo.two_eq_zero]
      rw [h0]
      exact zero_mem _
    · have h1 : ∀ x z t : MvPolynomial (Option (Option C)) K,
          (x + z) * (x + z + t) + z * (z + t) = x ^ 2 + t * x := fun x z t => by
        linear_combination (x * z + z ^ 2 + z * t) *
          (CharTwo.two_eq_zero (R := MvPolynomial (Option (Option C)) K))
      simp only [map_add, map_mul, hlift, hT', hzp, unpinnedMap_X_none]
      rw [h1, ← hT', unpinnedMap_rename, hψT, ← map_add, ← map_pow, ← map_mul, ← map_add]
      refine Ideal.mem_map_of_mem _ ?_
      rcases h : circ e with _ | c
      · cases eps e <;> simp [sq, CharTwo.add_self_eq_zero]
      · have hg : (X (some c) ^ 2 + X none * X (some c) : MvPolynomial (Option C) K) ∈
            deformedIdeal K C := Ideal.subset_span ⟨c, rfl⟩
        convert hg using 1
        cases eps e <;> simp only [Option.elim, Bool.false_eq_true, if_false, if_true, add_zero]
        linear_combination ((X (some c) : MvPolynomial (Option C) K) * X none + X none ^ 2) *
          (CharTwo.two_eq_zero (R := MvPolynomial (Option C) K))

end FarFloer.KhovanovRank
