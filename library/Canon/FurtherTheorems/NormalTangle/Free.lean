/-
Framed points form the free monoid with involution.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Signs
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.GroupTheory.Congruence.Basic

/-!
# The tangle hypothesis in dimension zero

Baez and Dolan expect the framed `n`-tangles in `n + k` dimensions to form the free `k`-tuply
monoidal `n`-category with duals on one object, where a framing is a trivialisation of the normal
bundle and every morphism has a dual, also the `n`-morphisms.  For `n = 0` such a structure is a
monoid with involution, commutative if `k > 1`, and the claim is proved here.

The involution is part of the structure.  If duals are adjoints, which a higher category has or has
not, then a monoid has them all, and the framed points are not free on one of them: the negative
point is no product of positive ones.  The tangles that are free for this notion of duality have
other framings, the nullhomotopies of the Gauss map of `HigherTangle.Framing`.

## Main results

* `FurtherTheorems.FramedPoints.existsUnique_monoidHom`: the tangle hypothesis for `n = 0`.
* `FurtherTheorems.FramedPoints.exists_ne_monoidHom`: framed points are not free without involution.
-/

namespace FurtherTheorems.FramedPoints

variable {k : ℕ}

variable (k) in
/-- The positive point for `true`, the negative one for `false`. -/
noncomputable def signedPoint (b : Bool) : IsotopyClass k :=
  bif b then (point k).isotopyClass else star (point k).isotopyClass

theorem exists_hasSigns_signedPoint (b : Bool) : ∃ S : FramedPoints k,
    S.HasSigns (fun _ : Fin 1 => b) ∧ S.isotopyClass = signedPoint k b := by
  have h := (isFamily_point k).comp_equiv finOneEquiv
  cases b with
  | false =>
    refine ⟨_, ⟨_, _, h.mirror (Fin.last k), Subsingleton.strictMono _, fun a => ?_⟩, rfl⟩
    rw [Function.comp_apply, frameDet_coordReflection, frameDet_basisFun]
    norm_num
  | true => exact ⟨_, ⟨_, _, h, Subsingleton.strictMono _, by simp [frameDet_basisFun]⟩, rfl⟩

/-- Every sequence of signs occurs, and the tangle is then the product of its points. -/
theorem exists_hasSigns_prod {n : ℕ} (c : Fin n → Bool) : ∃ S : FramedPoints k,
    S.HasSigns c ∧ S.isotopyClass = (List.ofFn fun a => signedPoint k (c a)).prod := by
  induction n with
  | zero => exact ⟨empty _, .empty c, by simp; rfl⟩
  | succ n ih =>
    obtain ⟨S, hS, hS'⟩ := ih (Fin.init c)
    obtain ⟨P, hP, hP'⟩ := exists_hasSigns_signedPoint (k := k) (c (Fin.last n))
    refine ⟨S.beside (Fin.last k) P, ?_, ?_⟩
    · simpa only [Fin.append_right_eq_snoc, Fin.snoc_init_self] using hS.beside hP
    · rw [isotopyClass_beside, hS', hP', List.ofFn_succ', List.concat_eq_append, List.prod_append,
        List.prod_singleton]
      rfl

/-- The product of the values of the signs is an invariant of isotopy. -/
theorem HasSigns.prod_eq {M : Type*} [Monoid M] (hM : k = 0 ∨ ∀ a b : M, a * b = b * a) {n m : ℕ}
    {S T : FramedPoints k} {c : Fin n → Bool} {d : Fin m → Bool} (hS : S.HasSigns c)
    (hT : T.HasSigns d) (h : S.IsIsotopic T) (v : Bool → M) :
    (List.ofFn fun a => v (c a)).prod = (List.ofFn fun a => v (d a)).prod := by
  obtain ⟨σ, hσ, hσ'⟩ := hS.exists_equiv hT h
  obtain rfl : n = m := by simpa using Fintype.card_congr σ
  rcases hM with hk | hM
  · have h : (σ : Fin n → Fin n) = id :=
      ((hσ' hk).range_inj strictMono_id).1 (by simp [σ.surjective.range_eq])
    simp [← hσ, h]
  · let _ : CommMonoid M := { (inferInstance : Monoid M) with mul_comm := hM }
    simp only [List.prod_ofFn]
    exact Fintype.prod_equiv σ _ _ fun a => by rw [hσ]

/-- **The tangle hypothesis in dimension zero**, with framings by trivialisations of the normal
bundle.  The isotopy classes of framed `0`-tangles in `k + 1` dimensions form the free monoid with
involution on the positive point if `k = 0`, and the free commutative monoid with involution if
`k > 0`.

See more: baez-dolan-higher-dimensional-algebra-tqft p.23
See more: baez-dolan-higher-dimensional-algebra-tqft p.25 -/
theorem existsUnique_monoidHom {M : Type*} [Monoid M] [StarMul M]
    (hM : k = 0 ∨ ∀ a b : M, a * b = b * a) (m : M) :
    ∃! F : IsotopyClass k →* M,
      F (point k).isotopyClass = m ∧ ∀ x, F (star x) = star (F x) := by
  let Φ : FreeMonoid Bool →* IsotopyClass k := FreeMonoid.lift (signedPoint k)
  let Ψ : FreeMonoid Bool →* M := FreeMonoid.lift fun b => bif b then m else star m
  have hΦ : Function.Surjective Φ := by
    rintro ⟨S⟩
    obtain ⟨n, c, T, hST, hT⟩ := S.exists_hasSigns
    obtain ⟨U, hU, hU'⟩ := exists_hasSigns_prod c
    refine ⟨.ofList (List.ofFn c), ?_⟩
    rw [FreeMonoid.lift_ofList, List.map_ofFn]
    exact hU'.symm.trans (Quotient.sound ((hU.isIsotopic hT).trans hST.symm))
  have hker : Con.ker Φ ≤ Con.ker Ψ := by
    intro u v (huv : Φ u = Φ v)
    obtain ⟨S, hS, hS'⟩ := exists_hasSigns_prod (k := k) u.toList.get
    obtain ⟨T, hT, hT'⟩ := exists_hasSigns_prod (k := k) v.toList.get
    have h := hS.prod_eq hM hT (isotopyClass_eq_iff.1 ((hS'.trans ?_).trans hT'.symm))
      fun b => bif b then m else star m
    · simpa [Ψ, Con.ker_apply, FreeMonoid.lift_apply, ← List.ofFn_getElem_eq_map] using h
    · simpa [Φ, FreeMonoid.lift_apply, ← List.ofFn_getElem_eq_map] using huv
  let F : IsotopyClass k →* M :=
    ((Con.ker Φ).lift Ψ hker).comp (Con.quotientKerEquivOfSurjective Φ hΦ).symm
  have hF : ∀ u, F (Φ u) = Ψ u := fun u =>
    congrArg ((Con.ker Φ).lift Ψ hker) (show (Con.quotientKerEquivOfSurjective Φ hΦ).symm (Φ u) =
      (u : (Con.ker Φ).Quotient) from (MulEquiv.symm_apply_eq _).2 rfl)
  have hFstar : ∀ x, F (star x) = star (F x) := fun x => by
    obtain ⟨u, rfl⟩ := hΦ x
    induction u using FreeMonoid.inductionOn' with
    | one => simp
    | of_mul b u ih =>
      have h : Φ (.of !b) = star (Φ (.of b)) := by
        cases b
        · exact (star_star _).symm
        · rfl
      rw [map_mul, star_mul, map_mul, map_mul, star_mul, ih, ← h, hF, hF, hF]
      cases b <;> simp [Ψ]
  refine ⟨F, ⟨hF (.of true), hFstar⟩, fun G hG => (MonoidHom.cancel_right hΦ).1 ?_⟩
  have h : G (point _).isotopyClass = F (point _).isotopyClass := hG.1.trans (hF (.of true)).symm
  refine FreeMonoid.hom_eq ?_
  rintro (_ | _)
  · exact (hG.2 _).trans ((congrArg star h).trans (hFstar _).symm)
  · exact h

/-- Without the involution framed points are not free on the positive point: two homomorphisms to
the natural numbers agree there, but not at the negative point. -/
theorem exists_ne_monoidHom (k : ℕ) : ∃ F G : IsotopyClass k →* Multiplicative ℕ,
    F (point k).isotopyClass = G (point k).isotopyClass ∧ F ≠ G := by
  let _ : StarMul (Multiplicative ℕ × Multiplicative ℕ) :=
    { star := Prod.swap
      star_involutive := Prod.swap_swap
      star_mul := fun a b => by rw [mul_comm a b]; rfl }
  obtain ⟨F, ⟨h, h'⟩, -⟩ := existsUnique_monoidHom (k := k) (.inr mul_comm)
    (Multiplicative.ofAdd 1, (1 : Multiplicative ℕ))
  refine ⟨(MonoidHom.fst _ _).comp F, (MonoidHom.coprod (.id _) (.id _)).comp F, ?_, fun hF => ?_⟩
  · simp [h]
  · have := DFunLike.congr_fun hF (star (point k).isotopyClass)
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, h', h] at this
    exact absurd this (by decide)

end FurtherTheorems.FramedPoints
