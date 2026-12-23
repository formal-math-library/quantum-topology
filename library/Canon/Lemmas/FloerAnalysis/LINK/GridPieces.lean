/-
Graded pieces of a complex quasi-isomorphic to the grid complex of a link.
-/
import Canon.Grid.Complex
import Canon.Grid.Homology
import Canon.Lemmas.FloerAnalysis.LINK.MonomialPieces
import Canon.Lemmas.FloerAnalysis.MINUS.FilteredLaws
import Canon.Lemmas.Grid.Complex
import Canon.Lemmas.Grid.FilteredMonomial
import Mathlib.Algebra.Module.ZMod

/-!
# The hat homology of a model of the grid complex

Let a free complex over `F₂[U_1, …, U_l]` with one variable on every component be quasi-isomorphic,
as a filtered complex, to the grid complex of a grid diagram with one marked column on every
component.  In every bidegree the homology of its entries of constant coefficient between
generators of one multi-grading is then the grid homology with the marked variables zero, the hat
version (Manolescu, Ozsváth, Szabó and Thurston, Section 2).

## Main results

* `FloerAnalysis.Link.nonempty_quotientHomology_addEquiv_gridHomology`.
-/

noncomputable section

namespace FloerAnalysis.Link

open MvPolynomial HeegaardFloer
open FloerAnalysis.MinusLaws (mem_maslovPiece_iff mem_alexanderLevel_iff)

variable {G : Type*} {n : ℕ}

open Classical in
/-- The selected part of one monomial. -/
theorem monomialFilter_single (P : G → (Fin n →₀ ℕ) → Prop) (x : G) (m : Fin n →₀ ℕ)
    (a : ZMod 2) :
    monomialFilter P (Finsupp.single x (monomial m a)) =
      if P x m then Finsupp.single x (monomial m a) else 0 := by
  ext y m'
  rw [coeff_monomialFilter]
  by_cases hy : y = x
  · subst hy
    by_cases hm : m = m'
    · subst hm
      split_ifs <;> simp
    · rw [Finsupp.single_eq_same, coeff_monomial, if_neg hm, ite_self]
      split_ifs <;> simp [coeff_monomial, hm]
  · rw [Finsupp.single_eq_of_ne hy, coeff_zero, ite_self]
    split_ifs <;> simp [Finsupp.single_eq_of_ne hy]

variable {l : ℕ} (D : Grid.Diagram n) (start : Fin l → Fin n)

/-- The grid complex modulo the marked variables and lower levels is hat grid homology. -/
theorem nonempty_quotientHomology_addEquiv_gridHomology (ops : List (Fin l ⊕ D.Component))
    (hops : ∀ ω, ω ∈ ops) {ε : D.Component → ℚ} (hε : ∀ c, 0 < ε c) {g : Fin l → D.Component → ℚ}
    (hg : ∀ k, g k = Pi.single (D.comp (start k)) 1)
    (hX : IsOperatorComplex (degreeShift D.Component) (levelShift g ε)
      (monomialPiece D.maslov D.comp D.alexander)
      (D.differential (ZMod 2) fun _ => 1).toAddMonoidHom (monomialOp start))
    (s : D.Component → ℚ) (hwin : ∀ (x : Equiv.Perm (Fin n)) c (z : ℤ),
      D.alexander x c + z ≤ s c → s c - ε c < D.alexander x c + z → D.alexander x c + z = s c)
    (e : ℤ) :
    Nonempty (quotientHomology (degreeShift D.Component)
        (monomialPiece D.maslov D.comp D.alexander)
        (modPart (levelShift g ε) (monomialPiece D.maslov D.comp D.alexander)
          (monomialOp start) ops)
        (D.differential (ZMod 2) fun _ => 1).toAddMonoidHom (e, s) ≃+
      D.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image start) e s) := by
  classical
  have hS : Grid.IsSignFunction (ZMod 2) (fun _ : Grid.EmptyRectB n => (1 : ℤˣ)) := Or.inl rfl
  set Z := Finset.univ.image start with hZ
  set ψ := Grid.monomialEquiv n (ZMod 2)
  let T : ℤ × (D.Component → ℚ) → AddSubgroup ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) :=
    fun i => (D.gradedPiece (ZMod 2) Z i.1 i.2).toAddSubgroup
  have hleft : ∀ i : ℤ × (D.Component → ℚ), i.2 = s → ∀ x m,
      (IsLeft D.maslov D.comp D.alexander start ε ops i x m ↔
        (∀ k ∈ Z, m k = 0) ∧ D.generatorDegree (x, ⇑m) = (i.1, i.2)) := fun i hi x m => by
    rw [isLeft_iff hops hε (hi ▸ hwin)]
    refine and_congr
      ⟨fun h k hk => ?_, fun h k => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))⟩ ?_
    · obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hk
      exact h k'
    · rw [Grid.Diagram.generatorDegree, Prod.mk.injEq]
      rfl
  set dW := (D.blockedBoundary (ZMod 2) (fun _ => 1) Z).toAddMonoidHom
  have hT : ∀ i : ℤ × (D.Component → ℚ), i.2 = s →
      (monomialSpan (IsLeft D.maslov D.comp D.alexander start ε ops i)).map
        ψ.symm.toLinearMap.toAddMonoidHom = T i := fun i hi => by
    ext v
    constructor
    · rintro ⟨c, hc, rfl⟩
      intro g hg'
      obtain ⟨x, m⟩ := g
      have h1 : coeff (Finsupp.equivFunOnFinite.symm m) (c x) ≠ 0 := by
        rw [← ψ.apply_symm_apply c, Grid.Diagram.coeff_monomialEquiv]
        simpa using hg'
      exact (hleft i hi x _).1 (hc x _ h1)
    · intro hv
      refine ⟨ψ v, fun x m hm => ?_, by simp⟩
      rw [Grid.Diagram.coeff_monomialEquiv] at hm
      have hv' : v ∈ D.gradedPiece (ZMod 2) Z i.1 i.2 := hv
      exact (hleft i hi x m).2 (hv' (Finsupp.mem_support_iff.2 hm))
  have hsingle : ∀ i x m, i.2 = s →
      IsLeft D.maslov D.comp D.alexander start ε ops (i + degreeShift D.Component) x m →
      ψ.symm.toLinearMap.toAddMonoidHom (monomialFilter (IsLeft D.maslov D.comp D.alexander start ε
        ops i) ((D.differential (ZMod 2) fun _ => 1).toAddMonoidHom
          (Finsupp.single x (monomial m 1)))) =
        dW (ψ.symm.toLinearMap.toAddMonoidHom (Finsupp.single x (monomial m 1))) :=
      fun i x m hi hxm => by
    obtain ⟨hm0, hdeg⟩ := (hleft _ (by simp [hi]) x m).1 hxm
    apply ψ.injective
    change ψ (ψ.symm _) = ψ (D.blockedBoundary (ZMod 2) (fun _ => 1) Z (ψ.symm _))
    rw [ψ.apply_symm_apply]
    have hsymm : ψ.symm (Finsupp.single x (monomial m 1)) = Finsupp.single (x, ⇑m) 1 := by
      rw [LinearEquiv.symm_apply_eq, Grid.monomialEquiv_single]
      simp
    rw [hsymm, D.blockedBoundary_single, map_sum]
    change monomialFilter _ (D.differential (ZMod 2) (fun _ => 1)
      (Finsupp.single x (monomial m 1))) = _
    rw [D.differential_single_monomial (ZMod 2), map_sum, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r.src = x
    swap
    · rw [if_neg hr, if_neg fun h => hr h.1]
    rw [if_pos hr, show ((((fun _ => 1 : Grid.EmptyRectB n → ℤˣ) r : ℤˣ) : ℤ) : ZMod 2) = 1
      by simp, one_smul, monomialFilter_single, Grid.monomialEquiv_single, one_mul]
    have hexp : (Finsupp.equivFunOnFinite.symm (⇑m + D.rectExponent r.rect) : Fin n →₀ ℕ) =
        m + D.oExponent r.rect := by
      ext i
      simp
      rfl
    rw [hexp]
    refine if_congr ?_ rfl rfl
    rw [hleft i hi]
    have hcoe : ⇑(m + D.oExponent r.rect) = ⇑m + D.chainExponent r.rect.chain := by
      funext i
      rfl
    have hd := D.generatorDegree_tgt_sub r ⇑m
    rw [hr, hdeg] at hd
    rw [hcoe, hd, Prod.mk.injEq]
    simp only [Prod.fst_add, Prod.snd_add, add_zero, add_sub_cancel_right, true_and, hr]
    constructor
    · rintro ⟨hO, hA⟩
      refine ⟨fun i => ?_, fun i hi' => ?_⟩
      · have hsum := congrFun hA (D.comp i)
        rw [sub_eq_self, Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => by exact_mod_cast r.rect.chain_nonneg _)] at hsum
        exact_mod_cast hsum i (D.mem_columns.2 rfl)
      · have h1 := hO i hi'
        rw [Pi.add_apply, hm0 i hi', zero_add] at h1
        have h2 := r.rect.chain_nonneg (i, D.O i)
        change (r.rect.chain (i, D.O i)).toNat = 0 at h1
        omega
    · rintro ⟨hX', hO⟩
      refine ⟨fun i hi' => ?_, funext fun c => ?_⟩
      · rw [Pi.add_apply, hm0 i hi', zero_add]
        change (r.rect.chain (i, D.O i)).toNat = 0
        rw [hO i hi']
        rfl
      · simp [hX']
  obtain ⟨E⟩ := nonempty_quotientHomology_addEquiv_of_monomial hg (fun c => (hε c).le) hX ops
    ψ.symm.toLinearMap.toAddMonoidHom T s hT (fun i _ c _ h => by simpa using h) hsingle e
  obtain ⟨F⟩ := nonempty_quotient_addEquiv_submodule (k := ZMod 2)
    (S := T (e, s) ⊓ (D.blockedBoundary (ZMod 2) (fun _ => 1) Z).toAddMonoidHom.ker)
    (T := (T ((e, s) + degreeShift D.Component)).map
      (D.blockedBoundary (ZMod 2) (fun _ => 1) Z).toAddMonoidHom)
    (P := LinearMap.ker (D.gridBoundary (ZMod 2) (fun _ => 1) Z) ⊓
      D.gradedPiece (ZMod 2) Z e s)
    (N := (D.gradedPiece (ZMod 2) Z (e + 1) s).map (D.gridBoundary (ZMod 2) (fun _ => 1) Z))
    (fun v => by
      rw [D.gridBoundary_eq (ZMod 2) _ Z hS]
      exact and_comm)
    (fun v => by
      rw [D.gridBoundary_eq (ZMod 2) _ Z hS]
      simp [T])
  exact ⟨E.trans F⟩

end FloerAnalysis.Link
