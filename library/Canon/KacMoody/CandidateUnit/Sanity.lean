/-
Tests for the candidate unit `η̂_{s,λ}` of Rouquier's 2-Kac–Moody algebra.
-/
import Canon.KacMoody.CandidateUnit
import Canon.KacMoody.RightDualCrossing.Sanity
import Canon.Lemmas.KacMoody.CandidateUnit

/-!
# Tests for the candidate unit `η̂_{s,λ}`

The tests use the map `ρ_{s,λ}` of `Canon/KacMoody/RightDualCrossing.lean`, through the images
of its entries under the functor `KacMoody.A1.toA`: the crossing `σ_ss`
(`KacMoody.A.sigmaSelf`), the counit preceded by dots and the unit followed by dots. The
entries of the inverse of `ρ_{s,λ}` are the classes `KacMoody.A.psiSelf`, `KacMoody.A.phiTo`
and `KacMoody.A.chiFrom` of the further generators of `KacMoody.A`.

* Both cases of the definition are classes of diagrams, written in the language of the
  bicategory; the value zero of an ill-formed diagram is not taken.
* For `n = ⟨h_s, λ⟩ > 0` the image of `η̂_{s,λ}` under `ρ_{s,λ}` is the tuple of the source:
  zero in `F_s E_s 1_λ` and in the copies of `1_λ` with index `i < n - 1`, and `(-1)^{n+1}` in
  the last copy. A 2-morphism with the same image under `ρ_{s,λ}` is `η̂_{s,λ}`.
* For `n ≤ 0` the image of `η̂_{s,λ}` under `σ_ss` is `(-1)^n (F_s x_s^{-n}) ∘ η_s` modulo the
  sum `N` of the images of `End(1_λ)` under the units with fewer than `-n` dots; composition
  with `σ_ss` is onto modulo `N` and its kernel modulo `N` is zero; so `η̂_{s,λ}` is the only
  2-morphism with this image modulo `N`. For `n = 0` the image is the unit `η_s`.
* For `n = 1` the candidate unit is a section of the counit `ε_s`; in the two-dimensional
  representation of `sl₂` it has the scalar `1`, so it is not zero, and its opposite is not
  a section of the counit.
-/

namespace KacMoody.A

universe u v w

open CategoryTheory PresentedBicategory Bicategory

section Rho

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k)

/-- The functor from `A₁` to `A` sends the entry of `ρ_{s,λ}` from `E_s F_s 1_λ` to
`F_s E_s 1_λ` to the class of the diagram of `σ_ss`. -/
theorem toA_map₂_rho_none_none (s : I) (lam : X) :
    (A1.toA k α Q h).map₂ (A1.rho k α h Q s lam none none) =
      Presented.cellOf ((A1.toA k α Q h).map ((A1.rhoSource k α h Q s lam).X none))
        ((A1.toA k α Q h).map ((A1.rhoTarget k α h Q s lam).X none))
        (KacMoody.sigma k α lam s s) :=
  (A1.toA_map₂_sigma k α h Q s s lam lam _).trans (Presented.cellOf_eq_cell _).symm

/-- The functor from `A₁` to `A` sends the entry of `ρ_{s,λ}` from `E_s F_s 1_λ` to the `i`-th
copy of `1_λ` to the class of the diagram with `i` dots on the strand `E_s` and the counit. -/
theorem toA_map₂_rho_none_some (s : I) (lam : X) (i : Fin (h s lam).toNat) :
    (A1.toA k α Q h).map₂ (A1.rho k α h Q s lam none (some i)) =
      cell ((A1.toA k α Q h).map ((A1.rhoSource k α h Q s lam).X none))
        ((A1.toA k α Q h).map ((A1.rhoTarget k α h Q s lam).X (some i)))
        (gen k α lam [] (Gen.dot s) [(-1, s)] ^ (i : ℕ) * gen k α lam [] (Gen.counit s) [])
        (id (dot_pow_mul_counit_mem_cells (regEx := invReg h) (domEx := invDom h)
          (codEx := invCod h) lam s i)) := by
  rw [A1.rho_none_some_eq_cell]
  exact (substFunctor_map₂_cell _ _ _ _ _ _).trans
    (cell_congr (by simp [subst_substEx_gen_dot, subst_substEx_gen_counit]))

/-- The functor from `A₁` to `A` sends the entry of `ρ_{s,λ}` from the `j`-th copy of `1_λ` to
`F_s E_s 1_λ` to the class of the diagram with the unit and `j` dots on the strand `E_s`. -/
theorem toA_map₂_rho_some_none (s : I) (lam : X) (j : Fin (-h s lam).toNat) :
    (A1.toA k α Q h).map₂ (A1.rho k α h Q s lam (some j) none) =
      cell ((A1.toA k α Q h).map ((A1.rhoSource k α h Q s lam).X (some j)))
        ((A1.toA k α Q h).map ((A1.rhoTarget k α h Q s lam).X none))
        (gen k α lam [] (Gen.unit s) [] * gen k α lam [(-1, s)] (Gen.dot s) [] ^ (j : ℕ))
        (id (unit_mul_dot_pow_mem_cells (regEx := invReg h) (domEx := invDom h)
          (codEx := invCod h) lam s j)) := by
  rw [A1.rho_some_none_eq_cell]
  exact (substFunctor_map₂_cell _ _ _ _ _ _).trans
    (cell_congr (by simp [subst_substEx_gen_dot, subst_substEx_gen_unit]))

/-- The crossing `σ_ss 1_λ` of `A`, from `E_s F_s 1_λ` to `F_s E_s 1_λ`: the class of the
diagram `KacMoody.sigma` with a unit, the crossing `τ_ss` and a counit, which the relations
`KacMoody.invRel` of `A` invert together with the other entries of `ρ_{s,λ}`. It is the image
of the entry `σ_ss` of the matrix `KacMoody.A1.rho` under the functor from `A₁` to `A`. -/
noncomputable def sigmaSelf (s : I) (lam : X) :
    F k α h Q s lam (lam - α s) rfl ≫ E k α h Q s (lam - α s) lam (sub_add_cancel lam (α s)) ⟶
      E k α h Q s lam (lam + α s) rfl ≫
        F k α h Q s (lam + α s) lam (add_sub_cancel_right lam (α s)) :=
  Presented.cellOf _ _ (KacMoody.sigma k α lam s s)

/-- The dot on the strand `E_s 1_μ` of `A`, with the weight `λ = μ + α_s` at which the strand
ends named. -/
noncomputable def dotTo (s : I) (mu lam : X) (hw : mu + α s = lam) :
    E k α h Q s mu lam hw ⟶ E k α h Q s mu lam hw :=
  Presented.cellOf _ _ (gen k α mu [] (Gen.dot s) [])

/-- With the target `μ + α_s`, the dot `dotTo` is the generating 2-morphism `x_{s,μ}` of `A`. -/
theorem dotTo_eq_dot (s : I) (mu : X) : dotTo k α h Q s mu (mu + α s) rfl = dot k α h Q s mu :=
  rfl

end Rho

section Entries

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k)

/-- The entry `ψ` of the inverse of `ρ_{s,λ}` in `A`, from `F_s E_s 1_λ` to `E_s F_s 1_λ`: the
class of the generator `KacMoody.psi`. -/
noncomputable def psiSelf (s : I) (lam : X) :
    E k α h Q s lam (lam + α s) rfl ≫
        F k α h Q s (lam + α s) lam (add_sub_cancel_right lam (α s)) ⟶
      F k α h Q s lam (lam - α s) rfl ≫ E k α h Q s (lam - α s) lam (sub_add_cancel lam (α s)) :=
  Presented.cellOf _ _ (psi k h lam s s)

/-- The entry `φ_n` of the inverse of `ρ_{s,λ}` in `A`, from the `n`-th copy of `1_λ` to
`E_s F_s 1_λ`: the class of the generator `KacMoody.phi`. -/
noncomputable def phiTo (s : I) (lam : X) (n : Fin (h s lam).toNat) :
    𝟙 (obj k α h Q lam) ⟶
      F k α h Q s lam (lam - α s) rfl ≫ E k α h Q s (lam - α s) lam (sub_add_cancel lam (α s)) :=
  Presented.cellOf _ _ (phi k h lam s n)

/-- The entry `χ_n` of the inverse of `ρ_{s,λ}` in `A`, from `F_s E_s 1_λ` to the `n`-th copy of
`1_λ`: the class of the generator `KacMoody.chi`. -/
noncomputable def chiFrom (s : I) (lam : X) (n : Fin (-h s lam).toNat) :
    E k α h Q s lam (lam + α s) rfl ≫
        F k α h Q s (lam + α s) lam (add_sub_cancel_right lam (α s)) ⟶
      𝟙 (obj k α h Q lam) :=
  Presented.cellOf _ _ (chi k h lam s n)

/-- The 2-morphism `ε_s ∘ (x_s^i F_s)` of `A` from `E_s F_s 1_λ` to `1_λ`, as the class of a
diagram: `i` dots on the strand `E_s` and then the counit. -/
noncomputable def dotCounit (s : I) (lam : X) (i : ℕ) :
    F k α h Q s lam (lam - α s) rfl ≫ E k α h Q s (lam - α s) lam (sub_add_cancel lam (α s)) ⟶
      𝟙 (obj k α h Q lam) :=
  Presented.cellOf _ _
    (gen k α lam [] (Gen.dot s) [(-1, s)] ^ i * gen k α lam [] (Gen.counit s) [])

/-- The 2-morphism `(F_s x_s^j) ∘ η_s` of `A` from `1_λ` to `F_s E_s 1_λ`, as the class of a
diagram: the unit and then `j` dots on the strand `E_s`. -/
noncomputable def unitDot (s : I) (lam : X) (j : ℕ) :
    𝟙 (obj k α h Q lam) ⟶
      E k α h Q s lam (lam + α s) rfl ≫
        F k α h Q s (lam + α s) lam (add_sub_cancel_right lam (α s)) :=
  Presented.cellOf _ _
    (gen k α lam [] (Gen.unit s) [] * gen k α lam [(-1, s)] (Gen.dot s) [] ^ j)

/-- `ε_s ∘ (x_s^i F_s)` in the language of the bicategory. -/
theorem whiskerLeft_dotTo_pow_comp_counit (s : I) (lam : X) (i : ℕ) :
    F k α h Q s lam (lam - α s) rfl ◁
        (End.of (dotTo k α h Q s (lam - α s) lam (sub_add_cancel lam (α s))) ^ i) ≫
      counit k α h Q s lam = dotCounit k α h Q s lam i :=
  whiskerLeft_dot_pow_comp_counit_eq_cellOf s _ _ i

/-- `(F_s x_s^j) ∘ η_s` in the language of the bicategory. -/
theorem unit_comp_dot_pow_whiskerRight (s : I) (lam : X) (j : ℕ) :
    unit k α h Q s lam ≫ (End.of (dot k α h Q s lam) ^ j) ▷
        F k α h Q s (lam + α s) lam (add_sub_cancel_right lam (α s)) =
      unitDot k α h Q s lam j :=
  unit_comp_dot_pow_whiskerRight_eq_cellOf s _ _ j

/-- The entry `ψ` of the inverse of `ρ_{s,λ}` followed by the entry `ε_s ∘ (x_s^n F_s)` of
`ρ_{s,λ}` is zero, for `n < ⟨h_s, λ⟩`. -/
theorem psiSelf_comp_dotCounit (s : I) (lam : X) (n : Fin (h s lam).toNat) :
    psiSelf k α h Q s lam ≫ dotCounit k α h Q s lam n = 0 :=
  cellOf_psi_comp_dotCounit (k := k) (α := α) (h := h)
    (R := fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y)
    (fun _ _ _ => Set.subset_union_right) (i := s) (a := obj k α h Q lam)
    (e := 𝟙 (obj k α h Q lam))
    (f := F k α h Q s lam (lam - α s) rfl ≫
        E k α h Q s (lam - α s) lam (sub_add_cancel lam (α s)))
    (g := E k α h Q s lam (lam + α s) rfl ≫
        F k α h Q s (lam + α s) lam (add_sub_cancel_right lam (α s)))
    (he := rfl) (hf := rfl) (hg := rfl) n

/-- The entry `φ_n` of the inverse of `ρ_{s,λ}` followed by `σ_ss` is zero. -/
theorem phiTo_comp_sigmaSelf (s : I) (lam : X) (n : Fin (h s lam).toNat) :
    phiTo k α h Q s lam n ≫ sigmaSelf k α h Q s lam = 0 :=
  cellOf_phi_comp_sigma (k := k) (α := α) (h := h)
    (R := fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y)
    (fun _ _ _ => Set.subset_union_right) (i := s) (a := obj k α h Q lam)
    (e := 𝟙 (obj k α h Q lam))
    (f := F k α h Q s lam (lam - α s) rfl ≫
        E k α h Q s (lam - α s) lam (sub_add_cancel lam (α s)))
    (g := E k α h Q s lam (lam + α s) rfl ≫
        F k α h Q s (lam + α s) lam (add_sub_cancel_right lam (α s)))
    (he := rfl) (hf := rfl) (hg := rfl) n

/-- The entry `φ_n` of the inverse of `ρ_{s,λ}` followed by the entry `ε_s ∘ (x_s^m F_s)` of
`ρ_{s,λ}` is zero for `m ≠ n`. -/
theorem phiTo_comp_dotCounit_of_ne (s : I) (lam : X) {m n : Fin (h s lam).toNat} (hmn : m ≠ n) :
    phiTo k α h Q s lam n ≫ dotCounit k α h Q s lam m = 0 :=
  cellOf_phi_comp_dotCounit_of_ne (k := k) (α := α) (h := h)
    (R := fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y)
    (fun _ _ _ => Set.subset_union_right) (i := s) (a := obj k α h Q lam)
    (e := 𝟙 (obj k α h Q lam))
    (f := F k α h Q s lam (lam - α s) rfl ≫
        E k α h Q s (lam - α s) lam (sub_add_cancel lam (α s)))
    (he := rfl) (hf := rfl) hmn

/-- The entry `φ_n` of the inverse of `ρ_{s,λ}` followed by the entry `ε_s ∘ (x_s^n F_s)` of
`ρ_{s,λ}` is the identity of `1_λ`. -/
theorem phiTo_comp_dotCounit_self (s : I) (lam : X) (n : Fin (h s lam).toNat) :
    phiTo k α h Q s lam n ≫ dotCounit k α h Q s lam n = 𝟙 _ :=
  cellOf_phi_comp_dotCounit_self (k := k) (α := α) (h := h)
    (R := fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y)
    (fun _ _ _ => Set.subset_union_right) (i := s) (a := obj k α h Q lam)
    (e := 𝟙 (obj k α h Q lam))
    (f := F k α h Q s lam (lam - α s) rfl ≫
        E k α h Q s (lam - α s) lam (sub_add_cancel lam (α s)))
    (he := rfl) (hf := rfl) n

/-- `σ_ss` followed by the entry `χ_n` of the inverse of `ρ_{s,λ}` is zero. -/
theorem sigmaSelf_comp_chiFrom (s : I) (lam : X) (n : Fin (-h s lam).toNat) :
    sigmaSelf k α h Q s lam ≫ chiFrom k α h Q s lam n = 0 :=
  cellOf_sigma_comp_chi (k := k) (α := α) (h := h)
    (R := fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y)
    (fun _ _ _ => Set.subset_union_right) (i := s) (a := obj k α h Q lam)
    (e := 𝟙 (obj k α h Q lam))
    (f := F k α h Q s lam (lam - α s) rfl ≫
        E k α h Q s (lam - α s) lam (sub_add_cancel lam (α s)))
    (g := E k α h Q s lam (lam + α s) rfl ≫
        F k α h Q s (lam + α s) lam (add_sub_cancel_right lam (α s)))
    (he := rfl) (hf := rfl) (hg := rfl) n

/-- The entry `(F_s x_s^n) ∘ η_s` of `ρ_{s,λ}` followed by the entry `ψ` of its inverse is zero,
for `n < -⟨h_s, λ⟩`. -/
theorem unitDot_comp_psiSelf (s : I) (lam : X) (n : Fin (-h s lam).toNat) :
    unitDot k α h Q s lam n ≫ psiSelf k α h Q s lam = 0 :=
  cellOf_unitDot_comp_psi (k := k) (α := α) (h := h)
    (R := fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y)
    (fun _ _ _ => Set.subset_union_right) (i := s) (a := obj k α h Q lam)
    (e := 𝟙 (obj k α h Q lam))
    (f := F k α h Q s lam (lam - α s) rfl ≫
        E k α h Q s (lam - α s) lam (sub_add_cancel lam (α s)))
    (g := E k α h Q s lam (lam + α s) rfl ≫
        F k α h Q s (lam + α s) lam (add_sub_cancel_right lam (α s)))
    (he := rfl) (hf := rfl) (hg := rfl) n

/-- The entry `(F_s x_s^m) ∘ η_s` of `ρ_{s,λ}` followed by the entry `χ_n` of its inverse is zero
for `m ≠ n`. -/
theorem unitDot_comp_chiFrom_of_ne (s : I) (lam : X) {m n : Fin (-h s lam).toNat} (hmn : m ≠ n) :
    unitDot k α h Q s lam m ≫ chiFrom k α h Q s lam n = 0 :=
  cellOf_unitDot_comp_chi_of_ne (k := k) (α := α) (h := h)
    (R := fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y)
    (fun _ _ _ => Set.subset_union_right) (i := s) (a := obj k α h Q lam)
    (e := 𝟙 (obj k α h Q lam))
    (g := E k α h Q s lam (lam + α s) rfl ≫
        F k α h Q s (lam + α s) lam (add_sub_cancel_right lam (α s)))
    (he := rfl) (hg := rfl) hmn

/-- The entry `(F_s x_s^n) ∘ η_s` of `ρ_{s,λ}` followed by the entry `χ_n` of its inverse is the
identity of `1_λ`. -/
theorem unitDot_comp_chiFrom_self (s : I) (lam : X) (n : Fin (-h s lam).toNat) :
    unitDot k α h Q s lam n ≫ chiFrom k α h Q s lam n = 𝟙 _ :=
  cellOf_unitDot_comp_chi_self (k := k) (α := α) (h := h)
    (R := fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y)
    (fun _ _ _ => Set.subset_union_right) (i := s) (a := obj k α h Q lam)
    (e := 𝟙 (obj k α h Q lam))
    (g := E k α h Q s lam (lam + α s) rfl ≫
        F k α h Q s (lam + α s) lam (add_sub_cancel_right lam (α s)))
    (he := rfl) (hg := rfl) n

/-- The map `ρ_{s,λ}` followed by its inverse is the identity of `E_s F_s 1_λ`. -/
theorem sigmaSelf_comp_psiSelf_add_sum (s : I) (lam : X) :
    sigmaSelf k α h Q s lam ≫ psiSelf k α h Q s lam +
        ∑ n : Fin (h s lam).toNat, dotCounit k α h Q s lam n ≫ phiTo k α h Q s lam n = 𝟙 _ :=
  cellOf_sigma_comp_psi_add_sum (k := k) (α := α) (h := h)
    (R := fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y)
    (fun _ _ _ => Set.subset_union_right) (i := s) (a := obj k α h Q lam)
    (e := 𝟙 (obj k α h Q lam))
    (f := F k α h Q s lam (lam - α s) rfl ≫
        E k α h Q s (lam - α s) lam (sub_add_cancel lam (α s)))
    (g := E k α h Q s lam (lam + α s) rfl ≫
        F k α h Q s (lam + α s) lam (add_sub_cancel_right lam (α s)))
    (he := rfl) (hf := rfl) (hg := rfl)

/-- The inverse of `ρ_{s,λ}` followed by `ρ_{s,λ}` is the identity of `F_s E_s 1_λ`. -/
theorem psiSelf_comp_sigmaSelf_add_sum (s : I) (lam : X) :
    psiSelf k α h Q s lam ≫ sigmaSelf k α h Q s lam +
        ∑ n : Fin (-h s lam).toNat, chiFrom k α h Q s lam n ≫ unitDot k α h Q s lam n = 𝟙 _ :=
  cellOf_psi_comp_sigma_add_sum (k := k) (α := α) (h := h)
    (R := fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y)
    (fun _ _ _ => Set.subset_union_right) (i := s) (a := obj k α h Q lam)
    (e := 𝟙 (obj k α h Q lam))
    (f := F k α h Q s lam (lam - α s) rfl ≫
        E k α h Q s (lam - α s) lam (sub_add_cancel lam (α s)))
    (g := E k α h Q s lam (lam + α s) rfl ≫
        F k α h Q s (lam + α s) lam (add_sub_cancel_right lam (α s)))
    (he := rfl) (hf := rfl) (hg := rfl)

end Entries

section Tests

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k)

/-- For `n = ⟨h_s, λ⟩ > 0` the candidate unit is `(-1)^{n+1}` times the class of the generator
`φ_{n-1}`, the entry of the inverse of `ρ_{s,λ}` on the last copy of `1_λ`: the value zero of
`KacMoody.Presented.cellOf` is not taken. -/
theorem candidateUnit_eq_smul_of_pos (s : I) (lam : X) (hn : 0 < h s lam) :
    candidateUnit k α h Q s lam =
      (-1 : k) ^ ((h s lam).toNat + 1) • phiTo k α h Q s lam ⟨(h s lam).toNat - 1, by omega⟩ := by
  rw [candidateUnit, dif_pos hn]
  exact cellOf_smul _ (id (phi_mem_cells h lam s _))

/-- For `n = ⟨h_s, λ⟩ ≤ 0` the candidate unit is `(-1)^n ψ ∘ (F_s x_s^{-n}) ∘ η_s`, a composite
of classes of diagrams: the value zero of `KacMoody.Presented.cellOf` is not taken. -/
theorem candidateUnit_eq_smul_of_nonpos (s : I) (lam : X) (hn : h s lam ≤ 0) :
    candidateUnit k α h Q s lam =
      (-1 : k) ^ (-h s lam).toNat •
        (unitDot k α h Q s lam (-h s lam).toNat ≫ psiSelf k α h Q s lam) := by
  have hu : gen k α lam [] (Gen.unit s) [] *
      gen k α lam [(-1, s)] (Gen.dot s) [] ^ (-h s lam).toNat ∈
      cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) lam []
        [(-1, s), (1, s)] := unit_mul_dot_pow_mem_cells lam s _
  have hp := psi_mem_cells (k := k) (α := α) h lam s s
  have h1 : candidateUnit k α h Q s lam =
      cell (𝟙 (obj k α h Q lam))
        (F k α h Q s lam (lam - α s) rfl ≫
          E k α h Q s (lam - α s) lam (sub_add_cancel lam (α s)))
        ((-1 : k) ^ (-h s lam).toNat • (gen k α lam [] (Gen.unit s) [] *
          gen k α lam [(-1, s)] (Gen.dot s) [] ^ (-h s lam).toNat * psi k h lam s s))
        (id (Submodule.smul_mem _ _ (mul_mem_cells hu hp))) := by
    rw [candidateUnit, dif_neg (not_lt.2 hn)]
    exact Presented.cellOf_eq_cell _
  have h2 : unitDot k α h Q s lam (-h s lam).toNat =
      cell (𝟙 (obj k α h Q lam))
        (E k α h Q s lam (lam + α s) rfl ≫
          F k α h Q s (lam + α s) lam (add_sub_cancel_right lam (α s)))
        (gen k α lam [] (Gen.unit s) [] *
          gen k α lam [(-1, s)] (Gen.dot s) [] ^ (-h s lam).toNat) (id hu) :=
    Presented.cellOf_eq_cell _
  have h3 : psiSelf k α h Q s lam =
      cell (E k α h Q s lam (lam + α s) rfl ≫
          F k α h Q s (lam + α s) lam (add_sub_cancel_right lam (α s)))
        (F k α h Q s lam (lam - α s) rfl ≫
          E k α h Q s (lam - α s) lam (sub_add_cancel lam (α s)))
        (psi k h lam s s) (id hp) :=
    Presented.cellOf_eq_cell _
  rw [h1, h2, h3]
  rfl

/-- For `n = ⟨h_s, λ⟩ > 0`, the component of `ρ_{s,λ} ∘ η̂_{s,λ}` in `F_s E_s 1_λ` is zero:
`σ_ss ∘ η̂_{s,λ} = 0`. -/
theorem candidateUnit_comp_sigmaSelf_of_pos (s : I) (lam : X) (hn : 0 < h s lam) :
    candidateUnit k α h Q s lam ≫ sigmaSelf k α h Q s lam = 0 := by
  rw [candidateUnit_eq_smul_of_pos k α h Q s lam hn, Linear.smul_comp, phiTo_comp_sigmaSelf,
    smul_zero]

/-- For `n = ⟨h_s, λ⟩ > 0`, the component of `ρ_{s,λ} ∘ η̂_{s,λ}` in the `i`-th copy of `1_λ`,
which is `ε_s ∘ (x_s^i F_s) ∘ η̂_{s,λ}`, is `(-1)^{n+1}` times the identity for the last copy,
`i = n - 1`, and zero for the other copies. With the test `candidateUnit_comp_sigmaSelf_of_pos`
this says that `ρ_{s,λ} ∘ η̂_{s,λ}` is the tuple `(0, 0, …, 0, (-1)^{n+1})`. -/
theorem candidateUnit_comp_dotCounit_of_pos (s : I) (lam : X) (hn : 0 < h s lam)
    (i : Fin (h s lam).toNat) :
    candidateUnit k α h Q s lam ≫ F k α h Q s lam (lam - α s) rfl ◁
          (End.of (dotTo k α h Q s (lam - α s) lam (sub_add_cancel lam (α s))) ^ (i : ℕ)) ≫
        counit k α h Q s lam =
      if (i : ℕ) + 1 = (h s lam).toNat then
        (-1 : k) ^ ((h s lam).toNat + 1) • 𝟙 (𝟙 (obj k α h Q lam))
      else 0 := by
  rw [whiskerLeft_dotTo_pow_comp_counit, candidateUnit_eq_smul_of_pos k α h Q s lam hn,
    Linear.smul_comp]
  split_ifs with hi
  · have hi' : i = ⟨(h s lam).toNat - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [hi', phiTo_comp_dotCounit_self]
  · rw [phiTo_comp_dotCounit_of_ne k α h Q s lam (fun e => hi (by rw [e]; simp; omega)),
      smul_zero]

/-- A 2-morphism to `E_s F_s 1_λ` is the sum of its components under `ρ_{s,λ}` followed by the
entries of the inverse of `ρ_{s,λ}`. -/
theorem eq_comp_sigmaSelf_comp_psiSelf_add_sum (s : I) (lam : X)
    (θ : 𝟙 (obj k α h Q lam) ⟶
        F k α h Q s lam (lam - α s) rfl ≫ E k α h Q s (lam - α s) lam (sub_add_cancel lam (α s))) :
    θ = (θ ≫ sigmaSelf k α h Q s lam) ≫ psiSelf k α h Q s lam +
      ∑ n : Fin (h s lam).toNat, (θ ≫ dotCounit k α h Q s lam n) ≫ phiTo k α h Q s lam n := by
  have h1 := congrArg (θ ≫ ·) (sigmaSelf_comp_psiSelf_add_sum k α h Q s lam)
  simp only [Preadditive.comp_add, Preadditive.comp_sum, Category.comp_id] at h1
  simpa only [Category.assoc] using h1.symm

/-- The candidate unit is determined by its image under `ρ_{s,λ}`: a 2-morphism
`η' : 1_λ → E_s F_s 1_λ` with `σ_ss ∘ η' = σ_ss ∘ η̂_{s,λ}` and
`ε_s ∘ (x_s^i F_s) ∘ η' = ε_s ∘ (x_s^i F_s) ∘ η̂_{s,λ}` for all `i < ⟨h_s, λ⟩` is `η̂_{s,λ}`.
For `⟨h_s, λ⟩ > 0` this is the uniqueness in the definition of `η̂_{s,λ}`. -/
theorem eq_candidateUnit_of_comp_eq (s : I) (lam : X)
    (η' : 𝟙 (obj k α h Q lam) ⟶
        F k α h Q s lam (lam - α s) rfl ≫ E k α h Q s (lam - α s) lam (sub_add_cancel lam (α s)))
    (h0 : η' ≫ sigmaSelf k α h Q s lam = candidateUnit k α h Q s lam ≫ sigmaSelf k α h Q s lam)
    (h1 : ∀ i : Fin (h s lam).toNat,
      η' ≫ F k α h Q s lam (lam - α s) rfl ◁
          (End.of (dotTo k α h Q s (lam - α s) lam (sub_add_cancel lam (α s))) ^ (i : ℕ)) ≫
        counit k α h Q s lam =
        candidateUnit k α h Q s lam ≫ F k α h Q s lam (lam - α s) rfl ◁
          (End.of (dotTo k α h Q s (lam - α s) lam (sub_add_cancel lam (α s))) ^ (i : ℕ)) ≫
        counit k α h Q s lam) :
    η' = candidateUnit k α h Q s lam := by
  simp only [whiskerLeft_dotTo_pow_comp_counit] at h1
  rw [eq_comp_sigmaSelf_comp_psiSelf_add_sum k α h Q s lam η',
    eq_comp_sigmaSelf_comp_psiSelf_add_sum k α h Q s lam (candidateUnit k α h Q s lam), h0]
  exact congrArg _ (Finset.sum_congr rfl fun n _ => by rw [h1 n])

/-- For `n = ⟨h_s, λ⟩ ≤ 0`, the 2-morphism `σ_ss ∘ η̂_{s,λ}` is `(-1)^n (F_s x_s^{-n}) ∘ η_s`
modulo the sum `N` of the subspaces `((F_s x_s^j) ∘ η_s) · End(1_λ)`, `0 ≤ j < -n`. -/
theorem candidateUnit_comp_sigmaSelf_of_nonpos (s : I) (lam : X) (hn : h s lam ≤ 0) :
    ∃ c : Fin (-h s lam).toNat → (𝟙 (obj k α h Q lam) ⟶ 𝟙 (obj k α h Q lam)),
      candidateUnit k α h Q s lam ≫ sigmaSelf k α h Q s lam =
        (-1 : k) ^ (-h s lam).toNat •
          (unit k α h Q s lam ≫ (End.of (dot k α h Q s lam) ^ (-h s lam).toNat) ▷
            F k α h Q s (lam + α s) lam (add_sub_cancel_right lam (α s))) +
        ∑ j : Fin (-h s lam).toNat, c j ≫
          unit k α h Q s lam ≫ (End.of (dot k α h Q s lam) ^ (j : ℕ)) ▷
            F k α h Q s (lam + α s) lam (add_sub_cancel_right lam (α s)) := by
  simp only [unit_comp_dot_pow_whiskerRight]
  refine ⟨fun j => -(((-1 : k) ^ (-h s lam).toNat • unitDot k α h Q s lam (-h s lam).toNat) ≫
    chiFrom k α h Q s lam j), ?_⟩
  have e : psiSelf k α h Q s lam ≫ sigmaSelf k α h Q s lam =
      𝟙 _ - ∑ n : Fin (-h s lam).toNat, chiFrom k α h Q s lam n ≫ unitDot k α h Q s lam n :=
    eq_sub_of_add_eq (psiSelf_comp_sigmaSelf_add_sum k α h Q s lam)
  rw [candidateUnit_eq_smul_of_nonpos k α h Q s lam hn, ← Linear.smul_comp, Category.assoc, e]
  exact Preadditive.comp_id_sub_sum _ _ _

/-- For `n = ⟨h_s, λ⟩ ≤ 0`, composition with `σ_ss` is a bijection from the 2-morphisms
`1_λ → E_s F_s 1_λ` onto the 2-morphisms `1_λ → F_s E_s 1_λ` modulo the sum `N` of the subspaces
`((F_s x_s^j) ∘ η_s) · End(1_λ)`, `0 ≤ j < -n`, and the candidate unit is the only 2-morphism
that it sends to the class of `(-1)^n (F_s x_s^{-n}) ∘ η_s`: every 2-morphism
`g : 1_λ → F_s E_s 1_λ` is congruent to some `σ_ss ∘ η'` modulo `N`; a 2-morphism `η'` with
`σ_ss ∘ η'` in `N` is zero; and a 2-morphism `η'` with `σ_ss ∘ η'` congruent to
`(-1)^n (F_s x_s^{-n}) ∘ η_s` modulo `N` is `η̂_{s,λ}`. -/
theorem eq_candidateUnit_of_comp_sigmaSelf_of_nonpos (s : I) (lam : X) (hn : h s lam ≤ 0) :
    (∀ g : 𝟙 (obj k α h Q lam) ⟶ E k α h Q s lam (lam + α s) rfl ≫
        F k α h Q s (lam + α s) lam (add_sub_cancel_right lam (α s)),
      ∃ (η' : 𝟙 (obj k α h Q lam) ⟶
          F k α h Q s lam (lam - α s) rfl ≫ E k α h Q s (lam - α s) lam (sub_add_cancel lam (α s)))
        (c : Fin (-h s lam).toNat → (𝟙 (obj k α h Q lam) ⟶ 𝟙 (obj k α h Q lam))),
        η' ≫ sigmaSelf k α h Q s lam = g + ∑ j : Fin (-h s lam).toNat, c j ≫
          unit k α h Q s lam ≫ (End.of (dot k α h Q s lam) ^ (j : ℕ)) ▷
            F k α h Q s (lam + α s) lam (add_sub_cancel_right lam (α s))) ∧
    (∀ (η' : 𝟙 (obj k α h Q lam) ⟶
        F k α h Q s lam (lam - α s) rfl ≫ E k α h Q s (lam - α s) lam (sub_add_cancel lam (α s)))
      (c : Fin (-h s lam).toNat → (𝟙 (obj k α h Q lam) ⟶ 𝟙 (obj k α h Q lam))),
      η' ≫ sigmaSelf k α h Q s lam = ∑ j : Fin (-h s lam).toNat, c j ≫
          unit k α h Q s lam ≫ (End.of (dot k α h Q s lam) ^ (j : ℕ)) ▷
            F k α h Q s (lam + α s) lam (add_sub_cancel_right lam (α s)) →
        η' = 0) ∧
    ∀ (η' : 𝟙 (obj k α h Q lam) ⟶
        F k α h Q s lam (lam - α s) rfl ≫ E k α h Q s (lam - α s) lam (sub_add_cancel lam (α s)))
      (c : Fin (-h s lam).toNat → (𝟙 (obj k α h Q lam) ⟶ 𝟙 (obj k α h Q lam))),
      η' ≫ sigmaSelf k α h Q s lam =
          (-1 : k) ^ (-h s lam).toNat •
            (unit k α h Q s lam ≫ (End.of (dot k α h Q s lam) ^ (-h s lam).toNat) ▷
              F k α h Q s (lam + α s) lam (add_sub_cancel_right lam (α s))) +
          ∑ j : Fin (-h s lam).toNat, c j ≫
            unit k α h Q s lam ≫ (End.of (dot k α h Q s lam) ^ (j : ℕ)) ▷
              F k α h Q s (lam + α s) lam (add_sub_cancel_right lam (α s)) →
        η' = candidateUnit k α h Q s lam := by
  simp only [unit_comp_dot_pow_whiskerRight]
  have : IsEmpty (Fin (h s lam).toNat) := by
    rw [Int.toNat_of_nonpos hn]
    infer_instance
  have hσψ : sigmaSelf k α h Q s lam ≫ psiSelf k α h Q s lam = 𝟙 _ :=
    Preadditive.eq_of_add_sum_eq_of_isEmpty (sigmaSelf_comp_psiSelf_add_sum k α h Q s lam)
  have e : psiSelf k α h Q s lam ≫ sigmaSelf k α h Q s lam =
      𝟙 _ - ∑ n : Fin (-h s lam).toNat, chiFrom k α h Q s lam n ≫ unitDot k α h Q s lam n :=
    eq_sub_of_add_eq (psiSelf_comp_sigmaSelf_add_sum k α h Q s lam)
  refine ⟨fun g => ⟨g ≫ psiSelf k α h Q s lam, fun j => -(g ≫ chiFrom k α h Q s lam j), ?_⟩,
    fun η' c hc => ?_, fun η' c hc => ?_⟩
  · rw [Category.assoc, e]
    exact Preadditive.comp_id_sub_sum _ _ _
  · exact Preadditive.eq_zero_of_comp_eq_sum hσψ (unitDot_comp_psiSelf k α h Q s lam) hc
  · have h1 := Preadditive.eq_comp_of_comp_eq_add_sum hσψ
      (unitDot_comp_psiSelf k α h Q s lam) hc
    rw [h1, candidateUnit_eq_smul_of_nonpos k α h Q s lam hn, Linear.smul_comp]

/-- For `⟨h_s, λ⟩ = 0`, where `ρ_{s,λ} = σ_ss` and `N = 0`, the candidate unit is the
2-morphism that `σ_ss` carries to the unit `η_s`. -/
theorem candidateUnit_comp_sigmaSelf_of_eq_zero (s : I) (lam : X) (hd : h s lam = 0) :
    candidateUnit k α h Q s lam ≫ sigmaSelf k α h Q s lam = unit k α h Q s lam := by
  obtain ⟨c, hc⟩ := candidateUnit_comp_sigmaSelf_of_nonpos k α h Q s lam hd.le
  have h0 : (-h s lam).toNat = 0 := by omega
  have : IsEmpty (Fin (-h s lam).toNat) := by
    rw [h0]
    infer_instance
  rw [← Preadditive.eq_of_add_sum_eq_of_isEmpty hc.symm, h0, pow_zero, one_smul, pow_zero,
    End.one_def, id_whiskerRight, Category.comp_id]

/-- For `⟨h_s, λ⟩ = 1` the candidate unit is a section of the counit:
`ε_s ∘ η̂_{s,λ} = 1`, the only component of `ρ_{s,λ} ∘ η̂_{s,λ}` in a copy of `1_λ`. -/
theorem candidateUnit_comp_counit (s : I) (lam : X) (hn : h s lam = 1) :
    candidateUnit k α h Q s lam ≫ counit k α h Q s lam = 𝟙 (𝟙 (obj k α h Q lam)) := by
  have h2 : (h s lam).toNat = 1 := by omega
  have h3 : (-1 : k) ^ ((h s lam).toNat + 1) = 1 := by
    rw [h2]
    norm_num
  have h1 := candidateUnit_comp_dotCounit_of_pos k α h Q s lam (by omega) ⟨0, by omega⟩
  rw [if_pos (by simp [h2]), h3, one_smul] at h1
  simpa [End.one_def] using h1

end Tests

section RankOne

open RankOne

variable {k : Type w} [CommRing k] (Q : Unit → Unit → MvPolynomial (Fin 2) k) (ξ : k)

/-- In Rouquier's 2-category of `sl₂`, the linear forms given by the two-dimensional
representation send the candidate unit at the weight `1` to `1`. -/
theorem characterA_candidateUnit :
    characterA Q ξ _ _ (candidateUnit k root coroot Q () 1) = 1 := by
  have h1 := congrArg (characterA Q ξ _ _) (candidateUnit_comp_counit k root coroot Q () 1 rfl)
  rw [characterA_comp, characterA_counit, mul_one] at h1
  exact h1.trans (characterA_id Q ξ _ (Or.inr rfl))

/-- The candidate unit of `sl₂` at the weight `1` is not zero, over any nonzero ring. -/
theorem candidateUnit_ne_zero [Nontrivial k] : candidateUnit k root coroot Q () 1 ≠ 0 := by
  intro h0
  have h1 := characterA_candidateUnit Q 0
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

/-- The sign matters: over the rationals the opposite of the candidate unit of `sl₂` at the
weight `1` is not a section of the counit. -/
theorem neg_candidateUnit_comp_counit_ne (Q : Unit → Unit → MvPolynomial (Fin 2) ℚ) :
    (-candidateUnit ℚ root coroot Q () 1) ≫ counit ℚ root coroot Q () 1 ≠
      𝟙 (𝟙 (obj ℚ root coroot Q 1)) := by
  intro h0
  have h1 := congrArg (characterA Q 0 _ _) h0
  have h2 : characterA Q 0 _ _ (𝟙 (𝟙 (obj ℚ root coroot Q 1))) = 1 :=
    characterA_id Q 0 _ (Or.inr rfl)
  rw [characterA_comp, characterA_counit, mul_one, map_neg, characterA_candidateUnit, h2] at h1
  norm_num at h1

end RankOne

end KacMoody.A
