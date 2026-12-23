import Canon.AlgebraicTopology.AdamsSpectralSequence.Basic

/-!
# The differentials of an exact couple

The map `iᵐ` of an exact couple has image `imageIter` and kernel `kernelIter`. Hence the
differential `d_r` sends the class of a cycle `x` to the class of `j y`, for every `y` with
`k x = iʳ⁻¹ y`.
-/

universe w

open CategoryTheory

noncomputable section

namespace ComplementaryLemmas.ExactCouples

variable (X : ExactCouple.{w})

section Iterates

theorem eqToHom_bijective {a b : ℤ} (h : a = b) (n : ℤ) :
    Function.Bijective (eqToHom (congrArg (X.D · n) h)).hom := by
  subst h
  exact Function.bijective_id

/-- The image of `iᵐ : D^{t,n} → D^{s,n}`. -/
theorem range_iIter : ∀ (m : ℕ) (s t n : ℤ) (h : s + m = t),
    (X.iIter m s t n h).hom.range = X.imageIter m s n
  | 0, s, t, n, h => AddMonoidHom.range_eq_top.2 (eqToHom_bijective X (by omega : t = s) n).2
  | m + 1, s, t, n, h => by
    change (X.iIter m (s + 1) t n (by omega) ≫ X.i s (s + 1) rfl n).hom.range =
      (X.imageIter m (s + 1) n).map (X.i s (s + 1) rfl n).hom
    rw [AddCommGrpCat.hom_comp, ← AddMonoidHom.map_range, range_iIter m]

theorem iIter_succ : ∀ (m : ℕ) (s t t' n : ℤ) (h : s + (m + 1 : ℕ) = t') (h' : s + m = t)
    (h'' : t + 1 = t'), X.iIter (m + 1) s t' n h = X.i t t' h'' n ≫ X.iIter m s t n h'
  | 0, s, t, t', n, h, h', h'' => by
    obtain rfl : s = t := by omega
    obtain rfl : s + 1 = t' := by omega
    change eqToHom _ ≫ X.i s (s + 1) rfl n = X.i s (s + 1) h'' n ≫ eqToHom _
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  | m + 1, s, t, t', n, h, h', h'' => by
    change X.iIter (m + 1) (s + 1) t' n (by omega) ≫ X.i s (s + 1) rfl n =
      X.i t t' h'' n ≫ X.iIter m (s + 1) t n (by omega) ≫ X.i s (s + 1) rfl n
    rw [iIter_succ m (s + 1) t t' n (by omega) (by omega) h'', Category.assoc]

/-- The kernel of `iᵐ : D^{t,n} → D^{s,n}`. -/
theorem ker_iIter : ∀ (m : ℕ) (s t n : ℤ) (h : s + m = t),
    (X.iIter m s t n h).hom.ker = X.kernelIter m t n
  | 0, s, t, n, h =>
    (AddMonoidHom.ker_eq_bot_iff _).2 (eqToHom_bijective X (by omega : t = s) n).1
  | m + 1, s, t, n, h => by
    rw [iIter_succ X m s (t - 1) t n h (by omega) (by omega), AddCommGrpCat.hom_comp,
      ← AddMonoidHom.comap_ker, ker_iIter m]
    rfl

end Iterates

/-- The `r`-cycles `k⁻¹(im iʳ⁻¹)` of an exact couple. -/
abbrev cycles (r : ℕ+) (s n : ℤ) : AddSubgroup (X.E s n) :=
  (X.imageIter r.natPred (s + 1) (n + 1)).comap (X.k s (s + 1) rfl n (n + 1) rfl).hom

/-- The `r`-boundaries `j(ker iʳ⁻¹)` of an exact couple. -/
abbrev boundaries (r : ℕ+) (s n : ℤ) : AddSubgroup (X.E s n) :=
  (X.kernelIter r.natPred s n).map (X.j s n).hom

/-- The class of a cycle in the page `E_r`. -/
def pageMk (r : ℕ+) (s n : ℤ) : cycles X r s n →+ X.page r s n :=
  QuotientAddGroup.mk' ((boundaries X r s n).addSubgroupOf (cycles X r s n))

variable {X}

theorem j_mem_cycles (r : ℕ+) {s n : ℤ} (y : X.D s n) : (X.j s n).hom y ∈ cycles X r s n := by
  change (X.j s n ≫ X.k s (s + 1) rfl n (n + 1) rfl).hom y ∈
    X.imageIter r.natPred (s + 1) (n + 1)
  rw [X.j_k]
  exact zero_mem _

theorem pageMk_eq_zero_iff {r : ℕ+} {s n : ℤ} {x : cycles X r s n} :
    pageMk X r s n x = 0 ↔ x.1 ∈ boundaries X r s n :=
  (QuotientAddGroup.eq_zero_iff _).trans AddSubgroup.mem_addSubgroupOf

/-- The differential `d_r` sends the class of `x` to the class of `j y`, where `k x = iʳ⁻¹ y`. -/
theorem d_pageMk (r : ℕ+) {s n : ℤ} (x : cycles X r s n) (y : X.D (s + r) (n + 1))
    (h : s + 1 + r.natPred = s + r)
    (hy : (X.iIter r.natPred (s + 1) (s + r) (n + 1) h).hom y =
      (X.k s (s + 1) rfl n (n + 1) rfl).hom x.1) :
    (X.d r s n).hom (pageMk X r s n x) =
      pageMk X r (s + r) (n + 1) ⟨_, j_mem_cycles r y⟩ := by
  let φ := (X.iIter r.natPred (s + 1) (s + r) (n + 1) h).hom
  let g : X.D (s + r) (n + 1) →+ X.page r (s + r) (n + 1) :=
    (pageMk X r (s + r) (n + 1)).comp
      ((X.j (s + r) (n + 1)).hom.codRestrict _ fun y => j_mem_cycles r y)
  have hg : φ.ker ≤ g.ker := fun z hz =>
    pageMk_eq_zero_iff.2 ⟨z, (ker_iIter X _ _ _ _ h).le hz, rfl⟩
  have key : (X.d r s n).hom (pageMk X r s n x) = QuotientAddGroup.lift φ.ker g hg
      ((QuotientAddGroup.quotientKerEquivRange φ).symm
        ⟨(X.k s (s + 1) rfl n (n + 1) rfl).hom x.1, y, hy⟩) := rfl
  have hx : (⟨(X.k s (s + 1) rfl n (n + 1) rfl).hom x.1, y, hy⟩ : φ.range) =
      QuotientAddGroup.quotientKerEquivRange φ (y : X.D (s + r) (n + 1) ⧸ φ.ker) :=
    Subtype.ext hy.symm
  rw [key, hx, AddEquiv.symm_apply_apply]
  rfl

end ComplementaryLemmas.ExactCouples
