import Canon.Bridge.Proofs.CGP.State.Pants.ActsClass

/-!
# Laws of conjugated pants

Let a family `y` of classes between surfaces `H k`, one for each degree, be associative, unital
and with non-zero snakes. Conjugated by mutually inverse classes between `H k` and the grading
spheres, it keeps these laws.

## Main results

* `Canon.ActsClass.conjugate_assoc`, `Canon.ActsClass.conjugate_unit`,
  `Canon.ActsClass.conjugate_snake`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.ActsClass

open DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {P : StatePairing r} {hr : ¬ 4 ∣ r} {hP : IsStatePairing P}
  {Hk Hl Hp Hkl Hlp Hn Gk Gl Gp Gkl Glp Gn : DecoratedSurface r}

/-- A composite with a middle pair that is the identity loses it. -/
theorem comp_cancel {A B C D : DecoratedSurface r} (x : ActsClass hr hP A B)
    {a : ActsClass hr hP B C} {b : ActsClass hr hP C B} (h : a * b = one hr hP B)
    (y : ActsClass hr hP B D) : x * a * (b * y) = x * y := by
  rw [comp_assoc, ← comp_assoc a, h, one_comp]

/-- Conjugation keeps associativity. -/
theorem conjugate_assoc {bk : ActsClass hr hP Gk Hk} {bl : ActsClass hr hP Gl Hl}
    {bp : ActsClass hr hP Gp Hp} {akl : ActsClass hr hP Hkl Gkl} {bkl : ActsClass hr hP Gkl Hkl}
    {alp : ActsClass hr hP Hlp Glp} {blp : ActsClass hr hP Glp Hlp}
    {an : ActsClass hr hP Hn Gn} (hkl : akl * bkl = one hr hP Hkl)
    (hlp : alp * blp = one hr hP Hlp)
    {y₁ : ActsClass hr hP (Hk.disjointUnion Hl) Hkl}
    {y₂ : ActsClass hr hP (Hkl.disjointUnion Hp) Hn}
    {y₁' : ActsClass hr hP (Hl.disjointUnion Hp) Hlp}
    {y₂' : ActsClass hr hP (Hk.disjointUnion Hlp) Hn}
    (h : sum y₁ (one hr hP Hp) * y₂ =
      label hr hP (Relabelling.sumAssoc Hk Hl Hp) * (sum (one hr hP Hk) y₁' * y₂')) :
    sum (sum bk bl * y₁ * akl) (one hr hP Gp) * (sum bkl bp * y₂ * an) =
      label hr hP (Relabelling.sumAssoc Gk Gl Gp) *
        (sum (one hr hP Gk) (sum bl bp * y₁' * alp) * (sum bk blp * y₂' * an)) := by
  have e₁ : sum (sum bk bl * y₁ * akl) (one hr hP Gp) * (sum bkl bp * y₂ * an) =
      sum (sum bk bl) bp * (sum y₁ (one hr hP Hp) * y₂) * an := by
    rw [← comp_assoc, ← comp_assoc, sum_comp, one_comp, comp_assoc _ akl, hkl, comp_one,
      ← comp_assoc (sum (sum bk bl) bp), sum_comp, comp_one]
  have e₂ : sum (one hr hP Gk) (sum bl bp * y₁' * alp) * (sum bk blp * y₂' * an) =
      sum bk (sum bl bp) * (sum (one hr hP Hk) y₁' * y₂') * an := by
    rw [← comp_assoc, ← comp_assoc, sum_comp, one_comp, comp_assoc _ alp, hlp, comp_one,
      ← comp_assoc (sum bk (sum bl bp)), sum_comp, comp_one]
  rw [e₁, e₂, h, ← comp_assoc, sum_sum_comp_sumAssoc]
  simp only [comp_assoc]

/-- Conjugation keeps the right unit. -/
theorem conjugate_unit {H₀ G₀ : DecoratedSurface r} {ak : ActsClass hr hP Hk Gk}
    {bk : ActsClass hr hP Gk Hk} {a₀ : ActsClass hr hP H₀ G₀} {b₀ : ActsClass hr hP G₀ H₀}
    (hba : bk * ak = one hr hP Gk) (h₀ : a₀ * b₀ = one hr hP H₀)
    {y : ActsClass hr hP (Hk.disjointUnion H₀) Hk} {u : ActsClass hr hP (empty r) H₀}
    (h : label hr hP (Relabelling.sumEmpty Hk (empty r)).symm * (sum (one hr hP Hk) u * y) =
      one hr hP Hk) :
    label hr hP (Relabelling.sumEmpty Gk (empty r)).symm *
      (sum (one hr hP Gk) (u * a₀) * (sum bk b₀ * y * ak)) = one hr hP Gk := by
  have e : label hr hP (Relabelling.sumEmpty Gk (empty r)).symm * (sum bk (one hr hP (empty r))) =
      bk * label hr hP (Relabelling.sumEmpty Hk (empty r)).symm := by
    rw [← comp_one (sum bk (one hr hP (empty r))),
      ← label_comp_symm (Relabelling.sumEmpty Hk (empty r)), ← comp_assoc _ (label hr hP _),
      sum_comp_sumEmpty, ← comp_assoc, ← comp_assoc, label_symm_comp, one_comp]
  have e' : sum (one hr hP Gk) (u * a₀) * (sum bk b₀) =
      sum bk (one hr hP (empty r)) * (sum (one hr hP Hk) u) := by
    rw [sum_comp, sum_comp, comp_assoc, h₀, comp_one, one_comp, comp_one, one_comp]
  rw [← comp_assoc (sum (one hr hP Gk) _), ← comp_assoc (sum (one hr hP Gk) _), e',
    ← comp_assoc, ← comp_assoc, ← comp_assoc, e, comp_assoc bk, comp_assoc bk,
    comp_assoc (label hr hP _) (sum (one hr hP Hk) u), h, comp_one, hba]

/-- Conjugation keeps snakes. -/
theorem conjugate_snake {H₀ G₀ : DecoratedSurface r} {al : ActsClass hr hP Hl Gl}
    {bl : ActsClass hr hP Gl Hl} {am : ActsClass hr hP Hk Gk} {bm : ActsClass hr hP Gk Hk}
    {a₀ : ActsClass hr hP H₀ G₀} {b₀ : ActsClass hr hP G₀ H₀}
    (hba : bl * al = one hr hP Gl) (hm : am * bm = one hr hP Hk)
    (h₀ : a₀ * b₀ = one hr hP H₀)
    {y : ActsClass hr hP (Hl.disjointUnion Hk) H₀} {t : ActsClass hr hP H₀ (empty r)}
    {E : ActsClass hr hP (empty r) (Hk.disjointUnion Hl)} {a : ℂ}
    (h : Acts a
      (label hr hP (Relabelling.sumEmpty Hl (empty r)).symm * (sum (one hr hP Hl) E) *
        (label hr hP (Relabelling.sumAssoc Hl Hk Hl).symm *
          (sum (y * t) (one hr hP Hl))))
      (label hr hP (Relabelling.ofEmptyLeft (empty r) Hl))) :
    Acts a
      (label hr hP (Relabelling.sumEmpty Gl (empty r)).symm *
        (sum (one hr hP Gl) (E * (sum am al))) *
        (label hr hP (Relabelling.sumAssoc Gl Gk Gl).symm *
          (sum (sum bl bm * y * a₀ * (b₀ * t)) (one hr hP Gl))))
      (label hr hP (Relabelling.ofEmptyLeft (empty r) Gl)) := by
  have key := (h.comp_left bl).comp_right (sum (one hr hP (empty r)) al)
  have eR : bl * label hr hP (Relabelling.ofEmptyLeft (empty r) Hl) *
      (sum (one hr hP (empty r)) al) = label hr hP (Relabelling.ofEmptyLeft (empty r) Gl) := by
    rw [comp_assoc, ← comp_ofEmptyLeft, ← comp_assoc, hba, one_comp]
  have hσ : ∀ {A B : DecoratedSurface r} (x : ActsClass hr hP A B),
      label hr hP (Relabelling.sumEmpty A (empty r)).symm * (sum x (one hr hP (empty r))) =
        x * label hr hP (Relabelling.sumEmpty B (empty r)).symm := fun {A B} x ↦ by
    rw [← comp_one (sum x (one hr hP (empty r))),
      ← label_comp_symm (Relabelling.sumEmpty B (empty r)), ← comp_assoc _ (label hr hP _),
      sum_comp_sumEmpty, ← comp_assoc, ← comp_assoc, label_symm_comp, one_comp]
  have hα : ∀ {A A' B B' C C' : DecoratedSurface r} (x : ActsClass hr hP A A')
      (y : ActsClass hr hP B B') (z : ActsClass hr hP C C'),
      sum x (sum y z) * label hr hP (Relabelling.sumAssoc A' B' C').symm =
        label hr hP (Relabelling.sumAssoc A B C).symm * (sum (sum x y) z) :=
    fun {A A' B B' C C'} x y z ↦ by
    rw [← one_comp (sum x (sum y z)), ← label_symm_comp (Relabelling.sumAssoc A B C),
      comp_assoc _ (label hr hP (Relabelling.sumAssoc A B C)), ← sum_sum_comp_sumAssoc,
      comp_assoc, comp_assoc, label_comp_symm, comp_one]
  have eL : label hr hP (Relabelling.sumEmpty Gl (empty r)).symm *
        (sum (one hr hP Gl) (E * (sum am al))) *
        (label hr hP (Relabelling.sumAssoc Gl Gk Gl).symm *
          (sum (sum bl bm * y * a₀ * (b₀ * t)) (one hr hP Gl))) =
      bl * (label hr hP (Relabelling.sumEmpty Hl (empty r)).symm * (sum (one hr hP Hl) E) *
        (label hr hP (Relabelling.sumAssoc Hl Hk Hl).symm *
          (sum (y * t) (one hr hP Hl)))) * (sum (one hr hP (empty r)) al) := by
    have e₁ : sum (one hr hP Gl) (E * (sum am al)) =
        sum (one hr hP Gl) E * (sum (one hr hP Gl) (sum am al)) := by
      rw [sum_comp, one_comp]
    have e₂ : sum (sum (one hr hP Gl) am) al *
        (sum (sum bl bm * y * a₀ * (b₀ * t)) (one hr hP Gl)) =
        sum (sum bl (one hr hP Hk)) (one hr hP Hl) * (sum (y * t) (one hr hP Hl)) *
          (sum (one hr hP (empty r)) al) := by
      rw [sum_comp, comp_one, sum_comp, one_comp, sum_comp, one_comp, comp_one,
        comp_cancel _ h₀, comp_assoc (sum bl bm), ← comp_assoc _ (sum bl bm), sum_comp, one_comp,
        hm]
    have e₃ : sum (one hr hP Gl) E * (sum bl (sum (one hr hP Hk) (one hr hP Hl))) =
        sum bl (one hr hP (empty r)) * (sum (one hr hP Hl) E) := by
      rw [one_sum_one, sum_comp, sum_comp, one_comp, comp_one, comp_one, one_comp]
    calc _ = label hr hP (Relabelling.sumEmpty Gl (empty r)).symm *
          (sum (one hr hP Gl) E * (sum (one hr hP Gl) (sum am al) *
            label hr hP (Relabelling.sumAssoc Gl Gk Gl).symm) *
              (sum (sum bl bm * y * a₀ * (b₀ * t)) (one hr hP Gl))) := by
            rw [e₁]
            simp only [comp_assoc]
      _ = label hr hP (Relabelling.sumEmpty Gl (empty r)).symm *
          (sum (one hr hP Gl) E * (sum bl (sum (one hr hP Hk) (one hr hP Hl)) *
            label hr hP (Relabelling.sumAssoc Hl Hk Hl).symm) *
              (sum (y * t) (one hr hP Hl)) * (sum (one hr hP (empty r)) al)) := by
            rw [hα, hα]
            simp only [comp_assoc] at e₂ ⊢
            rw [e₂]
      _ = _ := by
            rw [← comp_assoc (sum (one hr hP Gl) E) (sum bl _), e₃]
            simp only [← comp_assoc]
            rw [hσ]
  rwa [← eL, eR] at key

end Canon.ActsClass

end
