import Canon.Lemmas.ClassicalLanglands.DerivedTensor.CyclicRightIso
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamHom
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamStalk

/-!
# Common translates of two sections

Let `e` be a section of an `(R, S)`-bimodule and `e'` one of an `(S, R)`-bimodule over `U`. A
section `s` of `S` has the common translate `b`, a section of `R` commuting with given ones, when
it moves both to `b`. The pairs are closed under restriction, sums, products and inverses, so it
is enough to give common translates of generators of `S`.

## Main results

* `SheafRightQuotient.IsCommonTranslate.mul`, `SheafRightQuotient.IsCommonTranslate.inverse`.
* `SheafRightQuotient.moduleGerm_rightMul_eq_zero_of_mem`: the right ideal of sections killing a
  section kills its germs.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite

namespace ClassicalLanglands.SixOperations.SheafRightQuotient

open RelativeBimodule

variable {X : TopCat.{u}} {S R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {U : Opens X}
  {d : ℕ} {T : RelativeBimodule (𝟙 X) R.obj S.obj} {T' : RelativeBimodule (𝟙 X) S.obj R.obj}
  (a : Fin d → R.obj.obj (op U)) (e : T.carrier.obj (op U)) (e' : T'.carrier.obj (op U))

/-- Over `W` the section `s` moves both `e` and `e'` to `b`, which commutes with the `a`. -/
structure IsCommonTranslate {W : Opens X} (hW : W ≤ U) (s : S.obj.obj (op W))
    (b : R.obj.obj (op W)) : Prop where
  /-- The translate commutes with the sections. -/
  commute : ∀ l, Commute b (resElts R a hW l)
  /-- The translate of `e`. -/
  rightMul_eq : T.rightMul s (T.res (homOfLE hW) e) = b • T.res (homOfLE hW) e
  /-- The translate of `e'`. -/
  smul_eq : s • T'.res (homOfLE hW) e' = T'.rightMul b (T'.res (homOfLE hW) e')

variable {a e e'} {W : Opens X} {hW : W ≤ U} {s s' : S.obj.obj (op W)} {b b' : R.obj.obj (op W)}

/-- Common translates restrict. -/
theorem IsCommonTranslate.res (h : IsCommonTranslate a e e' hW s b) {W' : Opens X}
    (hW' : W' ≤ W) :
    IsCommonTranslate a e e' (hW'.trans hW) (resRing S hW' s) (resRing R hW' b) where
  commute l := Eq.mp (congrArg (Commute _) (resRing_resRing R hW hW' (a l)))
    ((h.commute l).map (resRing R hW'))
  rightMul_eq := by
    have h' := congrArg (T.res (homOfLE hW')) h.rightMul_eq
    rw [res_rightMul, bimoduleRes_smul, ← res_comp] at h'
    exact h'
  smul_eq := by
    have h' := congrArg (T'.res (homOfLE hW')) h.smul_eq
    rw [res_rightMul, T'.res_smul, ← res_comp] at h'
    exact h'

/-- Common translates add. -/
theorem IsCommonTranslate.add (h : IsCommonTranslate a e e' hW s b)
    (h' : IsCommonTranslate a e e' hW s' b') :
    IsCommonTranslate a e e' hW (s + s') (b + b') where
  commute l := (h.commute l).add_left (h'.commute l)
  rightMul_eq := by
    rw [rightMul, MulOpposite.op_add, map_add, LinearMap.add_apply, add_smul]
    exact congrArg₂ (· + ·) h.rightMul_eq h'.rightMul_eq
  smul_eq := by
    rw [rightMul, MulOpposite.op_add, map_add, LinearMap.add_apply, add_smul]
    exact congrArg₂ (· + ·) h.smul_eq h'.smul_eq

/-- Common translates multiply in the same order. -/
theorem IsCommonTranslate.mul (h : IsCommonTranslate a e e' hW s b)
    (h' : IsCommonTranslate a e e' hW s' b') :
    IsCommonTranslate a e e' hW (s * s') (b * b') where
  commute l := (h.commute l).mul_left (h'.commute l)
  rightMul_eq := by
    rw [rightMul_mul, h.rightMul_eq, map_smul, h'.rightMul_eq, smul_smul]
  smul_eq := by
    rw [rightMul_mul, mul_smul, h'.smul_eq, ← map_smul, h.smul_eq]

/-- A two-sided inverse has the inverse as common translate. -/
theorem IsCommonTranslate.inverse (h : IsCommonTranslate a e e' hW s b) (hs : s * s' = 1)
    (hs' : s' * s = 1) (hb : b * b' = 1) (hb' : b' * b = 1) :
    IsCommonTranslate a e e' hW s' b' where
  commute l := by
    have hl := (h.commute l).eq
    calc b' * resElts R a hW l = b' * resElts R a hW l * (b * b') := by rw [hb, mul_one]
      _ = b' * (resElts R a hW l * b) * b' := by simp only [mul_assoc]
      _ = b' * (b * resElts R a hW l) * b' := by rw [hl]
      _ = b' * b * resElts R a hW l * b' := by simp only [mul_assoc]
      _ = resElts R a hW l * b' := by rw [hb', one_mul]
  rightMul_eq := by
    have h₁ := congrArg (T.rightMul s') h.rightMul_eq
    rw [← rightMul_mul, hs, map_smul, rightMul, MulOpposite.op_one, map_one,
      Module.End.one_apply] at h₁
    refine Eq.trans ?_ (congrArg (b' • ·) h₁).symm
    rw [smul_smul, hb', one_smul]
  smul_eq := by
    have h₁ := congrArg (fun t => s' • T'.rightMul b' t) h.smul_eq
    rw [← rightMul_mul, hb, map_smul, ← mul_smul, hs', one_smul, rightMul,
      rightMul, MulOpposite.op_one, map_one, Module.End.one_apply] at h₁
    exact h₁.symm

section Annihilator

open DerivedTensor (moduleGerm moduleGerm_res)

/-- Right translates of a section by sections with equal germs have equal germs. -/
theorem moduleGerm_rightMul_congr {W W' : Opens X} (hW : W ≤ U) (hW' : W' ≤ U) {x : X}
    (hx : x ∈ W) (hx' : x ∈ W') {r : R.obj.obj (op W)} {r' : R.obj.obj (op W')}
    (h : SheafOfModules.stalkGerm (SheafOfModules.unit R) W x hx r =
      SheafOfModules.stalkGerm (SheafOfModules.unit R) W' x hx' r') :
    moduleGerm T'.carrier W x hx (T'.rightMul r (T'.res (homOfLE hW) e')) =
      moduleGerm T'.carrier W' x hx' (T'.rightMul r' (T'.res (homOfLE hW') e')) := by
  obtain ⟨O, hxO, i, j, he⟩ := TopCat.Presheaf.germ_eq
    (SheafOfModules.unit R).val.presheaf x hx hx' r r' h
  rw [← moduleGerm_res (M := T'.carrier) i.le hxO, ← moduleGerm_res (M := T'.carrier) j.le hxO]
  refine congrArg _ ?_
  change T'.res (homOfLE i.le) _ = T'.res (homOfLE j.le) _
  rw [res_rightMul, res_rightMul, ← res_comp, ← res_comp]
  exact congrArg (fun q => T'.rightMul q (T'.res (homOfLE (i.le.trans hW)) e')) he

/-- If the sections kill `e'`, so does their right ideal on germs. -/
theorem moduleGerm_rightMul_eq_zero_of_mem (hkill : ∀ l, T'.rightMul (a l) e' = 0)
    {W : Opens X} (hW : W ≤ U) {x : X} (hx : x ∈ W) (r : R.obj.obj (op W))
    (hr : SheafOfModules.stalkGerm (SheafOfModules.unit R) W x hx r ∈
      ⨆ l : {l : Fin d // l.1 < d},
        (stalkSMul R a (hW hx) (SheafOfModules.unit R) l).range) :
    moduleGerm T'.carrier W x hx (T'.rightMul r (T'.res (homOfLE hW) e')) = 0 := by
  let M := SheafOfModules.unit R
  refine AddSubgroup.iSup_induction (C := fun α => ∀ (W' : Opens X) (hW' : W' ≤ U)
      (hx' : x ∈ W') (r' : R.obj.obj (op W')), SheafOfModules.stalkGerm M W' x hx' r' = α →
      moduleGerm T'.carrier W' x hx' (T'.rightMul r' (T'.res (homOfLE hW') e')) = 0)
    (fun l : {l : Fin d // l.1 < d} => (stalkSMul R a (hW hx) M l).range) hr ?_ ?_ ?_ W hW hx r rfl
  · rintro l α ⟨β, rfl⟩ W' hW' hx' r' he
    obtain ⟨O, hO, hxO, b, rfl⟩ := exists_germ_le R (hW hx) M β
    rw [stalkSMul_germ R a (hW hx) M l hO hxO] at he
    refine (moduleGerm_rightMul_congr hW' hO hx' hxO he).trans ?_
    change moduleGerm T'.carrier O x hxO
      (T'.rightMul (resElts R a hO l * (show R.obj.obj (op O) from b))
        (T'.res (homOfLE hO) e')) = 0
    rw [T'.rightMul_mul, show resElts R a hO l = R.obj.map (homOfLE hO).op (a l) from rfl,
      ← T'.res_rightMul hO, hkill, map_zero, map_zero, map_zero]
  · intro W' hW' hx' r' he
    refine (moduleGerm_rightMul_congr hW' hW' hx' hx'
      (he.trans (map_zero (SheafOfModules.stalkGerm M W' x hx')).symm)).trans ?_
    exact (congrArg (moduleGerm T'.carrier W' x hx') (LinearMap.congr_fun
      (map_zero (T'.act (U := W') (V := W') fun _ hy => hy)) _)).trans (map_zero _)
  · intro α β hα hβ W' hW' hx' r' he
    obtain ⟨O₁, hO₁, hx₁, p, rfl⟩ := exists_germ_le R (hW hx) M α
    obtain ⟨O₂, hO₂, hx₂, q, rfl⟩ := exists_germ_le R (hW hx) M β
    have hxO : x ∈ O₁ ⊓ O₂ := ⟨hx₁, hx₂⟩
    have ea : SheafOfModules.stalkGerm M (O₁ ⊓ O₂) x hxO (resRing R inf_le_left p) =
        SheafOfModules.stalkGerm M O₁ x hx₁ p :=
      TopCat.Presheaf.germ_res_apply M.val.presheaf (homOfLE inf_le_left) x hxO p
    have eb : SheafOfModules.stalkGerm M (O₁ ⊓ O₂) x hxO (resRing R inf_le_right q) =
        SheafOfModules.stalkGerm M O₂ x hx₂ q :=
      TopCat.Presheaf.germ_res_apply M.val.presheaf (homOfLE inf_le_right) x hxO q
    have e₃ := he.trans ((congrArg₂ (· + ·) ea eb).symm.trans
      (map_add (SheafOfModules.stalkGerm M (O₁ ⊓ O₂) x hxO) _ _).symm)
    refine (moduleGerm_rightMul_congr hW' (inf_le_left.trans hO₁) hx' hxO e₃).trans ?_
    have ha := hα _ (inf_le_left.trans hO₁) hxO _ ea
    have hb := hβ _ (inf_le_left.trans hO₁) hxO _ eb
    refine (congrArg (moduleGerm T'.carrier (O₁ ⊓ O₂) x hxO) (LinearMap.congr_fun
      (map_add (T'.act (U := O₁ ⊓ O₂) (V := O₁ ⊓ O₂) fun _ hy => hy)
        (MulOpposite.op _) (MulOpposite.op _)) _)).trans ?_
    exact (map_add _ _ _).trans ((congrArg₂ (· + ·) ha hb).trans (add_zero 0))

end Annihilator

end ClassicalLanglands.SixOperations.SheafRightQuotient

end
