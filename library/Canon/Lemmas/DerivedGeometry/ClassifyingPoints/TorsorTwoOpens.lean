import Canon.Lemmas.AffineGroup.Torsor.Pushout
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Flat.Basic

/-!
# Maps of torsors glue along two principal opens

A map of torsors over a localisation of the base at an element makes the functions on the target
the localisation of those on the source.  So maps into the restrictions of a torsor to the
principal opens of two comaximal elements that agree on their intersection come from exactly one
map into the torsor.

## Main results

* `HopfAlgebra.AffineTorsor.Hom.existsUnique_glue`
-/

noncomputable section

universe u

open TensorProduct RightComodule

namespace HopfAlgebra.AffineTorsor.Hom

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]

section Away

variable (f : B) {C : Type u} [CommRing C] [Algebra k C] [Algebra B C] [IsScalarTower k B C]
  [IsLocalization.Away f C] {T : AffineTorsor k H B} {T' : AffineTorsor k H C}
  (e : Hom (IsScalarTower.toAlgHom k B C) T T')

include e in
/-- The functions on the target are fractions with powers of the element below, and two functions
on the source with the same image agree up to such a power. -/
theorem exists_fraction_and_of_eq :
    (∀ z : T'.A, ∃ (n : ℕ) (a : T.A),
        z * e.toAlgHom (algebraMap B T.A f) ^ n = e.toAlgHom a) ∧
      ∀ a a' : T.A, e.toAlgHom a = e.toAlgHom a' →
        ∃ n : ℕ, algebraMap B T.A f ^ n * a = algebraMap B T.A f ^ n * a' := by
  let F := algebraMap B T.A f
  let S := Localization.Away F
  have hF : IsUnit (e.toAlgHom F) := by
    rw [e.map_algebraMap]
    exact (IsLocalization.Away.algebraMap_isUnit f).map (algebraMap C T'.A)
  let _ : Algebra T.A T'.A := e.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower k T.A T'.A := .of_algebraMap_eq fun x ↦ (e.toAlgHom.commutes x).symm
  let L : S →ₐ[k] T'.A := (IsLocalization.Away.liftAlgHom (A := T.A) (S := S) F
    (f := Algebra.ofId T.A T'.A) hF).restrictScalars k
  have hL : ∀ a, L (algebraMap T.A S a) = e.toAlgHom a := fun a ↦
    IsLocalization.Away.lift_eq F hF a
  have hBS : ∀ b, algebraMap B S b = algebraMap T.A S (algebraMap B T.A b) := fun b ↦
    IsScalarTower.algebraMap_apply B T.A S b
  let v : C →ₐ[k] S := (IsLocalization.Away.liftAlgHom (A := B) (S := C) f
    (f := Algebra.ofId B S) ((hBS f).symm ▸ IsLocalization.Away.algebraMap_isUnit F)).restrictScalars k
  obtain ⟨M, ⟨hM, hMv⟩, -⟩ := e.existsUnique_algHom (IsScalarTower.toAlgHom k T.A S) v fun b ↦
    ((IsLocalization.Away.lift_eq f
      ((hBS f).symm ▸ IsLocalization.Away.algebraMap_isUnit F) b).trans (hBS b)).symm
  have hML : M.comp L = AlgHom.id k S := IsLocalization.algHom_ext (Submonoid.powers F)
    (AlgHom.ext fun a ↦ (congrArg M (hL a)).trans (DFunLike.congr_fun hM a))
  have hLM : L.comp M = AlgHom.id k T'.A := by
    refine e.algHom_ext (fun a ↦ (congrArg L (DFunLike.congr_fun hM a)).trans (hL a)) fun c ↦ ?_
    refine (congrArg L (DFunLike.congr_fun hMv c)).trans ?_
    let _ : Algebra B T'.A := ((algebraMap C T'.A).comp (algebraMap B C)).toAlgebra
    have key : L.toRingHom.comp v.toRingHom = algebraMap C T'.A := by
      refine IsLocalization.ringHom_ext (Submonoid.powers f) (RingHom.ext fun b ↦ ?_)
      show L (v (algebraMap B C b)) = algebraMap C T'.A (algebraMap B C b)
      rw [show v (algebraMap B C b) = algebraMap T.A S (algebraMap B T.A b) from
        (IsLocalization.Away.lift_eq f
          ((hBS f).symm ▸ IsLocalization.Away.algebraMap_isUnit F) b).trans (hBS b), hL,
        e.map_algebraMap]
      rfl
    exact RingHom.congr_fun key c
  refine ⟨fun z ↦ ?_, fun a a' h ↦ ?_⟩
  · obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (S := S) F (M z)
    refine ⟨n, a, ?_⟩
    rw [← hL a, ← ha, map_mul, map_pow, hL]
    exact congrArg (· * _) (DFunLike.congr_fun hLM z).symm
  · have h' := congrArg M h
    rw [← AlgHom.comp_apply M, ← AlgHom.comp_apply M, hM] at h'
    exact IsLocalization.Away.exists_of_eq F h'

end Away

section Glue

variable {f g : B} (hfg : f + g = 1) {Cf Cg Cfg : Type u} [CommRing Cf] [Algebra k Cf]
  [Algebra B Cf] [IsScalarTower k B Cf] [IsLocalization.Away f Cf] [CommRing Cg] [Algebra k Cg]
  [Algebra B Cg] [IsScalarTower k B Cg] [IsLocalization.Away g Cg] [CommRing Cfg] [Algebra k Cfg]
  [Algebra B Cfg] [IsScalarTower k B Cfg] [IsLocalization.Away (f * g) Cfg]
  {T' : AffineTorsor k H B} {Tf : AffineTorsor k H Cf} {Tg : AffineTorsor k H Cg}
  (i : Hom (IsScalarTower.toAlgHom k B Cf) T' Tf) (j : Hom (IsScalarTower.toAlgHom k B Cg) T' Tg)

include hfg i j in
/-- A function on a torsor is determined by its restrictions to the two opens. -/
theorem injective_restrictions :
    Function.Injective fun a : T'.A ↦ (i.toAlgHom a, j.toAlgHom a) := by
  intro a a' h
  obtain ⟨n, hn⟩ := (i.exists_fraction_and_of_eq f).2 a a' (congrArg Prod.fst h)
  obtain ⟨m, hm⟩ := (j.exists_fraction_and_of_eq g).2 a a' (congrArg Prod.snd h)
  have hc : IsCoprime (algebraMap B T'.A f) (algebraMap B T'.A g) :=
    ⟨1, 1, by rw [one_mul, one_mul, ← map_add, hfg, map_one]⟩
  obtain ⟨x, y, hxy⟩ := hc.pow (m := n) (n := m)
  linear_combination x * hn + y * hm - a * hxy + a' * hxy

variable {rf : Cf →ₐ[k] Cfg} {rg : Cg →ₐ[k] Cfg} {Tfg : AffineTorsor k H Cfg}
  (l : Hom (IsScalarTower.toAlgHom k B Cfg) T' Tfg)
  (p : Hom rf Tf Tfg) (q : Hom rg Tg Tfg)
  (hp : p.toAlgHom.comp i.toAlgHom = l.toAlgHom) (hq : q.toAlgHom.comp j.toAlgHom = l.toAlgHom)

include hfg hp hq in
/-- Functions on the two opens that agree on their intersection come from one on the torsor. -/
theorem exists_of_restrictions_eq {y : Tf.A} {z : Tg.A} (h : p.toAlgHom y = q.toAlgHom z) :
    ∃ a : T'.A, i.toAlgHom a = y ∧ j.toAlgHom a = z := by
  let F := algebraMap B T'.A f
  let G := algebraMap B T'.A g
  obtain ⟨n, a, ha⟩ := (i.exists_fraction_and_of_eq f).1 y
  obtain ⟨m, b, hb⟩ := (j.exists_fraction_and_of_eq g).1 z
  have ha' : p.toAlgHom y * l.toAlgHom F ^ n = l.toAlgHom a := by
    rw [← hp, AlgHom.comp_apply, AlgHom.comp_apply, ← ha, map_mul, map_pow]
  have hb' : q.toAlgHom z * l.toAlgHom G ^ m = l.toAlgHom b := by
    rw [← hq, AlgHom.comp_apply, AlgHom.comp_apply, ← hb, map_mul, map_pow]
  obtain ⟨N, hN⟩ := (l.exists_fraction_and_of_eq (f * g)).2 (a * G ^ m) (b * F ^ n) (by
    rw [map_mul, map_mul, map_pow, map_pow, ← ha', ← hb', h]
    ring)
  rw [map_mul] at hN
  have hc : IsCoprime F G := ⟨1, 1, by
    rw [one_mul, one_mul, ← map_add, hfg, map_one]⟩
  obtain ⟨u, v, huv⟩ := hc.pow (m := n + N) (n := m + N)
  let c := u * (a * F ^ N) + v * (b * G ^ N)
  have hF : F ^ (n + N) * c = a * F ^ N := by
    linear_combination (a * F ^ N) * huv - v * hN
  have hG : G ^ (m + N) * c = b * G ^ N := by
    linear_combination (b * G ^ N) * huv + u * hN
  have hi : IsUnit (i.toAlgHom F) := by
    rw [i.map_algebraMap]
    exact (IsLocalization.Away.algebraMap_isUnit f).map (algebraMap Cf Tf.A)
  have hj : IsUnit (j.toAlgHom G) := by
    rw [j.map_algebraMap]
    exact (IsLocalization.Away.algebraMap_isUnit g).map (algebraMap Cg Tg.A)
  refine ⟨c, (hi.pow (n + N)).mul_left_cancel ?_, (hj.pow (m + N)).mul_left_cancel ?_⟩
  · rw [← map_pow, ← map_mul, hF, map_mul, ← ha, map_pow, map_pow]
    ring
  · rw [← map_pow, ← map_mul, hG, map_mul, ← hb, map_pow, map_pow]
    ring

include hfg hp hq in
/-- **Maps of torsors glue along two principal opens.** -/
theorem existsUnique_glue {T : AffineTorsor k H B} (φ : Hom (IsScalarTower.toAlgHom k B Cf) T Tf)
    (ψ : Hom (IsScalarTower.toAlgHom k B Cg) T Tg)
    (h : p.toAlgHom.comp φ.toAlgHom = q.toAlgHom.comp ψ.toAlgHom) :
    ∃! m : Hom (AlgHom.id k B) T T',
      i.toAlgHom.comp m.toAlgHom = φ.toAlgHom ∧ j.toAlgHom.comp m.toAlgHom = ψ.toAlgHom := by
  have hinj := injective_restrictions hfg i j
  choose c hci hcj using fun x : T.A ↦
    exists_of_restrictions_eq hfg i j l p q hp hq (DFunLike.congr_fun h x)
  have ext : ∀ {a a' : T'.A}, i.toAlgHom a = i.toAlgHom a' → j.toAlgHom a = j.toAlgHom a' →
      a = a' := fun h₁ h₂ ↦ hinj (Prod.ext h₁ h₂)
  let m₀ : T.A →ₐ[k] T'.A :=
    { toFun := c
      map_one' := ext (by rw [hci, map_one, map_one]) (by rw [hcj, map_one, map_one])
      map_mul' := fun x y ↦ ext (by rw [hci, map_mul, map_mul, hci, hci])
        (by rw [hcj, map_mul, map_mul, hcj, hcj])
      map_zero' := ext (by rw [hci, map_zero, map_zero]) (by rw [hcj, map_zero, map_zero])
      map_add' := fun x y ↦ ext (by rw [hci, map_add, map_add, hci, hci])
        (by rw [hcj, map_add, map_add, hcj, hcj])
      commutes' := fun r ↦
        ext ((hci _).trans ((φ.toAlgHom.commutes r).trans (i.toAlgHom.commutes r).symm))
          ((hcj _).trans ((ψ.toAlgHom.commutes r).trans (j.toAlgHom.commutes r).symm)) }
  have hi : i.toAlgHom.comp m₀ = φ.toAlgHom := AlgHom.ext hci
  have hj : j.toAlgHom.comp m₀ = ψ.toAlgHom := AlgHom.ext hcj
  have hH : Function.Injective
      ((i.toAlgHom.toLinearMap.prod j.toAlgHom.toLinearMap).rTensor H) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ hinj
  have hpair : ∀ {a a' : T'.A ⊗[k] H},
      i.toAlgHom.toLinearMap.rTensor H a = i.toAlgHom.toLinearMap.rTensor H a' →
      j.toAlgHom.toLinearMap.rTensor H a = j.toAlgHom.toLinearMap.rTensor H a' → a = a' := by
    intro a a' h₁ h₂
    refine hH ((TensorProduct.prodLeft k k Tf.A Tg.A H).injective (Prod.ext ?_ ?_))
    · have e : ∀ x, (TensorProduct.prodLeft k k Tf.A Tg.A H
          ((i.toAlgHom.toLinearMap.prod j.toAlgHom.toLinearMap).rTensor H x)).1 =
            i.toAlgHom.toLinearMap.rTensor H x := fun x ↦ by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, Prod.fst_add, hx, hy]
        | tmul x y => simp
      rw [e, e, h₁]
    · have e : ∀ x, (TensorProduct.prodLeft k k Tf.A Tg.A H
          ((i.toAlgHom.toLinearMap.prod j.toAlgHom.toLinearMap).rTensor H x)).2 =
            j.toAlgHom.toLinearMap.rTensor H x := fun x ↦ by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, Prod.snd_add, hx, hy]
        | tmul x y => simp
      rw [e, e, h₂]
  have hm : T.coaction.IsEquivariant T'.coaction m₀.toLinearMap := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply]
    refine hpair ?_ ?_
    · rw [← LinearMap.rTensor_comp_apply, ← AlgHom.comp_toLinearMap, hi, φ.isEquivariant.apply,
        i.isEquivariant.apply]
      exact congrArg Tf.coaction.coact (hci x).symm
    · rw [← LinearMap.rTensor_comp_apply, ← AlgHom.comp_toLinearMap, hj, ψ.isEquivariant.apply,
        j.isEquivariant.apply]
      exact congrArg Tg.coaction.coact (hcj x).symm
  refine ⟨⟨m₀, hm, fun b ↦ ext ?_ ?_⟩, ⟨hi, hj⟩, fun m' hm' ↦ Hom.ext (AlgHom.ext fun x ↦ ext ?_ ?_)⟩
  · exact (hci _).trans ((φ.map_algebraMap b).trans (i.map_algebraMap b).symm)
  · exact (hcj _).trans ((ψ.map_algebraMap b).trans (j.map_algebraMap b).symm)
  · exact (DFunLike.congr_fun hm'.1 x).trans (hci x).symm
  · exact (DFunLike.congr_fun hm'.2 x).trans (hcj x).symm

end Glue

end HopfAlgebra.AffineTorsor.Hom

end
