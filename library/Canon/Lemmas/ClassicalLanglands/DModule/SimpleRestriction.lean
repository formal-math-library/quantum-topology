/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.Holonomic
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Qcqs
import Canon.Lemmas.ClassicalLanglands.DModule.ExtendRange

/-!
# Restrictions of simple D-modules

Let `W` be an open subset meeting every affine open in a quasi-compact set. A non-zero
monomorphism over `W` from a quasi-coherent D-module to a simple one is an epimorphism: its
extended range is quasi-coherent.

## Main results

* `ClassicalLanglands.isQuasicoherentDModule_extendRange`
* `ClassicalLanglands.epi_of_mono_over_of_isSimple`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite TopologicalSpace

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  {K M : SheafOfModules.{u} (differentialOperatorSheaf X)} {W : X.left.Opens}
  (hW : ∀ U : X.left.Opens, IsAffineOpen U → IsCompact ((U ⊓ W : X.left.Opens) : Set X.left))
  (s : K.over W ⟶ M.over W) [Mono s]

omit [Mono s] in
/-- A map over `W` is linear over functions. -/
theorem overApp_forgetAction_smul {V : X.left.Opens} (hV : V ≤ W) (a : Γ(X.left, V))
    (x : Γ((forgetAction X).obj K, V)) :
    SheafOfModules.overApp s hV (a • x) =
      a • (show Γ((forgetAction X).obj M, V) from SheafOfModules.overApp s hV x) :=
  SheafOfModules.overApp_smul s hV (mulOn X V a) x

omit [Mono s] in
include hW in
/-- If a section over `D(g)` restricts to `W` into the range of the map, then a lift of one of its
multiples, times a power of `g`, does so on all of the affine open. -/
theorem exists_overApp_eq_pow_smul (hK : isQuasicoherentDModule X K)
    (hM : isQuasicoherentDModule X M) {U : X.left.Opens} (hU : IsAffineOpen U) (g : Γ(X.left, U))
    (m : Γ((forgetAction X).obj M, X.left.basicOpen g)) (a : ℕ)
    (x : Γ((forgetAction X).obj K, X.left.basicOpen g ⊓ W))
    (hx : SheafOfModules.overApp s inf_le_right x =
      Scheme.Modules.res _ (inf_le_left : X.left.basicOpen g ⊓ W ≤ X.left.basicOpen g) m)
    (t : Γ((forgetAction X).obj M, U))
    (ht : Scheme.Modules.res _ (X.left.basicOpen_le g) t =
      X.left.presheaf.map (homOfLE (X.left.basicOpen_le g)).op g ^ a • m) :
    ∃ (n : ℕ) (z : Γ((forgetAction X).obj K, U ⊓ W)), SheafOfModules.overApp s inf_le_right z =
      Scheme.Modules.res _ (inf_le_left : U ⊓ W ≤ U) (g ^ n • t) := by
  have : ((forgetAction X).obj K).IsQuasicoherent := hK
  have : ((forgetAction X).obj M).IsQuasicoherent := hM
  let M' := (forgetAction X).obj M
  let K' := (forgetAction X).obj K
  let g' := X.left.presheaf.map (homOfLE (inf_le_left : U ⊓ W ≤ U)).op g
  have hD : X.left.basicOpen g' ≤ X.left.basicOpen g :=
    (Scheme.Modules.basicOpen_restrict _ g).le.trans inf_le_right
  have hDW : X.left.basicOpen g' ≤ X.left.basicOpen g ⊓ W :=
    le_inf hD ((X.left.basicOpen_le g').trans inf_le_right)
  have hQ : IsQuasiSeparated ((U ⊓ W : X.left.Opens) : Set X.left) :=
    hU.isQuasiSeparated.of_subset inf_le_left
  obtain ⟨b, z, hz⟩ := (Scheme.Modules.isLocalizingOn_of_isCompact (M := K') (hW U hU)
    hQ).exists_lift g' (K'.res hDW x)
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = X.left.presheaf.map (homOfLE (X.left.basicOpen_le g')).op g' := ⟨_, rfl⟩
  let sz : Γ(M', U ⊓ W) := SheafOfModules.overApp s inf_le_right z
  have h1 : M'.res (X.left.basicOpen_le g') sz = γ ^ b • M'.res hD m := by
    refine (SheafOfModules.overApp_map s (inf_le_right : U ⊓ W ≤ W)
      ((X.left.basicOpen_le g').trans inf_le_right) (X.left.basicOpen_le g') z).trans ?_
    refine (congrArg (SheafOfModules.overApp s _) hz).trans ?_
    rw [← hγ]
    refine (overApp_forgetAction_smul s _ _ _).trans (congrArg (fun w => γ ^ b • w) ?_)
    refine (SheafOfModules.overApp_map s (inf_le_right : X.left.basicOpen g ⊓ W ≤ W)
      ((X.left.basicOpen_le g').trans inf_le_right) hDW x).symm.trans ?_
    rw [hx]
    change M'.res hDW (M'.res inf_le_left m) = M'.res hD m
    exact Scheme.Modules.res_res _ _ _
  have h2 : M'.res (X.left.basicOpen_le g') (M'.res inf_le_left t) = γ ^ a • M'.res hD m := by
    rw [Scheme.Modules.res_res, ← Scheme.Modules.res_res (X.left.basicOpen_le g) hD, ht,
      Scheme.Modules.res_smul, map_pow, hγ]
    simp only [g', ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  obtain ⟨c, hc⟩ := Scheme.Modules.exists_pow_smul_eq_zero_of_isCompact (M := M') (hW U hU) g'
    (g' ^ b • M'.res inf_le_left t - g' ^ a • sz) (by
      change M'.presheaf.map _ _ = 0
      rw [map_sub, sub_eq_zero]
      change M'.res _ (_ • _) = M'.res _ (_ • _)
      rw [Scheme.Modules.res_smul, Scheme.Modules.res_smul, h1, h2, map_pow, map_pow, ← hγ,
        smul_comm])
  refine ⟨c + b, g' ^ (c + a) • z, ?_⟩
  refine (overApp_forgetAction_smul s _ _ _).trans ?_
  change (g' ^ (c + a) • sz : Γ(M', U ⊓ W)) = M'.res inf_le_left (g ^ (c + b) • t)
  rw [Scheme.Modules.res_smul, map_pow, pow_add, pow_add, mul_smul, mul_smul]
  rw [smul_sub, sub_eq_zero] at hc
  exact hc.symm

include hW in
/-- The extended range of a map between quasi-coherent modules is quasi-coherent. -/
theorem isQuasicoherentDModule_extendRange (hK : isQuasicoherentDModule X K)
    (hM : isQuasicoherentDModule X M) :
    isQuasicoherentDModule X (SheafOfModules.extendRange s) := by
  have : ((forgetAction X).obj M).IsQuasicoherent := hM
  let N := (forgetAction X).obj (SheafOfModules.extendRange s)
  let M' := (forgetAction X).obj M
  refine (Scheme.Modules.isQuasicoherent_iff_forall_isLocalizingOn N).2 fun U hU => ?_
  have hlocM := Scheme.Modules.isLocalizingOn_of_isAffineOpen (M := M') hU
  refine ⟨fun g y => ?_, fun g t ht => ?_⟩
  · obtain ⟨x, hx⟩ := y.2
    obtain ⟨a, t, ht⟩ := hlocM.exists_lift g y.1
    obtain ⟨n, z, hz⟩ := exists_overApp_eq_pow_smul hW s hK hM hU g y.1 a x hx t ht
    refine ⟨n + a, ⟨(g ^ n • t : Γ(M', U)), z, hz⟩, Subtype.ext ?_⟩
    refine (Scheme.Modules.res_smul (M := M') (X.left.basicOpen_le g) _ t).trans ?_
    rw [map_pow, ht]
    obtain ⟨m, hm⟩ : ∃ m : Γ(M', X.left.basicOpen g), m = y.1 := ⟨_, rfl⟩
    set γ := X.left.presheaf.map (homOfLE (X.left.basicOpen_le g)).op g
    refine (congrArg (fun w : Γ(M', X.left.basicOpen g) => γ ^ n • γ ^ a • w) hm.symm).trans ?_
    rw [smul_smul, ← pow_add]
    exact congrArg (fun w : Γ(M', X.left.basicOpen g) => γ ^ (n + a) • w) hm
  · obtain ⟨n, hn⟩ := hlocM.exists_torsion g t.1 (congrArg Subtype.val ht)
    exact ⟨n, Subtype.ext hn⟩

omit [Mono s] in
include hW in
/-- A non-zero monomorphism over `W` from a quasi-coherent module to a simple one is an
epimorphism. -/
theorem epi_of_mono_over_of_isSimple [Mono s] (hK : isQuasicoherentDModule X K)
    (hM : IsSimpleDModule M) (hs : s ≠ 0) : Epi s := by
  obtain ⟨hqc, hsimple⟩ := hM
  let N : DModule X := ⟨_, isQuasicoherentDModule_extendRange hW s hK hqc⟩
  let ι : N ⟶ (⟨M, hqc⟩ : DModule X) := ObjectProperty.homMk (SheafOfModules.extendRangeι s)
  have : Mono ι := (ObjectProperty.ι _).mono_of_mono_map
    (inferInstanceAs (Mono (SheafOfModules.extendRangeι s)))
  by_cases h0 : ι = 0
  · exact absurd (SheafOfModules.eq_zero_of_extendRangeι_eq_zero s
      congr(($h0).hom)) hs
  · have : IsIso ι := isIso_of_mono_of_nonzero h0
    refine SheafOfModules.epi_of_surjective_extendRangeι s fun V m => ?_
    exact ⟨(inv ι).hom.val.app (op V) m, congr(($(IsIso.inv_hom_id ι)).hom.val.app (op V) m)⟩

end ClassicalLanglands
