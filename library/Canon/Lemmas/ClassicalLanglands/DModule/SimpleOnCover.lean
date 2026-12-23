/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.SimpleSections

/-!
# D-modules simple on a cover of an open subset

Let a quasi-coherent D-module `B` have simple or zero sections on each member of an affine cover
of an open `W`, any two members where it is non-zero having in common an affine where it is still
non-zero. Then a non-zero monomorphism over `W` into `B` is an epimorphism: `B` is simple on `W`.

## Main results

* `ClassicalLanglands.epi_of_forall_surjective_overApp`
* `ClassicalLanglands.epi_of_forall_isSimpleModule`
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite TopologicalSpace

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {K B : SheafOfModules.{u} (differentialOperatorSheaf X)} {W : X.left.Opens}

/-- A quasi-coherent module without sections on an affine open has none on smaller opens. -/
theorem subsingleton_sectionsModule_of_le (hK : isQuasicoherentDModule X K) {U V : X.left.Opens}
    (hU : IsAffineOpen U) (hVU : V ≤ U) [Subsingleton (sectionsModule X K U)] :
    Subsingleton (sectionsModule X K V) := by
  refine subsingleton_of_forall_eq 0 fun m => ?_
  refine (SheafOfModules.abSheaf K).eq_of_locally_eq'
    (fun g : {g : Γ(X.left, U) // X.left.basicOpen g ≤ V} => X.left.basicOpen g.1) V
    (fun g => homOfLE g.2) (fun x hx => ?_) m 0 fun g => ?_
  · obtain ⟨g, hg, hxg⟩ := hU.exists_basicOpen_le (V := V) ⟨x, hx⟩ (hVU hx)
    exact Opens.mem_iSup.2 ⟨⟨g, hg⟩, hxg⟩
  · change restrictModule X K g.2 m = restrictModule X K g.2 0
    obtain ⟨j, t, ht⟩ := exists_restrictModule_eq_pow_smul hK hU g.1 (restrictModule X K g.2 m)
    obtain ⟨v, hv⟩ := exists_mul_pow_restrictSections_eq_one hU g.1 j
    rw [Subsingleton.elim t 0, map_zero] at ht
    have := congrArg (mulOn X (X.left.basicOpen g.1) v • ·) ht.symm
    rw [map_zero]
    simpa only [mulOn_smul_smul, hv, map_one, one_smul, smul_zero] using this

variable (s : K.over W ⟶ B.over W) [Mono s]

/-- A monomorphism over `W` surjective on the sections of a cover of `W` by affine opens is
surjective on all sections inside `W`. -/
theorem surjective_overApp_of_cover (hB : isQuasicoherentDModule X B) {ι : Type*}
    (U : ι → X.left.Opens) (hU : ∀ i, IsAffineOpen (U i)) (hUW : ∀ i, U i ≤ W)
    {V : X.left.Opens} (hV : V ≤ W) (hcov : V ≤ ⨆ i, U i)
    (h : ∀ i, Function.Surjective (SheafOfModules.overApp s (hUW i))) :
    Function.Surjective (SheafOfModules.overApp s hV) := by
  intro m
  have hloc (x : V) : ∃ (D : X.left.Opens) (hD : D ≤ V), x.1 ∈ D ∧
      ∃ y, SheafOfModules.overApp s (hD.trans hV) y = restrictModule X B hD m := by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcov x.2)
    obtain ⟨g, hg, hxg⟩ := (hU i).exists_basicOpen_le (V := V) x hi
    obtain ⟨j, t, ht⟩ := exists_restrictModule_eq_pow_smul hB (hU i) g (restrictModule X B hg m)
    obtain ⟨v, hv⟩ := exists_mul_pow_restrictSections_eq_one (hU i) g j
    obtain ⟨z, rfl⟩ := h i t
    refine ⟨_, hg, hxg, mulOn X _ v • restrictModule X K (X.left.basicOpen_le g) z, ?_⟩
    refine (SheafOfModules.overApp_smul s _ _ _).trans ?_
    have e : SheafOfModules.overApp s (hg.trans hV) (restrictModule X K (X.left.basicOpen_le g) z)
        = restrictModule X B (X.left.basicOpen_le g) (SheafOfModules.overApp s (hUW i) z) :=
      (SheafOfModules.overApp_map s (hUW i) _ (X.left.basicOpen_le g) z).symm
    rw [e, ht]
    refine (mulOn_smul_smul _ _ _ _).trans ?_
    rw [hv, map_one, one_smul]
  choose D hD hxD y hy using hloc
  obtain ⟨z, hz, -⟩ := (SheafOfModules.abSheaf K).existsUnique_gluing' D V
    (fun x => homOfLE (hD x)) (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxD ⟨x, hx⟩⟩) y
    (fun x x' => by
      refine SheafOfModules.overApp_injective s (inf_le_left.trans ((hD x).trans hV)) ?_
      refine (SheafOfModules.overApp_map s ((hD x).trans hV) _ inf_le_left (y x)).symm.trans ?_
      refine Eq.trans ?_ (SheafOfModules.overApp_map s ((hD x').trans hV) _ inf_le_right (y x'))
      change restrictModule X B _ _ = restrictModule X B _ _
      rw [hy, hy, restrictModule_restrictModule, restrictModule_restrictModule])
  refine ⟨z, (SheafOfModules.abSheaf B).eq_of_locally_eq' D V (fun x => homOfLE (hD x))
    (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxD ⟨x, hx⟩⟩) _ m fun x => ?_⟩
  refine (SheafOfModules.overApp_map s hV ((hD x).trans hV) (hD x) z).trans ?_
  exact (congrArg (SheafOfModules.overApp s _) (hz x)).trans (hy x)

/-- A monomorphism over `W` surjective on the sections of a cover of `W` by affine opens is an
epimorphism. -/
theorem epi_of_forall_surjective_overApp (hB : isQuasicoherentDModule X B) {ι : Type*}
    (U : ι → X.left.Opens) (hU : ∀ i, IsAffineOpen (U i)) (hUW : ∀ i, U i ≤ W)
    (hcov : W ≤ ⨆ i, U i) (h : ∀ i, Function.Surjective (SheafOfModules.overApp s (hUW i))) :
    Epi s := by
  refine SheafOfModules.epi_of_surjective_extendRangeι s fun V m => ?_
  obtain ⟨x, hx⟩ := surjective_overApp_of_cover s hB U hU hUW inf_le_right
    (inf_le_right.trans hcov) h (restrictModule X B (inf_le_left : V ⊓ W ≤ V) m)
  exact ⟨⟨m, x, hx⟩, rfl⟩

/-- **A module simple on a cover is simple on the union**: a non-zero monomorphism over `W` is
an epimorphism. -/
theorem epi_of_forall_isSimpleModule (hK : isQuasicoherentDModule X K)
    (hB : isQuasicoherentDModule X B) {ι : Type*} (U : ι → X.left.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hUW : ∀ i, U i ≤ W) (hcov : W ≤ ⨆ i, U i)
    (hsimple : ∀ i, Nontrivial (sectionsModule X B (U i)) →
      IsSimpleModule (differentialOperatorsOn X (U i)) (sectionsModule X B (U i)))
    (hmeet : ∀ i j, Nontrivial (sectionsModule X B (U i)) →
      Nontrivial (sectionsModule X B (U j)) →
      ∃ V ≤ U i ⊓ U j, Nontrivial (sectionsModule X B V))
    (hs : s ≠ 0) : Epi s := by
  let φ (i : ι) : sectionsModule X K (U i) →ₗ[differentialOperatorsOn X (U i)]
      sectionsModule X B (U i) :=
    { toFun := SheafOfModules.overApp s (hUW i)
      map_add' := SheafOfModules.overApp_add s (hUW i)
      map_smul' := SheafOfModules.overApp_smul s (hUW i) }
  have hφ (i : ι) : Function.Injective (φ i) := SheafOfModules.overApp_injective s (hUW i)
  -- on each member the map is onto, or the source vanishes
  have hor (i : ι) (hi : Nontrivial (sectionsModule X K (U i))) : Function.Surjective (φ i) := by
    have := hsimple i (hφ i).nontrivial
    exact (LinearMap.surjective_or_eq_zero (R := differentialOperatorsOn X (U i))
      (φ i)).resolve_right fun h0 => by
      obtain ⟨a, b, hab⟩ := hi
      exact hab (hφ i (by rw [h0, LinearMap.zero_apply, LinearMap.zero_apply]))
  obtain ⟨i₀, hi₀⟩ : ∃ i, Nontrivial (sectionsModule X K (U i)) := by
    by_contra! hall
    have : ∀ i, Subsingleton (sectionsModule X K (U i)) := hall
    refine hs ?_
    ext ⟨T⟩ m
    have hm : m = (0 : sectionsModule X K T.left) := by
      refine (SheafOfModules.abSheaf K).eq_of_locally_eq' (fun i => T.left ⊓ U i) T.left
        (fun i => homOfLE inf_le_left) (fun x hx => ?_) m 0 fun i => ?_
      · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcov (leOfHom T.hom hx))
        exact Opens.mem_iSup.2 ⟨i, hx, hi⟩
      · exact (subsingleton_sectionsModule_of_le hK (hU i) inf_le_right).elim _ _
    rw [hm]
    exact (map_zero (s.val.app (op T)).hom).trans (map_zero ((0 : K.over W ⟶ B.over W).val.app
      (op T)).hom).symm
  refine epi_of_forall_surjective_overApp s hB U hU hUW hcov fun j => ?_
  rcases subsingleton_or_nontrivial (sectionsModule X K (U j)) with hj | hj
  · rcases subsingleton_or_nontrivial (sectionsModule X B (U j)) with hBj | hBj
    · exact fun m => ⟨0, Subsingleton.elim _ _⟩
    · exfalso
      obtain ⟨V, hV, hBV⟩ := hmeet i₀ j (hφ i₀).nontrivial hBj
      have := subsingleton_sectionsModule_of_le hK (hU j) (hV.trans inf_le_right)
      have hsurj := surjective_overApp_of_cover s hB (fun _ : Unit => U i₀) (fun _ => hU i₀)
        (fun _ => hUW i₀) (V := V) ((hV.trans inf_le_right).trans (hUW j))
        (le_iSup_of_le () (hV.trans inf_le_left)) fun _ => hor i₀ hi₀
      exact not_subsingleton _ hsurj.subsingleton
  · exact hor j hj

end ClassicalLanglands
