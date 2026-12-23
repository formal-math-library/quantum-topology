/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.PushforwardModule
import Canon.Lemmas.ClassicalLanglands.DModule.TransferCharts
import Canon.Lemmas.ClassicalLanglands.InvariantAlong.Translation
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.DerivedUnit
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.SupportedEssImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.SupportedModules
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.TransferPresentation

/-!
# Kashiwara's equivalence for sheaves of modules

Along a closed immersion `g : X ⟶ Y` of smooth schemes the pushforward of D-modules is fully
faithful, reflects vanishing on opens, and reaches every quasi-coherent D-module on `Y` that
vanishes off the image of `g`.

## Main results

* `ClassicalLanglands.bijective_map_pushforwardDModule`
* `ClassicalLanglands.isZeroOn_pushforwardDModule_iff`
* `ClassicalLanglands.exists_iso_pushforwardDModule_of_isZeroOn`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing
attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing SubmonoidClass.instPow
  OneMemClass.one ZeroMemClass.zero AddSubgroupClass.sub

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (g : X ⟶ Y) [IsClosedImmersion g.left]

/-- **The pushforward along a closed immersion is fully faithful.** -/
theorem bijective_map_pushforwardDModule
    (A B : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Function.Bijective ((pushforwardDModule g).map : (A ⟶ B) → _) := by
  let T := transferBimoduleLeft g
  have : IsIso T.sheafTensorAdjunction.unit :=
    (isKashiwaraNear_transferBimoduleLeft g).isIso_unit
  let adj := inverseImageModulesAdjunction g.left.base (differentialOperatorSheaf Y)
  have : IsIso adj.counit := by
    suffices ∀ N, IsIso (adj.counit.app N) from NatIso.isIso_of_isIso_app _
    exact fun N => isIso_inverseImageModulesAdjunction_counit N g.left.isClosedEmbedding.isInducing
  exact (T.sheafTensorAdjunction.fullyFaithfulLOfIsIsoUnit.comp
    adj.fullyFaithfulROfIsIsoCounit).map_bijective A B

/-- **The pushforward along a closed immersion reflects and keeps vanishing on opens.** -/
theorem isZeroOn_pushforwardDModule_iff (N : SheafOfModules.{u} (differentialOperatorSheaf X))
    {W : Y.left.Opens} :
    IsZeroOn ((pushforwardDModule g).obj N) W ↔ IsZeroOn N (g.left ⁻¹ᵁ W) := by
  let B := (pushforwardModules g).obj ((transferBimoduleLeft g).sheafTensorOnSheaves.obj N)
  have hclosed := top_le_coborderRange_of_isClosedImmersion g
  refine ⟨fun h V hV => subsingleton_of_forall_eq (0 : DSections N V) fun s => ?_,
    fun h V hV => subsingleton_of_forall_eq (0 : DSections B V) fun s => ?_⟩
  · refine dSections_ext_nhds fun z hz => ?_
    obtain ⟨V', hV'⟩ := g.left.isEmbedding.isInducing.isOpen_iff.1 V.isOpen
    let O : Y.left.Opens := W ⊓ ⟨V', hV'.1⟩
    have hzO : g.left z ∈ O := ⟨hV hz, show z ∈ g.left ⁻¹' V' from hV'.2.symm ▸ hz⟩
    obtain ⟨U, hU, hzU, hUO, hbot | ⟨hA, -, r, d, c, hker⟩⟩ :=
      exists_adapted_affineOpen g (le_top.trans hclosed : O ≤ _) hzO
    · exact absurd (show z ∈ g.left ⁻¹ᵁ U from hzU) (hbot ▸ id)
    have hUV : g.left ⁻¹ᵁ U ≤ V := fun y hy => hV'.2.le (hUO hy).2
    obtain ⟨j, hj, -⟩ :=
      isGeneratedAlong_pushforwardModules g N hU hA (le_top.trans hclosed) c hker
    have : Subsingleton (sectionsModule Y B U) := h U fun y hy => (hUO hy).1
    exact ⟨_, hUV, hzU, hj (Subsingleton.elim _ _)⟩
  · refine dSections_ext_nhds fun y hy => ?_
    obtain ⟨U, hU, hyU, hUV, hbot | ⟨hA, -, r, d, c, hker⟩⟩ :=
      exists_adapted_affineOpen g (le_top.trans hclosed : V ≤ _) hy
    · have : Subsingleton (sectionsModule Y B U) :=
        subsingleton_pushforward_of_preimage_eq_bot g (operatorsToPushforward g) _ hbot
      exact ⟨U, hUV, hyU, Subsingleton.elim (α := sectionsModule Y B U) _ _⟩
    obtain ⟨j, -, -, -, hspan⟩ :=
      isGeneratedAlong_pushforwardModules g N hU hA (le_top.trans hclosed) c hker
    have : Subsingleton (sectionsModule X N (g.left ⁻¹ᵁ U)) :=
      h _ (g.left.preimage_mono (hUV.trans hV))
    have h0 : Set.range j ⊆ ({0} : Set (sectionsModule Y B U)) := by
      rintro _ ⟨l, rfl⟩
      exact (congrArg j (Subsingleton.elim l 0)).trans (map_zero j)
    have hall : ∀ t : sectionsModule Y B U, t = 0 := fun t => by
      have ht := (Submodule.span_mono h0) (hspan.ge (Submodule.mem_top (x := t)))
      simpa using ht
    exact ⟨U, hUV, hyU, (hall _).trans (hall _).symm⟩

/-- A quasi-coherent D-module with vanishing stalks off a closed smooth subscheme is a direct
image from it. -/
theorem essImage_embeddingImage_of_isQuasicoherentDModule
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hM : isQuasicoherentDModule Y M)
    (hsupp : ∀ y, y ∉ Set.range g.left.base →
      IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf Y) y).obj M)) :
    (transferBimoduleLeft g).embeddingImage.essImage M := by
  refine RelativeBimodule.essImage_embeddingImage_of_presented
    (R := differentialOperatorSheaf Y) (R' := differentialOperatorSheaf X) (f := g.left.base)
    (transferBimoduleLeft g) g.left.isClosedEmbedding
    (isAnnihilated_sheafTensor_transferBimoduleLeft g) hsupp fun x => ?_
  obtain ⟨U, -, hx, d, h, e, D, hP⟩ := exists_isEquationPresentation g x
  exact ⟨_, hx, e, U, le_rfl, d, fun l => mulOn Y U (h l), D, ratGerms g U, hP.isPresentedBy,
    fun i l => (Commute.all (h i) (h l)).map (mulOn Y U), hP.commute, hP.dual, hP.torsion,
    hP.spans, hP.free, exists_iterate_stalkSMul_mulOn_eq_zero
      hM h _ fun l z hz => hsupp z fun ⟨w, hw⟩ =>
        hP.notMem_basicOpen l w (hw ▸ Y.left.basicOpen_le (h l) hz) (hw ▸ hz)⟩

/-- **Kashiwara's equivalence.** A quasi-coherent D-module vanishing off the image of a closed
immersion is the pushforward of a quasi-coherent one. -/
theorem exists_iso_pushforwardDModule_of_isZeroOn
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hM : isQuasicoherentDModule Y M)
    (h0 : IsZeroOn M ⟨(Set.range g.left)ᶜ, g.left.isClosedEmbedding.isClosed_range.isOpen_compl⟩) :
    ∃ N : SheafOfModules.{u} (differentialOperatorSheaf X), isQuasicoherentDModule X N ∧
      Nonempty ((pushforwardDModule g).obj N ≅ M) := by
  obtain ⟨N, ⟨e⟩⟩ := essImage_embeddingImage_of_isQuasicoherentDModule g hM fun y hy => by
    refine @AddCommGrpCat.isZero_of_subsingleton _ (subsingleton_of_forall_eq 0 fun t => ?_)
    obtain ⟨V, hyV, s, rfl⟩ := SheafOfModules.exists_stalkGerm_eq t
    let V' : Y.left.Opens :=
      V ⊓ ⟨(Set.range g.left)ᶜ, g.left.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    have : Subsingleton (dSections M V') := h0 V' inf_le_right
    refine (TopCat.Presheaf.germ_res_apply M.val.presheaf (homOfLE (inf_le_left : V' ≤ V)) y
      ⟨hyV, hy⟩ s).symm.trans ?_
    exact (congrArg _ (Subsingleton.elim (α := dSections M V') _ 0)).trans (map_zero _)
  have hqc : isQuasicoherentDModule Y
      ((pushforwardModules g).obj ((transferBimoduleLeft g).sheafTensorOnSheaves.obj N)) :=
    (SheafOfModules.isQuasicoherent Y.left.ringCatSheaf).prop_of_iso
      ((forgetAction Y).mapIso e.symm) hM
  exact ⟨N, isQuasicoherentDModule_of_pushforwardModules g N
    (top_le_coborderRange_of_isClosedImmersion g) hqc, ⟨e⟩⟩

end ClassicalLanglands

end
