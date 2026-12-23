import Canon.Lemmas.ComplementaryLemmas.ChernCharacter.Orbibundle
import Canon.Lemmas.ClassicalLanglands.FrameRank
import Canon.Lemmas.FurtherNotions.ChernClass.Coordinates

/-!
# The Chern character of a free sheaf

The complex vector bundle of a free sheaf of rank `r` is trivial. So the Chern character of the
sheaf is `r` in degree zero and vanishes in positive degrees.

## Main results

* `ComplementaryLemmas.ChernCharacter.exists_isFrame_of_iso`: a free sheaf has a frame of global sections.
* `ComplementaryLemmas.ChernCharacter.exists_rationalChernCharacter_of_iso`: its Chern character.
-/

open CategoryTheory AlgebraicGeometry Scheme ClassicalLanglands.CurveBridge Opposite Topology

noncomputable section

namespace ComplementaryLemmas.ChernCharacter

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Algebra k ℂ] {X : Scheme.{0}} (s : X ⟶ Spec (.of k))
  {E : X.Modules} {r : ℕ}

/-- A free sheaf has a frame of global sections. -/
theorem exists_isFrame_of_iso (φ : SheafOfModules.free (R := X.ringCatSheaf) (Fin r) ≅ E) :
    ∃ e : Fin r → Γ(E, ⊤), IsFrame E e := by
  let ψ (i : Fin r) : SheafOfModules.unit X.ringCatSheaf ⟶ E := SheafOfModules.ιFree i ≫ φ.hom
  refine ⟨fun i => Modules.Hom.app (ψ i) ⊤ (1 : Γ(X, ⊤)), fun V h => ?_⟩
  have hf : frameMap E (fun i => Modules.Hom.app (ψ i) ⊤ (1 : Γ(X, ⊤))) h =
      fun a : Fin r → Γ(X, V) => ∑ i, Modules.Hom.app (ψ i) V (a i) := funext fun a =>
    Finset.sum_congr rfl fun i _ => by
      have h1 : E.res h (Modules.Hom.app (ψ i) ⊤ (1 : Γ(X, ⊤))) =
          Modules.Hom.app (ψ i) V (1 : Γ(X, V)) :=
        (Modules.res_app (ψ i) h _).trans (congrArg (Modules.Hom.app (ψ i) V)
          (map_one (X.presheaf.map (homOfLE h).op).hom))
      refine (congrArg (a i • ·) h1).trans ((Modules.Hom.app_smul (ψ i) (a i) _).symm.trans ?_)
      exact congrArg (Modules.Hom.app (ψ i) V) (mul_one (a i))
  rw [hf]
  exact bijective_sum_app_of_isIso φ.hom V

/-- **A trivial bundle** has Chern classes, which are zero in positive degrees. -/
theorem isChernClasses_of_frame {e : Fin r → Γ(E, ⊤)} (he : IsFrame E e) :
    IsChernClasses (ComplexBundle.proj s E) r fun j => if j = 0 then 1 else 0 := by
  have hE : E.IsLocallyFreeOfRank r :=
    Modules.isLocallyFreeOfRank_of_frames fun _ => ⟨⊤, e, trivial, fun W hW => he W hW⟩
  have := hE.isVectorBundle.isQuasicoherent
  have := ComplexBundle.continuousSMul (s := s) hE
  have hemb := (ComplexBundle.isOpenEmbedding_combination (s := s) he).isEmbedding
  let H := hemb.toHomeomorphOfSurjective fun v =>
    ComplexBundle.exists_combination_eq he fun _ _ => trivial
  have hH (a : ℂ) (v) : H.symm (a • v) = ((H.symm v).1, a • (H.symm v).2) := by
    obtain ⟨p, rfl⟩ := H.surjective v
    rw [H.symm_apply_apply]
    exact (congrArg H.symm (ComplexBundle.smul_combination e a p)).trans (H.symm_apply_apply _)
  refine FurtherNotions.ChernClass.isChernClasses_of_coordinates (ComplexBundle.isComplexOrbibundle hE)
    (f := fun i => ⟨fun v => (H.symm v).2 i,
      (continuous_apply i).comp (continuous_snd.comp H.symm.continuous)⟩)
    (fun i a v => congrFun (congrArg Prod.snd (hH a v)) i) (fun v hv => H.symm.injective ?_)
    (if_pos rfl) fun _ => (if_neg ·)
  rw [hH, zero_smul]
  exact Prod.ext rfl (funext hv).symm

/-- The Chern character of a sheaf with a frame of `r` global sections is `r`. -/
theorem exists_rationalChernCharacter_of_frame {e : Fin r → Γ(E, ⊤)} (he : IsFrame E e) :
    ∃ c : RationalChernCharacter s E, c.rank = r ∧ ∀ i, 0 < i → c.ch i = 0 := by
  refine ⟨⟨r, Modules.isLocallyFreeOfRank_of_frames fun _ => ⟨⊤, e, trivial, fun W hW => he W hW⟩,
    _, isChernClasses_of_frame s he, fun i => if i = 0 then r else 0, if_pos rfl, fun i => ?_⟩,
    rfl, fun i hi => if_neg hi.ne'⟩
  rw [Finset.sum_eq_zero, mul_zero]
  · split_ifs with h
    · rw [h, Nat.cast_zero, zero_mul]
    · exact mul_zero _
  · intro a ha
    obtain ⟨ha, hlt⟩ := Finset.mem_filter.1 ha
    have hb : a.2 ≠ 0 := by
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 ha
      omega
    rw [if_neg hb, mul_zero, mul_zero]

/-- **The Chern character of a free sheaf** of rank `r` is `r`. -/
theorem exists_rationalChernCharacter_of_iso
    (φ : SheafOfModules.free (R := X.ringCatSheaf) (Fin r) ≅ E) :
    ∃ c : RationalChernCharacter s E, c.rank = r ∧ ∀ i, 0 < i → c.ch i = 0 :=
  have ⟨_, he⟩ := exists_isFrame_of_iso φ
  exists_rationalChernCharacter_of_frame s he

end ComplementaryLemmas.ChernCharacter
