import Canon.Lemmas.EtaleDuality.Reflexive

/-!
# Self-dual objects are reflexive

An object that is isomorphic to its dual is reflexive if its endomorphisms commute, for any such
isomorphism.

## Main results

* `EtaleDuality.isReflexive_of_iso_dual`
-/

open CategoryTheory Limits Pretriangulated Opposite

namespace EtaleDuality

variable {𝒯 : Type*} [Category* 𝒯] [Preadditive 𝒯] [HasZeroObject 𝒯] [HasShift 𝒯 ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [Pretriangulated 𝒯] {D : 𝒯ᵒᵖ ⥤ 𝒯} [D.IsOpExact]
  {c : ObjectProperty 𝒯} [c.IsClosedUnderIsomorphisms] {η : 𝟭 𝒯 ⟶ D.rightOp ⋙ D} {K : 𝒯}

/-- An object that is isomorphic to its dual is reflexive if its endomorphisms commute. -/
theorem isReflexive_of_iso_dual (hη : ∀ K, η.app (D.obj (op K)) ≫ D.map (η.app K).op = 𝟙 _)
    (hK : c K) (e : K ≅ D.obj (op K)) (h : ∀ f g : K ⟶ K, f ≫ g = g ≫ f) : isReflexive c η K := by
  refine ⟨⟨hK, c.prop_of_iso e hK⟩, fun n ↦ ?_⟩
  let v (m n : ℤ) (h : m + n = 0) : K⟦n⟧ ≅ D.obj (op (K⟦m⟧)) :=
    (shiftFunctor 𝒯 n).mapIso e ≪≫ (D.nonempty_obj_shift_iso K m n h).some.symm
  let a := v (-n) n (by lia)
  let b := a ≪≫ D.mapIso (D.mapIso a.op ≪≫ (v n (-n) (by lia)).symm).op
  refine (NatTrans.isIso_app_iff_of_iso η a).2 ?_
  obtain ⟨f, hf⟩ := (shiftFunctor 𝒯 n).map_surjective
    (a.hom ≫ η.app (D.obj (op (K⟦-n⟧))) ≫ b.inv)
  obtain ⟨g, hg⟩ := (shiftFunctor 𝒯 n).map_surjective
    (b.hom ≫ D.map (η.app (K⟦-n⟧)).op ≫ a.inv)
  have hfg : f ≫ g = 𝟙 K := (shiftFunctor 𝒯 n).map_injective (by
    rw [Functor.map_comp, hf, hg]
    simp [reassoc_of% hη (K⟦-n⟧)])
  have : IsIso f := ⟨g, hfg, (h g f).trans hfg⟩
  have : IsIso (a.hom ≫ η.app (D.obj (op (K⟦-n⟧))) ≫ b.inv) := hf ▸ inferInstance
  have := IsIso.of_isIso_comp_left a.hom (η.app (D.obj (op (K⟦-n⟧))) ≫ b.inv)
  exact .of_isIso_comp_right (η.app (D.obj (op (K⟦-n⟧)))) b.inv

end EtaleDuality
