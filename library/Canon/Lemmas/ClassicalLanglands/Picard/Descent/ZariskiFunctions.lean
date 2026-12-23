import Canon.Lemmas.ClassicalLanglands.Connection.GlobalFunctions

/-!
# Functions over the preimage of an open of the base

Let `X` be quasi-compact and quasi-separated over a field with only constant functions and let
`snd : P ⟶ T` be its base change, with a section. Then over every open `V` of `T` each function
on the preimage of `V` is pulled back from `V`. This is the hypothesis under which rigidified line
bundles glue.

## Main results

* `AlgebraicGeometry.surjective_app_snd`: the surjectivity.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X T P : Scheme.{u}} {s : X ⟶ Spec (.of k)}
  {t : T ⟶ Spec (.of k)} {fst : P ⟶ X} {snd : P ⟶ T}

/-- Functions over the preimage of an open are pulled back when `X` has only constant functions
and the projection has a section. -/
theorem surjective_app_snd [CompactSpace X] [QuasiSeparatedSpace X] (H : IsPullback fst snd s t)
    (hs : Function.Bijective s.appTop) (σ : T ⟶ P) (hσ : σ ≫ snd = 𝟙 T) (V : T.Opens) :
    Function.Surjective (snd.app V) := by
  have haff : ∀ W : T.Opens, IsAffineOpen W → Function.Surjective (snd.app W) := fun W hW ↦ by
    have : IsAffine W := hW
    have h := bijective_appTop_snd ((isPullback_morphismRestrict snd W).flip.paste_horiz H) hs
    rw [morphismRestrict_appTop] at h
    let g := P.presheaf.map (eqToHom (image_morphismRestrict_preimage snd W ⊤)).op
    have hg : Function.Bijective g := ConcreteCategory.bijective_of_isIso g
    have h' : Function.Bijective (g ∘ snd.app (W.ι ''ᵁ ⊤)) := h
    have h1 : Function.Surjective (snd.app (W.ι ''ᵁ ⊤)) :=
      ((Function.Bijective.of_comp_iff' hg _).1 h').2
    rw [W.ι_image_top] at h1
    exact h1
  have hinj : ∀ W : T.Opens, Function.Injective (snd.app W) := fun W a b hab ↦ by
    have hW : W ≤ σ ⁻¹ᵁ (snd ⁻¹ᵁ W) := fun q hq ↦ by
      have : snd (σ q) = q := congrArg (fun φ : T ⟶ T ↦ φ q) hσ
      change snd (σ q) ∈ W
      rw [this]
      exact hq
    have h1 : snd.app W ≫ σ.appLE (snd ⁻¹ᵁ W) W hW = 𝟙 _ := by
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
      simp only [hσ]
      exact (Category.id_comp _).trans (T.presheaf.map_id _)
    have h2 := congr(σ.appLE (snd ⁻¹ᵁ W) W hW $hab)
    rwa [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, h1] at h2
  intro c
  have nat : ∀ {W W' : T.Opens} (h : W' ≤ W) (b : Γ(T, W)),
      snd.app W' (T.presheaf.map (homOfLE h).op b) =
        P.presheaf.map (homOfLE (snd.preimage_mono h)).op (snd.app W b) := fun {W W'} h b ↦
    ConcreteCategory.congr_hom (snd.naturality (homOfLE h).op) b
  choose W hW hqW hWV using fun q : V ↦
    exists_isAffineOpen_mem_and_subset (X := T) (U := V) q.2
  choose b hb using fun q : V ↦
    haff (W q) (hW q) (P.presheaf.map (homOfLE (snd.preimage_mono (hWV q))).op c)
  obtain ⟨v, hv, -⟩ := T.sheaf.existsUnique_gluing' W V (fun q ↦ homOfLE (hWV q))
    (fun q hq ↦ Opens.mem_iSup.2 ⟨⟨q, hq⟩, hqW ⟨q, hq⟩⟩) b fun q q' ↦ by
      refine hinj _ ?_
      refine (nat inf_le_left _).trans (Eq.trans ?_ (nat inf_le_right _).symm)
      rw [hb, hb, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        ← Functor.map_comp, ← Functor.map_comp]
      rfl
  refine ⟨v, P.sheaf.eq_of_locally_eq' (fun q ↦ snd ⁻¹ᵁ W q) _
    (fun q ↦ homOfLE (snd.preimage_mono (hWV q)))
    (fun z hz ↦ Opens.mem_iSup.2 ⟨⟨snd z, hz⟩, hqW ⟨snd z, hz⟩⟩) _ _ fun q ↦ ?_⟩
  exact (nat (hWV q) v).symm.trans ((congrArg _ (hv q)).trans (hb q))

end AlgebraicGeometry

end
