import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Good
import Canon.Lemmas.InfinityCat.LocalObjects.Cone

/-!
# Transformations of cocones

A transformation of two cocones that is constant along the diagram at their points is a
transformation of maps out of the cone on the shape.  So invertible such transformations preserve
colimit cocones (Lurie, *Higher topos theory*, Proposition 1.2.9.3).

## Main results

* `InfinityCat.exists_coneTransformation`
* `InfinityCat.isColimitCocone_iff_of_coneDesc`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {L X : SSet.{u}}

/-- The vertices of a pushout of a cylinder come from its two legs. -/
private theorem exists_eq_of_isPushout {T P : SSet.{u}} {t : L ⟶ T} {i : L ⊗ Δ[1] ⟶ P}
    {j : T ⟶ P} (h : IsPushout (ι₁ : L ⟶ L ⊗ Δ[1]) t i j) (v : P _⦋0⦌) :
    (∃ y, i.app _ y = v) ∨ ∃ y, j.app _ y = v := by
  obtain ⟨_ | _ | _, y, rfl⟩ := Types.jointly_surjective _
    (h.map ((evaluation _ _).obj (op ⦋0⦌))).isColimit v
  · exact Or.inl ⟨(ι₁ : L ⟶ L ⊗ Δ[1]).app _ y, rfl⟩
  · exact Or.inl ⟨y, rfl⟩
  · exact Or.inr ⟨y, rfl⟩

/-- A transformation of two cocones is one of maps out of the cone, its components being those
at the cylinder and at the point. -/
theorem exists_coneTransformation (H : (L ⊗ Δ[1]) ⊗ Δ[1] ⟶ X) (e : Δ[1] ⟶ X)
    (he : (ι₁ : L ⟶ L ⊗ Δ[1]) ▷ Δ[1] ≫ H = snd L Δ[1] ≫ e) :
    ∃ W : cone L ⊗ Δ[1] ⟶ X,
      (∀ (h : L ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌) (hx : ι₁ ≫ h = SSet.const x), ι₀ ≫ H = h →
        e.app _ (stdSimplex.obj₀Equiv.symm 0) = x → ι₀ ≫ W = coneDesc h x hx) ∧
      (∀ (h : L ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌) (hx : ι₁ ≫ h = SSet.const x), ι₁ ≫ H = h →
        e.app _ (stdSimplex.obj₀Equiv.symm 1) = x → ι₁ ≫ W = coneDesc h x hx) ∧
      (∀ (Y : SSet.{u}) (φ : X ⟶ Y) (g : Δ[1] ⟶ Y), H ≫ φ = snd _ _ ≫ g → e ≫ φ = g →
        W ≫ φ = snd _ _ ≫ g) ∧
      ∀ P : X _⦋1⦌ → Prop, P (SSet.yonedaEquiv e) →
        (∀ y, P (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ H))) →
        ∀ v : (cone L) _⦋0⦌, P (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ W)) := by
  let to₀ : L ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from L
  have hpo := IsPushout.of_hasPushout (ι₁ : L ⟶ L ⊗ Δ[1]) to₀
  let P := hpo.map (tensorRight (Δ[1] : SSet.{u}))
  have hcond : (ι₁ : L ⟶ L ⊗ Δ[1]) ▷ Δ[1] ≫ H = to₀ ▷ Δ[1] ≫ snd (Δ[0] : SSet.{u}) Δ[1] ≫ e := by
    rw [he, whiskerRight_snd_assoc]
  let W : cone L ⊗ Δ[1] ⟶ X := P.desc H (snd _ _ ≫ e) hcond
  have hi : pushout.inl _ _ ▷ Δ[1] ≫ W = H := P.inl_desc _ _ hcond
  have hj : pushout.inr _ _ ▷ Δ[1] ≫ W = snd (Δ[0] : SSet.{u}) Δ[1] ≫ e := P.inr_desc _ _ hcond
  have hconst : ∀ x : X _⦋0⦌, ∀ (φ : (Δ[0] : SSet.{u}) ⟶ X),
      φ.app _ (stdSimplex.obj₀Equiv.symm 0) = x → φ = SSet.const x := fun x φ hφ => by
    subst hφ
    exact SSet.yonedaEquiv.injective ((congrArg (φ.app _)
      (stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)).trans
        (SSet.yonedaEquiv_const _).symm)
  refine ⟨W, fun h x hx hH hex => ?_, fun h x hx hH hex => ?_, fun Y φ g hHφ heφ => ?_,
    fun Q hQe hQH v => ?_⟩
  · refine pushout.hom_ext ?_ ?_
    · rw [← ι₀_comp_assoc, hi, hH, coneDesc, pushout.inl_desc]
    · rw [← ι₀_comp_assoc, hj, coneDesc, pushout.inr_desc]
      exact hconst x _ hex
  · refine pushout.hom_ext ?_ ?_
    · rw [← ι₁_comp_assoc, hi, hH, coneDesc, pushout.inl_desc]
    · rw [← ι₁_comp_assoc, hj, coneDesc, pushout.inr_desc]
      exact hconst x _ hex
  · refine P.hom_ext ?_ ?_
    · change pushout.inl _ _ ▷ Δ[1] ≫ W ≫ φ = pushout.inl _ _ ▷ Δ[1] ≫ snd _ _ ≫ g
      rw [reassoc_of% hi, whiskerRight_snd_assoc, hHφ]
    · change pushout.inr _ _ ▷ Δ[1] ≫ W ≫ φ = pushout.inr _ _ ▷ Δ[1] ≫ snd _ _ ≫ g
      rw [reassoc_of% hj, whiskerRight_snd_assoc, heφ]
  · rcases exists_eq_of_isPushout hpo v with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · refine (congrArg Q (congrArg SSet.yonedaEquiv ?_)).mpr (hQH y)
      rw [← hi, ← Category.assoc (lift _ _), lift_whiskerRight]
      exact (congrArg (fun z => lift z (𝟙 Δ[1]) ≫ W) (SSet.const_comp y _)).symm
    · refine (congrArg Q (congrArg SSet.yonedaEquiv ?_)).mpr hQe
      have e₁ : lift (SSet.const y) (𝟙 Δ[1]) ≫ pushout.inr _ _ ▷ Δ[1] ≫ W = e := by
        rw [hj, lift_snd_assoc, Category.id_comp]
      refine Eq.trans ?_ e₁
      rw [← Category.assoc (lift _ _), lift_whiskerRight]
      exact (congrArg (fun z => lift z (𝟙 Δ[1]) ≫ W) (SSet.const_comp y _)).symm

/-- Naturally equivalent maps out of the cone give colimit cocones at the same time. -/
theorem isColimitCocone_iff_of_coneDesc [Quasicategory X] {h h' : L ⊗ Δ[1] ⟶ X} {x x' : X _⦋0⦌}
    {hx : ι₁ ≫ h = SSet.const x} {hx' : ι₁ ≫ h' = SSet.const x'}
    (e : AreNaturallyEquivalent (coneDesc h x hx) (coneDesc h' x' hx')) :
    IsColimitCocone h x ↔ IsColimitCocone h' x' := by
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hi : (ι₁ : L ⟶ L ⊗ Δ[1]) ≫ pushout.inl _ (stdSimplex.isTerminalObj₀.from L) =
      SSet.const ((conePoint L).app _ pt) :=
    pushout.condition.trans ((congrArg (fun f : L ⟶ (Δ[0] : SSet.{u}) => f ≫ conePoint L)
      (stdSimplex.isTerminalObj₀.hom_ext _ (SSet.const pt))).trans (SSet.const_comp _ _))
  have key := isColimitCocone_comp_iff_of_areNaturallyEquivalent e hi
  have hv : ∀ (h : L ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌) (hx : ι₁ ≫ h = SSet.const x),
      (coneDesc h x hx).app _ ((conePoint L).app _ pt) = x := fun h x hx => by
    refine (congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ X => φ.app _ pt)
      (pushout.inr_desc h (SSet.const x) (by rw [hx, comp_const]))).trans ?_
    exact const_app_vertex _ _
  rw [hv, hv, coneDesc, coneDesc, pushout.inl_desc, pushout.inl_desc] at key
  exact key

end InfinityCat
