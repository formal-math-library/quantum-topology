import Canon.Bridge.Proofs.HigherBord.Comparison.Criterion
import Canon.Bridge.Proofs.HigherBord.Comparison.SmoothShrink

/-!
# Smooth tuples of bordisms model continuous ones

Tuples of disjoint bordisms form a model of families, provided that roomy tuples which are smooth
on some face hyperplanes can be smoothed.  So their restriction to topological simplices is a weak
equivalence at every level.

## Main definitions

* `HigherBord.tupleModel`: the model.
* `HigherBord.tupleRestrict`: the restriction at a level of a value of the `Γ`-object.

## Main results

* `HigherBord.isWeakEquivalence_tupleRestrict`
-/

open CategoryTheory Opposite

namespace HigherBord

variable {n d m : ℕ} {k : Fin d → ℕ}

/-- Roomy tuples over extended simplices, smooth on some face hyperplanes, deform to smooth ones
keeping them on these hyperplanes. -/
def HasSmoothing (n d m : ℕ) (k : Fin d → ℕ) : Prop :=
  ∀ {l : ℕ} (F : Finset (Fin (l + 1))) (v : ExtSimplex l → FamilyMember d m k),
    IsMemberFamily n v → IsRoomyFamily v →
    (∀ j ∈ F, ∀ (l' : ℕ) (f : Fin (l' + 1) →o Fin (l + 1)), j ∉ Set.range f →
      ∃ p : StablePBordTuple n d m k l', p.toFamily.member = v ∘ ExtSimplex.map f) →
    ∃ W : ExtSimplex l × unitInterval → FamilyMember d m k, IsMemberFamily n W ∧
      (∀ s, W (s, 0) = v s) ∧
      (∃ p : StablePBordTuple n d m k l, p.toFamily.member = fun s ↦ W (s, 1)) ∧
      IsRoomyFamily (fun s ↦ W (s, 1)) ∧
      ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : unitInterval), s.1 j = 0 → W (s, t) = v s

/-- The model of families formed by tuples of disjoint bordisms. -/
noncomputable def tupleModel (hs : HasSmoothing n d m k) : FamilyModel where
  Member := FamilyMember d m k
  IsFamily v := IsMemberFamily n v
  isFamily_comp hv φ := hv.comp φ
  isFamily_glue C hC hcov hv := IsMemberFamily.of_closedCover C hC hcov hv
  IsSmooth {l} v := ∃ p : StablePBordTuple n d m k l, p.toFamily.member = v
  isFamily_of_isSmooth := fun ⟨p, hp⟩ ↦ ⟨p.toFamily, hp⟩
  isSmooth_comp := fun ⟨p, hp⟩ f ↦ ⟨p.spatial f, by
    rw [StablePBordTuple.toFamily_spatial, ParamFamily.member_pull, hp]
    rfl⟩
  IsRoomy v := IsRoomyFamily v
  isRoomy_comp hv φ := hv.comp φ
  isRoomy_glue C hC hcov hv := IsRoomyFamily.of_closedCover C hC hcov hv
  shrink := FamilyMember.shrink
  shrink_zero := FamilyMember.shrink_zero
  isFamily_shrink hv θ := hv.shrink θ
  isSmooth_shrink := fun ⟨p, hp⟩ c ↦ hp ▸ p.exists_shrink c
  isRoomy_shrink_one hv := hv.isRoomyFamily_shrink_one
  isRoomy_shrink hv hr θ := hv.isRoomyFamily_shrink hr θ
  exists_smoothing {_ v} F := hs F v

/-- The restriction to topological simplices of tuples of disjoint bordisms, at a level. -/
noncomputable def tupleRestrict (n d m : ℕ) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    ((PBordGamma n d).obj m).obj K ⟶
      (Canon.PBordOfDim n d).obj (⟨m⟩, K) where
  app _ := ↾StablePBordTuple.toOfDim
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun p ↦
    StablePBordTuple.toOfDim_spatial f.unop p

/-- The restriction is a weak equivalence at every level, given smoothings. -/
theorem isWeakEquivalence_tupleRestrict (K : (Fin d → SimplexCategory)ᵒᵖ)
    (hs : HasSmoothing n d m fun i ↦ (K.unop i).len) :
    Canon.IsWeakEquivalence (tupleRestrict n d m K) := by
  let e₁ : ((PBordGamma n d).obj m).obj K ⟶ (tupleModel hs).smooth :=
    { app := fun _ ↦ ↾fun p : StablePBordTuple n d m _ _ ↦ ⟨p.toFamily.member, p, rfl⟩
      naturality := fun _ _ _ ↦ rfl }
  let e₂ : (Canon.PBordOfDim n d).obj (⟨m⟩, K) ⟶ (tupleModel hs).cont :=
    { app := fun _ ↦ ↾fun σ : Canon.Bordism.BordismFamilyOfDim n d m _ _ ↦
        ⟨(ParamFamily.topologicalEquiv.symm σ).member, _, rfl⟩
      naturality := fun L M f ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ by
        obtain ⟨G, rfl⟩ := ParamFamily.topologicalEquiv.surjective
          (show Canon.Bordism.BordismFamilyOfDim n d m _ _ from σ)
        refine Subtype.ext ?_
        show (ParamFamily.topologicalEquiv.symm ((ParamFamily.topologicalEquiv G).reindex some
            (fun _ ↦ OrderHom.id) f.unop)).member =
          (ParamFamily.topologicalEquiv.symm (ParamFamily.topologicalEquiv G)).member ∘ _
        rw [← ParamFamily.topologicalEquiv_pull, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        rfl }
  have h₁ : ∀ L, IsIso (e₁.app L) := fun L ↦ (isIso_iff_bijective _).2
    ⟨fun p q h ↦ StablePBordTuple.toFamily_injective
        (ParamFamily.member_injective (congrArg Subtype.val h)),
      fun ⟨v, p, hp⟩ ↦ ⟨p, Subtype.ext hp⟩⟩
  have h₂ : ∀ L, IsIso (e₂.app L) := fun L ↦ (isIso_iff_bijective _).2
    ⟨fun σ τ h ↦ ParamFamily.topologicalEquiv.symm.injective
        (ParamFamily.member_injective (congrArg Subtype.val h)),
      fun ⟨v, F, hF⟩ ↦ ⟨ParamFamily.topologicalEquiv F,
        Subtype.ext (by
          show (ParamFamily.topologicalEquiv.symm (ParamFamily.topologicalEquiv F)).member = v
          rw [Equiv.symm_apply_apply, hF])⟩⟩
  have := NatIso.isIso_of_isIso_app e₁
  have := NatIso.isIso_of_isIso_app e₂
  have h := (Canon.IsWeakEquivalence.of_isIso e₁).comp (tupleModel hs).isWeakEquivalence_restrict
  rw [show e₁ ≫ (tupleModel hs).restrict = tupleRestrict n d m K ≫ e₂ from
    SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ Subtype.ext rfl] at h
  exact (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso e₂)).1 h

end HigherBord
