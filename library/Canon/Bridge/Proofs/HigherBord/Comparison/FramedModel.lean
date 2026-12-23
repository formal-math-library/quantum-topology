import Canon.Bridge.Proofs.HigherBord.Comparison.FramedMember
import Canon.Bridge.Proofs.HigherBord.Comparison.Model
import Canon.Bridge.Proofs.HigherBord.Natural.Framed

/-!
# Smooth framed tuples of bordisms model continuous ones

Tuples of disjoint framed bordisms form a model of families, provided that roomy framed tuples
which are smooth on some face hyperplanes can be smoothed.  So the restriction of framed tuples
to topological simplices is a weak equivalence at every level.

## Main definitions

* `HigherBord.HasFramedSmoothing`, `HigherBord.framedModel`

## Main results

* `HigherBord.isWeakEquivalence_framedRestrict`
* `HigherBord.isWeakEquivalence_framedComparison`
-/

open CategoryTheory Opposite

namespace HigherBord

variable {n m : ℕ} {k : Fin n → ℕ}

/-- A family of framed members over an extended simplex is smooth when it is a family and its
members come from a tuple of disjoint bordisms. -/
def IsSmoothFramedFamily {l : ℕ} (v : ExtSimplex l → FramedMember n m k) : Prop :=
  IsFramedMemberFamily v ∧
    ∃ p : StablePBordTuple n n m k l, p.toFamily.member = fun s ↦ (v s).base

/-- Roomy framed tuples over extended simplices, smooth on some face hyperplanes, deform to
smooth ones keeping them on these hyperplanes. -/
def HasFramedSmoothing (n m : ℕ) (k : Fin n → ℕ) : Prop :=
  ∀ {l : ℕ} (F : Finset (Fin (l + 1))) (v : ExtSimplex l → FramedMember n m k),
    IsFramedMemberFamily v → IsRoomyFamily (fun s ↦ (v s).base) →
    (∀ j ∈ F, ∀ (l' : ℕ) (f : Fin (l' + 1) →o Fin (l + 1)), j ∉ Set.range f →
      ∃ p : StablePBordTuple n n m k l',
        p.toFamily.member = fun s ↦ (v (ExtSimplex.map f s)).base) →
    ∃ W : ExtSimplex l × unitInterval → FramedMember n m k, IsFramedMemberFamily W ∧
      (∀ s, W (s, 0) = v s) ∧
      (∃ p : StablePBordTuple n n m k l, p.toFamily.member = fun s ↦ (W (s, 1)).base) ∧
      IsRoomyFamily (fun s ↦ (W (s, 1)).base) ∧
      ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : unitInterval), s.1 j = 0 → W (s, t) = v s

/-- The model of families formed by tuples of disjoint framed bordisms. -/
noncomputable def framedModel (hs : HasFramedSmoothing n m k) : FamilyModel where
  Member := FramedMember n m k
  IsFamily v := IsFramedMemberFamily v
  isFamily_comp hv φ := hv.comp φ
  isFamily_glue C hC hcov hv := IsFramedMemberFamily.of_closedCover C hC hcov hv
  IsSmooth v := IsSmoothFramedFamily v
  isFamily_of_isSmooth hv := hv.1
  isSmooth_comp := fun ⟨hv, p, hp⟩ f ↦
    ⟨hv.comp ⟨_, ExtSimplex.continuous_map f⟩, p.spatial f, by
      rw [StablePBordTuple.toFamily_spatial, ParamFamily.member_pull, hp]
      rfl⟩
  IsRoomy v := IsRoomyFamily fun s ↦ (v s).base
  isRoomy_comp hv φ := hv.comp φ
  isRoomy_glue C hC hcov hv := IsRoomyFamily.of_closedCover C hC hcov hv
  shrink := FramedMember.shrink
  shrink_zero a := FramedMember.ext (FamilyMember.shrink_zero a.base) rfl
  isFamily_shrink hv θ := hv.shrink θ
  isSmooth_shrink := fun ⟨hv, p, hp⟩ c ↦
    ⟨hv.shrink (FamilyModel.affineMap c), by
      obtain ⟨q, hq⟩ := p.exists_shrink c
      refine ⟨q, hq.trans (funext fun s ↦ ?_)⟩
      show (p.toFamily.member s).shrink _ = _
      rw [congrFun hp s]
      rfl⟩
  isRoomy_shrink_one hv := hv.isMemberFamily.isRoomyFamily_shrink_one
  isRoomy_shrink hv hr θ := hv.isMemberFamily.isRoomyFamily_shrink hr θ
  exists_smoothing {_ v} F hv hr hF := by
    obtain ⟨W, hW, h0, hs1, hr1, hF'⟩ := hs F v hv hr fun j hj l' f hf ↦ (hF j hj l' f hf).2
    exact ⟨W, hW, h0, ⟨hW.comp ⟨fun s ↦ (s, 1), by fun_prop⟩, hs1⟩, hr1, hF'⟩

/-- The restriction is a weak equivalence at every level, given framed smoothings. -/
theorem isWeakEquivalence_framedRestrict (K : (Fin n → SimplexCategory)ᵒᵖ)
    (hs : HasFramedSmoothing n m fun i ↦ (K.unop i).len) :
    Canon.IsWeakEquivalence (framedRestrict n m K) := by
  let e₁ : ((PBordFrGamma n n).obj m).obj K ⟶ (framedModel hs).smooth :=
    { app := fun _ ↦ ↾fun p : FramedTuple n m _ _ ↦
        ⟨p.toFamily.member, ⟨p.toFamily, rfl⟩, p.forget, rfl⟩
      naturality := fun L M f ↦ ConcreteCategory.hom_ext _ _ fun p ↦ Subtype.ext <| by
        show (FramedTuple.toFamily
            (StableStrTuple.spatial f.unop.toOrderHom p)).member = _
        exact (congrArg FramedParamFamily.member
          (FramedTuple.toFamily_spatial (show FramedTuple n m _ L.unop.len from p)
            f.unop.toOrderHom)).trans (FramedParamFamily.member_pull _ _) }
  let e₂ : (Canon.PBordFr n).obj (⟨m⟩, K) ⟶ (framedModel hs).cont :=
    { app := fun _ ↦ ↾fun σ : Canon.Bordism.StructuredFamily
          (Canon.Bordism.framingStructure n) m _ _ ↦
        ⟨(FramedParamFamily.topologicalEquiv.symm σ).member, _, rfl⟩
      naturality := fun L M f ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ by
        obtain ⟨G, rfl⟩ := FramedParamFamily.topologicalEquiv.surjective
          (show Canon.Bordism.StructuredFamily (Canon.Bordism.framingStructure n) m _ _ from σ)
        refine Subtype.ext ?_
        show (FramedParamFamily.topologicalEquiv.symm
            ((FramedParamFamily.topologicalEquiv G).reindex
              some (fun _ ↦ OrderHom.id) f.unop)).member =
          (FramedParamFamily.topologicalEquiv.symm
            (FramedParamFamily.topologicalEquiv G)).member ∘ _
        rw [← FramedParamFamily.topologicalEquiv_pull, Equiv.symm_apply_apply,
          Equiv.symm_apply_apply, FramedParamFamily.member_pull] }
  have h₁ : ∀ L, IsIso (e₁.app L) := fun L ↦ (isIso_iff_bijective _).2
    ⟨fun p q h ↦ FramedTuple.toFamily_injective
        (FramedParamFamily.member_injective (congrArg Subtype.val h)),
      fun ⟨v, ⟨F, hF⟩, T, hT⟩ ↦ by
        obtain ⟨p, hp⟩ := FramedTuple.exists_toFamily_eq F ⟨T, ParamFamily.member_injective
          (hT.trans (funext fun s ↦ (congrArg FramedMember.base (congrFun hF s)).symm))⟩
        exact ⟨p, Subtype.ext ((congrArg FramedParamFamily.member hp).trans hF)⟩⟩
  have h₂ : ∀ L, IsIso (e₂.app L) := fun L ↦ (isIso_iff_bijective _).2
    ⟨fun σ τ h ↦ FramedParamFamily.topologicalEquiv.symm.injective
        (FramedParamFamily.member_injective (congrArg Subtype.val h)),
      fun ⟨v, F, hF⟩ ↦ ⟨FramedParamFamily.topologicalEquiv F,
        Subtype.ext (by
          show (FramedParamFamily.topologicalEquiv.symm
            (FramedParamFamily.topologicalEquiv F)).member = v
          rw [Equiv.symm_apply_apply, hF])⟩⟩
  have := NatIso.isIso_of_isIso_app e₁
  have := NatIso.isIso_of_isIso_app e₂
  have h := (Canon.IsWeakEquivalence.of_isIso e₁).comp (framedModel hs).isWeakEquivalence_restrict
  rw [show e₁ ≫ (framedModel hs).restrict = framedRestrict n m K ≫ e₂ from
    SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ Subtype.ext (by
      show (FramedTuple.toFamily p).member ∘ stdToExt =
        (FramedParamFamily.topologicalEquiv.symm (FramedTuple.toOfDim (a := L.unop) p)).member
      unfold FramedTuple.toOfDim
      rw [Equiv.symm_apply_apply, FramedParamFamily.member_pull]
      rfl)] at h
  exact (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso e₂)).1 h

/-- The comparison is a weak equivalence at every level, given framed smoothings. -/
theorem isWeakEquivalence_framedComparison
    (hs : ∀ (m : ℕ) (k : Fin n → ℕ), HasFramedSmoothing n m k) (m : HigherCat.SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (((framedComparison n).app m).app K) :=
  (HigherCat.Bridge.isWeakEquivalence_iff _).1
    (isWeakEquivalence_framedRestrict K (hs m _))

end HigherBord
