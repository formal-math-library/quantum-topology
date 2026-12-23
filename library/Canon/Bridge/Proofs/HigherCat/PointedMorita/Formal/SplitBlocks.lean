import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.SquareTools

/-!
# Split arrows block by block

Restrictions and tensor products of split arrows are split, and an arrow between chains is split
when its restrictions to the two faces of a cover are and it is an identity on their common face.

## Main results

* `HigherCat.PointedMorita.SquareData.IsIso.exists_inverse`
* `HigherCat.PointedMorita.SquareCalculus.isSplitEpi_of_cover`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita

namespace SquareData

variable {C : SquareData.{u}} {m n : ℕ}

/-- The restriction of a composite of arrows restricting to identities is an identity. -/
theorem IsOne.resM_comp (θ : ⦋m⦌ ⟶ ⦋n⦌) {f g : C.Mor n} (h : C.tgt f = C.src g)
    (hf : C.IsOne (C.resM θ f)) (hg : C.IsOne (C.resM θ g)) :
    C.IsOne (C.resM θ (C.comp f g h)) := by
  obtain ⟨h', e⟩ := resM_comp_eq θ h rfl rfl
  rw [e, hf.comp_left]
  exact hg

/-- A section of an arrow is an identity where the arrow is one. -/
theorem IsOne.of_section (θ : ⦋m⦌ ⟶ ⦋n⦌) {s f : C.Mor n} {h : C.tgt s = C.src f}
    (e : C.comp s f h = C.one (C.tgt f)) (hf : C.IsOne (C.resM θ f)) :
    C.IsOne (C.resM θ s) := by
  obtain ⟨h', e'⟩ := resM_comp_eq θ h rfl rfl
  rw [hf.comp_right, e, C.resM_one] at e'
  exact .of_eq e'.symm

/-- An invertible arrow has an inverse which is an identity where the arrow is one. -/
theorem IsIso.exists_inverse {f : C.Mor n} (hf : C.IsIso f) :
    ∃ (g : C.Mor n) (h : C.tgt f = C.src g) (h' : C.tgt g = C.src f),
      C.IsIso g ∧ C.comp f g h = C.one (C.src f) ∧ C.comp g f h' = C.one (C.tgt f) ∧
        ∀ {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌), C.IsOne (C.resM θ f) → C.IsOne (C.resM θ g) := by
  obtain ⟨g, h, h', e, e'⟩ := hf
  exact ⟨g, h, h', ⟨f, h', h, by rw [e', h], by rw [e, h']⟩, e, e',
    fun θ hθ => IsOne.of_section θ e' hθ⟩

/-- Restrictions of split arrows are split. -/
theorem IsSplitEpi.resM (θ : ⦋m⦌ ⟶ ⦋n⦌) {f : C.Mor n} (hf : C.IsSplitEpi f) :
    C.IsSplitEpi (C.resM θ f) := by
  obtain ⟨s, hs, e⟩ := hf
  refine ⟨C.resM θ s, by rw [C.tgt_resM, C.src_resM, hs], ?_⟩
  exact (C.resM_comp θ s f hs).symm.trans ((congrArg (C.resM θ) e).trans
    ((C.resM_one θ _).trans (congrArg C.one (C.tgt_resM θ f).symm)))

/-- Tensor products of split arrows are split. -/
theorem IsSplitEpi.tenM {f g : C.Mor n} (hf : C.IsSplitEpi f) (hg : C.IsSplitEpi g) :
    C.IsSplitEpi (C.tenM f g) := by
  obtain ⟨s, hs, e⟩ := hf
  obtain ⟨t, ht, e'⟩ := hg
  refine ⟨C.tenM s t, by rw [C.tgt_tenM, C.src_tenM, hs, ht], ?_⟩
  exact (C.tenM_comp s f t g hs ht).symm.trans ((congrArg₂ C.tenM e e').trans
    ((C.tenM_one _ _).trans (congrArg C.one (C.tgt_tenM f g).symm)))

end SquareData

namespace SquareCalculus

open SquareData

variable {C : SquareCalculus.{u}}

/-- An arrow with split faces and an identity on their common face is split. -/
theorem isSplitEpi_of_cover {a b c n : ℕ} {θ : ⦋a⦌ ⟶ ⦋n⦌} {φ : ⦋b⦌ ⟶ ⦋n⦌} {γ : ⦋c⦌ ⟶ ⦋a⦌}
    {δ : ⦋c⦌ ⟶ ⦋b⦌} (hcov : IsCover θ φ γ δ) (hc : γ ≫ θ = δ ≫ φ) {w : C.Mor n}
    (hθ : C.IsSplitEpi (C.resM θ w)) (hφ : C.IsSplitEpi (C.resM φ w))
    (h₁ : C.IsOne (C.resM (γ ≫ θ) w)) : C.IsSplitEpi w := by
  obtain ⟨s, hs, e⟩ := hθ
  obtain ⟨t, ht, e'⟩ := hφ
  have hγ : C.IsOne (C.resM γ (C.resM θ w)) := by rwa [C.resM_resM]
  have hδ : C.IsOne (C.resM δ (C.resM φ w)) := by rwa [C.resM_resM, ← hc]
  have he : C.resM γ s = C.resM δ t := (IsOne.of_section γ e hγ).eq (IsOne.of_section δ e' hδ)
    (by rw [C.tgt_resM, C.tgt_resM, hs, ht, ← C.src_resM, ← C.src_resM, C.resM_resM, C.resM_resM,
      hc])
  obtain ⟨x, x₁, x₂⟩ := C.exists_glue hcov (C.src s) (C.src t)
    (by rw [← C.src_resM, ← C.src_resM, he])
  obtain ⟨σ, σs, σt, σ₁, σ₂⟩ := C.exists_lift hcov x (C.src w) s t x₁.symm
    (by rw [hs, C.src_resM]) x₂.symm (by rw [ht, C.src_resM]) he
  have hσ : C.tgt σ = C.src w := σt
  refine IsIso.isSplitEpi_right (h := hσ) (C.isIso_of_cover hcov _ ?_ ?_)
  · obtain ⟨k, e''⟩ := resM_comp_eq θ hσ σ₁ rfl
    rw [e'', e]
    exact C.isIso_one _
  · obtain ⟨k, e''⟩ := resM_comp_eq φ hσ σ₂ rfl
    rw [e'', e']
    exact C.isIso_one _

end SquareCalculus

end HigherCat.PointedMorita
