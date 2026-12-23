import Canon.Geometry.Manifold.ChernSimons.Form
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra


open Bundle MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimonsFormAllOneForms

@[instance_reducible]
def prodRightAction (G X : Type*) [Group G] : MulAction Gᵐᵒᵖ (X × G) where
  smul g q := (q.1, q.2 * g.unop)
  one_smul q := Prod.ext rfl (mul_one q.2)
  mul_smul g h q := Prod.ext rfl (by
    change q.2 * (g * h).unop = q.2 * h.unop * g.unop
    rw [unop_mul, mul_assoc])

attribute [local instance] prodRightAction

abbrev bundle : PrincipalBundle ℝˣ ℝ :=
  { E := ℝ × ℝˣ
    mulAction := prodRightAction ℝˣ ℝ
    continuousSMul := ⟨(continuous_fst.comp continuous_snd).prodMk
      ((contMDiff_mul (I := 𝓘(ℝ, ℝ)) (n := ∞)).continuous.comp
        ((continuous_snd.comp continuous_snd).prodMk (continuous_unop.comp continuous_fst)))⟩
    proj := Prod.fst
    proj_smul := fun _ _ ↦ rfl
    exists_trivialization := fun _ ↦
      ⟨{ toOpenPartialHomeomorph := (Homeomorph.refl (ℝ × ℝˣ)).toOpenPartialHomeomorph
         baseSet := Set.univ
         open_baseSet := isOpen_univ
         source_eq := by simp
         target_eq := by simp
         proj_toFun := fun _ _ ↦ rfl }, trivial, fun _ _ _ ↦ rfl⟩ }

theorem isSmooth_bundle : bundle.IsSmooth 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) :=
  ⟨contMDiff_fst, fun _ ↦
    ⟨{ toOpenPartialHomeomorph := (Homeomorph.refl (ℝ × ℝˣ)).toOpenPartialHomeomorph
       baseSet := Set.univ
       open_baseSet := isOpen_univ
       source_eq := by simp
       target_eq := by simp
       proj_toFun := fun _ _ ↦ rfl }, trivial, fun _ _ _ ↦ rfl,
      (show ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × ℝˣ ↦ q) from contMDiff_id).contMDiffOn,
      (show ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × ℝˣ ↦ q) from contMDiff_id).contMDiffOn⟩,
    show ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun x : (ℝ × ℝˣ) × ℝˣ ↦ (x.1.1, x.1.2 * x.2)) from
    (contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_snd.comp contMDiff_fst).mul contMDiff_snd)⟩

def twoDy (q : bundle.E) :
    TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) q →L[ℝ] GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ :=
  (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem universalConnection_twoDy (q : bundle.E)
    (d : (⊤ : AffineSubspace ℝ (∀ p : bundle.E, TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) p →L[ℝ]
      GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ)).direction) (u w : ℝ) :
    LieGroup.universalConnection 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ⊤
      ⟨twoDy, AffineSubspace.mem_top _ _ _⟩ q (d, ((u, w) : ℝ × ℝ)) = 2 * w := by
  show (2 : ℝ) • w = 2 * w
  rw [smul_eq_mul]

theorem universalConnectionSegment_zero_twoDy (s : ℝ) (q : bundle.E) (τ u w : ℝ) :
    LieGroup.universalConnectionSegment (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝒜 := ⊤)
      ⟨0, AffineSubspace.mem_top _ _ _⟩ ⟨twoDy, AffineSubspace.mem_top _ _ _⟩ (s, q)
      ((τ, (u, w)) : ℝ × (ℝ × ℝ)) = 2 * s * w := by
  show (AffineMap.lineMap (0 : ∀ p : bundle.E, TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) p →L[ℝ]
      GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) twoDy s) q ((u, w) : ℝ × ℝ) = 2 * s * w
  rw [AffineMap.lineMap_apply_module]
  show (1 - s) • (0 : ℝ) + s • ((2 : ℝ) • w) = 2 * s * w
  rw [smul_zero, zero_add, smul_eq_mul, smul_eq_mul]
  ring

theorem top_ne_connections :
    (⊤ : AffineSubspace ℝ (∀ p : bundle.E, TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) p →L[ℝ]
      GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ)) ≠
      bundle.connections 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) isSmooth_bundle := by
  intro h
  have h0 : (0 : ∀ p : bundle.E, TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) p →L[ℝ]
      GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) ∈
      bundle.connections 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) isSmooth_bundle :=
    h ▸ AffineSubspace.mem_top _ _ _
  have hv := (show bundle.IsConnection 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) isSmooth_bundle 0
    from h0).vertical ((0 : ℝ), (1 : ℝˣ)) (1 : ℝ)
  exact zero_ne_one (α := ℝ) hv

end ChernSimonsFormAllOneForms
