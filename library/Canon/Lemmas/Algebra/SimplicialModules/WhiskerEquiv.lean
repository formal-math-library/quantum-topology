import Canon.Lemmas.Algebra.SimplicialModules.ConeTensor
import Canon.Lemmas.Algebra.SimplicialModules.KFlat
import Canon.Lemmas.Algebra.SimplicialModules.Semifree
import Canon.Lemmas.Algebra.SimplicialModules.TotalExact

/-!
# Tensor products keep bijectivity on total homology

A map of simplicial modules that are semifree at every level, bijective on the homology of
totalizations, stays so after tensoring with any simplicial module with a differential.

## Main results

* `SimplicialDifferential.IsTotalEquiv.whiskerRight`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory TensorProduct

namespace SimplicialDifferential

variable {A : SimplicialObject CommRingCat.{u}}
  {K L N : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)}
  {d e : K ⟶ K} {d' e' : L ⟶ L} {δ : N ⟶ N} {g : K ⟶ L}

/-- The differential `d ⊗ 1 + e ⊗ δ` has square zero. -/
theorem tensor_differential_comp_self (h : IsLevelwiseSemifree d e) (hδ : δ ≫ δ = 0) :
    (d ▷ N + e ⊗ₘ δ) ≫ (d ▷ N + e ⊗ₘ δ) = 0 := by
  refine tensor_hom_ext fun n x y => ?_
  have h₁ : d.app n (d.app n x) = 0 := congrArg (fun f : K ⟶ K => f.app n x) h.d_d
  have h₂ : d.app n (e.app n x) = -e.app n (d.app n x) :=
    congrArg (fun f : K ⟶ K => f.app n x) h.e_d
  have h₃ : δ.app n (δ.app n y) = 0 := congrArg (fun f : N ⟶ N => f.app n y) hδ
  let D : K.obj n ⊗[A.obj n] N.obj n →ₗ[A.obj n] K.obj n ⊗[A.obj n] N.obj n :=
    ((d ▷ N + e ⊗ₘ δ).app n).hom
  have hD : ∀ v w, D (v ⊗ₜ[A.obj n] w) =
      d.app n v ⊗ₜ[A.obj n] w + e.app n v ⊗ₜ[A.obj n] δ.app n w := fun v w => rfl
  change D (D (x ⊗ₜ[A.obj n] y)) = 0
  rw [hD, map_add, hD, hD, h₁, h₂, h₃]
  simp [TensorProduct.neg_tmul]

/-- A map commuting with the differentials and the signs commutes with their tensor products. -/
theorem tensor_differential_comp_whiskerRight (hg : d ≫ g = g ≫ d') (hge : e ≫ g = g ≫ e') :
    (d ▷ N + e ⊗ₘ δ) ≫ (g ▷ N) = (g ▷ N) ≫ (d' ▷ N + e' ⊗ₘ δ) := by
  refine tensor_hom_ext fun n x y => ?_
  have h₁ : g.app n (d.app n x) = d'.app n (g.app n x) :=
    congrArg (fun f : K ⟶ L => f.app n x) hg
  have h₂ : g.app n (e.app n x) = e'.app n (g.app n x) :=
    congrArg (fun f : K ⟶ L => f.app n x) hge
  let G : K.obj n ⊗[A.obj n] N.obj n →ₗ[A.obj n] L.obj n ⊗[A.obj n] N.obj n :=
    ((g ▷ N).app n).hom
  have hG : ∀ v w, G (v ⊗ₜ[A.obj n] w) = g.app n v ⊗ₜ[A.obj n] w := fun v w => rfl
  change G (d.app n x ⊗ₜ[A.obj n] y + e.app n x ⊗ₜ[A.obj n] δ.app n y) =
    d'.app n (g.app n x) ⊗ₜ[A.obj n] y + e'.app n (g.app n x) ⊗ₜ[A.obj n] δ.app n y
  rw [map_add, hG, hG, h₁, h₂]

/-- **Tensor products keep bijectivity on total homology.** -/
theorem IsTotalEquiv.whiskerRight (hK : IsLevelwiseSemifree d e)
    (hL : IsLevelwiseSemifree d' e') (hg : d ≫ g = g ≫ d') (hge : e ≫ g = g ≫ e')
    (hδ : δ ≫ δ = 0) (h : IsTotalEquiv g d d') :
    IsTotalEquiv (g ▷ N) (d ▷ N + e ⊗ₘ δ) (d' ▷ N + e' ⊗ₘ δ) := by
  refine isTotalEquiv_whiskerRight_of_exact g d d' e e' δ (tensor_differential_comp_self hK hδ)
    (tensor_differential_comp_self hL hδ) (tensor_differential_comp_whiskerRight hg hge) ?_
  have hd := coneMap_comp_self g d d' hK.d_d hL.d_d hg
  have hed := coneSign_comp_coneMap g d d' e e' hK.e_d hL.e_d hge
  refine exact_totalMap_tensor _ N _ _ δ hd hed hδ (fun n => ?_) (fun n => ?_)
    ((exact_totalMap_coneMap_iff g d d' hK.d_d hL.d_d hg).2 h)
  · obtain ⟨ι, b, -, -⟩ := hK.exists_cone_basis hL g n
    have := Module.Free.of_basis b
    infer_instance
  · obtain ⟨ι, b, rank, hb⟩ := hK.exists_cone_basis hL g n
    exact isKFlat_of_basis _ _ b rank (congrArg (fun f : prodModule K L ⟶ _ => f.app n) hd)
      (congrArg (fun f : prodModule K L ⟶ _ => f.app n) hed) (fun i => (hb i).1) fun i => (hb i).2

end SimplicialDifferential
