import Canon.Lemmas.Algebra.SimplicialModules.HomologyTransfer
import Canon.Lemmas.Algebra.SimplicialModules.SignSwap
import Canon.Lemmas.Algebra.SimplicialModules.WhiskerEquiv

/-!
# Tensor products on the left keep bijectivity on total homology

Conjugating by the symmetry with Koszul signs, tensoring on the left with a simplicial module
with a differential keeps maps of levelwise semifree modules that are bijective on the homology
of totalizations.

## Main results

* `SimplicialDifferential.IsTotalEquiv.whiskerLeft`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory TensorProduct

namespace SimplicialDifferential

variable {A : SimplicialObject CommRingCat.{u}}
  {K L N N' T : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)}

/-- The map of totalizations of a composite. -/
theorem totalHom_comp (f : K ⟶ L) (g : L ⟶ T) :
    totalHom K (f ≫ g) = (totalHom L g).comp (totalHom K f) := by
  refine AddMonoidHom.ext fun x => DFinsupp.ext fun p => ?_
  rw [AddMonoidHom.comp_apply, totalHom_apply, totalHom_apply, totalHom_apply]
  rfl

variable {d e : K ⟶ K} {δ s P : N ⟶ N} {δ' s' P' : N' ⟶ N'} {g : N ⟶ N'}

/-- The symmetry with signs is natural in maps that commute with the even parts. -/
theorem whiskerLeft_comp_signSwap (hgP : P ≫ g = g ≫ P') :
    (K ◁ g) ≫ signSwap e P' = signSwap e P ≫ (g ▷ K) := by
  refine tensor_hom_ext fun n x y => ?_
  have hP : g.app n (P.app n y) = P'.app n (g.app n y) :=
    congrArg (fun f : N ⟶ N' => f.app n y) hgP
  let G : N.obj n ⊗[A.obj n] K.obj n →ₗ[A.obj n] N'.obj n ⊗[A.obj n] K.obj n :=
    ((g ▷ K).app n).hom
  have hG : ∀ v w, G (v ⊗ₜ[A.obj n] w) = g.app n v ⊗ₜ[A.obj n] w := fun v w => rfl
  change P'.app n (g.app n y) ⊗ₜ[A.obj n] x + (g.app n y - P'.app n (g.app n y)) ⊗ₜ[A.obj n]
      e.app n x = G (P.app n y ⊗ₜ[A.obj n] x + (y - P.app n y) ⊗ₜ[A.obj n] e.app n x)
  rw [map_add, hG, hG, map_sub, hP]

/-- **Tensor products on the left keep bijectivity on total homology.** -/
theorem IsTotalEquiv.whiskerLeft (hd : d ≫ d = 0) (he : e ≫ e = 𝟙 K)
    (hed : e ≫ d = -(d ≫ e)) (hN : IsLevelwiseSemifree δ s) (hN' : IsLevelwiseSemifree δ' s')
    (hP : P ≫ P = P) (hP' : P' ≫ P' = P') (hPδ : P ≫ δ = δ ≫ (𝟙 N - P))
    (hPδ' : P' ≫ δ' = δ' ≫ (𝟙 N' - P')) (hPs : P - (𝟙 N - P) = s)
    (hPs' : P' - (𝟙 N' - P') = s') (hg : δ ≫ g = g ≫ δ') (hgP : P ≫ g = g ≫ P')
    (h : IsTotalEquiv g δ δ') :
    IsTotalEquiv (K ◁ g) (d ▷ N + e ⊗ₘ δ) (d ▷ N' + e ⊗ₘ δ') := by
  have hge : s ≫ g = g ≫ s' := by
    rw [← hPs, ← hPs']
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
      hgP]
  have := isIso_signSwap (K := K) he hP
  have := isIso_signSwap (K := K) he hP'
  have hb : ∀ {V W : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)} (f : V ⟶ W)
      [IsIso f] (n : SimplexCategoryᵒᵖ), Function.Bijective (f.app n) := fun f _ n =>
    ConcreteCategory.bijective_of_isIso ((PresheafOfModules.evaluation _ n).map f)
  have hD : ∀ {M : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)} {a b Q : M ⟶ M}
      [IsIso (signSwap e Q)], Q ≫ Q = Q → Q ≫ a = a ≫ (𝟙 M - Q) → Q - (𝟙 M - Q) = b →
      (a ▷ K + b ⊗ₘ d) ≫ inv (signSwap e Q) = inv (signSwap e Q) ≫ (d ▷ M + e ⊗ₘ a) := by
    intro M a b Q _ hQ hQa hQb
    rw [IsIso.comp_inv_eq, Category.assoc, differential_comp_signSwap d a he hed hQ hQa, hQb,
      IsIso.inv_hom_id_assoc]
  refine (IsTotalEquiv.whiskerRight hN hN' hg hge hd h).of_square
    (F := totalHom _ (inv (signSwap e P))) (F' := totalHom _ (inv (signSwap e P')))
    (totalHom_bijective _ fun n => hb _ n) (totalHom_bijective _ fun n => hb _ n)
    (totalHom_totalMap _ _ _ _ (hD hP hPδ hPs)) (totalHom_totalMap _ _ _ _ (hD hP' hPδ' hPs'))
    fun x => ?_
  have e₁ : inv (signSwap e P) ≫ (K ◁ g) = (g ▷ K) ≫ inv (signSwap e P') := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, whiskerLeft_comp_signSwap hgP]
  exact (DFunLike.congr_fun (totalHom_comp _ _) x).symm.trans
    ((congrArg (fun f => totalHom _ f x) e₁).trans (DFunLike.congr_fun (totalHom_comp _ _) x))

end SimplicialDifferential
