/-
Morphisms between pure tensors in a relative Deligne–Kelly product.
-/
import Canon.Lemmas.PrTensor.RelativeProductGenerators

/-!
# Morphisms between pure tensors

* `BraidedDualizability.bijective_balancedEvaluation`: in a relative Deligne–Kelly product over
  `A`, the morphisms `c ⊠ d ⟶ m ⊠ n` out of a compact projective pure tensor of compact
  projective `c` are the morphisms `c ⟶ m ⊙ [d, n]`, for the cocontinuous internal Hom `[d, -]`
  with invertible comparison.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, the proof
of Definition-Proposition 4.6.
-/

universe u

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite PrTensor PrTensorLemmas

open scoped MonoidalLeftAction MonoidalRightAction

open MonoidalRightAction

variable {k : Type u} [Field k]
variable {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction A M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction A N]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
variable {B : TensorCat.BalancedFunctor k A M N Q} {c : M} {d : N} {R : N ⥤ A}

/-- In a relative Deligne–Kelly product in which `c ⊠ d` is compact projective, evaluating
morphisms `c ⟶ m ⊙ᵣ [d, n]` gives every morphism `c ⊠ d ⟶ m ⊠ n` exactly once. -/
theorem bijective_balancedEvaluation (hB : IsRelativeDeligneKellyProduct k B)
    (hM : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction A M))
    (hc : IsCompactProjective k c) (hw : IsCompactProjective k ((B.functor.obj c).obj d))
    (adj : (MonoidalLeftAction.curriedAction A N).flip.obj d ⊣ R)
    (hR : IsCocontinuousLinear k R) [∀ b n, IsIso (actionHomComparison adj b n)] (m : M) (n : N) :
    Function.Bijective
      (balancedEvaluation (c := c) (B := B) hB.isCocontinuousBilinear adj m n).hom := by
  have hVect := isLocallyPresentable_moduleCat k
  let hBc := hB.isCocontinuousBilinear
  have hY := isCocontinuousLinear_linearCoyoneda k hc
  let Φb := balancedCoyoneda hM hc adj hR
  have hΦ : IsCocontinuousBilinear k Φb.functor :=
    ⟨fun m => (hR.comp k (hM.2 m)).comp k hY, fun n => (hM.1 (R.obj n)).comp k hY⟩
  have hE := hB.isEquivalence (ModuleCat.{u} k)
  let X : (cocontinuousBalanced k A M N (ModuleCat.{u} k)).FullSubcategory := ⟨Φb, hΦ⟩
  let P := postcompBalanced k (ModuleCat.{u} k) B hB.isCocontinuousBilinear
  let H := P.objPreimage X
  let e := P.objObjPreimageIso X
  let e' := TensorCat.BalancedFunctor.functorIso ((ObjectProperty.ι _).mapIso e)
  let eh (m : M) (n : N) : H.obj.obj ((B.functor.obj m).obj n) ⟶
      ModuleCat.of k (c ⟶ m ⊙ᵣ R.obj n) := (e'.hom.app m).app n
  let w := (B.functor.obj c).obj d
  let ψ₀ (m : M) (n : N) := balancedEvaluation (c := c) (B := B) hBc adj m n
  obtain ⟨ψ, hψ⟩ := hB.exists_natTrans_balanced (H := H.obj)
    (H' := (linearCoyoneda k Q).obj (op w)) H.property (isCocontinuousLinear_linearCoyoneda k hw)
    (fun m n => eh m n ≫ ψ₀ m n)
    (fun m n n' g => by
      ext x
      exact (congrArg (ψ₀ m n').hom
        (congrArg (fun t => t.hom x) ((e'.hom.app m).naturality g))).trans
          (balancedEvaluation_naturality_right hBc adj m g _))
    (fun {m m'} f n => by
      ext x
      exact (congrArg (ψ₀ m' n).hom
        (congrArg (fun t => (t.app n).hom x) (e'.hom.naturality f))).trans
          (balancedEvaluation_naturality_left hBc adj f n _))
    (fun m b n => by
      ext x
      exact (congrArg (ψ₀ m (b ⊙ₗ n)).hom
        (congrArg (fun t => t.hom x) (((ObjectProperty.ι _).map e.hom).comm m b n))).trans
          (balancedEvaluation_balancing hBc adj m b n _))
  -- the element at `c ⊠ d`
  let j : 𝟙_ A ⟶ R.obj d := adj.homEquiv (𝟙_ A) d (λₗ d).hom
  have hj : j ⊵ₗ d ≫ actionEval adj d = (λₗ d).hom :=
    (adj.homEquiv_counit _ _ _).symm.trans ((adj.homEquiv _ _).symm_apply_apply _)
  let u₀ : c ⟶ c ⊙ᵣ R.obj d := (ρᵣ c).inv ≫ c ⊴ᵣ j
  have he : ∀ m n, IsIso (eh m n) := fun m n => ((e'.app m).app n).isIso_hom
  obtain ⟨x₀, hx₀⟩ := (ConcreteCategory.bijective_of_isIso (eh c d)).2 u₀
  obtain ⟨χ, hχ⟩ := exists_elementTransformation k H.obj H.property x₀
  have hψw : (ψ.app w).hom x₀ = 𝟙 w := by
    rw [hψ]
    change (ψ₀ c d).hom ((eh c d).hom x₀) = 𝟙 w
    rw [hx₀]
    change (B.functor.map u₀).app d ≫ _ = _
    have h := B.balancing_naturality (𝟙 c) j (𝟙 d)
    simp only [id_actionHom, CategoryTheory.Functor.map_id, Category.id_comp, NatTrans.id_app,
      MonoidalLeftAction.actionHom_id] at h
    rw [Functor.map_comp, NatTrans.comp_app, Category.assoc, reassoc_of% h, ← Functor.map_comp,
      hj, B.triangle, ← NatTrans.comp_app, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id]
    rfl
  refine ⟨fun v v' hvv => ?_, fun f => ⟨(eh m n).hom ((χ.app _).hom f), ?_⟩⟩
  · suffices h : ∀ v, (eh m n).hom ((χ.app _).hom ((ψ₀ m n).hom v)) = v by
      rw [← h v, ← h v', hvv]
    intro v
    refine (congrArg (eh m n).hom (hχ _ _)).trans ?_
    change (eh m n).hom ((H.obj.map ((B.functor.map v).app d ≫
      (B.balancing m (R.obj n) d).hom ≫ (B.functor.obj m).map (actionEval adj n))).hom x₀) = v
    rw [Functor.map_comp, Functor.map_comp]
    change (eh m n).hom ((H.obj.map ((B.functor.obj m).map (actionEval adj n))).hom
      ((H.obj.map (B.balancing m (R.obj n) d).hom).hom
        ((H.obj.map ((B.functor.map v).app d)).hom x₀))) = v
    have h1 : ∀ y, (eh m n).hom ((H.obj.map ((B.functor.obj m).map (actionEval adj n))).hom y) =
        ((Φb.functor.obj m).map (actionEval adj n)).hom ((eh m _).hom y) := fun y =>
      congrArg (fun t => t.hom y) ((e'.hom.app m).naturality (actionEval adj n))
    have h2 : ∀ y, (eh m (R.obj n ⊙ₗ d)).hom ((H.obj.map (B.balancing m (R.obj n) d).hom).hom y) =
        (Φb.balancing m (R.obj n) d).hom.hom ((eh (m ⊙ᵣ R.obj n) d).hom y) := fun y =>
      congrArg (fun t => t.hom y) (((ObjectProperty.ι _).map e.hom).comm m (R.obj n) d)
    have h3 : ∀ y, (eh (m ⊙ᵣ R.obj n) d).hom ((H.obj.map ((B.functor.map v).app d)).hom y) =
        ((Φb.functor.map v).app d).hom ((eh c d).hom y) := fun y =>
      congrArg (fun t => (t.app d).hom y) (e'.hom.naturality v)
    rw [h1, h2, h3]
    change ((((eh c d).hom x₀) ≫ v ⊵ᵣ R.obj d) ≫ (αᵣ m (R.obj n) (R.obj d)).inv ≫
      m ⊴ᵣ actionHomComparison adj (R.obj n) d) ≫ m ⊴ᵣ R.map (actionEval adj n) = v
    rw [hx₀]
    have hR1 : R.obj n ◁ j ≫ actionHomComparison adj (R.obj n) d ≫ R.map (actionEval adj n) =
        (ρ_ (R.obj n)).hom := by
      apply hom_ext_counit adj
      simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc, map_counit]
      rw [reassoc_of% actionHomComparison_counit adj (R.obj n) d,
        MonoidalLeftAction.whiskerLeft_actionHomLeft]
      simp only [Category.assoc, Iso.inv_hom_id_assoc,
        ← MonoidalLeftAction.actionHomRight_comp_assoc, hj]
      rw [MonoidalLeftAction.rightUnitor_actionHom, Category.assoc]
    simp only [u₀, Category.assoc]
    rw [action_exchange_assoc, actionUnitIso_inv_naturality_assoc, action_actionHomRight]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← actionHomRight_comp]
    rw [hR1, actionHom_rightUnitor, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  · refine (congrArg (fun t => t.hom ((χ.app _).hom f)) (hψ m n).symm).trans ?_
    rw [hχ]
    refine (congrArg (fun t => t.hom x₀) (ψ.naturality f)).trans ?_
    change (ψ.app w).hom x₀ ≫ f = f
    rw [hψw]
    exact Category.id_comp (X := w) f

end BraidedDualizability
