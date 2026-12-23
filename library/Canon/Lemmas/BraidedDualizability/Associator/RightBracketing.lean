/-
The re-bracketing functor `(m ⊠ n, x) ↦ m ⊠ (n ⊠ x)` of a triple relative Deligne–Kelly
tensor product.
-/
import Canon.Lemmas.PrTensor.BalancedFamily
import Canon.Lemmas.TensorCat.Dual.RightBracketingExistence

/-!
# The re-bracketing functor `(m ⊠ n, x) ↦ m ⊠ (n ⊠ x)` in the presentable setting

Let `bP : M × N → P` exhibit `P` as a relative Deligne–Kelly tensor product over `B`, and let
`bQ : N × K → Q` and `bY : M × Q → Y` be cocontinuous balanced functors, with `Y` locally
presentable. The functors `(m, n) ↦ m ⊠ (n ⊠ x)` extend along `bP` to a functor of two
variables `P × K → Y`, cocontinuous in each. It is balanced over `C`, since natural
isomorphisms of cocontinuous functors on `P` and equalities between them are given at the
objects `bP (m, n)`.

* `BraidedDualizability.Associator.exists_rightLift`: the extension.
* `BraidedDualizability.Associator.exists_isRightBracketing`: the balanced functor.
-/

namespace BraidedDualizability.Associator

open CategoryTheory MonoidalCategory

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

open TensorCat (BalancedFunctor BimoduleCategory RightBracketingLift IsRightBracketing)

open PrTensor (IsCocontinuousLinear IsCocontinuousBilinear IsRelativeDeligneKellyProduct)

universe u

variable {k : Type u} [Field k]
variable {A B C D : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Category.{u} B]
  [MonoidalCategory B] [Category.{u} C] [MonoidalCategory C] [Category.{u} D]
  [MonoidalCategory D]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [BimoduleCategory B C N]
variable {K : Type (u + 1)} [Category.{u} K] [Preadditive K] [Linear k K]
  [MonoidalLeftAction C K] [MonoidalRightAction D K] [BimoduleCategory C D K]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [BimoduleCategory A C P]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction B Q] [MonoidalRightAction D Q] [BimoduleCategory B D Q]
variable {Y : Type (u + 1)} [Category.{u} Y] [Preadditive Y] [Linear k Y]
  [IsLocallyPresentable.{u} Y]
variable {bP : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
  {bQ : BalancedFunctor k C N K Q}
  [∀ x : K, Functor.LeftLinear (bQ.functor.flip.obj x) B]
  [∀ n : N, Functor.RightLinear (bQ.functor.obj n) D]
  {bY : BalancedFunctor k B M Q Y}

/-- Natural families between cocontinuous linear functors on a relative Deligne–Kelly product
are equal if they are equal at the objects `bP (m, n)`. -/
private theorem eq_of_naturality (hP : IsRelativeDeligneKellyProduct k bP) {F G : P ⥤ Y}
    (hF : IsCocontinuousLinear k F) (hG : IsCocontinuousLinear k G)
    {f g : ∀ p : P, F.obj p ⟶ G.obj p}
    (hf : ∀ {p p' : P} (t : p ⟶ p'), F.map t ≫ f p' = f p ≫ G.map t)
    (hg : ∀ {p p' : P} (t : p ⟶ p'), F.map t ≫ g p' = g p ≫ G.map t)
    (h : ∀ (m : M) (n : N), f ((bP.functor.obj m).obj n) = g ((bP.functor.obj m).obj n))
    (p : P) : f p = g p := by
  let α : F ⟶ G := { app := f, naturality := fun _ _ t => hf t }
  let β : F ⟶ G := { app := g, naturality := fun _ _ t => hg t }
  obtain ⟨_, _, hE⟩ := hP
  have hY := hE Y
  have e := hY.faithful.map_injective (X := ⟨F, hF⟩) (Y := ⟨G, hG⟩)
    (a₁ := ObjectProperty.homMk α) (a₂ := ObjectProperty.homMk β) (by
      ext
      refine BalancedFunctor.Hom.ext (NatTrans.ext ?_)
      funext m
      exact NatTrans.ext (funext fun n => h m n))
  exact congrArg (fun t => t.hom.app p) e

omit [MonoidalRightAction C P] [∀ m : M, Functor.RightLinear (bP.functor.obj m) C] in
/-- The functors `(m, n) ↦ bY (m, bQ (n, x))` extend along a relative Deligne–Kelly product
`bP` to a functor of two variables that is cocontinuous and linear in each. -/
theorem exists_rightLift (hP : IsRelativeDeligneKellyProduct k bP)
    (hQc : IsCocontinuousBilinear k bQ.functor) (hYc : IsCocontinuousBilinear k bY.functor)
    (hbQ : bQ.IsBimoduleBalanced B D) :
    ∃ S : RightBracketingLift bP bQ bY, IsCocontinuousBilinear k S.G := by
  let Φ := (PrTensor.cocontinuousBalanced k B M N Y).lift (BalancedFunctor.nestRight bY hbQ)
    fun x => ⟨fun m => (hQc.2 x).comp k (hYc.1 m), fun n => hYc.2 ((bQ.functor.obj n).obj x)⟩
  obtain ⟨G, v, hG, h₁, h₂, h₃, h₄⟩ :=
    PrTensorLemmas.exists_bifunctor_balanced hP Φ fun m n => (hQc.1 n).comp k (hYc.1 m)
  exact ⟨{ G := G
           φ := v
           isRightExactLinear := fun x => (hG.1 x).isRightExactLinear
           φ_naturality_left := h₁
           φ_naturality_middle := h₂
           φ_naturality_right := h₃
           φ_balancing := h₄ }, hG⟩

section Balancing

variable {S : RightBracketingLift bP bQ bY} (hS : IsCocontinuousBilinear k S.G)
  (hP : IsRelativeDeligneKellyProduct k bP)
  (hPr : ∀ c : C, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction C P).obj c))

include hS hP hPr

/-- The balancing over `C` of the extension: natural isomorphisms with the values at the
objects `bP (m, n)` that the right lineator of `bP` and the balancing of `bQ` prescribe. -/
theorem exists_rightBalancing (hbP : bP.IsBimoduleBalanced A C)
    (hbQ : bQ.IsBimoduleBalanced B D) (γ : C) (x : K) :
    ∃ ι : ∀ p : P, (S.G.obj x).obj (p ⊙ᵣ γ) ≅ (S.G.obj (γ ⊙ₗ x)).obj p,
      (∀ {p p' : P} (f : p ⟶ p'),
        (S.G.obj x).map (f ⊵ᵣ γ) ≫ (ι p').hom = (ι p).hom ≫ (S.G.obj (γ ⊙ₗ x)).map f) ∧
      ∀ (m : M) (n : N), (ι ((bP.functor.obj m).obj n)).hom = (S.balGen γ x m n).hom := by
  obtain ⟨φ, hφ⟩ := PrTensorLemmas.exists_natIso_balanced hP ((hPr γ).comp k (hS.1 x))
    (hS.1 (γ ⊙ₗ x)) (S.balGen γ x) (fun m _ _ g => S.balGen_naturality_right γ x m g)
    (fun f n => S.balGen_naturality_left hbP γ x f n)
    (fun m β n => S.balGen_balancing hbP hbQ γ x m β n)
  exact ⟨fun p => φ.app p, fun f => φ.hom.naturality f, hφ⟩

variable (ι : ∀ (γ : C) (x : K) (p : P),
    (S.G.obj x).obj (p ⊙ᵣ γ) ≅ (S.G.obj (γ ⊙ₗ x)).obj p)
  (hnat : ∀ (γ : C) (x : K) {p p' : P} (f : p ⟶ p'),
    (S.G.obj x).map (f ⊵ᵣ γ) ≫ (ι γ x p').hom = (ι γ x p).hom ≫ (S.G.obj (γ ⊙ₗ x)).map f)
  (hι : ∀ (γ : C) (x : K) (m : M) (n : N),
    (ι γ x ((bP.functor.obj m).obj n)).hom = (S.balGen γ x m n).hom)

include hnat hι

omit [BimoduleCategory B C N] in
/-- The balancing is natural in the object of `K`. -/
theorem rightBalancing_naturality_right (γ : C) {x x' : K} (h : x ⟶ x') (p : P) :
    (S.G.map h).app (p ⊙ᵣ γ) ≫ (ι γ x' p).hom =
      (ι γ x p).hom ≫ (S.G.map (γ ⊴ₗ h)).app p := by
  refine eq_of_naturality hP ((hPr γ).comp k (hS.1 x)) (hS.1 (γ ⊙ₗ x'))
    (f := fun p => (S.G.map h).app (p ⊙ᵣ γ) ≫ (ι γ x' p).hom)
    (g := fun p => (ι γ x p).hom ≫ (S.G.map (γ ⊴ₗ h)).app p)
    (fun {p p'} f => ?_) (fun {p p'} f => ?_) (fun m n => ?_) p
  · change (S.G.obj x).map (f ⊵ᵣ γ) ≫ (S.G.map h).app (p' ⊙ᵣ γ) ≫ (ι γ x' p').hom =
      ((S.G.map h).app (p ⊙ᵣ γ) ≫ (ι γ x' p).hom) ≫ (S.G.obj (γ ⊙ₗ x')).map f
    rw [reassoc_of% ((S.G.map h).naturality (f ⊵ᵣ γ)), hnat, Category.assoc]
  · change (S.G.obj x).map (f ⊵ᵣ γ) ≫ (ι γ x p').hom ≫ (S.G.map (γ ⊴ₗ h)).app p' =
      ((ι γ x p).hom ≫ (S.G.map (γ ⊴ₗ h)).app p) ≫ (S.G.obj (γ ⊙ₗ x')).map f
    rw [reassoc_of% (hnat γ x f), (S.G.map (γ ⊴ₗ h)).naturality f, Category.assoc]
  change (S.G.map h).app ((bP.functor.obj m).obj n ⊙ᵣ γ) ≫
      (ι γ x' ((bP.functor.obj m).obj n)).hom =
    (ι γ x ((bP.functor.obj m).obj n)).hom ≫
      (S.G.map (γ ⊴ₗ h)).app ((bP.functor.obj m).obj n)
  have h1 := (S.G.map h).naturality (μᵣ (bP.functor.obj m) n γ)
  have h2 := S.φ_naturality_left h m (n ⊙ᵣ γ)
  have h3 := congrArg (bY.functor.obj m).map (bQ.balancing_naturality_right n γ h)
  have h4 := S.φ_inv_naturality_left (γ ⊴ₗ h) m n
  simp only [Functor.map_comp] at h3
  rw [hι, hι, RightBracketingLift.balGen_hom, RightBracketingLift.balGen_hom]
  simp only [Category.assoc]
  rw [← reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, h4]

omit [BimoduleCategory B C N] in
/-- The balancing is natural in the object of `C`. -/
theorem rightBalancing_naturality_middle {γ γ' : C} (g : γ ⟶ γ') (x : K) (p : P) :
    (S.G.obj x).map (p ⊴ᵣ g) ≫ (ι γ' x p).hom =
      (ι γ x p).hom ≫ (S.G.map (g ⊵ₗ x)).app p := by
  refine eq_of_naturality hP ((hPr γ).comp k (hS.1 x)) (hS.1 (γ' ⊙ₗ x))
    (f := fun p => (S.G.obj x).map (p ⊴ᵣ g) ≫ (ι γ' x p).hom)
    (g := fun p => (ι γ x p).hom ≫ (S.G.map (g ⊵ₗ x)).app p)
    (fun {p p'} f => ?_) (fun {p p'} f => ?_) (fun m n => ?_) p
  · have h1 := congrArg (S.G.obj x).map (MonoidalRightAction.action_exchange f g)
    simp only [Functor.map_comp] at h1
    change (S.G.obj x).map (f ⊵ᵣ γ) ≫ (S.G.obj x).map (p' ⊴ᵣ g) ≫ (ι γ' x p').hom =
      ((S.G.obj x).map (p ⊴ᵣ g) ≫ (ι γ' x p).hom) ≫ (S.G.obj (γ' ⊙ₗ x)).map f
    rw [← reassoc_of% h1, hnat, Category.assoc]
  · change (S.G.obj x).map (f ⊵ᵣ γ) ≫ (ι γ x p').hom ≫ (S.G.map (g ⊵ₗ x)).app p' =
      ((ι γ x p).hom ≫ (S.G.map (g ⊵ₗ x)).app p) ≫ (S.G.obj (γ' ⊙ₗ x)).map f
    rw [reassoc_of% (hnat γ x f), (S.G.map (g ⊵ₗ x)).naturality f, Category.assoc]
  change (S.G.obj x).map ((bP.functor.obj m).obj n ⊴ᵣ g) ≫
      (ι γ' x ((bP.functor.obj m).obj n)).hom =
    (ι γ x ((bP.functor.obj m).obj n)).hom ≫
      (S.G.map (g ⊵ₗ x)).app ((bP.functor.obj m).obj n)
  have h1 := congrArg (S.G.obj x).map (μᵣ_naturality_right (bP.functor.obj m) n g)
  have h2 := S.φ_naturality_right x m (n ⊴ᵣ g)
  have h3 := congrArg (bY.functor.obj m).map (bQ.balancing_naturality_middle n g x)
  have h4 := S.φ_inv_naturality_left (g ⊵ₗ x) m n
  simp only [Functor.map_comp] at h1 h3
  rw [hι, hι, RightBracketingLift.balGen_hom, RightBracketingLift.balGen_hom]
  simp only [Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, h4]

omit [BimoduleCategory B C N] in
/-- The balancing satisfies the pentagon. -/
theorem rightBalancing_pentagon (γ γ' : C) (x : K) (p : P) :
    (S.G.obj x).map (αᵣ p γ γ').hom ≫ (ι γ' x (p ⊙ᵣ γ)).hom ≫ (ι γ (γ' ⊙ₗ x) p).hom =
      (ι (γ ⊗ γ') x p).hom ≫ (S.G.map (αₗ γ γ' x).hom).app p := by
  refine eq_of_naturality hP ((hPr (γ ⊗ γ')).comp k (hS.1 x)) (hS.1 (γ ⊙ₗ γ' ⊙ₗ x))
    (f := fun p => (S.G.obj x).map (αᵣ p γ γ').hom ≫ (ι γ' x (p ⊙ᵣ γ)).hom ≫
      (ι γ (γ' ⊙ₗ x) p).hom)
    (g := fun p => (ι (γ ⊗ γ') x p).hom ≫ (S.G.map (αₗ γ γ' x).hom).app p)
    (fun {p p'} f => ?_) (fun {p p'} f => ?_) (fun m n => ?_) p
  · have h1 : f ⊵ᵣ (γ ⊗ γ') ≫ (αᵣ p' γ γ').hom = (αᵣ p γ γ').hom ≫ (f ⊵ᵣ γ) ⊵ᵣ γ' := by
      rw [MonoidalRightAction.actionHomLeft_tensor, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    have h2 := congrArg (S.G.obj x).map h1
    simp only [Functor.map_comp] at h2
    change (S.G.obj x).map (f ⊵ᵣ (γ ⊗ γ')) ≫ (S.G.obj x).map (αᵣ p' γ γ').hom ≫
        (ι γ' x (p' ⊙ᵣ γ)).hom ≫ (ι γ (γ' ⊙ₗ x) p').hom =
      ((S.G.obj x).map (αᵣ p γ γ').hom ≫ (ι γ' x (p ⊙ᵣ γ)).hom ≫ (ι γ (γ' ⊙ₗ x) p).hom) ≫
        (S.G.obj (γ ⊙ₗ γ' ⊙ₗ x)).map f
    rw [reassoc_of% h2, reassoc_of% (hnat γ' x (f ⊵ᵣ γ)), hnat γ (γ' ⊙ₗ x) f]
    simp only [Category.assoc]
  · change (S.G.obj x).map (f ⊵ᵣ (γ ⊗ γ')) ≫ (ι (γ ⊗ γ') x p').hom ≫
        (S.G.map (αₗ γ γ' x).hom).app p' =
      ((ι (γ ⊗ γ') x p).hom ≫ (S.G.map (αₗ γ γ' x).hom).app p) ≫
        (S.G.obj (γ ⊙ₗ γ' ⊙ₗ x)).map f
    rw [reassoc_of% (hnat (γ ⊗ γ') x f), (S.G.map (αₗ γ γ' x).hom).naturality f, Category.assoc]
  change (S.G.obj x).map (αᵣ ((bP.functor.obj m).obj n) γ γ').hom ≫
      (ι γ' x ((bP.functor.obj m).obj n ⊙ᵣ γ)).hom ≫
        (ι γ (γ' ⊙ₗ x) ((bP.functor.obj m).obj n)).hom =
    (ι (γ ⊗ γ') x ((bP.functor.obj m).obj n)).hom ≫
      (S.G.map (αₗ γ γ' x).hom).app ((bP.functor.obj m).obj n)
  -- the balancing at `bP (m, n) ⊙ᵣ γ`, through the lineator of `bP`
  have e1 : (ι γ' x ((bP.functor.obj m).obj n ⊙ᵣ γ)).hom =
      (S.G.obj x).map (μᵣ (bP.functor.obj m) n γ ⊵ᵣ γ') ≫ (S.balGen γ' x m (n ⊙ᵣ γ)).hom ≫
        (S.G.obj (γ' ⊙ₗ x)).map (δᵣ (bP.functor.obj m) n γ) := by
    have h := hnat γ' x (μᵣ (bP.functor.obj m) n γ)
    rw [hι] at h
    rw [reassoc_of% h, ← Functor.map_comp, Functor.RightLinear.μᵣ_comp_δᵣ,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have h1 := congrArg (S.G.obj x).map (μᵣ_associativity (bP.functor.obj m) n γ γ')
  have h2 := S.φ_naturality_right x m (αᵣ n γ γ').hom
  have h3 := congrArg (bY.functor.obj m).map (bQ.pentagon n γ γ' x)
  have h4 := S.φ_inv_naturality_left (αₗ γ γ' x).hom m n
  have h5 : (S.G.obj (γ' ⊙ₗ x)).map (δᵣ (bP.functor.obj m) n γ) ≫
      (S.G.obj (γ' ⊙ₗ x)).map (μᵣ (bP.functor.obj m) n γ) = 𝟙 _ := by
    rw [← Functor.map_comp, Functor.RightLinear.δᵣ_comp_μᵣ, CategoryTheory.Functor.map_id]
  simp only [Functor.map_comp] at h1 h3
  rw [e1, hι, hι, RightBracketingLift.balGen_hom, RightBracketingLift.balGen_hom,
    RightBracketingLift.balGen_hom]
  simp only [Category.assoc]
  rw [reassoc_of% h5, Iso.inv_hom_id_assoc, ← reassoc_of% h1, reassoc_of% h2,
    reassoc_of% h3, h4]

omit [BimoduleCategory B C N] in
/-- The balancing satisfies the triangle. -/
theorem rightBalancing_triangle (x : K) (p : P) :
    (ι (𝟙_ C) x p).hom ≫ (S.G.map (λₗ[C] x).hom).app p =
      (S.G.obj x).map (ρᵣ p).hom := by
  refine eq_of_naturality hP ((hPr (𝟙_ C)).comp k (hS.1 x)) (hS.1 x)
    (f := fun p => (ι (𝟙_ C) x p).hom ≫ (S.G.map (λₗ[C] x).hom).app p)
    (g := fun p => (S.G.obj x).map (ρᵣ p).hom)
    (fun {p p'} f => ?_) (fun {p p'} f => ?_) (fun m n => ?_) p
  · change (S.G.obj x).map (f ⊵ᵣ 𝟙_ C) ≫ (ι (𝟙_ C) x p').hom ≫
        (S.G.map (λₗ[C] x).hom).app p' =
      ((ι (𝟙_ C) x p).hom ≫ (S.G.map (λₗ[C] x).hom).app p) ≫ (S.G.obj x).map f
    rw [reassoc_of% (hnat (𝟙_ C) x f), (S.G.map (λₗ[C] x).hom).naturality f, Category.assoc]
  · change (S.G.obj x).map (f ⊵ᵣ 𝟙_ C) ≫ (S.G.obj x).map (ρᵣ p').hom =
      (S.G.obj x).map (ρᵣ p).hom ≫ (S.G.obj x).map f
    rw [← Functor.map_comp, ← Functor.map_comp,
      MonoidalRightAction.actionUnitIso_hom_naturality]
  change (ι (𝟙_ C) x ((bP.functor.obj m).obj n)).hom ≫
      (S.G.map (λₗ[C] x).hom).app ((bP.functor.obj m).obj n) =
    (S.G.obj x).map (ρᵣ ((bP.functor.obj m).obj n)).hom
  have h1 := congrArg (S.G.obj x).map (μᵣ_unitality (C := C) (bP.functor.obj m) n)
  have h2 := S.φ_naturality_right x m (ρᵣ[C] n).hom
  have h3 := congrArg (bY.functor.obj m).map (bQ.triangle n x)
  have h4 := S.φ_inv_naturality_left (λₗ[C] x).hom m n
  simp only [Functor.map_comp] at h1 h3
  rw [hι, RightBracketingLift.balGen_hom, h1]
  simp only [Category.assoc]
  rw [← h4, reassoc_of% h3, ← reassoc_of% h2, Iso.hom_inv_id, Category.comp_id]

end Balancing

/-- Existence of the re-bracketing functor in the presentable setting. Let `bP : M × N → P` be
a relative Deligne–Kelly product and `bQ : N × K → Q`, `bY : M × Q → Y` cocontinuous balanced
functors, `bP` and `bQ` of bimodule categories, with `Y` locally presentable and the right
action on `P` cocontinuous. Then a `C`-balanced functor `R : P × K → Y`, cocontinuous in each
variable, has values `m ⊠ (n ⊠ x)` at the objects `(m ⊠ n, x)`. -/
theorem exists_isRightBracketing (hP : IsRelativeDeligneKellyProduct k bP)
    (hQc : IsCocontinuousBilinear k bQ.functor) (hYc : IsCocontinuousBilinear k bY.functor)
    (hPr : ∀ c : C, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hbP : bP.IsBimoduleBalanced A C) (hbQ : bQ.IsBimoduleBalanced B D) :
    ∃ (R : BalancedFunctor k C P K Y)
      (ψ : ∀ (m : M) (n : N) (x : K), (R.functor.obj ((bP.functor.obj m).obj n)).obj x ≅
        (bY.functor.obj m).obj ((bQ.functor.obj n).obj x)),
      IsCocontinuousBilinear k R.functor ∧ IsRightBracketing bP bQ bY R ψ := by
  obtain ⟨S, hS⟩ := exists_rightLift hP hQc hYc hbQ
  choose ι hnat hι using exists_rightBalancing hS hP hPr hbP hbQ
  have hc : IsCocontinuousBilinear k S.G.flip := ⟨hS.2, hS.1⟩
  let R : BalancedFunctor k C P K Y :=
    { functor := S.G.flip
      isRightExactBilinear := hc.isRightExactBilinear
      balancing := fun p γ x => ι γ x p
      balancing_naturality := fun {p p' γ γ' x x'} f g h => by
        have h1 := rightBalancing_naturality_right hS hP hPr ι hnat hι γ' h p'
        have h2 := rightBalancing_naturality_middle hS hP hPr ι hnat hι g x p'
        have h3 := hnat γ x f
        change (S.G.obj x).map (f ⊙ᵣₘ g) ≫ (S.G.map h).app (p' ⊙ᵣ γ') ≫ (ι γ' x' p').hom =
          (ι γ x p).hom ≫ (S.G.obj (γ ⊙ₗ x)).map f ≫ (S.G.map (g ⊙ₗₘ h)).app p'
        rw [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def,
          Functor.map_comp, Functor.map_comp, NatTrans.comp_app, Category.assoc, h1,
          reassoc_of% h2, reassoc_of% h3]
      pentagon := fun p γ γ' x => rightBalancing_pentagon hS hP hPr ι hnat hι γ γ' x p
      triangle := fun p x => rightBalancing_triangle hS hP hPr ι hnat hι x p }
  refine ⟨R, fun m n x => S.φ x m n, hc, fun f n x => S.φ_naturality_middle x f n,
    fun m _ _ g x => S.φ_naturality_right x m g, fun m n _ _ h => S.φ_naturality_left h m n,
    fun m β n x => ?_, fun m n γ x => ?_⟩
  · have h1 := S.φ_balancing x m β n
    change (S.G.obj x).map (bP.balancing m β n).hom ≫ (S.φ x m (β ⊙ₗ n)).hom ≫
        (bY.functor.obj m).map (δₗ (bQ.functor.flip.obj x) β n) =
      (S.φ x (m ⊙ᵣ β) n).hom ≫ (bY.balancing m β ((bQ.functor.obj n).obj x)).hom
    have h2 : (bY.functor.obj m).map (μₗ (bQ.functor.flip.obj x) β n) ≫
        (bY.functor.obj m).map (δₗ (bQ.functor.flip.obj x) β n) = 𝟙 _ := by
      rw [← Functor.map_comp, Functor.LeftLinear.μₗ_comp_δₗ, CategoryTheory.Functor.map_id]
    rw [reassoc_of% h1, h2]
    exact congrArg (fun t => (S.φ x (m ⊙ᵣ β) n).hom ≫ t) (Category.comp_id _)
  · have h1 : (S.G.obj x).map (δᵣ (bP.functor.obj m) n γ) ≫
        (S.G.obj x).map (μᵣ (bP.functor.obj m) n γ) = 𝟙 _ := by
      rw [← Functor.map_comp, Functor.RightLinear.δᵣ_comp_μᵣ, CategoryTheory.Functor.map_id]
    change (S.G.obj x).map (δᵣ (bP.functor.obj m) n γ) ≫
        (ι γ x ((bP.functor.obj m).obj n)).hom ≫ (S.φ (γ ⊙ₗ x) m n).hom =
      (S.φ x m (n ⊙ᵣ γ)).hom ≫ (bY.functor.obj m).map (bQ.balancing n γ x).hom
    rw [hι, RightBracketingLift.balGen_hom]
    simp only [Category.assoc]
    rw [reassoc_of% h1, Iso.inv_hom_id, Category.comp_id]

end BraidedDualizability.Associator
