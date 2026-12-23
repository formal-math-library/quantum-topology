import Canon.AlgebraicTopology.Spectrum.Symmetric.StableModel
import Canon.AlgebraicTopology.Spectrum.Sequential

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet.SymmetricSpectrum

/-- The bimorphism `b ∘ (f ∧ A) : (X, A) → Z` of `b : (Y, A) → Z` and `f : X → Y`, levelwise
`b_{p,q} ∘ (f_p ∧ A_q)`.
See more: Schwede, Symmetric spectra, §2, unnumbered, immediately before Proposition 2.6.
Catalogue: ht-con-pushout-product-3. -/
def Bimorphism.precompLeft {X Y A Z : SymmetricSpectrum.{u}} (b : Bimorphism Y A Z)
    (f : X ⟶ Y) : Bimorphism X A Z where
  b p q k h := (Hom.app f p ▷ A.X q) ≫ b.b p q k h
  base_left p q k h := by rw [← comp_whiskerRight_assoc, Hom.base f p, b.base_left]
  base_right p q k h := by rw [whisker_exchange_assoc, b.base_right, comp_toUnit_assoc]
  equivariant p q k h γ τ := by
    rw [tensorHom_comp_whiskerRight_assoc, Hom.act f p γ, ← whiskerRight_comp_tensorHom_assoc,
      b.equivariant, Category.assoc]
  σ_right p q := by
    rw [whisker_exchange_assoc, b.σ_right, associator_inv_naturality_left_assoc,
      comp_whiskerRight, Category.assoc]
  σ_left p q := by
    have hσ : (X.σ p ▷ A.X q) ≫ (Hom.app f (p + 1) ▷ A.X q) =
        ((Hom.app f p ▷ Δ[1]) ▷ A.X q) ≫ (Y.σ p ▷ A.X q) := by
      rw [← comp_whiskerRight, Hom.σ f p, comp_whiskerRight]
    simp only [comp_whiskerRight, Category.assoc]
    rw [b.σ_left, associator_naturality_left_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, reassoc_of% hσ]

/-- The map `f ∧ A : X ∧ A → Y ∧ A`, corepresenting `i_{Y,A} ∘ (f ∧ A)`.
See more: Schwede, Symmetric spectra, §2, unnumbered, immediately before Proposition 2.6.
Catalogue: ht-con-pushout-product-3. -/
noncomputable def smashWhiskerRight {X Y : SymmetricSpectrum.{u}} (f : X ⟶ Y)
    (A : SymmetricSpectrum.{u}) [(bimorphisms X A).IsCorepresentable]
    [(bimorphisms Y A).IsCorepresentable] : smash X A ⟶ smash Y A :=
  (bimorphisms X A).corepresentableBy.homEquiv.symm ((smashBimorphism Y A).precompLeft f)

/-- The pushout product `f □ g = (Y ∧ g) ∪ (f ∧ B) : Y ∧ A ∪_{X ∧ A} X ∧ B → Y ∧ B` of
`f : X → Y` and `g : A → B`.
See more: Schwede, Symmetric spectra, §2, unnumbered, immediately before Proposition 2.6.
Catalogue: ht-con-pushout-product-3. -/
noncomputable def pushoutProduct {X Y A B : SymmetricSpectrum.{u}} (f : X ⟶ Y) (g : A ⟶ B)
    [(bimorphisms X A).IsCorepresentable] [(bimorphisms Y A).IsCorepresentable]
    [(bimorphisms X B).IsCorepresentable] [(bimorphisms Y B).IsCorepresentable]
    [HasPushout (smashWhiskerRight f A) (smashWhiskerLeft X g)] :
    pushout (smashWhiskerRight f A) (smashWhiskerLeft X g) ⟶ smash Y B :=
  pushout.desc (smashWhiskerLeft Y g) (smashWhiskerRight f B) (by
    have key : ∀ {P Q R : SymmetricSpectrum.{u}} [(bimorphisms P Q).IsCorepresentable]
        (φ : smash P Q ⟶ R) (β : Bimorphism P Q R),
        (bimorphisms P Q).corepresentableBy.homEquiv φ = β → ∀ p q k (h : p + q = k),
          (smashι P Q).b p q k h ≫ Hom.app φ k = β.b p q k h := by
      intro P Q R _ φ β hφ p q k h
      subst hφ
      exact (congrArg (fun β : Bimorphism P Q R => β.b p q k h)
        ((bimorphisms P Q).corepresentableBy.homEquiv_eq φ)).symm
    have hext : ∀ {P Q R : SymmetricSpectrum.{u}} (β β' : Bimorphism P Q R), β.b = β'.b →
        β = β' := by
      intro P Q R β β' h
      cases β; cases β'; cases h; rfl
    have hb : ∀ {P Q R S : SymmetricSpectrum.{u}} [(bimorphisms P Q).IsCorepresentable]
        (φ : smash P Q ⟶ R) (ψ : R ⟶ S) p q k (h : p + q = k),
        ((bimorphisms P Q).corepresentableBy.homEquiv (φ ≫ ψ)).b p q k h =
          ((bimorphisms P Q).corepresentableBy.homEquiv φ).b p q k h ≫ Hom.app ψ k := by
      intro P Q R S _ φ ψ p q k h
      exact (key (φ ≫ ψ) _ rfl p q k h).symm.trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ Hom.app ψ k) (key φ _ rfl p q k h)))
    apply (bimorphisms X A).corepresentableBy.homEquiv.injective
    refine hext _ _ (funext fun p => funext fun q => funext fun k => funext fun h => ?_)
    refine (hb _ _ p q k h).trans (Eq.trans ?_ (hb _ _ p q k h).symm)
    refine (congrArg (· ≫ _) (key (smashWhiskerRight f A) _ rfl p q k h).symm).trans
      (Eq.trans ?_ (congrArg (· ≫ _) (key (smashWhiskerLeft X g) _ rfl p q k h)))
    rw [key (smashWhiskerRight f A) _ (Equiv.apply_symm_apply _ _),
      key (smashWhiskerLeft X g) _ (Equiv.apply_symm_apply _ _)]
    show ((Hom.app _ p ▷ A.X q) ≫ (smashι Y A).b p q k h) ≫ _ =
      ((X.X p ◁ Hom.app _ q) ≫ (smashι X B).b p q k h) ≫ _
    rw [Category.assoc, Category.assoc, key (smashWhiskerLeft Y g) _ (Equiv.apply_symm_apply _ _),
      key (smashWhiskerRight f B) _ (Equiv.apply_symm_apply _ _)]
    show (Hom.app _ p ▷ A.X q) ≫ (Y.X p ◁ Hom.app _ q) ≫ _ =
      (X.X p ◁ Hom.app _ q) ≫ (Hom.app _ p ▷ B.X q) ≫ _
    exact (whisker_exchange_assoc _ _ _).symm)

variable [HasPushouts SymmetricSpectrum.{u}] [∀ k, (evaluation.{u} k).IsRightAdjoint]

/-- `skeletonAux X k = (F^{k-1}X, i_{k-1})`; `F^{-1}X = ∗`, and `F^kX` is the pushout of
`G_kν_k : G_kL_kX → G_kX_k` and the counit `G_kL_kX → F^{k-1}X`, with `i_k` induced by the counit
`G_kX_k → X` and `i_{k-1}`.
See more: Schwede, Symmetric spectra, Construction 5.29.
Catalogue: ht-con-skeletal-filtration-of-a-symmetric-spectrum. -/
noncomputable def skeletonAux (X : SymmetricSpectrum.{u}) (k : ℕ) :
    Σ F : SymmetricSpectrum.{u}, F ⟶ X :=
  match k with
  | 0 => ⟨trivial, fromTrivial X⟩
  | k + 1 =>
    ⟨pushout ((evaluation k).leftAdjoint.map ((evaluation k).map (skeletonAux X k).2))
        ((Adjunction.ofIsRightAdjoint (evaluation k)).counit.app (skeletonAux X k).1),
      pushout.desc ((Adjunction.ofIsRightAdjoint (evaluation k)).counit.app X) (skeletonAux X k).2
        ((Adjunction.ofIsRightAdjoint (evaluation k)).counit.naturality (skeletonAux X k).2)⟩

/-- The `k`-skeleton `F^kX` of a symmetric spectrum.
See more: Schwede, Symmetric spectra, Construction 5.29.
Catalogue: ht-con-skeletal-filtration-of-a-symmetric-spectrum. -/
noncomputable def skeleton (X : SymmetricSpectrum.{u}) (k : ℕ) : SymmetricSpectrum.{u} :=
  (skeletonAux X (k + 1)).1

/-- The morphism `i_k : F^kX → X`.
See more: Schwede, Symmetric spectra, Construction 5.29.
Catalogue: ht-con-skeletal-filtration-of-a-symmetric-spectrum. -/
noncomputable def skeletonι (X : SymmetricSpectrum.{u}) (k : ℕ) : skeleton X k ⟶ X :=
  (skeletonAux X (k + 1)).2

/-- The morphism `j_k : F^{k-1}X → F^kX` (`F^{-1}X = ∗`).
See more: Schwede, Symmetric spectra, Construction 5.29.
Catalogue: ht-con-skeletal-filtration-of-a-symmetric-spectrum. -/
noncomputable def skeletonMap (X : SymmetricSpectrum.{u}) (k : ℕ) :
    (skeletonAux X k).1 ⟶ skeleton X k :=
  pushout.inr _ _

/-- The `k`-th latching space `L_kX = (F^{k-1}X)_k`, a pointed `Σ_k`-simplicial set.
See more: Schwede, Symmetric spectra, Construction 5.29.
Catalogue: ht-con-skeletal-filtration-of-a-symmetric-spectrum. -/
noncomputable def latchingObject (X : SymmetricSpectrum.{u}) (k : ℕ) :
    Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin k)))) :=
  (evaluation k).obj (skeletonAux X k).1

/-- The latching map `ν_k : L_kX → X_k`, the `k`-th level of `i_{k-1}`.
See more: Schwede, Symmetric spectra, Construction 5.29.
Catalogue: ht-con-skeletal-filtration-of-a-symmetric-spectrum. -/
noncomputable def latchingMap (X : SymmetricSpectrum.{u}) (k : ℕ) :
    latchingObject X k ⟶ (evaluation k).obj X :=
  (evaluation k).map (skeletonAux X k).2

/-- A `K`-simplex of `map_{Σm}(L, X_{m+n})`: a map `L ∧ K₊ → X_{m+n}` killing `∗ × K` and
`Σm`-equivariant, `Σm` acting on `X_{m+n}` through `γ ↦ γ + 1`.
See more: Schwede, Symmetric spectra, Example 3.32.
Catalogue: ht-con-equivariant-function-spectrum. -/
@[ext]
structure EquivariantMap {m : ℕ} (L : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m)))))
    (X : SymmetricSpectrum.{u}) (n : ℕ) (K : SSet.{u}) where
  app : L.right.V ⊗ K ⟶ X.X (m + n)
  base : (L.hom.hom ▷ K) ≫ app = toUnit _ ≫ X.base (m + n)
  equivariant (γ : Equiv.Perm (Fin m)) :
    (L.right.ρ γ ▷ K) ≫ app = app ≫ (X.act (m + n) (Equiv.Perm.blockSum m n (γ, 1))).hom

/-- The simplicial set `map_{Σm}(L, X_{m+n})`, `j`-simplices `EquivariantMap L X n Δ[j]`.
See more: Schwede, Symmetric spectra, Example 3.32.
Catalogue: ht-con-equivariant-function-spectrum. -/
def equivariantMapping {m : ℕ} (L : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m)))))
    (X : SymmetricSpectrum.{u}) (n : ℕ) : SSet.{u} where
  obj j := EquivariantMap L X n (SSet.stdSimplex.obj j.unop)
  map θ := TypeCat.ofHom fun H =>
    { app := (L.right.V ◁ SSet.stdSimplex.map θ.unop) ≫ H.app
      base := by rw [← whisker_exchange_assoc, H.base, ← Category.assoc, comp_toUnit]
      equivariant γ := by rw [← whisker_exchange_assoc, H.equivariant, Category.assoc] }
  map_id j := ConcreteCategory.hom_ext _ _ fun H => EquivariantMap.ext <| by
    change (L.right.V ◁ SSet.stdSimplex.map (𝟙 j).unop) ≫ H.app = H.app
    rw [show SSet.stdSimplex.map (𝟙 j).unop = 𝟙 _ from CategoryTheory.Functor.map_id _ _]
    simp only [whiskerLeft_id, Category.id_comp]
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun H => EquivariantMap.ext <| by
    change (L.right.V ◁ SSet.stdSimplex.map (θ ≫ θ').unop) ≫ H.app =
      (L.right.V ◁ SSet.stdSimplex.map θ'.unop) ≫ (L.right.V ◁ SSet.stdSimplex.map θ.unop) ≫ H.app
    rw [show SSet.stdSimplex.map (θ ≫ θ').unop = SSet.stdSimplex.map θ'.unop ≫
      SSet.stdSimplex.map θ.unop from CategoryTheory.Functor.map_comp _ _ _]
    simp only [whiskerLeft_comp, Category.assoc]

/-- The equivariant function spectrum `⊳^m(L, X)`: a symmetric spectrum with
`⊳^m(L, X)_n ≅ map_{Σm}(L, X_{m+n})`, basepoint the constant map, `τ ∈ Σn` acting through `1 + τ`,
and `σ(φ, t)(l, s) = σ_{m+n}(φ(l, s), t(s))` (assembly, then `map_{Σm}(L, σ_{m+n})`).
See more: Schwede, Symmetric spectra, Example 3.32.
Catalogue: ht-con-equivariant-function-spectrum. -/
structure EquivariantFunctionSpectrum {m : ℕ}
    (L : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m))))) (X : SymmetricSpectrum.{u}) where
  obj : SymmetricSpectrum.{u}
  level (n : ℕ) : obj.X n ≅ equivariantMapping L X n
  base (n : ℕ) (j : SimplexCategoryᵒᵖ) (x : (𝟙_ SSet.{u}).obj j) :
    EquivariantMap.app ((obj.base n ≫ (level n).hom).app j x) = toUnit _ ≫ X.base (m + n)
  act (n : ℕ) (τ : Equiv.Perm (Fin n)) (j : SimplexCategoryᵒᵖ) (x : (obj.X n).obj j) :
    EquivariantMap.app ((level n).hom.app j ((obj.act n τ).hom.app j x)) =
      EquivariantMap.app ((level n).hom.app j x) ≫
        (X.act (m + n) (Equiv.Perm.blockSum m n (1, τ))).hom
  σ (n : ℕ) (j : SimplexCategoryᵒᵖ) (x : (obj.X n).obj j) (t : (Δ[1] : SSet.{u}).obj j) :
    EquivariantMap.app ((level (n + 1)).hom.app j ((obj.σ n).app j ⟨x, t⟩)) =
      lift (EquivariantMap.app ((level n).hom.app j x))
        (snd _ _ ≫ (SSet.yonedaEquiv (n := j.unop)).symm t) ≫ X.σ (m + n)

end SSet.SymmetricSpectrum

namespace SSet.SymmetricSpectrum

variable {m : ℕ} (L : Under (𝟙_ (Action SSet.{u} (Equiv.Perm (Fin m))))) (X : SymmetricSpectrum.{u})

/-- The basepoint of `map_{Σm}(L, X_{m+n})`, the constant map at the basepoint.
See more: Schwede, Symmetric spectra, Example 3.32.
Catalogue: ht-con-equivariant-function-spectrum. -/
def equivariantMappingBase (n : ℕ) : 𝟙_ SSet.{u} ⟶ equivariantMapping L X n where
  app _ := TypeCat.ofHom fun _ =>
    { app := toUnit _ ≫ X.base (m + n)
      base := comp_toUnit_assoc _ _
      equivariant γ := by rw [comp_toUnit_assoc, Category.assoc, X.act_base] }
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ =>
    EquivariantMap.ext (comp_toUnit_assoc _ _).symm

/-- `τ ∈ Σn` acting on `map_{Σm}(L, X_{m+n})` by postcomposition with `1 + τ`.
See more: Schwede, Symmetric spectra, Example 3.32.
Catalogue: ht-con-equivariant-function-spectrum. -/
def equivariantMappingAct (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    equivariantMapping L X n ⟶ equivariantMapping L X n where
  app _ := TypeCat.ofHom fun H =>
    { app := H.app ≫ (X.act (m + n) (Equiv.Perm.blockSum m n (1, τ))).hom
      base := by rw [reassoc_of% H.base, X.act_base]
      equivariant γ := by
        have hact : ∀ ρ ρ' : Equiv.Perm (Fin (m + n)),
            (X.act (m + n) ρ).hom ≫ (X.act (m + n) ρ').hom = (X.act (m + n) (ρ' * ρ)).hom := by
          intro ρ ρ'
          rw [map_mul]; rfl
        have hcomm : Equiv.Perm.blockSum m n (1, τ) * Equiv.Perm.blockSum m n (γ, 1) =
            Equiv.Perm.blockSum m n (γ, 1) * Equiv.Perm.blockSum m n (1, τ) := by
          rw [← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, one_mul, mul_one, one_mul,
            mul_one]
        rw [reassoc_of% H.equivariant γ, Category.assoc, hact, hact, hcomm] }
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ =>
    EquivariantMap.ext (Category.assoc _ _ _)

variable {L X} in
/-- The `K`-simplex `σ_{m+n} ∘ (φ, t ∘ pr₂)` of `map_{Σm}(L, X_{m+n+1})` of a `K`-simplex
`φ` of `map_{Σm}(L, X_{m+n})` and `t : K → Δ[1]`.
See more: Schwede, Symmetric spectra, Example 3.32.
Catalogue: ht-con-equivariant-function-spectrum. -/
def EquivariantMap.assemble {n : ℕ} {K : SSet.{u}} (H : EquivariantMap L X n K)
    (t : K ⟶ Δ[1]) : EquivariantMap L X (n + 1) K where
  app := lift H.app (snd _ _ ≫ t) ≫ X.σ (m + n)
  base := by
    rw [comp_lift_assoc, H.base, whiskerRight_snd_assoc, ← lift_whiskerRight, Category.assoc,
      X.σ_base, comp_toUnit_assoc]
    rfl
  equivariant γ := by
    have hσ : ∀ (a : ℕ) (ρ : Equiv.Perm (Fin a)), ((X.act a ρ).hom ▷ Δ[1]) ≫ X.σ a =
        X.σ a ≫ (X.act (a + 1) (Equiv.Perm.blockSum a 1 (ρ, 1))).hom := fun a ρ =>
      NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ =>
        X.equivariant a 1 ρ 1 k x fun _ => t)
    have hval : ∀ (a b : ℕ) (α : Equiv.Perm (Fin a)) (β : Equiv.Perm (Fin b)) (i : Fin (a + b)),
        (Equiv.Perm.blockSum a b (α, β) i : ℕ) =
          if h : (i : ℕ) < a then (α ⟨i, h⟩ : ℕ) else a + (β ⟨i - a, by omega⟩ : ℕ) := by
      intro a b α β i
      refine Fin.addCases (fun c => ?_) (fun c => ?_) i
      · simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
          MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
          Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply,
          finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
          finSumFinEquiv_apply_left, Fin.val_castAdd, c.isLt, dif_pos]
      · simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
          MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
          Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply,
          finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
          finSumFinEquiv_apply_right, Fin.val_natAdd]
        simp only [add_lt_iff_neg_left, not_lt_zero, ↓reduceDIte, add_tsub_cancel_left, Fin.eta]
    have hone : Equiv.Perm.blockSum (m + n) 1 (Equiv.Perm.blockSum m n (γ, 1), 1) =
        Equiv.Perm.blockSum m (n + 1) (γ, 1) := by
      refine Equiv.ext fun i => Fin.ext ?_
      rw [hval, hval]
      split_ifs with h1 h2 h2
      · rw [hval, dif_pos h2]
      · rw [hval, dif_neg h2]
        simp only [Equiv.Perm.one_apply]
      · omega
      · simp only [Equiv.Perm.one_apply]
        omega
    rw [comp_lift_assoc, H.equivariant, whiskerRight_snd_assoc, ← lift_whiskerRight,
      Category.assoc, hσ, hone, Category.assoc]
    rfl

/-- `σ : map_{Σm}(L, X_{m+n}) ∧ S¹ → map_{Σm}(L, X_{m+n+1})`, `(φ, t) ↦ σ_{m+n} ∘ (φ, t)`
(assembly followed by `map_{Σm}(L, σ_{m+n})`).
See more: Schwede, Symmetric spectra, Example 3.32.
Catalogue: ht-con-equivariant-function-spectrum. -/
def equivariantMappingσ (n : ℕ) :
    equivariantMapping L X n ⊗ Δ[1] ⟶ equivariantMapping L X (n + 1) where
  app j := TypeCat.ofHom fun xt => xt.1.assemble ((SSet.yonedaEquiv (n := j.unop)).symm xt.2)
  naturality j j' θ := ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => EquivariantMap.ext (by
    change lift ((L.right.V ◁ SSet.stdSimplex.map θ.unop) ≫ x.app)
        (snd _ _ ≫ SSet.yonedaEquiv.symm ((Δ[1] : SSet.{u}).map θ t)) ≫ X.σ (m + n) =
      (L.right.V ◁ SSet.stdSimplex.map θ.unop) ≫ lift x.app (snd _ _ ≫ SSet.yonedaEquiv.symm t) ≫
        X.σ (m + n)
    rw [comp_lift_assoc, whiskerLeft_snd_assoc]
    exact congrArg (fun w => lift _ (snd _ _ ≫ w) ≫ X.σ (m + n))
      (SSet.yonedaEquiv_symm_naturality_left θ.unop t).symm)

/-- The equivariant function spectrum `⊳^m(L, X)` of a pointed `Σm`-simplicial set `L` and a
symmetric spectrum `X`: level `n` is `map_{Σm}(L, X_{m+n})` (`equivariantMapping`), the basepoint
is the constant map, `τ ∈ Σn` acts through `1 + τ`, and `σ(φ, t) = σ_{m+n} ∘ (φ, t)`; the level
isomorphisms are identities.
See more: Schwede, Symmetric spectra, Example 3.32.
Catalogue: ht-con-equivariant-function-spectrum. -/
def equivariantFunctionSpectrum : EquivariantFunctionSpectrum L X where
  obj :=
    { X := equivariantMapping L X
      base := equivariantMappingBase L X
      act n :=
        { toFun := fun τ =>
            { hom := equivariantMappingAct L X n τ
              inv := equivariantMappingAct L X n τ⁻¹
              hom_inv_id := by
                have hact : ∀ ρ ρ' : Equiv.Perm (Fin (m + n)),
                    (X.act (m + n) ρ).hom ≫ (X.act (m + n) ρ').hom =
                      (X.act (m + n) (ρ' * ρ)).hom := by
                  intro ρ ρ'
                  rw [map_mul]; rfl
                have hcomp : ∀ τ τ' : Equiv.Perm (Fin n),
                    equivariantMappingAct L X n τ ≫ equivariantMappingAct L X n τ' =
                      equivariantMappingAct L X n (τ' * τ) := fun τ τ' =>
                  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun H =>
                    EquivariantMap.ext (by
                      change (H.app ≫ _) ≫ _ = H.app ≫ _
                      rw [Category.assoc, hact, ← map_mul, Prod.mk_mul_mk, one_mul]))
                have hone : equivariantMappingAct L X n 1 = 𝟙 _ :=
                  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun H =>
                    EquivariantMap.ext (by
                      change H.app ≫ (X.act (m + n) (Equiv.Perm.blockSum m n 1)).hom = H.app
                      rw [map_one, map_one]
                      exact Category.comp_id _))
                rw [hcomp, inv_mul_cancel, hone]
              inv_hom_id := by
                have hact : ∀ ρ ρ' : Equiv.Perm (Fin (m + n)),
                    (X.act (m + n) ρ).hom ≫ (X.act (m + n) ρ').hom =
                      (X.act (m + n) (ρ' * ρ)).hom := by
                  intro ρ ρ'
                  rw [map_mul]; rfl
                have hcomp : ∀ τ τ' : Equiv.Perm (Fin n),
                    equivariantMappingAct L X n τ ≫ equivariantMappingAct L X n τ' =
                      equivariantMappingAct L X n (τ' * τ) := fun τ τ' =>
                  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun H =>
                    EquivariantMap.ext (by
                      change (H.app ≫ _) ≫ _ = H.app ≫ _
                      rw [Category.assoc, hact, ← map_mul, Prod.mk_mul_mk, one_mul]))
                have hone : equivariantMappingAct L X n 1 = 𝟙 _ :=
                  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun H =>
                    EquivariantMap.ext (by
                      change H.app ≫ (X.act (m + n) (Equiv.Perm.blockSum m n 1)).hom = H.app
                      rw [map_one, map_one]
                      exact Category.comp_id _))
                rw [hcomp, mul_inv_cancel, hone] }
          map_one' := by
            have hone : equivariantMappingAct L X n 1 = 𝟙 _ :=
              NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun H =>
                EquivariantMap.ext (by
                  change H.app ≫ (X.act (m + n) (Equiv.Perm.blockSum m n 1)).hom = H.app
                  rw [map_one, map_one]
                  exact Category.comp_id _))
            exact Iso.ext hone
          map_mul' := fun τ τ' => by
            have hact : ∀ ρ ρ' : Equiv.Perm (Fin (m + n)),
                (X.act (m + n) ρ).hom ≫ (X.act (m + n) ρ').hom =
                  (X.act (m + n) (ρ' * ρ)).hom := by
              intro ρ ρ'
              rw [map_mul]; rfl
            have hcomp : ∀ τ τ' : Equiv.Perm (Fin n),
                equivariantMappingAct L X n τ ≫ equivariantMappingAct L X n τ' =
                  equivariantMappingAct L X n (τ' * τ) := fun τ τ' =>
              NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun H =>
                EquivariantMap.ext (by
                  change (H.app ≫ _) ≫ _ = H.app ≫ _
                  rw [Category.assoc, hact, ← map_mul, Prod.mk_mul_mk, one_mul]))
            exact Iso.ext (hcomp τ' τ).symm }
      act_base n τ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
        EquivariantMap.ext ((Category.assoc _ _ _).trans (congrArg _ (X.act_base _ _))))
      σ := equivariantMappingσ L X
      σ_base n := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨_, t⟩ =>
        EquivariantMap.ext (by
          change lift (toUnit _ ≫ X.base (m + n)) (snd _ _ ≫ SSet.yonedaEquiv.symm t) ≫
            X.σ (m + n) = toUnit _ ≫ X.base (m + (n + 1))
          rw [← lift_whiskerRight, Category.assoc, X.σ_base, comp_toUnit_assoc]
          rfl))
      σ_boundary n := NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ =>
        EquivariantMap.ext (by
          change lift x.app (snd _ _ ≫ SSet.yonedaEquiv.symm ((∂Δ[1]).ι.app j t)) ≫
            X.σ (m + n) = toUnit _ ≫ X.base (m + (n + 1))
          rw [← SSet.yonedaEquiv_symm_comp, ← lift_whiskerLeft_assoc, whiskerLeft_comp_assoc,
            X.σ_boundary, comp_toUnit_assoc]
          rfl))
      equivariant n p γ τ k x v := by
        have hσ : ∀ {a c : ℕ} (h : a = c) (j : SimplexCategoryᵒᵖ) (y : (X.X a).obj j)
            (t : (Δ[1] : SSet.{u}).obj j),
            (eqToHom (congrArg X.X (congrArg (· + 1) h))).app j ((X.σ a).app j ⟨y, t⟩) =
              (X.σ c).app j ⟨(eqToHom (congrArg X.X h)).app j y, t⟩ := by
          intro a c h j y t
          subst h; rfl
        have hact : ∀ {a c : ℕ} (h : a = c) (ρ : Equiv.Perm (Fin a)) (j : SimplexCategoryᵒᵖ)
            (y : (X.X a).obj j),
            (eqToHom (congrArg X.X h)).app j ((X.act a ρ).hom.app j y) =
              (X.act c ((finCongr h).permCongr ρ)).hom.app j
                ((eqToHom (congrArg X.X h)).app j y) := by
          intro a c h ρ j y
          subst h; rfl
        have hval : ∀ (a b : ℕ) (α : Equiv.Perm (Fin a)) (β : Equiv.Perm (Fin b)) (i : Fin (a + b)),
            (Equiv.Perm.blockSum a b (α, β) i : ℕ) =
              if h : (i : ℕ) < a then (α ⟨i, h⟩ : ℕ) else a + (β ⟨i - a, by omega⟩ : ℕ) := by
          intro a b α β i
          refine Fin.addCases (fun c => ?_) (fun c => ?_) i
          · simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
              MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
              Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply,
              finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
              finSumFinEquiv_apply_left, Fin.val_castAdd, c.isLt, dif_pos]
          · simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
              MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
              Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply,
              finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
              finSumFinEquiv_apply_right, Fin.val_natAdd]
            simp only [add_lt_iff_neg_left, not_lt_zero, ↓reduceDIte, add_tsub_cancel_left, Fin.eta]
        have hassoc : ∀ (a b c : ℕ) (α : Equiv.Perm (Fin a)) (β : Equiv.Perm (Fin b))
            (γ : Equiv.Perm (Fin c)),
            (finCongr (Nat.add_assoc a b c)).permCongr
                (Equiv.Perm.blockSum (a + b) c (Equiv.Perm.blockSum a b (α, β), γ)) =
              Equiv.Perm.blockSum a (b + c) (α, Equiv.Perm.blockSum b c (β, γ)) := by
          intro a b c α β γ
          refine Equiv.ext fun i => Fin.ext ?_
          simp only [Equiv.permCongr_apply, finCongr_apply, Fin.val_cast, finCongr_symm]
          rw [hval, hval]
          by_cases h1 : (i : ℕ) < a
          · have h2 : (i : ℕ) < a + b := by omega
            simp only [Fin.val_cast, h2, h1, dif_pos, hval]
          · by_cases h2 : (i : ℕ) < a + b
            · simp only [Fin.val_cast, h2, h1, dif_pos, dif_neg, not_false_eq_true, hval,
                show (i : ℕ) - a < b by omega]
            · simp only [Fin.val_cast, h2, h1, dif_neg, not_false_eq_true, hval,
                show ¬ (i : ℕ) - a < b by omega]
              have e : (i : ℕ) - (a + b) = (i : ℕ) - a - b := by omega
              simp only [e]
              omega
        have hiter : ∀ (j : SimplexCategoryᵒᵖ) (l : L.right.V.obj j)
            (s : (SSet.stdSimplex.obj k.unop).obj j) (p : ℕ)
            (x : EquivariantMap L X n (SSet.stdSimplex.obj k.unop))
            (v : Fin p → (Δ[1] : SSet.{u}).obj k),
            (SymmetricSpectrum.iterStructureMap (equivariantMappingσ L X) n k p x v).app.app j
                (l, s) =
              (eqToHom (congrArg X.X (Nat.add_assoc m n p))).app j
                (SymmetricSpectrum.iterStructureMap X.σ (m + n) j p (x.app.app j (l, s))
                  (fun i => (SSet.yonedaEquiv.symm (v i)).app j s)) := by
          intro j l s p
          induction p with
          | zero => intro _ _; rfl
          | succ p ih =>
            intro x v
            refine Eq.trans ?_ (hσ (Nat.add_assoc m n p) j _ _).symm
            exact congrArg (fun y => (X.σ (m + (n + p))).app j ⟨y, _⟩) (ih x (Fin.init v))
        exact EquivariantMap.ext (NatTrans.ext (funext fun j =>
          ConcreteCategory.hom_ext _ _ fun ⟨l, s⟩ => by
            refine (hiter j l s p _ _).trans ?_
            refine (congrArg ((eqToHom (congrArg X.X (Nat.add_assoc m n p))).app j)
              (X.equivariant (m + n) p (Equiv.Perm.blockSum m n (1, γ)) τ j (x.app.app j (l, s))
                fun i => (SSet.yonedaEquiv.symm (v i)).app j s)).trans ?_
            refine (hact (Nat.add_assoc m n p) _ j _).trans ?_
            rw [hassoc]
            exact congrArg ((X.act (m + (n + p)) _).hom.app j) (hiter j l s p x v).symm)) }
  level _ := Iso.refl _
  base _ _ _ := rfl
  act _ _ _ _ := rfl
  σ _ _ _ _ := rfl

end SSet.SymmetricSpectrum
