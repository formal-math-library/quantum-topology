import Canon.AlgebraicGeometry.RanSpace.Crystal.BaseChange
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Base change of a module category with generators

Let the monoidal categories `𝒞` and `𝒞'` act on `ℳ` and `ℳ'`. If every object of `ℳ` is a coproduct
`∐ cᵢ ⊙ dᵢ` for fixed objects `dᵢ`, naturally and linearly, then a linear functor on `ℳ` is
determined by its values at the `dᵢ`. So a functor `F : ℳ ⥤ ℳ'` linear along `G : 𝒞 ⥤ 𝒞'` is a base
change if the objects `F(dᵢ)` generate `ℳ'` in the same way.

## Main results

* `ComplementaryLemmas.ModuleAction.exists_coproduct`: the coproduct of linear functors is linear.
* `ComplementaryLemmas.ModuleAction.isBaseChange_of_generators`: the criterion for a base change.
-/

universe v u

open CategoryTheory Limits MonoidalCategory

namespace ComplementaryLemmas.ModuleAction

open AlgebraicGeometry MonoidalLeftAction Functor.LaxMonoidal

section Coproduct

variable {𝒞 ℳ 𝒩 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] [Category.{v} ℳ] [Category.{v} 𝒩]
  {A : MonoidalLeftAction 𝒞 ℳ} {B : MonoidalLeftAction 𝒞 𝒩}

omit [MonoidalCategory 𝒞] in
/-- The coproduct of functors that preserve colimits preserves colimits. -/
theorem preservesColimits_sigma [HasColimits 𝒩] {I : Type v} (K : I → ℳ ⥤ 𝒩)
    (hK : ∀ i, PreservesColimits (K i)) : PreservesColimits (∐ K) := by
  have : PreservesColimits (Discrete.functor K).flip :=
    preservesColimits_of_evaluation _ fun i => hK i.as
  exact preservesColimits_of_natIso (colimitIsoFlipCompColim (Discrete.functor K)).symm

/-- The coproduct of linear functors is linear. -/
theorem exists_coproduct (hB : IsCocomplete B) {I : Type v} (K : I → ℳ ⥤ 𝒩)
    (k : ∀ i, (𝟭 𝒞).prod (K i) ⋙ leftActionFunctor B ≅ leftActionFunctor A ⋙ K i)
    (hK : ∀ i, IsLinear (𝟭 𝒞) A B (K i) (k i)) :
    ∃ (L : ℳ ⥤ 𝒩) (l : (𝟭 𝒞).prod L ⋙ leftActionFunctor B ≅ leftActionFunctor A ⋙ L)
      (ι : ∀ i, K i ⟶ L), IsLinear (𝟭 𝒞) A B L l ∧ (∀ i, IsLinearMap (k i) l (ι i)) ∧
        ∀ c, Nonempty (IsColimit (Cofan.mk (L.obj c) fun i => (ι i).app c)) := by
  have := hB.hasColimits
  have hι (c : ℳ) : IsColimit (Cofan.mk ((∐ K).obj c) fun i => (Sigma.ι K i).app c) :=
    isColimitCofanMkObjOfIsColimit ((evaluation _ _).obj c) _ _ (coproductIsCoproduct K)
  have hι' (M : 𝒞) (c : ℳ) : IsColimit (Cofan.mk (M ⊙ₗ (∐ K).obj c)
      fun i => M ⊴ₗ (Sigma.ι K i).app c) :=
    have := hB.preservesColimits_actionLeft M
    isColimitCofanMkObjOfIsColimit (actionLeft 𝒩 M) _ _ (hι c)
  let e (M : 𝒞) (c : ℳ) : M ⊙ₗ (∐ K).obj c ≅ (∐ K).obj (M ⊙ₗ c) :=
    (hι' M c).coconePointsIsoOfNatIso (hι (M ⊙ₗ c)) (Discrete.natIso fun i => lineator (k i.as) M c)
  have he (M : 𝒞) (c : ℳ) (i : I) : M ⊴ₗ (Sigma.ι K i).app c ≫ (e M c).hom =
      (lineator (k i) M c).hom ≫ (Sigma.ι K i).app (M ⊙ₗ c) :=
    (hι' M c).comp_coconePointsIsoOfNatIso_hom (hι (M ⊙ₗ c)) _ ⟨i⟩
  refine ⟨∐ K, NatIso.ofComponents (fun X => e X.1 X.2) fun {X X'} f => ?_, Sigma.ι K,
    ⟨preservesColimits_sigma K fun i => (hK i).preservesColimits, fun c => ?_, fun M N c => ?_⟩,
    fun i M c => he M c i, fun c => ⟨hι c⟩⟩
  · refine Cofan.IsColimit.hom_ext (hι' X.1 X.2) _ _ fun i => ?_
    change X.1 ⊴ₗ (Sigma.ι K i).app X.2 ≫
      (f.1 ⊵ₗ (∐ K).obj X.2 ≫ X'.1 ⊴ₗ (∐ K).map f.2) ≫ (e X'.1 X'.2).hom =
      X.1 ⊴ₗ (Sigma.ι K i).app X.2 ≫ (e X.1 X.2).hom ≫ (∐ K).map (f.1 ⊵ₗ X.2 ≫ X'.1 ⊴ₗ f.2)
    have h1 : f.1 ⊵ₗ (K i).obj X.2 ≫ (lineator (k i) X'.1 X.2).hom =
      (lineator (k i) X.1 X.2).hom ≫ (K i).map (f.1 ⊵ₗ X.2) :=
      lineator_naturality_left (k i) f.1 X.2
    have h2 : X'.1 ⊴ₗ (K i).map f.2 ≫ (lineator (k i) X'.1 X'.2).hom =
      (lineator (k i) X'.1 X.2).hom ≫ (K i).map (X'.1 ⊴ₗ f.2) :=
      lineator_naturality_right (k i) X'.1 f.2
    rw [Category.assoc, action_exchange_assoc, ← actionHomRight_comp_assoc,
      ← (Sigma.ι K i).naturality, actionHomRight_comp_assoc, he, reassoc_of% h2, reassoc_of% h1,
      reassoc_of% he, ← (Sigma.ι K i).naturality, Functor.map_comp, Category.assoc]
  · refine Cofan.IsColimit.hom_ext (hι' _ c) _ _ fun i => ?_
    have h1 : 𝟙 _ ⊵ₗ (K i).obj c ≫ (lineator (k i) (𝟙_ 𝒞) c).hom ≫ (K i).map (λₗ c).hom =
      (λₗ ((K i).obj c)).hom := (hK i).unit c
    change 𝟙_ 𝒞 ⊴ₗ (Sigma.ι K i).app c ≫
      𝟙 _ ⊵ₗ (∐ K).obj c ≫ (e (𝟙_ 𝒞) c).hom ≫ (∐ K).map (λₗ c).hom =
        𝟙_ 𝒞 ⊴ₗ (Sigma.ι K i).app c ≫ (λₗ ((∐ K).obj c)).hom
    rw [id_actionHomLeft, Category.id_comp] at h1 ⊢
    rw [reassoc_of% he, ← (Sigma.ι K i).naturality, reassoc_of% h1, actionUnitIso_hom_naturality]
  · refine Cofan.IsColimit.hom_ext (hι' (M ⊗ N) c) _ _ fun i => ?_
    have h1 : 𝟙 _ ⊵ₗ (K i).obj c ≫ (lineator (k i) (M ⊗ N) c).hom ≫ (K i).map (αₗ M N c).hom =
      (αₗ M N ((K i).obj c)).hom ≫ M ⊴ₗ (lineator (k i) N c).hom ≫
        (lineator (k i) M (N ⊙ₗ c)).hom := (hK i).assoc M N c
    change (M ⊗ N) ⊴ₗ (Sigma.ι K i).app c ≫
      𝟙 _ ⊵ₗ (∐ K).obj c ≫ (e (M ⊗ N) c).hom ≫ (∐ K).map (αₗ M N c).hom =
        (M ⊗ N) ⊴ₗ (Sigma.ι K i).app c ≫
          (αₗ M N ((∐ K).obj c)).hom ≫ M ⊴ₗ (e N c).hom ≫ (e M (N ⊙ₗ c)).hom
    rw [id_actionHomLeft, Category.id_comp] at h1 ⊢
    rw [reassoc_of% he, ← (Sigma.ι K i).naturality, reassoc_of% h1, tensor_actionHomRight,
      Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← actionHomRight_comp_assoc, he,
      actionHomRight_comp_assoc, he]

/-- The isomorphism `M ⊗ K(c) ≅ K(M ⊙ c)` by which a functor `K : ℳ ⥤ 𝒞` commutes with the
actions. -/
def coeffIso {K : ℳ ⥤ 𝒞} (k : (𝟭 𝒞).prod K ⋙ leftActionFunctor (selfLeftAction 𝒞) ≅
    leftActionFunctor A ⋙ K) (M : 𝒞) (c : ℳ) : M ⊗ K.obj c ≅ K.obj (M ⊙ₗ c) :=
  lineator k M c

/-- Linear functors `Kᵢ : ℳ ⥤ 𝒞` and objects `nᵢ` of `𝒩` give a linear functor `∐ Kᵢ ⊙ nᵢ`. -/
theorem exists_coproduct_free (hB : IsCocomplete B) {I : Type v} (K : I → ℳ ⥤ 𝒞)
    (k : ∀ i, (𝟭 𝒞).prod (K i) ⋙ leftActionFunctor (selfLeftAction 𝒞) ≅ leftActionFunctor A ⋙ K i)
    (hK : ∀ i, IsLinear (𝟭 𝒞) A (selfLeftAction 𝒞) (K i) (k i)) (n : I → 𝒩) :
    ∃ (L : ℳ ⥤ 𝒩) (l : (𝟭 𝒞).prod L ⋙ leftActionFunctor B ≅ leftActionFunctor A ⋙ L)
      (ι : ∀ i c, (K i).obj c ⊙ₗ n i ⟶ L.obj c), IsLinear (𝟭 𝒞) A B L l ∧
      (∀ i {c c' : ℳ} (f : c ⟶ c'), ι i c ≫ L.map f = (K i).map f ⊵ₗ n i ≫ ι i c') ∧
      (∀ i M c, M ⊴ₗ ι i c ≫ (lineator l M c).hom =
        (αₗ M ((K i).obj c) (n i)).inv ≫ (coeffIso (k i) M c).hom ⊵ₗ n i ≫ ι i (M ⊙ₗ c)) ∧
      ∀ c, Nonempty (IsColimit (Cofan.mk (L.obj c) fun i => ι i c)) := by
  obtain ⟨L, l, ι, hL, hι, hc⟩ := exists_coproduct hB (fun i => K i ⋙ actionRight (C := 𝒞) (n i))
    (fun i => compLineator (G := 𝟭 𝒞) (G' := 𝟭 𝒞) (k i) (freeLineator B (n i)))
    fun i => (hK i).comp (isLinear_freeLineator B hB (n i))
  exact ⟨L, l, fun i => (ι i).app, hL, fun i _ _ f => ((ι i).naturality f).symm,
    fun i M c => (hι i M c).trans (Category.assoc _ _ _), hc⟩

end Coproduct

/-- Objects `d i` of a category `ℳ` on which `𝒞` acts, with linear functors `c ↦ cᵢ` to `𝒞` such
that every object `c` is the coproduct of the `cᵢ ⊙ d i`, naturally and linearly in `c`. -/
structure Generators {𝒞 ℳ : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] [Category.{v} ℳ]
    (A : MonoidalLeftAction 𝒞 ℳ) {I : Type v} (d : I → ℳ) where
  /-- The functor `c ↦ cᵢ`. -/
  coeff (i : I) : ℳ ⥤ 𝒞
  /-- The functor `c ↦ cᵢ` commutes with the action. -/
  coeffLin (i : I) : (𝟭 𝒞).prod (coeff i) ⋙ leftActionFunctor (selfLeftAction 𝒞) ≅
    leftActionFunctor A ⋙ coeff i
  isLinear (i : I) : IsLinear (𝟭 𝒞) A (selfLeftAction 𝒞) (coeff i) (coeffLin i)
  /-- The map `cᵢ ⊙ d i ⟶ c`. -/
  inj (i : I) (c : ℳ) : (coeff i).obj c ⊙ₗ d i ⟶ c
  inj_naturality (i : I) {c c' : ℳ} (f : c ⟶ c') :
    (coeff i).map f ⊵ₗ d i ≫ inj i c' = inj i c ≫ f
  inj_linear (i : I) (M : 𝒞) (c : ℳ) : M ⊴ₗ inj i c = (αₗ M ((coeff i).obj c) (d i)).inv ≫
    (coeffIso (coeffLin i) M c).hom ⊵ₗ d i ≫ inj i (M ⊙ₗ c)
  isColimit (c : ℳ) : Nonempty (IsColimit (Cofan.mk c fun i => inj i c))

section BaseChange

variable {𝒞 𝒞' ℳ ℳ' : Type u} [Category.{v} 𝒞] [Category.{v} 𝒞'] [MonoidalCategory 𝒞]
  [MonoidalCategory 𝒞'] [Category.{v} ℳ] [Category.{v} ℳ'] {G : 𝒞 ⥤ 𝒞'}
  {A : MonoidalLeftAction 𝒞 ℳ} {A' : MonoidalLeftAction 𝒞' ℳ'} {F : ℳ ⥤ ℳ'}
  (e : G.prod F ⋙ leftActionFunctor A' ≅ leftActionFunctor A ⋙ F) {I : Type v} {d : I → ℳ}
  (b : Generators A d) (b' : Generators A' fun i => F.obj (d i))
  (θ : ∀ i c, (b'.coeff i).obj (F.obj c) ≅ G.obj ((b.coeff i).obj c))

include θ in
/-- If the `F(dᵢ)` generate `ℳ'`, then a linear transformation between linear functors on `ℳ'` is
determined by its values at the objects `F(c)`, and these may be prescribed. -/
theorem existsUnique_map (hinj : ∀ i c, b'.inj i (F.obj c) = (θ i c).hom ⊵ₗ F.obj (d i) ≫
      (lineator e ((b.coeff i).obj c) (d i)).hom ≫ F.map (b.inj i c))
    {𝒩 : Type u} [Category.{v} 𝒩] {B : MonoidalLeftAction 𝒞' 𝒩} (hB : IsCocomplete B)
    {H K : ℳ' ⥤ 𝒩} {h : (𝟭 𝒞').prod H ⋙ leftActionFunctor B ≅ leftActionFunctor A' ⋙ H}
    {k : (𝟭 𝒞').prod K ⋙ leftActionFunctor B ≅ leftActionFunctor A' ⋙ K}
    (hH : IsLinear (𝟭 𝒞') A' B H h) (hK : IsLinear (𝟭 𝒞') A' B K k) (σ : F ⋙ H ⟶ F ⋙ K)
    (hσ : IsLinearMap (G := G) (compLineator e h) (compLineator e k) σ) :
    ∃! τ : H ⟶ K, IsLinearMap h k τ ∧ Functor.whiskerLeft F τ = σ := by
  have := hH.preservesColimits
  let s (c : ℳ) : H.obj (F.obj c) ⟶ K.obj (F.obj c) := σ.app c
  have hs {c c' : ℳ} (f : c ⟶ c') : H.map (F.map f) ≫ s c' = s c ≫ K.map (F.map f) :=
    σ.naturality f
  have hs' (M : 𝒞) (c : ℳ) : G.obj M ⊴ₗ s c ≫ (lineator k (G.obj M) (F.obj c)).hom ≫
      K.map (lineator e M c).hom = ((lineator h (G.obj M) (F.obj c)).hom ≫
        H.map (lineator e M c).hom) ≫ s (M ⊙ₗ c) := hσ M c
  let ω (N : 𝒞') (c : ℳ) : H.obj (N ⊙ₗ F.obj c) ⟶ K.obj (N ⊙ₗ F.obj c) :=
    (lineator h N (F.obj c)).inv ≫ N ⊴ₗ s c ≫ (lineator k N (F.obj c)).hom
  have hω {N N' : 𝒞'} (f : N ⟶ N') (c : ℳ) :
      H.map (f ⊵ₗ F.obj c) ≫ ω N' c = ω N c ≫ K.map (f ⊵ₗ F.obj c) := by
    have h1 : f ⊵ₗ H.obj (F.obj c) ≫ (lineator h N' (F.obj c)).hom =
      (lineator h N (F.obj c)).hom ≫ H.map (f ⊵ₗ F.obj c) := lineator_naturality_left h f _
    have h2 : f ⊵ₗ K.obj (F.obj c) ≫ (lineator k N' (F.obj c)).hom =
      (lineator k N (F.obj c)).hom ≫ K.map (f ⊵ₗ F.obj c) := lineator_naturality_left k f _
    rw [← cancel_epi (lineator h N (F.obj c)).hom, ← reassoc_of% h1]
    simp only [ω, Category.assoc, Iso.hom_inv_id_assoc, ← h2, ← action_exchange_assoc]
  have hω' (N N' : 𝒞') (c : ℳ) : N ⊴ₗ ω N' c ≫ (lineator k N (N' ⊙ₗ F.obj c)).hom ≫
      K.map (αₗ N N' (F.obj c)).inv = (lineator h N (N' ⊙ₗ F.obj c)).hom ≫
        H.map (αₗ N N' (F.obj c)).inv ≫ ω (N ⊗ N') c := by
    have h1 : 𝟙 (N ⊗ N') ⊵ₗ H.obj (F.obj c) ≫ (lineator h (N ⊗ N') (F.obj c)).hom ≫
        H.map (αₗ N N' (F.obj c)).hom = (αₗ N N' (H.obj (F.obj c))).hom ≫
          N ⊴ₗ (lineator h N' (F.obj c)).hom ≫ (lineator h N (N' ⊙ₗ F.obj c)).hom :=
      hH.assoc N N' (F.obj c)
    have h2 : 𝟙 (N ⊗ N') ⊵ₗ K.obj (F.obj c) ≫ (lineator k (N ⊗ N') (F.obj c)).hom ≫
        K.map (αₗ N N' (F.obj c)).hom = (αₗ N N' (K.obj (F.obj c))).hom ≫
          N ⊴ₗ (lineator k N' (F.obj c)).hom ≫ (lineator k N (N' ⊙ₗ F.obj c)).hom :=
      hK.assoc N N' (F.obj c)
    rw [id_actionHomLeft, Category.id_comp] at h1 h2
    rw [← cancel_epi (N ⊴ₗ (lineator h N' (F.obj c)).hom),
      ← cancel_epi (αₗ N N' (H.obj (F.obj c))).hom, ← reassoc_of% h1]
    simp only [ω, actionHomRight_comp, Category.assoc, actionHomRight_hom_inv_assoc,
      Iso.map_hom_inv_id_assoc, Iso.hom_inv_id_assoc, tensor_actionHomRight]
    rw [← reassoc_of% (Iso.inv_comp_eq _).2 h2, Iso.map_hom_inv_id, Category.comp_id]
  have hω'' (M : 𝒞) (c : ℳ) : ω (G.obj M) c ≫ K.map (lineator e M c).hom =
      H.map (lineator e M c).hom ≫ s (M ⊙ₗ c) := by
    rw [← cancel_epi (lineator h (G.obj M) (F.obj c)).hom]
    simp only [ω, Category.assoc, Iso.hom_inv_id_assoc, hs']
  have hc (c : ℳ') : IsColimit (Cofan.mk (H.obj c) fun i => H.map (b'.inj i c)) :=
    isColimitCofanMkObjOfIsColimit H _ _ (b'.isColimit c).some
  let τ (c : ℳ') : H.obj c ⟶ K.obj c :=
    Cofan.IsColimit.desc (hc c) fun i => ω ((b'.coeff i).obj c) (d i) ≫ K.map (b'.inj i c)
  have hτ (i : I) (c : ℳ') : H.map (b'.inj i c) ≫ τ c =
      ω ((b'.coeff i).obj c) (d i) ≫ K.map (b'.inj i c) := Cofan.IsColimit.fac (hc c) _ i
  refine ⟨⟨τ, fun {c c'} f => ?_⟩, ⟨fun N c => ?_, ?_⟩, ?_⟩
  · refine Cofan.IsColimit.hom_ext (hc c) _ _ fun i => ?_
    change H.map (b'.inj i c) ≫ H.map f ≫ τ c' = H.map (b'.inj i c) ≫ τ c ≫ K.map f
    rw [← H.map_comp_assoc, ← b'.inj_naturality, H.map_comp_assoc, hτ, reassoc_of% hω,
      ← K.map_comp, b'.inj_naturality, reassoc_of% hτ, K.map_comp]
  · have := hB.preservesColimits_actionLeft N
    refine Cofan.IsColimit.hom_ext (isColimitCofanMkObjOfIsColimit (actionLeft 𝒩 N) _ _
      (hc c)) _ _ fun i => ?_
    have h1 : N ⊴ₗ H.map (b'.inj i c) ≫ (lineator h N c).hom =
      (lineator h N ((b'.coeff i).obj c ⊙ₗ F.obj (d i))).hom ≫ H.map (N ⊴ₗ b'.inj i c) :=
      lineator_naturality_right h N (b'.inj i c)
    have h2 : N ⊴ₗ K.map (b'.inj i c) ≫ (lineator k N c).hom =
      (lineator k N ((b'.coeff i).obj c ⊙ₗ F.obj (d i))).hom ≫ K.map (N ⊴ₗ b'.inj i c) :=
      lineator_naturality_right k N (b'.inj i c)
    change N ⊴ₗ H.map (b'.inj i c) ≫ N ⊴ₗ τ c ≫ (lineator k N c).hom =
      N ⊴ₗ H.map (b'.inj i c) ≫ (lineator h N c).hom ≫ τ (N ⊙ₗ c)
    rw [← actionHomRight_comp_assoc, hτ, actionHomRight_comp_assoc, h2, reassoc_of% h1,
      b'.inj_linear, K.map_comp, reassoc_of% hω', K.map_comp, ← reassoc_of% hω, ← hτ,
      H.map_comp_assoc, H.map_comp_assoc]
  · ext c
    refine Cofan.IsColimit.hom_ext (hc (F.obj c)) _ _ fun i => ?_
    change H.map (b'.inj i (F.obj c)) ≫ τ (F.obj c) = H.map (b'.inj i (F.obj c)) ≫ s c
    rw [hτ, hinj, K.map_comp, ← reassoc_of% hω, K.map_comp, reassoc_of% hω'', ← hs,
      H.map_comp_assoc, H.map_comp_assoc]
  · rintro τ' ⟨hτ', hF⟩
    ext c
    refine Cofan.IsColimit.hom_ext (hc c) _ _ fun i => ?_
    have h1 : τ'.app (F.obj (d i)) = s (d i) := congrArg (fun σ => σ.app (d i)) hF
    have h2 : ω ((b'.coeff i).obj c) (d i) = τ'.app ((b'.coeff i).obj c ⊙ₗ F.obj (d i)) := by
      rw [Iso.inv_comp_eq, ← h1]
      exact hτ' _ _
    change H.map (b'.inj i c) ≫ τ'.app c = H.map (b'.inj i c) ≫ τ c
    rw [hτ, h2, τ'.naturality]

variable [G.Monoidal]
  (hθ : ∀ i {c c' : ℳ} (f : c ⟶ c'), (b'.coeff i).map (F.map f) ≫ (θ i c').hom =
    (θ i c).hom ≫ G.map ((b.coeff i).map f))
  (hθ' : ∀ i M c, G.obj M ◁ (θ i c).hom ≫ μ G M ((b.coeff i).obj c) ≫
    G.map (coeffIso (b.coeffLin i) M c).hom = (coeffIso (b'.coeffLin i) (G.obj M) (F.obj c)).hom ≫
      (b'.coeff i).map (lineator e M c).hom ≫ (θ i (M ⊙ₗ c)).hom)

include hθ hθ' in
/-- If the `dᵢ` generate `ℳ` and the `F(dᵢ)` generate `ℳ'`, then a functor `H` on `ℳ` linear along
`G` extends to the linear functor `c ↦ ∐ cᵢ ⊙ H(dᵢ)` on `ℳ'`. -/
theorem exists_extension {𝒩 : Type u} [Category.{v} 𝒩] {B : MonoidalLeftAction 𝒞' 𝒩}
    (hB : IsCocomplete B) {H : ℳ ⥤ 𝒩}
    {h : G.prod H ⋙ leftActionFunctor B ≅ leftActionFunctor A ⋙ H} (hH : IsLinear G A B H h) :
    ∃ (H' : ℳ' ⥤ 𝒩) (h' : (𝟭 𝒞').prod H' ⋙ leftActionFunctor B ≅ leftActionFunctor A' ⋙ H')
      (t : F ⋙ H' ≅ H),
      IsLinear (𝟭 𝒞') A' B H' h' ∧ IsLinearMap (G := G) (compLineator e h') h t.hom := by
  have := hH.preservesColimits
  obtain ⟨L, l, ι, hL, hι, hι', hc⟩ := exists_coproduct_free hB b'.coeff b'.coeffLin b'.isLinear
    fun i => H.obj (d i)
  have hu (c : ℳ) : IsColimit (Cofan.mk (H.obj c) fun i => H.map (b.inj i c)) :=
    isColimitCofanMkObjOfIsColimit H _ _ (b.isColimit c).some
  let t (c : ℳ) : L.obj (F.obj c) ≅ H.obj c :=
    (hc (F.obj c)).some.coconePointsIsoOfNatIso (hu c) (Discrete.natIso fun i =>
      (actionRight (C := 𝒞') (H.obj (d i.as))).mapIso (θ i.as c) ≪≫
        lineator h ((b.coeff i.as).obj c) (d i.as))
  have ht (c : ℳ) (i : I) : ι i (F.obj c) ≫ (t c).hom = (θ i c).hom ⊵ₗ H.obj (d i) ≫
      (lineator h ((b.coeff i).obj c) (d i)).hom ≫ H.map (b.inj i c) :=
    ((hc (F.obj c)).some.comp_coconePointsIsoOfNatIso_hom (hu c) _ ⟨i⟩).trans (Category.assoc _ _ _)
  refine ⟨L, l, NatIso.ofComponents t fun {c c'} f => ?_, hL, fun M c => ?_⟩
  · refine Cofan.IsColimit.hom_ext (hc (F.obj c)).some _ _ fun i => ?_
    change ι i (F.obj c) ≫ L.map (F.map f) ≫ (t c').hom = ι i (F.obj c) ≫ (t c).hom ≫ H.map f
    rw [reassoc_of% hι, ht, reassoc_of% ht, ← comp_actionHomLeft_assoc, hθ,
      comp_actionHomLeft_assoc, lineator_naturality_left_assoc, ← H.map_comp, ← H.map_comp,
      b.inj_naturality]
  · have := hB.preservesColimits_actionLeft (G.obj M)
    refine Cofan.IsColimit.hom_ext (isColimitCofanMkObjOfIsColimit (actionLeft 𝒩 (G.obj M)) _ _
      (hc (F.obj c)).some) _ _ fun i => ?_
    change G.obj M ⊴ₗ ι i (F.obj c) ≫ G.obj M ⊴ₗ (t c).hom ≫ (lineator h M c).hom =
      G.obj M ⊴ₗ ι i (F.obj c) ≫ ((lineator l (G.obj M) (F.obj c)).hom ≫
        L.map (lineator e M c).hom) ≫ (t (M ⊙ₗ c)).hom
    have h1 := (Iso.inv_comp_eq _).2 (hH.assoc M ((b.coeff i).obj c) (d i))
    rw [← actionHomRight_comp_assoc, ht, actionHomRight_comp, actionHomRight_comp, Category.assoc,
      Category.assoc, lineator_naturality_right, b.inj_linear, Category.assoc, reassoc_of% hι',
      reassoc_of% hι, ht, ← comp_actionHomLeft_assoc, ← comp_actionHomLeft_assoc,
      Category.assoc, ← hθ', comp_actionHomLeft_assoc, comp_actionHomLeft_assoc,
      whiskerLeft_actionHomLeft, lineator_naturality_left_assoc, ← reassoc_of% h1]
    simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc, Iso.map_hom_inv_id_assoc]

include hθ hθ' in
/-- A functor `F` that takes the generators `dᵢ` of `ℳ` to generators of `ℳ'`, with the coefficients
`F(c)ᵢ ≅ G(cᵢ)`, is a base change. -/
theorem isBaseChange_of_generators (hF : IsLinear G A A' F e) (hA' : IsCocomplete A')
    (hinj : ∀ i c, b'.inj i (F.obj c) = (θ i c).hom ⊵ₗ F.obj (d i) ≫
      (lineator e ((b.coeff i).obj c) (d i)).hom ≫ F.map (b.inj i c)) :
    IsBaseChange G A A' F e where
  toIsLinear := hF
  isCocomplete := hA'
  exists_extension _ hB _ _ hH := exists_extension e b b' θ hθ hθ' hB hH
  existsUnique_map _ hB _ _ _ _ hH hK σ hσ := existsUnique_map e b b' θ hinj hB hH hK σ hσ

end BaseChange

end ComplementaryLemmas.ModuleAction
