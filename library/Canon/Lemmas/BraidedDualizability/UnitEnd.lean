/-
Central endomorphisms of unit objects act on Deligne–Kelly products and on composites.
-/
import Canon.Lemmas.PrTensor.DeligneKellyGenerators
import Canon.Lemmas.PrTensor.RelativeProductGenerators
import Canon.Lemmas.TensorCat.CentralUnitEnd
import Canon.PrTensor.Bimodule
import Canon.PrTensor.Cells

/-!
# Central endomorphisms of unit objects in the presentable setting

* `BraidedDualizability.isCentralUnitEnd_product`: in a product of tensor categories a pair of
  central endomorphisms of the units gives a central one.
* `BraidedDualizability.exists_natTrans_unitActMul`: a central endomorphism of the unit of the
  middle tensor category acts on a composite by a natural endomorphism of the identity.
* `BraidedDualizability.surjective_algebraMap_of_composite`: if a field extension `K` of `k`
  maps to these endomorphisms and the composite has a nonzero object whose endomorphisms are
  scalars of `k`, then `K = k`.
-/

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]

/-- In a Deligne–Kelly product of tensor categories a pair of central endomorphisms of the
unit objects gives a central endomorphism of the unit object. -/
theorem isCentralUnitEnd_product {C D E : TensCat k} (T : TensCat.Product C D E)
    {s : 𝟙_ C.carrier ⟶ 𝟙_ C.carrier} {t : 𝟙_ D.carrier ⟶ 𝟙_ D.carrier}
    (hs : IsCentralUnitEnd s) (ht : IsCentralUnitEnd t) :
    IsCentralUnitEnd (unitEndMap T.functor (Prod.mkHom s t)) := by
  intro x
  have := E.isPrTensor.locallyPresentable
  let l : 𝟭 E.carrier ⟶ 𝟭 E.carrier :=
    { app := fun x => unitLeftMul (unitEndMap T.functor (Prod.mkHom s t)) x
      naturality := fun _ _ f => (unitLeftMul_naturality _ f).symm }
  let r : 𝟭 E.carrier ⟶ 𝟭 E.carrier :=
    { app := fun x => unitRightMul (unitEndMap T.functor (Prod.mkHom s t)) x
      naturality := fun _ _ f => (unitRightMul_naturality _ f).symm }
  have h : l = r := T.isDeligneKellyProduct.natTrans_ext (isCocontinuousLinear_id k)
    (isCocontinuousLinear_id k) (fun c d => by
      change unitLeftMul (unitEndMap T.functor (Prod.mkHom s t)) (T.functor.obj (c, d)) =
        unitRightMul (unitEndMap T.functor (Prod.mkHom s t)) (T.functor.obj (c, d))
      rw [unitLeftMul_unitEndMap, unitRightMul_unitEndMap]
      congr 1
      exact Prod.ext (hs c) (ht d))
  exact congrArg (fun t => t.app x) h

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- A product takes `s - c • 𝟙` in the first factor to the image of `s` minus `c • 𝟙`. -/
theorem unitEndMap_sub_smul_left {C D E : TensCat k} (T : TensCat.Product C D E)
    (s : 𝟙_ C.carrier ⟶ 𝟙_ C.carrier) (c : k) :
    unitEndMap T.functor (Prod.mkHom (s - c • 𝟙 _) (𝟙 (𝟙_ D.carrier))) =
      unitEndMap T.functor (Prod.mkHom s (𝟙 (𝟙_ D.carrier))) - c • 𝟙 _ := by
  have hA := (T.isDeligneKellyProduct.isCocontinuousBilinear.2 (𝟙_ D.carrier)).1
  have hL := (T.isDeligneKellyProduct.isCocontinuousBilinear.2 (𝟙_ D.carrier)).2.1
  have h : T.functor.map (Prod.mkHom (s - c • 𝟙 _) (𝟙 (𝟙_ D.carrier))) =
      T.functor.map (Prod.mkHom s (𝟙 (𝟙_ D.carrier))) -
        c • 𝟙 (T.functor.obj (𝟙_ (C.carrier × D.carrier))) := by
    have h1 := ((Functor.curry.obj T.functor).flip.obj (𝟙_ D.carrier)).map_sub
      (f := s) (g := c • 𝟙 _)
    have h2 := ((Functor.curry.obj T.functor).flip.obj (𝟙_ D.carrier)).map_smul
      c (𝟙 (𝟙_ C.carrier))
    rw [h2, CategoryTheory.Functor.map_id] at h1
    exact h1
  simp only [unitEndMap, h, Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Functor.Monoidal.ε_η]

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- A product takes `t - c • 𝟙` in the second factor to the image of `t` minus `c • 𝟙`. -/
theorem unitEndMap_sub_smul_right {C D E : TensCat k} (T : TensCat.Product C D E)
    (t : 𝟙_ D.carrier ⟶ 𝟙_ D.carrier) (c : k) :
    unitEndMap T.functor (Prod.mkHom (𝟙 (𝟙_ C.carrier)) (t - c • 𝟙 _)) =
      unitEndMap T.functor (Prod.mkHom (𝟙 (𝟙_ C.carrier)) t) - c • 𝟙 _ := by
  have hA := (T.isDeligneKellyProduct.isCocontinuousBilinear.1 (𝟙_ C.carrier)).1
  have hL := (T.isDeligneKellyProduct.isCocontinuousBilinear.1 (𝟙_ C.carrier)).2.1
  have h : T.functor.map (Prod.mkHom (𝟙 (𝟙_ C.carrier)) (t - c • 𝟙 _)) =
      T.functor.map (Prod.mkHom (𝟙 (𝟙_ C.carrier)) t) -
        c • 𝟙 (T.functor.obj (𝟙_ (C.carrier × D.carrier))) := by
    have h1 := ((Functor.curry.obj T.functor).obj (𝟙_ C.carrier)).map_sub
      (f := t) (g := c • 𝟙 _)
    have h2 := ((Functor.curry.obj T.functor).obj (𝟙_ C.carrier)).map_smul
      c (𝟙 (𝟙_ D.carrier))
    rw [h2, CategoryTheory.Functor.map_id] at h1
    exact h1
  simp only [unitEndMap, h, Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Functor.Monoidal.ε_η]

variable {A B C : TensCat k} {M : BimodCatB A B} {N : BimodCatB B C} {Q : BimodCatB A C}

/-- A central endomorphism of the unit of the middle tensor category acts on a composite by a
natural endomorphism of the identity functor, with component at `m ⊠ n` its action on `m`. -/
theorem exists_natTrans_unitActMul (Z : BimodCatB.Composite M N Q)
    {r : 𝟙_ B.carrier ⟶ 𝟙_ B.carrier} (hr : IsCentralUnitEnd r) :
    ∃ θ : 𝟭 Q.carrier ⟶ 𝟭 Q.carrier, ∀ (m : M.carrier) (n : N.carrier),
      θ.app ((Z.functor.functor.obj m).obj n) =
        (Z.functor.functor.map (unitActMul r m)).app n := by
  have := Q.isLocallyPresentable
  refine Z.isRelativeDeligneKellyProduct.exists_natTrans_balanced (isCocontinuousLinear_id k)
    (isCocontinuousLinear_id k) (fun m n => (Z.functor.functor.map (unitActMul r m)).app n)
    ?_ ?_ ?_
  · intro m n n' g
    exact (Z.functor.functor.map (unitActMul r m)).naturality g
  · intro m m' f n
    change (Z.functor.functor.map f).app n ≫ _ = _ ≫ (Z.functor.functor.map f).app n
    rw [← NatTrans.comp_app, ← Functor.map_comp, ← NatTrans.comp_app, ← Functor.map_comp,
      unitActMul_naturality]
  · intro m c n
    have h := Z.functor.balancing_naturality (unitActMul r m) (𝟙 c) (𝟙 n)
    rw [MonoidalRightAction.actionHom_id, ← hr.unitActMul_actionObj] at h
    change (Z.functor.balancing m c n).hom ≫
        (Z.functor.functor.map (unitActMul r m)).app (c ⊙ₗ n) =
      (Z.functor.functor.map (unitActMul r (m ⊙ᵣ c))).app n ≫ (Z.functor.balancing m c n).hom
    simpa using h.symm

/-- If a field extension `K` of `k` maps to the central endomorphisms of the unit of the middle
tensor category of a composite, compatibly with products and scalars, and the composite has a
nonzero object with only scalar endomorphisms, then `K = k`. -/
theorem surjective_algebraMap_of_composite (Z : BimodCatB.Composite M N Q) {K : Type*} [Field K]
    [Algebra k K] (ι : K → (𝟙_ B.carrier ⟶ 𝟙_ B.carrier)) (hι : ∀ a, IsCentralUnitEnd (ι a))
    (h1 : ι 1 = 𝟙 _) (hmul : ∀ a a', ι (a * a') = ι a ≫ ι a')
    (hsub : ∀ (a : K) (c : k), ι (a - algebraMap k K c) = ι a - c • 𝟙 _) {z : Q.carrier}
    (hz : ∀ f : z ⟶ z, ∃ c : k, f = c • 𝟙 z) (hz0 : 𝟙 z ≠ 0) :
    Function.Surjective (algebraMap k K) := by
  intro a
  obtain ⟨θ, hθ⟩ := exists_natTrans_unitActMul Z (hι a)
  obtain ⟨c, hc⟩ := hz (θ.app z)
  refine ⟨c, ?_⟩
  by_contra hne
  have ha' : a - algebraMap k K c ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  obtain ⟨θ', hθ'⟩ := exists_natTrans_unitActMul Z (hι (a - algebraMap k K c)⁻¹)
  have := Q.isLocallyPresentable
  have hψ : (θ - c • 𝟙 (𝟭 Q.carrier)) ≫ θ' = 𝟙 (𝟭 Q.carrier) :=
    Z.isRelativeDeligneKellyProduct.natTrans_ext_balanced (isCocontinuousLinear_id k)
      (isCocontinuousLinear_id k) (fun m n => by
      have hA := (Z.isRelativeDeligneKellyProduct.isCocontinuousBilinear.2 n).1
      have hL := (Z.isRelativeDeligneKellyProduct.isCocontinuousBilinear.2 n).2.1
      have hA' := (M.rightAction_bilinear.2 m).1
      have hL' := (M.rightAction_bilinear.2 m).2.1
      have e1 : (Z.functor.functor.map (unitActMul (ι a) m)).app n - c • 𝟙 _ =
          (Z.functor.functor.map (unitActMul (ι (a - algebraMap k K c)) m)).app n := by
        have h1 := (Z.functor.functor.flip.obj n).map_sub (f := unitActMul (ι a) m)
          (g := c • 𝟙 m)
        have h2 := (Z.functor.functor.flip.obj n).map_smul c (𝟙 m)
        rw [h2, CategoryTheory.Functor.map_id] at h1
        rw [hsub, unitActMul_sub_smul]
        exact h1.symm
      have e2 : (Z.functor.functor.map (unitActMul (ι (a - algebraMap k K c)) m)).app n ≫
          (Z.functor.functor.map (unitActMul (ι (a - algebraMap k K c)⁻¹) m)).app n = 𝟙 _ := by
        rw [← NatTrans.comp_app, ← Functor.map_comp, ← unitActMul_comp, ← hmul,
          mul_inv_cancel₀ ha', h1, unitActMul_id, CategoryTheory.Functor.map_id]
        rfl
      simp only [NatTrans.comp_app, NatTrans.app_sub, NatTrans.app_smul, NatTrans.id_app,
        hθ, hθ']
      exact (congrArg (fun t => t ≫ _) e1).trans e2)
  apply hz0
  have h := congrArg (fun t => t.app z) hψ
  simp only [NatTrans.comp_app, NatTrans.app_sub, NatTrans.app_smul, NatTrans.id_app,
    Functor.id_obj, hc, sub_self, Limits.zero_comp] at h
  exact h.symm

end BraidedDualizability
