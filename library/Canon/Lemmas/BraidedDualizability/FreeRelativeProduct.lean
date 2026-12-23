/-
Relative Deligne–Kelly products with a module category that is free on one object.
-/
import Canon.Lemmas.PrTensor.BalancedFamily
import Canon.Lemmas.PrTensor.Bimodule
import Canon.Lemmas.PrTensor.Tensor
import Canon.TensorCat.BalancedCategory

/-!
# Relative products with a free module category of rank one

Let `C` act on `M` from the right and on `N` from the left and let `g : M` be a generator: the
functor `c ↦ g ⊙ᵣ c` is an equivalence `C ≌ M`.

* `BraidedDualizability.isEquivalence_obj_generator`: in every relative Deligne–Kelly product
  `U : M × N → Q` the functor `n ↦ U (g, n)` is an equivalence `N ≌ Q`.
-/

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]
variable {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction C M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]

omit [MonoidalCategory C] [MonoidalRightAction C M] in
/-- The inverse of a cocontinuous linear equivalence is cocontinuous and linear. -/
theorem isCocontinuousLinear_inv {R : C ⥤ M} [R.IsEquivalence]
    (hR : IsCocontinuousLinear k R) : IsCocontinuousLinear k R.inv := by
  have := hR.1
  have := hR.2.1
  have : R.asEquivalence.functor.Additive := hR.1
  have : R.asEquivalence.functor.Linear k := hR.2.1
  exact ⟨inferInstanceAs R.asEquivalence.inverse.Additive,
    inferInstanceAs (R.asEquivalence.inverse.Linear k), inferInstance⟩

/-- If `c ↦ g ⊙ᵣ c` is an equivalence from the acting category onto `M`, then `n ↦ U (g, n)` is
an equivalence from `N` onto every relative product `U` of `M` and `N`. -/
theorem isEquivalence_obj_generator {U : TensorCat.BalancedFunctor k C M N Q}
    (hU : IsRelativeDeligneKellyProduct k U) [IsLocallyPresentable.{u} N]
    (hM : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction C M))
    (hN : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction C N)) (g : M)
    [((MonoidalRightAction.curriedAction C M).flip.obj g).IsEquivalence] :
    (U.functor.obj g).IsEquivalence := by
  let R : C ⥤ M := (MonoidalRightAction.curriedAction C M).flip.obj g
  let S : M ⥤ C := R.inv
  have hS : IsCocontinuousLinear k S := isCocontinuousLinear_inv (hM.2 g)
  let ε : ∀ m : M, g ⊙ᵣ S.obj m ≅ m := fun m => R.asEquivalence.counitIso.app m
  have hε : ∀ {m m' : M} (f : m ⟶ m'), g ⊴ᵣ S.map f ≫ (ε m').hom = (ε m).hom ≫ f :=
    fun f => R.asEquivalence.counitIso.hom.naturality f
  have hε' : ∀ {m m' : M} (f : m ⟶ m'), f ≫ (ε m').inv = (ε m).inv ≫ g ⊴ᵣ S.map f := fun f => by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, hε]
  let lam : ∀ (m : M) (b : C), S.obj (m ⊙ᵣ b) ≅ S.obj m ⊗ b := fun m b =>
    R.preimageIso (ε (m ⊙ᵣ b) ≪≫ (MonoidalRightAction.actionRight M b).mapIso (ε m).symm ≪≫
      (αᵣ g (S.obj m) b).symm)
  have hlam : ∀ (m : M) (b : C), g ⊴ᵣ (lam m b).hom =
      (ε (m ⊙ᵣ b)).hom ≫ (ε m).inv ⊵ᵣ b ≫ (αᵣ g (S.obj m) b).inv := fun m b =>
    show R.map (R.preimage _) = _ from R.map_preimage _
  have hlam₁ : ∀ {m m' : M} (f : m ⟶ m') (b : C),
      S.map (f ⊵ᵣ b) ≫ (lam m' b).hom = (lam m b).hom ≫ S.map f ▷ b := by
    intro m m' f b
    apply R.map_injective
    change g ⊴ᵣ (S.map (f ⊵ᵣ b) ≫ (lam m' b).hom) = g ⊴ᵣ ((lam m b).hom ≫ S.map f ▷ b)
    simp only [MonoidalRightAction.actionHomRight_comp, hlam, reassoc_of% hε, Category.assoc,
      MonoidalRightAction.actionHomRight_whiskerRight, Iso.inv_hom_id_assoc]
    rw [← MonoidalRightAction.comp_actionHomLeft_assoc,
      ← MonoidalRightAction.comp_actionHomLeft_assoc, hε']
  have hlam₂ : ∀ (m : M) {b b' : C} (h : b ⟶ b'),
      S.map (m ⊴ᵣ h) ≫ (lam m b').hom = (lam m b).hom ≫ S.obj m ◁ h := by
    intro m b b' h
    apply R.map_injective
    change g ⊴ᵣ (S.map (m ⊴ᵣ h) ≫ (lam m b').hom) = g ⊴ᵣ ((lam m b).hom ≫ S.obj m ◁ h)
    simp only [MonoidalRightAction.actionHomRight_comp, hlam, reassoc_of% hε, Category.assoc,
      MonoidalRightAction.action_exchange_assoc]
    simp
  have hlam₃ : ∀ (m : M) (b b' : C), S.map (αᵣ m b b').hom ≫ (lam (m ⊙ᵣ b) b').hom ≫
      (lam m b).hom ▷ b' ≫ (α_ (S.obj m) b b').hom = (lam m (b ⊗ b')).hom := by
    intro m b b'
    apply R.map_injective
    change g ⊴ᵣ (S.map (αᵣ m b b').hom ≫ (lam (m ⊙ᵣ b) b').hom ≫
      (lam m b).hom ▷ b' ≫ (α_ (S.obj m) b b').hom) = g ⊴ᵣ (lam m (b ⊗ b')).hom
    simp only [MonoidalRightAction.actionHomRight_comp, hlam, reassoc_of% hε, Category.assoc,
      MonoidalRightAction.actionHomRight_whiskerRight, Iso.inv_hom_id_assoc]
    have hA := MonoidalRightAction.actionHom_associator (S.obj m) b b' g
    rw [MonoidalRightAction.actionHomLeft_tensor, ← MonoidalRightAction.comp_actionHomLeft_assoc,
      Iso.inv_hom_id_assoc, MonoidalRightAction.comp_actionHomLeft, Category.assoc, Category.assoc,
      Category.assoc]
    have hA' : ((αᵣ g (S.obj m) b).inv ⊵ᵣ b') ≫ (αᵣ g (S.obj m ⊗ b) b').inv ≫
        g ⊴ᵣ (α_ (S.obj m) b b').hom =
        (αᵣ (g ⊙ᵣ S.obj m) b b').inv ≫ (αᵣ g (S.obj m) (b ⊗ b')).inv := by
      rw [Iso.eq_inv_comp, ← cancel_mono ((αᵣ g (S.obj m) (b ⊗ b')).hom), Category.assoc,
        Category.assoc, Iso.inv_hom_id, Category.assoc, ← cancel_epi (αᵣ (g ⊙ᵣ S.obj m) b b').inv,
        Iso.inv_hom_id_assoc, ← cancel_mono ((αᵣ (g ⊙ᵣ S.obj m) b b').hom)]
      simp only [Category.assoc, Category.comp_id, Iso.inv_hom_id, hA]
      simp
    rw [hA']
  have hlam₄ : ∀ m : M, (lam m (𝟙_ C)).hom ≫ (ρ_ (S.obj m)).hom = S.map (ρᵣ m).hom := by
    intro m
    apply R.map_injective
    change g ⊴ᵣ ((lam m (𝟙_ C)).hom ≫ (ρ_ (S.obj m)).hom) = g ⊴ᵣ S.map (ρᵣ m).hom
    simp only [MonoidalRightAction.actionHomRight_comp, hlam, Category.assoc,
      MonoidalRightAction.actionHom_rightUnitor, Iso.inv_hom_id_assoc]
    rw [← cancel_mono (ε m).hom, hε]
    simp only [Category.assoc]
    rw [MonoidalRightAction.actionUnitIso_hom_naturality]
    simp
  have hΓ : IsCocontinuousBilinear k (S ⋙ MonoidalLeftAction.curriedAction C N) :=
    ⟨fun m => hN.1 (S.obj m), fun n => hS.comp k (hN.2 n)⟩
  let Γ : TensorCat.BalancedFunctor k C M N N :=
    { functor := S ⋙ MonoidalLeftAction.curriedAction C N
      isRightExactBilinear := hΓ.isRightExactBilinear k
      balancing := fun m b n =>
        ((MonoidalLeftAction.curriedAction C N).mapIso (lam m b)).app n ≪≫ αₗ (S.obj m) b n
      balancing_naturality := by
        intro m m' b b' n n' f h l
        change S.map (f ⊙ᵣₘ h) ⊵ₗ n ≫ S.obj (m' ⊙ᵣ b') ⊴ₗ l ≫ (lam m' b').hom ⊵ₗ n' ≫
            (αₗ (S.obj m') b' n').hom =
          ((lam m b).hom ⊵ₗ n ≫ (αₗ (S.obj m) b n).hom) ≫ S.map f ⊵ₗ (b ⊙ₗ n) ≫
            S.obj m' ⊴ₗ (h ⊙ₗₘ l)
        rw [← MonoidalLeftAction.action_exchange_assoc, ← MonoidalLeftAction.comp_actionHomLeft_assoc,
          MonoidalRightAction.actionHom_def, Functor.map_comp, Category.assoc, hlam₂,
          reassoc_of% hlam₁]
        simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc,
          MonoidalLeftAction.actionHom_def]
        rw [MonoidalLeftAction.action_exchange_assoc, MonoidalLeftAction.action_exchange_assoc]
        simp [← MonoidalLeftAction.actionHomRight_comp,
          MonoidalLeftAction.action_exchange]
      pentagon := by
        intro m b b' n
        change S.map (αᵣ m b b').hom ⊵ₗ n ≫
            ((lam (m ⊙ᵣ b) b').hom ⊵ₗ n ≫ (αₗ (S.obj (m ⊙ᵣ b)) b' n).hom) ≫
              (lam m b).hom ⊵ₗ (b' ⊙ₗ n) ≫ (αₗ (S.obj m) b (b' ⊙ₗ n)).hom =
          ((lam m (b ⊗ b')).hom ⊵ₗ n ≫ (αₗ (S.obj m) (b ⊗ b') n).hom) ≫
            S.obj m ⊴ₗ (αₗ b b' n).hom
        rw [← hlam₃]
        simp
      triangle := by
        intro m n
        change ((lam m (𝟙_ C)).hom ⊵ₗ n ≫ (αₗ (S.obj m) (𝟙_ C) n).hom) ≫
          S.obj m ⊴ₗ (λₗ n).hom = S.map (ρᵣ m).hom ⊵ₗ n
        rw [← hlam₄]
        simp }
  obtain ⟨G, hG, ⟨φ⟩⟩ := hU.exists_factorization Γ hΓ
  have := hU.isLocallyPresentable
  let L : N ⥤ Q := U.functor.obj g
  have hL : IsCocontinuousLinear k L := hU.isCocontinuousBilinear.1 g
  let ψ : ∀ m n, G.obj ((U.functor.obj m).obj n) ≅ S.obj m ⊙ₗ n := fun m n =>
    ((TensorCat.BalancedFunctor.functorIso φ).app m).app n
  have hψ₁ : ∀ (m : M) {n n' : N} (h : n ⟶ n'), G.map ((U.functor.obj m).map h) ≫ (ψ m n').hom =
      (ψ m n).hom ≫ S.obj m ⊴ₗ h := fun m _ _ h => (φ.hom.natTrans.app m).naturality h
  have hψ₂ : ∀ {m m' : M} (f : m ⟶ m') (n : N), G.map ((U.functor.map f).app n) ≫ (ψ m' n).hom =
      (ψ m n).hom ≫ S.map f ⊵ₗ n := fun f n =>
    congrArg (fun t => t.app n) (φ.hom.natTrans.naturality f)
  have hψ₃ : ∀ (m : M) (b : C) (n : N), G.map (U.balancing m b n).hom ≫ (ψ m (b ⊙ₗ n)).hom =
      (ψ (m ⊙ᵣ b) n).hom ≫ (lam m b).hom ⊵ₗ n ≫ (αₗ (S.obj m) b n).hom := fun m b n =>
    φ.hom.comm m b n
  let u : S.obj g ≅ 𝟙_ C := R.preimageIso (ε g ≪≫ (ρᵣ g).symm)
  let η : L ⋙ G ≅ 𝟭 N := NatIso.ofComponents
    (fun n => ψ g n ≪≫ ((MonoidalLeftAction.curriedAction C N).mapIso u).app n ≪≫ λₗ n)
    fun {n n'} h => by
      change G.map ((U.functor.obj g).map h) ≫ (ψ g n').hom ≫ u.hom ⊵ₗ n' ≫ (λₗ n').hom =
        ((ψ g n).hom ≫ u.hom ⊵ₗ n ≫ (λₗ n).hom) ≫ h
      rw [reassoc_of% hψ₁, MonoidalLeftAction.action_exchange_assoc]
      simp
  let β : ∀ m n, (U.functor.obj g).obj (S.obj m ⊙ₗ n) ≅ (U.functor.obj m).obj n := fun m n =>
    (U.balancing g (S.obj m) n).symm ≪≫ (U.functor.mapIso (ε m)).app n
  let θ : ∀ m n, (G ⋙ L).obj ((U.functor.obj m).obj n) ≅ (𝟭 Q).obj ((U.functor.obj m).obj n) :=
    fun m n => L.mapIso (ψ m n) ≪≫ β m n
  have bn₂ : ∀ {c c' : C} (h : c ⟶ c') (n : N),
      (U.functor.map (g ⊴ᵣ h)).app n ≫ (U.balancing g c' n).hom =
        (U.balancing g c n).hom ≫ (U.functor.obj g).map (h ⊵ₗ n) := fun h n => by
    simpa using U.balancing_naturality (𝟙 g) h (𝟙 n)
  have bn₃ : ∀ (x : M) (c : C) {n n' : N} (h : n ⟶ n'),
      (U.functor.obj (x ⊙ᵣ c)).map h ≫ (U.balancing x c n').hom =
        (U.balancing x c n).hom ≫ (U.functor.obj x).map (c ⊴ₗ h) := fun x c _ _ h => by
    simpa using U.balancing_naturality (𝟙 x) (𝟙 c) h
  have bn₁ : ∀ {x x' : M} (f : x ⟶ x') (c : C) (n : N),
      (U.functor.map (f ⊵ᵣ c)).app n ≫ (U.balancing x' c n).hom =
        (U.balancing x c n).hom ≫ (U.functor.map f).app (c ⊙ₗ n) := fun f c n => by
    simpa using U.balancing_naturality f (𝟙 c) (𝟙 n)
  have mc : ∀ {x y : M} (p : x ⟶ y) {z : M} (q : y ⟶ z) (n : N),
      (U.functor.map (p ≫ q)).app n = (U.functor.map p).app n ≫ (U.functor.map q).app n :=
    fun p _ q n => by rw [U.functor.map_comp, NatTrans.comp_app]
  have hβ₁ : ∀ (m : M) {n n' : N} (h : n ⟶ n'), L.map (S.obj m ⊴ₗ h) ≫ (β m n').hom =
      (β m n).hom ≫ (U.functor.obj m).map h := by
    intro m n n' h
    simp only [β, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.mapIso_hom]
    rw [← cancel_epi (U.balancing g (S.obj m) n).hom, ← reassoc_of% (bn₃ g (S.obj m) h)]
    simp
  have hβ₂ : ∀ {m m' : M} (f : m ⟶ m') (n : N), L.map (S.map f ⊵ₗ n) ≫ (β m' n).hom =
      (β m n).hom ≫ (U.functor.map f).app n := by
    intro m m' f n
    simp only [β, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.mapIso_hom]
    rw [← cancel_epi (U.balancing g (S.obj m) n).hom, ← reassoc_of% (bn₂ (S.map f) n)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← mc, hε]
  have hβ₃ : ∀ (m : M) (b : C) (n : N),
      L.map ((lam m b).hom ⊵ₗ n ≫ (αₗ (S.obj m) b n).hom) ≫ (β m (b ⊙ₗ n)).hom =
        (β (m ⊙ᵣ b) n).hom ≫ (U.balancing m b n).hom := by
    intro m b n
    have h : (U.balancing g (S.obj (m ⊙ᵣ b)) n).hom ≫
        (U.functor.obj g).map ((lam m b).hom ⊵ₗ n ≫ (αₗ (S.obj m) b n).hom) =
        ((U.functor.map (g ⊴ᵣ (lam m b).hom)).app n ≫
          (U.functor.map (αᵣ g (S.obj m) b).hom).app n ≫
            (U.balancing (g ⊙ᵣ S.obj m) b n).hom) ≫
          (U.balancing g (S.obj m) (b ⊙ₗ n)).hom := by
      rw [Functor.map_comp, ← reassoc_of% (bn₂ (lam m b).hom n), ← U.pentagon g (S.obj m) b n]
      simp only [Category.assoc]
    simp only [β, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
    rw [← cancel_epi (U.balancing g (S.obj (m ⊙ᵣ b)) n).hom, reassoc_of% h]
    simp only [Iso.hom_inv_id_assoc]
    rw [← bn₁ (ε m).hom b n]
    simp only [← Category.assoc, ← mc, hlam]
    simp
  obtain ⟨e, -⟩ := PrTensorLemmas.exists_natIso_balanced hU (hG.comp k hL) (isCocontinuousLinear_id k) θ
    (fun m n n' h => by
      change L.map (G.map ((U.functor.obj m).map h)) ≫ L.map (ψ m n').hom ≫ (β m n').hom =
        (L.map (ψ m n).hom ≫ (β m n).hom) ≫ (U.functor.obj m).map h
      rw [← L.map_comp_assoc, hψ₁, L.map_comp_assoc, hβ₁, Category.assoc])
    (fun {m m'} f n => by
      change L.map (G.map ((U.functor.map f).app n)) ≫ L.map (ψ m' n).hom ≫ (β m' n).hom =
        (L.map (ψ m n).hom ≫ (β m n).hom) ≫ (U.functor.map f).app n
      rw [← L.map_comp_assoc, hψ₂, L.map_comp_assoc, hβ₂, Category.assoc])
    (fun m b n => by
      change L.map (G.map (U.balancing m b n).hom) ≫ L.map (ψ m (b ⊙ₗ n)).hom ≫
          (β m (b ⊙ₗ n)).hom =
        (L.map (ψ (m ⊙ᵣ b) n).hom ≫ (β (m ⊙ᵣ b) n).hom) ≫ (U.balancing m b n).hom
      rw [← L.map_comp_assoc, hψ₃, L.map_comp_assoc, hβ₃, Category.assoc])
  exact (CategoryTheory.Equivalence.mk L G η.symm e).isEquivalence_functor

end BraidedDualizability
