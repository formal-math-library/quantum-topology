/-
Composites of bimodules of families of vector spaces.
-/
import Canon.Lemmas.BraidedDualizability.FamilyDual.Bimodules
import Canon.Lemmas.BraidedDualizability.FamilyDual.Universality

/-!
# Composites of bimodules of families

* `FamilyDual.famComposite`: the composite of the bimodules along `(a, g)` and `(q, c)` over
  the families indexed by `T` consists of the families indexed by the fibre product `P` of
  `g` and the injective map `q`.
-/

namespace BraidedDualizability.FamilyDual

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor
open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {A C I J P T : Type u}

attribute [local instance] famPreadditive famLinear

/-- The pointwise tensor product of restricted families is cocontinuous linear in each
variable. -/
theorem isCocontinuousBilinear_pointwise {α : P → I} {β : P → J} :
    IsCocontinuousBilinear k (pullback (k := k) α ⋙ curriedTensor (Fam k P) ⋙
      (Functor.whiskeringLeft _ _ _).obj (pullback β)) :=
  ⟨fun _ => (isCocontinuousLinear_pullback β).comp k
      ((isPrTensor_fam (k := k) (S := P)).isCocontinuousBilinear_curriedTensor.1 _),
    fun _ => (isCocontinuousLinear_pullback α).comp k
      ((isPrTensor_fam (k := k) (S := P)).isCocontinuousBilinear_curriedTensor.2 _)⟩

/-- The balancing in one degree, for equal middle degrees. -/
def balancingAt (X : ModuleCat.{u} k) (m : Fam k T) {t t' : T} (h : t = t')
    (Y : ModuleCat.{u} k) : (X ⊗ m t) ⊗ Y ≅ X ⊗ (m t' ⊗ Y) :=
  α_ X (m t) Y ≪≫ whiskerLeftIso X (whiskerRightIso (eqToIso (congrArg m h)) Y)

section

variable {g : I → T} {q : J → T} {α : P → I} {β : P → J}

/-- The pointwise tensor product over the fibre product, as a balanced functor. -/
noncomputable def pointwiseBalanced (hsq : ∀ p, g (α p) = q (β p)) :
    letI := rightActionAlong (k := k) g
    letI := leftActionAlong (k := k) q
    TensorCat.BalancedFunctor k (Fam k T) (Fam k I) (Fam k J) (Fam k P) :=
  letI := rightActionAlong (k := k) g
  letI := leftActionAlong (k := k) q
  { functor := pullback α ⋙ curriedTensor (Fam k P) ⋙
      (Functor.whiskeringLeft _ _ _).obj (pullback β)
    isRightExactBilinear :=
      (isCocontinuousBilinear_pointwise (α := α) (β := β)).isRightExactBilinear k
    balancing := fun x m y => isoMk fun p => balancingAt (x (α p)) m (hsq p) (y (β p))
    balancing_naturality := fun {x x' m m' y y'} f e h => funext fun p => by
      change (f (α p) ⊗ₘ e (g (α p))) ▷ y (β p) ≫ (x' (α p) ⊗ m' (g (α p))) ◁ h (β p) ≫
          (balancingAt (x' (α p)) m' (hsq p) (y' (β p))).hom =
        (balancingAt (x (α p)) m (hsq p) (y (β p))).hom ≫ f (α p) ▷ (m (q (β p)) ⊗ y (β p)) ≫
          x' (α p) ◁ (e (q (β p)) ⊗ₘ h (β p))
      generalize hsq p = hp
      generalize g (α p) = t at hp
      subst hp
      simp [balancingAt, tensorHom_def]
    pentagon := fun x m m' y => funext fun p => by
      change (α_ (x (α p)) (m (g (α p))) (m' (g (α p)))).inv ▷ y (β p) ≫
          (balancingAt (x (α p) ⊗ m (g (α p))) m' (hsq p) (y (β p))).hom ≫
            (balancingAt (x (α p)) m (hsq p) (m' (q (β p)) ⊗ y (β p))).hom =
        (balancingAt (x (α p)) (m ⊗ m') (hsq p) (y (β p))).hom ≫
          x (α p) ◁ (α_ (m (q (β p))) (m' (q (β p))) (y (β p))).hom
      generalize hsq p = hp
      generalize g (α p) = t at hp
      subst hp
      simp [balancingAt]
    triangle := fun x y => funext fun p => by
      change (balancingAt (x (α p)) (𝟙_ (Fam k T)) (hsq p) (y (β p))).hom ≫
          x (α p) ◁ (λ_ (y (β p))).hom = (ρ_ (x (α p))).hom ▷ y (β p)
      generalize hsq p = hp
      generalize g (α p) = t at hp
      subst hp
      simp [balancingAt] }

/-- The pointwise tensor product commutes with the outer actions through the associators. -/
noncomputable def pointwiseBimoduleStructure (a : I → A) (c : J → C)
    (hsq : ∀ p, g (α p) = q (β p)) :
    letI := leftActionAlong (k := k) a
    letI := rightActionAlong (k := k) g
    letI := bimoduleAlong (k := k) a g
    letI := leftActionAlong (k := k) q
    letI := rightActionAlong (k := k) c
    letI := bimoduleAlong (k := k) q c
    letI := leftActionAlong (k := k) (a ∘ α)
    letI := rightActionAlong (k := k) (c ∘ β)
    letI := bimoduleAlong (k := k) (a ∘ α) (c ∘ β)
    (pointwiseBalanced (k := k) hsq).BimoduleStructure (Fam k A) (Fam k C) :=
  letI := leftActionAlong (k := k) a
  letI := rightActionAlong (k := k) g
  letI := bimoduleAlong (k := k) a g
  letI := leftActionAlong (k := k) q
  letI := rightActionAlong (k := k) c
  letI := bimoduleAlong (k := k) q c
  letI := leftActionAlong (k := k) (a ∘ α)
  letI := rightActionAlong (k := k) (c ∘ β)
  letI := bimoduleAlong (k := k) (a ∘ α) (c ∘ β)
  ⟨⟨fun y => TensorCat.leftLinearOfLineator _
      (fun e x => isoMk fun p => α_ (e (a (α p))) (x (α p)) (y (β p)))
      (fun f x => funext fun p =>
        associator_naturality_left (f (a (α p))) (x (α p)) (y (β p)))
      (fun e x x' f => funext fun p =>
        associator_naturality_middle (e (a (α p))) (f (α p)) (y (β p)))
      (fun e e' x => funext fun p =>
        (pentagon (e (a (α p))) (e' (a (α p))) (x (α p)) (y (β p))).symm)
      (fun x => funext fun p => by
        change (α_ (𝟙_ (ModuleCat.{u} k)) (x (α p)) (y (β p))).hom ≫
            (λ_ (x (α p) ⊗ y (β p))).hom = (λ_ (x (α p))).hom ▷ y (β p)
        simp),
    fun x => TensorCat.rightLinearOfLineator _
      (fun y e => isoMk fun p => (α_ (x (α p)) (y (β p)) (e (c (β p)))).symm)
      (fun y e e' f => funext fun p =>
        associator_inv_naturality_right (x (α p)) (y (β p)) (f (c (β p))))
      (fun f e => funext fun p =>
        associator_inv_naturality_middle (x (α p)) (f (β p)) (e (c (β p))))
      (fun y e e' => funext fun p => by
        change (α_ (x (α p)) (y (β p)) (e (c (β p)) ⊗ e' (c (β p)))).inv ≫
            (α_ (x (α p) ⊗ y (β p)) (e (c (β p))) (e' (c (β p)))).inv =
          x (α p) ◁ (α_ (y (β p)) (e (c (β p))) (e' (c (β p)))).inv ≫
            (α_ (x (α p)) (y (β p) ⊗ e (c (β p))) (e' (c (β p)))).inv ≫
              (α_ (x (α p)) (y (β p)) (e (c (β p)))).inv ▷ e' (c (β p))
        simp)
      (fun y => funext fun p => by
        change (α_ (x (α p)) (y (β p)) (𝟙_ (ModuleCat.{u} k))).inv ≫
            (ρ_ (x (α p) ⊗ y (β p))).hom = x (α p) ◁ (ρ_ (y (β p))).hom
        simp)⟩,
    fun e x y y' f => funext fun p =>
      associator_naturality_right (e (a (α p))) (x (α p)) (f (β p)),
    fun f y e => funext fun p =>
      associator_inv_naturality_left (f (α p)) (y (β p)) (e (c (β p))),
    fun e x y d => funext fun p => by
      change (α_ (e (a (α p))) (x (α p)) (y (β p) ⊗ d (c (β p)))).hom ≫
          e (a (α p)) ◁ (α_ (x (α p)) (y (β p)) (d (c (β p)))).inv =
        (α_ (e (a (α p)) ⊗ x (α p)) (y (β p)) (d (c (β p)))).inv ≫
          (α_ (e (a (α p))) (x (α p)) (y (β p))).hom ▷ d (c (β p)) ≫
            (α_ (e (a (α p))) (x (α p) ⊗ y (β p)) (d (c (β p)))).hom
      simp,
    fun e x m y => funext fun p => by
      change (balancingAt (e (a (α p)) ⊗ x (α p)) m (hsq p) (y (β p))).hom ≫
          (α_ (e (a (α p))) (x (α p)) (m (q (β p)) ⊗ y (β p))).hom =
        (α_ (e (a (α p))) (x (α p)) (m (g (α p)))).hom ▷ y (β p) ≫
          (α_ (e (a (α p))) (x (α p) ⊗ m (g (α p))) (y (β p))).hom ≫
            e (a (α p)) ◁ (balancingAt (x (α p)) m (hsq p) (y (β p))).hom
      generalize hsq p = hp
      generalize g (α p) = t at hp
      subst hp
      simp [balancingAt],
    fun x m y d => funext fun p => by
      change (balancingAt (x (α p)) m (hsq p) (y (β p) ⊗ d (c (β p)))).hom ≫
          x (α p) ◁ (α_ (m (q (β p))) (y (β p)) (d (c (β p)))).inv ≫
            (α_ (x (α p)) (m (q (β p)) ⊗ y (β p)) (d (c (β p)))).inv =
        (α_ (x (α p) ⊗ m (g (α p))) (y (β p)) (d (c (β p)))).inv ≫
          (balancingAt (x (α p)) m (hsq p) (y (β p))).hom ▷ d (c (β p))
      generalize hsq p = hp
      generalize g (α p) = t at hp
      subst hp
      simp [balancingAt]⟩

/-- The composite of the bimodules along `(a, g)` and `(q, c)` for injective `q` is the
bimodule of families indexed by the fibre product, presented by the pointwise tensor
product. -/
noncomputable def famComposite (a : I → A) (c : J → C) (hsq : ∀ p, g (α p) = q (β p))
    (hα : Function.Injective α) (hq : Function.Injective q)
    (hcart : ∀ i j, g i = q j → ∃ p, α p = i) :
    BimodCatB.Composite (famBimod (k := k) a g) (famBimod (k := k) q c)
      (famBimod (k := k) (a ∘ α) (c ∘ β)) where
  functor := pointwiseBalanced hsq
  bimoduleStructure := pointwiseBimoduleStructure a c hsq
  isRelativeDeligneKellyProduct :=
    letI := rightActionAlong (k := k) g
    letI := leftActionAlong (k := k) q
    isRelativeDeligneKellyProduct_fam (pointwiseBalanced hsq) isCocontinuousBilinear_pointwise
      hα hq (𝟙_ (Fam k J))
      (NatIso.ofComponents (fun x => isoMk fun p => ρ_ (x (α p)))
        fun f => funext fun p => rightUnitor_naturality (f (α p)))
      (NatIso.ofComponents (fun m => isoMk fun j => ρ_ (m (q j)))
        fun f => funext fun j => rightUnitor_naturality (f (q j)))
      fun x y i h => (tensorLeft (x i)).map_isZero <|
        have : IsEmpty (Fibre q (g i)) :=
          ⟨fun j => let ⟨p, hp⟩ := hcart i j.1 j.2.symm; h p hp⟩
        isZero_extend_obj y

end

end BraidedDualizability.FamilyDual
