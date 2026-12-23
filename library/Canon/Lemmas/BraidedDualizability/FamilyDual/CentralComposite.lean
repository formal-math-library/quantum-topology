/-
Composites of central algebras of families along fibre products of index types.
-/
import Canon.Lemmas.BraidedDualizability.FamilyDual.Braided
import Canon.Lemmas.BraidedDualizability.FamilyDual.Move
import Canon.Lemmas.BraidedDualizability.FamilyDual.Universality

/-!
# Composites of central algebras of families

For maps `f : K → S₁`, `g : K → X`, `f' : K' → X`, `g' : K' → S₂` and a fibre product
`j : J → K`, `j' : J → K'` of `g` and `f'`, the exterior tensor product along `j` and `j'` is
balanced over the families indexed by `X`, by moving the member of a middle family from the
first factor to the second.

* `FamilyDual.compositeBalanced`: this balanced functor.
* `FamilyDual.centralCompositeOfUniversal`: when it is universal, the families indexed by `J`
  are, through it, the composite of the central algebras `famAlg f g` and `famAlg f' g'`.
* `FamilyDual.centralComposite`: it is universal when `j` and `f'` are injective.
-/

namespace BraidedDualizability.FamilyDual

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Prod MonoidalLeftAction MonoidalRightAction

universe u

section Symmetric

variable {V : Type*} [Category V] [MonoidalCategory V] [SymmetricCategory V]

/-- The symmetry of a tensor product with a tensor product, degree by degree. -/
theorem tensor_halfBraiding {a b x y : V} (u : x ⟶ a) (v : y ⟶ b) (c d : V) :
    (u ⊗ₘ v) ▷ (c ⊗ d) ≫ (β_ (a ⊗ b) (c ⊗ d)).hom =
      tensorμ x y c d ≫ (((β_ x c).hom ⊗ₘ 𝟙 _) ≫ (𝟙 _ ⊗ₘ (β_ y d).hom)) ≫ tensorδ c d x y ≫
        (c ⊗ d) ◁ (u ⊗ₘ v) := by
  have e : tensorμ x y c d ≫ ((β_ x c).hom ⊗ₘ (β_ y d).hom) =
      (β_ (x ⊗ y) (c ⊗ d)).hom ≫ tensorμ c d x y :=
    (TensorCat.tensor_braiding_iff (C := V)).2 SymmetricCategory.symmetry x c y d
  rw [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, reassoc_of% e,
    tensorμ_tensorδ_assoc, BraidedCategory.braiding_naturality_left]

omit [SymmetricCategory V] in
/-- The unit constraint of a tensor product with units. -/
theorem unitors_unit :
    ((λ_ (𝟙_ V)).inv ≫
        (((𝟙 _ ≫ (𝟙 _ ≫ (λ_ (𝟙_ V)).inv) ≫ (𝟙 (𝟙_ V) ⊗ₘ 𝟙 (𝟙_ V))) ⊗ₘ 𝟙 _) ≫
          (𝟙 _ ⊗ₘ (𝟙 _ ≫ (𝟙 _ ≫ (λ_ (𝟙_ V)).inv) ≫ (𝟙 (𝟙_ V) ⊗ₘ 𝟙 (𝟙_ V)))))) ≫
        ((ρ_ (𝟙_ V)).hom ⊗ₘ (λ_ (𝟙_ V)).hom) = 𝟙 _ ≫ 𝟙 _ ≫ (λ_ (𝟙_ V)).inv := by
  simp [tensorHom_def]
  monoidal

/-- The tensor constraint of a tensor product with units. -/
theorem unitors_tensor (a b a' b' : V) :
    (tensorμ (a ⊗ 𝟙_ V) (𝟙_ V ⊗ b) (a' ⊗ 𝟙_ V) (𝟙_ V ⊗ b') ≫
        (((𝟙 _ ≫ (𝟙 _ ≫ tensorμ a (𝟙_ V) a' (𝟙_ V)) ≫ (𝟙 _ ⊗ₘ (λ_ (𝟙_ V)).hom)) ⊗ₘ 𝟙 _) ≫
          (𝟙 _ ⊗ₘ (𝟙 _ ≫ (𝟙 _ ≫ tensorμ (𝟙_ V) b (𝟙_ V) b') ≫
            ((λ_ (𝟙_ V)).hom ⊗ₘ 𝟙 _))))) ≫ ((ρ_ (a ⊗ a')).hom ⊗ₘ (λ_ (b ⊗ b')).hom) =
      (((ρ_ a).hom ⊗ₘ (λ_ b).hom) ⊗ₘ ((ρ_ a').hom ⊗ₘ (λ_ b').hom)) ≫
        𝟙 _ ≫ 𝟙 _ ≫ tensorμ a b a' b' := by
  have hl : (tensorμ a (𝟙_ V) a' (𝟙_ V) ≫ (a ⊗ a') ◁ (λ_ (𝟙_ V)).hom) ≫ (ρ_ (a ⊗ a')).hom =
      (ρ_ a).hom ⊗ₘ (ρ_ a').hom := by
    simp [tensorμ, tensorHom_def, braiding_tensorUnit_left]
    monoidal
  have hr : (tensorμ (𝟙_ V) b (𝟙_ V) b' ≫ (λ_ (𝟙_ V)).hom ▷ (b ⊗ b')) ≫ (λ_ (b ⊗ b')).hom =
      (λ_ b).hom ⊗ₘ (λ_ b').hom := by
    simp [tensorμ, tensorHom_def, braiding_tensorUnit_right]
  simp only [Category.id_comp, tensorHom_comp_tensorHom, Category.comp_id, Category.assoc]
  rw [tensorμ_natural, ← hl, ← hr]
  simp only [id_tensorHom, tensorHom_id, Category.assoc]

end Symmetric

attribute [local instance] famPreadditive famLinear
attribute [local instance] endofunctorMonoidalCategory PrTensor.sectLMonoidal
  PrTensor.sectRMonoidal CentralAlg.leftAction CentralAlg.rightAction

variable {k : Type u} [Field k] {S₁ X S₂ K K' J : Type u} (f : K → S₁) (g : K → X) (f' : K' → X)
  (g' : K' → S₂) (j : J → K) (j' : J → K') (hj : ∀ s, g (j s) = f' (j' s))

/-- The identification of the members of equal degrees is natural. -/
theorem eqToIso_naturality {X : Type u} {w w' : Fam k X} {x y : X} (h : x = y) (χ : w ⟶ w') :
    χ x ≫ (eqToIso (congrArg w' h)).hom = (eqToIso (congrArg w h)).hom ≫ χ y := by
  subst h
  simp

/-- The identification of the members of equal degrees of a tensor product of families. -/
theorem eqToIso_tensor {X : Type u} {w w' : Fam k X} {x y : X} (h : x = y) :
    eqToIso (congrArg (w ⊗ w') h) = eqToIso (congrArg w h) ⊗ᵢ eqToIso (congrArg w' h) := by
  subst h
  ext : 1
  simp

/-- A middle family moved from the first factor to the second, degree by degree. -/
noncomputable def famBalancing (c : Fam k K) (w : Fam k X) (d : Fam k K') :
    (famTensor (k := k) j j').obj ((c ⊗ fun r => 𝟙_ (ModuleCat.{u} k) ⊗ w (g r)), d) ≅
      (famTensor (k := k) j j').obj (c, (fun r => w (f' r) ⊗ 𝟙_ (ModuleCat.{u} k)) ⊗ d) :=
  isoMk fun s => move (c (j s)) (d (j' s)) (eqToIso (congrArg w (hj s)))

/-- The exterior tensor product along `j` and `j'`, balanced over the middle families. -/
noncomputable def compositeBalanced :
    letI := (famAlg (k := k) f g).rightAction
    letI := (famAlg (k := k) f' g').leftAction
    TensorCat.BalancedFunctor k (famBr k X).carrier (famAlg (k := k) f g).carrier
      (famAlg (k := k) f' g').carrier (Fam k J) :=
  letI := (famAlg (k := k) f g).rightAction
  letI := (famAlg (k := k) f' g').leftAction
  { functor := Functor.curry.obj (famTensor j j')
    isRightExactBilinear := (isCocontinuousBilinear_famTensor j j').isRightExactBilinear
    balancing := fun c w d => famBalancing g f' j j' hj c w d
    balancing_naturality := fun {c c' w w' d d'} φ χ ψ => by
      funext s
      have e := move_naturality (φ (j s)) (ψ (j' s))
        (e := eqToIso (congrArg w (hj s))) (e' := eqToIso (congrArg w' (hj s)))
        (g := χ (g (j s))) (g' := χ (f' (j' s))) (eqToIso_naturality (hj s) χ)
      change ((φ (j s) ▷ (𝟙_ _ ⊗ w (g (j s))) ≫
          c' (j s) ◁ (𝟙 (𝟙_ _) ⊗ₘ χ (g (j s)))) ⊗ₘ 𝟙 (d (j' s))) ≫
        (𝟙 (c' (j s) ⊗ (𝟙_ _ ⊗ w' (g (j s)))) ⊗ₘ ψ (j' s)) ≫
          (move (c' (j s)) (d' (j' s)) (eqToIso (congrArg w' (hj s)))).hom =
        (move (c (j s)) (d (j' s)) (eqToIso (congrArg w (hj s)))).hom ≫
          (φ (j s) ⊗ₘ 𝟙 _) ≫ (𝟙 (c' (j s)) ⊗ₘ ((χ (f' (j' s)) ⊗ₘ 𝟙 (𝟙_ _)) ▷ d (j' s) ≫
            _ ◁ ψ (j' s)))
      rw [← tensorHom_def, ← tensorHom_def, tensorHom_comp_tensorHom_assoc,
        tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, Category.comp_id,
        Category.id_comp]
      exact e
    pentagon := fun c w w' d => by
      funext s
      change (((c (j s) ◁ ((((λ_ (𝟙_ (ModuleCat.{u} k))).inv ⊗ₘ
            𝟙 (w (g (j s)) ⊗ w' (g (j s)))) ≫
          (tensorδ (𝟙_ _) (w (g (j s))) (𝟙_ _) (w' (g (j s))) ≫ 𝟙 _)) ≫ 𝟙 _)) ≫
        (α_ (c (j s)) _ _).inv) ⊗ₘ 𝟙 (d (j' s))) ≫
        (move (c (j s) ⊗ (𝟙_ _ ⊗ w (g (j s)))) (d (j' s))
          (eqToIso (congrArg w' (hj s)))).hom ≫
        (move (c (j s)) ((w' (f' (j' s)) ⊗ 𝟙_ _) ⊗ d (j' s))
          (eqToIso (congrArg w (hj s)))).hom =
        (move (c (j s)) (d (j' s)) (eqToIso (congrArg (w ⊗ w') (hj s)))).hom ≫
          (𝟙 (c (j s)) ⊗ₘ ((((((𝟙 (w (f' (j' s)) ⊗ w' (f' (j' s))) ⊗ₘ
              (λ_ (𝟙_ (ModuleCat.{u} k))).inv))) ≫
            (tensorδ (w (f' (j' s))) (𝟙_ _) (w' (f' (j' s))) (𝟙_ _) ≫ 𝟙 _)) ≫ 𝟙 _) ▷
              d (j' s) ≫ (α_ _ _ _).hom))
      rw [eqToIso_tensor (hj s)]
      simp only [tensorHom_id, id_tensorHom, Category.comp_id]
      exact move_pentagon _ _ _ _
    triangle := fun c d => by
      funext s
      change (move (c (j s)) (d (j' s)) (Iso.refl (𝟙_ (ModuleCat.{u} k)))).hom ≫
          (𝟙 (c (j s)) ⊗ₘ (((((𝟙 (𝟙_ _) ⊗ₘ 𝟙 (𝟙_ _)) ≫
            ((λ_ (𝟙_ (ModuleCat.{u} k))).hom ≫ 𝟙 _)) ≫ 𝟙 _) ▷ d (j' s)) ≫
          (λ_ (d (j' s))).hom)) =
        ((c (j s) ◁ (((𝟙 (𝟙_ _) ⊗ₘ 𝟙 (𝟙_ _)) ≫
            ((λ_ (𝟙_ (ModuleCat.{u} k))).hom ≫ 𝟙 _)) ≫ 𝟙 _)) ≫ (ρ_ (c (j s))).hom) ⊗ₘ
          𝟙 (d (j' s))
      simp only [Category.comp_id, tensorHom_id, id_tensorHom, id_whiskerRight, Category.id_comp]
      exact move_triangle (V := ModuleCat.{u} k) (c (j s)) (d (j' s))
      }

/-- The exterior tensor product as a functor of two variables, on morphisms of pairs. -/
theorem uncurry_curry_map {p q : Fam k K × Fam k K'} (φ : p ⟶ q) :
    (Functor.uncurry.obj (Functor.curry.obj (famTensor j j'))).map φ =
      (famTensor j j').map φ := by
  funext s
  change (φ.1 (j s) ⊗ₘ 𝟙 _) ≫ (𝟙 _ ⊗ₘ φ.2 (j' s)) = φ.1 (j s) ⊗ₘ φ.2 (j' s)
  rw [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]

/-- The exterior tensor product, as a functor of two variables, is monoidal. -/
@[instance_reducible]
noncomputable def curryMonoidal :
    (Functor.uncurry.obj (Functor.curry.obj (famTensor (k := k) j j'))).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Functor.Monoidal.εIso (famTensor j j')
      μIso := fun p q => Functor.Monoidal.μIso (famTensor j j') p q
      μIso_hom_natural_left := fun φ r => by
        rw [uncurry_curry_map, uncurry_curry_map]
        exact μ_natural_left (famTensor j j') φ r
      μIso_hom_natural_right := fun r φ => by
        rw [uncurry_curry_map, uncurry_curry_map]
        exact μ_natural_right (famTensor j j') r φ
      associativity := fun p q r => by
        rw [uncurry_curry_map]
        exact associativity (famTensor j j') p q r
      left_unitality := fun p => by
        rw [uncurry_curry_map]
        exact left_unitality (famTensor j j') p
      right_unitality := fun p => by
        rw [uncurry_curry_map]
        exact right_unitality (famTensor j j') p }

/-- `(a ⊗ 𝟙) ⊠ (𝟙 ⊗ b) ≅ a ⊠ b`, degree by degree. -/
noncomputable def compositeCentralIso :
    (((famAlg (k := k) f g).left ⋙ Center.forget (Fam k K)).prod
      ((famAlg (k := k) f' g').right ⋙ Center.forget (Fam k K'))) ⋙
        Functor.uncurry.obj (Functor.curry.obj (famTensor j j')) ≅
      (famAlg (k := k) (fun s => f (j s)) fun s => g' (j' s)).functor ⋙
        Center.forget (Fam k J) :=
  NatIso.ofComponents (fun p => isoMk fun s => ρ_ (p.1 (f (j s))) ⊗ᵢ λ_ (p.2 (g' (j' s))))
    fun {p q} φ => by
      funext s
      change (((φ.1 (f (j s)) ⊗ₘ 𝟙 (𝟙_ _)) ⊗ₘ 𝟙 _) ≫
          (𝟙 _ ⊗ₘ (𝟙 (𝟙_ _) ⊗ₘ φ.2 (g' (j' s))))) ≫
          ((ρ_ (q.1 (f (j s)))).hom ⊗ₘ (λ_ (q.2 (g' (j' s)))).hom) =
        ((ρ_ (p.1 (f (j s)))).hom ⊗ₘ (λ_ (p.2 (g' (j' s)))).hom) ≫
          (φ.1 (f (j s)) ⊗ₘ φ.2 (g' (j' s)))
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp,
        tensorHom_comp_tensorHom, tensorHom_id, id_tensorHom, rightUnitor_naturality,
        leftUnitor_naturality]

/-- A transformation of central functors of a composite is monoidal when it respects the unit
and the tensor constraints. -/
theorem isMonoidal_mk {A₁ A₂ A₃ : BrTensCat k} {C : CentralAlg A₁ A₂} {D : CentralAlg A₂ A₃}
    {E : CentralAlg A₁ A₃} {F : C.carrier ⥤ D.carrier ⥤ E.carrier}
    [(Functor.uncurry.obj F).Monoidal]
    (τ : ((C.left ⋙ Center.forget C.carrier).prod (D.right ⋙ Center.forget D.carrier)) ⋙
      Functor.uncurry.obj F ⟶ E.functor ⋙ Center.forget E.carrier)
    (unit : ε (((C.left ⋙ Center.forget C.carrier).prod (D.right ⋙ Center.forget D.carrier)) ⋙
      Functor.uncurry.obj F) ≫ τ.app (𝟙_ _) = ε (E.functor ⋙ Center.forget E.carrier))
    (tensor : ∀ p q, μ (((C.left ⋙ Center.forget C.carrier).prod
          (D.right ⋙ Center.forget D.carrier)) ⋙ Functor.uncurry.obj F) p q ≫ τ.app (p ⊗ q) =
        (τ.app p ⊗ₘ τ.app q) ≫ μ (E.functor ⋙ Center.forget E.carrier) p q) :
    NatTrans.IsMonoidal τ :=
  ⟨unit, tensor⟩

/-- The exterior tensor product along a fibre product of injective maps is the relative
Deligne–Kelly product over the middle families. -/
theorem isRelativeDeligneKellyProduct_compositeBalanced (hj : ∀ s, g (j s) = f' (j' s))
    (hα : Function.Injective j) (hq : Function.Injective f')
    (hcart : ∀ r r', g r = f' r' → ∃ s, j s = r) :
    letI := (famAlg (k := k) f g).rightAction
    letI := (famAlg (k := k) f' g').leftAction
    IsRelativeDeligneKellyProduct k (compositeBalanced (k := k) f g f' g' j j' hj) :=
  letI : MonoidalRightAction (Fam k X) (Fam k K) := (famAlg (k := k) f g).rightAction
  letI : MonoidalLeftAction (Fam k X) (Fam k K') := (famAlg (k := k) f' g').leftAction
  isRelativeDeligneKellyProduct_fam (compositeBalanced (k := k) f g f' g' j j' hj)
    (isCocontinuousBilinear_famTensor j j') hα hq (𝟙_ (Fam k K'))
    (NatIso.ofComponents (fun x => isoMk fun s => ρ_ (x (j s))) fun {x y} φ => funext fun s => by
      change (φ (j s) ⊗ₘ 𝟙 (𝟙_ (ModuleCat.{u} k))) ≫ (ρ_ (y (j s))).hom =
        (ρ_ (x (j s))).hom ≫ φ (j s)
      rw [tensorHom_id, rightUnitor_naturality])
    (NatIso.ofComponents (fun w => isoMk fun r => ρ_ _ ≪≫ ρ_ (w (f' r)))
      fun {w z} χ => funext fun r => by
        change (χ (f' r) ⊗ₘ 𝟙 (𝟙_ (ModuleCat.{u} k))) ▷ 𝟙_ _ ≫ (ρ_ _).hom ≫ (ρ_ (z (f' r))).hom =
          ((ρ_ _).hom ≫ (ρ_ (w (f' r))).hom) ≫ χ (f' r)
        rw [tensorHom_id, rightUnitor_naturality_assoc, rightUnitor_naturality, Category.assoc])
    fun x y r h => (tensorLeft (x r)).map_isZero <| (tensorLeft (𝟙_ _)).map_isZero <|
      have : IsEmpty (Fibre f' (g r)) :=
        ⟨fun i => let ⟨s, hs⟩ := hcart r i.1 i.2.symm; h s hs⟩
      isZero_extend_obj y

/-- The families indexed by `J` as the composite of the central algebras on `K` and on `K'`,
whenever the balanced exterior tensor product is universal. -/
noncomputable def centralCompositeOfUniversal (hj : ∀ s, g (j s) = f' (j' s))
    (hu :
      letI := (famAlg (k := k) f g).rightAction
      letI := (famAlg (k := k) f' g').leftAction
      IsRelativeDeligneKellyProduct k (compositeBalanced (k := k) f g f' g' j j' hj)) :
    CentralAlg.Composite (famAlg (k := k) f g) (famAlg (k := k) f' g')
      (famAlg (k := k) (f ∘ j) (g' ∘ j')) :=
  { balanced := compositeBalanced f g f' g' j j' hj
    isRelativeDeligneKellyProduct := hu
    monoidal := curryMonoidal j j'
    balancing_tensor_left := fun c₁ c₂ a d₁ d₂ => by
      funext s
      change (move (c₁ (j s)) (d₁ (j' s)) (eqToIso (congrArg a (hj s)))).hom ▷
            (c₂ (j s) ⊗ d₂ (j' s)) ≫
          tensorμ (c₁ (j s)) ((a (f' (j' s)) ⊗ 𝟙_ (ModuleCat.{u} k)) ⊗ d₁ (j' s)) (c₂ (j s))
            (d₂ (j' s)) =
        tensorμ (c₁ (j s) ⊗ (𝟙_ _ ⊗ a (g (j s)))) (d₁ (j' s)) (c₂ (j s)) (d₂ (j' s)) ≫
          ((((α_ (c₁ (j s)) (𝟙_ _ ⊗ a (g (j s))) (c₂ (j s))).hom ≫
          c₁ (j s) ◁ (β_ (𝟙_ _ ⊗ a (g (j s))) (c₂ (j s))).hom ≫
            (α_ (c₁ (j s)) (c₂ (j s)) (𝟙_ _ ⊗ a (g (j s)))).inv) ⊗ₘ
              𝟙 (d₁ (j' s) ⊗ d₂ (j' s))) ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫
            (move (c₁ (j s) ⊗ c₂ (j s)) (d₁ (j' s) ⊗ d₂ (j' s)) (eqToIso (congrArg a (hj s)))).hom ≫
              ((𝟙 (c₁ (j s) ⊗ c₂ (j s)) ⊗ₘ 𝟙 _) ≫
                (𝟙 _ ⊗ₘ (α_ (a (f' (j' s)) ⊗ 𝟙_ (ModuleCat.{u} k)) (d₁ (j' s)) (d₂ (j' s))).inv))
      simp only [id_tensorHom_id, Category.comp_id, Category.id_comp]
      exact move_tensor_left _ _ _ _ _
    balancing_tensor_right := fun c₁ c₂ a d₁ d₂ => by
      funext s
      change (c₁ (j s) ⊗ d₁ (j' s)) ◁ (move (c₂ (j s)) (d₂ (j' s))
            (eqToIso (congrArg a (hj s)))).hom ≫
          tensorμ (c₁ (j s)) (d₁ (j' s)) (c₂ (j s))
            ((a (f' (j' s)) ⊗ 𝟙_ (ModuleCat.{u} k)) ⊗ d₂ (j' s)) =
        tensorμ (c₁ (j s)) (d₁ (j' s)) (c₂ (j s) ⊗ (𝟙_ _ ⊗ a (g (j s)))) (d₂ (j' s)) ≫
          (((α_ (c₁ (j s)) (c₂ (j s)) (𝟙_ _ ⊗ a (g (j s)))).inv ⊗ₘ
              𝟙 (d₁ (j' s) ⊗ d₂ (j' s))) ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫
            (move (c₁ (j s) ⊗ c₂ (j s)) (d₁ (j' s) ⊗ d₂ (j' s)) (eqToIso (congrArg a (hj s)))).hom ≫
              ((𝟙 (c₁ (j s) ⊗ c₂ (j s)) ⊗ₘ 𝟙 _) ≫
                (𝟙 _ ⊗ₘ ((α_ (a (f' (j' s)) ⊗ 𝟙_ (ModuleCat.{u} k)) (d₁ (j' s)) (d₂ (j' s))).inv ≫
                  (β_ (a (f' (j' s)) ⊗ 𝟙_ (ModuleCat.{u} k)) (d₁ (j' s))).hom ▷ d₂ (j' s) ≫
                    (α_ (d₁ (j' s)) (a (f' (j' s)) ⊗ 𝟙_ (ModuleCat.{u} k)) (d₂ (j' s))).hom)))
      simp only [id_tensorHom_id, Category.comp_id, Category.id_comp]
      exact move_tensor_right _ _ _ _ _
    centralIso := compositeCentralIso f g f' g' j j'
    centralIso_isMonoidal := by
      apply @isMonoidal_mk k _ (famBr k S₁) (famBr k X) (famBr k S₂) (famAlg f g) (famAlg f' g')
        (famAlg (fun s => f (j s)) fun s => g' (j' s)) _ (curryMonoidal j j')
      all_goals intros
      all_goals funext s
      · change ((λ_ (𝟙_ (ModuleCat.{u} k))).inv ≫
            (((𝟙 _ ≫ (𝟙 _ ≫ (λ_ (𝟙_ _)).inv) ≫ (𝟙 (𝟙_ _) ⊗ₘ 𝟙 (𝟙_ _))) ⊗ₘ 𝟙 _) ≫
              (𝟙 _ ⊗ₘ (𝟙 _ ≫ (𝟙 _ ≫ (λ_ (𝟙_ _)).inv) ≫ (𝟙 (𝟙_ _) ⊗ₘ 𝟙 (𝟙_ _)))))) ≫
            ((ρ_ (𝟙_ _)).hom ⊗ₘ (λ_ (𝟙_ _)).hom) = 𝟙 _ ≫ 𝟙 _ ≫ (λ_ (𝟙_ _)).inv
        exact unitors_unit
      · rename_i p q
        change (tensorμ (p.1 (f (j s)) ⊗ 𝟙_ _) (𝟙_ _ ⊗ p.2 (g' (j' s)))
              (q.1 (f (j s)) ⊗ 𝟙_ _) (𝟙_ _ ⊗ q.2 (g' (j' s))) ≫
            (((𝟙 _ ≫ (𝟙 _ ≫ tensorμ (p.1 (f (j s))) (𝟙_ _) (q.1 (f (j s))) (𝟙_ _)) ≫
                (𝟙 _ ⊗ₘ (λ_ (𝟙_ _)).hom)) ⊗ₘ 𝟙 _) ≫
              (𝟙 _ ⊗ₘ (𝟙 _ ≫ (𝟙 _ ≫ tensorμ (𝟙_ _) (p.2 (g' (j' s))) (𝟙_ _) (q.2 (g' (j' s)))) ≫
                ((λ_ (𝟙_ _)).hom ⊗ₘ 𝟙 _))))) ≫
            ((ρ_ (p.1 (f (j s)) ⊗ q.1 (f (j s)))).hom ⊗ₘ
              (λ_ (p.2 (g' (j' s)) ⊗ q.2 (g' (j' s)))).hom) =
          (((ρ_ (p.1 (f (j s)))).hom ⊗ₘ (λ_ (p.2 (g' (j' s)))).hom) ⊗ₘ
              ((ρ_ (q.1 (f (j s)))).hom ⊗ₘ (λ_ (q.2 (g' (j' s)))).hom)) ≫
            𝟙 _ ≫ 𝟙 _ ≫ tensorμ (p.1 (f (j s))) (p.2 (g' (j' s))) (q.1 (f (j s))) (q.2 (g' (j' s)))
        exact unitors_tensor _ _ _ _
    centralIso_halfBraiding := fun p c d => by
      funext s
      change ((ρ_ (p.1 (f (j s)))).hom ⊗ₘ (λ_ (p.2 (g' (j' s)))).hom) ▷ (c (j s) ⊗ d (j' s)) ≫
          (β_ (p.1 (f (j s)) ⊗ p.2 (g' (j' s))) (c (j s) ⊗ d (j' s))).hom =
        tensorμ (p.1 (f (j s)) ⊗ 𝟙_ _) (𝟙_ _ ⊗ p.2 (g' (j' s))) (c (j s)) (d (j' s)) ≫
          (((β_ (p.1 (f (j s)) ⊗ 𝟙_ _) (c (j s))).hom ⊗ₘ 𝟙 _) ≫
            (𝟙 _ ⊗ₘ (β_ (𝟙_ _ ⊗ p.2 (g' (j' s))) (d (j' s))).hom)) ≫
            tensorδ (c (j s)) (d (j' s)) (p.1 (f (j s)) ⊗ 𝟙_ _) (𝟙_ _ ⊗ p.2 (g' (j' s))) ≫
              (c (j s) ⊗ d (j' s)) ◁
                ((ρ_ (p.1 (f (j s)))).hom ⊗ₘ (λ_ (p.2 (g' (j' s)))).hom)
      exact tensor_halfBraiding _ _ _ _ }

/-- The families indexed by `J` as the composite of the central algebras on `K` and on `K'`,
for a fibre product `J` of injective maps to the middle index type. -/
noncomputable def centralComposite (hj : ∀ s, g (j s) = f' (j' s))
    (hα : Function.Injective j) (hq : Function.Injective f')
    (hcart : ∀ r r', g r = f' r' → ∃ s, j s = r) :
    CentralAlg.Composite (famAlg (k := k) f g) (famAlg (k := k) f' g')
      (famAlg (k := k) (f ∘ j) (g' ∘ j')) :=
  centralCompositeOfUniversal f g f' g' j j' hj
    (isRelativeDeligneKellyProduct_compositeBalanced f g f' g' j j' hj hα hq hcart)

end BraidedDualizability.FamilyDual
