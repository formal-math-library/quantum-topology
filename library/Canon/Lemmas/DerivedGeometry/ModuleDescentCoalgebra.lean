import Canon.Lemmas.DerivedGeometry.ModuleDescentGround
import Canon.Lemmas.DerivedGeometry.ModuleDescentPullback
import Canon.Lemmas.DerivedGeometry.ModuleDescentTensor

/-!
# Gluing isomorphisms as coactions

A module `M` over an algebra `A` over `k`, with isomorphisms of its extensions along all pairs of
maps out of `A` that are natural and satisfy the cocycle condition, is a coalgebra for the comonad
`M ↦ A ⊗ M` of the extension of scalars from `k` to `A`.

## Main definitions and results, in `DerivedGeometry.ModuleDescent`

* `PairMaps M`: the families of isomorphisms.
* `PairMaps.coalgebra`: the coalgebra; `PairMaps.coaction_comp_iff`: its maps.
* `PairMaps.coaction_eq`: the coalgebra of a module that is extended from `k`.
-/

universe u

open CategoryTheory TensorProduct

noncomputable section

namespace DerivedGeometry.ModuleDescent

open DescentPullback

/-- Base change in two steps on the elements `1 ⊗ y`. -/
theorem baseChangeIso_oneTmul_eq {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    {f : R →+* S} {g : S →+* T} {c : R →+* T} (h : c = g.comp f) (N : ModuleCat.{u} R)
    (y : (ModuleCat.extendScalars f).obj N) :
    (baseChangeIso h N).hom (ModuleCat.oneTmul g _ y) = baseMap h N y :=
  LinearMap.congr_fun ((ModuleCat.isSemilinearBaseChange_oneTmul f N).hom_ext
    (g := (baseChangeIso h N).hom.hom.compAlong (ModuleCat.oneTmul g _) (RingHom.id_comp g).symm)
    (g' := baseMap h N) fun n => (baseChangeIso_oneTmul h N n).trans (baseMap_oneTmul h N n).symm) y

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]

variable (k A) in
/-- The comonad of the extension of scalars. -/
abbrev scalarsComonad : Comonad (ModuleCat.{u} A) :=
  (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap k A)).toComonad

/-- The extension of a module along a map of algebras. -/
abbrev along {R : CommAlgCat.{u} k} (M : ModuleCat.{u} A) (f : CommAlgCat.of k A ⟶ R) :
    ModuleCat.{u} R :=
  (ModuleCat.extendScalars.{u, u, u} f.hom.toRingHom).obj M

/-- The extension to `A` of a module over `A`, read over `k`. -/
abbrev square (k : Type u) [CommRing k] [Algebra k A] (M : ModuleCat.{u} A) : ModuleCat.{u} A :=
  (ModuleCat.extendScalars.{u, u, u} (algebraMap k A)).obj (ground M)

variable (k A) in
/-- The first inclusion into the tensor square. -/
abbrev inl : CommAlgCat.of k A ⟶ CommAlgCat.of k (A ⊗[k] A) :=
  CommAlgCat.ofHom Algebra.TensorProduct.includeLeft

variable (k A) in
/-- The second inclusion into the tensor square. -/
abbrev inr : CommAlgCat.of k A ⟶ CommAlgCat.of k (A ⊗[k] A) :=
  CommAlgCat.ofHom Algebra.TensorProduct.includeRight

/-- A map at the two inclusions, on the elements of the module. -/
theorem exists_coaction {M : ModuleCat.{u} A} (φ : along M (inl k A) ⟶ along M (inr k A)) :
    ∃ a : M ⟶ (scalarsComonad k A).obj M,
      ∀ m, toRight (k := k) A M (a m) = φ (ModuleCat.oneTmul (inl k A).hom.toRingHom M m) := by
  let K := Equiv.ofBijective _ (bijective_toRight (k := k) (S := A) M)
  let o := ModuleCat.oneTmul (inl k A).hom.toRingHom M
  refine ⟨ModuleCat.ofHom (Y := square k M)
    { toFun := fun m => K.symm (φ (o m))
      map_add' := fun m n => K.injective ?_
      map_smul' := fun r m => K.injective ?_ }, fun m => K.apply_symm_apply _⟩
  · refine (K.apply_symm_apply _).trans (Eq.trans ?_ (map_add (toRight (k := k) A M) _ _).symm)
    refine Eq.trans ?_ (congrArg₂ (· + ·) (K.apply_symm_apply _) (K.apply_symm_apply _)).symm
    exact (congrArg φ (map_add o m n)).trans (map_add φ.hom _ _)
  · refine (K.apply_symm_apply _).trans (Eq.trans ?_ ((toRight (k := k) A M).map_smulₛₗ r _).symm)
    refine Eq.trans ?_ (congrArg _ (K.apply_symm_apply _)).symm
    exact (congrArg φ (o.map_smulₛₗ r m)).trans (map_smul φ.hom _ _)

theorem algebraMap_eq (k A S : Type u) [CommRing k] [CommRing A] [CommRing S] [Algebra k A]
    [Algebra k S] : algebraMap k (S ⊗[k] A) = (rightHom k S A).comp (algebraMap k A) :=
  ((Algebra.TensorProduct.includeRight : A →ₐ[k] S ⊗[k] A).comp_algebraMap).symm

/-- The elements of the second extension, as elements of the module over the third tensor power. -/
theorem exists_triple (M : ModuleCat.{u} A) :
    ∃ Θ : (square k (square k M)) →ₛₗ[(leftHom k (A ⊗[k] A) A).comp (leftHom k A A)]
        ((ModuleCat.extendScalars.{u, u, u} (rightHom k (A ⊗[k] A) A)).obj M :
          ModuleCat.{u} ((A ⊗[k] A) ⊗[k] A)), Function.Injective Θ ∧
      ∀ y : square k M, Θ (ModuleCat.oneTmul (algebraMap k A) (ground (square k M)) y) =
        toRight (k := k) (A ⊗[k] A) M (baseMap (algebraMap_eq k A A) (ground M) y) := by
  let e := baseChangeIso (algebraMap_eq k A A) (ground (k := k) M)
  let L := toRight (k := k) A (square k M)
  let Θ := (toRight (k := k) (A ⊗[k] A) M).compAlong (e.hom.hom.compAlong L
    (RingHom.id_comp (leftHom k A A)).symm) rfl
  refine ⟨Θ, (bijective_toRight M).1.comp (e.toLinearEquiv.injective.comp (bijective_toRight _).1),
    fun y => ?_⟩
  refine congrArg (toRight (k := k) (A ⊗[k] A) M) ?_
  exact (congrArg e.hom (toRight_oneTmul (k := k) (S := A) (square k M) y)).trans
    (baseChangeIso_oneTmul_eq _ _ y)

/-- Isomorphisms of the extensions of a module along all pairs of maps of algebras, natural and with
the cocycle condition. -/
structure PairMaps (M : ModuleCat.{u} A) where
  /-- The isomorphism at a pair. -/
  map : ∀ ⦃R : CommAlgCat.{u} k⦄ (f f' : CommAlgCat.of k A ⟶ R), along M f ⟶ along M f'
  natural : ∀ ⦃R R' : CommAlgCat.{u} k⦄ (g : R ⟶ R') (f f' : CommAlgCat.of k A ⟶ R) x,
    baseMap (rfl : (f' ≫ g).hom.toRingHom = _) M (map f f' x) =
      map (f ≫ g) (f' ≫ g) (baseMap (rfl : (f ≫ g).hom.toRingHom = _) M x)
  self : ∀ ⦃R : CommAlgCat.{u} k⦄ (f : CommAlgCat.of k A ⟶ R), map f f = 𝟙 _
  comp : ∀ ⦃R : CommAlgCat.{u} k⦄ (f f' f'' : CommAlgCat.of k A ⟶ R),
    map f f' ≫ map f' f'' = map f f''

namespace PairMaps

variable {M : ModuleCat.{u} A} (c : PairMaps (k := k) M) {R R' : CommAlgCat.{u} k}

theorem natural_oneTmul (g : R ⟶ R') {f f' : CommAlgCat.of k A ⟶ R} {e e' : CommAlgCat.of k A ⟶ R'}
    (h : f ≫ g = e) (h' : f' ≫ g = e')
    (he' : e'.hom.toRingHom = g.hom.toRingHom.comp f'.hom.toRingHom) (m) :
    baseMap he' M (c.map f f' (ModuleCat.oneTmul f.hom.toRingHom M m)) =
      c.map e e' (ModuleCat.oneTmul e.hom.toRingHom M m) := by
  subst h h'
  exact (c.natural g f f' _).trans (congrArg _ (baseMap_oneTmul _ M m))

/-- The coaction: the isomorphism at the two inclusions, on the elements of the module. -/
def coaction : M ⟶ (scalarsComonad k A).obj M :=
  (exists_coaction (c.map (inl k A) (inr k A))).choose

theorem toRight_coaction (m : M) : toRight (k := k) A M (c.coaction m) =
    c.map (inl k A) (inr k A) (ModuleCat.oneTmul (inl k A).hom.toRingHom M m) :=
  (exists_coaction (c.map (inl k A) (inr k A))).choose_spec m

/-- The counit of the comonad is extension along the multiplication of `A`. -/
theorem oneTmul_counit {μ : CommAlgCat.of k (A ⊗[k] A) ⟶ CommAlgCat.of k A}
    (h : inl k A ≫ μ = 𝟙 _)
    (h' : (𝟙 (CommAlgCat.of k A) : CommAlgCat.of k A ⟶ _).hom.toRingHom =
      μ.hom.toRingHom.comp (inr k A).hom.toRingHom) (y : square k M) :
    ModuleCat.oneTmul (𝟙 (CommAlgCat.of k A) : CommAlgCat.of k A ⟶ _).hom.toRingHom M
        ((scalarsComonad k A).ε.app M y) =
      baseMap h' M (toRight (k := k) A M y) := by
  have hl : μ.hom.toRingHom.comp (leftHom k A A) = RingHom.id A :=
    congrArg (fun f : CommAlgCat.of k A ⟶ CommAlgCat.of k A => f.hom.toRingHom) h
  exact LinearMap.congr_fun ((ModuleCat.isSemilinearBaseChange_oneTmul (algebraMap k A)
    (ground M)).hom_ext (ψ := RingHom.id A)
    (g := (ModuleCat.oneTmul (𝟙 (CommAlgCat.of k A) : CommAlgCat.of k A ⟶ _).hom.toRingHom
      M).compAlong ((scalarsComonad k A).ε.app M).hom rfl)
    (g' := (baseMap h' M).compAlong (toRight (k := k) A M) hl.symm) fun m =>
      (congrArg (ModuleCat.oneTmul _ M)
        (ModuleCat.extendRestrictScalarsAdj_counit_app_apply_one_tmul _ M m)).trans
      ((congrArg (baseMap h' M) (toRight_oneTmul M m)).trans (baseMap_oneTmul h' M m)).symm) y

theorem counit : c.coaction ≫ (scalarsComonad k A).ε.app M = 𝟙 _ := by
  let μ : CommAlgCat.of k (A ⊗[k] A) ⟶ CommAlgCat.of k A :=
    CommAlgCat.ofHom (Algebra.TensorProduct.lmul' k)
  have h₁ : inl k A ≫ μ = 𝟙 _ := CommAlgCat.hom_ext (AlgHom.ext fun a => mul_one a)
  have h₂ : inr k A ≫ μ = 𝟙 _ := CommAlgCat.hom_ext (AlgHom.ext fun a => one_mul a)
  have h' : (𝟙 (CommAlgCat.of k A) : CommAlgCat.of k A ⟶ _).hom.toRingHom =
      μ.hom.toRingHom.comp (inr k A).hom.toRingHom := by rw [← h₂]; rfl
  refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
  refine ((ModuleCat.isSemilinearBaseChange_oneTmul _ M).bijective
    (φ := (𝟙 (CommAlgCat.of k A) : CommAlgCat.of k A ⟶ _).hom.toRingHom) Function.bijective_id).1 ?_
  refine (oneTmul_counit h₁ h' (c.coaction m)).trans ?_
  rw [c.toRight_coaction, c.natural_oneTmul μ h₁ h₂, c.self]
  rfl

theorem coassoc : c.coaction ≫ (scalarsComonad k A).δ.app M =
    c.coaction ≫ (scalarsComonad k A).map c.coaction := by
  obtain ⟨Θ, hΘ, hΘ'⟩ := exists_triple (k := k) M
  let p₁₂ : CommAlgCat.of k (A ⊗[k] A) ⟶ CommAlgCat.of k ((A ⊗[k] A) ⊗[k] A) :=
    CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
  let p₁₃ : CommAlgCat.of k (A ⊗[k] A) ⟶ CommAlgCat.of k ((A ⊗[k] A) ⊗[k] A) :=
    CommAlgCat.ofHom (Algebra.TensorProduct.map Algebra.TensorProduct.includeLeft (AlgHom.id k A))
  let p₂₃ : CommAlgCat.of k (A ⊗[k] A) ⟶ CommAlgCat.of k ((A ⊗[k] A) ⊗[k] A) :=
    CommAlgCat.ofHom (Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (AlgHom.id k A))
  let j₃ : CommAlgCat.of k A ⟶ CommAlgCat.of k ((A ⊗[k] A) ⊗[k] A) :=
    CommAlgCat.ofHom Algebra.TensorProduct.includeRight
  have h₁₃ : inl k A ≫ p₁₃ = inl k A ≫ p₁₂ := rfl
  have h₁₃' : inr k A ≫ p₁₃ = j₃ := rfl
  have h₂₃ : inl k A ≫ p₂₃ = inr k A ≫ p₁₂ := rfl
  have h₂₃' : inr k A ≫ p₂₃ = j₃ := rfl
  have l₂₃ : (leftHom k (A ⊗[k] A) A).comp (rightHom k A A) =
    p₂₃.hom.toRingHom.comp (leftHom k A A) := rfl
  have r₂₃ : rightHom k (A ⊗[k] A) A = p₂₃.hom.toRingHom.comp (rightHom k A A) := rfl
  have r₁₃ : rightHom k (A ⊗[k] A) A = p₁₃.hom.toRingHom.comp (rightHom k A A) := rfl
  have e₁ (y : square k M) : Θ (ModuleCat.oneTmul (algebraMap k A) (ground (square k M)) y) =
      baseMap r₂₃ M (toRight (k := k) A M y) := by
    refine (hΘ' y).trans ?_
    exact LinearMap.congr_fun ((ModuleCat.isSemilinearBaseChange_oneTmul (algebraMap k A)
      (ground M)).hom_ext (ψ := (leftHom k (A ⊗[k] A) A).comp (rightHom k A A))
      (g := (toRight (k := k) (A ⊗[k] A) M).compAlong
        (baseMap (algebraMap_eq k A A) (ground M)) rfl)
      (g' := (baseMap r₂₃ M).compAlong (toRight (k := k) A M) l₂₃) fun m =>
        ((congrArg (toRight (k := k) (A ⊗[k] A) M) (baseMap_oneTmul _ (ground M) m)).trans
          (toRight_oneTmul M m)).trans
        ((congrArg (baseMap r₂₃ M) (toRight_oneTmul M m)).trans (baseMap_oneTmul r₂₃ M m)).symm) y
  have r₁₂ : (inr k A ≫ p₁₂).hom.toRingHom = p₁₂.hom.toRingHom.comp (rightHom k A A) := rfl
  have l₁₂ : (leftHom k (A ⊗[k] A) A).comp (leftHom k A A) =
    p₁₂.hom.toRingHom.comp (leftHom k A A) := rfl
  have l₁₃ : (leftHom k (A ⊗[k] A) A).comp (leftHom k A A) =
    p₁₃.hom.toRingHom.comp (leftHom k A A) := rfl
  have hM := ModuleCat.isSemilinearBaseChange_oneTmul (algebraMap k A) (ground M)
  have e₂ (y : square k M) : Θ ((scalarsComonad k A).map c.coaction y) =
      c.map (inr k A ≫ p₁₂) j₃ (baseMap r₁₂ M (toRight (k := k) A M y)) :=
    LinearMap.congr_fun (hM.hom_ext (ψ := (leftHom k (A ⊗[k] A) A).comp (leftHom k A A))
      (g := Θ.compAlong ((scalarsComonad k A).map c.coaction).hom (RingHom.comp_id _).symm)
      (g' := (c.map (inr k A ≫ p₁₂) j₃).hom.compAlong
        ((baseMap r₁₂ M).compAlong (toRight (k := k) A M) l₁₂) (RingHom.id_comp _).symm)
      fun m => by
        have h₁ : Θ ((scalarsComonad k A).map c.coaction
            (ModuleCat.oneTmul (algebraMap k A) (ground M) m)) =
            c.map (inr k A ≫ p₁₂) j₃ (ModuleCat.oneTmul (inr k A ≫ p₁₂).hom.toRingHom M m) :=
          (congrArg Θ (ModuleCat.ExtendScalars.map_tmul (algebraMap k A)
            ((ModuleCat.restrictScalars (algebraMap k A)).map c.coaction) 1 m)).trans
          ((e₁ (c.coaction m)).trans ((congrArg (baseMap r₂₃ M) (c.toRight_coaction m)).trans
            (c.natural_oneTmul p₂₃ h₂₃ h₂₃' r₂₃ m)))
        exact h₁.trans (congrArg (c.map (inr k A ≫ p₁₂) j₃) ((congrArg (baseMap r₁₂ M)
          (toRight_oneTmul M m)).trans (baseMap_oneTmul r₁₂ M m))).symm) y
  have e₃ (y : square k M) : Θ ((scalarsComonad k A).δ.app M y) =
      baseMap r₁₃ M (toRight (k := k) A M y) :=
    LinearMap.congr_fun (hM.hom_ext (ψ := (leftHom k (A ⊗[k] A) A).comp (leftHom k A A))
      (g := Θ.compAlong ((scalarsComonad k A).δ.app M).hom (RingHom.comp_id _).symm)
      (g' := (baseMap r₁₃ M).compAlong (toRight (k := k) A M) l₁₃) fun m => by
        have h₁ : Θ ((scalarsComonad k A).δ.app M
            (ModuleCat.oneTmul (algebraMap k A) (ground M) m)) = ModuleCat.oneTmul _ M m :=
          (congrArg Θ (ModuleCat.ExtendScalars.map_tmul (algebraMap k A)
            ((ModuleCat.extendRestrictScalarsAdj (algebraMap k A)).unit.app (ground M)) 1 m)).trans
          ((e₁ _).trans ((congrArg (baseMap r₂₃ M) (toRight_oneTmul M m)).trans
            (baseMap_oneTmul r₂₃ M m)))
        exact h₁.trans ((congrArg (baseMap r₁₃ M) (toRight_oneTmul M m)).trans
          (baseMap_oneTmul r₁₃ M m)).symm) y
  refine ModuleCat.hom_ext (LinearMap.ext fun m => hΘ ?_)
  have h := c.toRight_coaction m
  refine (e₃ _).trans (Eq.trans ?_ (e₂ _).symm)
  refine (congrArg (baseMap r₁₃ M) h).trans ((c.natural_oneTmul p₁₃ h₁₃ h₁₃' r₁₃ m).trans ?_)
  refine Eq.trans ?_ (congrArg (c.map (inr k A ≫ p₁₂) j₃) ((congrArg (baseMap r₁₂ M) h).trans
    (c.natural_oneTmul p₁₂ rfl rfl r₁₂ m))).symm
  exact (ConcreteCategory.congr_hom (c.comp (inl k A ≫ p₁₂) (inr k A ≫ p₁₂) j₃) _).symm

/-- The coalgebra of a family of isomorphisms. -/
def coalgebra : (scalarsComonad k A).Coalgebra where
  A := M
  a := c.coaction
  counit := c.counit
  coassoc := c.coassoc

variable {M' : ModuleCat.{u} A} (c' : PairMaps (k := k) M') (t : M ⟶ M')

theorem toRight_map (y : square k M) : toRight (k := k) A M' ((scalarsComonad k A).map t y) =
    (ModuleCat.extendScalars (rightHom k A A)).map t (toRight (k := k) A M y) :=
  LinearMap.congr_fun ((ModuleCat.isSemilinearBaseChange_oneTmul (algebraMap k A)
    (ground M)).hom_ext (ψ := leftHom k A A)
    (g := (toRight (k := k) A M').compAlong ((scalarsComonad k A).map t).hom
      (RingHom.comp_id _).symm)
    (g' := ((ModuleCat.extendScalars (rightHom k A A)).map t).hom.compAlong (toRight (k := k) A M)
      (RingHom.id_comp _).symm) fun m => by
        have h₁ : (scalarsComonad k A).map t (ModuleCat.oneTmul (algebraMap k A) (ground M) m) =
            ModuleCat.oneTmul (algebraMap k A) (ground M') (t m) :=
          ModuleCat.ExtendScalars.map_tmul (algebraMap k A)
            ((ModuleCat.restrictScalars (algebraMap k A)).map t) 1 m
        have h₂ : (ModuleCat.extendScalars (rightHom k A A)).map t (ModuleCat.oneTmul
            (rightHom k A A) M m) = ModuleCat.oneTmul (rightHom k A A) M' (t m) :=
          ModuleCat.ExtendScalars.map_tmul (rightHom k A A) t 1 m
        exact ((congrArg (toRight (k := k) A M') h₁).trans
          (toRight_oneTmul (k := k) (S := A) M' (t m))).trans
            ((congrArg ((ModuleCat.extendScalars (rightHom k A A)).map t)
              (toRight_oneTmul (k := k) (S := A) M m)).trans h₂).symm) y

theorem map_oneTmul {R : Type u} [CommRing R] (f : A →+* R) (m : M) :
    (ModuleCat.extendScalars f).map t (ModuleCat.oneTmul f M m) = ModuleCat.oneTmul f M' (t m) :=
  ModuleCat.ExtendScalars.map_tmul f t 1 m

/-- The maps of coalgebras are the maps of modules that commute with all isomorphisms. -/
theorem coaction_comp_iff : c.coaction ≫ (scalarsComonad k A).map t = t ≫ c'.coaction ↔
    ∀ ⦃R : CommAlgCat.{u} k⦄ (f f' : CommAlgCat.of k A ⟶ R),
      (ModuleCat.extendScalars f.hom.toRingHom).map t ≫ c'.map f f' =
        c.map f f' ≫ (ModuleCat.extendScalars f'.hom.toRingHom).map t := by
  constructor
  · intro h R f f'
    have hc (x : A) (y : A) : Commute (f.hom x) (f'.hom y) := Commute.all _ _
    let g : CommAlgCat.of k (A ⊗[k] A) ⟶ R :=
      CommAlgCat.ofHom (Algebra.TensorProduct.lift f.hom f'.hom hc)
    have h₁ : inl k A ≫ g = f :=
      CommAlgCat.hom_ext (Algebra.TensorProduct.lift_comp_includeLeft f.hom f'.hom hc)
    have h₂ : inr k A ≫ g = f' :=
      CommAlgCat.hom_ext (Algebra.TensorProduct.lift_comp_includeRight' f.hom f'.hom hc)
    have r : f'.hom.toRingHom = g.hom.toRingHom.comp (rightHom k A A) := by rw [← h₂]; rfl
    refine ModuleCat.hom_ext ((ModuleCat.isSemilinearBaseChange_oneTmul _ M).hom_ext fun m => ?_)
    have e₁ := c'.natural_oneTmul g h₁ h₂ r (t m)
    have e₂ := c.natural_oneTmul g h₁ h₂ r m
    have e₃ : c'.map (inl k A) (inr k A) (ModuleCat.oneTmul (inl k A).hom.toRingHom M' (t m)) =
        (ModuleCat.extendScalars (rightHom k A A)).map t
          (c.map (inl k A) (inr k A) (ModuleCat.oneTmul (inl k A).hom.toRingHom M m)) :=
      (c'.toRight_coaction (t m)).symm.trans
        ((congrArg (toRight (k := k) A M') (ConcreteCategory.congr_hom h m).symm).trans
          ((toRight_map t (c.coaction m)).trans (congrArg _ (c.toRight_coaction m))))
    refine (congrArg (c'.map f f') (map_oneTmul t _ m)).trans (e₁.symm.trans ?_)
    refine (congrArg (baseMap r M') e₃).trans ((baseMap_map r t _).trans ?_)
    exact congrArg ((ModuleCat.extendScalars f'.hom.toRingHom).map t) e₂
  · intro h
    refine ModuleCat.hom_ext (LinearMap.ext fun m => (bijective_toRight M').1 ?_)
    refine (toRight_map t (c.coaction m)).trans ?_
    refine (congrArg _ (c.toRight_coaction m)).trans (Eq.trans ?_ (c'.toRight_coaction (t m)).symm)
    refine (ConcreteCategory.congr_hom (h (inl k A) (inr k A)) _).symm.trans ?_
    exact congrArg (c'.map (inl k A) (inr k A)) (map_oneTmul t _ m)

/-- The coaction of a module that is extended from `k`. -/
theorem coaction_eq {N : ModuleCat.{u} k}
    (c : PairMaps (k := k) ((ModuleCat.extendScalars.{u, u, u} (algebraMap k A)).obj N))
    (h : algebraMap k (A ⊗[k] A) = (inl k A).hom.toRingHom.comp (algebraMap k A))
    (h' : algebraMap k (A ⊗[k] A) = (inr k A).hom.toRingHom.comp (algebraMap k A))
    (hc : c.map (inl k A) (inr k A) = (baseChangeIso h N).hom ≫ (baseChangeIso h' N).inv) :
    c.coaction = (ModuleCat.extendScalars (algebraMap k A)).map
      ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap k A)).unit.app N) := by
  refine ModuleCat.hom_ext ((ModuleCat.isSemilinearBaseChange_oneTmul (algebraMap k A) N).hom_ext
    fun n => (bijective_toRight _).1 ?_)
  refine (c.toRight_coaction _).trans ((ConcreteCategory.congr_hom hc _).trans (Eq.symm ?_))
  refine (congrArg (toRight (k := k) A _) (ModuleCat.ExtendScalars.map_tmul (algebraMap k A)
    ((ModuleCat.extendRestrictScalarsAdj (algebraMap k A)).unit.app N) 1 n)).trans ?_
  refine (toRight_oneTmul _ _).trans (Eq.symm ?_)
  refine (congrArg (baseChangeIso h' N).inv (baseChangeIso_oneTmul h N n)).trans ?_
  exact (congrArg _ (baseChangeIso_oneTmul h' N n).symm).trans
    (ConcreteCategory.congr_hom (baseChangeIso h' N).hom_inv_id _)

end PairMaps

end DerivedGeometry.ModuleDescent
