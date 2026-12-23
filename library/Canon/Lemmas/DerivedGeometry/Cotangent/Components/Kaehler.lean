import Canon.Lemmas.DerivedGeometry.Cotangent.Components.DerivationAlgebra
import Canon.Lemmas.DerivedGeometry.Cotangent.Components.Universal
import Mathlib.RingTheory.Kaehler.Basic

/-!
# The components of a cotangent complex are Kähler differentials

Read in the ordinary algebras and module of components, the universal property of a cotangent
complex says that the derivation on components is universal among derivations into ordinary
modules, so its module is the module of Kähler differentials.

## Main results

* `DerivedGeometry.Cotangent.existsUnique_linearMap`.
* `DerivedGeometry.Cotangent.exists_inducesOnComponents_kaehler`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  InfinityCat

noncomputable section

namespace DerivedGeometry

open PolynomialModuleCat

variable {k : Type u} [CommRing k]

/-- The zero section is natural in the presheaf on pairs. -/
theorem zeroSectionMap_naturality {P Q : (PolynomialModuleCat k)ᵒᵖ ⥤ Type u} (η : P ⟶ Q) :
    zeroSectionMap P ≫ Functor.whiskerLeft (differentials k).op η =
      Functor.whiskerLeft (zeroModule k).op η ≫ zeroSectionMap Q :=
  NatTrans.ext (funext fun _ => η.naturality _)

/-- The projection is natural in the presheaf on pairs. -/
theorem squareZeroProjectionMap_naturality {P Q : (PolynomialModuleCat k)ᵒᵖ ⥤ Type u} (η : P ⟶ Q) :
    squareZeroProjectionMap P ≫ Functor.whiskerLeft (zeroModule k).op η =
      Functor.whiskerLeft (differentials k).op η ≫ squareZeroProjectionMap Q :=
  NatTrans.ext (funext fun _ => η.naturality _)

namespace PolynomialModuleCat

variable {B M N : Type u} [CommRing B] [Algebra k B] [AddCommGroup M] [Module B M] [AddCommGroup N]
  [Module B N]

/-- The map of points of pairs of a linear map. -/
def pointsMap (L : M →ₗ[B] N) : points (k := k) B M ⟶ points B N where
  app P := ↾fun (x : (P.unop.algebra.Ring →ₐ[k] B) × (Fin P.unop.rank → M)) =>
    ((x.1, fun i => L (x.2 i)) : (P.unop.algebra.Ring →ₐ[k] B) × (Fin P.unop.rank → N))
  naturality P Q u := by
    apply ConcreteCategory.hom_ext
    intro (x : (P.unop.algebra.Ring →ₐ[k] B) × (Fin P.unop.rank → M))
    refine Prod.ext rfl (funext fun (i : Fin Q.unop.rank) => ?_)
    change L (∑ j, x.1 (u.unop.matrix i j) • x.2 j) = ∑ j, x.1 (u.unop.matrix i j) • L (x.2 j)
    simp

theorem pointsMap_id : pointsMap (k := k) (LinearMap.id : M →ₗ[B] M) = 𝟙 _ := rfl

theorem pointsMap_comp {N' : Type u} [AddCommGroup N'] [Module B N'] (L : M →ₗ[B] N)
    (L' : N →ₗ[B] N') : pointsMap (k := k) L ≫ pointsMap L' = pointsMap (L' ∘ₗ L) := rfl

/-- The isomorphism of points of pairs of a linear equivalence. -/
def pointsIso (e : M ≃ₗ[B] N) : points (k := k) B M ≅ points B N where
  hom := pointsMap e.toLinearMap
  inv := pointsMap e.symm.toLinearMap
  hom_inv_id := by
    rw [pointsMap_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap,
      pointsMap_id]
  inv_hom_id := by
    rw [pointsMap_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap,
      pointsMap_id]

/-- At zero modules the maps of linear maps agree. -/
theorem whiskerLeft_pointsMap (L L' : M →ₗ[B] N) :
    Functor.whiskerLeft (zeroModule k).op (pointsMap L) =
      Functor.whiskerLeft (zeroModule k).op (pointsMap L') :=
  NatTrans.ext (funext fun R => by
    apply ConcreteCategory.hom_ext
    intro (x : (R.unop.Ring →ₐ[k] B) × (Fin 0 → M))
    exact Prod.ext rfl (funext fun i : Fin 0 => i.elim0))

end PolynomialModuleCat

namespace Cotangent

variable {A₀ B₀ M₀ : Type u} [CommRing A₀] [CommRing B₀] [Algebra k A₀] [Algebra k B₀]
  [Algebra A₀ B₀] [IsScalarTower k A₀ B₀] [AddCommGroup M₀] [Module B₀ M₀] [Module A₀ M₀]
  {N : Type u} [AddCommGroup N] [Module B₀ N] [Module A₀ N]

omit [Module A₀ M₀] [Module A₀ N] in
theorem structureMap_pointsMap (L : M₀ →ₗ[B₀] N) :
    structureMap k A₀ B₀ M₀ ≫ Functor.whiskerLeft (zeroModule k).op (pointsMap L) =
      structureMap k A₀ B₀ N :=
  NatTrans.ext (funext fun R => by
    apply ConcreteCategory.hom_ext
    intro (x : R.unop.Ring →ₐ[k] A₀)
    exact Prod.ext rfl (funext fun i : Fin 0 => i.elim0))

theorem derivationMap_pointsMap {D : Derivation A₀ B₀ M₀} {D' : Derivation A₀ B₀ N}
    (L : M₀ →ₗ[B₀] N) (hL : ∀ b, L (D b) = D' b) :
    derivationMap (k := k) D ≫ Functor.whiskerLeft (differentials k).op (pointsMap L) =
      Functor.whiskerLeft (zeroModule k).op (pointsMap L) ≫ derivationMap D' :=
  NatTrans.ext (funext fun R => by
    apply ConcreteCategory.hom_ext
    intro (x : (R.unop.Ring →ₐ[k] B₀) × (Fin 0 → M₀))
    exact Prod.ext rfl (funext fun _ => hL _))

variable {f : (animatedAlgebraMaps k) _⦋0⦌} {d : (derivationsOf f) _⦋0⦌}
  {a : animatedAlgebras.components (derivationsOf.source d) ≅ PolynomialAlgebraCat.points A₀}
  {l : animatedModules.components (derivationsOf.pair d) ≅ PolynomialModuleCat.points B₀ M₀}
  {D : Derivation A₀ B₀ M₀}

theorem componentsBase_eq (h : derivationsOf.InducesOnComponents d a l D) :
    derivations.componentsBase d.1 ≫ Functor.whiskerLeft (zeroModule k).op l.hom =
      a.hom ≫ structureMap k A₀ B₀ M₀ := by
  refine NatTrans.ext (funext fun R => ?_)
  obtain ⟨R⟩ := R
  apply ConcreteCategory.hom_ext
  intro x
  exact Prod.ext (h.1 R x) (funext fun i : Fin 0 => i.elim0)

theorem componentsValue_eq (h : derivationsOf.InducesOnComponents d a l D) :
    derivations.componentsValue d.1 ≫ Functor.whiskerLeft (differentials k).op l.hom =
      Functor.whiskerLeft (zeroModule k).op l.hom ≫ derivationMap D := by
  refine NatTrans.ext (funext fun R => ConcreteCategory.hom_ext _ _ fun y => ?_)
  exact h.2 R.unop y

/-- A derivation with a universal property on components is universal. -/
theorem existsUnique_linearMap_of_components
    {A : (PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u} {X Y : (PolynomialModuleCat k)ᵒᵖ ⥤ Type u}
    {β : A ⟶ (zeroModule k).op ⋙ X} {v : (zeroModule k).op ⋙ X ⟶ (differentials k).op ⋙ X}
    {a : A ≅ PolynomialAlgebraCat.points A₀} {l : X ≅ points B₀ M₀}
    (q : Y ≅ points (k := k) B₀ N) {D : Derivation A₀ B₀ M₀}
    (hβ : β ≫ Functor.whiskerLeft (zeroModule k).op l.hom = a.hom ≫ structureMap k A₀ B₀ M₀)
    (hv : v ≫ Functor.whiskerLeft (differentials k).op l.hom =
      Functor.whiskerLeft (zeroModule k).op l.hom ≫ derivationMap D)
    (hU : ∀ (φ₂ : (zeroModule k).op ⋙ X ⟶ (zeroModule k).op ⋙ Y)
      (φ₁ : (zeroModule k).op ⋙ X ⟶ (differentials k).op ⋙ Y),
      β ≫ φ₁ = β ≫ φ₂ ≫ zeroSectionMap Y → φ₁ ≫ squareZeroProjectionMap Y = φ₂ →
        ∃! γ : X ⟶ Y, Functor.whiskerLeft (zeroModule k).op γ = φ₂ ∧
          v ≫ Functor.whiskerLeft (differentials k).op γ = φ₁)
    (D' : Derivation A₀ B₀ N) :
    ∃! L : M₀ →ₗ[B₀] N, ∀ b, L (D b) = D' b := by
  let P₀ : (zeroModule k).op ⋙ X ⟶ (zeroModule k).op ⋙ points B₀ N :=
    Functor.whiskerLeft (zeroModule k).op l.hom ≫
      Functor.whiskerLeft (zeroModule k).op (pointsMap (0 : M₀ →ₗ[B₀] N))
  let φ₂ := P₀ ≫ Functor.whiskerLeft (zeroModule k).op q.inv
  let φ₁ := P₀ ≫ derivationMap D' ≫ Functor.whiskerLeft (differentials k).op q.inv
  have hq : ∀ (G : PolynomialAlgebraCat k ⥤ PolynomialModuleCat k),
      Functor.whiskerLeft G.op q.inv ≫ Functor.whiskerLeft G.op q.hom = 𝟙 _ := fun G => by
    rw [← Functor.whiskerLeft_comp, q.inv_hom_id, Functor.whiskerLeft_id']
  have hpr : derivationMap D' ≫ squareZeroProjectionMap (points (k := k) B₀ N) = 𝟙 _ :=
    derivationMap_projection D'
  have hzs : structureMap k A₀ B₀ N ≫ derivationMap D' =
      structureMap k A₀ B₀ N ≫ zeroSectionMap (points (k := k) B₀ N) :=
    (structureMap_zeroSection D').symm
  have h₁ : φ₁ ≫ squareZeroProjectionMap Y = φ₂ := by
    simp only [φ₁, φ₂, Category.assoc, ← squareZeroProjectionMap_naturality]
    rw [reassoc_of% hpr]
  have h₀ : β ≫ φ₁ = β ≫ φ₂ ≫ zeroSectionMap Y := by
    simp only [φ₁, φ₂, P₀, Category.assoc, ← zeroSectionMap_naturality]
    rw [reassoc_of% hβ, reassoc_of% hβ, reassoc_of% (structureMap_pointsMap (0 : M₀ →ₗ[B₀] N)),
      reassoc_of% (structureMap_pointsMap (0 : M₀ →ₗ[B₀] N)), reassoc_of% hzs]
  obtain ⟨γ, ⟨hγ₂, hγ₁⟩, hγ⟩ := hU φ₂ φ₁ h₀ h₁
  -- the map of components of a linear map
  have hL : ∀ L : M₀ →ₗ[B₀] N, (∀ b, L (D b) = D' b) → l.hom ≫ pointsMap L ≫ q.inv = γ := by
    refine fun L hL => hγ _ ⟨?_, ?_⟩
    · simp only [φ₂, P₀, Functor.whiskerLeft_comp, whiskerLeft_pointsMap L 0, Category.assoc]
    · simp only [φ₁, P₀, Functor.whiskerLeft_comp, Category.assoc]
      rw [reassoc_of% hv, reassoc_of% (derivationMap_pointsMap (k := k) L hL),
        whiskerLeft_pointsMap L 0]
  let Ψ : points (k := k) B₀ M₀ ⟶ points B₀ N := l.inv ≫ γ ≫ q.hom
  obtain ⟨φ, g, hg⟩ := exists_map_points Ψ
  have hΨ₂ : Functor.whiskerLeft (zeroModule k).op Ψ =
      Functor.whiskerLeft (zeroModule k).op (pointsMap (0 : M₀ →ₗ[B₀] N)) := by
    simp only [Ψ, Functor.whiskerLeft_comp, hγ₂, φ₂, P₀, Category.assoc, hq, Category.comp_id]
    rw [← Category.assoc, ← Functor.whiskerLeft_comp, l.inv_hom_id, Functor.whiskerLeft_id',
      Category.id_comp]
  have hΨ₁ : derivationMap D ≫ Functor.whiskerLeft (differentials k).op Ψ =
      Functor.whiskerLeft (zeroModule k).op (pointsMap (0 : M₀ →ₗ[B₀] N)) ≫ derivationMap D' := by
    rw [← cancel_epi (Functor.whiskerLeft (zeroModule k).op l.hom), ← Category.assoc, ← hv,
      Category.assoc, ← Functor.whiskerLeft_comp]
    simp only [Ψ, Iso.hom_inv_id_assoc, Functor.whiskerLeft_comp]
    rw [reassoc_of% hγ₁]
    simp only [φ₁, P₀, Category.assoc, hq, Category.comp_id]
  have hφ : ∀ b, φ b = b := fun b => by
    let t : (MvPolynomial (Fin 1) k →ₐ[k] B₀) × (Fin 0 → M₀) :=
      (MvPolynomial.aeval fun _ => b, Fin.elim0)
    have e := congrArg Prod.fst
      (ConcreteCategory.congr_hom (NatTrans.congr_app hΨ₂ (op ⟨1⟩)) t)
    have e' : φ.comp (MvPolynomial.aeval fun _ : Fin 1 => b) =
        (MvPolynomial.aeval fun _ : Fin 1 => b) :=
      ((congrArg Prod.fst (hg ((zeroModule k).obj ⟨1⟩) t)).symm.trans e)
    simpa using DFunLike.congr_fun e' (MvPolynomial.X (0 : Fin 1))
  let G : M₀ →ₗ[B₀] N :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun r m => (g.map_smulₛₗ r m).trans (congrArg (· • g m) (hφ r)) }
  have hG : ∀ b, G (D b) = D' b := fun b => by
    let t : (MvPolynomial (Fin 1) k →ₐ[k] B₀) × (Fin 0 → M₀) :=
      (MvPolynomial.aeval fun _ => b, Fin.elim0)
    have e := congrArg Prod.snd
      (ConcreteCategory.congr_hom (NatTrans.congr_app hΨ₁ (op ⟨1⟩)) t)
    have e' : (fun i : Fin 1 => g (D ((MvPolynomial.aeval fun _ : Fin 1 => b)
          (MvPolynomial.X (R := k) i)))) =
        fun i : Fin 1 => D' ((MvPolynomial.aeval fun _ : Fin 1 => b) (MvPolynomial.X (R := k) i)) :=
      ((congrArg Prod.snd (hg ((differentials k).obj ⟨1⟩) _)).symm.trans e)
    simpa [G] using congrFun e' (0 : Fin 1)
  refine ⟨G, hG, fun L hL' => ?_⟩
  have e := (hL L hL').trans (hL G hG).symm
  rw [cancel_epi, cancel_mono] at e
  refine LinearMap.ext fun m => ?_
  exact congrFun (congrArg Prod.snd (ConcreteCategory.congr_hom (NatTrans.congr_app e
    (op (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k)))
      ((MvPolynomial.aeval fun i : Fin 0 => i.elim0, fun _ => m) :
        (MvPolynomial (Fin 0) k →ₐ[k] B₀) × (Fin 1 → M₀)))) (0 : Fin 1)

/-- **The derivation on components of a cotangent complex is universal.** -/
theorem existsUnique_linearMap {x : (trianglesUnder f) _⦋0⦌} (hx : IsStronglyInitial x)
    (hd : IsCotangentComplex f d) (h : derivationsOf.InducesOnComponents d a l D)
    (D' : Derivation A₀ B₀ N) :
    ∃! L : M₀ →ₗ[B₀] N, ∀ b, L (D b) = D' b :=
  existsUnique_linearMap_of_components (componentsOfModuleIso (k := k) B₀ N)
    (componentsBase_eq h) (componentsValue_eq h)
    (existsUnique_componentsMap d B₀ N hx hd) D'

/-- **The components of a cotangent complex are the Kähler differentials**, with the classical
universal derivation. -/
theorem exists_inducesOnComponents_kaehler (f : (animatedAlgebraMaps k) _⦋0⦌)
    (d : (derivationsOf f) _⦋0⦌)
    (hu : ∀ U, ∃ x : (underObjects (squareZeroTriangle k) U) _⦋0⦌, IsStronglyInitial x)
    (hd : IsCotangentComplex f d) :
    ∃ (A₀ B₀ : Type u) (_ : CommRing A₀) (_ : CommRing B₀) (_ : Algebra k A₀)
      (_ : Algebra k B₀) (_ : Algebra A₀ B₀) (_ : IsScalarTower k A₀ B₀),
      ∃ a l, derivationsOf.InducesOnComponents (A₀ := A₀) (B₀ := B₀)
        (M₀ := KaehlerDifferential A₀ B₀) d a l (KaehlerDifferential.D A₀ B₀) := by
  obtain ⟨A₀, B₀, M₀, _, _, _, _, _, _, _, _, _, _, D, a, l, h⟩ :=
    derivationsOf.exists_inducesOnComponents d
  obtain ⟨x, hx⟩ := hu (SSet.diagramVertex (topTriangle f))
  obtain ⟨L, hL, -⟩ := existsUnique_linearMap hx hd h (KaehlerDifferential.D A₀ B₀)
  let L' : KaehlerDifferential A₀ B₀ →ₗ[B₀] M₀ := D.liftKaehlerDifferential
  have hL' : ∀ b, L' (KaehlerDifferential.D A₀ B₀ b) = D b :=
    D.liftKaehlerDifferential_comp_D
  have e₁ : L' ∘ₗ L = LinearMap.id :=
    (existsUnique_linearMap hx hd h D).unique
      (fun b => (congrArg L' (hL b)).trans (hL' b)) (fun _ => rfl)
  have e₂ : L ∘ₗ L' = LinearMap.id :=
    Derivation.liftKaehlerDifferential_unique _ _ (Derivation.ext fun b =>
      (congrArg L (hL' b)).trans (hL b))
  refine ⟨A₀, B₀, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, a, l ≪≫ pointsIso (LinearEquiv.ofLinearMap L L' e₂ e₁), ?_, fun R y => ?_⟩
  · exact fun R t => h.1 R t
  · exact (congrArg ((pointsIso (LinearEquiv.ofLinearMap L L' e₂ e₁)).hom.app _) (h.2 R y)).trans
      (Prod.ext rfl (funext fun i => hL _))

end Cotangent

end DerivedGeometry
