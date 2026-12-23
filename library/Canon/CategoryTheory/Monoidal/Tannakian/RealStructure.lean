import Canon.CategoryTheory.Monoidal.Tannakian.FiberFunctor
import Canon.AlgebraicGeometry.Group.Reductive.RealForm
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

universe w v₁ v₂ v₃ u₁ u₂ u₃ u₄

open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal

namespace CategoryTheory

variable {k : Type w} [Field k]

/-- A `ρ`-semilinear *tensor involution* of a `k`-linear symmetric tensor category `C`: an exact
additive symmetric tensor functor `θ` with `θ (c f) = ρ(c) θ f`, and a tensor isomorphism
`e : θθ ≅ 1` satisfying the canonical axiom `e_{θX} = θ(e_X)` (the two `θθθ ≅ θ` agree). For
`ρ = id` an involution of the Tannakian category; for `ρ = conj` an antilinear one (real structure).
See more: Simpson, *Higgs bundles and local systems* (1992), §6, p. 72, prose.
Catalogue: rt-def-involution-tannakian-category-commuting-antilinear-involutio. -/
structure TensorInvolution (k : Type w) [Field k] (ρ : k →+* k) (C : Type u₁) [Category.{v₁} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] where
  /-- The involution `θ : C ⥤ C`. -/
  toFunctor : C ⥤ C
  [braided : toFunctor.Braided]
  [additive : toFunctor.Additive]
  map_smul : ∀ {X Y : C} (c : k) (f : X ⟶ Y), toFunctor.map (c • f) = ρ c • toFunctor.map f
  [preservesFiniteLimits : PreservesFiniteLimits toFunctor]
  [preservesFiniteColimits : PreservesFiniteColimits toFunctor]
  /-- The isomorphism `e : θθ ≅ 1`. -/
  iso : toFunctor ⋙ toFunctor ≅ 𝟭 C
  isMonoidal_iso : NatTrans.IsMonoidal iso.hom
  iso_hom_app_obj : ∀ X, iso.hom.app (toFunctor.obj X) = toFunctor.map (iso.hom.app X)

attribute [instance] TensorInvolution.braided TensorInvolution.additive
  TensorInvolution.isMonoidal_iso TensorInvolution.preservesFiniteLimits
  TensorInvolution.preservesFiniteColimits

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [CategoryTheory.Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- A linear involution `θ` *commutes* with the involution `σ` along a tensor isomorphism
`κ : θσ ≅ σθ` when the three isomorphisms `θσθσ ≅ 1` agree: `κ` on the first `θσ`, `κ` on the
second, and `κ⁻¹` on the middle `σθ`, each followed by `e_θ`, `e_σ`. Then `θσ` is an involution.
See more: Simpson, *Higgs bundles and local systems* (1992), §6, p. 72, prose.
Catalogue: rt-def-involution-tannakian-category-commuting-antilinear-involutio. -/
structure TensorInvolution.Commutation {ρ : k →+* k} (θ : TensorInvolution k (RingHom.id k) C)
    (σ : TensorInvolution k ρ C) where
  /-- The isomorphism `κ_X : θσX ≅ σθX`. -/
  κ : σ.toFunctor ⋙ θ.toFunctor ≅ θ.toFunctor ⋙ σ.toFunctor
  isMonoidal_κ : NatTrans.IsMonoidal κ.hom
  first_eq_middle : ∀ X, κ.hom.app (θ.toFunctor.obj (σ.toFunctor.obj X)) ≫
      σ.toFunctor.map (θ.iso.hom.app (σ.toFunctor.obj X)) ≫ σ.iso.hom.app X =
    θ.toFunctor.map (κ.inv.app (σ.toFunctor.obj X)) ≫
      θ.iso.hom.app (σ.toFunctor.obj (σ.toFunctor.obj X)) ≫ σ.iso.hom.app X
  second_eq_middle : ∀ X, θ.toFunctor.map (σ.toFunctor.map (κ.hom.app X)) ≫
      θ.toFunctor.map (σ.iso.hom.app (θ.toFunctor.obj X)) ≫ θ.iso.hom.app X =
    θ.toFunctor.map (κ.inv.app (σ.toFunctor.obj X)) ≫
      θ.iso.hom.app (σ.toFunctor.obj (σ.toFunctor.obj X)) ≫ σ.iso.hom.app X

/-- Composites of identities, for identifications that are identities of underlying objects. -/
theorem _root_.ComplementaryLemmas.id_comp_id_tensor {V : Type u₁} [Category.{v₁} V] [MonoidalCategory V]
    (A B : V) : 𝟙 (A ⊗ B) ≫ 𝟙 (A ⊗ B) = (𝟙 A ⊗ₘ 𝟙 B) ≫ 𝟙 (A ⊗ B) := by simp

/-- A family `v` of commuting *involutions* of a tensor category `Y`: tensor functors `v_i`
(`i : ι`) that respect the commutativity constraint, with tensor isomorphisms `e_i : v_i v_i ≅ 1`
for which the two `v_i v_i v_i ≅ v_i` agree, and tensor isomorphisms `κ_{ij} : v_j v_i ≅ v_i v_j`
with `κ_{ii} = 1` and `κ_{ji} = κ_{ij}⁻¹` for which the two `v_j v_i v_i ≅ v_j` agree and the two
`v_k v_j v_i ≅ v_i v_j v_k` agree. The structure maps of `v_i` are invertible because `v_i v_i ≅ 1`.
`Y` need not be linear or abelian, and which `v_i` are linear and which antilinear is not recorded.
See more: Simpson, *Higgs bundles and local systems* (1992), p. 87, prose.
Catalogue: rt-def-v-structure-tensor-functor. -/
structure InvolutionFamily (ι : Type u₃) (Y : Type u₁) [Category.{v₁} Y] [MonoidalCategory Y]
    [BraidedCategory Y] where
  /-- The involutions `v_i`. -/
  v : ι → Y ⥤ Y
  [laxMonoidal : ∀ i, (v i).LaxMonoidal]
  map_braiding : ∀ i (X Z : Y), μ (v i) X Z ≫ (v i).map (β_ X Z).hom =
    (β_ ((v i).obj X) ((v i).obj Z)).hom ≫ μ (v i) Z X := by cat_disch
  /-- The isomorphisms `v_i v_i ≅ 1`. -/
  e : ∀ i, v i ⋙ v i ≅ 𝟭 Y
  isMonoidal_e : ∀ i, NatTrans.IsMonoidal (e i).hom := by intro; constructor <;> cat_disch
  e_hom_app_obj : ∀ i X, (e i).hom.app ((v i).obj X) = (v i).map ((e i).hom.app X) := by cat_disch
  /-- The commutation constraints. -/
  κ : ∀ i j, v i ⋙ v j ≅ v j ⋙ v i
  isMonoidal_κ : ∀ i j, NatTrans.IsMonoidal (κ i j).hom := by intros; constructor <;> cat_disch
  κ_self : ∀ i, κ i i = Iso.refl _ := by cat_disch
  κ_symm : ∀ i j, (κ i j).symm = κ j i := by cat_disch
  κ_e : ∀ i j, i ≠ j → ∀ X, (κ i j).hom.app ((v i).obj X) ≫ (v i).map ((κ i j).hom.app X) ≫
    (e i).hom.app ((v j).obj X) = (v j).map ((e i).hom.app X) := by cat_disch
  κ_κ : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ X,
    (v k).map ((κ i j).hom.app X) ≫ (κ i k).hom.app ((v j).obj X) ≫ (v i).map ((κ j k).hom.app X) =
    (κ j k).hom.app ((v i).obj X) ≫ (v j).map ((κ i k).hom.app X) ≫
      (κ i j).hom.app ((v k).obj X) := by cat_disch

attribute [instance] InvolutionFamily.laxMonoidal

/-- The involution `(σ, e_σ)` as a `Unit`-indexed family.
See more: Simpson, *Higgs bundles and local systems* (1992), §6, p. 71-72, prose.
Catalogue: rt-def-real-structure-fiber-functor-canonical-involution-iota-vect. -/
abbrev TensorInvolution.toInvolutionFamily {ρ : k →+* k} (σ : TensorInvolution k ρ C) :
    InvolutionFamily Unit C where
  v _ := σ.toFunctor
  map_braiding _ := Functor.LaxBraided.braided
  e _ := σ.iso
  isMonoidal_e _ := σ.isMonoidal_iso
  e_hom_app_obj _ := σ.iso_hom_app_obj
  κ _ _ := Iso.refl _

/-- The trivial `v` on `Y`: every `v_i` is the identity (Simpson's `v = C` on `Vect`, `Vect(X)`).
See more: Simpson, *Higgs bundles and local systems* (1992), §6, p. 72, prose.
Catalogue: rt-def-theta-structure-fiber-functor. -/
abbrev InvolutionFamily.trivial (ι : Type u₃) (Y : Type u₁) [Category.{v₁} Y] [MonoidalCategory Y]
    [BraidedCategory Y] : InvolutionFamily ι Y where
  v _ := 𝟭 Y
  e _ := Functor.leftUnitor _
  κ _ _ := Iso.refl _

/-- A *`v`-structure* on a tensor functor `f : Y ⥤ Y'`: tensor isomorphisms `ψ_i : f v_i ≅ v_i f`
such that the two isomorphisms `v_i v_i f ≅ f` agree (`f(e_i) = v_i(ψ_i) ψ_i e'_i`), and, for
`i ≠ j`, the two `f v_j v_i ≅ v_i v_j f` built from `ψ_i`, `ψ_j` and `κ_{ij}`, `κ'_{ij}` agree.
See more: Simpson, *Higgs bundles and local systems* (1992), p. 87, prose.
Catalogue: rt-def-v-structure-tensor-functor. -/
structure Functor.VStructure {ι : Type u₃} {Y : Type u₁} [Category.{v₁} Y] [MonoidalCategory Y]
    [BraidedCategory Y] {Y' : Type u₂} [Category.{v₂} Y'] [MonoidalCategory Y'] [BraidedCategory Y']
    (f : Y ⥤ Y') [f.LaxMonoidal]
    (vY : InvolutionFamily ι Y) (vY' : InvolutionFamily ι Y') where
  /-- The isomorphisms `ψ_i : f v_i ≅ v_i f`. -/
  ψ : ∀ i, vY.v i ⋙ f ≅ f ⋙ vY'.v i
  isMonoidal_ψ : ∀ i, NatTrans.IsMonoidal (ψ i).hom
  map_e : ∀ i X, f.map ((vY.e i).hom.app X) = (ψ i).hom.app ((vY.v i).obj X) ≫
    (vY'.v i).map ((ψ i).hom.app X) ≫ (vY'.e i).hom.app (f.obj X)
  comm : ∀ i j, i ≠ j → ∀ X, (ψ j).hom.app ((vY.v i).obj X) ≫ (vY'.v j).map ((ψ i).hom.app X) ≫
      (vY'.κ i j).hom.app (f.obj X) =
    f.map ((vY.κ i j).hom.app X) ≫ (ψ i).hom.app ((vY.v j).obj X) ≫
      (vY'.v i).map ((ψ j).hom.app X)

/-- The Cartan datum of `v = (C, σ, τ)` on `Y` (`ι = Fin 3`; `0 = C`, `1 = σ`, `2 = τ`): a tensor
isomorphism `η : v_τ ≅ v_C v_σ` that identifies `τ` with the composite `Cσ` as an involution
commuting with `C` and `σ`. It carries `e_τ` to `v_C v_σ v_C v_σ ≅ v_C v_C v_σ v_σ ≅ 1`, `κ_{Cτ}` to
`v_C v_σ v_C ≅ v_C v_C v_σ` and `κ_{στ}` to `v_C v_σ v_σ ≅ v_σ v_C v_σ`, each built from `κ_{Cσ}`.
See more: Simpson, *Higgs bundles and local systems* (1992), p. 87, prose.
Catalogue: rt-def-v-structure-tensor-functor. -/
structure InvolutionFamily.Cartan {Y : Type u₁} [Category.{v₁} Y] [MonoidalCategory Y]
    [BraidedCategory Y] (vY : InvolutionFamily (Fin 3) Y) where
  /-- The isomorphism `η_X : v_τ X ≅ v_C (v_σ X)`. -/
  η : vY.v 2 ≅ vY.v 1 ⋙ vY.v 0
  isMonoidal_η : NatTrans.IsMonoidal η.hom := by
    constructor <;>
      first | cat_disch | (intro _ _; ext : 1; exact ComplementaryLemmas.id_comp_id_tensor _ _)
  η_e : ∀ X, (vY.e 2).hom.app X = η.hom.app ((vY.v 2).obj X) ≫
    (vY.v 0).map ((vY.v 1).map (η.hom.app X) ≫ (vY.κ 0 1).hom.app ((vY.v 1).obj X)) ≫
      (vY.e 0).hom.app ((vY.v 1).obj ((vY.v 1).obj X)) ≫ (vY.e 1).hom.app X := by cat_disch
  η_κ_zero : ∀ X, (vY.κ 0 2).hom.app X ≫ (vY.v 0).map (η.hom.app X) =
    η.hom.app ((vY.v 0).obj X) ≫ (vY.v 0).map ((vY.κ 0 1).hom.app X) := by cat_disch
  η_κ_one : ∀ X, (vY.κ 1 2).hom.app X ≫ (vY.v 1).map (η.hom.app X) ≫
    (vY.κ 0 1).hom.app ((vY.v 1).obj X) = η.hom.app ((vY.v 1).obj X) := by cat_disch

/-- A `v`-structure for `v = (C, σ, τ)` is *Cartan* along `η`, `η'`: `ψ^τ` is the composite of
`ψ^σ` and `ψ^C`, i.e. the two `f v_τ ≅ v'_C v'_σ f` agree: `f(η) ψ^C v'_C(ψ^σ) = ψ^τ η'`.
See more: Simpson, *Higgs bundles and local systems* (1992), p. 87, prose.
Catalogue: rt-def-v-structure-tensor-functor. -/
def Functor.VStructure.IsCartan {Y : Type u₁} [Category.{v₁} Y] [MonoidalCategory Y]
    [BraidedCategory Y] {Y' : Type u₂} [Category.{v₂} Y'] [MonoidalCategory Y'] [BraidedCategory Y']
    {f : Y ⥤ Y'} [f.LaxMonoidal]
    {vY : InvolutionFamily (Fin 3) Y} {vY' : InvolutionFamily (Fin 3) Y'} (η : vY.Cartan)
    (η' : vY'.Cartan) (ψ : f.VStructure vY vY') : Prop :=
  ∀ X, f.map (η.η.hom.app X) ≫ (ψ.ψ 0).hom.app ((vY.v 1).obj X) ≫
      (vY'.v 0).map ((ψ.ψ 1).hom.app X) =
    (ψ.ψ 2).hom.app X ≫ η'.η.hom.app (f.obj X)

/-- The canonical involution `ι` of `Vect_ℂ`: `ι V = V̄` (restriction of scalars along `conj`),
`ι f = f̄` (the same additive map, a matrix with conjugated entries).
See more: Simpson, *Higgs bundles and local systems* (1992), §6, p. 71-72, prose.
Catalogue: rt-def-real-structure-fiber-functor-canonical-involution-iota-vect. -/
noncomputable abbrev _root_.ModuleCat.conj : ModuleCat.{0} ℂ ⥤ ModuleCat.{0} ℂ :=
  ModuleCat.restrictScalars (starRingEnd ℂ)

/-- The involution `(ι, ι ι ≅ 1)`, `v̄̄ = v`, as a `Unit`-indexed family.
See more: Simpson, *Higgs bundles and local systems* (1992), §6, p. 71-72, prose.
Catalogue: rt-def-real-structure-fiber-functor-canonical-involution-iota-vect. -/
noncomputable abbrev _root_.ModuleCat.conjFamily : InvolutionFamily Unit (ModuleCat.{0} ℂ) where
  v _ := ModuleCat.conj
  map_braiding _ X Y := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro m n
    change (ModuleCat.conj.map (β_ X Y).hom).hom ((μ ModuleCat.conj X Y).hom (m ⊗ₜ n)) =
      (μ ModuleCat.conj Y X).hom ((β_ (ModuleCat.conj.obj X) (ModuleCat.conj.obj Y)).hom (m ⊗ₜ n))
    erw [ModuleCat.restrictScalars_μ_tmul]
  e _ := (ModuleCat.restrictScalarsComp' _ _ (RingHom.id ℂ)
    (RingHom.ext fun z => by simp only [RingHom.id_apply, RingHomCompTriple.comp_eq])).symm ≪≫
    ModuleCat.restrictScalarsId' _ rfl
  isMonoidal_e _ := ⟨by
      refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
      rw [comp_ε]
      change (ε ModuleCat.conj).hom ((ε ModuleCat.conj).hom c) = c
      rw [ModuleCat.restrictScalars_η, ModuleCat.restrictScalars_η, Complex.conj_conj],
    fun X Y => by
      apply ModuleCat.MonoidalCategory.tensor_ext
      intro m n
      rw [comp_μ]
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      have h1 := ModuleCat.restrictScalars_μ_tmul (starRingEnd ℂ) (ModuleCat.conj.obj X)
        (ModuleCat.conj.obj Y) m n
      have h2 := ModuleCat.restrictScalars_μ_tmul (starRingEnd ℂ) X Y m n
      exact (congrArg (μ (ModuleCat.restrictScalars (starRingEnd ℂ)) X Y).hom h1).trans h2⟩
  κ _ _ := Iso.refl _

/-- A *real structure* on a fibre functor `ω` relative to a real structure `σ` of `C`: a tensor
isomorphism `φ_σ : ωσ ≅ ιω` such that the two isomorphisms `ιωσ ≅ ω` agree.
See more: Simpson, *Higgs bundles and local systems* (1992), §6, p. 71-72, prose.
Catalogue: rt-def-real-structure-fiber-functor-canonical-involution-iota-vect. -/
abbrev FiberFunctorWithValues.RealStructure [CategoryTheory.Linear ℂ C]
    (ω : FiberFunctorWithValues ℂ C (ModuleCat.{0} ℂ)) (σ : TensorInvolution ℂ (starRingEnd ℂ) C) :=
  ω.toFunctor.VStructure σ.toInvolutionFamily ModuleCat.conjFamily

/-- A *`θ`-structure* on a fibre functor `ω : C ⥤ D` for a linear involution `θ` of `C`: a tensor
isomorphism `φ_θ : ωθ ≅ ω` such that the two isomorphisms `ωθθ ≅ ω` agree.
See more: Simpson, *Higgs bundles and local systems* (1992), §6, p. 72, prose.
Catalogue: rt-def-theta-structure-fiber-functor. -/
abbrev FiberFunctorWithValues.ThetaStructure {D : Type u₂} [Category.{v₂} D] [Preadditive D]
    [CategoryTheory.Linear k D] [MonoidalCategory D] [BraidedCategory D]
    (ω : FiberFunctorWithValues k C D) (θ : TensorInvolution k (RingHom.id k) C) :=
  ω.toFunctor.VStructure θ.toInvolutionFamily (InvolutionFamily.trivial Unit D)

variable {Y : Type u₃} {D : Type u₂} [Category.{v₂} D]
  [Preadditive D] [CategoryTheory.Linear k D] [MonoidalCategory D] [BraidedCategory D]
  {fib : Y → D ⥤ FGModuleCat.{w} k} [∀ y, (fib y).Braided] [∀ y, (fib y).Additive]
  [∀ y, (fib y).Linear k] {ι : Type u₄}

/-- A *family of `v`-structures* on a family of fibre functors `ω : C ⥤ D` (`D`: bundles on
`Y`, `v` the identity for `C`, conjugate bundles for `σ`, `τ`): a `v`-structure `ψ : ω v ≅ v ω`.
See more: Simpson, *Higgs bundles and local systems* (1992), p. 87, prose.
Catalogue: rt-def-family-v-structures-family-fiber-functors-conjugate-bundle. -/
abbrev FiberFunctorFamily.VStructure (ω : FiberFunctorFamily k C Y D fib)
    (vC : InvolutionFamily ι C) (vD : InvolutionFamily ι D) :=
  ω.toFunctor.VStructure vC vD

/-- A family of `v`-structures `ψ` is *good*: for every `y`, the fibre `(ω_y, ψ_y)` (with
`ψ_y = φ_y ∘ fib_y(ψ)`) is isomorphic to `(ω_G, ψ_G)` by a tensor isomorphism compatible with `ψ`.
See more: Simpson, *Higgs bundles and local systems* (1992), p. 87, prose.
Catalogue: rt-def-good-family-v-structures. -/
def FiberFunctorFamily.IsGood {ω : FiberFunctorFamily k C Y D fib} {vC : InvolutionFamily ι C}
    {vD : InvolutionFamily ι D} {vV : InvolutionFamily ι (FGModuleCat.{w} k)}
    (φ : ∀ y, (fib y).VStructure vD vV) (ωG : FiberFunctorWithValues k C (FGModuleCat.{w} k))
    (ψG : ωG.toFunctor.VStructure vC vV) (ψ : ω.toFunctor.VStructure vC vD) : Prop :=
  ∀ y, ∃ θ : ω.toFunctor ⋙ fib y ≅ ωG.toFunctor, NatTrans.IsMonoidal θ.hom ∧
    ∀ i X, θ.hom.app ((vC.v i).obj X) ≫ (ψG.ψ i).hom.app X =
      (fib y).map ((ψ.ψ i).hom.app X) ≫ ((φ y).ψ i).hom.app (ω.toFunctor.obj X) ≫
        (vV.v i).map (θ.hom.app X)

end CategoryTheory

namespace HopfAlgebra

/-- A *`v`-structure* on the complex affine group `G = Spec H`: an algebraic involution `C`, a real
structure `σ`, a compact real structure `τ`, or a Cartan triple `(C, σ, τ)`.
See more: Simpson, *Higgs bundles and local systems* (1992), p. 87.
Catalogue: rt-def-v-structure-group. -/
inductive VStructure (H : Type*) [CommRing H] [HopfAlgebra ℂ H]
  | involution (θ : H ≃ₐc[ℂ] H) (involutive : ∀ h, θ (θ h) = h)
  | real (σ : RealStructure H)
  | compact (τ : RealStructure H) (isCompactRealForm : IsCompactRealForm τ)
  | cartan (K : CartanTriple H)

/-- The fixed points `G^v ⊆ G(ℂ)`: `g ∘ C = g`, the real points `g ∘ σ = conj ∘ g`, and for a
Cartan triple `G^C ∩ G^σ ∩ G^τ`.
See more: Simpson, *Higgs bundles and local systems* (1992), p. 87.
Catalogue: rt-def-v-structure-group. -/
def VStructure.fixedPoints {H : Type*} [CommRing H] [HopfAlgebra ℂ H] :
    VStructure H → Set (H →ₐ[ℂ] ℂ)
  | .involution θ _ => {g | ∀ h, g (θ h) = g h}
  | .real σ => realPoints σ
  | .compact τ _ => realPoints τ
  | .cartan K => {g | ∀ h, g (K.θ h) = g h} ∩ realPoints K.σ ∩ realPoints K.τ

end HopfAlgebra
