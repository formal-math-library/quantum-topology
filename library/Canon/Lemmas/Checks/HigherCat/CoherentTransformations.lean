/-
Homotopy coherent natural transformations as the totalization of the cobar construction.
-/
import Canon.Lemmas.HigherCat.CoherentBarTranspose
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# Homotopy coherent natural transformations and the cobar construction

Riehl, Definitions 4.3.2 and 4.3.3: for diagrams `F` and `G` of simplicial sets on `D` the cobar
construction is the totalization of the cosimplicial simplicial set with `n`-th term the product,
over all chains `d₀ ⟶ ⋯ ⟶ dₙ` of `D`, of the simplicial sets of maps from `F(d₀)` to `G(dₙ)`.  By
formula (7.7.5) it is also the simplicial set of natural transformations to `G` from the bar
resolution of `F`.

## Main statements

* `Checks.CoherentTransformations.coherentNatIso`: the simplicial set of homotopy coherent natural
  transformations is the cobar construction.
* `Checks.CoherentTransformations.coherentNatIsoBar`: it is that of natural transformations out of
  the bar resolution.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits HigherCat

namespace Checks.CoherentTransformations

variable {D : Type} [SmallCategory D]

/-! ### The cosimplicial cobar construction -/

/-- The chain `d_{θ 0} ⟶ ⋯ ⟶ d_{θ k}` taken out of a chain `d₀ ⟶ ⋯ ⟶ dₙ`. -/
abbrev subchain {k n : SimplexCategory} (θ : k ⟶ n) (σ : ComposableArrows D n.len) :
    ComposableArrows D k.len :=
  θ.toOrderHom.monotone.functor ⋙ σ

/-- The simplicial set of maps from `F(d₀)` to `G(dₙ)` for a chain `d₀ ⟶ ⋯ ⟶ dₙ`. -/
noncomputable abbrev power (F G : D ⥤ SSet.{u}) {n : ℕ} (σ : ComposableArrows D n) : SSet.{u} :=
  (ihom (F.obj σ.left)).obj (G.obj σ.right)

/-- A map from `F(d_{θ 0})` to `G(d_{θ k})` gives one from `F(d₀)` to `G(dₙ)`, by composition with
the arrows `d₀ ⟶ d_{θ 0}` and `d_{θ k} ⟶ dₙ`. -/
noncomputable def extend (F G : D ⥤ SSet.{u}) {k n : SimplexCategory} (θ : k ⟶ n)
    (σ : ComposableArrows D n.len) : power F G (subchain θ σ) ⟶ power F G σ :=
  (MonoidalClosed.pre (F.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))))).app _ ≫
    (ihom (F.obj σ.left)).map (G.map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last _))))))

/-- The identity operator extends nothing. -/
theorem extend_id (F G : D ⥤ SSet.{u}) {n : SimplexCategory} (σ : ComposableArrows D n.len) :
    extend F G (𝟙 n) σ = 𝟙 (power F G σ) := by
  change (MonoidalClosed.pre (F.map (σ.map (𝟙 _)))).app _ ≫
    (ihom (F.obj σ.left)).map (G.map (σ.map (𝟙 _))) = _
  rw [σ.map_id, σ.map_id, F.map_id, G.map_id, MonoidalClosed.pre_id]
  exact (Category.id_comp _).trans (CategoryTheory.Functor.map_id _ _)

/-- Composition on both sides with composites. -/
theorem pre_comp_ihom_map {A₀ A₁ A₂ B₀ B₁ B₂ : SSet.{u}} (a' : A₀ ⟶ A₁) (a : A₁ ⟶ A₂)
    (b : B₀ ⟶ B₁) (b' : B₁ ⟶ B₂) :
    (MonoidalClosed.pre (a' ≫ a)).app B₀ ≫ (ihom A₀).map (b ≫ b') =
      ((MonoidalClosed.pre a).app B₀ ≫ (ihom A₁).map b) ≫
        (MonoidalClosed.pre a').app B₁ ≫ (ihom A₀).map b' := by
  rw [MonoidalClosed.pre_map, NatTrans.comp_app, Category.assoc, Category.assoc,
    CategoryTheory.Functor.map_comp, (MonoidalClosed.pre a').naturality_assoc]

/-- Extension along a composite operator is done in two steps. -/
theorem extend_comp (F G : D ⥤ SSet.{u}) {k m n : SimplexCategory} (θ : k ⟶ m) (θ' : m ⟶ n)
    (σ : ComposableArrows D n.len) : extend F G (θ ≫ θ') σ =
      extend F G θ (subchain θ' σ) ≫ extend F G θ' σ := by
  have h (H : D ⥤ SSet.{u}) {i j l : Fin (n.len + 1)} (f : i ⟶ j) (g : j ⟶ l) (e : i ⟶ l) :
      H.map (σ.map e) = H.map (σ.map f) ≫ H.map (σ.map g) := by
    rw [← H.map_comp, ← σ.map_comp, Subsingleton.elim (f ≫ g) e]
  exact (congrArg₂ (fun a b => (MonoidalClosed.pre a).app _ ≫ (ihom _).map b)
    (h F (homOfLE (Fin.zero_le (θ'.toOrderHom 0)))
      (homOfLE (θ'.toOrderHom.monotone (Fin.zero_le (θ.toOrderHom 0)))) _)
    (h G (homOfLE (θ'.toOrderHom.monotone (Fin.le_last (θ.toOrderHom (Fin.last _)))))
      (homOfLE (Fin.le_last (θ'.toOrderHom (Fin.last _)))) _)).trans (pre_comp_ihom_map _ _ _ _)

/-- The cosimplicial cobar construction: its `n`-th term is the product of the simplicial sets of
maps from `F(d₀)` to `G(dₙ)` over all chains `d₀ ⟶ ⋯ ⟶ dₙ`. -/
noncomputable def cobar (F G : D ⥤ SSet.{u}) : SimplexCategory ⥤ SSet.{u} where
  obj n := ∏ᶜ fun σ : ComposableArrows D n.len => power F G σ
  map {k n} θ := Pi.lift fun σ => Pi.π _ (subchain θ σ) ≫ extend F G θ σ
  map_id n := by
    refine Pi.hom_ext _ _ fun σ => ?_
    rw [Pi.lift_π, Category.id_comp]
    exact (congrArg (Pi.π (power F G) σ ≫ ·) (extend_id F G σ)).trans (Category.comp_id _)
  map_comp θ θ' := by
    refine Pi.hom_ext _ _ fun σ => ?_
    rw [Pi.lift_π, Category.assoc, Pi.lift_π, Pi.lift_π_assoc, Category.assoc]
    exact (congrArg (Pi.π (power F G) _ ≫ ·) (extend_comp F G θ θ' σ))

/-! ### Totalization -/

/-- The cosimplicial simplicial set `Δ^• × K`. -/
def simplices (K : SSet.{u}) : SimplexCategory ⥤ SSet.{u} where
  obj n := SSet.stdSimplex.obj n ⊗ K
  map θ := SSet.stdSimplex.map θ ▷ K
  map_id n := (congrArg (· ▷ K) (SSet.stdSimplex.map_id n)).trans (id_whiskerRight _ _)
  map_comp θ θ' :=
    (congrArg (· ▷ K) (SSet.stdSimplex.map_comp θ θ')).trans (comp_whiskerRight _ _ _)

/-- The map `Δ^• × K' ⟶ Δ^• × K` of a map `K' ⟶ K`. -/
def simplicesMap {K K' : SSet.{u}} (κ : K' ⟶ K) : simplices K' ⟶ simplices K where
  app n := SSet.stdSimplex.obj n ◁ κ
  naturality _ _ θ := (whisker_exchange (SSet.stdSimplex.map θ) κ).symm

/-- The totalization of a cosimplicial simplicial set `X`: its `m`-simplices are the maps
`Δ^• × Δ[m] ⟶ X`. -/
def totalization (X : SimplexCategory ⥤ SSet.{u}) : SSet.{u} where
  obj m := simplices (SSet.stdSimplex.obj m.unop) ⟶ X
  map f := ↾fun ψ => simplicesMap (SSet.stdSimplex.map f.unop) ≫ ψ
  map_id m := ConcreteCategory.hom_ext _ _ fun ψ => by
    have h : simplicesMap (SSet.stdSimplex.{u}.map (𝟙 m.unop)) = 𝟙 _ :=
      NatTrans.ext (funext fun n => (congrArg (SSet.stdSimplex.obj n ◁ ·)
        (SSet.stdSimplex.map_id _)).trans (whiskerLeft_id _ _))
    exact (congrArg (· ≫ ψ) h).trans (Category.id_comp ψ)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun ψ => by
    have h : simplicesMap (SSet.stdSimplex.{u}.map (g.unop ≫ f.unop)) =
        simplicesMap (SSet.stdSimplex.map g.unop) ≫ simplicesMap (SSet.stdSimplex.map f.unop) :=
      NatTrans.ext (funext fun n => (congrArg (SSet.stdSimplex.obj n ◁ ·)
        (SSet.stdSimplex.map_comp _ _)).trans (whiskerLeft_comp _ _ _))
    exact (congrArg (· ≫ ψ) h).trans (Category.assoc _ _ _)

/-! ### The comparison -/

/-- The transpose of a map, composed on both sides. -/
theorem curry_comp_pre_comp {A A' L B B' : SSet.{u}} (a : A' ⟶ A) (b : B ⟶ B') (f : A ⊗ L ⟶ B) :
    MonoidalClosed.curry f ≫ (MonoidalClosed.pre a).app B ≫ (ihom A').map b =
      MonoidalClosed.curry (a ▷ L ≫ f ≫ b) := by
  rw [MonoidalClosed.curry_pre_app_assoc, ← MonoidalClosed.curry_natural_right, Category.assoc]

variable {F G : D ⥤ SSet.{u}} {K : SSet.{u}}

/-- The component at a chain of an operator followed by a map to the cobar construction. -/
theorem map_comp_π {k n : SimplexCategory} (θ : k ⟶ n) (σ : ComposableArrows D n.len)
    (a : (simplices K).obj n ⟶ (cobar F G).obj n) (f : F.obj σ.left ⊗ Δ[n.len] ⊗ K ⟶ G.obj σ.right)
    (h : a ≫ Pi.π (power F G) σ = MonoidalClosed.curry f) :
    ((simplices K).map θ ≫ a) ≫ Pi.π (power F G) σ =
      MonoidalClosed.curry (F.obj σ.left ◁ (SSet.stdSimplex.map θ ▷ K) ≫ f) :=
  (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h).trans (MonoidalClosed.curry_natural_left _ _).symm)

/-- The component at a chain of a map to the cobar construction followed by an operator. -/
theorem comp_map_π {k n : SimplexCategory} (θ : k ⟶ n) (σ : ComposableArrows D n.len)
    (a : (simplices K).obj k ⟶ (cobar F G).obj k)
    (f : F.obj (subchain θ σ).left ⊗ Δ[k.len] ⊗ K ⟶ G.obj (subchain θ σ).right)
    (h : a ≫ Pi.π (power F G) (subchain θ σ) = MonoidalClosed.curry f) :
    (a ≫ (cobar F G).map θ) ≫ Pi.π (power F G) σ = MonoidalClosed.curry
      (F.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))) ▷ (Δ[k.len] ⊗ K) ≫ f ≫
        G.map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last _)))))) :=
  (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) (Pi.lift_π _ _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ extend F G θ σ) h).trans
      (curry_comp_pre_comp _ _ _))))

/-- Coherent families with parameters in `K` are the maps from `Δ^• × K` to the cosimplicial cobar
construction. -/
noncomputable def familyEquiv (F G : D ⥤ SSet.{u}) (K : SSet.{u}) :
    {φ : CoherentFamily F G K // φ.IsCoherent} ≃ (simplices K ⟶ cobar F G) where
  toFun φ :=
    { app n := Pi.lift fun σ => MonoidalClosed.curry (φ.1 n.len σ)
      naturality k n θ := Pi.hom_ext _ _ fun σ =>
        (map_comp_π θ σ _ _ (Pi.lift_π _ σ)).trans ((congrArg MonoidalClosed.curry
          (φ.2 k.len n.len θ σ).symm).trans (comp_map_π θ σ _ _ (Pi.lift_π _ _)).symm) }
  invFun ψ := ⟨fun n σ => MonoidalClosed.uncurry (ψ.app ⦋n⦌ ≫ Pi.π (power F G) σ),
    fun k n θ σ => MonoidalClosed.curry_injective
      ((comp_map_π (k := ⦋k⦌) (n := ⦋n⦌) θ σ (ψ.app _) _
        (MonoidalClosed.curry_uncurry _).symm).symm.trans
          ((congrArg (· ≫ Pi.π (power F G) σ)
            (ψ.naturality (X := ⦋k⦌) (Y := ⦋n⦌) θ)).symm.trans
              (map_comp_π (k := ⦋k⦌) (n := ⦋n⦌) θ σ _ _ (MonoidalClosed.curry_uncurry _).symm)))⟩
  left_inv φ := Subtype.ext (funext fun n => funext fun σ =>
    (congrArg MonoidalClosed.uncurry
      (Pi.lift_π (fun σ => MonoidalClosed.curry (φ.1 n σ)) σ)).trans
        (MonoidalClosed.uncurry_curry _))
  right_inv _ := NatTrans.ext (funext fun _ => Pi.hom_ext _ _ fun σ =>
    (Pi.lift_π _ σ).trans (MonoidalClosed.curry_uncurry _))

/-- **Homotopy coherent natural transformations** from `F` to `G` form the totalization of the
cosimplicial cobar construction. -/
noncomputable def coherentNatIso (F G : D ⥤ SSet.{u}) :
    coherentNat F G ≅ totalization (cobar F G) :=
  NatIso.ofComponents (fun m => (familyEquiv F G (SSet.stdSimplex.obj m.unop)).toIso) fun f =>
    ConcreteCategory.hom_ext _ _ fun φ => NatTrans.ext (funext fun n => Pi.hom_ext _ _ fun σ =>
      (Pi.lift_π (fun σ : ComposableArrows D n.len => MonoidalClosed.curry
        ((φ.1.comap (SSet.stdSimplex.map f.unop)) n.len σ)) σ).trans
        ((MonoidalClosed.curry_natural_left _ _).trans ((congrArg (_ ≫ ·) (Pi.lift_π
          (fun σ : ComposableArrows D n.len => MonoidalClosed.curry (φ.1 n.len σ)) σ)).symm.trans
            (Category.assoc _ _ _).symm)))

/-! ### The bar resolution -/

/-- The map `P × K' ⟶ P × K` of diagrams of a map `K' ⟶ K`. -/
def productMap (P : D ⥤ SSet.{u}) {K K' : SSet.{u}} (κ : K' ⟶ K) :
    P ⊗ (Functor.const D).obj K' ⟶ P ⊗ (Functor.const D).obj K :=
  P ◁ (Functor.const D).map κ

/-- The simplicial set of natural transformations from `P` to `G`: its `m`-simplices are the maps
`P × Δ[m] ⟶ G`. -/
def naturalSpace (P G : D ⥤ SSet.{u}) : SSet.{u} where
  obj m := P ⊗ (Functor.const D).obj (SSet.stdSimplex.obj m.unop) ⟶ G
  map f := ↾fun ψ => productMap P (SSet.stdSimplex.map f.unop) ≫ ψ
  map_id m := ConcreteCategory.hom_ext _ _ fun ψ => by
    have h : productMap P (SSet.stdSimplex.{u}.map (𝟙 m.unop)) = 𝟙 _ :=
      NatTrans.ext (funext fun d =>
        (congrArg (P.obj d ◁ ·) (SSet.stdSimplex.map_id _)).trans (whiskerLeft_id _ _))
    exact (congrArg (· ≫ ψ) h).trans (Category.id_comp ψ)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun ψ => by
    have h : productMap P (SSet.stdSimplex.{u}.map (g.unop ≫ f.unop)) =
        productMap P (SSet.stdSimplex.map g.unop) ≫ productMap P (SSet.stdSimplex.map f.unop) :=
      NatTrans.ext (funext fun d => (congrArg (P.obj d ◁ ·)
        (SSet.stdSimplex.map_comp _ _)).trans (whiskerLeft_comp _ _ _))
    exact (congrArg (· ≫ ψ) h).trans (Category.assoc _ _ _)

/-- **Homotopy coherent natural transformations** from `F` to `G` are natural transformations to `G`
from the bar resolution of `F`. -/
def coherentNatIsoBar (F G : D ⥤ SSet.{u}) : coherentNat F G ≅ naturalSpace (coherentBar F) G :=
  NatIso.ofComponents
    (fun m => (coherentBar.familyEquiv F G (SSet.stdSimplex.obj m.unop)).toIso) fun _ => rfl

end Checks.CoherentTransformations
