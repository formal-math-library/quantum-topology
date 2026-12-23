import Canon.AlgebraicTopology.Quasicategory.Additive
import Canon.AlgebraicTopology.Quasicategory.Coalgebra

universe u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  SSet

noncomputable section

namespace SSet

abbrev hoObj {X : SSet.{u}} (x : X _⦋0⦌) : hoFunctor.obj X :=
  Truncated.HomotopyCategory.mk (V := (truncation 2).obj X) x

def IsEquivalenceEdge {X : SSet.{u}} (s : X _⦋1⦌) : Prop :=
  IsIso (Truncated.HomotopyCategory.homMk (Edge.mk' s).toTruncated)

def IsZeroVertex (X : SSet.{u}) (z : X _⦋0⦌) : Prop :=
  IsHomInitial X z ∧ IsHomTerminal X z

def hornSpan {X : SSet.{u}} {x'' x y'' : X _⦋0⦌} (g'' : Edge x'' x) (f'' : Edge x'' y'') :
    (Λ[2, 0] : SSet.{u}) ⟶ X :=
  horn₂₀.isPushout.desc (yonedaEquiv.symm g''.edge) (yonedaEquiv.symm f''.edge) (by
    simp only [stdSimplex.δ_comp_yonedaEquiv_symm, Edge.src_eq])

def coconeSquare {K X : SSet.{u}} {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌) (e : Δ[1] ⟶ K) :
    Δ[1] ⊗ Δ[1] ⟶ X :=
  uncurry (lift e (stdSimplex.isTerminalObj₀.from _) ≫ uncurry (yonedaEquiv.symm (coconeLegs c)))

def IsPushoutSquare {X : SSet.{u}} {x'' x y'' y : X _⦋0⦌} {f'' : Edge x'' y''} {g : Edge y'' y}
    {g'' : Edge x'' x} {f : Edge x y} {h : Edge x'' y} (τ₁ : Edge.CompStruct f'' g h)
    (τ₂ : Edge.CompStruct g'' f h) : Prop :=
  ∃ c : (coconeSpace (hornSpan g'' f'')) _⦋0⦌,
    squareTriangle (coconeSquare c horn₂₀.ι₀₁) 1 = τ₂.simplex ∧
      squareTriangle (coconeSquare c horn₂₀.ι₀₁) 0 = X.σ 1 h.edge ∧
    squareTriangle (coconeSquare c horn₂₀.ι₀₂) 1 = τ₁.simplex ∧
      squareTriangle (coconeSquare c horn₂₀.ι₀₂) 0 = X.σ 1 h.edge ∧
    IsColimitCocone c

structure IsStableCategory (X : SSet.{u}) : Prop where
  quasicategory : X.Quasicategory
  exists_zero : ∃ z, IsZeroVertex X z
  exists_fiber ⦃x y : X _⦋0⦌⦄ (f : Edge x y) : ∃ (x'' y'' : X _⦋0⦌) (f'' : Edge x'' y'')
    (g : Edge y'' y) (g'' : Edge x'' x) (h : Edge x'' y) (τ₁ : Edge.CompStruct f'' g h)
    (τ₂ : Edge.CompStruct g'' f h), IsZeroVertex X y'' ∧ IsPullbackSquare τ₁ τ₂
  exists_cofiber ⦃x'' x : X _⦋0⦌⦄ (g'' : Edge x'' x) : ∃ (y'' y : X _⦋0⦌) (f'' : Edge x'' y'')
    (g : Edge y'' y) (f : Edge x y) (h : Edge x'' y) (τ₁ : Edge.CompStruct f'' g h)
    (τ₂ : Edge.CompStruct g'' f h), IsZeroVertex X y'' ∧ IsPushoutSquare τ₁ τ₂
  pullback_iff_pushout ⦃x'' x y'' y : X _⦋0⦌⦄ ⦃f'' : Edge x'' y''⦄ ⦃g : Edge y'' y⦄
    ⦃g'' : Edge x'' x⦄ ⦃f : Edge x y⦄ ⦃h : Edge x'' y⦄ (τ₁ : Edge.CompStruct f'' g h)
    (τ₂ : Edge.CompStruct g'' f h) : IsZeroVertex X y'' →
      (IsPullbackSquare τ₁ τ₂ ↔ IsPushoutSquare τ₁ τ₂)

def gridSimplex (a b c : ℤ × ℤ)
    (hab : a ≤ b := by simp only [Prod.mk_le_mk, le_refl, le_add_iff_nonneg_right, zero_le_one,
      and_self])
    (hbc : b ≤ c := by simp only [Prod.mk_le_mk, le_refl, le_add_iff_nonneg_right, zero_le_one,
      and_self]) :
    (nerve (ULift.{u} (ℤ × ℤ))) _⦋2⦌ :=
  ComposableArrows.mk₂ (homOfLE (ULift.up_le.2 hab)) (homOfLE (ULift.up_le.2 hbc))

def IsPullbackSquareOf (X : SSet.{u}) (s₁ s₂ : X _⦋2⦌) : Prop :=
  ∃ (x'' x y'' y : X _⦋0⦌) (f'' : Edge x'' y'') (g : Edge y'' y) (g'' : Edge x'' x) (f : Edge x y)
    (h : Edge x'' y) (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h),
    τ₁.simplex = s₁ ∧ τ₂.simplex = s₂ ∧ IsPullbackSquare τ₁ τ₂

def stabilization (C : SSet.{u}) : ((ihom (nerve (ULift.{u} (ℤ × ℤ)))).obj C).Subcomplex :=
  fullSubcomplex _ fun E ↦ (∀ i j : ℤ, i ≠ j →
      IsHomTerminal C ((homOfVertex E).app _ (nerveEquiv.symm ⟨(i, j)⟩))) ∧
    ∀ i : ℤ, IsPullbackSquareOf C
      ((homOfVertex E).app _ (gridSimplex (i, i) (i, i + 1) (i + 1, i + 1)))
      ((homOfVertex E).app _ (gridSimplex (i, i) (i + 1, i) (i + 1, i + 1)))

def stabilizationOmegaInfty (C : SSet.{u}) : (stabilization C : SSet.{u}) ⟶ C :=
  (stabilization C).ι ≫ evalAt (K := nerve (ULift.{u} (ℤ × ℤ))) C (nerveEquiv.symm ⟨(0, 0)⟩)

structure StabilizationAdjunction (C : SSet.{u}) [C.Quasicategory]
    [(stabilization C : SSet.{u}).Quasicategory] where
  sigmaInftyPlus : (⟨C, ‹_›⟩ : QCat.{u}) ⟶ ⟨stabilization C, ‹_›⟩
  adj : Bicategory.Adjunction sigmaInftyPlus (ObjectProperty.homMk (stabilizationOmegaInfty C))

end SSet

namespace CoordinateFree.LSmashStructure.SAlgebra

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}
  (R : L.SAlgebra)

def InvertsWeakEquivalences {D : SSet} (F : nerve R.Mod ⟶ D) : Prop :=
  ∀ ⦃M N : R.Mod⦄ (w : M ⟶ N), Mod.weakEquivalences R w →
    IsIso ((hoFunctor.map F).toFunctor.map ((nerveToHomotopyCategory R.Mod).map w))

structure ModInfinityCategory where
  carrier : SSet
  quasicategory : carrier.Quasicategory
  loc : nerve R.Mod ⟶ carrier
  inverts : InvertsWeakEquivalences R loc
  full (D : SSet) : D.Quasicategory → (hoFunctor.map ((pre loc).app D)).toFunctor.Full
  faithful (D : SSet) : D.Quasicategory → (hoFunctor.map ((pre loc).app D)).toFunctor.Faithful
  essImage (D : SSet) : D.Quasicategory → ∀ G : ((ihom (nerve R.Mod)).obj D) _⦋0⦌,
    (hoFunctor.map ((pre loc).app D)).toFunctor.essImage (hoObj G) ↔
      InvertsWeakEquivalences R (homOfVertex G)

variable {R} (𝓜 : R.ModInfinityCategory)

def ModInfinityCategory.unit : 𝓜.carrier _⦋0⦌ := 𝓜.loc.app _ (nerveEquiv.symm (L.selfRModule R))

def ModInfinityCategory.IsLine (M : 𝓜.carrier _⦋0⦌) : Prop := Nonempty (hoObj M ≅ hoObj 𝓜.unit)

def ModInfinityCategory.lines : 𝓜.carrier.Subcomplex where
  obj n := {σ | (∀ f : ⦋0⦌ ⟶ n.unop, 𝓜.IsLine (𝓜.carrier.map f.op σ)) ∧
    ∀ f : ⦋1⦌ ⟶ n.unop, IsEquivalenceEdge (𝓜.carrier.map f.op σ)}
  map θ σ hσ := ⟨fun f ↦ by
      have := hσ.1 (f ≫ θ.unop); rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] at this,
    fun f ↦ by
      have := hσ.2 (f ≫ θ.unop); rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] at this⟩

end CoordinateFree.LSmashStructure.SAlgebra
