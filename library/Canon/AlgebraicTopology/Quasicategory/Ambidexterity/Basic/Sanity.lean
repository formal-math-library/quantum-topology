import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.Basic
import Canon.AlgebraicTopology.Quasicategory.Stable.Stabilization.Sanity
import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley.Sanity
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.BaseChangeExists
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.BeckChevalleyOfIso
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.Choices
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.FamiliesAmbidextrous
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.KanFibration
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.ThinBase
import Mathlib.CategoryTheory.Limits.FintypeCat

universe u

open CategoryTheory Bicategory Limits Simplicial

namespace SSet

/-- 2-morphisms between 1-morphisms of `QCat` form the hom-category of its homotopy
2-category (the quiver of `QCat` as a category is not reducibly that of the bicategory). -/
local instance homCategoryQCat' (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

/-- `Δ[1]` has no edge from `1` to `0`. -/
private theorem not_edge_one_zero' (e : (Δ[1] : SSet.{u}) _⦋1⦌)
    (h1 : (Δ[1] : SSet.{u}).δ 1 e = stdSimplex.obj₀Equiv.symm 1)
    (h0 : (Δ[1] : SSet.{u}).δ 0 e = stdSimplex.obj₀Equiv.symm 0) : False := by
  have a : e 0 = 1 := congrArg stdSimplex.obj₀Equiv h1
  have b : e 1 = 0 := congrArg stdSimplex.obj₀Equiv h0
  have h := stdSimplex.monotone_apply e (show (0 : Fin 2) ≤ 1 by decide)
  simp only [a, b] at h
  exact absurd h (by decide)

/-- Helper (bicategory algebra): integrating the identity whisker is `c ◁ (μ ≫ φ)`. -/
private theorem integral_aux {B : Type*} [Bicategory B] {t b a : B} (c : t ⟶ b) {p : b ⟶ a}
    {s : a ⟶ b} (μ : 𝟙 b ⟶ p ≫ s) (φ : p ≫ s ⟶ 𝟙 b) :
    (ρ_ c).inv ≫ c ◁ μ ≫ (α_ c p s).inv ≫ 𝟙 (c ≫ p) ▷ s ≫ (α_ c p s).hom ≫ c ◁ φ ≫ (ρ_ c).hom =
      (ρ_ c).inv ≫ c ◁ (μ ≫ φ) ≫ (ρ_ c).hom := by
  simp

/-- Helper (bicategory algebra): `ρ⁻¹ ≫ c ◁ 𝟙 ≫ ρ = 𝟙`. -/
private theorem rightUnitor_whiskerLeft_id_aux {B : Type*} [Bicategory B] {t b : B}
    (c : t ⟶ b) : (ρ_ c).inv ≫ c ◁ 𝟙 (𝟙 b) ≫ (ρ_ c).hom = 𝟙 c := by
  simp

/-- Helper (bicategory algebra): the composite defining `Θ` on a 2-morphism with both legs `u`
and the same 2-simplices is the identity when `μ_u ≫ φ_u = 𝟙`. -/
private theorem theta_aux {B : Type*} [Bicategory B] {a m p y : B} {fl : a ⟶ m} {up : m ⟶ p}
    {uq : p ⟶ m} {gp : m ⟶ y} {lp : a ⟶ p} {rq : p ⟶ y} (c : lp ≅ fl ≫ up) (pc : uq ≫ gp ≅ rq)
    (μ : 𝟙 m ⟶ up ≫ uq) (φ : up ≫ uq ⟶ 𝟙 m) (hμ : μ ≫ φ = 𝟙 _) :
    fl ◁ ((λ_ gp).inv ≫ μ ▷ gp ≫ (α_ up uq gp).hom) ≫ (α_ fl up (uq ≫ gp)).inv ≫
      c.inv ▷ (uq ≫ gp) ≫ lp ◁ pc.hom ≫ c.hom ▷ rq ≫ (fl ≫ up) ◁ pc.inv ≫
      (α_ fl up (uq ≫ gp)).hom ≫ fl ◁ ((α_ up uq gp).inv ≫ φ ▷ gp ≫ (λ_ gp).hom) =
      𝟙 (fl ≫ gp) := by
  rw [whisker_exchange_assoc c.hom pc.hom, inv_hom_whiskerRight_assoc c (uq ≫ gp),
    whiskerLeft_hom_inv_assoc (fl ≫ up) pc, Iso.inv_hom_id_assoc (α_ fl up (uq ≫ gp)),
    ← whiskerLeft_comp fl]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc μ φ gp, hμ, id_whiskerRight, Category.id_comp, Iso.inv_hom_id,
    whiskerLeft_id]

/-- Helper (bicategory algebra): the integration composite is natural in its source. -/
private theorem integral_naturality_aux {B : Type*} [Bicategory B] {t a b : B} {p : a ⟶ b}
    {s : b ⟶ a} (μ : 𝟙 a ⟶ p ≫ s) (ε : p ≫ s ⟶ 𝟙 a) {c' c d : t ⟶ a} (e : c' ⟶ c)
    (u : c ≫ p ⟶ d ≫ p) :
    (ρ_ c').inv ≫ c' ◁ μ ≫ (α_ c' p s).inv ≫ (e ▷ p ≫ u) ▷ s ≫ (α_ d p s).hom ≫ d ◁ ε ≫
        (ρ_ d).hom =
      e ≫ ((ρ_ c).inv ≫ c ◁ μ ≫ (α_ c p s).inv ≫ u ▷ s ≫ (α_ d p s).hom ≫ d ◁ ε ≫
        (ρ_ d).hom) := by
  simp only [comp_whiskerRight, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc]

/-- Helper (bicategory algebra): the adjunct of `ν` under `homEquiv₂`, whiskered by the left
adjoint and followed by the counit, is `ν`. -/
private theorem homEquiv₂_whiskerRight_counit_aux {B : Type*} [Bicategory B] {a b : B}
    {l : b ⟶ a} {r : a ⟶ b} (adj : Bicategory.Adjunction l r) {g : a ⟶ b} (ν : g ≫ l ⟶ 𝟙 a) :
    (adj.homEquiv₂ ν ≫ (λ_ r).hom) ▷ l ≫ adj.counit = ν := by
  conv_rhs => rw [← adj.homEquiv₂.symm_apply_apply ν]
  rw [Adjunction.homEquiv₂_symm_apply, comp_whiskerRight, Category.assoc]
  congr 1
  rw [leftUnitor_whiskerRight, Category.assoc, ← leftUnitor_naturality, unitors_equal]

/-- Helper (bicategory algebra): `β` is recovered from the compatibility isomorphism built from
it (the shape of `Correspondence.thetaCompIso`), after inserting `P ≅ 𝟙`, `Q ≅ 𝟙` and undoing
the comparisons `d : R ≫ Q ≅ R`, `c : A ≅ P ≫ A`. -/
private theorem thetaCompIso_aux {B : Type*} [Bicategory B] {a b p : B} {F : a ⟶ b}
    {G : b ⟶ a} {P Q : a ⟶ a} {A : a ⟶ p} {R : p ⟶ a} (β : F ≫ G ≅ A ≫ R) (c : A ≅ P ≫ A)
    (d : R ≫ Q ≅ R) (eP : P ≅ 𝟙 a) (eQ : Q ≅ 𝟙 a) (T : A ≫ R ⟶ 𝟙 a) :
    β.hom ≫ T =
      ((λ_ _).inv ≫ eP.inv ▷ (F ≫ G) ≫ (α_ P F G).inv ≫ (ρ_ _).inv ≫ _ ◁ eQ.inv ≫
        (α_ (P ≫ F) G Q).hom) ≫
        (α_ P F (G ≫ Q) ≪≫ whiskerLeftIso P ((α_ F G Q).symm ≪≫ whiskerRightIso β Q ≪≫
          α_ A R Q) ≪≫ (α_ P A (R ≫ Q)).symm ≪≫ whiskerRightIso c.symm (R ≫ Q) ≪≫
          whiskerLeftIso A d).hom ≫
        A ◁ (d.inv ≫ R ◁ eQ.hom ≫ (ρ_ R).hom) ≫ (c.hom ≫ eP.hom ▷ A ≫ (λ_ A).hom) ▷ R ≫ T := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc, whiskerLeft_hom_inv_assoc]
  rw [← whisker_exchange_assoc c.inv, ← whisker_exchange_assoc c.inv,
    inv_hom_whiskerRight_assoc]
  have hΨ : (ρ_ (F ≫ G)).inv ≫ (F ≫ G) ◁ eQ.inv ≫ β.hom ▷ Q ≫ (A ≫ R) ◁ eQ.hom ≫
      (ρ_ (A ≫ R)).hom = β.hom := by
    rw [← whisker_exchange_assoc, whiskerLeft_inv_hom_assoc, rightUnitor_naturality,
      Iso.inv_hom_id_assoc]
  have hΦ : (λ_ (F ≫ G)).inv ≫ eP.inv ▷ (F ≫ G) ≫ P ◁ β.hom ≫ eP.hom ▷ (A ≫ R) ≫
      (λ_ (A ≫ R)).hom = β.hom := by
    rw [← whisker_exchange_assoc, inv_hom_whiskerRight_assoc, leftUnitor_naturality,
      Iso.inv_hom_id_assoc]
  calc β.hom ≫ T = ((λ_ (F ≫ G)).inv ≫ eP.inv ▷ (F ≫ G) ≫ P ◁ ((ρ_ (F ≫ G)).inv ≫
      (F ≫ G) ◁ eQ.inv ≫ β.hom ▷ Q ≫ (A ≫ R) ◁ eQ.hom ≫ (ρ_ (A ≫ R)).hom) ≫
      eP.hom ▷ (A ≫ R) ≫ (λ_ (A ≫ R)).hom) ≫ T := by rw [hΨ, hΦ]
    _ = _ := by bicategory

variable {C X : SSet.{u}} {q : C ⟶ X} [InnerFibration q]

/-- Characterisation: `∫_f id dμ` is the composite `φ_f ∘ μ` at `c`. -/
theorem FiberAdjunction.integral_id {x y : X _⦋0⦌} {f : Edge x y} (A : FiberAdjunction q f)
    (μ : 𝟙 _ ⟶ A.pull ≫ A.push) {T : QCat.{u}} (c : T ⟶ fiberQCat q y) :
    A.integral μ (𝟙 (c ≫ A.pull)) = (ρ_ c).inv ≫ c ◁ (μ ≫ A.adj.counit) ≫ (ρ_ c).hom :=
  integral_aux c μ A.adj.counit

/-- Degenerate case: integrating the identity against an inverse `μ` of the counit `φ_f` (the
case of an equivalence) gives the identity. -/
theorem FiberAdjunction.integral_id_of_comp_counit {x y : X _⦋0⦌} {f : Edge x y}
    (A : FiberAdjunction q f) (μ : 𝟙 _ ⟶ A.pull ≫ A.push) (hμ : μ ≫ A.adj.counit = 𝟙 _)
    {T : QCat.{u}} (c : T ⟶ fiberQCat q y) : A.integral μ (𝟙 (c ≫ A.pull)) = 𝟙 c := by
  rw [FiberAdjunction.integral_id, hμ]
  exact rightUnitor_whiskerLeft_id_aux c

/-- Characterisation (Remark 4.1.7): integration is natural in `c`,
`∫_f (u ∘ f^*(a)) dμ = (∫_f u dμ) ∘ a`. -/
theorem FiberAdjunction.integral_naturality {x y : X _⦋0⦌} {f : Edge x y}
    (A : FiberAdjunction q f) (μ : 𝟙 _ ⟶ A.pull ≫ A.push) {T : QCat.{u}}
    {c' c d : T ⟶ fiberQCat q y} (a : c' ⟶ c) (u : c ≫ A.pull ⟶ d ≫ A.pull) :
    A.integral μ (a ▷ A.pull ≫ u) = a ≫ A.integral μ u :=
  integral_naturality_aux μ A.adj.counit a u

/-- The homotopies of the diagonal are compatible: the values of a 2-cocycle of the base on
`π₁ ∘ δ ≃ id` and `π₂ ∘ δ ≃ id` differ as those on the two halves of the pullback square. -/
theorem KernelPair.cocycle_sub_eq {A : Type u} [AddCommGroup A] (z : X _⦋2⦌ → A)
    (hz : ∀ t : X _⦋3⦌, z (X.δ 0 t) - z (X.δ 1 t) + z (X.δ 2 t) - z (X.δ 3 t) = 0)
    {x y : X _⦋0⦌} {f : Edge x y} (K : KernelPair f) :
    z K.diag₁.simplex - z K.diag₂.simplex = z K.τ₁.simplex - z K.τ₂.simplex := by
  obtain ⟨k, ⟨t, h₀, h₁, h₂, h₃⟩, s, g₀, g₁, g₂, g₃⟩ := K.isDiagonal
  have ht := hz t
  have hs := hz s
  rw [h₀, h₁, h₂, h₃] at ht
  rw [g₀, g₁, g₂, g₃] at hs
  rw [← eq_of_sub_eq_zero ht, ← eq_of_sub_eq_zero hs]
  abel

/-- Uniqueness: the comparison `h^* ≅ f^* g^*` of a 2-simplex is determined by the functors. -/
theorem BaseChangeData.comp_unique (D : BaseChangeData q) {x y z : X _⦋0⦌} {f : Edge x y}
    {g : Edge y z} {h : Edge x z} (τ : Edge.CompStruct f g h)
    {φ : (D.adj h).pull ⟶ (D.adj g).pull ≫ (D.adj f).pull}
    (hφ : ComplementaryLemmas.IsPullbackComparison τ (D.adj f) (D.adj g) (D.adj h) φ) :
    φ = (D.comp τ).hom :=
  hφ.unique (D.isPullbackComparison_comp τ)

/-- Uniqueness: the comparison `id^* ≅ id` is determined by the functor. -/
theorem BaseChangeData.pullId_unique (D : BaseChangeData q) {x : X _⦋0⦌}
    {φ : (D.adj (.id x)).pull ⟶ 𝟙 _} (hφ : ComplementaryLemmas.IsPullbackUnit (D.adj (.id x)) φ) :
    φ = (D.pullId x).hom :=
  hφ.unique (D.isPullbackUnit_pullId x)

/-- Uniqueness and existence: over an ∞-category with pullbacks, base-change data of a
Beck–Chevalley fibration amount to the choice of the adjunctions `f_! ⊣ f^*` and of the kernel
pairs. No sign or scalar can be hidden in the comparisons. -/
theorem BaseChange.existsUnique [Quasicategory X]
    (hX : ∀ ⦃x y'' y : X _⦋0⦌⦄ (f : Edge x y) (g : Edge y'' y),
      ∃ (x'' : X _⦋0⦌) (f'' : Edge x'' y'') (g'' : Edge x'' x) (h : Edge x'' y)
        (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h), IsPullbackSquare τ₁ τ₂)
    (hq : IsBeckChevalleyFibration q)
    (adj : ∀ ⦃x y : X _⦋0⦌⦄ (f : Edge x y), FiberAdjunction q f)
    (kernelPair : ∀ ⦃x y : X _⦋0⦌⦄ (f : Edge x y), KernelPair f) :
    ∃! D : BaseChange q, D.adj = adj ∧ D.kernelPair = kernelPair :=
  ComplementaryLemmas.existsUnique_baseChange hX hq adj kernelPair

/-- Existence: every Beck–Chevalley fibration over an ∞-category with pullbacks has base-change
data. -/
theorem BaseChange.nonempty [Quasicategory X]
    (hX : ∀ ⦃x y'' y : X _⦋0⦌⦄ (f : Edge x y) (g : Edge y'' y),
      ∃ (x'' : X _⦋0⦌) (f'' : Edge x'' y'') (g'' : Edge x'' x) (h : Edge x'' y)
        (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h), IsPullbackSquare τ₁ τ₂)
    (hq : IsBeckChevalleyFibration q) : Nonempty (BaseChange q) :=
  ComplementaryLemmas.nonempty_baseChange hX hq

open HomotopicalAlgebra modelCategoryQuillen in
/-- Example: a Kan fibration (a family of ∞-groupoids) over an ∞-category with pullbacks has
base-change data. -/
theorem BaseChange.nonempty_of_fibration [Quasicategory X]
    (hX : ∀ ⦃x y'' y : X _⦋0⦌⦄ (f : Edge x y) (g : Edge y'' y),
      ∃ (x'' : X _⦋0⦌) (f'' : Edge x'' y'') (g'' : Edge x'' x) (h : Edge x'' y)
        (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h), IsPullbackSquare τ₁ τ₂)
    [Fibration q] : Nonempty (BaseChange q) :=
  BaseChange.nonempty hX (ComplementaryLemmas.isBeckChevalleyFibration_of_fibration q)

/-- A functor to an ordinary category with pullbacks has base-change data exactly when its nerve is
a Beck–Chevalley fibration. -/
theorem BaseChange.nonempty_nerveMap_iff {E B : Type u} [SmallCategory E] [SmallCategory B]
    [HasPullbacks B] (F : E ⥤ B) :
    (∃ _ : InnerFibration (nerveMap F), Nonempty (BaseChange (nerveMap F))) ↔
      IsBeckChevalleyFibration (nerveMap F) :=
  ⟨fun ⟨_, ⟨D⟩⟩ => D.isBeckChevalley, fun hF => ⟨hF.1, have := hF.1
    BaseChange.nonempty (nerveEquiv.symm.surjective.forall₃.2 fun _ _ _ =>
      nerve.edgeMk_surjective.forall.2 fun f => nerve.edgeMk_surjective.forall.2 fun g =>
        ⟨_, _, _, _, _, _, (NerveFiberLegs.isPullbackSquare_nerve_iff _ _ pullback.condition).2
          (.of_hasPullback f g)⟩) hF⟩⟩

/-- Example: families of objects of `V` indexed by finite sets have base-change data if `V` has
finite coproducts. -/
theorem BaseChange.nonempty_finiteFamily (V : Type u) [SmallCategory V] [HasFiniteCoproducts V] :
    ∃ _ : InnerFibration (nerveMap (ComplementaryLemmas.FiniteFamily.baseFunctor V)),
      Nonempty (BaseChange (nerveMap (ComplementaryLemmas.FiniteFamily.baseFunctor V))) :=
  have : HasPullbacks FintypeCat.Skeleton.{u} :=
    Adjunction.hasLimitsOfShape_of_equivalence FintypeCat.Skeleton.equivalence.functor
  (BaseChange.nonempty_nerveMap_iff _).2 (isBeckChevalleyFibration_finiteFamily V)

/-- Closed subsets of subspaces of `X` have base-change data exactly when `X` is discrete. -/
theorem BaseChange.nonempty_subspace_iff (X : Type u) [TopologicalSpace X] :
    (∃ _ : InnerFibration (nerveMap (AmbiBCSanity.subspace X)),
      Nonempty (BaseChange (nerveMap (AmbiBCSanity.subspace X)))) ↔ DiscreteTopology X :=
  (BaseChange.nonempty_nerveMap_iff _).trans (isBeckChevalleyFibration_subspace_iff X)

/-- Non-example: the vertex `0` of `Δ[1]` is an inner fibration without base-change data. -/
theorem BaseChange.isEmpty_vertex : ∃ _ : InnerFibration
      (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]),
    IsEmpty (BaseChange (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) :=
  have := ChainColimit.quasicategory_stdSimplex.{u} 0
  have h :=
    ComplementaryLemmas.innerFibration_of_isThin (ComplementaryLemmas.CartesianCells.isThin_stdSimplex 1) _
  ⟨h, ⟨fun D => not_isBeckChevalleyFibration_vertex D.isBeckChevalley⟩⟩

/-- Characterisation (the condition of the source): an inner fibration with functors `f_! ⊣ f^*` is
a Beck–Chevalley fibration exactly if `BC[σ]` is invertible for every pullback square `σ`. -/
theorem isBeckChevalleyFibration_iff_isIso
    (adj : ∀ ⦃x y : X _⦋0⦌⦄ (f : Edge x y), FiberAdjunction q f)
    (comp : ∀ ⦃x y z : X _⦋0⦌⦄ ⦃f : Edge x y⦄ ⦃g : Edge y z⦄ ⦃h : Edge x z⦄,
      Edge.CompStruct f g h → ((adj h).pull ≅ (adj g).pull ≫ (adj f).pull))
    (hcomp : ∀ ⦃x y z : X _⦋0⦌⦄ ⦃f : Edge x y⦄ ⦃g : Edge y z⦄ ⦃h : Edge x z⦄
      (τ : Edge.CompStruct f g h),
        ComplementaryLemmas.IsPullbackComparison τ (adj f) (adj g) (adj h) (comp τ).hom) :
    IsBeckChevalleyFibration q ↔ ∀ ⦃x'' x y'' y : X _⦋0⦌⦄ ⦃f'' : Edge x'' y''⦄ ⦃g : Edge y'' y⦄
      ⦃g'' : Edge x'' x⦄ ⦃f : Edge x y⦄ ⦃h : Edge x'' y⦄ (τ₁ : Edge.CompStruct f'' g h)
      (τ₂ : Edge.CompStruct g'' f h), IsPullbackSquare τ₁ τ₂ →
        IsIso ((mateEquiv (adj f).adj (adj f'').adj).symm ((comp τ₂).inv ≫ (comp τ₁).hom)) :=
  ⟨fun hq _ _ _ _ _ _ _ _ _ τ₁ τ₂ h =>
      ComplementaryLemmas.isIso_beckChevalley hq h (hcomp τ₁) (hcomp τ₂),
    ComplementaryLemmas.isBeckChevalleyFibration_of_isIso adj comp hcomp⟩

namespace BaseChange

open BaseChangeData

variable (D : BaseChange q)

/-- Characterisation: for an equivalence `f`, `μ_f^{(-2)}` is defined and `μ_f^{(-2)} ≫ φ_f = 𝟙`. -/
theorem unitAux_zero_of_invStruct {x y : X _⦋0⦌} (f : Edge x y) (I : Edge.InvStruct f) :
    ∃ m, D.unitAux 0 f = some m ∧ m ≫ (D.adj f).adj.counit = 𝟙 _ := by
  have := D.isIso_counit f ⟨I⟩
  refine ⟨inv (D.adj f).adj.counit, ?_, IsIso.inv_hom_id _⟩
  exact dif_pos (⟨I⟩ : Nonempty (Edge.InvStruct f))

/-- An equivalence is `(-2)`-ambidextrous. -/
theorem isNAmbidextrous_of_invStruct {x y : X _⦋0⦌} (f : Edge x y) (I : Edge.InvStruct f) :
    D.IsNAmbidextrous (-2) f := by
  obtain ⟨m, hm, -⟩ := D.unitAux_zero_of_invStruct f I
  have h0 : ((-2 : ℤ) + 2).toNat = 0 := by norm_num
  refine ⟨le_refl _, ?_⟩
  rw [h0, hm]
  rfl

/-- The identity of any vertex is `(-2)`-ambidextrous (the base case). -/
theorem isNAmbidextrous_id (x : X _⦋0⦌) : D.IsNAmbidextrous (-2) (Edge.id x) :=
  D.isNAmbidextrous_of_invStruct _ (Edge.InvStruct.invStructId x)

/-- Non-instance: the edge `0 ⟶ 1` of `Δ[1]` is not an equivalence, hence not
`(-2)`-ambidextrous, for any base-change data over any map to `Δ[1]`. -/
theorem not_isNAmbidextrous_edge₀₁ {C : SSet.{u}} {q : C ⟶ Δ[1]} [InnerFibration q]
    (D : BaseChange q) (f : Edge (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 1)) : ¬ D.IsNAmbidextrous (-2) f := by
  rintro ⟨-, h⟩
  have hI : ¬ Nonempty (Edge.InvStruct f) := fun ⟨I⟩ =>
    not_edge_one_zero' I.inv.edge I.inv.src_eq I.inv.tgt_eq
  have h0 : ((-2 : ℤ) + 2).toNat = 0 := by norm_num
  rw [h0] at h
  simp [unitAux, hI] at h

/-- Degenerate case: nothing is `(-3)`-ambidextrous (`n` ranges over `n ≥ -2`). -/
theorem not_isNAmbidextrous_neg_three {x y : X _⦋0⦌} (f : Edge x y) :
    ¬ D.IsNAmbidextrous (-3) f :=
  fun h => absurd h.1 (by norm_num)

/-- Characterisation: `f` is weakly `(-1)`-ambidextrous iff its diagonal is an equivalence. -/
theorem isWeaklyNAmbidextrous_neg_one_iff {x y : X _⦋0⦌} (f : Edge x y) :
    D.IsWeaklyNAmbidextrous (-1) f ↔ Nonempty (Edge.InvStruct (D.kernelPair f).diag) := by
  have h0 : ((-1 : ℤ) + 1).toNat = 0 := by norm_num
  unfold IsWeaklyNAmbidextrous counitAux
  rw [h0]
  by_cases hI : Nonempty (Edge.InvStruct (D.kernelPair f).diag)
  · obtain ⟨I⟩ := hI
    obtain ⟨m, hm, -⟩ := D.unitAux_zero_of_invStruct _ I
    have hI' : Nonempty (Edge.InvStruct (D.kernelPair f).diag) := ⟨I⟩
    simp [hm, hI']
  · simp [unitAux, hI]

/-- Degenerate case: nothing is weakly `(-2)`-ambidextrous (`n` ranges over `n ≥ -1`). -/
theorem not_isWeaklyNAmbidextrous_neg_two {x y : X _⦋0⦌} (f : Edge x y) :
    ¬ D.IsWeaklyNAmbidextrous (-2) f :=
  fun h => absurd h.1 (by norm_num)

/-- Characterisation: if the diagonal of `f` is an equivalence, `ν_f^{(-1)}` is defined and is
the composite of Construction 4.1.8 built from `μ_δ^{(-2)} = φ_δ⁻¹`. -/
theorem counitAux_zero_of_invStruct {x y : X _⦋0⦌} (f : Edge x y)
    (I : Edge.InvStruct (D.kernelPair f).diag) :
    ∃ m, D.unitAux 0 (D.kernelPair f).diag = some m ∧
      m ≫ (D.adj (D.kernelPair f).diag).adj.counit = 𝟙 _ ∧
      D.counitAux 0 f = some (D.counitOfDiag f m) := by
  obtain ⟨m, hm, hc⟩ := D.unitAux_zero_of_invStruct _ I
  exact ⟨m, hm, hc, by simp [counitAux, hm]⟩

/-- If the diagonal of `f` is an equivalence, `f` is weakly ambidextrous and `ν_f` is
`ν_f^{(-1)}`, the least level. -/
theorem nu_of_invStruct {x y : X _⦋0⦌} (f : Edge x y) (I : Edge.InvStruct (D.kernelPair f).diag)
    (hf : D.IsWeaklyAmbidextrous f) :
    ∃ m, m ≫ (D.adj (D.kernelPair f).diag).adj.counit = 𝟙 _ ∧
      D.nu f hf = D.counitOfDiag f m := by
  obtain ⟨m, -, hc, he⟩ := D.counitAux_zero_of_invStruct f I
  refine ⟨m, hc, ?_⟩
  have key : ∀ k (hk : (D.counitAux k f).isSome = true), k = 0 →
      (D.counitAux k f).get hk = D.counitOfDiag f m := by
    rintro _ hk rfl
    simp [he]
  have h0 : (D.counitAux 0 f).isSome = true := by simp [he]
  exact key _ _ (Nat.find_eq_zero _ |>.2 h0)

/-- Characterisation: for an equivalence `f`, `ν_f : f^* f_! ⟶ id` is inverse to the unit of
`f_! ⊣ f^*`, so it is invertible and has no free scalar. -/
theorem nu_comp_unit_of_invStruct {x y : X _⦋0⦌} (f : Edge x y) (I : Edge.InvStruct f)
    (hf : D.IsWeaklyAmbidextrous f) :
    D.nu f hf ≫ (D.adj f).adj.unit = 𝟙 _ ∧ (D.adj f).adj.unit ≫ D.nu f hf = 𝟙 _ :=
  have := D.quasicategory
  ComplementaryLemmas.nu_inverse_unit D.toBaseChangeData f hf ⟨I⟩

/-- A morphism whose diagonal is an equivalence is weakly ambidextrous. -/
theorem isWeaklyAmbidextrous_of_invStruct {x y : X _⦋0⦌} (f : Edge x y)
    (I : Edge.InvStruct (D.kernelPair f).diag) : D.IsWeaklyAmbidextrous f :=
  ⟨-1, (D.isWeaklyNAmbidextrous_neg_one_iff f).2 ⟨I⟩⟩

/-- Characterisation: at every stage `n ≥ -1`, `μ_f^{(n)}` is the unit of an adjunction
`f^* ⊣ f_!` whose counit is `ν_f^{(n)}`. -/
theorem exists_adjunction_of_unitAux_succ (k : ℕ) {x y : X _⦋0⦌} (f : Edge x y)
    (m : 𝟙 _ ⟶ (D.adj f).pull ≫ (D.adj f).push) (hm : D.unitAux (k + 1) f = some m) :
    ∃ A : Bicategory.Adjunction (D.adj f).pull (D.adj f).push,
      A.unit = m ∧ D.counitAux k f = some A.counit := by
  by_cases h : D.IsAmbiStep (D.unitAux k) f
  · have e : D.unitAux (k + 1) f =
        some (Classical.choose (Classical.choose_spec h.1).2).unit := by
      exact dif_pos h
    rw [e] at hm
    obtain rfl := Option.some.inj hm
    refine ⟨_, rfl, ?_⟩
    rw [Classical.choose_spec (Classical.choose_spec h.1).2]
    exact congrArg (Option.map (D.counitOfDiag f)) (Classical.choose_spec h.1).1
  · have e : D.unitAux (k + 1) f = none := by
      exact dif_neg h
    rw [e] at hm
    cases hm

/-- Characterisation (condition (∗) on pullbacks): if `f` is `(k-1)`-ambidextrous, then for every
pullback square `τ₁ : g ∘ f'' = h`, `τ₂ : f ∘ g'' = h` of `f`, `ν_{f''}^{(k-1)}` is defined. -/
theorem counitAux_of_isPullbackSquare (k : ℕ) {x y : X _⦋0⦌} {f : Edge x y}
    (hf : (D.unitAux (k + 1) f).isSome) ⦃x'' y'' : X _⦋0⦌⦄ ⦃f'' : Edge x'' y''⦄
    ⦃g : Edge y'' y⦄ ⦃g'' : Edge x'' x⦄ ⦃h : Edge x'' y⦄ (τ₁ : Edge.CompStruct f'' g h)
    (τ₂ : Edge.CompStruct g'' f h) (hσ : IsPullbackSquare τ₁ τ₂) :
    (D.counitAux k f'').isSome := by
  unfold BaseChangeData.unitAux at hf
  split_ifs at hf with hs
  · obtain ⟨m, hm, -⟩ := hs.2 τ₁ τ₂ hσ
    simp only [counitAux, hm, Option.map_some, Option.isSome_some]
  · simp only [Option.isSome_none, Bool.false_eq_true] at hf

/-- An equivalence is ambidextrous, and `μ_f` is the inverse of the counit `φ_f`. -/
theorem mu_comp_counit_of_invStruct {x y : X _⦋0⦌} (f : Edge x y) (I : Edge.InvStruct f)
    (hf : D.IsAmbidextrous f) : D.mu f hf ≫ (D.adj f).adj.counit = 𝟙 _ := by
  obtain ⟨m, hm, hc⟩ := D.unitAux_zero_of_invStruct f I
  have key : ∀ k (hk : (D.unitAux k f).isSome = true), k = 0 → (D.unitAux k f).get hk = m := by
    rintro _ hk rfl
    simp [hm]
  have h0 : (D.unitAux 0 f).isSome = true := by simp [hm]
  rw [show D.mu f hf = m from key _ _ (Nat.find_eq_zero _ |>.2 h0), hc]

/-- An equivalence is ambidextrous. -/
theorem isAmbidextrous_of_invStruct {x y : X _⦋0⦌} (f : Edge x y) (I : Edge.InvStruct f) :
    D.IsAmbidextrous f :=
  ⟨-2, D.isNAmbidextrous_of_invStruct f I⟩

/-- The stages agree: every `n` for which `f` is `n`-ambidextrous gives the same `μ_f`. -/
theorem mu_eq_of_unitAux {k : ℕ} {x y : X _⦋0⦌} {f : Edge x y}
    {m : 𝟙 _ ⟶ (D.adj f).pull ≫ (D.adj f).push} (hm : D.unitAux k f = some m)
    (hf : D.IsAmbidextrous f) : D.mu f hf = m :=
  have := D.quasicategory
  ComplementaryLemmas.mu_eq_of_unitAux D hm hf

/-- Independence of choices: whether `f` is `n`-ambidextrous depends on `q` and `f` alone. -/
theorem isNAmbidextrous_iff (D' : BaseChange q) (n : ℤ) {x y : X _⦋0⦌} (f : Edge x y) :
    D.IsNAmbidextrous n f ↔ D'.IsNAmbidextrous n f :=
  have := D.quasicategory
  ComplementaryLemmas.isNAmbidextrous_iff D D' n f

/-- Independence of choices: two choices of `f_! ⊣ f^*` are isomorphic by isomorphisms that respect
the counits, and these carry `μ_f` to `μ_f`. So neither a sign nor a scalar is free. -/
theorem exists_iso_mu (D' : BaseChange q) {x y : X _⦋0⦌} {f : Edge x y} (hf : D.IsAmbidextrous f)
    (hf' : D'.IsAmbidextrous f) :
    ∃ (φ : (D.adj f).pull ≅ (D'.adj f).pull) (ψ : (D.adj f).push ≅ (D'.adj f).push),
      φ.hom ▷ (D.adj f).push ≫ (D'.adj f).pull ◁ ψ.hom ≫ (D'.adj f).adj.counit =
        (D.adj f).adj.counit ∧
      D.mu f hf ≫ φ.hom ▷ (D.adj f).push ≫ (D'.adj f).pull ◁ ψ.hom = D'.mu f hf' :=
  have := D.quasicategory
  ⟨_, _, ComplementaryLemmas.choice_counit D.toBaseChangeData D'.toBaseChangeData f,
    ComplementaryLemmas.choice_mu D D' hf hf'⟩

/-- Independence of choices: with the same functors `f_! ⊣ f^*`, all kernel pairs with diagonal give
the same `ν_f`. So the identifications `π_i ∘ δ ≃ id` of the diagonal leave no loop free. -/
theorem nu_eq_of_kernelPair (κ : ∀ ⦃x y : X _⦋0⦌⦄ (f : Edge x y), KernelPair f) {x y : X _⦋0⦌}
    {f : Edge x y} (hf : D.IsWeaklyAmbidextrous f)
    (hf' : { D.toBaseChangeData with kernelPair := κ : BaseChangeData q }.IsWeaklyAmbidextrous f) :
    { D.toBaseChangeData with kernelPair := κ : BaseChangeData q }.nu f hf' = D.nu f hf :=
  have := D.quasicategory
  ComplementaryLemmas.nu_withKernelPair D.toBaseChangeData κ hf hf'

/-- Base change: a pullback of an `n`-ambidextrous morphism is `n`-ambidextrous. -/
theorem isNAmbidextrous_of_isPullbackSquare {n : ℤ} {x' y' x y : X _⦋0⦌} {f' : Edge x' y'}
    {f : Edge x y} {u : Edge x' x} {v : Edge y' y} {h : Edge x' y} (τ₁ : Edge.CompStruct f' v h)
    (τ₂ : Edge.CompStruct u f h) (hσ : IsPullbackSquare τ₁ τ₂) (hf : D.IsNAmbidextrous n f) :
    D.IsNAmbidextrous n f' :=
  have := D.quasicategory
  ComplementaryLemmas.isNAmbidextrous_of_isPullbackSquare ⟨h, τ₁, τ₂⟩ hσ hf

/-- Example: in the families of objects of a preadditive category, indexed by finite sets, every map
of finite sets is `0`-ambidextrous. -/
theorem isNAmbidextrous_finiteFamily {V : Type u} [SmallCategory V] [Preadditive V]
    [InnerFibration (nerveMap (ComplementaryLemmas.FiniteFamily.baseFunctor V))]
    (D : BaseChange (nerveMap (ComplementaryLemmas.FiniteFamily.baseFunctor V)))
    {x y : (nerve FintypeCat.Skeleton.{u}) _⦋0⦌} (f : Edge x y) : D.IsNAmbidextrous 0 f :=
  ComplementaryLemmas.FiniteFamily.isNAmbidextrous_zero
    (fun _ _ _ _ _ _ _ _ _ τ₁ τ₂ => (isPullbackSquare_iff_isPullback_homEquiv τ₁ τ₂).1) f

/-- Non-example: in the families of finite sets the map of the empty set to a point is not
ambidextrous. Left adjoint to the restriction is the empty set, right adjoint would be a point. -/
theorem not_isAmbidextrous_finiteFamily
    [InnerFibration (nerveMap (ComplementaryLemmas.FiniteFamily.baseFunctor FintypeCat.Skeleton.{u}))]
    (D : BaseChange (nerveMap (ComplementaryLemmas.FiniteFamily.baseFunctor FintypeCat.Skeleton.{u})))
    (f : FintypeCat.Skeleton.mk.{u} 0 ⟶ .mk 1) : ¬ D.IsAmbidextrous (nerve.edgeMk f) := fun hf =>
  (ComplementaryLemmas.FiniteFamily.nonempty_hom_of_isAmbidextrous hf rfl (⟨0⟩ : ULift.{u} (Fin 1))
    (.mk 1) (.mk 0)).elim fun m => (m (⟨0⟩ : ULift.{u} (Fin 1))).down.elim0

attribute [local instance] ComplementaryLemmas.nervePreadditive in
/-- Value: in the families of objects of a preadditive category, `∫_f id` is at each point the
number of elements that `f` sends to this point. -/
theorem integral_id_finiteFamily {V : Type u} [SmallCategory V] [Preadditive V]
    [InnerFibration (nerveMap (ComplementaryLemmas.FiniteFamily.baseFunctor V))]
    (D : BaseChange (nerveMap (ComplementaryLemmas.FiniteFamily.baseFunctor V)))
    {x y : FintypeCat.Skeleton.{u}} (f : x ⟶ y) (hf : D.IsAmbidextrous (nerve.edgeMk f))
    {T : QCat.{u}} (c : ComplementaryLemmas.QCatHom T
      (fiberQCat (nerveMap (ComplementaryLemmas.FiniteFamily.baseFunctor V)) (nerveEquiv.symm y)))
    (t : ULift.{u} (Fin y.len)) :
    (D.adj (nerve.edgeMk f)).integral (D.mu _ hf) (𝟙 (c ≫ (D.adj (nerve.edgeMk f)).pull)) ▷
        ComplementaryLemmas.FiniteFamily.member t =
      Fintype.card {s // f s = t} • 𝟙 (c ≫ ComplementaryLemmas.FiniteFamily.member t) :=
  ComplementaryLemmas.FiniteFamily.integral_mu_id_whiskerRight_member
    (fun _ _ _ _ _ _ _ _ _ τ₁ τ₂ => (isPullbackSquare_iff_isPullback_homEquiv τ₁ τ₂).1) hf c t

/-- Characterisation: `Nm_f` corresponds to `ν_f` under `Map(f_!, f_*) ≃ Map(f^* f_!, id)`. -/
theorem normMap_homEquiv_symm {x y : X _⦋0⦌} (f : Edge x y) (hf : D.IsWeaklyAmbidextrous f)
    {fStar : fiberQCat q x ⟶ fiberQCat q y} (A : Bicategory.Adjunction (D.adj f).pull fStar) :
    A.homEquiv₂.symm (D.normMap f hf A ≫ (λ_ fStar).inv) = D.nu f hf := by
  rw [normMap]
  erw [Category.assoc (A.homEquiv₂ (D.nu f hf)) (λ_ fStar).hom (λ_ fStar).inv,
    Iso.hom_inv_id (λ_ fStar), Category.comp_id (A.homEquiv₂ (D.nu f hf)),
    Equiv.symm_apply_apply]

/-- If the diagonal of `f` is an equivalence, `Nm_f` is the adjunct of the composite
`ν_f^{(-1)}` built from `φ_δ⁻¹`. -/
theorem normMap_of_invStruct {x y : X _⦋0⦌} (f : Edge x y)
    (I : Edge.InvStruct (D.kernelPair f).diag) (hf : D.IsWeaklyAmbidextrous f)
    {fStar : fiberQCat q x ⟶ fiberQCat q y} (A : Bicategory.Adjunction (D.adj f).pull fStar) :
    ∃ m, m ≫ (D.adj (D.kernelPair f).diag).adj.counit = 𝟙 _ ∧
      A.homEquiv₂.symm (D.normMap f hf A ≫ (λ_ fStar).inv) = D.counitOfDiag f m := by
  obtain ⟨m, hc, he⟩ := D.nu_of_invStruct f I hf
  exact ⟨m, hc, by rw [normMap_homEquiv_symm, he]⟩

/-- Characterisation: `Nm_f` is the adjunct of `ν_f` under `f^* ⊣ f_*`, `ν_f = ε ∘ Nm_f f^*`. -/
theorem normMap_whiskerRight_counit {x y : X _⦋0⦌} (f : Edge x y)
    (hf : D.IsWeaklyAmbidextrous f) {fStar : fiberQCat q x ⟶ fiberQCat q y}
    (A : Bicategory.Adjunction (D.adj f).pull fStar) :
    D.normMap f hf A ▷ (D.adj f).pull ≫ A.counit = D.nu f hf :=
  homEquiv₂_whiskerRight_counit_aux A _

end BaseChange

/-- The 2-morphism `M ⟹ M` of `Z` given by one leg `u : p ⟶ m` used twice. -/
def Correspondence.Hom.ofLeg {D : BaseChange q} {x y : X _⦋0⦌} (M : Correspondence X x y)
    {p : X _⦋0⦌} (u : Edge p M.apex) {l : Edge p x} {r : Edge p y} (ul : Edge.CompStruct u M.left l)
    (ur : Edge.CompStruct u M.right r) (hu : D.IsAmbidextrous u) : M.Hom D M :=
  ⟨p, u, u, l, r, ul, ul, ur, ur, hu⟩

/-- Characterisation: `Θ` sends the 2-morphism `M ⟹ M` through an equivalence leg `u` (both
legs `u`, the same 2-simplices) to the identity of `g_! f^*`. -/
theorem Correspondence.Hom.theta_ofLeg {D : BaseChange q} {x y : X _⦋0⦌}
    (M : Correspondence X x y) {p : X _⦋0⦌} (u : Edge p M.apex) {l : Edge p x} {r : Edge p y}
    (ul : Edge.CompStruct u M.left l) (ur : Edge.CompStruct u M.right r) (I : Edge.InvStruct u)
    (hu : D.IsAmbidextrous u) : (Correspondence.Hom.ofLeg M u ul ur hu).theta = 𝟙 _ := by
  have hμ := D.mu_comp_counit_of_invStruct u I hu
  simp only [Correspondence.Hom.theta, Correspondence.Hom.ofLeg]
  exact theta_aux (D.comp ul) (D.pushComp ur) (D.mu u hu) (D.adj u).adj.counit hμ

/-- Degenerate case: `Θ` sends the identity span `x ← x → x` to a 1-morphism isomorphic to the
identity of `C_x`. -/
theorem Correspondence.theta_idSpan (D : BaseChange q) (x : X _⦋0⦌) :
    Nonempty (Correspondence.theta D ⟨x, .id x, .id x⟩ ≅ 𝟙 _) :=
  ⟨whiskerRightIso (D.pullId x) _ ≪≫ λ_ _ ≪≫
    (conjugateIsoEquiv (Adjunction.id _) (D.adj (.id x)).adj).symm (D.pullId x).symm⟩

/-- Characterisation (item (c'')): the inverse of `Θ`'s compatibility isomorphism is the source's
composite `r_! l^* ≅ g'_! b_! a^* f^* ⟶ g'_! f'^* g_! f^*`, through `BC[σ]` itself (bracketed as
the inverse of the defining chain). -/
theorem Correspondence.thetaCompIso_inv (D : BaseChange q) {x y z : X _⦋0⦌}
    (M : Correspondence X x y) (N : Correspondence X y z) (σ : M.CompData N) :
    (Correspondence.thetaCompIso D M N σ).inv =
      ((((D.adj σ.l).pull ◁ (D.pushComp σ.br).inv ≫ (D.comp σ.al).hom ▷ _) ≫
        (α_ _ _ _).hom) ≫ (D.adj M.left).pull ◁ (((α_ _ _ _).inv ≫
          (mateEquiv (D.adj M.right).adj (D.adj σ.b).adj).symm
            ((D.comp σ.τ₂).inv ≫ (D.comp σ.τ₁).hom) ▷ (D.adj N.right).push) ≫ (α_ _ _ _).hom)) ≫
        (α_ _ _ _).inv :=
  rfl

/-- Composition data of `M` with the identity span `y ← y → y` along the degenerate
square (`a = id`, `b = M.right`), given that the square is a pullback. -/
def Correspondence.CompData.idSpan {x y : X _⦋0⦌} (M : Correspondence X x y)
    (hσ : IsPullbackSquare (Edge.CompStruct.compId M.right) (Edge.CompStruct.idComp M.right)) :
    M.CompData ⟨y, .id y, .id y⟩ where
  apex := M.apex
  a := .id _
  b := M.right
  h := M.right
  τ₁ := .compId M.right
  τ₂ := .idComp M.right
  isPullback := hσ
  l := M.left
  r := M.right
  al := .idComp M.left
  br := .compId M.right

/-- Degenerate case: composing `M` with the identity span `y ← y → y` along the degenerate square
(`a = id`, `b = M.right`), the composite span is `M`, and `Θ` gives `Θ(M) ≫ Θ(id_y) ≅ Θ(M)`. -/
theorem Correspondence.comp_idSpan (D : BaseChange q) {x y : X _⦋0⦌} (M : Correspondence X x y)
    (hσ : IsPullbackSquare (Edge.CompStruct.compId M.right) (Edge.CompStruct.idComp M.right)) :
    M.comp ⟨y, .id y, .id y⟩ (Correspondence.CompData.idSpan M hσ) = M ∧
      Nonempty (M.theta D ≫ Correspondence.theta D ⟨y, .id y, .id y⟩ ≅ M.theta D) :=
  ⟨rfl, ⟨Correspondence.thetaCompIso D M _ (Correspondence.CompData.idSpan M hσ)⟩⟩

/-- The kernel-pair square of `f` as composition data of `x ← x → y` (legs `id_x`, `f`)
with `y ← x → x` (legs `f`, `id_x`): `a = π₂`, `b = π₁`, composite legs `l = π₂`, `r = π₁`. -/
def Correspondence.CompData.kernelPair (D : BaseChange q) {x y : X _⦋0⦌} (f : Edge x y) :
    Correspondence.CompData (⟨x, .id x, f⟩ : Correspondence X x y) ⟨x, f, .id x⟩ where
  apex := (D.kernelPair f).pt
  a := (D.kernelPair f).π₂
  b := (D.kernelPair f).π₁
  h := (D.kernelPair f).h
  τ₁ := (D.kernelPair f).τ₁
  τ₂ := (D.kernelPair f).τ₂
  isPullback := (D.kernelPair f).isPullback
  l := (D.kernelPair f).π₂
  r := (D.kernelPair f).π₁
  al := .compId _
  br := .compId _

/-- Characterisation (item (c'') against Construction 4.1.8): at the kernel-pair square of `f`,
the composite `counitOfDiag f μ` defining `ν_f` factors through `Θ`'s compatibility isomorphism
`Θ(x ← x → y) ≫ Θ(y ← x → x) ≅ Θ(x ← x ×_y x → x)`, so both invert the same `BC[σ]` in the same
orientation. The comparisons `id^* ≅ 𝟙` are written out. -/
theorem Correspondence.counitOfDiag_eq_thetaCompIso (D : BaseChange q) {x y : X _⦋0⦌}
    (f : Edge x y)
    (μ : 𝟙 _ ⟶ (D.adj (D.kernelPair f).diag).pull ≫ (D.adj (D.kernelPair f).diag).push) :
    D.counitOfDiag f μ =
      ((λ_ _).inv ≫ (D.pullId x).inv ▷ _ ≫ (α_ _ _ _).inv ≫ (ρ_ _).inv ≫
        _ ◁ ((conjugateIsoEquiv (Adjunction.id _) (D.adj (.id x)).adj).symm
          (D.pullId x).symm).inv ≫ (α_ _ _ _).hom) ≫
      (Correspondence.thetaCompIso D ⟨x, .id x, f⟩ ⟨x, f, .id x⟩
        (Correspondence.CompData.kernelPair D f)).hom ≫
      _ ◁ ((D.pushComp (.compId (D.kernelPair f).π₁)).inv ≫
        _ ◁ ((conjugateIsoEquiv (Adjunction.id _) (D.adj (.id x)).adj).symm
          (D.pullId x).symm).hom ≫ (ρ_ _).hom) ≫
      ((D.comp (.compId (D.kernelPair f).π₂)).hom ≫ (D.pullId x).hom ▷ _ ≫ (λ_ _).hom) ▷ _ ≫
      _ ◁ ((λ_ _).inv ≫ μ ▷ _ ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
      ((D.comp (D.kernelPair f).diag₂).inv ≫ (D.pullId x).hom) ▷ _ ≫ (λ_ _).hom ≫
      (D.pushComp (D.kernelPair f).diag₁).hom ≫
      ((conjugateIsoEquiv (Adjunction.id _) (D.adj (.id x)).adj).symm (D.pullId x).symm).hom :=
  haveI := D.isIso_beckChevalley _ _ (D.kernelPair f).isPullback
  thetaCompIso_aux (asIso ((mateEquiv (D.adj f).adj (D.adj (D.kernelPair f).π₁).adj).symm
      ((D.comp (D.kernelPair f).τ₂).inv ≫ (D.comp (D.kernelPair f).τ₁).hom))).symm
    (D.comp (.compId (D.kernelPair f).π₂)) (D.pushComp (.compId (D.kernelPair f).π₁))
    (D.pullId x) ((conjugateIsoEquiv (Adjunction.id _) (D.adj (.id x)).adj).symm
      (D.pullId x).symm) _

/-- `𝟙 Δ[0]` is an inner fibration (supplied locally). -/
local instance innerFibration_id_point : InnerFibration (𝟙 (Δ[0] : SSet.{u})) :=
  ⟨innerFibrations.id_mem _⟩

namespace PointBaseChange

/-- A terminal simplicial set has at most one `n`-simplex. -/
private theorem subsingleton_obj_of_isTerminal {Y : SSet.{u}} (hY : IsTerminal Y) (n : ℕ) :
    Subsingleton (Y _⦋n⦌) :=
  ⟨fun _ _ => yonedaEquiv.symm.injective (hY.hom_ext _ _)⟩

set_option warn.classDefReducibility false in
open SimplexCategory.Truncated SimplicialObject.Truncated in
/-- The `2`-truncation of a terminal simplicial set has a unique vertex. -/
private noncomputable def uniqueTruncObj₀ {Y : SSet.{u}} (hY : IsTerminal Y) :
    Unique (((truncation 2).obj Y) _⦋0⦌₂) :=
  { default := StabilizationSanity.vertexOfIsTerminal hY,
    uniq := fun _ => @Subsingleton.elim _ (subsingleton_obj_of_isTerminal hY 0) _ _ }

/-- 2-cells between 1-morphisms into a terminal quasi-category are unique. -/
private theorem subsingleton_twoCell {a b : QCat.{u}} (hb : IsTerminal b.obj) (f g : a ⟶ b) :
    Subsingleton (f ⟶ g) := by
  have hI : IsTerminal ((ihom a.obj).obj b.obj) := StabilizationSanity.isTerminalIhom hb _
  refine ⟨fun α β => CatEnrichedOrdinary.Hom.ext _ _ ?_⟩
  exact @Subsingleton.elim _ (@Truncated.HomotopyCategory.subsingleton_hom
    ((truncation 2).obj ((ihom a.obj).obj b.obj)) (uniqueTruncObj₀ hI)
    (subsingleton_obj_of_isTerminal hI 1) _ _) _ _

/-- A 2-cell between 1-morphisms into a terminal quasi-category. -/
private noncomputable def twoCell {a b : QCat.{u}} (hb : IsTerminal b.obj) (f g : a ⟶ b) :
    f ⟶ g := by
  have hI : IsTerminal ((ihom a.obj).obj b.obj) := StabilizationSanity.isTerminalIhom hb _
  letI := uniqueTruncObj₀ hI
  exact CatEnrichedOrdinary.Hom.mk (eqToHom (@Subsingleton.elim
    ((truncation 2).obj ((ihom a.obj).obj b.obj)).HomotopyCategory _ _ _))

/-- 1-morphisms into a terminal quasi-category are isomorphic. -/
private noncomputable def isoOfIsTerminal {a b : QCat.{u}} (hb : IsTerminal b.obj)
    (f g : a ⟶ b) : f ≅ g :=
  ⟨twoCell hb f g, twoCell hb g f, (subsingleton_twoCell hb f f).elim _ _,
    (subsingleton_twoCell hb g g).elim _ _⟩

/-- Every 2-cell between 1-morphisms into a terminal quasi-category is invertible. -/
private theorem isIso_of_isTerminal {a b : QCat.{u}} (hb : IsTerminal b.obj) {f g : a ⟶ b}
    (α : f ⟶ g) : IsIso α :=
  ⟨twoCell hb g f, (subsingleton_twoCell hb f f).elim _ _, (subsingleton_twoCell hb g g).elim _ _⟩

/-- An adjunction between terminal quasi-categories, with any prescribed counit. -/
private noncomputable def adjOfIsTerminal {a b : QCat.{u}} (ha : IsTerminal a.obj)
    (hb : IsTerminal b.obj) (f : a ⟶ b) (g : b ⟶ a) (ε : g ≫ f ⟶ 𝟙 b) :
    Bicategory.Adjunction f g where
  unit := twoCell ha _ _
  counit := ε
  left_triangle := (subsingleton_twoCell hb _ _).elim _ _
  right_triangle := (subsingleton_twoCell ha _ _).elim _ _

/-- The fiber of `𝟙 Δ[0]` over its vertex is terminal. -/
private noncomputable def isTerminalFiber (x : (Δ[0] : SSet.{u}) _⦋0⦌) :
    IsTerminal (fiberQCat (𝟙 (Δ[0] : SSet.{u})) x).obj :=
  stdSimplex.isTerminalObj₀.ofIso (asIso (pullback.snd (𝟙 _) (const x))).symm

/-- Cone spaces in a terminal simplicial set are terminal. -/
private noncomputable def isTerminalConeSpace {Y : SSet.{u}} (hY : IsTerminal Y) {K : SSet.{u}}
    (p : K ⟶ Y) : IsTerminal (coneSpace p) :=
  StabilizationSanity.isTerminalPullback _ _
    (StabilizationSanity.isTerminalIhom (StabilizationSanity.isTerminalIhom hY _) _) hY
    (StabilizationSanity.isTerminalIhom (StabilizationSanity.isTerminalIhom hY _) _)
    (StabilizationSanity.isTerminalIhom (StabilizationSanity.isTerminalIhom hY _) _)

/-- Every edge of `Δ[0]` is an identity. -/
private theorem edge_eq_id {x y : (Δ[0] : SSet.{u}) _⦋0⦌} (f : Edge x y) :
    ∃ h : x = y, h ▸ f = Edge.id x := by
  obtain rfl : x = y := @Subsingleton.elim _ (subsingleton_obj_of_isTerminal
    stdSimplex.isTerminalObj₀ 0) _ _
  exact ⟨rfl, Edge.ext (@Subsingleton.elim _ (subsingleton_obj_of_isTerminal
    stdSimplex.isTerminalObj₀ 1) _ _)⟩

/-- An edge of `Δ[0]` between any two vertices. -/
private noncomputable def pointEdge (x y : (Δ[0] : SSet.{u}) _⦋0⦌) : Edge x y :=
  (Edge.id x).ofEq rfl
    (@Subsingleton.elim _ (subsingleton_obj_of_isTerminal stdSimplex.isTerminalObj₀ 0) _ _)

/-- A 2-simplex of `Δ[0]` over any three edges. -/
private noncomputable def pointCompStruct {x y z : (Δ[0] : SSet.{u}) _⦋0⦌} (f : Edge x y)
    (g : Edge y z) (h : Edge x z) : Edge.CompStruct f g h :=
  have := subsingleton_obj_of_isTerminal
    (stdSimplex.isTerminalObj₀ : IsTerminal (Δ[0] : SSet.{u})) 1
  Edge.CompStruct.mk (Edge.CompStruct.idCompId x).simplex (Subsingleton.elim _ _)
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- Every edge of `Δ[0]` is an equivalence. -/
private theorem nonempty_invStruct {x y : (Δ[0] : SSet.{u}) _⦋0⦌} (f : Edge x y) :
    Nonempty (Edge.InvStruct f) := by
  obtain ⟨rfl, hf⟩ := edge_eq_id f
  subst hf
  exact ⟨Edge.InvStruct.invStructId x⟩

/-- Every commutative square of `Δ[0]` is a pullback square (its cone spaces are
terminal). -/
private theorem isPullbackSquare_point {x'' x y'' y : (Δ[0] : SSet.{u}) _⦋0⦌}
    {f'' : Edge x'' y''} {g : Edge y'' y} {g'' : Edge x'' x} {f : Edge x y} {h : Edge x'' y}
    (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h) : IsPullbackSquare τ₁ τ₂ := by
  have := subsingleton_obj_of_isTerminal
    (stdSimplex.isTerminalObj₀ : IsTerminal (Δ[0] : SSet.{u})) 2
  exact ⟨StabilizationSanity.vertexOfIsTerminal (isTerminalConeSpace stdSimplex.isTerminalObj₀ _),
    Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _,
    StabilizationSanity.isHomTerminal_of_isTerminal
      (isTerminalConeSpace stdSimplex.isTerminalObj₀ _) _⟩

/-- Over `𝟙 Δ[0]` every edge is Cartesian and coCartesian, and every `BC[σ]` edge is an
identity, so `𝟙 Δ[0]` is a Beck–Chevalley fibration. -/
private theorem isBeckChevalleyFibration_point :
    IsBeckChevalleyFibration (𝟙 (Δ[0] : SSet.{u})) := by
  refine ⟨inferInstance, fun c s hs => ⟨s, hs, rfl, ?_⟩, fun c s hs => ⟨s, hs, rfl, ?_⟩, ?_⟩
  · intro n σ τ _ sq
    exact ⟨⟨{ l := τ, fac_left := by simpa only [Category.comp_id] using sq.w.symm }⟩⟩
  · intro n σ τ _ sq
    exact ⟨⟨{ l := τ, fac_left := by simpa only [Category.comp_id] using sq.w.symm }⟩⟩
  · intros
    exact nonempty_invStruct _

/-- The adjunction `f_! ⊣ f^*` over an edge of `Δ[0]`, for `𝟙 Δ[0]`: transports and
unit and counit are the unique ones. -/
private noncomputable def fiberAdjunction {x y : (Δ[0] : SSet.{u}) _⦋0⦌} (f : Edge x y) :
    FiberAdjunction (𝟙 (Δ[0] : SSet.{u})) f where
  push := ObjectProperty.homMk ((isTerminalFiber y).from _)
  pull := ObjectProperty.homMk ((isTerminalFiber x).from _)
  pushHomotopy := stdSimplex.isTerminalObj₀.from _
  pushHomotopy_over := stdSimplex.isTerminalObj₀.hom_ext _ _
  pushHomotopy_zero := stdSimplex.isTerminalObj₀.hom_ext _ _
  pushHomotopy_one := stdSimplex.isTerminalObj₀.hom_ext _ _
  pushHomotopy_cocartesian _ := by
    intro n σ τ _ sq
    exact ⟨⟨{ l := τ, fac_left := by simpa only [Category.comp_id] using sq.w.symm }⟩⟩
  pullHomotopy := stdSimplex.isTerminalObj₀.from _
  pullHomotopy_over := stdSimplex.isTerminalObj₀.hom_ext _ _
  pullHomotopy_zero := stdSimplex.isTerminalObj₀.hom_ext _ _
  pullHomotopy_one := stdSimplex.isTerminalObj₀.hom_ext _ _
  pullHomotopy_cartesian _ := by
    intro n σ τ _ sq
    exact ⟨⟨{ l := τ, fac_left := by simpa only [Category.comp_id] using sq.w.symm }⟩⟩
  adj := adjOfIsTerminal (isTerminalFiber x) (isTerminalFiber y) _ _
    (twoCell (isTerminalFiber y) _ _)
  unit_transport := by
    obtain ⟨P, hP⟩ := exists_isHomotopyClass (𝟙 (fiberQCat (𝟙 (Δ[0] : SSet.{u})) x))
      (ObjectProperty.homMk ((isTerminalFiber y).from _) :
        fiberQCat (𝟙 (Δ[0] : SSet.{u})) x ⟶ fiberQCat (𝟙 (Δ[0] : SSet.{u})) y)
      (overEdgeSrc _ f) (overEdgeTgt _ f) _
      (overEdgeLift_zero _ f (stdSimplex.isTerminalObj₀.from _)
        (stdSimplex.isTerminalObj₀.hom_ext _ _) _ (stdSimplex.isTerminalObj₀.hom_ext _ _))
      (overEdgeLift_one _ f (stdSimplex.isTerminalObj₀.from _)
        (stdSimplex.isTerminalObj₀.hom_ext _ _) _ (stdSimplex.isTerminalObj₀.hom_ext _ _))
    obtain ⟨Q, hQ⟩ := exists_isHomotopyClass
      (ObjectProperty.homMk ((isTerminalFiber x).from _) :
        fiberQCat (𝟙 (Δ[0] : SSet.{u})) y ⟶ fiberQCat (𝟙 (Δ[0] : SSet.{u})) x)
      (𝟙 (fiberQCat (𝟙 (Δ[0] : SSet.{u})) y))
      (overEdgeSrc _ f) (overEdgeTgt _ f) _
      (overEdgeLift_zero _ f (stdSimplex.isTerminalObj₀.from _)
        (stdSimplex.isTerminalObj₀.hom_ext _ _) _ (stdSimplex.isTerminalObj₀.hom_ext _ _))
      (overEdgeLift_one _ f (stdSimplex.isTerminalObj₀.from _)
        (stdSimplex.isTerminalObj₀.hom_ext _ _) _ (stdSimplex.isTerminalObj₀.hom_ext _ _))
    refine ⟨P, Q, hP, hQ, hP.eq ?_⟩
    have hpp : (ObjectProperty.homMk ((isTerminalFiber y).from _) :
          fiberQCat (𝟙 (Δ[0] : SSet.{u})) x ⟶ fiberQCat (𝟙 (Δ[0] : SSet.{u})) y) ≫
        (ObjectProperty.homMk ((isTerminalFiber x).from _) :
          fiberQCat (𝟙 (Δ[0] : SSet.{u})) y ⟶ fiberQCat (𝟙 (Δ[0] : SSet.{u})) x) = 𝟙 _ :=
      ObjectProperty.hom_ext _ ((isTerminalFiber x).hom_ext _ _)
    have hu := (congrArg CatEnrichedOrdinary.Hom.base
      ((subsingleton_twoCell (isTerminalFiber x) _ _).elim
        (adjOfIsTerminal (isTerminalFiber x) (isTerminalFiber y) _ _
          (twoCell (isTerminalFiber y) _ _)).unit (eqToHom hpp.symm))).trans
      (base_eqToHom hpp.symm)
    erw [hu, overEdgeLift_whisker _ f _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) _
      (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _), eqToHom_map]
    exact (hQ.hoPre _).eqToHom_comp _

/-- The kernel pair of an edge `f` of `Δ[0]`: apex `x`, projections and diagonal
identities; the square is a pullback and the diagonal is the edge between terminal cones. -/
private noncomputable def kernelPair {x y : (Δ[0] : SSet.{u}) _⦋0⦌} (f : Edge x y) :
    KernelPair f where
  pt := x
  π₁ := .id x
  π₂ := .id x
  h := f
  τ₁ := .idComp f
  τ₂ := .idComp f
  isPullback := isPullbackSquare_point _ _
  diag := .id x
  diag₁ := .idCompId x
  diag₂ := .idCompId x
  isDiagonal := by
    have h2 := subsingleton_obj_of_isTerminal
      (stdSimplex.isTerminalObj₀ : IsTerminal (Δ[0] : SSet.{u})) 2
    have ht : ∃ t : (Δ[0] : SSet.{u}) _⦋3⦌,
        (Δ[0] : SSet.{u}).δ 0 t = (Edge.CompStruct.idComp f).simplex ∧
        (Δ[0] : SSet.{u}).δ 1 t = (Δ[0] : SSet.{u}).σ 0 f.edge ∧
        (Δ[0] : SSet.{u}).δ 2 t = (Edge.CompStruct.idComp f).simplex ∧
        (Δ[0] : SSet.{u}).δ 3 t = (Edge.CompStruct.idCompId x).simplex :=
      ⟨(Δ[0] : SSet.{u}).σ 0 (Edge.CompStruct.idComp f).simplex, Subsingleton.elim _ _,
        Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    exact ⟨.idComp f, ht, ht⟩

end PointBaseChange

open PointBaseChange in
/-- Base-change data over `𝟙 Δ[0]` (with `InnerFibration (𝟙 Δ[0])` supplied locally): the
Beck–Chevalley condition holds, every transport, comparison and kernel pair is the unique one, and
every 2-cell between functors into a fiber is invertible. -/
noncomputable def BaseChange.point : BaseChange (𝟙 (Δ[0] : SSet.{u})) where
  isBeckChevalley := isBeckChevalleyFibration_point
  adj _ _ f := PointBaseChange.fiberAdjunction f
  comp _ _ _ _ _ _ τ := (ComplementaryLemmas.exists_isPullbackComparison τ _ _ _).choose
  isPullbackComparison_comp _ _ _ _ _ _ τ :=
    (ComplementaryLemmas.exists_isPullbackComparison τ _ _ _).choose_spec
  pullId _ := (ComplementaryLemmas.exists_isPullbackUnit _).choose
  isPullbackUnit_pullId _ := (ComplementaryLemmas.exists_isPullbackUnit _).choose_spec
  kernelPair _ _ f := PointBaseChange.kernelPair f
  isIso_beckChevalley _ _ _ _ _ _ _ _ _ _ _ _ := isIso_of_isTerminal (isTerminalFiber _) _
  isIso_counit _ _ _ _ := isIso_of_isTerminal (isTerminalFiber _) _
  quasicategory := ComplementaryLemmas.quasicategory_stdSimplex 0
  exists_isPullbackSquare x y'' _ f g := ⟨x, pointEdge x y'', .id x, f,
    pointCompStruct _ g f, .idComp f, isPullbackSquare_point _ _⟩

/-- Non-vacuity: `SSet.BaseChange (𝟙 Δ[0])` is inhabited. -/
theorem BaseChange.nonempty_point : Nonempty (BaseChange (𝟙 (Δ[0] : SSet.{u}))) :=
  ⟨BaseChange.point⟩

/-- At a concrete datum, the identity of the vertex of `Δ[0]` is `(-2)`-ambidextrous for
`BaseChange.point` (the ⸢admits⸣ case is not vacuous). -/
theorem BaseChange.point_isNAmbidextrous_id (x : (Δ[0] : SSet.{u}) _⦋0⦌) :
    BaseChange.point.IsNAmbidextrous (-2) (Edge.id x) :=
  BaseChange.point.isNAmbidextrous_id x

open PointBaseChange in
/-- For `BaseChange.point`, every edge has a unit `μ^{(k-2)}` at every stage `k`. -/
private theorem BaseChange.point_unitAux_isSome (k : ℕ) :
    ∀ {x y : (Δ[0] : SSet.{u}) _⦋0⦌} (f : Edge x y),
      (BaseChange.point.unitAux k f).isSome := by
  induction k with
  | zero =>
    intro x y f
    exact Option.isSome_iff_exists.2 ⟨_, dif_pos (nonempty_invStruct f)⟩
  | succ k ih =>
    intro x y f
    have hc : ∀ {x' y' : (Δ[0] : SSet.{u}) _⦋0⦌} (f' : Edge x' y'),
        BaseChange.point.HasCounit (BaseChange.point.unitAux k) f' := fun f' =>
      ⟨_, (Option.some_get (ih _)).symm,
        adjOfIsTerminal (isTerminalFiber _) (isTerminalFiber _) _ _ _, rfl⟩
    exact Option.isSome_iff_exists.2 ⟨_, dif_pos (⟨hc f, fun _ _ f'' _ _ _ _ _ _ => hc f''⟩ :
      BaseChange.point.IsAmbiStep (BaseChange.point.unitAux k) f)⟩

/-- At a concrete datum: for `BaseChange.point`, every edge of `Δ[0]`, in particular every
identity, is `n`-ambidextrous for every `n ≥ -2`; both clauses of condition (∗) hold. -/
theorem BaseChange.point_isNAmbidextrous {x y : (Δ[0] : SSet.{u}) _⦋0⦌} (f : Edge x y) (n : ℤ)
    (hn : -2 ≤ n) : BaseChange.point.IsNAmbidextrous n f :=
  ⟨hn, BaseChange.point_unitAux_isSome _ f⟩

open PointBaseChange in
/-- Degenerate case: over `𝟙 Δ[0]` any two composable spans have composition data (the square of
`Δ[0]` is a pullback), so `Θ`'s compatibility isomorphism applies to them. -/
theorem Correspondence.nonempty_compData_point {x y z : (Δ[0] : SSet.{u}) _⦋0⦌}
    (M : Correspondence Δ[0] x y) (N : Correspondence Δ[0] y z) :
    ∃ σ : M.CompData N, Nonempty (M.theta BaseChange.point ≫ N.theta BaseChange.point ≅
      (M.comp N σ).theta BaseChange.point) := by
  let b := pointEdge M.apex N.apex
  let r := pointEdge M.apex z
  let σ : M.CompData N := ⟨M.apex, .id _, b, M.right, pointCompStruct b N.left M.right,
    .idComp M.right, isPullbackSquare_point _ _, M.left, r, .idComp M.left,
    pointCompStruct b N.right r⟩
  exact ⟨σ, ⟨Correspondence.thetaCompIso _ M N σ⟩⟩

end SSet
