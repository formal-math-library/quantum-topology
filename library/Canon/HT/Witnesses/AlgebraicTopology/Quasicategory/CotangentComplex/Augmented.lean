import Canon.AlgebraicTopology.Quasicategory.CotangentComplex.Augmented
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic

universe u

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.CotangentComplex.Augmented

open CategoryTheory SSet Simplicial MonoidalCategory MonoidalClosed Opposite

/-- The `i`-th vertex of an `n`-simplex. -/
def vtx (K : SSet.{u}) {n : ℕ} (i : Fin (n + 1)) (σ : K _⦋n⦌) : K _⦋0⦌ :=
  K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ

/-- The source of an edge. -/
def src (K : SSet.{u}) (e : K _⦋1⦌) : K _⦋0⦌ := K.map (SimplexCategory.δ (1 : Fin 2)).op e

/-- The target of an edge. -/
def tgt (K : SSet.{u}) (e : K _⦋1⦌) : K _⦋0⦌ := K.map (SimplexCategory.δ (0 : Fin 2)).op e

theorem δ_one_eq_const : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by
  ext x; fin_cases x; rfl

theorem δ_zero_eq_const : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by
  ext x; fin_cases x; rfl

theorem src_eq_vtx (K : SSet.{u}) (e : K _⦋1⦌) : src K e = vtx K 0 e := by
  rw [src, vtx, δ_one_eq_const]

theorem tgt_eq_vtx (K : SSet.{u}) (e : K _⦋1⦌) : tgt K e = vtx K 1 e := by
  rw [tgt, vtx, δ_zero_eq_const]

theorem vtx_map (K : SSet.{u}) {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) (σ : K _⦋n⦌) :
    vtx K i (K.map θ.op σ) = vtx K (θ.toOrderHom i) σ := by
  simp only [vtx]
  rw [← FunctorToTypes.map_comp_apply, ← op_comp, SimplexCategory.const_comp]

theorem vtx_zero (K : SSet.{u}) (x : K _⦋0⦌) : vtx K 0 x = x := by
  simp only [vtx]
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from SimplexCategory.eq_const_to_zero _ |>.symm]
  simp

theorem vtx_app {K L : SSet.{u}} (f : K ⟶ L) {n : ℕ} (i : Fin (n + 1)) (σ : K _⦋n⦌) :
    vtx L i (f.app _ σ) = f.app _ (vtx K i σ) :=
  (NatTrans.naturality_apply f _ σ).symm

/-- A simplicial set whose simplices are the chains of a preorder on its vertices. -/
structure Posetal (B : SSet.{u}) where
  le : B _⦋0⦌ → B _⦋0⦌ → Prop
  le_refl : ∀ x, le x x
  le_trans : ∀ x y z, le x y → le y z → le x z
  edge_le : ∀ e : B _⦋1⦌, le (src B e) (tgt B e)
  simplex_ext : ∀ {n : ℕ} (σ τ : B _⦋n⦌), (∀ i, vtx B i σ = vtx B i τ) → σ = τ
  lift : ∀ {K : SSet.{u}} (v : K _⦋0⦌ → B _⦋0⦌), (∀ e : K _⦋1⦌, le (v (src K e)) (v (tgt K e))) →
    (K ⟶ B)
  lift_app : ∀ {K : SSet.{u}} (v : K _⦋0⦌ → B _⦋0⦌) (hv) (k : K _⦋0⦌), (lift v hv).app _ k = v k

namespace Posetal

variable {B : SSet.{u}} (hB : Posetal B)
include hB

theorem hom_ext {K : SSet.{u}} (f g : K ⟶ B) (h : ∀ k : K _⦋0⦌, f.app _ k = g.app _ k) :
    f = g := by
  ext n σ
  obtain ⟨n⟩ := n
  induction n using SimplexCategory.rec with | _ n => ?_
  change f.app _ σ = g.app _ σ
  exact hB.simplex_ext _ _ fun i => by rw [vtx_app, vtx_app, h]

theorem app_le {K : SSet.{u}} (f : K ⟶ B) (e : K _⦋1⦌) :
    hB.le (f.app _ (src K e)) (f.app _ (tgt K e)) := by
  have := hB.edge_le (f.app _ e)
  rwa [src_eq_vtx, tgt_eq_vtx, vtx_app, vtx_app, ← src_eq_vtx, ← tgt_eq_vtx] at this

end Posetal

theorem arrows_ext {P : Type u} [Preorder P] {n : ℕ} (F G : ComposableArrows P n)
    (h : ∀ i, F.obj i = G.obj i) : F = G :=
  CategoryTheory.Functor.ext h (fun _ _ _ => Subsingleton.elim _ _)

/-- The nerve of a preorder is posetal. -/
def nervePosetal (P : Type u) [Preorder P] : Posetal (nerve P) where
  le x y := x.obj 0 ≤ y.obj 0
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  edge_le e := leOfHom (e.map (homOfLE (Fin.zero_le 1)))
  simplex_ext σ τ h := arrows_ext _ _ fun i =>
    congrArg (fun x : ComposableArrows P 0 => x.obj 0) (h i)
  lift {K} v hv :=
    { app n := ↾fun σ => (Monotone.functor (f := fun i => (v (vtx K i σ)).obj 0) (by
        intro i j hij
        have := hv (K.map (SimplexCategory.mkOfLe i j hij).op σ)
        rwa [src_eq_vtx, tgt_eq_vtx, vtx_map, vtx_map] at this) : Fin (n.unop.len + 1) ⥤ P)
      naturality n m θ := by
        ext σ
        rename_i i
        change (v (vtx K i (K.map θ σ))).obj 0 = (v (vtx K _ σ)).obj 0
        rw [show θ = θ.unop.op from rfl, vtx_map]
        rfl }
  lift_app {K} v hv k := ComposableArrows.ext₀ (by
      change (v (vtx K 0 k)).obj 0 = (v k).obj 0
      rw [vtx_zero])

theorem hom_zero_eq {d : SimplexCategoryᵒᵖ} (θ θ' : op ⦋0⦌ ⟶ d) : θ = θ' :=
  Quiver.Hom.unop_inj ((SimplexCategory.eq_const_to_zero _).trans
    (SimplexCategory.eq_const_to_zero _).symm)

section IHom

variable {A B : SSet.{u}}

/-- The component of a simplex of `ihom A B` at `θ`. -/
def happ {n : SimplexCategoryᵒᵖ} (x : ((ihom A).obj B).obj n) (d : SimplexCategoryᵒᵖ)
    (θ : n ⟶ d) (a : A.obj d) : B.obj d :=
  Functor.HomObj.app (A := coyoneda.obj (op n)) x d θ a

theorem happ_map {n n' : SimplexCategoryᵒᵖ} (g : n ⟶ n') (x : ((ihom A).obj B).obj n)
    (d : SimplexCategoryᵒᵖ) (θ : n' ⟶ d) (a : A.obj d) :
    happ (((ihom A).obj B).map g x) d θ a = happ x d (g ≫ θ) a := rfl

theorem happ_nat {n : SimplexCategoryᵒᵖ} (x : ((ihom A).obj B).obj n)
    {d d' : SimplexCategoryᵒᵖ} (f : d ⟶ d') (θ : n ⟶ d) (a : A.obj d) :
    B.map f (happ x d θ a) = happ x d' (θ ≫ f) (A.map f a) :=
  (ConcreteCategory.congr_hom
    (Functor.HomObj.naturality (A := coyoneda.obj (op n)) x f θ) a).symm

theorem happ_ext {n : SimplexCategoryᵒᵖ} {x y : ((ihom A).obj B).obj n}
    (h : ∀ (k : ℕ) (θ : n ⟶ op ⦋k⦌) (a : A _⦋k⦌), happ x _ θ a = happ y _ θ a) : x = y := by
  apply Functor.functorHom_ext
  intro d θ
  obtain ⟨d⟩ := d
  induction d using SimplexCategory.rec with | _ k => ?_
  ext a
  exact h k θ a

/-- The map `A ⟶ B` of a vertex of `ihom A B`. -/
def evV (x : ((ihom A).obj B) _⦋0⦌) : A ⟶ B where
  app m := ↾fun a => happ x m (SimplexCategory.const m.unop ⦋0⦌ 0).op a
  naturality m m' f := by
    ext a
    change happ x m' _ (A.map f a) = B.map f (happ x m _ a)
    rw [happ_nat, hom_zero_eq (_ ≫ f)]

theorem evV_app_zero (x : ((ihom A).obj B) _⦋0⦌) (a : A _⦋0⦌) :
    (evV x).app _ a = happ x _ (𝟙 _) a := by
  exact congrArg (fun θ => happ x _ θ a) (hom_zero_eq _ _)

theorem vtx_happ {n : SimplexCategoryᵒᵖ} (x : ((ihom A).obj B).obj n) {k : ℕ}
    (θ : n ⟶ op ⦋k⦌) (a : A _⦋k⦌) (j : Fin (k + 1)) :
    vtx B j (happ x _ θ a) = happ x _ (θ ≫ (SimplexCategory.const ⦋0⦌ ⦋k⦌ j).op) (vtx A j a) :=
  happ_nat x _ θ a

variable (hB : Posetal B)

/-- The pointwise order on vertices of `ihom A B`. -/
def ihomLe (x y : ((ihom A).obj B) _⦋0⦌) : Prop :=
  ∀ a : A _⦋0⦌, hB.le (happ x _ (𝟙 _) a) (happ y _ (𝟙 _) a)

/-- The uncurried map `A ⊗ K ⟶ B` of a monotone family of vertices of `ihom A B`. -/
def ihomUncurried {K : SSet.{u}} (v : K _⦋0⦌ → ((ihom A).obj B) _⦋0⦌)
    (hv : ∀ e : K _⦋1⦌, ihomLe hB (v (src K e)) (v (tgt K e))) : A ⊗ K ⟶ B :=
  hB.lift (K := A ⊗ K) (fun p => happ (v p.2) _ (𝟙 _) p.1) (by
      rintro ⟨α, β⟩
      refine hB.le_trans _ _ _ ?_ (hv β _)
      have := hB.app_le (evV (v (src K β))) α
      rwa [evV_app_zero, evV_app_zero] at this)

/-- If `B` is posetal, so is `ihom A B`, ordered pointwise. -/
def ihomPosetal (A : SSet.{u}) : Posetal ((ihom A).obj B) where
  le := ihomLe hB
  le_refl _ _ := hB.le_refl _
  le_trans _ _ _ h h' a := hB.le_trans _ _ _ (h a) (h' a)
  edge_le e a := by
    have := hB.edge_le (happ e (op ⦋1⦌) (𝟙 _) (A.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a))
    rw [src, tgt, happ_nat, happ_nat, ← FunctorToTypes.map_comp_apply,
      ← FunctorToTypes.map_comp_apply, hom_zero_eq (_ ≫ (SimplexCategory.δ 1).op) (𝟙 _),
      hom_zero_eq (_ ≫ (SimplexCategory.δ 0).op) (𝟙 _), FunctorToTypes.map_id_apply,
      Category.id_comp, Category.id_comp] at this
    rw [src, tgt, happ_map, happ_map, Category.comp_id, Category.comp_id]
    exact this
  simplex_ext {n} σ τ h := by
    apply happ_ext
    intro k θ a
    apply hB.simplex_ext
    intro j
    rw [vtx_happ, vtx_happ]
    have hθ : θ ≫ (SimplexCategory.const ⦋0⦌ ⦋k⦌ j).op =
        (SimplexCategory.const ⦋0⦌ ⦋n⦌ (θ.unop.toOrderHom j)).op ≫ 𝟙 _ := by
      rw [Category.comp_id, ← SimplexCategory.const_comp]; rfl
    rw [hθ, ← happ_map, ← happ_map]
    change happ (vtx _ _ σ) _ _ _ = happ (vtx _ _ τ) _ _ _
    rw [h]
  lift {K} v hv := (FunctorToTypes.functorHomEquiv A K B).symm (ihomUncurried hB v hv)
  lift_app {K} v hv k := by
    apply happ_ext
    intro m θ a
    apply hB.simplex_ext
    intro j
    change vtx B j ((ihomUncurried hB v hv).app _ (a, K.map θ k)) = vtx B j (happ (v k) _ θ a)
    refine (vtx_app (ihomUncurried hB v hv) j (show (A ⊗ K) _⦋m⦌ from (a, K.map θ k))).trans ?_
    rw [vtx_happ (v k), hom_zero_eq (θ ≫ _) (𝟙 _)]
    change (hB.lift _ _).app _ (show (A ⊗ K) _⦋0⦌ from (vtx A j a, vtx K j (K.map θ k))) = _
    rw [hB.lift_app]
    change happ (v (vtx K j (K.map θ k))) _ (𝟙 _) (vtx A j a) = _
    rw [vtx, ← FunctorToTypes.map_comp_apply, hom_zero_eq (θ ≫ _) (𝟙 _),
      FunctorToTypes.map_id_apply]

end IHom

namespace Posetal

variable {K : SSet.{u}} (hK : Posetal K)
include hK

/-- The simplex of a posetal simplicial set with prescribed monotone vertices. -/
def simplexOf {n : ℕ} (g : Fin (n + 1) → K _⦋0⦌) (hg : ∀ i j, i ≤ j → hK.le (g i) (g j)) :
    K _⦋n⦌ :=
  (hK.lift (K := Δ[n]) (fun w => g (w 0))
    (fun ε => hg _ _ (stdSimplex.monotone_apply ε (Fin.zero_le 1)))).app _
    (stdSimplex.objEquiv.symm (𝟙 _))

theorem vtx_simplexOf {n : ℕ} (g : Fin (n + 1) → K _⦋0⦌) (hg) (i : Fin (n + 1)) :
    vtx K i (hK.simplexOf g hg) = g i := by
  rw [simplexOf, vtx_app, hK.lift_app]
  rfl

theorem edge_eq (e e' : K _⦋1⦌) (hs : src K e = src K e') (ht : tgt K e = tgt K e') :
    e = e' :=
  hK.simplex_ext _ _ fun i => by
    fin_cases i
    · simpa [src_eq_vtx] using hs
    · simpa [tgt_eq_vtx] using ht

theorem face_eq (t : K _⦋2⦌) (θ : ⦋1⦌ ⟶ ⦋2⦌) (e : K _⦋1⦌)
    (h0 : vtx K (θ.toOrderHom 0) t = src K e) (h1 : vtx K (θ.toOrderHom 1) t = tgt K e) :
    K.map θ.op t = e :=
  hK.edge_eq _ _ (by rw [src_eq_vtx, vtx_map, h0]) (by rw [tgt_eq_vtx, vtx_map, h1])

theorem le_of_edge {x y : K _⦋0⦌} (e : Truncated.Edge (X := (truncation 2).obj K) x y) :
    hK.le x y := by
  rcases e with ⟨e, rfl, rfl⟩
  exact hK.edge_le e

/-- The edge of a posetal simplicial set between two comparable vertices. -/
def edgeOf {x y : K _⦋0⦌} (h : hK.le x y) : Truncated.Edge (X := (truncation 2).obj K) x y where
  edge := hK.simplexOf ![x, y] (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
      first | (exact hK.le_refl _) | (exact h))
  src_eq := by
    change src K _ = x
    rw [src_eq_vtx, hK.vtx_simplexOf]; rfl
  tgt_eq := by
    change tgt K _ = y
    rw [tgt_eq_vtx, hK.vtx_simplexOf]; rfl

open Truncated in
/-- The homotopy category of a posetal simplicial set is thin. -/
theorem hoHom_subsingleton (a b : ((truncation 2).obj K).HomotopyCategory) :
    Subsingleton (a ⟶ b) := by
  let W : MorphismProperty ((truncation 2).obj K).HomotopyCategory := fun a b φ =>
    ∃ e : Truncated.Edge a.as.as b.as.as, φ = HomotopyCategory.homMk e
  have : W.ContainsIdentities :=
    ⟨fun a => ⟨Truncated.Edge.id _, (HomotopyCategory.homMk_id _).symm⟩⟩
  have : W.IsStableUnderComposition := ⟨by
    rintro a b c _ _ ⟨e₁, rfl⟩ ⟨e₂, rfl⟩
    have h₁ : hK.le a.as.as b.as.as := by
      exact hK.le_of_edge e₁
    have h₂ : hK.le b.as.as c.as.as := by
      exact hK.le_of_edge e₂
    let g : Fin 3 → K _⦋0⦌ := ![a.as.as, b.as.as, c.as.as]
    have hg : ∀ i j, i ≤ j → hK.le (g i) (g j) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢ <;>
        first | (exact hK.le_refl _) | (exact h₁) | (exact h₂) | (exact hK.le_trans _ _ _ h₁ h₂)
    let t := hK.simplexOf g hg
    let e₃ : Truncated.Edge a.as.as c.as.as :=
      { edge := K.map (SimplexCategory.δ 1).op t
        src_eq := by
          change src K (K.map (SimplexCategory.δ 1).op t) = g 0
          rw [src_eq_vtx, vtx_map]; exact hK.vtx_simplexOf g hg 0
        tgt_eq := by
          change tgt K (K.map (SimplexCategory.δ 1).op t) = g 2
          rw [tgt_eq_vtx, vtx_map]; exact hK.vtx_simplexOf g hg 2 }
    exact ⟨e₃, HomotopyCategory.homMk_comp_homMk
      { simplex := t
        d₂ := hK.face_eq t (SimplexCategory.δ 2) e₁.edge
          ((hK.vtx_simplexOf g hg 0).trans e₁.src_eq.symm)
          ((hK.vtx_simplexOf g hg 1).trans e₁.tgt_eq.symm)
        d₀ := hK.face_eq t (SimplexCategory.δ 0) e₂.edge
          ((hK.vtx_simplexOf g hg 1).trans e₂.src_eq.symm)
          ((hK.vtx_simplexOf g hg 2).trans e₂.tgt_eq.symm)
        d₁ := rfl }⟩⟩
  have : W.IsMultiplicative := {}
  have hW := HomotopyCategory.morphismProperty_eq_top (W := W) (fun e => ⟨e, rfl⟩)
  constructor
  intro φ ψ
  obtain ⟨e, rfl⟩ : W φ := by rw [hW]; trivial
  obtain ⟨e', rfl⟩ : W ψ := by rw [hW]; trivial
  congr 1
  ext
  exact hK.edge_eq _ _ (e.src_eq.trans e'.src_eq.symm) (e.tgt_eq.trans e'.tgt_eq.symm)

end Posetal

section QCat

/-- The hom-categories of `QCat`. -/
local instance homCategoryQCat (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

theorem twoCell_subsingleton {A B : QCat.{u}} (hB : Posetal B.obj) (f g : A ⟶ B) :
    Subsingleton (f ⟶ g) :=
  ⟨fun α β => CatEnrichedOrdinary.Hom.ext α β
    (@Subsingleton.elim _ ((ihomPosetal hB A.obj).hoHom_subsingleton _ _) _ _)⟩

/-- The 2-cell `f ⟶ g` into a posetal quasi-category, for `f ≤ g` on vertices. -/
def twoCell {A B : QCat.{u}} (hB : Posetal B.obj) (f g : A ⟶ B)
    (h : ∀ a : A.obj _⦋0⦌, hB.le (f.hom.app _ a) (g.hom.app _ a)) : f ⟶ g :=
  CatEnrichedOrdinary.Hom.mk (Truncated.HomotopyCategory.homMk
    ((ihomPosetal hB A.obj).edgeOf (x := (CatEnrichedOrdinary.homEquiv f).as.as)
      (y := (CatEnrichedOrdinary.homEquiv g).as.as) h))

/-- An adjunction between posetal quasi-categories from the unit and counit inequalities. -/
def adjOfLe {A B : QCat.{u}} (hA : Posetal A.obj) (hB : Posetal B.obj) (f : A ⟶ B) (g : B ⟶ A)
    (unit : ∀ a : A.obj _⦋0⦌, hA.le a (g.hom.app _ (f.hom.app _ a)))
    (counit : ∀ b : B.obj _⦋0⦌, hB.le (f.hom.app _ (g.hom.app _ b)) b) :
    Bicategory.Adjunction f g where
  unit := twoCell hA (𝟙 A) (f ≫ g) unit
  counit := twoCell hB (g ≫ f) (𝟙 B) counit
  left_triangle := @Subsingleton.elim _ (twoCell_subsingleton hB _ _) _ _
  right_triangle := @Subsingleton.elim _ (twoCell_subsingleton hA _ _) _ _

end QCat

/-- The commutative ring `ℤ` as a vertex of `N(CommRing)`. -/
abbrev intVertex : (nerve CommRingCat.{0}) _⦋0⦌ := nerveEquiv.symm (CommRingCat.of ℤ)

/-- The algebra structure map `C : ℤ ⟶ ℤ[X]`. -/
noncomputable def polyUnit : CommRingCat.of ℤ ⟶ CommRingCat.of (Polynomial ℤ) :=
  CommRingCat.ofHom Polynomial.C

/-- The augmentation `ℤ[X] ⟶ ℤ`, `X ↦ 0`. -/
noncomputable def polyAug : CommRingCat.of (Polynomial ℤ) ⟶ CommRingCat.of ℤ :=
  CommRingCat.ofHom (Polynomial.evalRingHom 0)

theorem polyUnit_polyAug : polyUnit ≫ polyAug = 𝟙 _ := by
  ext x
  simp [polyUnit, polyAug]

/-- Genuine instance: the polynomial ring `ℤ[X]` augmented over `ℤ` by `X ↦ 0`, an object of
`N(CommRing)` with `ℤ ⟶ ℤ[X] ⟶ ℤ` the identity (Lurie, Higher Algebra, §7.3.4, augmented
`A`-algebras, on discrete commutative rings). -/
noncomputable def intPolyAugmented : AugmentedAlgebra intVertex where
  obj := nerveEquiv.symm (CommRingCat.of (Polynomial ℤ))
  unit := nerve.edgeMk polyUnit
  aug := nerve.edgeMk polyAug
  retract := by
    rw [← nerve.edgeMk_id]
    exact ((nerve.nonempty_compStruct_iff _ _ _).2 polyUnit_polyAug).some

/-- The augmentation of `ℤ[X]` is not invertible: `X` and `0` both go to `0`. -/
theorem polyAug_not_injective : ¬ Function.Injective (Polynomial.evalRingHom (0 : ℤ)) :=
  fun h => Polynomial.X_ne_zero (h (by simp))

open Pointwise

/-- The commutative algebra `E = 2ℕ` of `(𝒫(ℕ), +, {0})`: `0 ∈ E` and `E + E ⊆ E`. -/
def evens : Set ℕ := {n | Even n}

theorem evens_add_evens : evens + evens ⊆ evens := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact Even.add ha hb

/-- `E`-modules in `𝒫(ℕ)`: the `S` with `E + S ⊆ S`. -/
abbrev EvenModule : Type := {S : Set ℕ // evens + S ⊆ S}

theorem val_mono : Monotone (Subtype.val : EvenModule → Set ℕ) := fun _ _ h => h

/-- The free `E`-module `E + S`. -/
def freeEven (S : Set ℕ) : EvenModule :=
  ⟨evens + S, by
    rw [← add_assoc]
    exact Set.add_subset_add evens_add_evens subset_rfl⟩

theorem freeEven_mono : Monotone freeEven := fun _ _ h =>
  Set.add_subset_add subset_rfl h

/-- The map of nerves induced by a monotone map of preorders. -/
def nerveMap {P Q : Type} [Preorder P] [Preorder Q] (f : P → Q) (hf : Monotone f) :
    nerve P ⟶ nerve Q :=
  (nervePosetal Q).lift (K := nerve P) (fun x => ComposableArrows.mk₀ (f (x.obj 0)))
    (fun e => hf ((nervePosetal P).edge_le e))

theorem nerveMap_app {P Q : Type} [Preorder P] [Preorder Q] (f : P → Q) (hf : Monotone f)
    (x : (nerve P) _⦋0⦌) : ((nerveMap f hf).app _ x).obj 0 = f (x.obj 0) := by
  exact congrArg (fun y : ComposableArrows Q 0 => y.obj 0) ((nervePosetal Q).lift_app _ _ x)

/-- `C = N(𝒫(ℕ))`. -/
abbrev subsetQCat : QCat.{0} := ⟨nerve (Set ℕ), inferInstance⟩

/-- `Mod_E(C) = N({S | E + S ⊆ S})`. -/
abbrev evenModuleQCat : QCat.{0} := ⟨nerve EvenModule, inferInstance⟩

/-- The forgetful functor `Mod_E(C) ⟶ C`. -/
def evenForget : evenModuleQCat ⟶ subsetQCat :=
  ObjectProperty.homMk (nerveMap Subtype.val val_mono)

/-- `Free : C ⟶ Mod_E(C)`, `S ↦ E + S`. -/
def evenFree : subsetQCat ⟶ evenModuleQCat :=
  ObjectProperty.homMk (nerveMap freeEven freeEven_mono)

/-- Genuine instance: the free module functor `S ↦ E + S` of the commutative algebra `E = 2ℕ`
in the posetal monoidal ∞-category `N(𝒫(ℕ))`, left adjoint to `forget : Mod_E ⟶ 𝒫(ℕ)` (Lurie,
Higher Algebra, §7.3.5: `Free ⊣ forget`). -/
def evenFreeModule : FreeModuleFunctor evenForget where
  free := evenFree
  adj := adjOfLe (nervePosetal _) (nervePosetal _) _ _
    (fun a => by
      change a.obj 0 ≤ ((nerveMap Subtype.val val_mono).app _
        ((nerveMap freeEven freeEven_mono).app _ a)).obj 0
      rw [nerveMap_app, nerveMap_app]
      intro x hx
      exact ⟨0, ⟨0, rfl⟩, x, hx, zero_add x⟩)
    (fun b => by
      change ((nerveMap freeEven freeEven_mono).app _
        ((nerveMap Subtype.val val_mono).app _ b)).obj 0 ≤ b.obj 0
      rw [nerveMap_app, nerveMap_app]
      exact (b.obj 0).2)

/-- `Free(1) = E`: the free `E`-module on the unit `{0}` is `E` itself. -/
theorem evenFreeModule_freeUnit :
    ((evenFreeModule.freeUnit (ComposableArrows.mk₀ ({0} : Set ℕ))).obj 0).1 = evens := by
  change (((nerveMap freeEven freeEven_mono).app (op ⦋0⦌)
    (ComposableArrows.mk₀ ({0} : Set ℕ) : (nerve (Set ℕ)) _⦋0⦌)).obj 0).1 = evens
  exact (congrArg Subtype.val (nerveMap_app freeEven freeEven_mono _)).trans (add_zero evens)

end HT.Witnesses.AlgebraicTopology.Quasicategory.CotangentComplex.Augmented
