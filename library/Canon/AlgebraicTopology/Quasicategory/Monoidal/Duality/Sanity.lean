import Canon.AlgebraicTopology.Quasicategory.Monoidal.Duality
import Canon.AlgebraicTopology.Quasicategory.Presentable.Basic
import Canon.AlgebraicTopology.TQFT.Extended.Duals
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet.DualitySanity

/-- Variance: `actRight act m₀` is `a ↦ act(a, m₀)` on vertices (`m₀` in the module slot).
Catalogue: ht-def-internal-hom. -/
theorem actRight_app {A M : SSet.{u}} (act : A ⊗ M ⟶ M) (m₀ : M _⦋0⦌) (a : A _⦋0⦌) :
    (actRight act m₀).app _ a = act.app _ (a, m₀) := by
  show act.app _ (a, (const m₀).app _ a) = _
  rw [const_app, Subsingleton.elim (SimplexCategory.const _ _ _) (𝟙 _)]
  simp

/-- `(- ⊗ m₀)_*` commutes with the constant-diagram functors on vertices. -/
theorem hK_holds {A M : SSet.{u}} (act : A ⊗ M ⟶ M) (m₀ : M _⦋0⦌) (h : A _⦋0⦌) (K : SSet.{u}) :
    (hoFunctor.map ((ihom K).map (actRight act m₀))).toFunctor.obj
        (hoObj ((curry (snd K A)).app _ h)) =
      hoObj ((curry (snd K M)).app _ ((actRight act m₀).app _ h)) := by
  have : curry (snd K A) ≫ (ihom K).map (actRight act m₀) =
      actRight act m₀ ≫ curry (snd K M) := by
    rw [← curry_natural_right, ← curry_natural_left]; rfl
  exact congrArg hoObj (congrArg (fun g => g.app (op ⦋0⦌) h) this)

/-- Two universal arrows from `F` at `x`, `x'` to the same object have isomorphic sources
(only bijectivity at `x` and `x'` is used). -/
theorem iso_of_bijective {A B : Type*} [Category A] [Category B] (F : A ⥤ B) {x x' : A} {y : B}
    {e : F.obj x ⟶ y} {e' : F.obj x' ⟶ y}
    (u₁ : Function.Bijective fun f : x' ⟶ x => F.map f ≫ e)
    (u₂ : Function.Bijective fun f : x ⟶ x => F.map f ≫ e)
    (u₃ : Function.Bijective fun f : x ⟶ x' => F.map f ≫ e')
    (u₄ : Function.Bijective fun f : x' ⟶ x' => F.map f ≫ e') : Nonempty (x ≅ x') := by
  obtain ⟨f, hf⟩ := u₁.2 e'
  obtain ⟨g, hg⟩ := u₃.2 e
  have hf' : F.map f ≫ e = e' := hf
  have hg' : F.map g ≫ e' = e := hg
  refine ⟨⟨g, f, u₂.1 ?_, u₄.1 ?_⟩⟩
  · change F.map (g ≫ f) ≫ e = F.map (𝟙 x) ≫ e
    rw [F.map_comp, F.map_id, Category.assoc, hf', hg', Category.id_comp]
  · change F.map (f ≫ g) ≫ e' = F.map (𝟙 x') ≫ e'
    rw [F.map_comp, F.map_id, Category.assoc, hg', hf', Category.id_comp]

/-- Uniqueness: two relative inner Homs `Hom_A(m₀, m₁)` are isomorphic in every `h(A^K)`.
Catalogue: ht-def-internal-hom. -/
theorem IsRelativeInnerHom.unique {A M : SSet.{u}} {act : A ⊗ M ⟶ M} {m₀ m₁ : M _⦋0⦌}
    {h h' : A _⦋0⦌} {ev : Edge ((actRight act m₀).app _ h) m₁}
    {ev' : Edge ((actRight act m₀).app _ h') m₁} (H : IsRelativeInnerHom act m₀ m₁ h ev)
    (H' : IsRelativeInnerHom act m₀ m₁ h' ev') (K : SSet.{u}) :
    Nonempty (hoObj ((curry (snd K A)).app _ h) ≅ hoObj ((curry (snd K A)).app _ h')) := by
  obtain ⟨_, u⟩ := H K
  obtain ⟨_, u'⟩ := H' K
  exact iso_of_bijective _ (u _ fun _ => trivial) (u _ fun _ => trivial)
    (u' _ fun _ => trivial) (u' _ fun _ => trivial)

/-- Uniqueness of the bundled inner Hom object: any two `Hom_A(m₀, m₁)` agree in `hA`.
Catalogue: ht-con-internal-hom-inner-hom-object. -/
theorem RelativeInnerHom.unique {A M : SSet.{u}} {act : A ⊗ M ⟶ M} {m₀ m₁ : M _⦋0⦌}
    (R R' : RelativeInnerHom act m₀ m₁) :
    Nonempty (hoObj ((curry (snd Δ[0] A)).app _ R.obj) ≅
      hoObj ((curry (snd Δ[0] A)).app _ R'.obj)) :=
  IsRelativeInnerHom.unique R.isRelativeInnerHom R'.isRelativeInnerHom Δ[0]

/-- Agreement with Gaitsgory–Rozenblyum's notion of relative inner Hom: for Lurie's monoidal
model acting on itself by its tensor product, a relative inner Hom is exactly
`SSet.IsInternalHom`.
Catalogue: ht-def-internal-hom. -/
theorem isRelativeInnerHom_tensor_iff {C : SSet.{u}} {q : C ⟶ assNerve.{u}}
    (T : MonoidalTensorUnit q) (c d h : (monoidalUnderlying q) _⦋0⦌)
    (ev : Edge ((actRight T.tensor c).app _ h) d) :
    IsRelativeInnerHom T.tensor c d h ev ↔ IsInternalHom T c d h ev :=
  forall_congr' fun _ => exists_congr fun _ =>
    ⟨fun H E => H E.as.as fun _ => trivial, fun H E _ => H (hoObj E)⟩

/-- Monotonicity in the test class: an inner Hom on the test objects `P` is one on any smaller
class `Q ⊆ P`.
Catalogue: ht-def-enriched-hom-object. -/
theorem IsInnerHomOn.mono {A M : SSet.{u}} {act : A ⊗ M ⟶ M} {P Q : A _⦋0⦌ → Prop}
    (hQP : ∀ a, Q a → P a) {m₀ m₁ : M _⦋0⦌} {h : A _⦋0⦌}
    {ev : Edge ((actRight act m₀).app _ h) m₁} (H : IsInnerHomOn act P m₀ m₁ h ev) :
    IsInnerHomOn act Q m₀ m₁ h ev := fun K =>
  let ⟨hK, u⟩ := H K
  ⟨hK, fun E hE => u E fun k => hQP _ (hE k)⟩

/-- The constant-diagram map `X ⟶ X^1` out of the unit `1` is an isomorphism. -/
theorem isIso_curry_snd_unit (A : SSet.{u}) : IsIso (curry (snd (𝟙_ SSet.{u}) A)) := by
  apply isIso_of_yoneda_map_bijective
  intro T
  have : (fun x : T ⟶ A => x ≫ curry (snd (𝟙_ SSet.{u}) A)) =
      fun x => curry ((λ_ T).hom ≫ x) := by
    funext x
    rw [← curry_natural_left, whiskerLeft_snd, CartesianMonoidalCategory.leftUnitor_hom]
  rw [this]
  refine ⟨fun x y hxy => (cancel_epi (λ_ T).hom).1 (curry_injective hxy), fun g => ?_⟩
  exact ⟨(λ_ T).inv ≫ uncurry g, by simp⟩

/-- `hX ⥤ h(X^1)`, `x ↦ Δ_1 x`, is fully faithful. -/
def constFullyFaithful (X : SSet.{u}) :
    (hoFunctor.map (curry (snd (𝟙_ SSet.{u}) X))).toFunctor.FullyFaithful :=
  haveI := isIso_curry_snd_unit X
  (Cat.equivOfIso (hoFunctor.mapIso (asIso (curry (snd (𝟙_ SSet.{u}) X))))).fullyFaithfulFunctor

/-- Test (`(Funct_A(M, N))^{Spc} ≃ Maps(M, N)`, its `π₀` form): at a vertex `u` acting trivially
(`u ⊗ m₀ = m₀`, e.g. the unit), maps `u → Hom_A(m₀, m₁)` in `hA` are maps `m₀ → m₁` in `hM`.
Catalogue: ht-con-internal-hom-inner-hom-object. -/
theorem relativeInnerHom_hom_equiv {A M : SSet.{u}} {act : A ⊗ M ⟶ M} {m₀ m₁ : M _⦋0⦌}
    (R : RelativeInnerHom act m₀ m₁) (u : A _⦋0⦌) (hu : (actRight act m₀).app _ u = m₀) :
    Nonempty ((hoObj u ⟶ hoObj R.obj) ≃ (hoObj m₀ ⟶ hoObj m₁)) := by
  obtain ⟨_, H⟩ := R.isRelativeInnerHom (𝟙_ SSet.{u})
  have hE : (hoFunctor.map ((ihom (𝟙_ SSet.{u})).map (actRight act m₀))).toFunctor.obj
      (hoObj ((curry (snd (𝟙_ SSet.{u}) A)).app _ u)) =
        hoObj ((curry (snd (𝟙_ SSet.{u}) M)).app _ m₀) := by
    rw [hK_holds, hu]
  exact ⟨((constFullyFaithful A).homEquiv (X := hoObj u) (Y := hoObj R.obj)).trans
    ((Equiv.ofBijective _ (H ((curry (snd (𝟙_ SSet.{u}) A)).app _ u) fun _ => trivial)).trans
      (((eqToIso hE).homCongr (Iso.refl _)).trans
        ((constFullyFaithful M).homEquiv (X := hoObj m₀) (Y := hoObj m₁)).symm))⟩

/-- The trivial action of the point on itself. -/
abbrev pointAct : (Δ[0] ⊗ Δ[0] : SSet.{u}) ⟶ Δ[0] := fst _ _

open SimplexCategory.Truncated SimplicialObject.Truncated in
/-- Degenerate (terminal) case: for the point acting on itself, every `(h, ev)` represents
`Maps(- ⊗ m₀, m₁)` on any class `P` of test objects, even `P = ∅` (every `h(A^K)` is terminal;
the test condition restricts the diagrams, not the representing object).
Catalogue: ht-def-enriched-hom-object. -/
theorem isInnerHomOn_point (P : (Δ[0] : SSet.{u}) _⦋0⦌ → Prop) (m₀ m₁ h : (Δ[0] : SSet.{u}) _⦋0⦌)
    (ev : Edge ((actRight pointAct m₀).app _ h) m₁) :
    IsInnerHomOn pointAct P m₀ m₁ h ev := by
  intro K
  refine ⟨hK_holds pointAct m₀ h K, fun E _ => ?_⟩
  let Y := (ihom K).obj (Δ[0] : SSet.{u})
  have hT : IsTerminal Y := stdSimplex.isTerminalObj₀.isTerminalObj (ihom K) _
  have h₀ : Unique (Y _⦋0⦌) :=
    { default := yonedaEquiv (hT.from _)
      uniq := fun _ => yonedaEquiv.symm.injective (hT.hom_ext _ _) }
  have h₁ : Subsingleton (Y _⦋1⦌) := ⟨fun _ _ => yonedaEquiv.symm.injective (hT.hom_ext _ _)⟩
  have : Unique (((SSet.truncation 2).obj Y) _⦋0⦌₂) := h₀
  have : Subsingleton (((SSet.truncation 2).obj Y) _⦋1⦌₂) := h₁
  have so : Subsingleton (hoFunctor.obj Y) :=
    inferInstanceAs (Subsingleton ((SSet.truncation 2).obj Y).HomotopyCategory)
  have sh : ∀ x y : hoFunctor.obj Y, Subsingleton (x ⟶ y) :=
    fun x y => Truncated.HomotopyCategory.subsingleton_hom _ x y
  exact ⟨fun a b _ => (sh _ _).elim a b, fun _ => ⟨eqToHom (so.elim _ _), (sh _ _).elim _ _⟩⟩

/-- Degenerate case: the point acting on itself has a (unique) inner Hom `Hom(m₀, m₁)`.
Catalogue: ht-con-internal-hom-inner-hom-object. -/
theorem relativeInnerHom_point_nonempty (m₀ m₁ : (Δ[0] : SSet.{u}) _⦋0⦌)
    (ev : Edge ((actRight pointAct m₀).app _ m₀) m₁) :
    Nonempty (RelativeInnerHom pointAct m₀ m₁) :=
  ⟨⟨m₀, ev, isInnerHomOn_point _ m₀ m₁ m₀ ev⟩⟩

namespace PosetalModel

open SSet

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
  rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]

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
    rw [src, tgt, happ_nat, happ_nat, ← Functor.map_comp_apply,
      ← Functor.map_comp_apply, hom_zero_eq (_ ≫ (SimplexCategory.δ 1).op) (𝟙 _),
      hom_zero_eq (_ ≫ (SimplexCategory.δ 0).op) (𝟙 _), Functor.map_id_apply,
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
    rw [vtx, ← Functor.map_comp_apply, hom_zero_eq (θ ≫ _) (𝟙 _),
      Functor.map_id_apply]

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
        first | (exact hK.le_refl _) | (exact h₁) | (exact h₂) |
          (exact hK.le_trans _ _ _ h₁ h₂)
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

namespace Posetal

variable {K : SSet.{u}} (hK : Posetal K)
include hK

open Truncated in
/-- A morphism of the homotopy category of a posetal simplicial set is an inequality. -/
theorem le_of_hom {a b : ((truncation 2).obj K).HomotopyCategory} (φ : a ⟶ b) :
    hK.le a.as.as b.as.as := by
  let W : MorphismProperty ((truncation 2).obj K).HomotopyCategory := fun a b _ =>
    hK.le a.as.as b.as.as
  have : W.ContainsIdentities := ⟨fun a => hK.le_refl _⟩
  have : W.IsStableUnderComposition := ⟨fun _ _ h h' => hK.le_trans _ _ _ h h'⟩
  have : W.IsMultiplicative := {}
  have hW := HomotopyCategory.morphismProperty_eq_top (W := W) (fun e => hK.le_of_edge e)
  change W φ
  rw [hW]; trivial

end Posetal

section Heyting

variable (P : Type u) [HeytingAlgebra P]

/-- The vertex `p` of `N(P)`. -/
def vert (p : P) : (nerve P) _⦋0⦌ := ComposableArrows.mk₀ p

/-- The action `N(P) × N(P) ⟶ N(P)`, `(a, b) ↦ a ⊓ b`. -/
def infAct : (nerve P ⊗ nerve P : SSet.{u}) ⟶ nerve P :=
  (nervePosetal P).lift (K := nerve P ⊗ nerve P) (fun p => vert P (p.1.obj 0 ⊓ p.2.obj 0))
    (fun e => inf_le_inf ((nervePosetal P).edge_le e.1) ((nervePosetal P).edge_le e.2))

theorem actRight_infAct_obj (m₀ a : (nerve P) _⦋0⦌) :
    ((actRight (infAct P) m₀).app _ a).obj 0 = a.obj 0 ⊓ m₀.obj 0 := by
  rw [actRight_app]
  exact congrArg (fun x : ComposableArrows P 0 => x.obj 0)
    ((nervePosetal P).lift_app (K := nerve P ⊗ nerve P) _ _ (a, m₀))

/-- `homOfVertex F` at a vertex is the component of `F` there. -/
theorem homOfVertex_app_eq {C D : SSet.{u}} (F : ((ihom C).obj D) _⦋0⦌) (k : C _⦋0⦌) :
    (homOfVertex F).app _ k = happ F _ (𝟙 _) k := by
  simp only [homOfVertex, uncurry_eq]
  simp
  change ((ihom.ev C).app D).app _ (k, (const F).app _ k) = _
  rw [const_app, Subsingleton.elim (SimplexCategory.const _ _ _) (𝟙 _)]
  simp only [op_id, Functor.map_id_apply]
  rfl

/-- The evaluation `⊥ ⊓ m₀ ≤ m₁`. -/
def botEv (m₀ m₁ : (nerve P) _⦋0⦌) : Edge ((actRight (infAct P) m₀).app _ (vert P ⊥)) m₁ :=
  (nervePosetal P).edgeOf (by
    change ((actRight (infAct P) m₀).app _ _).obj 0 ≤ m₁.obj 0
    rw [actRight_infAct_obj]
    exact inf_le_left.trans (bot_le : (⊥ : P) ≤ _))

/-- `(⊥, ⊥ ⊓ m₀ ≤ m₁)` represents `Maps(- ⊓ m₀, m₁)` on the test object `⊥`. -/
theorem isInnerHomOn_bot (m₀ m₁ : (nerve P) _⦋0⦌) :
    IsInnerHomOn (infAct P) (fun a => a.obj 0 = ⊥) m₀ m₁ (vert P ⊥) (botEv P m₀ m₁) := by
  intro K
  refine ⟨hK_holds _ m₀ _ K, fun E hE => ?_⟩
  let hY := ihomPosetal (nervePosetal P) K
  have sub : ∀ a b : ((truncation 2).obj ((ihom K).obj (nerve P))).HomotopyCategory,
      Subsingleton (a ⟶ b) := hY.hoHom_subsingleton
  refine ⟨fun f g _ => (sub _ _).elim f g, fun g => ?_⟩
  refine ⟨Truncated.HomotopyCategory.homMk (hY.edgeOf (fun k => ?_)), (sub _ _).elim _ _⟩
  have hk := hE k
  rw [homOfVertex_app_eq] at hk
  change (happ E _ (𝟙 _) k).obj 0 ≤ ⊥
  exact hk.le

end Heyting

/-- In `N(Set (Fin 2))` acting on itself by `∩`, `⊥` is not `Hom({0}, {1})`. -/
theorem not_isRelativeInnerHom_bot :
    ¬ IsRelativeInnerHom (infAct (Set (Fin 2))) (vert _ {0}) (vert _ {1}) (vert _ ⊥)
      (botEv _ _ _) := by
  intro H
  obtain ⟨hK, u⟩ := H Δ[0]
  let hY := ihomPosetal (nervePosetal (Set (Fin 2))) Δ[0]
  let E := (curry (snd Δ[0] (nerve (Set (Fin 2))))).app _ (vert _ {1})
  have e : hoObj ((curry (snd Δ[0] (nerve (Set (Fin 2))))).app _
      ((actRight (infAct _) (vert _ {0})).app _ (vert _ {1}))) ⟶
        hoObj ((curry (snd Δ[0] (nerve (Set (Fin 2))))).app _ (vert _ {1})) :=
    Truncated.HomotopyCategory.homMk (hY.edgeOf (fun k => by
      change ((actRight (infAct _) (vert _ {0})).app _ (vert _ {1})).obj 0 ≤
        ({1} : Set (Fin 2))
      rw [actRight_infAct_obj]
      exact inf_le_left))
  obtain ⟨f, -⟩ := (u E fun _ => trivial).2 (eqToHom (hK_holds _ _ _ _) ≫ e)
  have hle := hY.le_of_hom f (stdSimplex.obj₀Equiv.symm 0)
  change ({1} : Set (Fin 2)) ≤ ⊥ at hle
  simpa using hle (Set.mem_singleton 1)

/-- Separating example: in `N(Set (Fin 2))` acting on itself by `∩` (`m₀ = {0}`, `m₁ = {1}`),
`(⊥, ⊥ ∩ {0} ⊆ {1})` is an inner Hom on the test objects `P = (· = ⊥)` but not the relative inner
Hom (which is `{1} ≠ ⊥`): restricting the test class changes the notion.
Catalogue: ht-def-enriched-hom-object. -/
theorem isInnerHomOn_bot_not_isRelativeInnerHom :
    IsInnerHomOn (infAct (Set (Fin 2))) (fun a => a.obj 0 = ⊥) (vert _ {0}) (vert _ {1})
        (vert _ ⊥) (botEv _ _ _) ∧
      ¬ IsRelativeInnerHom (infAct (Set (Fin 2))) (vert _ {0}) (vert _ {1}) (vert _ ⊥)
        (botEv _ _ _) :=
  ⟨isInnerHomOn_bot _ _ _, not_isRelativeInnerHom_bot⟩

end PosetalModel

section Monoidal

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- Convention (GR 4.1.1): a unit `1 → b ⊗ a` and co-unit `a ⊗ b → 1` with the zigzags exhibit
`b = a^{∨,R}`, so `a` is right-dualizable.
Catalogue: ht-def-dualizable-object-2. -/
theorem isRightDualizable_of_exactPairing (a b : C) [ExactPairing b a] : IsRightDualizable a :=
  ⟨⟨b⟩⟩

/-- Convention (GR 4.1.1): a unit `1 → a ⊗ b` and co-unit `b ⊗ a → 1` with the zigzags exhibit
`b = a^{∨,L}`, so `a` is left-dualizable.
Catalogue: ht-def-dualizable-object-2. -/
theorem isLeftDualizable_of_exactPairing (a b : C) [ExactPairing a b] : IsLeftDualizable a :=
  ⟨⟨b⟩⟩

/-- The unit `1` is both right- and left-dualizable.
Catalogue: ht-def-dualizable-object-2. -/
theorem unit_dualizable : IsRightDualizable (𝟙_ C) ∧ IsLeftDualizable (𝟙_ C) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩⟩

/-- Agreement: `IsLeftDualizable` is `MonoidalCategory.dualizableObjects` (…Presentable.Basic).
Catalogue: ht-def-dualizable-object-2. -/
theorem isLeftDualizable_iff_dualizableObjects (a : C) :
    IsLeftDualizable a ↔ MonoidalCategory.dualizableObjects C a :=
  Iff.rfl

end Monoidal

/-- Every finite-dimensional vector space is (left-)dualizable.
Catalogue: ht-def-dualizable-object-2. -/
theorem isLeftDualizable_fgModuleCat (K : Type u) [Field K] (V : FGModuleCat.{u} K) :
    IsLeftDualizable V :=
  ⟨inferInstance⟩

/-- Agreement: a vertex lies in `A^{right-dualizable}` iff it is right-dualizable in `hA`.
Catalogue: ht-def-subcategory-of-dualizable-objects-dual-of-a-morphism. -/
theorem mem_rightDualizableObjects (X : SSet.{u}) [MonoidalCategory (hoFunctor.obj X)]
    (x : X _⦋0⦌) : x ∈ (rightDualizableObjects X).obj (op ⦋0⦌) ↔ IsRightDualizable (hoObj x) := by
  refine ⟨fun H => ?_, fun H f => ?_⟩
  · have := H (𝟙 _)
    rw [op_id, X.map_id] at this
    exact this
  · rw [Subsingleton.elim f (𝟙 _), op_id, X.map_id]
    exact H

/-- Agreement: a vertex lies in `A^{left-dualizable}` iff it is left-dualizable in `hA`.
Catalogue: ht-def-subcategory-of-dualizable-objects-dual-of-a-morphism. -/
theorem mem_leftDualizableObjects (X : SSet.{u}) [MonoidalCategory (hoFunctor.obj X)]
    (x : X _⦋0⦌) : x ∈ (leftDualizableObjects X).obj (op ⦋0⦌) ↔ IsLeftDualizable (hoObj x) := by
  refine ⟨fun H => ?_, fun H f => ?_⟩
  · have := H (𝟙 _)
    rw [op_id, X.map_id] at this
    exact this
  · rw [Subsingleton.elim f (𝟙 _), op_id, X.map_id]
    exact H

/-- Agreement: `A^{left-dualizable}` is `SSet.dualizableObjects` (…Presentable.Basic).
Catalogue: ht-def-subcategory-of-dualizable-objects-dual-of-a-morphism. -/
theorem leftDualizableObjects_eq_dualizableObjects (X : SSet.{u})
    [MonoidalCategory (hoFunctor.obj X)] : leftDualizableObjects X = SSet.dualizableObjects X :=
  rfl

/-- Fullness: an edge lies in `A^{right-dualizable}` iff both its endpoints are right-dualizable.
Catalogue: ht-def-subcategory-of-dualizable-objects-dual-of-a-morphism. -/
theorem mem_rightDualizableObjects_edge (X : SSet.{u}) [MonoidalCategory (hoFunctor.obj X)]
    (σ : X _⦋1⦌) : σ ∈ (rightDualizableObjects X).obj (op ⦋1⦌) ↔
      IsRightDualizable (hoObj (X.map (SimplexCategory.δ 1).op σ)) ∧
        IsRightDualizable (hoObj (X.map (SimplexCategory.δ 0).op σ)) := by
  refine ⟨fun H => ⟨H (SimplexCategory.δ 1), H (SimplexCategory.δ 0)⟩, fun ⟨h₁, h₀⟩ f => ?_⟩
  have hf := SimplexCategory.eq_const_of_zero f
  generalize f.toOrderHom 0 = i at hf
  subst hf
  fin_cases i
  · change IsRightDualizable (hoObj (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op σ))
    rwa [← PosetalModel.δ_one_eq_const]
  · change IsRightDualizable (hoObj (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op σ))
    rwa [← PosetalModel.δ_zero_eq_const]

/-- Unit: a vertex isomorphic in `hA` to the unit lies in both subcategories.
Catalogue: ht-def-subcategory-of-dualizable-objects-dual-of-a-morphism. -/
theorem unit_mem_dualizableObjects (X : SSet.{u}) [MonoidalCategory (hoFunctor.obj X)]
    (x : X _⦋0⦌) (e : hoObj x ≅ 𝟙_ (hoFunctor.obj X)) :
    x ∈ (rightDualizableObjects X).obj (op ⦋0⦌) ∧ x ∈ (leftDualizableObjects X).obj (op ⦋0⦌) := by
  rw [mem_rightDualizableObjects, mem_leftDualizableObjects]
  exact ⟨⟨@HasLeftDual.mk _ _ _ _ (𝟙_ _) (exactPairingCongrRight e)⟩,
    ⟨@HasRightDual.mk _ _ _ _ (𝟙_ _) (exactPairingCongrLeft e)⟩⟩

section Duality

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- Convention (GR 6.3.1): a duality datum `(ε : c ⊗ d → 1, µ : 1 → d ⊗ c)` is Mathlib's
`ExactPairing d c` (`ε = ε_ d c`, `µ = η_ d c`), with GR's two zigzag identities.
Catalogue: ht-def-duality-dualizable-object-in-a-symmetric-monoidal-category. -/
theorem exactPairing_zigzags (c d : C) [ExactPairing d c] :
    c ◁ η_ d c ≫ (α_ c d c).inv ≫ ε_ d c ▷ c = (ρ_ c).hom ≫ (λ_ c).inv ∧
      η_ d c ▷ d ≫ (α_ d c d).hom ≫ d ◁ ε_ d c = (λ_ d).hom ≫ (ρ_ d).inv :=
  ⟨ExactPairing.coevaluation_evaluation', ExactPairing.evaluation_coevaluation'⟩

/-- The unit is self-dual with `ε = µ⁻¹ = λ : 1 ⊗ 1 ≅ 1` (GR: `Sptr` is self-dual via the
canonical unit isomorphism).
Catalogue: ht-def-duality-dualizable-object-in-a-symmetric-monoidal-category. -/
theorem unit_selfDual : ∃ P : ExactPairing (𝟙_ C) (𝟙_ C),
    P.evaluation' = (λ_ (𝟙_ C)).hom ∧ P.coevaluation' = (λ_ (𝟙_ C)).inv :=
  ⟨⟨(λ_ (𝟙_ C)).inv, (λ_ (𝟙_ C)).hom, by monoidal, by monoidal⟩, rfl, rfl⟩

/-- Agreement: GR's `F^∨`, the composite `d^∨ → c^∨ ⊗ c ⊗ d^∨ → c^∨ ⊗ d ⊗ d^∨ → c^∨` of `µ_c`,
`id ⊗ F ⊗ id` and `ε_d`, is Mathlib's left adjoint mate `ᘁF`.
Catalogue: ht-con-dual-transpose-of-a-morphism-between-dualizable-objects. -/
theorem leftAdjointMate_eq_dual {c d : C} [HasLeftDual c] [HasLeftDual d] (F : c ⟶ d) :
    (ᘁF) = (λ_ (ᘁd)).inv ≫ η_ (ᘁc) c ▷ (ᘁd) ≫ ((ᘁc) ◁ F) ▷ (ᘁd) ≫ (α_ (ᘁc) d (ᘁd)).hom ≫
      (ᘁc) ◁ ε_ (ᘁd) d ≫ (ρ_ (ᘁc)).hom :=
  rfl

/-- Functoriality: `F ↦ F^∨` is contravariant, `(G ∘ F)^∨ = F^∨ ∘ G^∨`.
Catalogue: ht-con-dual-transpose-of-a-morphism-between-dualizable-objects. -/
theorem leftAdjointMate_comp' {c d e : C} [HasLeftDual c] [HasLeftDual d] [HasLeftDual e]
    (F : c ⟶ d) (G : d ⟶ e) : (ᘁ(F ≫ G)) = (ᘁG) ≫ (ᘁF) :=
  comp_leftAdjointMate

/-- Functoriality: the dual of an identity is the identity.
Catalogue: ht-con-dual-transpose-of-a-morphism-between-dualizable-objects. -/
theorem leftAdjointMate_id' (c : C) [HasLeftDual c] : (ᘁ(𝟙 c)) = 𝟙 (ᘁc) :=
  leftAdjointMate_id

end Duality

/-- The finite-dimensional `ℚ`-vector space `ℚ²`. -/
abbrev rationalPlane : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ (Fin 2 → ℚ)

/-- The duality datum between `(ℚ²)^∨` and `ℚ²` in the symmetric monoidal category
`FGModuleCat ℚ` of finite-dimensional `ℚ`-modules, i.e. Mathlib's `ExactPairing ℚ² (ℚ²)^∨`:
`ε : (ℚ²)^∨ ⊗ ℚ² → ℚ` is the evaluation pairing `f ⊗ v ↦ f v` and `µ : ℚ → ℚ² ⊗ (ℚ²)^∨` sends `1`
to `∑ᵢ eᵢ ⊗ eᵢ^∨` (GR I, Ch. 1 §6.3.1: a finite-dimensional vector space is dualizable). -/
@[instance_reducible]
def rationalPlaneDualityDatum :
    ExactPairing rationalPlane (FGModuleCat.FGModuleCatDual ℚ rationalPlane) :=
  inferInstance

/-- The evaluation of `rationalPlaneDualityDatum` is the pairing `f ⊗ v ↦ f v`.
Catalogue: ht-def-duality-dualizable-object-in-a-symmetric-monoidal-category. -/
theorem rationalPlaneDualityDatum_ev_apply (f : Module.Dual ℚ (Fin 2 → ℚ)) (v : Fin 2 → ℚ) :
    rationalPlaneDualityDatum.evaluation'.hom (f ⊗ₜ v) = f v :=
  FGModuleCat.FGModuleCatEvaluation_apply ℚ rationalPlane f v

/-- The trivial monoid `1` acts on `a` by `λ`; the induced right action on `a^{∨,L} = aᘁ` is the
right unitor `aᘁ ⊗ 1 ≅ aᘁ`.
Catalogue: ht-con-right-a-module-structure-on-the-left-dual-of-an-a-module. -/
theorem dualRightAct_unit {C : Type*} [Category C] [MonoidalCategory C] (a : C)
    [HasRightDual a] : dualRightAct a (𝟙_ C) = (ρ_ (HasRightDual.rightDual a)).hom := by
  change (ρ_ _).inv ≫ _ ◁ η_ a (HasRightDual.rightDual a) ≫ (α_ _ _ _).inv ≫
    ((α_ (HasRightDual.rightDual a) (𝟙_ C) a).hom ≫ (HasRightDual.rightDual a) ◁ (λ_ a).hom ≫
      ε_ a (HasRightDual.rightDual a)) ▷ (HasRightDual.rightDual a) ≫
        (λ_ (HasRightDual.rightDual a)).hom = _
  calc _ = 𝟙 _ ⊗≫ ((HasRightDual.rightDual a) ◁ η_ a (HasRightDual.rightDual a) ⊗≫
          ε_ a (HasRightDual.rightDual a) ▷ (HasRightDual.rightDual a)) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- Unit law: `aᘁ ≅ aᘁ ⊗ 1 → aᘁ ⊗ A → aᘁ` is the identity, for any monoid `A` and module `a`.
Catalogue: ht-con-right-a-module-structure-on-the-left-dual-of-an-a-module. -/
theorem dualRightAct_one {C : Type*} [Category C] [MonoidalCategory C] (a : C) [HasRightDual a]
    (A : C) [MonObj A] [ModObj A a] :
    (ρ_ (HasRightDual.rightDual a)).inv ≫ (HasRightDual.rightDual a) ◁ MonObj.one ≫
      dualRightAct a A = 𝟙 (HasRightDual.rightDual a) := by
  let d := HasRightDual.rightDual a
  let s : A ⊗ a ⟶ a := ModObj.smul (M := A) (X := a)
  have h1 : MonObj.one ▷ a ≫ s = (λ_ a).hom := ModObj.one_smul_self A a
  calc _ = 𝟙 _ ⊗≫ ((d ◁ MonObj.one) ▷ 𝟙_ C ≫ (d ⊗ A) ◁ η_ a d) ⊗≫ (d ◁ s) ▷ d ⊗≫
          ε_ a d ▷ d ⊗≫ 𝟙 _ := by
        simp only [dualRightAct]; monoidal
    _ = 𝟙 _ ⊗≫ d ◁ η_ a d ⊗≫ (d ◁ (MonObj.one ▷ a ≫ s)) ▷ d ⊗≫ ε_ a d ▷ d ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (d ◁ η_ a d ⊗≫ ε_ a d ▷ d) ⊗≫ 𝟙 _ := by rw [h1]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
section InnerHomAct

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- Characterisation: the action `Hom_A(a, a') ⊗ A → Hom_A(a, a')` is the map whose composite with
`ev` is `Hom_A(a, a') ⊗ A ⊗ a → Hom_A(a, a') ⊗ a → a'` (action, then evaluation).
Catalogue: ht-con-right-a-module-structure-on-the-left-dual-of-an-a-module. -/
theorem innerHomRightAct_spec {a a' F : C} (A : C) [MonObj A] [ModObj A a] (ev : F ⊗ a ⟶ a')
    (hev : ∀ Z : C, Function.Bijective fun g : Z ⟶ F => g ▷ a ≫ ev) :
    innerHomRightAct A ev hev ▷ a ≫ ev =
      (α_ F A a).hom ≫ F ◁ (ModObj.smul (M := A) (X := a) : A ⊗ a ⟶ a) ≫ ev :=
  (Equiv.ofBijective _ (hev (F ⊗ A))).apply_symm_apply _

/-- Unit law: `F ≅ F ⊗ 1 → F ⊗ A → F` is the identity on an inner Hom object `F = Hom_A(a, a')`.
Catalogue: ht-con-right-a-module-structure-on-the-left-dual-of-an-a-module. -/
theorem innerHomRightAct_one {a a' F : C} (A : C) [MonObj A] [ModObj A a] (ev : F ⊗ a ⟶ a')
    (hev : ∀ Z : C, Function.Bijective fun g : Z ⟶ F => g ▷ a ≫ ev) :
    (ρ_ F).inv ≫ F ◁ MonObj.one ≫ innerHomRightAct A ev hev = 𝟙 F := by
  apply (hev F).1
  let s : A ⊗ a ⟶ a := ModObj.smul (M := A) (X := a)
  have h1 : MonObj.one ▷ a ≫ s = (λ_ a).hom := ModObj.one_smul_self A a
  change ((ρ_ F).inv ≫ F ◁ MonObj.one ≫ innerHomRightAct A ev hev) ▷ a ≫ ev = 𝟙 F ▷ a ≫ ev
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    innerHomRightAct_spec]
  calc _ = (𝟙 _ ⊗≫ F ◁ (MonObj.one ▷ a ≫ s) ⊗≫ 𝟙 _) ≫ ev := by monoidal
    _ = 𝟙 F ▷ a ≫ ev := by rw [h1]; monoidal

/-- Composing with `ε : aᘁ ⊗ a → 1` is Mathlib's `tensorRightHomEquiv` inverse. -/
theorem rightDual_ev_eq (a : C) [HasRightDual a] {Z : C} (x : Z ⟶ aᘁ) :
    x ▷ a ≫ ε_ a aᘁ = (tensorRightHomEquiv Z a aᘁ (𝟙_ C)).symm (x ≫ (λ_ aᘁ).inv) := by
  simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
  monoidal

/-- `(aᘁ, ε)` is the inner Hom `Hom_A(a, 1)` (GR: `Hom_A(a, 1) ≃ a^{∨,L}`). -/
theorem rightDual_ev_bijective (a : C) [HasRightDual a] (Z : C) :
    Function.Bijective fun g : Z ⟶ aᘁ => g ▷ a ≫ ε_ a aᘁ := by
  have : (fun g : Z ⟶ aᘁ => g ▷ a ≫ ε_ a aᘁ) =
      ⇑(((Iso.refl Z).homCongr (λ_ aᘁ).symm).trans (tensorRightHomEquiv Z a aᘁ (𝟙_ C)).symm) := by
    funext g
    rw [rightDual_ev_eq]
    simp [Iso.homCongr_apply]
  rw [this]
  exact Equiv.bijective _

/-- Agreement (GR 4.1.7): at `a' = 1`, under `Hom_A(a, 1) ≃ a^{∨,L} = aᘁ`, the action on the inner
Hom object is the right action `dualRightAct` on the left dual.
Catalogue: ht-con-right-a-module-structure-on-the-left-dual-of-an-a-module. -/
theorem innerHomRightAct_rightDual (a : C) [HasRightDual a] (A : C) [MonObj A] [ModObj A a] :
    innerHomRightAct A (ε_ a aᘁ) (rightDual_ev_bijective a) = dualRightAct a A := by
  apply (rightDual_ev_bijective a _).1
  change innerHomRightAct A _ _ ▷ a ≫ ε_ a aᘁ = dualRightAct a A ▷ a ≫ ε_ a aᘁ
  rw [innerHomRightAct_spec, rightDual_ev_eq]
  have : dualRightAct a A ≫ (λ_ aᘁ).inv = tensorRightHomEquiv _ a aᘁ (𝟙_ C)
      ((α_ aᘁ A a).hom ≫ aᘁ ◁ (ModObj.smul (M := A) (X := a) : A ⊗ a ⟶ a) ≫ ε_ a aᘁ) := by
    simp [dualRightAct, tensorRightHomEquiv]
  rw [this, Equiv.symm_apply_apply]

end InnerHomAct

end SSet.DualitySanity
