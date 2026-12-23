/-
Functors from a relative nerve to the relative nerve of a diagram of preorders.
-/
import Canon.Lemmas.ComplementaryLemmas.RelativeNerveCells
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveCoCartesian
import Canon.Lemmas.InfinityCat.ProductWithOrder.Edges
import Mathlib.Order.Category.Preord

/-!
# Functors to the relative nerve of a diagram of preorders

Let `F` be a diagram of simplicial sets and `Q` a diagram of preorders on a category `I`. A functor
over `I` from the relative nerve of `F` to that of the nerves of `Q` amounts to monotone functions
from the vertices of the values of `F` to the values of `Q` that respect the transports up to an
inequality.

## Main definitions

* `ComplementaryLemmas.LaxToPreord`: such functions.
* `ComplementaryLemmas.LaxToPreord.toHom`: the functor of relative nerves that they give.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open Export (relativeNerve RelativeNerveSimplex)
open InfinityCat.Monadicity

namespace ComplementaryLemmas

noncomputable section

variable {I : Type u} [SmallCategory I]

/-- The diagram of the nerves of the values of a diagram of preorders. -/
abbrev preordNerve (Q : I ⥤ Preord.{u}) : I ⥤ SSet.{u} := Q ⋙ preordToCat ⋙ nerveFunctor

/-- Monotone functions from the vertices of the values of `F` to the values of `Q` that respect the
transports up to an inequality. -/
@[ext]
structure LaxToPreord (F : I ⥤ SSet.{u}) (Q : I ⥤ Preord.{u}) where
  /-- The functions. -/
  val (i : I) (x : (F.obj i) _⦋0⦌) : Q.obj i
  mono (i : I) (e : (F.obj i) _⦋1⦌) : val i ((F.obj i).δ 1 e) ≤ val i ((F.obj i).δ 0 e)
  lax {i j : I} (f : i ⟶ j) (x : (F.obj i) _⦋0⦌) :
    Q.map f (val i x) ≤ val j ((F.map f).app _ x)

namespace LaxToPreord

variable {F : I ⥤ SSet.{u}} {Q : I ⥤ Preord.{u}} (L : LaxToPreord F Q) {K : SSet.{u}}
  {b : K ⟶ nerve I} (φ : Family b F)

/-- Transport along an isomorphism commutes with the functions. -/
theorem map_val_of_isIso {i j : I} (f : i ⟶ j) [IsIso f] (x : (F.obj i) _⦋0⦌) :
    L.val j ((F.map f).app _ x) ≤ Q.map f (L.val i x) := by
  have h := L.lax (inv f) ((F.map f).app _ x)
  rw [map_map_apply, IsIso.hom_inv_id, F.map_id] at h
  have h' := (Q.map f).hom.monotone h
  have e : ∀ y : Q.obj j, Q.map f (Q.map (inv f) y) = y := fun y => by
    rw [← ConcreteCategory.comp_apply, ← Q.map_comp, IsIso.inv_hom_id, Q.map_id]
    rfl
  exact (e _).symm.trans_le h'

/-- The value at a vertex of a simplex, transported to the last object of the simplex. -/
def at' {k : SimplexCategory} (a : K.obj (op k)) (i : Fin (k.len + 1)) : Q.obj (lastObj b a) :=
  Q.map (lastTransition b (SimplexCategory.const ⦋0⦌ k i) a)
    (L.val _ (φ.val ⦋0⦌ (K.map (SimplexCategory.const ⦋0⦌ k i).op a)))

/-- The values at equal vertices. -/
theorem val_congr {x x' : K.obj (op ⦋0⦌)} (h : x = x') :
    Q.map (eqToHom (congrArg (lastObj b) h)) (L.val _ (φ.val ⦋0⦌ x)) = L.val _ (φ.val ⦋0⦌ x') := by
  subst h
  rw [eqToHom_refl, Q.map_id]
  rfl

/-- The values at the vertices of a face. -/
theorem map_at' {k l : SimplexCategory} (ψ : l ⟶ k) (a : K.obj (op k)) (i : Fin (l.len + 1)) :
    Q.map (lastTransition b ψ a) (L.at' φ (K.map ψ.op a) i) = L.at' φ a (ψ.toOrderHom i) := by
  unfold at'
  rw [← ConcreteCategory.comp_apply, ← Q.map_comp, lastTransition_lastTransition, Q.map_comp,
    ConcreteCategory.comp_apply]
  refine congrArg (Q.map (lastTransition b (SimplexCategory.const ⦋0⦌ l i ≫ ψ) a)) ?_
  exact L.val_congr φ (by rw [op_comp, Functor.map_comp_apply])

/-- The value at the first vertex of an edge is at most that at the second one. -/
theorem at'_zero_le_at'_one (a : K.obj (op ⦋1⦌)) : L.at' φ a 0 ≤ L.at' φ a 1 := by
  have h₀ := φ.compat (SimplexCategory.δ 1 : ⦋0⦌ ⟶ ⦋1⦌) a
  have h₁ := φ.compat (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌) a
  have e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by
    ext i; fin_cases i; rfl
  have e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 := by
    ext i; fin_cases i; rfl
  have : IsIso (lastTransition b (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) a) := by
    have : IsIso ((chainAt b a).map (homOfLE (Fin.le_last
        ((SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).toOrderHom (Fin.last 0))))) :=
      (chainAt b a).map_id 1 ▸ (inferInstance : IsIso (𝟙 ((chainAt b a).obj 1)))
    unfold lastTransition
    infer_instance
  refine (L.lax _ _).trans ((?_ : _ ≤ _).trans (L.map_val_of_isIso _ _))
  rw [φ.compat, φ.compat, e₀, e₁]
  exact L.mono _ _

/-- The values at the vertices of a simplex grow. -/
theorem monotone_at' {k : SimplexCategory} (a : K.obj (op k)) : Monotone (L.at' φ a) := by
  intro i j h
  have e := L.at'_zero_le_at'_one φ (K.map (SimplexCategory.mkOfLe i j h).op a)
  have e' := (Q.map (lastTransition b (SimplexCategory.mkOfLe i j h) a)).hom.monotone e
  exact (L.map_at' φ (SimplexCategory.mkOfLe i j h) a 0).symm.trans_le
    (e'.trans_eq (L.map_at' φ (SimplexCategory.mkOfLe i j h) a 1))

/-- The family in the nerves of `Q` that a family in `F` gives. -/
def family : Family b (preordNerve Q) where
  val _ a := (L.monotone_at' φ a).functor
  compat ψ a := nerve.ext_of_isThin (C := Q.obj (lastObj b a)) (funext fun i => L.map_at' φ ψ a i)

/-- The functor of relative nerves that monotone functions give. -/
def toHom : relativeNerve F ⟶ relativeNerve (preordNerve Q) :=
  (L.family (Family.ofHom (𝟙 (relativeNerve F)) (Category.id_comp _))).toHom

/-- It is a functor over the index category. -/
theorem toHom_proj : L.toHom ≫ Export.relativeNerve.proj _ = Export.relativeNerve.proj F :=
  rfl

/-- The values of a map followed by the functor that monotone functions give. -/
theorem ofHom_comp_toHom (σ : K ⟶ relativeNerve F) (h : σ ≫ Export.relativeNerve.proj F = b)
    (k : SimplexCategory) (a : K.obj (op k)) :
    (Family.ofHom (σ ≫ L.toHom) ((Category.assoc _ _ _).trans h)).val k a =
      (L.family (Family.ofHom σ h)).val k a := by
  subst h
  refine (Family.ofHom_comp L.toHom L.toHom_proj σ k a).trans ?_
  refine (congrArg (fun ψ => Family.val ψ k (σ.app (op k) a)) (Family.ofHom_toHom _)).trans ?_
  refine nerve.ext_of_isThin (C := Q.obj (lastObj _ (σ.app (op k) a))) (funext fun i => ?_)
  have e : σ.app (op ⦋0⦌) (K.map (SimplexCategory.const ⦋0⦌ k i).op a) =
    (relativeNerve F).map (SimplexCategory.const ⦋0⦌ k i).op (σ.app (op k) a) :=
    NatTrans.naturality_apply σ (SimplexCategory.const ⦋0⦌ k i).op a
  refine (congrArg (Q.map (lastTransition _ (SimplexCategory.const ⦋0⦌ k i) (σ.app (op k) a)))
    (L.val_congr (Family.ofHom (𝟙 (relativeNerve F)) (Category.id_comp _)) e).symm).trans ?_
  rw [← ConcreteCategory.comp_apply, ← Q.map_comp]
  exact congrArg (fun f => Q.map f (L.val _ _)) (eqToHom_trans_assoc _ _ _)

/-- The cells of the functor that monotone functions give: the value at a vertex is pushed forward
partly before and partly after the functions are applied. -/
theorem chainCell_toHom {k : ℕ} (c : ComposableArrows I k) (x : (F.obj (c.obj 0)) _⦋0⦌)
    (i : Fin (k + 1)) :
    (show ComposableArrows (Q.obj (c.obj (Fin.last k))) k from
      SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[k]) ≫ chainCell L.toHom_proj c)).obj i =
        Q.map (c.map (homOfLE (Fin.le_last i)))
          (L.val (c.obj i) ((F.map (c.map (homOfLE (Fin.zero_le i)))).app _ x)) := by
  let a : (F.obj (c.obj 0) ⊗ Δ[k]).obj (op ⦋k⦌) :=
    (lift (SSet.const x) (𝟙 Δ[k])).app _ (topSimplex ⦋k⦌)
  have e₁ : SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[k]) ≫ chainCell L.toHom_proj c) =
      (L.family (Family.ofHom (chainPush F c) rfl)).val ⦋k⦌ a := by
    refine (pushLast_app (SSet.yonedaEquiv.symm c) (snd _ _) (chainPush F c ≫ L.toHom) _ ⦋k⦌
      a).trans ?_
    rw [L.ofHom_comp_toHom (b := snd _ _ ≫ SSet.yonedaEquiv.symm c) (chainPush F c) rfl]
    refine (congrArg (fun f => ((preordNerve Q).map f).app (op ⦋k⦌) _)
      (toLast_topSimplex (SSet.yonedaEquiv.symm c))).trans ?_
    rw [(preordNerve Q).map_id]
    rfl
  have e₂ : (F.obj (c.obj 0)).map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op a.1 = x := by
    refine (Functor.map_comp_apply (F.obj (c.obj 0)) _ _ x).symm.trans ?_
    refine (congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ => (F.obj (c.obj 0)).map f.op x)
      (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _))).trans ?_
    exact (F.obj (c.obj 0)).map_id_apply (op ⦋0⦌) x
  rw [e₁]
  refine (congrArg (fun ψ => L.at' ψ a i) (chainFamily F c).ofHom_toHom).trans ?_
  refine (congrArg (fun f => Q.map f (L.val _ _)) (Category.id_comp _)).trans ?_
  exact congrArg (fun y => Q.map (c.map (homOfLE (Fin.le_last i))) (L.val (c.obj i)
    ((F.map (c.map (homOfLE (Fin.zero_le i)))).app _ y))) e₂

/-- The values at the ends of an invertible edge are equivalent. -/
theorem val_le_of_isInvertibleEdge (i : I) (e : (F.obj i) _⦋1⦌)
    (h : (F.obj i).IsInvertibleEdge e) :
    L.val i ((F.obj i).δ 0 e) ≤ L.val i ((F.obj i).δ 1 e) := by
  obtain ⟨I⟩ := h
  exact (congrArg (L.val i) I.inv.src_eq).symm.trans_le
    ((L.mono i I.inv.edge).trans_eq (congrArg (L.val i) I.inv.tgt_eq))

/-- The functor that monotone functions give sends a coCartesian edge over `f` to a coCartesian edge
if the functions commute with the transport along `f`. -/
theorem isCoCartesianEdge_toHom (hF : ∀ i, SSet.Quasicategory (F.obj i))
    (e : (relativeNerve F) _⦋1⦌)
    (he : InfinityCat.IsCoCartesianEdge (Export.relativeNerve.proj F) e)
    (h : ∀ x, L.val _ ((F.map ((Export.relativeNerve.proj F).app _ e).hom).app _ x) ≤
      Q.map ((Export.relativeNerve.proj F).app _ e).hom (L.val _ x)) :
    InfinityCat.IsCoCartesianEdge (Export.relativeNerve.proj _) (L.toHom.app _ e) := by
  let φ := Family.ofHom (𝟙 (relativeNerve F)) (Category.id_comp _)
  have e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by
    ext i; fin_cases i; rfl
  have e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 := by
    ext i; fin_cases i; rfl
  have key : L.at' φ (k := ⦋1⦌) e 1 ≤ L.at' φ (k := ⦋1⦌) e 0 := by
    refine (L.lax _ _).trans ((?_ : _ ≤ _).trans ((h _).trans_eq
      (congrArg (fun f => Q.map f (L.val _ _)) (Category.id_comp _)).symm))
    have h₀ : (F.map ((Export.relativeNerve.proj F).app _ e).hom).app _
        (φ.val ⦋0⦌ ((relativeNerve F).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e)) =
          (F.obj _).δ 1 (φ.val ⦋1⦌ e) := by
      refine (congrArg (fun f => (F.map f).app _ _) (Category.id_comp _).symm).trans ?_
      exact (φ.compat (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) e).trans
        (congrArg (fun f => (F.obj _).map f.op (φ.val ⦋1⦌ e)) e₀)
    have h₁ : (F.map (lastTransition _ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) e)).app _
        (φ.val ⦋0⦌ ((relativeNerve F).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e)) =
          (F.obj _).δ 0 (φ.val ⦋1⦌ e) := by
      exact (φ.compat (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) e).trans
        (congrArg (fun f => (F.obj _).map f.op (φ.val ⦋1⦌ e)) e₁)
    refine (congrArg (L.val _) h₁).trans_le (le_trans ?_ (congrArg (L.val _) h₀).symm.le)
    exact L.val_le_of_isInvertibleEdge _ _ (isInvertibleEdge_lastValue hF he rfl)
  have v : (Family.ofHom L.toHom L.toHom_proj).val ⦋1⦌ e =
      (L.monotone_at' φ (k := ⦋1⦌) e).functor :=
    congrArg (fun ψ => Family.val ψ ⦋1⦌ e) (Family.ofHom_toHom _)
  have key' : (nerve (Q.obj _)).IsInvertibleEdge
      ((Family.ofHom L.toHom L.toHom_proj).val ⦋1⦌ e) := by
    rw [v]
    exact InfinityCat.ProductWithOrder.isInvertibleEdge_of_le (P := Q.obj _) _ key
  exact isCoCartesianEdge_proj (F := preordNerve Q)
    (fun i => inferInstanceAs (SSet.Quasicategory (nerve (Q.obj i)))) _ key'

/-- Monotone functions composed with a natural transformation. -/
@[simps]
def precomp {F' : I ⥤ SSet.{u}} (α : F' ⟶ F) : LaxToPreord F' Q where
  val i x := L.val i ((α.app i).app _ x)
  mono i e :=
    (congrArg (L.val i) (NatTrans.naturality_apply (α.app i) (SimplexCategory.δ 1).op e)).trans_le
      ((L.mono i ((α.app i).app _ e)).trans_eq (congrArg (L.val i)
        (NatTrans.naturality_apply (α.app i) (SimplexCategory.δ 0).op e).symm))
  lax {_ j} f x := (L.lax f _).trans_eq (congrArg (L.val j)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality f) (op ⦋0⦌)) x).symm)

/-- The functor that monotone functions give, after the map of a natural transformation. -/
theorem nerveMapNat_toHom {F' : I ⥤ SSet.{u}} (α : F' ⟶ F) :
    nerveMapNat α ≫ L.toHom = (L.precomp α).toHom := by
  refine hom_ext (b := Export.relativeNerve.proj F') rfl rfl fun k a => ?_
  refine (L.ofHom_comp_toHom (nerveMapNat α) rfl k a).trans ?_
  refine Eq.trans ?_ (congrArg (fun ψ => Family.val ψ k a) (Family.ofHom_toHom _)).symm
  refine nerve.ext_of_isThin (C := Q.obj (lastObj _ a)) (funext fun i => ?_)
  exact congrArg (fun y => Q.map _ (L.val _ y))
    (Family.ofHom_nerveMapNat α (𝟙 (relativeNerve F')) (Category.id_comp _) ⦋0⦌ _)

/-- The map of a natural transformation to the nerves of preorders is given by its values at the
vertices. -/
theorem nerveMapNat_eq_toHom (β : F ⟶ preordNerve Q)
    (h : ∀ i (x : (F.obj i) _⦋0⦌),
      nerveEquiv (C := Q.obj i) ((β.app i).app (op ⦋0⦌) x) = L.val i x) :
    nerveMapNat β = L.toHom := by
  refine hom_ext (b := Export.relativeNerve.proj F) rfl rfl fun k a => ?_
  refine Eq.trans ?_ (congrArg (fun ψ => Family.val ψ k a) (Family.ofHom_toHom _)).symm
  refine nerve.ext_of_isThin (C := Q.obj (lastObj _ a)) (funext fun i => ?_)
  let φ := Family.ofHom (𝟙 (relativeNerve F)) (Category.id_comp _)
  let f := lastTransition (Export.relativeNerve.proj F) (SimplexCategory.const ⦋0⦌ k i) a
  let x := φ.val ⦋0⦌ ((relativeNerve F).map (SimplexCategory.const ⦋0⦌ k i).op a)
  have h₁ : (β.app _).app (op ⦋0⦌) ((F.map f).app _ x) =
      ((preordNerve Q).map f).app (op ⦋0⦌) ((β.app _).app (op ⦋0⦌) x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (β.naturality f) (op ⦋0⦌)) x
  have h₂ : (β.app _).app (op ⦋0⦌) ((F.map f).app _ x) =
      ((preordNerve Q).obj _).map (SimplexCategory.const ⦋0⦌ k i).op
        ((β.app _).app (op k) (φ.val k a)) :=
    (congrArg ((β.app _).app (op ⦋0⦌)) (φ.compat (SimplexCategory.const ⦋0⦌ k i) a)).trans
      (NatTrans.naturality_apply (β.app _) (SimplexCategory.const ⦋0⦌ k i).op (φ.val k a))
  refine (congrArg (fun y : (nerve (Q.obj _)).obj (op k) => y.obj i)
    (Family.ofHom_nerveMapNat β (𝟙 (relativeNerve F)) (Category.id_comp _) k a)).trans ?_
  refine (congrArg (nerveEquiv (C := Q.obj _)) (h₂.symm.trans h₁)).trans ?_
  exact congrArg (Q.map f) (h _ x)

end LaxToPreord

end

end ComplementaryLemmas
