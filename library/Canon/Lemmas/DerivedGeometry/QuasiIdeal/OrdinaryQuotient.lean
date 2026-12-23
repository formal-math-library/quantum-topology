import Canon.Lemmas.DerivedGeometry.QuasiIdeal.Transition
import Canon.AlgebraicTopology.Quasicategory.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The simplicial algebra of an ideal resolves the quotient

The simplicial algebra of the inclusion of an ideal `J` of `B` maps to the constant one at
`B ⧸ J`, and on underlying simplicial sets this is a trivial fibration: an `n`-simplex is a tuple
of `n + 1` elements of one class. Hence it is a model of the ordinary quotient.

## Main results

* `QuasiIdeal.augmentation`: the map to the constant simplicial algebra at `B ⧸ J`.
* `QuasiIdeal.trivialFibrations_augmentation`: it is a trivial fibration of simplicial sets.
-/

universe u

open CategoryTheory Opposite

namespace QuasiIdeal

variable (k : Type u) {B : Type u} [CommRing k] [CommRing B] [Algebra k B] (J : Ideal B)

namespace Simplex

variable {k J} {n : ℕ}

/-- All objects of a simplex of an ideal have the class of the first one. -/
theorem mk_obj_eq (p : Simplex (isQuasiIdeal_subtype J) n) (a b : Fin (n + 1)) :
    Ideal.Quotient.mk J (p.obj a) = Ideal.Quotient.mk J (p.obj b) := by
  rw [Ideal.Quotient.eq, ← p.d_arrow b a]
  exact (p.arrow b a).2

/-- A simplex of an ideal is determined by its objects. -/
theorem ext_obj {p q : Simplex (isQuasiIdeal_subtype J) n} (h : p.obj = q.obj) : p = q :=
  Simplex.ext h <| funext₂ fun a b => J.injective_subtype <| by rw [p.d_arrow, q.d_arrow, h]

/-- The simplex of an ideal with given objects of one class. -/
def ofObj (b : Fin (n + 1) → B) (h : ∀ i j, b j - b i ∈ J) :
    Simplex (isQuasiIdeal_subtype J) n :=
  ⟨b, fun i j => ⟨b j - b i, h i j⟩, fun _ _ => rfl,
    fun _ _ _ => Subtype.ext (by simp only [AddMemClass.coe_add]; ring)⟩

variable (k J n) in
/-- The class of a simplex of an ideal. -/
def classHom : Simplex (isQuasiIdeal_subtype J) n →ₐ[k] B ⧸ J where
  toFun p := Ideal.Quotient.mk J (p.obj 0)
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

end Simplex

/-- The map from the simplicial algebra of an ideal to the constant one at the quotient. -/
def augmentation :
    nerve k (isQuasiIdeal_subtype J) ⟶ (Functor.const _).obj (CommAlgCat.of k (B ⧸ J)) where
  app x := CommAlgCat.ofHom (Simplex.classHom k J x.unop.len)
  naturality _ _ _ := by
    ext p
    exact Simplex.mk_obj_eq p _ _

/-- The augmentation of the simplicial algebra of an ideal to the quotient is a trivial fibration
of simplicial sets. -/
theorem trivialFibrations_augmentation :
    SSet.trivialFibrations.{u}
      (Functor.whiskerRight (augmentation k J) (forget (CommAlgCat.{u} k))) := by
  classical
  intro A C i hi
  refine ⟨fun {top bot} sq => ?_⟩
  have : Mono i := hi
  let v : ∀ x : SimplexCategoryᵒᵖ, Fin (x.unop.len + 1) → (x ⟶ op (SimplexCategory.mk 0)) :=
    fun x a => (SimplexCategory.const (SimplexCategory.mk 0) x.unop a).op
  have hv : ∀ {x y : SimplexCategoryᵒᵖ} (θ : x ⟶ y) (a : Fin (y.unop.len + 1)),
      θ ≫ v y a = v x (θ.unop.toOrderHom a) := fun θ a =>
    Quiver.Hom.unop_inj (SimplexCategory.const_comp _ θ.unop a)
  have hinj := fun x => (mono_iff_injective (i.app x)).mp inferInstance
  let s : C.obj (op (SimplexCategory.mk 0)) → B := fun c =>
    if h : ∃ e, i.app _ e = c then
      (top.app _ h.choose : Simplex (isQuasiIdeal_subtype J) 0).obj (0 : Fin 1)
    else (Ideal.Quotient.mk_surjective (bot.app _ c : B ⧸ J)).choose
  have hs : ∀ c, Ideal.Quotient.mk J (s c) = bot.app _ c := fun c => by
    by_cases h : ∃ e, i.app _ e = c
    · simp only [s, dif_pos h]
      conv_rhs => rw [← h.choose_spec]
      exact congr($(sq.w).app _ h.choose)
    · simp only [s, dif_neg h]
      exact (Ideal.Quotient.mk_surjective (bot.app _ c : B ⧸ J)).choose_spec
  have hcls : ∀ x (c : C.obj x) (a : Fin (x.unop.len + 1)),
      Ideal.Quotient.mk J (s (C.map (v x a) c)) = bot.app x c := fun x c a => by
    rw [hs, NatTrans.naturality_apply]
    rfl
  let l : C ⟶ nerve k (isQuasiIdeal_subtype J) ⋙ forget (CommAlgCat.{u} k) :=
    { app := fun x => TypeCat.ofHom fun c => Simplex.ofObj (fun a => s (C.map (v x a) c))
        fun a b => Ideal.Quotient.eq.mp ((hcls x c b).trans (hcls x c a).symm)
      naturality := fun x y θ => by
        ext c
        refine Simplex.ext_obj (funext fun a => ?_)
        change s (C.map (v y a) (C.map θ c)) = s (C.map (v x (θ.unop.toOrderHom a)) c)
        rw [← hv θ a, Functor.map_comp_apply] }
  refine ⟨⟨⟨l, ?_, ?_⟩⟩⟩
  · ext x e
    refine Simplex.ext_obj (funext fun a => ?_)
    change s (C.map (v x a) (i.app x e)) = _
    have h : ∃ e', i.app _ e' = C.map (v x a) (i.app x e) :=
      ⟨A.map (v x a) e, NatTrans.naturality_apply i (v x a) e⟩
    simp only [s, dif_pos h]
    have he : h.choose = A.map (v x a) e :=
      hinj _ (h.choose_spec.trans (NatTrans.naturality_apply i (v x a) e).symm)
    rw [he, NatTrans.naturality_apply]
    rfl
  · ext x c
    exact hcls x c 0

end QuasiIdeal
