import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Comma.Over.Pullback

universe u

open CategoryTheory Limits Opposite Simplicial

namespace CategoryTheory.FinPointed

noncomputable def fiberZero :
    Over (SSet.uliftFunctor.{u, 0}.obj (nerve FinPointed)) ⥤ SSet.{u} :=
  Over.pullback (SSet.const (X := Δ[0])
    (show (SSet.uliftFunctor.{u, 0}.obj (nerve FinPointed)) _⦋0⦌ from
      ULift.up (ComposableArrows.mk₀ (of 0)))) ⋙ Over.forget _

end CategoryTheory.FinPointed

namespace SSet

variable {A B K C : SSet.{u}} (s : K ⟶ B) (t : K ⟶ A) (p : C ⟶ A)

@[ext]
structure RelativeSections.Simplex (n : SimplexCategory) where
  base : B.obj (op n)
  sec (m : SimplexCategory) : (m ⟶ n) → K.obj (op m) → Option (C.obj (op m))
  isSome_sec_iff (m : SimplexCategory) (a : m ⟶ n) (x : K.obj (op m)) :
    (sec m a x).isSome ↔ s.app _ x = B.map a.op base
  p_sec (m : SimplexCategory) (a : m ⟶ n) (x : K.obj (op m)) (c : C.obj (op m)) :
    sec m a x = some c → p.app _ c = t.app _ x
  sec_map (m m' : SimplexCategory) (b : m' ⟶ m) (a : m ⟶ n) (x : K.obj (op m))
    (c : C.obj (op m)) : sec m a x = some c → sec m' (b ≫ a) (K.map b.op x) = some (C.map b.op c)

def RelativeSections : SSet.{u} where
  obj n := RelativeSections.Simplex s t p n.unop
  map φ := ↾fun u ↦
    { base := B.map φ u.base
      sec := fun m a x ↦ u.sec m (a ≫ φ.unop) x
      isSome_sec_iff := fun m a x ↦ by
        rw [u.isSome_sec_iff, op_comp, Functor.map_comp_apply, Quiver.Hom.op_unop]
      p_sec := fun m a x c ↦ u.p_sec m _ x c
      sec_map := fun m m' b a x c h ↦ by
        simpa only [Category.assoc] using u.sec_map m m' b (a ≫ φ.unop) x c h }
  map_id n := by
    ext u
    · exact Functor.map_id_apply B _ _
    · simp only [CategoryTheory.Functor.map_id, id_apply, unop_id, Category.comp_id,
        TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk]
  map_comp φ ψ := by
    ext u
    · exact Functor.map_comp_apply B φ ψ _
    · simp only [Functor.map_comp, comp_apply, unop_comp, TypeCat.hom_ofHom,
        TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk, Category.assoc]

namespace RelativeSections

variable {s t p}

theorem obj_eq (n : SimplexCategoryᵒᵖ) :
    (RelativeSections s t p).obj n = Simplex s t p n.unop :=
  rfl

@[ext]
theorem ext {n : SimplexCategoryᵒᵖ} {u v : (RelativeSections s t p).obj n}
    (hb : u.base = v.base) (hs : u.sec = v.sec) : u = v :=
  Simplex.ext hb hs

@[simp]
theorem map_base {n n' : SimplexCategoryᵒᵖ} (φ : n ⟶ n') (u : (RelativeSections s t p).obj n) :
    ((RelativeSections s t p).map φ u).base = B.map φ u.base :=
  rfl

@[simp]
theorem map_sec {n n' : SimplexCategoryᵒᵖ} (φ : n ⟶ n') (u : (RelativeSections s t p).obj n)
    (m : SimplexCategory) (a : m ⟶ n'.unop) (x : K.obj (op m)) :
    ((RelativeSections s t p).map φ u).sec m a x = u.sec m (a ≫ φ.unop) x :=
  rfl

end RelativeSections

def RelativeSections.proj : RelativeSections s t p ⟶ B where
  app _ := ↾fun u ↦ u.base
  naturality _ _ _ := rfl

variable {s t} {B' K' : SSet.{u}} (f : B' ⟶ B) (s' : K' ⟶ B') (t' : K' ⟶ A) (F : K' ⟶ K)

open Classical in
noncomputable def RelativeSections.restrict (hs : F ≫ s = s' ≫ f) (ht : F ≫ t = t') :
    pullback (RelativeSections.proj s t p) f ⟶ RelativeSections s' t' p where
  app n := ↾fun z ↦
    { base := (pullback.snd _ f).app n z
      sec := fun m a x ↦ if s'.app _ x = B'.map a.op ((pullback.snd _ f).app n z) then
        ((pullback.fst (RelativeSections.proj s t p) f).app n z).sec m a (F.app _ x) else none
      isSome_sec_iff := fun m a x ↦ by
        have hz := types_congr_hom (NatTrans.congr_app
          (pullback.condition (f := RelativeSections.proj s t p) (g := f)) n) z
        have hx := types_congr_hom (NatTrans.congr_app hs (op m)) x
        simp only [NatTrans.comp_app, types_comp_apply] at hz hx
        split_ifs with h
        · simp only [h, iff_true]
          exact (Simplex.isSome_sec_iff _ m a _).2
            (by rw [hx, h, NatTrans.naturality_apply, ← hz]; rfl)
        · simpa only [Option.isSome_none, Bool.false_eq_true, op_unop, false_iff, ne_eq] using h
      p_sec := fun m a x c h ↦ by
        split_ifs at h
        rw [((pullback.fst _ f).app n z).p_sec m a _ c h, ← ht]; rfl
      sec_map := fun m m' b a x c h ↦ by
        split_ifs at h with h₁
        rw [if_pos (by rw [NatTrans.naturality_apply, h₁, op_comp, Functor.map_comp_apply]),
          NatTrans.naturality_apply]
        exact ((pullback.fst _ f).app n z).sec_map m m' b a _ c h }
  naturality n n' φ := by
    ext z : 3
    refine RelativeSections.ext ?_ ?_
    · exact NatTrans.naturality_apply (pullback.snd _ f) φ z
    funext m a x
    show (if s'.app _ x = B'.map a.op ((pullback.snd _ f).app n' ((pullback _ f).map φ z)) then
        ((pullback.fst (RelativeSections.proj s t p) f).app n' ((pullback _ f).map φ z)).sec m a
          (F.app _ x) else none) =
      (if s'.app _ x = B'.map (a ≫ φ.unop).op ((pullback.snd _ f).app n z) then
        ((pullback.fst (RelativeSections.proj s t p) f).app n z).sec m (a ≫ φ.unop)
          (F.app _ x) else none)
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, RelativeSections.map_sec, op_comp,
      Quiver.Hom.op_unop, Functor.map_comp_apply]

end SSet
