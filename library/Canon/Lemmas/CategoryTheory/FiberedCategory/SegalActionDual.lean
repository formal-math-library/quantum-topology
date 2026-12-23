import Canon.Lemmas.CategoryTheory.FiberedCategory.SegalActionFunctor
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Dual words act by adjoint functors

A unit and a counit between two words, with the two triangle identities, make the action of one
word left adjoint to that of the other, compatibly with functors that commute with the action.
If such a functor has a right adjoint, the comparison of that adjoint with the action of the
second word is then invertible.

## Main results

* `CategoryTheory.SegalAction.DualPair.adjunction`: the adjunction of the actions.
* `CategoryTheory.SegalAction.DualPair.map_unit`: it is preserved by functors over `𝒜`.
* `CategoryTheory.Adjunction.isIso_homEquiv_of_adjunctions`: the mate is invertible.
* `CategoryTheory.SegalAction.DualPair.isIso_mate`: the comparison is invertible.
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory

namespace Adjunction

variable {M : Type u₁} [Category.{v₁} M] {N : Type u₂} [Category.{v₂} N]
  {P Q : M ⥤ M} {P' Q' : N ⥤ N} {F : M ⥤ N} {G : N ⥤ M}

/-- If `F` commutes with two adjoint pairs compatibly with their units, then the mate of the
comparison for the right adjoints along `F ⊣ G` is invertible. -/
theorem isIso_homEquiv_of_adjunctions (adjM : Q ⊣ P) (adjN : Q' ⊣ P') (adj : F ⊣ G)
    (cP : P ⋙ F ≅ F ⋙ P') (cQ : Q ⋙ F ≅ F ⋙ Q')
    (h : ∀ m, F.map (adjM.unit.app m) ≫ cP.hom.app (Q.obj m) ≫ P'.map (cQ.hom.app m) =
      adjN.unit.app (F.obj m)) (n : N) :
    IsIso (adj.homEquiv (P.obj (G.obj n)) (P'.obj n)
      (cP.hom.app (G.obj n) ≫ P'.map (adj.counit.app n))) := by
  suffices key : ∀ z (g : Q.obj z ⟶ G.obj n),
      adjM.homEquiv z (G.obj n) g ≫ adj.homEquiv (P.obj (G.obj n)) (P'.obj n)
          (cP.hom.app (G.obj n) ≫ P'.map (adj.counit.app n)) =
        adj.homEquiv z (P'.obj n) (adjN.homEquiv (F.obj z) n
          (cQ.inv.app z ≫ (adj.homEquiv (Q.obj z) n).symm g)) by
    let θ := adj.homEquiv (P.obj (G.obj n)) (P'.obj n)
      (cP.hom.app (G.obj n) ≫ P'.map (adj.counit.app n))
    have hbij : ∀ z, Function.Bijective fun f : z ⟶ P.obj (G.obj n) => f ≫ θ := by
      intro z
      have e : (fun f : z ⟶ P.obj (G.obj n) => f ≫ θ) =
          fun f => adj.homEquiv z (P'.obj n) (adjN.homEquiv (F.obj z) n
            ((cQ.app z).symm.hom ≫
              (adj.homEquiv (Q.obj z) n).symm ((adjM.homEquiv z (G.obj n)).symm f))) := by
        funext f
        conv_lhs => rw [← (adjM.homEquiv z (G.obj n)).apply_symm_apply f]
        exact key z _
      rw [e]
      exact (((adjM.homEquiv z (G.obj n)).symm.trans (adj.homEquiv (Q.obj z) n).symm).trans
        (((cQ.app z).homFromEquiv).trans ((adjN.homEquiv (F.obj z) n).trans
          (adj.homEquiv z (P'.obj n))))).bijective
    obtain ⟨i, hi⟩ := (hbij (G.obj (P'.obj n))).2 (𝟙 _)
    exact ⟨i, (hbij _).1 ((Category.assoc _ _ _).trans
      ((congrArg (θ ≫ ·) hi).trans ((Category.comp_id _).trans (Category.id_comp _).symm))), hi⟩
  intro z g
  refine (adj.homEquiv z (P'.obj n)).symm.injective ?_
  rw [Equiv.symm_apply_apply, adj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply,
    adjM.homEquiv_unit, adjN.homEquiv_unit, ← h z, adj.homEquiv_counit]
  have e := cP.hom.naturality g
  dsimp at e
  simp only [F.map_comp, Category.assoc, ← P'.map_comp, reassoc_of% e]
  simp [Iso.hom_inv_id_app_assoc]

end Adjunction

namespace SegalAction

open CategoryTheory.Functor Category

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] {𝒜 : Type u₂} [Category.{v₂} 𝒜]
  {𝒳 : Type u₃} [Category.{v₃} 𝒳] {𝒩 : Type u₄} [Category.{v₄} 𝒩]

variable (q : 𝒜 ⥤ 𝒟) (o : 𝒟) (T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop) in
/-- A unit and a counit between the words `A` and `B`, with the words and cuts in which the two
triangle identities are written. -/
structure DualPair (A B : Word q o T) where
  /-- An empty word. -/
  E : Word q o T
  /-- It is empty. -/
  empty : E.s = E.t
  /-- The word `A`, then `B`. -/
  AB : Word q o T
  /-- Its cut. -/
  cAB : Cut AB A B
  /-- The word `B`, then `A`. -/
  BA : Word q o T
  /-- Its cut. -/
  cBA : Cut BA B A
  /-- The target of the unit. -/
  U : Word q o T
  /-- The unit. -/
  κ : E ⟶ U
  /-- The identification of `U` with `AB`. -/
  μ : AB ⟶ U
  /-- It is cocartesian. -/
  cocartesian_μ : q.IsStronglyCocartesian (q.map μ.hom) μ.hom
  /-- The source of the identification of the counit's target. -/
  V : Word q o T
  /-- The counit. -/
  ν : BA ⟶ V
  /-- The identification of `V` with the empty word. -/
  υ : E ⟶ V
  /-- It is cocartesian. -/
  cocartesian_υ : q.IsStronglyCocartesian (q.map υ.hom) υ.hom

variable {q : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {r' : 𝒩 ⥤ 𝒜} {o : 𝒟}
  {T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop} {A B : Word q o T}

namespace DualPair

variable (D : DualPair q o T A B) (hr : IsTensored q r o T)

instance isIso_valueMap_μ (m : (r ⋙ q).Fiber o) : IsIso (valueMap hr D.μ (𝟙 m)) :=
  isIso_valueMap hr D.μ D.cocartesian_μ m

instance isIso_valueMap_υ (m : (r ⋙ q).Fiber o) : IsIso (valueMap hr D.υ (𝟙 m)) :=
  isIso_valueMap hr D.υ D.cocartesian_υ m

/-- The unit at an object. -/
noncomputable def unitApp (m : (r ⋙ q).Fiber o) :
    m ⟶ hr.valueFiber A (hr.valueFiber B m) :=
  haveI := isIso_unitHom hr D.empty m
  inv (unitHom hr D.empty m) ≫ valueMap hr D.κ (𝟙 m) ≫ inv (valueMap hr D.μ (𝟙 m)) ≫
    split hr D.cAB m

/-- The counit at an object. -/
noncomputable def counitApp (m : (r ⋙ q).Fiber o) :
    hr.valueFiber B (hr.valueFiber A m) ⟶ m :=
  haveI := isIso_split hr D.cBA m
  inv (split hr D.cBA m) ≫ valueMap hr D.ν (𝟙 m) ≫ inv (valueMap hr D.υ (𝟙 m)) ≫
    unitHom hr D.empty m

/-- The unit of the actions. -/
noncomputable def unit : 𝟭 _ ⟶ act hr B ⋙ act hr A where
  app m := D.unitApp hr m
  naturality m n g := by
    have := isIso_unitHom hr D.empty m
    have := isIso_unitHom hr D.empty n
    change g ≫ D.unitApp hr n = D.unitApp hr m ≫ valueMap hr (𝟙 A) (valueMap hr (𝟙 B) g)
    rw [unitApp, unitApp, assoc, assoc, assoc, ← valueMap_comp_split hr D.cAB D.cAB (𝟙 D.AB)
      (𝟙 A) (𝟙 B) ((comp_id _).trans (id_comp _).symm) ((comp_id _).trans (id_comp _).symm) g]
    have e : valueMap hr (𝟙 D.U) g ≫ inv (valueMap hr D.μ (𝟙 n)) =
        inv (valueMap hr D.μ (𝟙 m)) ≫ valueMap hr (𝟙 D.AB) g := by
      rw [IsIso.comp_inv_eq, assoc, IsIso.eq_inv_comp, valueMap_comp, valueMap_comp]
      simp
    have e' : valueMap hr (𝟙 D.E) g ≫ valueMap hr D.κ (𝟙 n) =
        valueMap hr D.κ (𝟙 m) ≫ valueMap hr (𝟙 D.U) g := by
      rw [valueMap_comp, valueMap_comp]
      simp
    rw [← reassoc_of% e, ← reassoc_of% e', ← assoc g]
    have e'' : g ≫ inv (unitHom hr D.empty n) =
        inv (unitHom hr D.empty m) ≫ valueMap hr (𝟙 D.E) g := by
      rw [IsIso.comp_inv_eq, assoc, IsIso.eq_inv_comp]
      exact (valueMap_unitHom hr D.empty g).symm
    rw [e'', assoc]

/-- The counit of the actions. -/
noncomputable def counit : act hr A ⋙ act hr B ⟶ 𝟭 _ where
  app m := D.counitApp hr m
  naturality m n g := by
    have := isIso_split hr D.cBA m
    have := isIso_split hr D.cBA n
    change valueMap hr (𝟙 B) (valueMap hr (𝟙 A) g) ≫ D.counitApp hr n = D.counitApp hr m ≫ g
    rw [counitApp, counitApp, assoc, assoc, assoc]
    have e : valueMap hr (𝟙 B) (valueMap hr (𝟙 A) g) ≫ inv (split hr D.cBA n) =
        inv (split hr D.cBA m) ≫ valueMap hr (𝟙 D.BA) g := by
      rw [IsIso.comp_inv_eq, assoc, IsIso.eq_inv_comp]
      exact (valueMap_comp_split hr D.cBA D.cBA (𝟙 D.BA) (𝟙 B) (𝟙 A)
        ((comp_id _).trans (id_comp _).symm) ((comp_id _).trans (id_comp _).symm) g).symm
    have e' : valueMap hr (𝟙 D.BA) g ≫ valueMap hr D.ν (𝟙 n) =
        valueMap hr D.ν (𝟙 m) ≫ valueMap hr (𝟙 D.V) g := by
      rw [valueMap_comp, valueMap_comp]
      simp
    have e'' : valueMap hr (𝟙 D.V) g ≫ inv (valueMap hr D.υ (𝟙 n)) =
        inv (valueMap hr D.υ (𝟙 m)) ≫ valueMap hr (𝟙 D.E) g := by
      rw [IsIso.comp_inv_eq, assoc, IsIso.eq_inv_comp, valueMap_comp, valueMap_comp]
      simp
    rw [reassoc_of% e, reassoc_of% e', reassoc_of% e'', valueMap_unitHom]

/-- The words and cuts in which the triangle identity for `A` is written. -/
structure RightTriangle where
  /-- The word `A`, `B`, `A`. -/
  ABA : Word q o T
  /-- Its cut after the first two. -/
  c₁ : Cut ABA D.AB A
  /-- Its cut after the first. -/
  c₂ : Cut ABA A D.BA
  /-- The cuts agree on the first part. -/
  assoc₁ : c₁.left ≫ D.cAB.left = c₂.left
  /-- The cuts agree on the middle part. -/
  assoc₂ : c₁.left ≫ D.cAB.right = c₂.right ≫ D.cBA.left
  /-- The cuts agree on the last part. -/
  assoc₃ : c₁.right = c₂.right ≫ D.cBA.right
  /-- The word `A` with an empty word before it. -/
  cEA : Cut A D.E A
  /-- The cut is trivial. -/
  cEA_right : cEA.right = 𝟙 _
  /-- The word `A` with an empty word after it. -/
  cAE : Cut A A D.E
  /-- The cut is trivial. -/
  cAE_left : cAE.left = 𝟙 _
  /-- The word `U`, `A`. -/
  UA : Word q o T
  /-- Its cut. -/
  cUA : Cut UA D.U A
  /-- The unit before `A`. -/
  κA : A ⟶ UA
  /-- The left part of `κA`. -/
  κA_left : cEA.left ≫ D.κ.hom = κA.hom ≫ cUA.left
  /-- The right part of `κA`. -/
  κA_right : cEA.right ≫ 𝟙 _ = κA.hom ≫ cUA.right
  /-- The identification before `A`. -/
  μA : ABA ⟶ UA
  /-- The left part of `μA`. -/
  μA_left : c₁.left ≫ D.μ.hom = μA.hom ≫ cUA.left
  /-- The right part of `μA`. -/
  μA_right : c₁.right ≫ 𝟙 _ = μA.hom ≫ cUA.right
  /-- The word `A`, `V`. -/
  AV : Word q o T
  /-- Its cut. -/
  cAV : Cut AV A D.V
  /-- The counit after `A`. -/
  νA : ABA ⟶ AV
  /-- The left part of `νA`. -/
  νA_left : c₂.left ≫ 𝟙 _ = νA.hom ≫ cAV.left
  /-- The right part of `νA`. -/
  νA_right : c₂.right ≫ D.ν.hom = νA.hom ≫ cAV.right
  /-- The identification after `A`. -/
  υA : A ⟶ AV
  /-- The left part of `υA`. -/
  υA_left : cAE.left ≫ 𝟙 _ = υA.hom ≫ cAV.left
  /-- The right part of `υA`. -/
  υA_right : cAE.right ≫ D.υ.hom = υA.hom ≫ cAV.right
  /-- The identification before `A` is cocartesian. -/
  cocartesian_μA : q.IsStronglyCocartesian (q.map μA.hom) μA.hom
  /-- The identification after `A` is cocartesian. -/
  cocartesian_υA : q.IsStronglyCocartesian (q.map υA.hom) υA.hom

/-- The words and cuts in which the triangle identity for `B` is written. -/
structure LeftTriangle where
  /-- The word `B`, `A`, `B`. -/
  BAB : Word q o T
  /-- Its cut after the first. -/
  c₁ : Cut BAB B D.AB
  /-- Its cut after the first two. -/
  c₂ : Cut BAB D.BA B
  /-- The cuts agree on the first part. -/
  assoc₁ : c₂.left ≫ D.cBA.left = c₁.left
  /-- The cuts agree on the middle part. -/
  assoc₂ : c₂.left ≫ D.cBA.right = c₁.right ≫ D.cAB.left
  /-- The cuts agree on the last part. -/
  assoc₃ : c₂.right = c₁.right ≫ D.cAB.right
  /-- The word `B` with an empty word after it. -/
  cBE : Cut B B D.E
  /-- The cut is trivial. -/
  cBE_left : cBE.left = 𝟙 _
  /-- The word `B` with an empty word before it. -/
  cEB : Cut B D.E B
  /-- The cut is trivial. -/
  cEB_right : cEB.right = 𝟙 _
  /-- The word `B`, `U`. -/
  BU : Word q o T
  /-- Its cut. -/
  cBU : Cut BU B D.U
  /-- The unit after `B`. -/
  κB : B ⟶ BU
  /-- The left part of `κB`. -/
  κB_left : cBE.left ≫ 𝟙 _ = κB.hom ≫ cBU.left
  /-- The right part of `κB`. -/
  κB_right : cBE.right ≫ D.κ.hom = κB.hom ≫ cBU.right
  /-- The identification after `B`. -/
  μB : BAB ⟶ BU
  /-- The left part of `μB`. -/
  μB_left : c₁.left ≫ 𝟙 _ = μB.hom ≫ cBU.left
  /-- The right part of `μB`. -/
  μB_right : c₁.right ≫ D.μ.hom = μB.hom ≫ cBU.right
  /-- The word `V`, `B`. -/
  VB : Word q o T
  /-- Its cut. -/
  cVB : Cut VB D.V B
  /-- The counit before `B`. -/
  νB : BAB ⟶ VB
  /-- The left part of `νB`. -/
  νB_left : c₂.left ≫ D.ν.hom = νB.hom ≫ cVB.left
  /-- The right part of `νB`. -/
  νB_right : c₂.right ≫ 𝟙 _ = νB.hom ≫ cVB.right
  /-- The identification before `B`. -/
  υB : B ⟶ VB
  /-- The left part of `υB`. -/
  υB_left : cEB.left ≫ D.υ.hom = υB.hom ≫ cVB.left
  /-- The right part of `υB`. -/
  υB_right : cEB.right ≫ 𝟙 _ = υB.hom ≫ cVB.right
  /-- The identification after `B` is cocartesian. -/
  cocartesian_μB : q.IsStronglyCocartesian (q.map μB.hom) μB.hom
  /-- The identification before `B` is cocartesian. -/
  cocartesian_υB : q.IsStronglyCocartesian (q.map υB.hom) υB.hom

variable {D}

/-- The composite in the triangle identity for `A`, as a composite of actions of morphisms of
words. -/
theorem right_triangle_eq (t : D.RightTriangle) (m : (r ⋙ q).Fiber o) :
    haveI := isIso_valueMap hr t.μA t.cocartesian_μA m
    haveI := isIso_valueMap hr t.υA t.cocartesian_υA m
    D.unitApp hr (hr.valueFiber A m) ≫ valueMap hr (𝟙 A) (D.counitApp hr m) =
      valueMap hr t.κA (𝟙 m) ≫ inv (valueMap hr t.μA (𝟙 m)) ≫ valueMap hr t.νA (𝟙 m) ≫
        inv (valueMap hr t.υA (𝟙 m)) := by
  have := isIso_valueMap hr t.μA t.cocartesian_μA m
  have := isIso_valueMap hr t.υA t.cocartesian_υA m
  set y := hr.valueFiber A m
  have := isIso_unitHom hr D.empty y
  have := isIso_unitHom hr D.empty m
  have := isIso_split hr D.cBA m
  have hκ : valueMap hr t.κA (𝟙 m) ≫ split hr t.cUA m =
      split hr t.cEA m ≫ valueMap hr D.κ (𝟙 y) := by
    rw [valueMap_comp_split hr t.cEA t.cUA t.κA D.κ (𝟙 A) t.κA_left t.κA_right, valueMap_id]
  have hμ : valueMap hr t.μA (𝟙 m) ≫ split hr t.cUA m =
      split hr t.c₁ m ≫ valueMap hr D.μ (𝟙 y) := by
    rw [valueMap_comp_split hr t.c₁ t.cUA t.μA D.μ (𝟙 A) t.μA_left t.μA_right, valueMap_id]
  have hE : split hr t.cEA m ≫ unitHom hr D.empty y = 𝟙 _ := by
    rw [split_unitHom hr t.cEA D.empty (𝟙 A) t.cEA_right.symm, valueMap_id]
  have hν : valueMap hr t.νA (𝟙 m) ≫ split hr t.cAV m =
      split hr t.c₂ m ≫ valueMap hr (𝟙 A) (valueMap hr D.ν (𝟙 m)) :=
    valueMap_comp_split hr t.c₂ t.cAV t.νA (𝟙 A) D.ν t.νA_left t.νA_right _
  have hυ : valueMap hr t.υA (𝟙 m) ≫ split hr t.cAV m =
      split hr t.cAE m ≫ valueMap hr (𝟙 A) (valueMap hr D.υ (𝟙 m)) :=
    valueMap_comp_split hr t.cAE t.cAV t.υA (𝟙 A) D.υ t.υA_left t.υA_right _
  have hE' : split hr t.cAE m ≫ valueMap hr (𝟙 A) (unitHom hr D.empty m) = 𝟙 _ := by
    rw [split_valueMap_unitHom hr t.cAE D.empty (𝟙 A) t.cAE_left.symm, valueMap_id]
  have hassoc : split hr t.c₁ m ≫ split hr D.cAB y =
      split hr t.c₂ m ≫ valueMap hr (𝟙 A) (split hr D.cBA m) :=
    split_assoc hr t.c₁ D.cAB t.c₂ D.cBA t.assoc₁ t.assoc₂ t.assoc₃ m
  have e₁ : inv (unitHom hr D.empty y) ≫ valueMap hr D.κ (𝟙 y) =
      valueMap hr t.κA (𝟙 m) ≫ split hr t.cUA m := by
    rw [hκ, IsIso.inv_comp_eq, ← assoc]
    have : unitHom hr D.empty y ≫ split hr t.cEA m = 𝟙 _ := by
      rw [← cancel_mono (unitHom hr D.empty y), assoc, hE, id_comp, comp_id]
    rw [this, id_comp]
  have e₂ : split hr t.cUA m ≫ inv (valueMap hr D.μ (𝟙 y)) =
      inv (valueMap hr t.μA (𝟙 m)) ≫ split hr t.c₁ m := by
    rw [IsIso.comp_inv_eq, assoc, IsIso.eq_inv_comp]
    exact hμ
  have e₃ : valueMap hr (𝟙 A) (split hr D.cBA m) ≫ valueMap hr (𝟙 A) (inv (split hr D.cBA m)) =
      𝟙 _ := by
    rw [← valueMap_map_comp, IsIso.hom_inv_id, valueMap_id]
  have e₅ : split hr t.cAV m ≫ valueMap hr (𝟙 A) (inv (valueMap hr D.υ (𝟙 m))) =
      inv (valueMap hr t.υA (𝟙 m)) ≫ split hr t.cAE m := by
    rw [IsIso.eq_inv_comp, reassoc_of% hυ, ← valueMap_map_comp, IsIso.hom_inv_id, valueMap_id,
      comp_id]
  rw [unitApp, counitApp, valueMap_map_comp, valueMap_map_comp, valueMap_map_comp]
  simp only [assoc]
  rw [reassoc_of% e₁, reassoc_of% e₂, reassoc_of% hassoc, reassoc_of% e₃, ← reassoc_of% hν,
    reassoc_of% e₅, hE', comp_id]

/-- The composite in the triangle identity for `B`, as a composite of actions of morphisms of
words. -/
theorem left_triangle_eq (t : D.LeftTriangle) (m : (r ⋙ q).Fiber o) :
    haveI := isIso_valueMap hr t.μB t.cocartesian_μB m
    haveI := isIso_valueMap hr t.υB t.cocartesian_υB m
    valueMap hr (𝟙 B) (D.unitApp hr m) ≫ D.counitApp hr (hr.valueFiber B m) =
      valueMap hr t.κB (𝟙 m) ≫ inv (valueMap hr t.μB (𝟙 m)) ≫ valueMap hr t.νB (𝟙 m) ≫
        inv (valueMap hr t.υB (𝟙 m)) := by
  have := isIso_valueMap hr t.μB t.cocartesian_μB m
  have := isIso_valueMap hr t.υB t.cocartesian_υB m
  set y := hr.valueFiber B m
  have := isIso_unitHom hr D.empty y
  have := isIso_unitHom hr D.empty m
  have := isIso_split hr D.cBA y
  have hκ : valueMap hr t.κB (𝟙 m) ≫ split hr t.cBU m =
      split hr t.cBE m ≫ valueMap hr (𝟙 B) (valueMap hr D.κ (𝟙 m)) :=
    valueMap_comp_split hr t.cBE t.cBU t.κB (𝟙 B) D.κ t.κB_left t.κB_right _
  have hμ : valueMap hr t.μB (𝟙 m) ≫ split hr t.cBU m =
      split hr t.c₁ m ≫ valueMap hr (𝟙 B) (valueMap hr D.μ (𝟙 m)) :=
    valueMap_comp_split hr t.c₁ t.cBU t.μB (𝟙 B) D.μ t.μB_left t.μB_right _
  have hE : split hr t.cBE m ≫ valueMap hr (𝟙 B) (unitHom hr D.empty m) = 𝟙 _ := by
    rw [split_valueMap_unitHom hr t.cBE D.empty (𝟙 B) t.cBE_left.symm, valueMap_id]
  have hν : valueMap hr t.νB (𝟙 m) ≫ split hr t.cVB m =
      split hr t.c₂ m ≫ valueMap hr D.ν (𝟙 y) := by
    rw [valueMap_comp_split hr t.c₂ t.cVB t.νB D.ν (𝟙 B) t.νB_left t.νB_right, valueMap_id]
  have hυ : valueMap hr t.υB (𝟙 m) ≫ split hr t.cVB m =
      split hr t.cEB m ≫ valueMap hr D.υ (𝟙 y) := by
    rw [valueMap_comp_split hr t.cEB t.cVB t.υB D.υ (𝟙 B) t.υB_left t.υB_right, valueMap_id]
  have hE' : split hr t.cEB m ≫ unitHom hr D.empty y = 𝟙 _ := by
    rw [split_unitHom hr t.cEB D.empty (𝟙 B) t.cEB_right.symm, valueMap_id]
  have hassoc : split hr t.c₂ m ≫ split hr D.cBA y =
      split hr t.c₁ m ≫ valueMap hr (𝟙 B) (split hr D.cAB m) :=
    split_assoc hr t.c₂ D.cBA t.c₁ D.cAB t.assoc₁ t.assoc₂ t.assoc₃ m
  have hinv : valueMap hr (𝟙 B) (unitHom hr D.empty m) ≫
      valueMap hr (𝟙 B) (inv (unitHom hr D.empty m)) = 𝟙 _ := by
    rw [← valueMap_map_comp, IsIso.hom_inv_id, valueMap_id]
  have e₁ : valueMap hr (𝟙 B) (inv (unitHom hr D.empty m)) ≫
      valueMap hr (𝟙 B) (valueMap hr D.κ (𝟙 m)) =
      valueMap hr t.κB (𝟙 m) ≫ split hr t.cBU m := by
    have : split hr t.cBE m = valueMap hr (𝟙 B) (inv (unitHom hr D.empty m)) := by
      rw [← id_comp (valueMap hr (𝟙 B) (inv (unitHom hr D.empty m))), ← hE, assoc, hinv, comp_id]
    rw [hκ, this]
  have e₂ : split hr t.cBU m ≫ valueMap hr (𝟙 B) (inv (valueMap hr D.μ (𝟙 m))) =
      inv (valueMap hr t.μB (𝟙 m)) ≫ split hr t.c₁ m := by
    rw [IsIso.eq_inv_comp, reassoc_of% hμ, ← valueMap_map_comp, IsIso.hom_inv_id, valueMap_id,
      comp_id]
  have e₅ : split hr t.cVB m ≫ inv (valueMap hr D.υ (𝟙 y)) =
      inv (valueMap hr t.υB (𝟙 m)) ≫ split hr t.cEB m := by
    rw [IsIso.comp_inv_eq, assoc, IsIso.eq_inv_comp]
    exact hυ
  rw [unitApp, counitApp, valueMap_map_comp, valueMap_map_comp, valueMap_map_comp]
  simp only [assoc]
  rw [reassoc_of% e₁, reassoc_of% e₂, ← reassoc_of% hassoc, IsIso.hom_inv_id_assoc,
    ← reassoc_of% hν, reassoc_of% e₅, hE', comp_id]

variable (D)

/-- The action of `B` is left adjoint to that of `A` when both composites of actions of
morphisms of words are identities. -/
noncomputable def adjunction (tA : D.RightTriangle) (tB : D.LeftTriangle)
    (hA : ∀ m : (r ⋙ q).Fiber o,
      haveI := isIso_valueMap hr tA.μA tA.cocartesian_μA m
      haveI := isIso_valueMap hr tA.υA tA.cocartesian_υA m
      valueMap hr tA.κA (𝟙 m) ≫ inv (valueMap hr tA.μA (𝟙 m)) ≫ valueMap hr tA.νA (𝟙 m) ≫
        inv (valueMap hr tA.υA (𝟙 m)) = 𝟙 _)
    (hB : ∀ m : (r ⋙ q).Fiber o,
      haveI := isIso_valueMap hr tB.μB tB.cocartesian_μB m
      haveI := isIso_valueMap hr tB.υB tB.cocartesian_υB m
      valueMap hr tB.κB (𝟙 m) ≫ inv (valueMap hr tB.μB (𝟙 m)) ≫ valueMap hr tB.νB (𝟙 m) ≫
        inv (valueMap hr tB.υB (𝟙 m)) = 𝟙 _) :
    act hr B ⊣ act hr A where
  unit := D.unit hr
  counit := D.counit hr
  left_triangle_components m := (left_triangle_eq hr tB m).trans (hB m)
  right_triangle_components m := (right_triangle_eq hr tA m).trans (hA m)

/-- A functor over `𝒜` carries the unit to the unit. -/
theorem map_unitApp (hr' : IsTensored q r' o T) (F : LinearHom q r r')
    (m : (r ⋙ q).Fiber o) :
    F.fibreFunctor.map (D.unitApp hr m) ≫ F.comp hr hr' A (hr.valueFiber B m) ≫
        valueMap hr' (𝟙 A) (F.comp hr hr' B m) =
      D.unitApp hr' (F.fibreFunctor.obj m) := by
  set n := F.fibreFunctor.obj m
  have := isIso_unitHom hr D.empty m
  have := isIso_unitHom hr' D.empty n
  simp only [unitApp, Functor.map_comp, Functor.map_inv, assoc]
  rw [F.map_split_comp hr hr' D.cAB m]
  have hid : valueMap hr' D.μ (F.fibreFunctor.map (𝟙 m)) = valueMap hr' D.μ (𝟙 n) := by
    rw [Functor.map_id]
  have hid' : valueMap hr' D.κ (F.fibreFunctor.map (𝟙 m)) = valueMap hr' D.κ (𝟙 n) := by
    rw [Functor.map_id]
  have e₂ : inv (F.fibreFunctor.map (valueMap hr D.μ (𝟙 m))) ≫ F.comp hr hr' D.AB m =
      F.comp hr hr' D.U m ≫ inv (valueMap hr' D.μ (𝟙 n)) := by
    rw [IsIso.inv_comp_eq, ← assoc, IsIso.eq_comp_inv, F.map_valueMap_comp hr hr' D.μ (𝟙 m), hid]
  have e₄ : inv (F.fibreFunctor.map (unitHom hr D.empty m)) ≫ F.comp hr hr' D.E m =
      inv (unitHom hr' D.empty n) := by
    rw [IsIso.inv_comp_eq, IsIso.eq_comp_inv]
    exact (F.map_unitHom hr hr' D.empty m).symm
  rw [reassoc_of% e₂, reassoc_of% (F.map_valueMap_comp hr hr' D.κ (𝟙 m)), hid',
    reassoc_of% e₄]

/-- The right adjoint of a functor over `𝒜` commutes with the action of a word whose dual
acts as a left adjoint. -/
theorem isIso_mate (hr' : IsTensored q r' o T) (F : LinearHom q r r')
    {G : (r' ⋙ q).Fiber o ⥤ (r ⋙ q).Fiber o} (adj : F.fibreFunctor ⊣ G)
    (adjM : act hr B ⊣ act hr A) (hM : adjM.unit = D.unit hr)
    (adjN : act hr' B ⊣ act hr' A) (hN : adjN.unit = D.unit hr') (n : (r' ⋙ q).Fiber o) :
    IsIso (adj.homEquiv ((act hr A).obj (G.obj n)) ((act hr' A).obj n)
      (F.comp hr hr' A (G.obj n) ≫ (act hr' A).map (adj.counit.app n))) :=
  Adjunction.isIso_homEquiv_of_adjunctions adjM adjN adj (F.compIso hr hr' A)
    (F.compIso hr hr' B) (fun m => by rw [hM, hN]; exact D.map_unitApp hr hr' F m) n

end DualPair

end SegalAction

end CategoryTheory
