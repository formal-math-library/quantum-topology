import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothAffines.Labelled
import Canon.Lemmas.InfinityCat.CoCartesianSectionsUniversal
import Canon.Lemmas.InfinityCat.MarkedDescent.NervePullback

/-!
# Homotopies lift to the relative nerve of labelled tuples

Let `f : U ⟶ K` be a left fibration with labels that are constant along simplices.  A homotopy in
`K` that starts at the image of a diagram of labelled tuples lifts to these tuples without moving
the indices: one lift of homotopies to `U` moves every member of every tuple, and keeps its label.

## Main results

* `DerivedGeometry.label_lift`: lifted homotopies keep the labels.
* `DerivedGeometry.exists_labelledTuples_homotopy_lift`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MappingFamily (family toBase toFamily)

namespace DerivedGeometry

variable {T U K C : SSet.{u}} {I : Type u} [SmallCategory I] {e : I ⥤ SimplexCategory} {Λ : Type u}
  {c : ∀ n, U.obj n → Λ}
  (hc : ∀ {n m : SimplexCategoryᵒᵖ} (φ : n ⟶ m) (x : U.obj n), c m (U.map φ x) = c n x)

include hc in
/-- A homotopy of a map keeps the labels. -/
theorem label_lift (L : T ⊗ Δ[1] ⟶ U) {l₀ : T ⟶ U} (hL₀ : ι₀ ≫ L = l₀) {m : SimplexCategoryᵒᵖ}
    (t : T.obj m) (s : (Δ[1] : SSet.{u}).obj m) :
    c m (L.app m (t, s)) = c m (l₀.app m t) := by
  have key : ∀ (t₀ : T _⦋0⦌) (i : Fin 2),
      c (op ⦋0⦌) (L.app _ (t₀, stdSimplex.obj₀Equiv.symm i)) = c (op ⦋0⦌) (l₀.app _ t₀) := by
    intro t₀ i
    have h₀ : c (op ⦋0⦌) (L.app _ (t₀, stdSimplex.obj₀Equiv.symm 0)) =
        c (op ⦋0⦌) (l₀.app _ t₀) :=
      congrArg (c _) (ConcreteCategory.congr_hom (NatTrans.congr_app hL₀ (op ⦋0⦌)) t₀)
    refine Eq.trans ?_ h₀
    -- both ends are faces of one edge
    let ε : U.obj (op ⦋1⦌) := L.app _ (T.σ 0 t₀, stdSimplex.objEquiv.symm (𝟙 _))
    have hε : ∀ j : Fin 2, c (op ⦋0⦌) (U.δ j ε) = c (op ⦋1⦌) ε := fun j => hc _ ε
    have hv : ∀ j : Fin 2, U.δ j ε = L.app _ (t₀, stdSimplex.obj₀Equiv.symm j.rev) := fun j => by
      refine (δ_naturality_apply L j _).symm.trans (congrArg (L.app _) (Prod.ext ?_ ?_))
      · fin_cases j
        · exact SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) _
        · exact SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) _
      · refine stdSimplex.objEquiv.injective ?_
        ext (a : Fin 1)
        fin_cases j <;> fin_cases a <;> rfl
    have h := fun j : Fin 2 => (congrArg (c (op ⦋0⦌)) (hv j)).symm.trans (hε j)
    have hi := h i.rev
    rw [Fin.rev_rev] at hi
    exact hi.trans (h 1).symm
  let v : ⦋0⦌ ⟶ m.unop := SimplexCategory.const ⦋0⦌ m.unop 0
  obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective ((Δ[1] : SSet.{u}).map v.op s)
  refine (hc v.op _).symm.trans (Eq.trans ?_ (hc v.op _))
  have h₁ : U.map v.op (L.app m (t, s)) = L.app _ (T.map v.op t, stdSimplex.obj₀Equiv.symm i) := by
    rw [hi]
    exact (NatTrans.naturality_apply L v.op _).symm
  have h₂ : U.map v.op (l₀.app m t) = l₀.app _ (T.map v.op t) :=
    (NatTrans.naturality_apply l₀ v.op _).symm
  rw [h₁, h₂]
  exact key _ i

variable (e) {f : U ⟶ K}

/-- The image of a member of a simplex of labelled tuples is a face of its image. -/
theorem labelledTuples_family_image {n k : SimplexCategory}
    (w : ContravariantNerveSimplex (labelledTuples e f c hc) n) (θ : k ⟶ n) (y : K.obj (op n))
    (h : (relativeContravariantNerve.desc (labelledTuplesImage e f c hc)).app (op n) w = y) :
    (w.family k θ).1.1.1 = K.map θ.op y :=
  (relativeContravariantNerve.app_family (labelledTuplesImage e f c hc) w θ).trans
    (congrArg (K.map θ.op) h)

/-- **Homotopies lift to the labelled tuples**, keeping the indices. -/
theorem exists_labelledTuples_homotopy_lift (hf : leftFibrations f)
    (g : C ⟶ relativeContravariantNerve (labelledTuples e f c hc)) (H : C ⊗ Δ[1] ⟶ K)
    (hH : ι₀ ≫ H = g ≫ relativeContravariantNerve.desc (labelledTuplesImage e f c hc)) :
    ∃ G : C ⊗ Δ[1] ⟶ relativeContravariantNerve (labelledTuples e f c hc),
      ι₀ ≫ G = g ∧ G ≫ relativeContravariantNerve.desc (labelledTuplesImage e f c hc) = H ∧
        G ≫ relativeContravariantNerve.proj _ =
          fst _ _ ≫ g ≫ relativeContravariantNerve.proj _ := by
  let P := labelledTuples e f c hc
  let b : C ⟶ K := ι₀ ≫ H
  -- one lift serves every member of every tuple
  have sq : CommSq (toFamily f b) ι₀ f (toBase f b ▷ Δ[1] ≫ H) :=
    ⟨by rw [MappingFamily.toFamily_comp, ι₀_comp_assoc]⟩
  have := leftAnodyne_ι₀ (family f b : SSet.{u}) f hf
  obtain ⟨L, hL₀, hL⟩ : ∃ L, ι₀ ≫ L = toFamily f b ∧ L ≫ f = toBase f b ▷ Δ[1] ≫ H :=
    ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  -- the graph of the diagram
  let E := family g (𝟙 (relativeContravariantNerve P))
  let simplex {d : SimplexCategoryᵒᵖ} (x : (E : SSet.{u}).obj d) :
      ContravariantNerveSimplex P d.unop := x.1.2
  have himage : ∀ {d : SimplexCategoryᵒᵖ} (x : (E : SSet.{u}).obj d) (k : SimplexCategory)
      (θ : k ⟶ d.unop),
      ((simplex x).family k θ).1.1.1 = b.app (op k) (C.map θ.op x.1.1) := fun {d} x k θ => by
    refine (labelledTuples_family_image e hc (simplex x) θ (b.app d x.1.1) ?_).trans
      (NatTrans.naturality_apply b θ.op x.1.1).symm
    have h₁ : g.app d x.1.1 = x.1.2 := x.2
    have h₂ : b.app d x.1.1 =
        (g ≫ relativeContravariantNerve.desc (labelledTuplesImage e f c hc)).app d x.1.1 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hH d) x.1.1
    exact (congrArg ((relativeContravariantNerve.desc (labelledTuplesImage e f c hc)).app d)
      h₁.symm).trans ((NatTrans.comp_app_apply _ _ _ _).symm.trans h₂.symm)
  let input {d : SimplexCategoryᵒᵖ} (x : (E : SSet.{u}).obj d) (k : SimplexCategory)
      (θ : k ⟶ d.unop) a : (family f b : SSet.{u}).obj (op k) :=
    ⟨(((simplex x).family k θ).1.1.2 a, C.map θ.op x.1.1),
      (((simplex x).family k θ).1.2 a).trans (himage x k θ)⟩
  let G' : (E : SSet.{u}) ⊗ Δ[1] ⟶ relativeContravariantNerve P :=
    { app := fun d => ↾fun x =>
        ({ chain := (simplex x.1).chain
           family := fun k θ =>
            ⟨⟨(H.app (op k) (C.map θ.op x.1.1.1, (Δ[1] : SSet.{u}).map θ.op x.2),
              fun a => L.app (op k) (input x.1 k θ a, (Δ[1] : SSet.{u}).map θ.op x.2)),
              fun a => ConcreteCategory.congr_hom (NatTrans.congr_app hL (op k)) _⟩,
              fun a => (label_lift hc L hL₀ _ _).trans (((simplex x.1).family k θ).2 a)⟩
           compat := fun k l ψ θ => by
            have h := (simplex x.1).compat k l ψ θ
            refine Subtype.ext (Subtype.ext (Prod.ext ?_ (funext fun a => ?_)))
            · refine Eq.trans (congrArg (H.app (op l)) (Prod.ext ?_ ?_))
                (NatTrans.naturality_apply H ψ.op _)
              · exact Functor.map_comp_apply C θ.op ψ.op _
              · exact Functor.map_comp_apply (Δ[1] : SSet.{u}) θ.op ψ.op _
            · refine Eq.trans (congrArg (L.app (op l)) (Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_))
                (NatTrans.naturality_apply L ψ.op _)
              · exact congrArg (fun p => p.1.1.2 a) h
              · exact Functor.map_comp_apply C θ.op ψ.op _
              · exact Functor.map_comp_apply (Δ[1] : SSet.{u}) θ.op ψ.op _ } :
          ContravariantNerveSimplex P d.unop)
      naturality := fun d d' φ => by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        change (_ : ContravariantNerveSimplex P d'.unop) = _
        refine ContravariantNerveSimplex.ext rfl ?_
        refine heq_of_eq ?_
        funext k θ
        refine Subtype.ext (Subtype.ext (Prod.ext ?_ (funext fun a => ?_)))
        · exact congrArg (H.app (op k)) (Prod.ext (Functor.map_comp_apply C φ θ.op _).symm
            (Functor.map_comp_apply (Δ[1] : SSet.{u}) φ θ.op _).symm)
        · exact congrArg (L.app (op k)) (Prod.ext
            (Subtype.ext (Prod.ext rfl (Functor.map_comp_apply C φ θ.op _).symm))
            (Functor.map_comp_apply (Δ[1] : SSet.{u}) φ θ.op _).symm) }
  let σ : C ⟶ (E : SSet.{u}) := Subcomplex.lift (lift (𝟙 C) g) (by
    rintro d _ ⟨x, rfl⟩
    rfl)
  refine ⟨σ ▷ Δ[1] ≫ G', ?_, ?_, ?_⟩
  · rw [ι₀_comp_assoc]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    change (_ : ContravariantNerveSimplex P d.unop) = simplex (σ.app d x)
    refine ContravariantNerveSimplex.ext rfl (heq_of_eq ?_)
    refine funext fun k => funext fun θ => Subtype.ext (Subtype.ext
      (Prod.ext ?_ (funext fun a => ?_)))
    · exact (himage (σ.app d x) k θ).symm
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hL₀ (op k)) (input (σ.app d x) k θ a)
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact congrArg (H.app d) (Prod.ext (Functor.map_id_apply C _ _)
      (Functor.map_id_apply (Δ[1] : SSet.{u}) _ _))
  · rfl

end DerivedGeometry
