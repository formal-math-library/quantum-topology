/-
Functors that detect natural transformations between linear functors.
-/
import Canon.Lemmas.DeligneProduct.SumExtension
import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Dense families of objects for linear functors

A functor `P : I ⥤ C` into a linear category is dense for linear functors (`IsLinearDense`) when
restriction along `P` is a bijection on natural transformations between linear functors out of
`C`.  The identity is dense, so are the one-member lists, and if `P` and `Q` are dense then so is
`(i, j) ↦ P i ⊠ Q j` (`IsLinearDense.box`).
-/

open CategoryTheory CategoryTheory.Limits TensorProduct

universe w v v' u u₁ u₂ u₃

namespace TensorCat

/-- A functor `P : I ⥤ C` is dense for linear functors: a natural transformation between two
linear functors out of `C` is the same as one between their composites with `P`. -/
def IsLinearDense (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] {I : Type u₁} [Category.{v'} I] (P : I ⥤ C) : Prop :=
  ∀ (E : Type u) [Category.{v} E] [Preadditive E] [Linear k E] (F G : C ⥤ E) [F.Additive]
    [F.Linear k] [G.Additive] [G.Linear k],
    Function.Bijective fun α : F ⟶ G => Functor.whiskerLeft P α

namespace IsLinearDense

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  {I : Type u₁} [Category.{v'} I] {J : Type u₂} [Category.{v'} J]
  {P : I ⥤ C}

variable {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E] {F G : C ⥤ E} [F.Additive]
  [F.Linear k] [G.Additive] [G.Linear k]

/-- Two transformations that agree along a dense functor are equal. -/
theorem ext (h : IsLinearDense k P) {α β : F ⟶ G} (hαβ : ∀ i, α.app (P.obj i) = β.app (P.obj i)) :
    α = β :=
  (h E F G).1 (NatTrans.ext (funext hαβ))

/-- The transformation with given restriction along a dense functor. -/
noncomputable def lift (h : IsLinearDense k P) (τ : P ⋙ F ⟶ P ⋙ G) : F ⟶ G :=
  ((h E F G).2 τ).choose

theorem whiskerLeft_lift (h : IsLinearDense k P) (τ : P ⋙ F ⟶ P ⋙ G) :
    Functor.whiskerLeft P (h.lift τ) = τ :=
  ((h E F G).2 τ).choose_spec

@[simp]
theorem lift_app (h : IsLinearDense k P) (τ : P ⋙ F ⟶ P ⋙ G) (i : I) :
    (h.lift τ).app (P.obj i) = τ.app i :=
  congrArg (fun t : P ⋙ F ⟶ P ⋙ G => t.app i) (h.whiskerLeft_lift τ)

/-- The isomorphism with given restriction along a dense functor. -/
@[simps]
noncomputable def liftIso (h : IsLinearDense k P) (τ : P ⋙ F ≅ P ⋙ G) : F ≅ G where
  hom := h.lift τ.hom
  inv := h.lift τ.inv
  hom_inv_id := h.ext fun i => by simp
  inv_hom_id := h.ext fun i => by simp

/-- The identity is dense. -/
theorem id : IsLinearDense k (𝟭 C) := by
  intro E _ _ _ F G _ _ _ _
  exact ⟨fun α β h => NatTrans.ext (funext fun x => congrArg (fun t => NatTrans.app t x) h),
    fun τ => ⟨{ app := τ.app, naturality := fun x y f => τ.naturality f }, rfl⟩⟩

/-- A composite of dense functors, the second of which is linear, is dense. -/
theorem comp (h : IsLinearDense k P) {L : C ⥤ D} [L.Additive] [L.Linear k]
    (hL : IsLinearDense k L) : IsLinearDense k (P ⋙ L) := by
  intro E _ _ _ F G _ _ _ _
  exact ((h E (L ⋙ F) (L ⋙ G)).comp (hL E F G))

end IsLinearDense

end TensorCat

namespace CategoryTheory.FinSum

open TensorCat

variable (k : Type w) [Field k] (A : Type u) [Category.{v} A] [Preadditive A] [Linear k A]

/-- The one-member lists are dense for linear functors. -/
theorem isLinearDense_embedding : IsLinearDense k (embedding A) := by
  intro E _ _ _ F G _ _ _ _
  choose p s hps using fun M : FinSum A => exists_sum_eq_id M
  have hH : ∀ (H : FinSum A ⥤ E) [H.Additive] (M : FinSum A),
      ∑ i, H.map (p M i) ≫ H.map (s M i) = 𝟙 (H.obj M) := fun H _ M => by
    simp only [← H.map_comp, ← H.map_sum, hps, H.map_id]
  refine ⟨fun α β h => ?_, fun τ => ?_⟩
  · ext M
    rw [← Category.id_comp (α.app M), ← Category.id_comp (β.app M), ← hH F M,
      Preadditive.sum_comp, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : α.app ((embedding A).obj (M.X i)) = β.app ((embedding A).obj (M.X i)) :=
      congrArg (fun t => NatTrans.app t (M.X i)) h
    rw [Category.assoc, Category.assoc, α.naturality, β.naturality, hi]
  · have hnat : ∀ {a b : A} (φ : (embedding A).obj a ⟶ (embedding A).obj b),
        F.map φ ≫ τ.app b = τ.app a ≫ G.map φ := fun {a b} φ => by
      obtain ⟨f, rfl⟩ := (embedding A).map_surjective φ
      exact τ.naturality f
    have hkey : ∀ {M N : FinSum A} (φ : M ⟶ N),
        F.map φ ≫ (∑ j, F.map (p N j) ≫ τ.app (N.X j) ≫ G.map (s N j)) =
          (∑ i, F.map (p M i) ≫ τ.app (M.X i) ≫ G.map (s M i)) ≫ G.map φ := by
      intro M N φ
      calc F.map φ ≫ (∑ j, F.map (p N j) ≫ τ.app (N.X j) ≫ G.map (s N j))
          = ∑ j, ∑ i, F.map (p M i) ≫ F.map (s M i ≫ φ ≫ p N j) ≫ τ.app (N.X j) ≫
              G.map (s N j) := by
            rw [Preadditive.comp_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Category.assoc, ← Category.id_comp (F.map φ ≫ _), ← hH F M]
            simp only [Preadditive.sum_comp, Functor.map_comp, Category.assoc]
        _ = ∑ i, ∑ j, F.map (p M i) ≫ τ.app (M.X i) ≫ G.map (s M i ≫ φ ≫ p N j) ≫
              G.map (s N j) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              rw [reassoc_of% hnat (s M i ≫ φ ≫ p N j)]
        _ = (∑ i, F.map (p M i) ≫ τ.app (M.X i) ≫ G.map (s M i)) ≫ G.map φ := by
            rw [← Category.comp_id (G.map φ), ← hH G N]
            simp only [Preadditive.sum_comp, Preadditive.comp_sum, Functor.map_comp,
              Category.assoc]
            rw [Finset.sum_comm]
    refine ⟨{ app := fun M => ∑ i, F.map (p M i) ≫ τ.app (M.X i) ≫ G.map (s M i)
              naturality := fun M N φ => hkey φ }, ?_⟩
    ext a
    change ∑ i, F.map (p _ i) ≫ τ.app a ≫ G.map (s _ i) = τ.app a
    have h2 : ∀ i, F.map (p ((embedding A).obj a) i) ≫ τ.app a ≫
        G.map (s ((embedding A).obj a) i) =
        (F.map (p _ i) ≫ F.map (s _ i)) ≫ τ.app a := fun i => by
      rw [Category.assoc]
      exact congrArg (F.map (p _ i) ≫ ·) (hnat (a := a) (b := a) (s _ i)).symm
    exact ((Finset.sum_congr rfl fun i _ => h2 i).trans (Preadditive.sum_comp Finset.univ _ _).symm).trans
      ((congrArg (· ≫ τ.app a) (hH F _)).trans (Category.id_comp _))

end CategoryTheory.FinSum

namespace TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  {E₀ : Type u} [Category.{v} E₀] [Preadditive E₀] [Linear k E₀]

/-- If a bilinear functor `T` is dense for linear functors, then so are its values at two dense
families. -/
theorem IsLinearDense.prod {T : C × D ⥤ E₀} (hbox : IsLinearDense k T)
    [IsBilinearCurried k (Functor.curry.obj T)] {I : Type u₁} [Category.{v'} I] {J : Type u₂}
    [Category.{v'} J] {P : I ⥤ C} {Q : J ⥤ D} (hP : IsLinearDense k P) (hQ : IsLinearDense k Q) :
    IsLinearDense k (P.prod Q ⋙ T) := by
  intro E _ _ _ F G _ _ _ _
  have := fun x => IsBilinearCurried.additive_obj (k := k) (Functor.curry.obj T) x
  have := fun x => IsBilinearCurried.linear_obj (k := k) (Functor.curry.obj T) x
  have := fun y => IsBilinearCurried.additive_obj (k := k) (Functor.curry.obj T).flip y
  have := fun y => IsBilinearCurried.linear_obj (k := k) (Functor.curry.obj T).flip y
  refine ⟨fun α β h => hbox.ext fun x => ?_, fun τ => ?_⟩
  · have h1 : ∀ i y, α.app ((T).obj (P.obj i, y)) =
        β.app ((T).obj (P.obj i, y)) := fun i y =>
      congrArg (fun t => NatTrans.app t y) (hQ.ext (k := k)
        (α := Functor.whiskerLeft ((Functor.curry.obj T).obj (P.obj i)) α)
        (β := Functor.whiskerLeft ((Functor.curry.obj T).obj (P.obj i)) β)
        fun j => congrArg (fun t => NatTrans.app t (i, j)) h)
    exact congrArg (fun t => NatTrans.app t x.1) (hP.ext (k := k)
      (α := Functor.whiskerLeft ((Functor.curry.obj T).flip.obj x.2) α)
      (β := Functor.whiskerLeft ((Functor.curry.obj T).flip.obj x.2) β) fun i => h1 i x.2)
  · let φ : ∀ i, (Functor.curry.obj T).obj (P.obj i) ⋙ F ⟶ (Functor.curry.obj T).obj (P.obj i) ⋙ G :=
      fun i => hQ.lift
        { app := fun j => τ.app (i, j)
          naturality := fun j j' g => by
            simpa [Functor.curry, Functor.curryObj] using τ.naturality (X := (i, j)) (Y := (i, j'))
              (Prod.mkHom (𝟙 i) g) }
    have φapp : ∀ i j, (φ i).app (Q.obj j) = τ.app (i, j) := fun i j => hQ.lift_app _ j
    have φnat : ∀ {i i' : I} (f : i ⟶ i'),
        Functor.whiskerRight ((Functor.curry.obj T).map (P.map f)) F ≫ φ i' =
          φ i ≫ Functor.whiskerRight ((Functor.curry.obj T).map (P.map f)) G := fun {i i'} f =>
      hQ.ext fun j => by
        simp only [NatTrans.comp_app, Functor.whiskerRight_app, φapp]
        simpa [Functor.curry, Functor.curryObj] using τ.naturality (X := (i, j)) (Y := (i', j))
          (Prod.mkHom f (𝟙 j))
    let ψ : ∀ y, (Functor.curry.obj T).flip.obj y ⋙ F ⟶ (Functor.curry.obj T).flip.obj y ⋙ G :=
      fun y => hP.lift
        { app := fun i => (φ i).app y
          naturality := fun i i' f => congrArg (fun t => NatTrans.app t y) (φnat f) }
    have ψapp : ∀ y i, (ψ y).app (P.obj i) = (φ i).app y := fun y i => hP.lift_app _ i
    have ψnat : ∀ {y y' : D} (g : y ⟶ y'),
        Functor.whiskerRight ((Functor.curry.obj T).flip.map g) F ≫ ψ y' =
          ψ y ≫ Functor.whiskerRight ((Functor.curry.obj T).flip.map g) G := fun {y y'} g =>
      hP.ext fun i => by
        simp only [NatTrans.comp_app, Functor.whiskerRight_app, ψapp]
        exact (φ i).naturality g
    let χ : T ⋙ F ⟶ T ⋙ G :=
      { app := fun x => (ψ x.2).app x.1
        naturality := fun x x' f => by
          let a : (T).obj x ⟶ (T).obj (x'.1, x.2) :=
            ((Functor.curry.obj T).flip.obj x.2).map f.1
          let b : (T).obj (x'.1, x.2) ⟶ (T).obj x' :=
            ((Functor.curry.obj T).flip.map f.2).app x'.1
          have e : (T).map f = a ≫ b := by
            have h : f = (show x ⟶ (x'.1, x.2) from Prod.mkHom f.1 (𝟙 x.2)) ≫
                (show (x'.1, x.2) ⟶ x' from Prod.mkHom (𝟙 x'.1) f.2) := by
              exact Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm
            exact (congrArg (T).map h).trans ((T).map_comp _ _)
          have h1 : F.map a ≫ (ψ x.2).app x'.1 = (ψ x.2).app x.1 ≫ G.map a :=
            (ψ x.2).naturality f.1
          have h2 : F.map b ≫ (ψ x'.2).app x'.1 = (ψ x.2).app x'.1 ≫ G.map b :=
            congrArg (fun t => NatTrans.app t x'.1) (ψnat f.2)
          refine ((congrArg (· ≫ (ψ x'.2).app x'.1)
            ((congrArg F.map e).trans (F.map_comp a b))).trans (Category.assoc _ _ _)).trans ?_
          refine ((congrArg (F.map a ≫ ·) h2).trans (Category.assoc _ _ _).symm).trans ?_
          refine ((congrArg (· ≫ G.map b) h1).trans (Category.assoc _ _ _)).trans ?_
          exact congrArg ((ψ x.2).app x.1 ≫ ·) ((congrArg G.map e).trans (G.map_comp a b)).symm }
    refine ⟨hbox.lift χ, ?_⟩
    ext ⟨i, j⟩
    change (hbox.lift χ).app ((T).obj (P.obj i, Q.obj j)) = _
    rw [hbox.lift_app χ (P.obj i, Q.obj j)]
    exact (ψapp (Q.obj j) i).trans (φapp i j)

end TensorCat

namespace TensorCat.DeligneSum

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]

/-- The pure tensors `x ⊠ y` are dense for linear functors. -/
theorem isLinearDense_box : IsLinearDense k (box k C D) := by
  intro E _ _ _ F G _ _ _ _
  have he := FinSum.isLinearDense_embedding k (LinearProduct k C D)
  refine ⟨fun α β h => he.ext fun p => congrArg (fun t => NatTrans.app t (p.1, p.2)) h,
    fun τ => ?_⟩
  have hnat : ∀ {p q : LinearProduct k C D} (t : p ⟶ q),
      (FinSum.embedding _ ⋙ F).map t ≫ τ.app (q.1, q.2) =
        τ.app (p.1, p.2) ≫ (FinSum.embedding _ ⋙ G).map t := by
    intro p q t
    induction t using LinearProduct.hom_induction with
    | homMk f g => exact τ.naturality (Prod.mkHom f g)
    | add s t hs ht =>
      exact ((congrArg (· ≫ τ.app (q.1, q.2)) (FinSum.embedding _ ⋙ F).map_add).trans
        (Preadditive.add_comp _ _ _ _ _ _)).trans ((congrArg₂ (· + ·) hs ht).trans
        ((Preadditive.comp_add _ _ _ _ _ _).symm.trans
          (congrArg (τ.app (p.1, p.2) ≫ ·) (FinSum.embedding _ ⋙ G).map_add.symm)))
  let τ' : FinSum.embedding (LinearProduct k C D) ⋙ F ⟶ FinSum.embedding _ ⋙ G :=
    { app := fun p => τ.app (p.1, p.2), naturality := fun p q t => hnat t }
  exact ⟨he.lift τ', NatTrans.ext (funext fun x =>
    IsLinearDense.lift_app he τ' ((x.1, x.2) : LinearProduct k C D))⟩

variable {k}

/-- The pure tensors of two dense families are dense. -/
theorem isLinearDense_prod {I : Type u₁} [Category.{v'} I] {J : Type u₂} [Category.{v'} J]
    {P : I ⥤ C} {Q : J ⥤ D} (hP : IsLinearDense k P) (hQ : IsLinearDense k Q) :
    IsLinearDense k (P.prod Q ⋙ box k C D) :=
  have : IsBilinearCurried k (Functor.curry.obj (box k C D)) := boxCurried_bilinear k C D
  (isLinearDense_box k).prod hP hQ

end TensorCat.DeligneSum
