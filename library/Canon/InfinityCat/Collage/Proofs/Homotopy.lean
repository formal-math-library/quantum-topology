import Canon.InfinityCat.Collage.Proofs.ConeSpace
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Natural transformations give homotopies of cone spaces

A natural transformation `ν : T₀ ⟶ T₁` of functors `E ⥤ E'` and a map of presheaves
`α : M ⟶ T₁^* M'` give a homotopy between the two maps of cone spaces, for `T₁` with `α` and for
`T₀` with `α` followed by the restriction along `ν`: label the objects of a cone by the ends of the
interval.

## Main definitions and results

* `CoherentNerve.Collage.Cylinder E`: the product of `E` with the ordinal with two elements.
* `CoherentNerve.Collage.coneHomotopy ν α`, with `ι₀_coneHomotopy` and `ι₁_coneHomotopy`.
-/

universe w v u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  SSet

namespace CoherentNerve.Collage

variable {E E' : Type u} [Category.{v} E] [Category.{v} E']
  {M : Eᵒᵖ ⥤ SSet.{v}} {M' : E'ᵒᵖ ⥤ SSet.{v}}

/-- The product of a category with the ordinal with two elements. -/
@[ext]
structure Cylinder (E : Type u) where
  /-- The object of the category. -/
  obj : E
  /-- The end of the interval: `false` for the first, `true` for the last. -/
  side : Bool

namespace Cylinder

/-- A map of the cylinder is a map of the category that does not lower the end. -/
instance category : Category.{v} (Cylinder E) where
  Hom a b := {_f : a.obj ⟶ b.obj // a.side ≤ b.side}
  id a := ⟨𝟙 a.obj, le_rfl⟩
  comp f g := ⟨f.1 ≫ g.1, f.2.trans g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

variable (E) in
/-- The projection to the category. -/
def proj : Cylinder E ⥤ E where
  obj := Cylinder.obj
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

variable (E) in
/-- The inclusion of an end. -/
def incl (s : Bool) : E ⥤ Cylinder E where
  obj a := ⟨a, s⟩
  map f := ⟨f, le_rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable (T₀ T₁ : E ⥤ E') (ν : T₀ ⟶ T₁)

/-- The functor of a natural transformation on objects. -/
def descObj (a : Cylinder E) : E' :=
  match a with
  | ⟨x, false⟩ => T₀.obj x
  | ⟨x, true⟩ => T₁.obj x

/-- The functor of a natural transformation on maps. -/
def descMap {a b : Cylinder E} (f : a ⟶ b) : descObj T₀ T₁ a ⟶ descObj T₀ T₁ b :=
  match a, b, f with
  | ⟨_, false⟩, ⟨_, false⟩, f => T₀.map f.1
  | ⟨x, false⟩, ⟨_, true⟩, f => ν.app x ≫ T₁.map f.1
  | ⟨_, true⟩, ⟨_, true⟩, f => T₁.map f.1
  | ⟨_, true⟩, ⟨_, false⟩, f => (Bool.false_ne_true (f.2 rfl)).elim

variable {T₀ T₁}

/-- The functor on the cylinder given by a natural transformation. -/
def desc : Cylinder E ⥤ E' where
  obj := descObj T₀ T₁
  map f := descMap T₀ T₁ ν f
  map_id := by
    rintro ⟨a, _ | _⟩
    · exact T₀.map_id a
    · exact T₁.map_id a
  map_comp := by
    rintro ⟨a, _ | _⟩ ⟨b, _ | _⟩ ⟨c, _ | _⟩ f g
    · exact T₀.map_comp f.1 g.1
    · show ν.app a ≫ T₁.map (f.1 ≫ g.1) = T₀.map f.1 ≫ ν.app b ≫ T₁.map g.1
      rw [T₁.map_comp, ← Category.assoc, ← ν.naturality, Category.assoc]
    · exact (Bool.false_ne_true (g.2 rfl)).elim
    · show ν.app a ≫ T₁.map (f.1 ≫ g.1) = (ν.app a ≫ T₁.map f.1) ≫ T₁.map g.1
      rw [T₁.map_comp, Category.assoc]
    · exact (Bool.false_ne_true (f.2 rfl)).elim
    · exact (Bool.false_ne_true (f.2 rfl)).elim
    · exact (Bool.false_ne_true (g.2 rfl)).elim
    · exact T₁.map_comp f.1 g.1

/-- The map from the value at any end to the value at the last end. -/
def toEnd (a : Cylinder E) : (desc ν).obj a ⟶ T₁.obj a.obj :=
  match a with
  | ⟨x, false⟩ => ν.app x
  | ⟨x, true⟩ => 𝟙 (T₁.obj x)

theorem toEnd_naturality {a b : Cylinder E} (f : a ⟶ b) :
    (desc ν).map f ≫ toEnd ν b = toEnd ν a ≫ T₁.map f.1 := by
  obtain ⟨a, _ | _⟩ := a <;> obtain ⟨b, _ | _⟩ := b
  · exact ν.naturality f.1
  · exact Category.comp_id _
  · exact (Bool.false_ne_true (f.2 rfl)).elim
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

end Cylinder

section label

variable (M)

/-- An object of the collage with an end of the interval. -/
def label (s : Bool) (X : Collage M) : Collage ((Cylinder.proj E).op ⋙ M) :=
  match X with
  | base a => base ⟨a, s⟩
  | tip => tip

/-- A simplex of maps with the ends of the interval. -/
def labelMap {s s' : Bool} (h : s ≤ s') {X Y : Collage M} {d : SimplexCategoryᵒᵖ}
    (f : (homObj M X Y).obj d) : (homObj _ (label M s X) (label M s' Y)).obj d :=
  match X, Y, f with
  | base _, base _, f => ⟨f, h⟩
  | base _, tip, m => m
  | tip, base _, e => PEmpty.elim e
  | tip, tip, u => u

variable {M}

theorem labelMap_idApp (s : Bool) (X : Collage M) (d : SimplexCategoryᵒᵖ) :
    labelMap M (le_refl s) (idApp X d) = idApp (label M s X) d :=
  match X with
  | base _ => rfl
  | tip => rfl

theorem labelMap_compApp {s s' s'' : Bool} (h : s ≤ s') (h' : s' ≤ s'')
    {X Y Z : Collage M} {d : SimplexCategoryᵒᵖ} (f : (homObj M X Y).obj d)
    (g : (homObj M Y Z).obj d) :
    labelMap M (h.trans h') (compApp f g) = compApp (labelMap M h f) (labelMap M h' g) :=
  match X, Y, Z, f, g with
  | base _, base _, base _, _, _ => rfl
  | base _, base _, tip, _, _ => rfl
  | base _, tip, base _, _, e => PEmpty.elim e
  | base _, tip, tip, _, _ => rfl
  | tip, base _, _, e, _ => PEmpty.elim e
  | tip, tip, base _, _, e => PEmpty.elim e
  | tip, tip, tip, _, _ => rfl

theorem labelMap_map {s s' : Bool} (h : s ≤ s') {X Y : Collage M}
    {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (f : (homObj M X Y).obj d) :
    (homObj _ (label M s X) (label M s' Y)).map θ (labelMap M h f) =
      labelMap M h ((homObj M X Y).map θ f) :=
  match X, Y, f with
  | base _, base _, _ => rfl
  | base _, tip, _ => rfl
  | tip, base _, e => PEmpty.elim e
  | tip, tip, _ => rfl

/-- A simplicial functor to the collage with a monotone labelling of its objects. -/
noncomputable def relabel {J : Type v} [LinearOrder J]
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening J) (Collage M)) (τ : J →o Bool) :
    EnrichedFunctor SSet.{v} (SimplicialThickening J) (Collage ((Cylinder.proj E).op ⋙ M)) where
  obj i := label M (τ i.as) (S.obj i)
  map i j :=
    { app := fun d => ↾fun s => labelMap M (τ.monotone (SimplicialThickening.Path.le (s.obj 0)))
        ((S.map i j).app d s)
      naturality := fun d d' θ => by
        ext s
        exact (congrArg (labelMap M _) (NatTrans.naturality_apply (S.map i j) θ s)).trans
          (labelMap_map _ θ _).symm }
  map_id i := by
    apply (SSet.unitHomEquiv _).injective
    exact (congrArg (labelMap M (le_refl _))
      ((congrArg (fun f : 𝟙_ SSet.{v} ⟶ homObj M (S.obj i) (S.obj i) =>
        SSet.unitHomEquiv _ f) (S.map_id i)).trans
          ((SSet.unitHomEquiv _).apply_symm_apply (idApp (S.obj i) _)))).trans
      ((labelMap_idApp _ _ _).trans ((SSet.unitHomEquiv _).apply_symm_apply _).symm)
  map_comp i j l := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_)
    exact (congrArg (labelMap M _)
      (congrArg (fun f : (SimplicialThickening.mk i.as ⟶[SSet] SimplicialThickening.mk j.as) ⊗
          (SimplicialThickening.mk j.as ⟶[SSet] SimplicialThickening.mk l.as) ⟶
        homObj M (S.obj i) (S.obj l) => f.app d p) (S.map_comp i j l))).trans
      (labelMap_compApp (τ.monotone (SimplicialThickening.Path.le (p.1.obj 0)))
        (τ.monotone (SimplicialThickening.Path.le (p.2.obj 0))) _ _)

/-- The labels of the vertices of a cone given by a simplex of the interval: the tip gets the
last one. -/
def coneLabels {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{w}).obj d) :
    ULift.{v} (Fin (d.unop.len + 1 + 1)) →o Bool where
  toFun i := Fin.lastCases (motive := fun _ => Bool) true
    (fun i => decide (SSet.stdSimplex.asOrderHom t i = 1)) i.down
  monotone' := by
    rintro ⟨i⟩ ⟨j⟩ (hij : i ≤ j)
    dsimp only
    induction j using Fin.lastCases with
    | last => rw [Fin.lastCases_last]; exact Bool.le_true _
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_le.2 (Fin.castSucc_lt_last j))
      | cast i =>
        simp only [Fin.lastCases_castSucc]
        have h := (SSet.stdSimplex.asOrderHom t).monotone (Fin.castSucc_le_castSucc_iff.1 hij)
        revert h
        generalize SSet.stdSimplex.asOrderHom t i = p
        generalize SSet.stdSimplex.asOrderHom t j = q
        fin_cases p <;> fin_cases q <;> decide

theorem isBase_label (s : Bool) (X : Collage M) : IsBase (label M s X) ↔ IsBase X :=
  match X with
  | base _ => Iff.rfl
  | tip => Iff.rfl

theorem label_eq_tip (s : Bool) {X : Collage M} (h : X = tip) : label M s X = tip := by
  subst h
  rfl

variable (M) in
/-- The labelled cones, as simplices of the cone space over the cylinder. -/
noncomputable def cylinderMap :
    (coneSpace M : SSet.{max u v}) ⊗ (Δ[1] : SSet.{max u v}) ⟶ coneSpace ((Cylinder.proj E).op ⋙ M) where
  app d := ↾fun p => ⟨⟨relabel (show EnrichedFunctor SSet.{v} (SimplicialThickening
      (ULift.{v} (Fin (d.unop.len + 1 + 1)))) (Collage M) from p.1.1.1) (coneLabels p.2),
    (eq_ofNerve_zero _).trans (congrArg ((ofNerve _).app (op ⦋0⦌))
      (congrArg nerveEquiv.symm (label_eq_tip _ (tip_of_vertex p.1.1))))⟩,
    fun i => (isBase_label _ _).2 (p.1.2 i)⟩
  naturality d d' g := by
    ext p
    refine Subtype.ext (Subtype.ext ?_)
    refine enrichedFunctor_ext_of_sigma fun i j e s => ?_
    have hl : ∀ k : ULift.{v} (Fin (d'.unop.len + 1 + 1)),
        coneLabels ((Δ[1] : SSet.{max u v}).map g p.2) k =
          coneLabels p.2 (ULift.up.{v} ((SSet.overVertex.extendLast g.unop).toOrderHom k.down)) := by
      rintro ⟨k⟩
      show Fin.lastCases (motive := fun _ => Bool) true _ k = Fin.lastCases (motive := fun _ => Bool) true _ _
      induction k using Fin.lastCases with
      | last => rw [SSet.overVertex.extendLast_last, Fin.lastCases_last, Fin.lastCases_last]
      | cast k =>
        rw [SSet.overVertex.extendLast_castSucc, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
        rfl
    have key : ∀ {s₀ s₀' t₀ t₀' : Bool} (_ : s₀ = s₀') (_ : t₀ = t₀') (h : s₀ ≤ t₀)
        (h' : s₀' ≤ t₀') {X Y : Collage M} (f : (homObj M X Y).obj e),
        (⟨label M s₀ X, label M t₀ Y, labelMap M h f⟩ :
            Σ A B : Collage ((Cylinder.proj E).op ⋙ M), (sHom A B).obj e) =
          ⟨label M s₀' X, label M t₀' Y, labelMap M h' f⟩ := by
      rintro s₀ _ t₀ _ rfl rfl h h' X Y f
      rfl
    exact key (hl i.as) (hl j.as) _ _ _

theorem cylinderMap_end (s : Bool) {d : SimplexCategoryᵒᵖ}
    (σ : (coneSpace M : SSet.{max u v}).obj d) (t : (Δ[1] : SSet.{max u v}).obj d)
    (ht : ∀ i, decide (SSet.stdSimplex.asOrderHom t i = 1) = s) :
    (cylinderMap M).app d (σ, t) =
      (coneMap (Cylinder.incl E s) (M' := (Cylinder.proj E).op ⋙ M) (𝟙 M)).app d σ := by
  refine Subtype.ext (Subtype.ext ?_)
  refine Eq.trans ?_ (coneMap_val _ _ σ).symm
  let S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1 + 1))))
    (Collage M) := σ.1.1
  show relabel S (coneLabels t) =
    S.comp SSet (mapFunctor (Cylinder.incl E s) (M' := (Cylinder.proj E).op ⋙ M) (𝟙 M))
  refine enrichedFunctor_ext_of_sigma fun i j e w => ?_
  have hlast : ∀ k : SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1 + 1))),
      IsBase (S.obj k) → coneLabels t k.as = s := by
    rintro ⟨⟨k⟩⟩ hk
    induction k using Fin.lastCases with
    | last => rw [tip_of_vertex σ.1] at hk; exact hk.elim
    | cast k => exact (Fin.lastCases_castSucc (motive := fun _ => Bool) k).trans (ht k)
  have key : ∀ (s₀ t₀ : Bool) (h : s₀ ≤ t₀) {X Y : Collage M} (_ : IsBase X → s₀ = s)
      (_ : IsBase Y → t₀ = s) (f : (homObj M X Y).obj e),
      (⟨label M s₀ X, label M t₀ Y, labelMap M h f⟩ :
          Σ A B : Collage ((Cylinder.proj E).op ⋙ M), (sHom A B).obj e) =
        ⟨(mapFunctor (Cylinder.incl E s) (M' := (Cylinder.proj E).op ⋙ M) (𝟙 M)).obj X,
          (mapFunctor (Cylinder.incl E s) (M' := (Cylinder.proj E).op ⋙ M) (𝟙 M)).obj Y,
          ((mapFunctor (Cylinder.incl E s) (M' := (Cylinder.proj E).op ⋙ M) (𝟙 M)).map X Y).app e
            f⟩ := by
    rintro s₀ t₀ h (a | _) (b | _) hX hY f
    · obtain rfl := hX trivial
      obtain rfl := hY trivial
      exact congrArg (fun g => (⟨base ⟨a, _⟩, base ⟨b, _⟩, g⟩ :
        Σ A B : Collage ((Cylinder.proj E).op ⋙ M), (sHom A B).obj e))
          (constSimplex_base (M := (Cylinder.proj E).op ⋙ M)
            (⟨f, le_rfl⟩ : (⟨a, _⟩ : Cylinder E) ⟶ ⟨b, _⟩) e).symm
    · obtain rfl := hX trivial
      rfl
    · exact PEmpty.elim f
    · exact congrArg (fun g => (⟨tip, tip, g⟩ :
        Σ A B : Collage ((Cylinder.proj E).op ⋙ M), (sHom A B).obj e)) rfl
  exact key _ _ _ (hlast i) (hlast j) _

end label

section homotopy

variable {T₀ T₁ : E ⥤ E'} (ν : T₀ ⟶ T₁) (α : M ⟶ T₁.op ⋙ M')

/-- The map of presheaves over the functor of a natural transformation. -/
noncomputable def cylinderNatTrans :
    (Cylinder.proj E).op ⋙ M ⟶ (Cylinder.desc ν).op ⋙ M' where
  app a := α.app (op a.unop.obj) ≫ M'.map (Cylinder.toEnd ν a.unop).op
  naturality a b f := by
    have h : M.map f.unop.1.op ≫ α.app (op b.unop.obj) =
        α.app (op a.unop.obj) ≫ M'.map (T₁.map f.unop.1).op := α.naturality f.unop.1.op
    have hn := congrArg (fun g => M'.map g.op) (Cylinder.toEnd_naturality ν f.unop)
    simp only [op_comp, Functor.map_comp] at hn
    show M.map f.unop.1.op ≫ α.app (op b.unop.obj) ≫ M'.map (Cylinder.toEnd ν b.unop).op =
      (α.app (op a.unop.obj) ≫ M'.map (Cylinder.toEnd ν a.unop).op) ≫
        M'.map ((Cylinder.desc ν).map f.unop).op
    rw [← Category.assoc, h, Category.assoc, Category.assoc]
    exact congrArg (α.app (op a.unop.obj) ≫ ·) hn.symm

/-- The homotopy of maps of cone spaces of a natural transformation. -/
noncomputable def coneHomotopy :
    (coneSpace M : SSet.{max u v}) ⊗ (Δ[1] : SSet.{max u v}) ⟶ coneSpace M' :=
  cylinderMap M ≫ coneMap (Cylinder.desc ν) (cylinderNatTrans ν α)

/-- The map of presheaves restricted along a natural transformation. -/
noncomputable def restrictNatTrans : M ⟶ T₀.op ⋙ M' :=
  α ≫ Functor.whiskerRight (NatTrans.op ν) M'

theorem ι₀_coneHomotopy :
    SSet.ι₀ ≫ coneHomotopy ν α = coneMap T₀ (restrictNatTrans ν α) := by
  ext d σ
  exact (congrArg ((coneMap _ _).app d) (cylinderMap_end false σ _ fun _ => rfl)).trans
    (congrArg (fun g : (coneSpace M : SSet.{max u v}) ⟶ coneSpace M' => g.app d σ)
      (coneMap_comp (M' := (Cylinder.proj E).op ⋙ M) (Cylinder.incl E false) (𝟙 M) (Cylinder.desc ν) (cylinderNatTrans ν α)
        T₀ rfl (restrictNatTrans ν α) fun _ => heq_of_eq (Category.id_comp _)))

theorem ι₁_coneHomotopy : SSet.ι₁ ≫ coneHomotopy ν α = coneMap T₁ α := by
  ext d σ
  refine (congrArg ((coneMap _ _).app d) (cylinderMap_end true σ _ fun _ => rfl)).trans
    (congrArg (fun g : (coneSpace M : SSet.{max u v}) ⟶ coneSpace M' => g.app d σ)
      (coneMap_comp (M' := (Cylinder.proj E).op ⋙ M) (Cylinder.incl E true) (𝟙 M) (Cylinder.desc ν) (cylinderNatTrans ν α)
        T₁ rfl α fun a => heq_of_eq ((Category.id_comp _).trans ?_)))
  show α.app (op a) ≫ M'.map (𝟙 (T₁.obj a)).op = α.app (op a)
  exact (congrArg (α.app (op a) ≫ ·) (M'.map_id _)).trans (Category.comp_id _)

end homotopy

end CoherentNerve.Collage
