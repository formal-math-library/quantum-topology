import Canon.Other.Proofs.HigherCategory.SimplicialSpace.WeakEquivalence
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.HomotopyPullback
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.Index
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.EvaluationVertex
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Basic
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Discrete spaces

A constant simplicial set is a Kan complex; maps into it are functions on path components; weak
equivalences are bijective on path components; homotopy fibre products of discrete spaces are
strict fibre products.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace Canon

/-- The discrete simplicial set on a type. -/
abbrev discreteSSet (T : Type u) : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj T

/-- A simplicial set as a simplicial space with discrete levels. -/
abbrev discreteSpace (S : SSet.{u}) : SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
  S ⋙ Functor.const SimplexCategoryᵒᵖ

/-- An `n`-uple simplicial set as an `n`-uple simplicial space with discrete levels. -/
abbrev discreteMultiSpace {n : ℕ} (S : (MultiSimplex n)ᵒᵖ ⥤ Type u) : MultiSimplicialSpace n :=
  S ⋙ Functor.const SimplexCategoryᵒᵖ

/-- A simplicial set placed in the `j`-th of `n` directions, constant in the others, with discrete
levels. -/
abbrev alongCoordinate {n : ℕ} (S : SSet.{u}) (j : Fin n) : MultiSimplicialSpace n :=
  discreteMultiSpace ((Pi.eval (fun _ : Fin n ↦ SimplexCategory) j).op ⋙ S)

/-- The functions from a finite ordinal to a three-element set with at most two values: a
simplicial set in which not every composable pair of edges is filled. -/
def twoValuedFunctions : SSet.{0} where
  obj k := {g : Fin (k.unop.len + 1) → Fin 3 // ∃ c, ∀ i, g i ≠ c}
  map φ := ↾fun g ↦ ⟨g.1 ∘ φ.unop.toOrderHom, g.2.choose, fun i ↦ g.2.choose_spec _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A discrete simplicial set is a Kan complex. -/
instance kanComplex_discreteSSet (T : Type u) : SSet.KanComplex (discreteSSet T) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  have key : ∀ {p q : ℕ} (h : (⦋p⦌ : SimplexCategory) ⟶ ⦋q⦌)
      (g : Δ[q] ⟶ discreteSSet T),
      SSet.yonedaEquiv (SSet.stdSimplex.map h ≫ g) = SSet.yonedaEquiv g := by
    intro p q h g
    obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective g
    rw [Equiv.apply_symm_apply]
    rfl
  let v := fun j hj ↦ SSet.yonedaEquiv (f j hj)
  have hv : ∀ j k hj hk, v j hj = v k hk := by
    intro j k hj hk
    obtain _ | m := n
    · obtain rfl : j = k := by revert hj hk; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
      rfl
    ·
      wlog hjk : j < k generalizing j k
      · rcases (not_lt.1 hjk).eq_or_lt with h | h
        · subst h; rfl
        · exact (this k j hk hj h).symm
      have := congrArg SSet.yonedaEquiv (SSet.horn.isCompatible_iff f |>.1 hf j k hj hk hjk)
      exact ((key (SimplexCategory.δ _) _).symm.trans this).trans (key _ _)
  obtain ⟨j₀, hj₀⟩ := exists_ne i
  refine ⟨SSet.yonedaEquiv.symm (v j₀ hj₀), fun j hj ↦ ?_⟩
  apply SSet.yonedaEquiv.injective
  exact ((key (SimplexCategory.δ j) _).trans (Equiv.apply_symm_apply _ _)).trans (hv j₀ j hj₀ hj)

/-- The interval is not a Kan complex. -/
theorem not_kanComplex_interval : ¬ SSet.KanComplex (Δ[1] : SSet.{u}) := by
  intro hK
  rw [SSet.KanComplex.iff] at hK
  let idEdge : Δ[1] ⟶ (Δ[1] : SSet.{u}) := 𝟙 _
  let constEdge : Δ[1] ⟶ (Δ[1] : SSet.{u}) := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  obtain ⟨φ, hφ⟩ := hK (n := 1) (i := 0) (fun j _ ↦ if j = 2 then idEdge else constEdge) (by
    rw [SSet.horn.isCompatible_iff]
    intro j k hj hk hjk
    obtain ⟨rfl, rfl⟩ : j = 1 ∧ k = 2 := by
      revert hj hk hjk; revert j k; decide
    exact SSet.yonedaEquiv.injective (SSet.stdSimplex.objEquiv.injective
      (by ext i; fin_cases i; rfl)))
  let v : Fin 3 →o Fin 2 := SSet.stdSimplex.asOrderHom (SSet.yonedaEquiv φ)
  have key : ∀ (j : Fin 3) (hj : j ≠ 0) (i : Fin 2),
      v (j.succAbove i) = SSet.stdSimplex.asOrderHom
        (SSet.yonedaEquiv (if j = 2 then idEdge else constEdge)) i := fun j hj i ↦ by
    rw [← hφ j hj]
    exact (congrArg (fun y ↦ SSet.stdSimplex.asOrderHom y i)
      (SSet.stdSimplex.yonedaEquiv_δ_comp _ _)).symm
  have e₁ : v 1 = 1 := key 2 (by decide) 1
  have e₂ : v 2 = 0 := key 1 (by decide) 1
  have := v.monotone (show (1 : Fin 3) ≤ 2 by decide)
  rw [e₁, e₂] at this
  exact absurd this (by decide)

/-- The zeroth vertex of a simplex. -/
def firstVertex {X : SSet.{u}} {a : SimplexCategoryᵒᵖ} (x : X.obj a) : X _⦋0⦌ :=
  X.map (SimplexCategory.const ⦋0⦌ a.unop 0).op x

/-- All vertices of a simplex lie in one component. -/
theorem π₀_mk_vertex {X : SSet.{u}} {a : SimplexCategoryᵒᵖ} (x : X.obj a)
    (j : (⦋0⦌ : SimplexCategory) ⟶ a.unop) :
    SSet.π₀.mk (X.map j.op x) = SSet.π₀.mk (firstVertex x) := by
  induction a using Opposite.rec with | _ a =>
  induction a using SimplexCategory.rec with | _ m =>
  refine (SSet.π₀.sound (SSet.Edge.mk
    (X.map (SimplexCategory.mkOfLe (n := m) 0 (j.toOrderHom 0) (Fin.zero_le _)).op x) ?_ ?_)).symm
  · rw [firstVertex, SimplicialObject.δ_def, ← Functor.map_comp_apply, ← op_comp]
    refine congrArg (fun h : (⦋0⦌ : SimplexCategory) ⟶ ⦋m⦌ ↦ X.map h.op x) ?_
    ext i; fin_cases i; rfl
  · rw [SimplicialObject.δ_def, ← Functor.map_comp_apply, ← op_comp]
    refine congrArg (fun h : (⦋0⦌ : SimplexCategory) ⟶ ⦋m⦌ ↦ X.map h.op x) ?_
    ext i; fin_cases i; rfl

/-- The map to a discrete space given by a function on path components. -/
def toDiscrete {X : SSet.{u}} {T : Type u} (φ : SSet.π₀ X → T) : X ⟶ discreteSSet T where
  app a := ↾fun x ↦ φ (SSet.π₀.mk (firstVertex x))
  naturality a b g := by
    ext x
    change φ (SSet.π₀.mk (firstVertex (X.map g x))) = φ (SSet.π₀.mk (firstVertex x))
    congr 1
    conv_lhs => rw [firstVertex, ← Functor.map_comp_apply]
    exact π₀_mk_vertex x (SimplexCategory.const _ _ 0 ≫ g.unop)

theorem toDiscrete_app_zero {X : SSet.{u}} {T : Type u} (φ : SSet.π₀ X → T) (x : X _⦋0⦌) :
    (toDiscrete φ).app _ x = φ (SSet.π₀.mk x) := by
  change φ (SSet.π₀.mk _) = _
  rw [firstVertex, Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]
  simp

/-- Points of a discrete space in one component are equal. -/
theorem eq_of_π₀_mk_eq {T : Type u} {x y : (discreteSSet T) _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) : x = y := by
  have := congrArg (SSet.π₀.lift (X := discreteSSet T) (fun t ↦ t)
    (fun _ _ e ↦ e.src_eq.symm.trans e.tgt_eq)) h
  simpa using this

theorem evalVertex_ihomVertex {A Z : SSet.{u}} (u : A ⟶ Z) (x : A _⦋0⦌) :
    (evalVertex x Z).app _ (ihomVertex u) = u.app _ x := by
  have h : MonoidalClosed.curry (CartesianMonoidalCategory.fst A Δ[0] ≫ u) ≫
      CartesianMonoidalCategory.lift (SSet.const x) (𝟙 _) =
      CartesianMonoidalCategory.lift (SSet.const x) (𝟙 _) ≫
        A ◁ MonoidalClosed.curry (CartesianMonoidalCategory.fst A Δ[0] ≫ u) := by
    ext <;> simp
  rw [ihomVertex, ← SSet.yonedaEquiv_comp, evalVertex, ← Category.assoc, h, Category.assoc,
    MonoidalClosed.whiskerLeft_curry_ihom_ev_app, ← Category.assoc,
    CartesianMonoidalCategory.lift_fst, SSet.const_comp, SSet.yonedaEquiv_const]

theorem evalVertex_eq_of_π₀_mk_eq {A : SSet.{u}} {T : Type u}
    {v w : ((ihom A).obj (discreteSSet T)) _⦋0⦌} (h : SSet.π₀.mk v = SSet.π₀.mk w)
    (x : A _⦋0⦌) : (evalVertex x _).app _ v = (evalVertex x _).app _ w :=
  eq_of_π₀_mk_eq (by rw [← SSet.mapπ₀_mk, h, SSet.mapπ₀_mk])

/-- A weak equivalence is bijective on path components. -/
theorem IsWeakEquivalence.bijective_mapπ₀ {A B : SSet.{u}} {f : A ⟶ B}
    (hf : IsWeakEquivalence f) : Function.Bijective (SSet.mapπ₀ f) := by
  refine ⟨fun c c' h ↦ ?_, fun c ↦ ?_⟩
  · induction c with | mk x =>
    induction c' with | mk x' =>
    by_contra hne
    let u : A ⟶ discreteSSet (ULift.{u} Prop) := toDiscrete fun d ↦ ⟨d = SSet.π₀.mk x⟩
    obtain ⟨d, hd⟩ := (hf _ (kanComplex_discreteSSet (ULift.{u} Prop))).2
        (SSet.π₀.mk (ihomVertex u))
    induction d with | mk v =>
    obtain ⟨w, rfl⟩ := ihomVertex_surjective v
    have key : ∀ z, w.app _ (f.app _ z) = u.app _ z := fun z ↦ by
      have := evalVertex_eq_of_π₀_mk_eq (by simpa using hd) z
      rwa [← NatTrans.comp_app_apply, pre_evalVertex, evalVertex_ihomVertex,
        evalVertex_ihomVertex] at this
    have hw : w.app _ (f.app _ x) = w.app _ (f.app _ x') :=
      eq_of_π₀_mk_eq (by
        rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk w]
        exact congrArg _ (by simpa using h))
    rw [key, key, toDiscrete_app_zero, toDiscrete_app_zero] at hw
    exact hne ((Eq.mp (congrArg ULift.down hw) rfl : SSet.π₀.mk x' = SSet.π₀.mk x)).symm
  · induction c with | mk y =>
    by_contra hne
    push Not at hne
    let u₁ : B ⟶ discreteSSet (ULift.{u} Prop) := toDiscrete fun d ↦ ⟨d = SSet.π₀.mk y⟩
    let u₂ : B ⟶ discreteSSet (ULift.{u} Prop) := toDiscrete fun _ ↦ ⟨False⟩
    have hu : f ≫ u₁ = f ≫ u₂ := by
      ext a z
      refine ULift.ext _ _ ?_
      change (SSet.π₀.mk _ = _) = False
      simp only [eq_iff_iff, iff_false]
      change ¬ SSet.π₀.mk (B.map _ (f.app a z)) = _
      rw [← NatTrans.naturality_apply, ← SSet.mapπ₀_mk]
      exact hne _
    have := (hf _ (kanComplex_discreteSSet (ULift.{u} Prop))).1
      (show SSet.mapπ₀ _ (SSet.π₀.mk (ihomVertex u₁)) = SSet.mapπ₀ _ (SSet.π₀.mk (ihomVertex u₂))
        by rw [mapπ₀_pre_ihomVertex, mapπ₀_pre_ihomVertex, hu])
    have := evalVertex_eq_of_π₀_mk_eq this y
    rw [evalVertex_ihomVertex, evalVertex_ihomVertex,
      toDiscrete_app_zero, toDiscrete_app_zero] at this
    exact Eq.mp (congrArg ULift.down this) rfl

/-- A map from a product with an interval to a discrete space is fixed by its two ends. -/
theorem hom_ext_ends {T : Type u} {l : SimplexCategory}
    {φ ψ : SSet.stdSimplex.obj l ⊗ Δ[1] ⟶ discreteSSet T}
    (h₀ : SSet.ι₀ ≫ φ = SSet.ι₀ ≫ ψ) (h₁ : SSet.ι₁ ≫ φ = SSet.ι₁ ≫ ψ) : φ = ψ := by
  apply SSet.hom_ext
  intro a
  ext z
  have hv : ∀ χ : SSet.stdSimplex.obj l ⊗ Δ[1] ⟶ discreteSSet T,
      χ.app a z = χ.app _ (firstVertex z) := fun χ ↦
    (NatTrans.naturality_apply χ (SimplexCategory.const ⦋0⦌ a.unop 0).op z).symm
  refine (hv φ).trans (Eq.trans ?_ (hv ψ).symm)
  obtain ⟨⟨u, t⟩, huv⟩ :
      ∃ v : (SSet.stdSimplex.obj l ⊗ Δ[1]) _⦋0⦌, v = firstVertex z := ⟨_, rfl⟩
  rw [← huv]
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective t
  fin_cases i
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋0⦌)) u
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) u

section Square

variable {A B C D : Type u}

/-- The map of discrete spaces given by a function. -/
abbrev discreteMap (f : A → B) : discreteSSet A ⟶ discreteSSet B :=
  (Functor.const SimplexCategoryᵒᵖ).map (↾f)

variable {f : discreteSSet A ⟶ discreteSSet C} {g : discreteSSet B ⟶ discreteSSet C}
  {p : discreteSSet D ⟶ discreteSSet A} {q : discreteSSet D ⟶ discreteSSet B}

/-- A map of discrete spaces is the same at every level. -/
theorem discreteHom_app (f : discreteSSet A ⟶ discreteSSet B) (l : SimplexCategoryᵒᵖ) (a : A) :
    f.app l a = f.app (op ⦋0⦌) a :=
  (NatTrans.naturality_apply f (SimplexCategory.const ⦋0⦌ l.unop 0).op a).symm

theorem HomotopyFiberProductSimplex.eq_ends {l : SimplexCategoryᵒᵖ}
    (s : HomotopyFiberProductSimplex f g l) : f.app l s.fst = g.app l s.snd := by
  obtain ⟨u⟩ : Nonempty ((SSet.stdSimplex.obj l.unop : SSet.{u}) _⦋0⦌) :=
    ⟨SSet.stdSimplex.obj₀Equiv.symm 0⟩
  have h : ∀ (c : C) (v : (SSet.stdSimplex.obj l.unop : SSet.{u}) _⦋0⦌),
      ((SSet.yonedaEquiv (X := discreteSSet C) (n := l.unop)).symm c).app _ v = c := fun c v ↦ rfl
  have h₀ := ConcreteCategory.congr_hom (NatTrans.congr_app s.path_zero (op ⦋0⦌)) u
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app s.path_one (op ⦋0⦌)) u
  rw [NatTrans.comp_app_apply, h] at h₀ h₁
  rw [← h₀, ← h₁]
  let z : (SSet.stdSimplex.obj l.unop ⊗ Δ[1]) _⦋1⦌ :=
    ((SSet.stdSimplex.obj l.unop).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op u,
      SSet.stdSimplex.objEquiv.symm (𝟙 _))
  have hz : ∀ i : Fin 2, s.path.app (op ⦋1⦌) z =
      s.path.app (op ⦋0⦌) ((u, SSet.stdSimplex.obj₀Equiv.symm i) :
        (SSet.stdSimplex.obj l.unop ⊗ Δ[1]) _⦋0⦌) := fun i ↦ by
    refine (NatTrans.naturality_apply s.path (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op z).symm.trans
      (congrArg _ (Prod.ext ?_ ?_))
    · change (SSet.stdSimplex.obj l.unop).map _ ((SSet.stdSimplex.obj l.unop).map _ u) = u
      rw [← Functor.map_comp_apply, ← op_comp, Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋1⦌ i ≫
        SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 _)]
      simp
    · exact SSet.stdSimplex.objEquiv.injective (by ext j; fin_cases j; rfl)
  exact (hz 0).symm.trans (hz 1)

/-- A strict pullback square of discrete spaces is a homotopy pullback square. -/
theorem isHomotopyPullback_discrete (w : p ≫ f = q ≫ g)
    (h : ∀ a b, f.app (op ⦋0⦌) a = g.app (op ⦋0⦌) b →
      ∃! d, p.app (op ⦋0⦌) d = a ∧ q.app (op ⦋0⦌) d = b) :
    IsHomotopyPullback p q w := by
  have : IsIso (homotopyFiberProduct.lift p q w) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro l
    rw [isIso_iff_bijective]
    refine ⟨fun d d' hd ↦ ?_, fun s ↦ ?_⟩
    · have h₁ : p.app l d = p.app l d' := congrArg HomotopyFiberProductSimplex.fst hd
      have h₂ : q.app l d = q.app l d' := congrArg HomotopyFiberProductSimplex.snd hd
      rw [discreteHom_app p] at h₁
      rw [discreteHom_app q] at h₂
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋0⦌)) d'
      rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at e
      exact (h _ _ e).unique ⟨h₁.trans (discreteHom_app p l d'), h₂.trans (discreteHom_app q l d')⟩
        ⟨rfl, rfl⟩
    · have e := s.eq_ends
      rw [discreteHom_app f, discreteHom_app g] at e
      obtain ⟨d, ⟨h₁, h₂⟩, -⟩ := h _ _ e
      refine ⟨d, HomotopyFiberProductSimplex.ext ((discreteHom_app p l d).trans h₁)
        ((discreteHom_app q l d).trans h₂) (hom_ext_ends ?_ ?_)⟩
      · refine (HomotopyFiberProductSimplex.path_zero _).trans (Eq.trans ?_ s.path_zero.symm)
        exact congrArg (fun x ↦ SSet.yonedaEquiv.symm (f.app l x))
          ((discreteHom_app p l d).trans h₁)
      · refine (HomotopyFiberProductSimplex.path_one _).trans (Eq.trans ?_ s.path_one.symm)
        exact congrArg (fun x ↦ SSet.yonedaEquiv.symm (g.app l x))
          ((discreteHom_app q l d).trans h₂)
  exact IsWeakEquivalence.of_isIso _

/-- A homotopy pullback square of discrete spaces hits every compatible pair. -/
theorem IsHomotopyPullback.exists_discrete {w : p ≫ f = q ≫ g}
    (hw : IsHomotopyPullback p q w) {a : A} {b : B}
    (hab : f.app (op ⦋0⦌) a = g.app (op ⦋0⦌) b) :
    ∃ d, p.app (op ⦋0⦌) d = a ∧ q.app (op ⦋0⦌) d = b := by
  let s : HomotopyFiberProductSimplex f g (op ⦋0⦌) :=
    { fst := a
      snd := b
      path := CartesianMonoidalCategory.fst _ _ ≫ SSet.yonedaEquiv.symm (f.app _ a)
      path_zero := rfl
      path_one := by simp [hab] }
  obtain ⟨c, hc⟩ := hw.bijective_mapπ₀.2 (SSet.π₀.mk (X := homotopyFiberProduct f g) s)
  obtain ⟨d, rfl⟩ := c.mk_surjective
  have key := congrArg (SSet.π₀.lift (X := homotopyFiberProduct f g)
    (fun s ↦ (s.fst, s.snd)) (fun s₀ s₁ e ↦ by
      refine (congrArg (fun z : HomotopyFiberProductSimplex f g (op ⦋0⦌) ↦ (z.fst, z.snd))
        e.src_eq).symm.trans (Eq.trans ?_
          (congrArg (fun z : HomotopyFiberProductSimplex f g (op ⦋0⦌) ↦ (z.fst, z.snd)) e.tgt_eq))
      rfl)) hc
  rw [SSet.mapπ₀_mk, SSet.π₀.lift_mk] at key
  replace key := key.trans (SSet.π₀.lift_mk _ _ _)
  exact ⟨d, congrArg Prod.fst key, congrArg Prod.snd key⟩

end Square

/-- A map from a discrete space to a product of discrete spaces is a weak equivalence when its
components are jointly bijective. -/
theorem isWeakEquivalence_piLift {A : Type u} {ι : Type} {B : ι → Type u}
    (φ : ∀ β, discreteSSet A ⟶ discreteSSet (B β))
    (h : Function.Bijective fun (a : A) β ↦ (φ β).app (op ⦋0⦌) a) :
    IsWeakEquivalence (Limits.Pi.lift φ) := by
  let e := Equiv.ofBijective _ h
  let ψ : (∏ᶜ fun β ↦ discreteSSet (B β)) ⟶ discreteSSet A :=
    { app := fun a ↦ ↾fun x ↦ e.symm fun β ↦
        (Limits.Pi.π (fun β ↦ discreteSSet (B β)) β).app a x
      naturality := fun a b g ↦ by
        ext x
        refine congrArg e.symm (funext fun β ↦ ?_)
        exact NatTrans.naturality_apply (Limits.Pi.π (fun β ↦ discreteSSet (B β)) β) g x }
  have hπ : ∀ β a x, (Limits.Pi.π (fun β ↦ discreteSSet (B β)) β).app a
      ((Limits.Pi.lift φ).app a x) = (φ β).app a x := fun β a x ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (Limits.Pi.lift_π φ β) a) x
  have : IsIso (Limits.Pi.lift φ) := by
    refine ⟨ψ, ?_, ?_⟩
    · apply SSet.hom_ext
      intro a
      ext x
      refine e.injective ((e.apply_symm_apply _).trans (funext fun β ↦ ?_))
      exact (hπ β a x).trans (discreteHom_app _ a x)
    · refine Limits.Pi.hom_ext _ _ fun β ↦ SSet.hom_ext fun a ↦ ?_
      ext x
      refine (hπ β a _).trans ((discreteHom_app _ a _).trans ?_)
      exact congrFun (e.apply_symm_apply fun β ↦
        (Limits.Pi.π (fun β ↦ discreteSSet (B β)) β).app a x) β
  exact IsWeakEquivalence.of_isIso _

end Canon
