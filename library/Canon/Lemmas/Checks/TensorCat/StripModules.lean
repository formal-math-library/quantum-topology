/-
Boundary excitations as modules over the strips between chosen simple labels.
-/
import Canon.TensorCat.GappedBoundary.Excitation
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Boundary excitations as modules over the algebra of boundary strips

The strips between chosen simple labels `X j` of the bulk and `Y ρ` of the boundary span the algebra
`A = ⨁ Hom(Y γ, X j ⊙ Y ρ) ⊗ Hom(X j ⊙ Y σ, Y τ)`, in which two strips are multiplied by resolving
the string `X i ⊗ X j` of the stacked strip into simple ones.  The excitations of
`TensorCat.BoundaryExcitation`, written over all labels, are the finite-dimensional modules over
this algebra: `isEquivalence_restriction`.
-/

universe w v u v₂ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat

namespace Checks.StripModules

/-! ### Chosen simple labels -/

section Labels

variable {k : Type w} [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  {ι : Type*} {S : ι → D}

/-- Morphisms `q x : a ⟶ S (c x)` and `p x : S (c x) ⟶ a` with `∑ x, q x ≫ p x = 𝟙 a`. -/
structure Resolution (S : ι → D) (a : D) where
  /-- The number of terms. -/
  n : ℕ
  /-- The labels passed through. -/
  c : Fin n → ι
  /-- The morphisms to the labels. -/
  q : ∀ x, a ⟶ S (c x)
  /-- The morphisms from the labels. -/
  p : ∀ x, S (c x) ⟶ a
  sum_eq : ∑ x, q x ≫ p x = 𝟙 a

variable (k S) in
/-- The objects `S i` have only the evident morphisms between them, and every object resolves into
them. -/
structure IsLabelling : Prop where
  schur : ∀ {i j} (h : S i ⟶ S j), h = 0 ∨
    ∃ (e : i = j) (r : k), h = r • eqToHom (congrArg S e)
  resolution : ∀ a, Nonempty (Resolution S a)

/-- Chosen representatives of the simple objects of a semisimple category are a labelling. -/
theorem isLabelling_of_simple [IsAlgClosed k] [IsLocallyFinite k D] [IsSemisimple D]
    (hS : ∀ i, Simple (S i)) (h : ∀ s : D, Simple s → ∃! i, Nonempty (s ≅ S i)) :
    IsLabelling k S where
  schur {i j} f := by
    obtain ⟨_, rfl⟩ := IsLocallyFinite.abelian k (C := D)
    have := hS i
    have := hS j
    by_cases hf : f = 0
    · exact .inl hf
    have := isIso_of_hom_simple hf
    obtain rfl := (h _ (hS i)).unique ⟨Iso.refl _⟩ ⟨asIso f⟩
    have := IsLocallyFinite.finite_hom (k := k) (S i) (S i)
    obtain ⟨r, hr⟩ := endomorphism_simple_eq_smul_id k f
    exact .inr ⟨rfl, r, hr.symm⟩
  resolution a := by
    obtain ⟨n, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject a
    choose c hc _ using fun x => h _ (hT x)
    refine ⟨⟨n, c, fun x => e.hom ≫ b.π x ≫ (hc x).some.hom,
      fun x => (hc x).some.inv ≫ b.ι x ≫ e.inv, ?_⟩⟩
    have h1 := Limits.IsBilimit.total hb
    calc _ = e.hom ≫ (∑ x, b.π x ≫ b.ι x) ≫ e.inv := by
          simp [Preadditive.comp_sum, Preadditive.sum_comp]
      _ = 𝟙 a := by rw [h1, Category.id_comp, e.hom_inv_id]

/-- A resolution of `a`. -/
noncomputable def IsLabelling.res (hS : IsLabelling k S) (a : D) : Resolution S a :=
  (hS.resolution a).some

variable {V : Type*} [AddCommGroup V] [Module k V] {a b : D}

/-- A bilinear expression in a morphism to `a` and one from `b` may be resolved. -/
theorem Resolution.sum_sum {κ : Type*} {T : κ → D} {m n : D} (A : Resolution S a)
    (B : Resolution T b) (P : (m ⟶ a) →ₗ[k] (b ⟶ n) →ₗ[k] V) (p : m ⟶ a) (q : b ⟶ n) :
    ∑ c, ∑ d, P (p ≫ A.q c ≫ A.p c) ((B.q d ≫ B.p d) ≫ q) = P p q := by
  rw [Finset.sum_comm]
  simp only [← map_sum, ← LinearMap.sum_apply, ← Preadditive.comp_sum, ← Preadditive.sum_comp]
  rw [A.sum_eq, B.sum_eq, Category.comp_id, Category.id_comp]

/-- A morphism between two labels moves from one factor to the other. -/
theorem IsLabelling.slide (hS : IsLabelling k S)
    (P : ∀ i, (a ⟶ S i) →ₗ[k] (S i ⟶ b) →ₗ[k] V) {i j : ι} (u : a ⟶ S i) (h : S i ⟶ S j)
    (v : S j ⟶ b) : P j (u ≫ h) v = P i u (h ≫ v) := by
  rcases hS.schur h with rfl | ⟨rfl, r, rfl⟩ <;> simp

/-- A sum over labels depends only on the sum of the composites. -/
theorem IsLabelling.sum_eq_sum (hS : IsLabelling k S)
    (P : ∀ i, (a ⟶ S i) →ₗ[k] (S i ⟶ b) →ₗ[k] V) {X X' : Type} [Fintype X] [Fintype X']
    {c : X → ι} {q : ∀ x, a ⟶ S (c x)} {p : ∀ x, S (c x) ⟶ b} {c' : X' → ι}
    {q' : ∀ x, a ⟶ S (c' x)} {p' : ∀ x, S (c' x) ⟶ b}
    (h : ∑ x, q x ≫ p x = ∑ x, q' x ≫ p' x) :
    ∑ x, P _ (q x) (p x) = ∑ x, P _ (q' x) (p' x) := by
  have key : ∀ {X : Type} [Fintype X] {c : X → ι} (q : ∀ x, a ⟶ S (c x)) (p : ∀ x, S (c x) ⟶ b),
      ∑ x, P _ (q x) (p x) = ∑ y, P _ ((∑ x, q x ≫ p x) ≫ (hS.res b).q y) ((hS.res b).p y) := by
    intro X _ c q p
    simp only [Preadditive.sum_comp, map_sum, LinearMap.sum_apply, Category.assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : p x = ∑ y, (p x ≫ (hS.res b).q y) ≫ (hS.res b).p y := by
      simp only [Category.assoc, ← Preadditive.comp_sum, (hS.res b).sum_eq, Category.comp_id]
    conv_lhs => rw [h1, map_sum]
    exact Finset.sum_congr rfl fun y _ => (hS.slide P _ _ _).symm
  rw [key q p, key q' p', h]

variable (hS : IsLabelling k S)
include hS

/-- A morphism as a sum over labels, resolved at its source. -/
theorem IsLabelling.sum_res_comp (f : a ⟶ b) :
    ∑ x, (hS.res a).q x ≫ (hS.res a).p x ≫ f = f := by
  simp only [← Category.assoc, ← Preadditive.sum_comp, (hS.res a).sum_eq, Category.id_comp]

/-- A morphism as a sum over labels, resolved at its target. -/
theorem IsLabelling.sum_comp_res (f : a ⟶ b) :
    ∑ x, (f ≫ (hS.res b).q x) ≫ (hS.res b).p x = f := by
  simp only [Category.assoc, ← Preadditive.comp_sum, (hS.res b).sum_eq, Category.comp_id]

end Labels

/-- The two outer sums of a fourfold sum may change places with the two inner ones. -/
theorem sum_comm₄ {A B A' B' V : Type*} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [AddCommMonoid V] (F : A → B → A' → B' → V) :
    ∑ c, ∑ d, ∑ c', ∑ d', F c d c' d' = ∑ c', ∑ d', ∑ c, ∑ d, F c d c' d' := by
  simpa only [Fintype.sum_prod_type] using Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (x : A × B) (y : A' × B') => F x.1 x.2 y.1 y.2)

/-! ### Stacked strips -/

section Stack

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] {x x' y y' : C} {a b : M}

/-- Morphisms of the two strings of stacked strips may be applied one string at a time. -/
@[reassoc]
theorem stack_inv (f : x ⟶ x') (g : y ⟶ y') (u : b ⟶ y ⊙ₗ a) :
    x ⊴ₗ u ≫ (αₗ x y a).inv ≫ (f ⊗ₘ g) ⊵ₗ a =
      f ⊵ₗ b ≫ x' ⊴ₗ (u ≫ g ⊵ₗ a) ≫ (αₗ x' y' a).inv := by
  rw [← actionHom_id (f ⊗ₘ g), ← actionAssocIso_inv_naturality, actionHom_id, actionHom_def,
    Category.assoc, action_exchange_assoc, actionHomRight_comp, Category.assoc]

/-- The same for the other halves of the strips. -/
@[reassoc]
theorem stack_hom (f : x ⟶ x') (g : y ⟶ y') (v : y' ⊙ₗ a ⟶ b) :
    (f ⊗ₘ g) ⊵ₗ a ≫ (αₗ x' y' a).hom ≫ x' ⊴ₗ v =
      (αₗ x y a).hom ≫ x ⊴ₗ (g ⊵ₗ a ≫ v) ≫ f ⊵ₗ b := by
  rw [← actionHom_id (f ⊗ₘ g), actionAssocIso_hom_naturality_assoc, actionHom_id, actionHom_def',
    Category.assoc, ← action_exchange, actionHomRight_comp, Category.assoc]

/-- In an excitation, a strip on top of another one is the stacked strip. -/
theorem strip_strip {k : Type w} [Field k] [Preadditive M] [Linear k M]
    (F : BoundaryExcitation k C M) (x y : C) {a b a' b' a'' b'' : M}
    (u : a' ⟶ y ⊙ₗ a) (v : y ⊙ₗ b ⟶ b') (u' : a'' ⟶ x ⊙ₗ a') (v' : x ⊙ₗ b' ⟶ b'')
    (e : F.obj a b) :
    F.mapRight _ v' (F.mapLeft _ u' (F.strip x _ _ (F.mapRight _ v (F.mapLeft _ u
      (F.strip y a b e))))) = F.mapRight _ ((αₗ x y b).hom ≫ x ⊴ₗ v ≫ v')
        (F.mapLeft _ (u' ≫ x ⊴ₗ u ≫ (αₗ x y a).inv) (F.strip (x ⊗ y) a b e)) := by
  simp only [F.strip_tensor, F.strip_mapRight, F.strip_mapLeft, F.mapRight_mapLeft,
    ← F.mapLeft_comp, ← F.mapRight_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id_assoc]

/-- A morphism of excitations that is bijective on states is an isomorphism. -/
theorem isIso_of_bijective {k : Type w} [Field k] [Preadditive M] [Linear k M]
    {F F' : BoundaryExcitation k C M} (f : F ⟶ F') (h : ∀ a b, Function.Bijective (f.app a b)) :
    IsIso f := by
  let e a b := LinearEquiv.ofBijective _ (h a b)
  refine ⟨⟨fun a b => (e a b).symm, fun b g x => (e _ _).injective ?_,
      fun a _ _ g x => (e _ _).injective ?_, fun y a b x => (e _ _).injective ?_⟩,
    BoundaryExcitation.Hom.ext (funext₂ fun a b => LinearMap.ext (e a b).symm_apply_apply),
    BoundaryExcitation.Hom.ext (funext₂ fun a b => LinearMap.ext (e a b).apply_symm_apply)⟩
  · refine ((e _ _).apply_symm_apply _).trans (.trans ?_ (f.mapLeft_app b g _).symm)
    exact congrArg (F'.mapLeft b g) ((e _ _).apply_symm_apply x).symm
  · refine ((e _ _).apply_symm_apply _).trans (.trans ?_ (f.mapRight_app a g _).symm)
    exact congrArg (F'.mapRight a g) ((e _ _).apply_symm_apply x).symm
  · refine ((e _ _).apply_symm_apply _).trans (.trans ?_ (f.strip_app y a b _).symm)
    exact congrArg (F'.strip y a b) ((e _ _).apply_symm_apply x).symm

end Stack

/-! ### Modules over the strips between simple labels -/

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] {J Λ : Type} {X : J → C} {Y : Λ → M}

variable (k X Y) in
/-- A finite-dimensional module over the algebra
`A = ⨁ Hom(Y γ, X j ⊙ Y ρ) ⊗ Hom(X j ⊙ Y σ, Y τ)` of the boundary strips between the chosen simple
labels.  The product of two strips is the stacked strip, in which the string `X i ⊗ X j` is
resolved into simple ones, and the unit is made of the empty strips. -/
structure StripModule where
  /-- The states between two labels. -/
  obj : Λ → Λ → ModuleCat.{v₂} k
  finite : ∀ ρ σ, Module.Finite k (obj ρ σ)
  /-- The action of a strip. -/
  act (j : J) {ρ σ γ τ : Λ} : (Y γ ⟶ X j ⊙ₗ Y ρ) →ₗ[k] (X j ⊙ₗ Y σ ⟶ Y τ) →ₗ[k]
    obj ρ σ →ₗ[k] obj γ τ
  act_unit (ρ σ : Λ) (x : obj ρ σ) (R : Resolution X (𝟙_ C)) :
    ∑ y, act (R.c y) ((λₗ (Y ρ)).inv ≫ R.q y ⊵ₗ Y ρ) (R.p y ⊵ₗ Y σ ≫ (λₗ (Y σ)).hom) x = x
  act_act {i j : J} {ρ σ γ τ γ' τ' : Λ} (u : Y γ ⟶ X j ⊙ₗ Y ρ) (v : X j ⊙ₗ Y σ ⟶ Y τ)
    (u' : Y γ' ⟶ X i ⊙ₗ Y γ) (v' : X i ⊙ₗ Y τ ⟶ Y τ') (x : obj ρ σ) (R : Resolution X (X i ⊗ X j)) :
    act i u' v' (act j u v x) =
      ∑ y, act (R.c y) (u' ≫ X i ⊴ₗ u ≫ (αₗ _ _ _).inv ≫ R.q y ⊵ₗ Y ρ)
        (R.p y ⊵ₗ Y σ ≫ (αₗ _ _ _).hom ≫ X i ⊴ₗ v ≫ v') x

namespace StripModule

/-- A homomorphism of modules over the strips. -/
@[ext]
structure Hom (E E' : StripModule k X Y) where
  /-- The map on the states between two labels. -/
  app (ρ σ : Λ) : E.obj ρ σ →ₗ[k] E'.obj ρ σ
  app_act (j : J) {ρ σ γ τ : Λ} (u : Y γ ⟶ X j ⊙ₗ Y ρ) (v : X j ⊙ₗ Y σ ⟶ Y τ) (x : E.obj ρ σ) :
    app γ τ (E.act j u v x) = E'.act j u v (app ρ σ x)

/-- The category of modules over the strips. -/
instance : Category (StripModule k X Y) where
  Hom := Hom
  id E := ⟨fun _ _ => LinearMap.id, fun _ _ _ _ _ _ _ _ => rfl⟩
  comp f g := ⟨fun ρ σ => g.app ρ σ ∘ₗ f.app ρ σ, fun _ _ _ _ _ _ _ _ => by
    simp [f.app_act, g.app_act]⟩

/-- A bijective homomorphism is an isomorphism. -/
theorem isIso_of_bijective {E E' : StripModule k X Y} (f : E ⟶ E')
    (h : ∀ ρ σ, Function.Bijective (f.app ρ σ)) : IsIso f := by
  let e ρ σ := LinearEquiv.ofBijective _ (h ρ σ)
  refine ⟨⟨fun ρ σ => (e ρ σ).symm, fun j ρ σ γ τ u v x => (e γ τ).injective ?_⟩,
    Hom.ext (funext₂ fun ρ σ => LinearMap.ext (e ρ σ).symm_apply_apply),
    Hom.ext (funext₂ fun ρ σ => LinearMap.ext (e ρ σ).apply_symm_apply)⟩
  refine ((e γ τ).apply_symm_apply _).trans (.trans ?_ (f.app_act j u v _).symm)
  exact congrArg (E'.act j u v) ((e ρ σ).apply_symm_apply x).symm

end StripModule

variable [Linear k C] [ActionLinear k C M]

namespace Resolution

variable (k)
include k

/-- The projections and inclusions of a resolution, applied to an object acted on, sum up to
the identity. -/
theorem sum_actionHomLeft {z : C} (R : Resolution X z) (a : M) :
    ∑ y, R.q y ⊵ₗ a ≫ R.p y ⊵ₗ a = 𝟙 (z ⊙ₗ a) := by
  have h := map_sum (AddMonoidHom.mk' (fun f : z ⟶ z => f ⊵ₗ a)
    fun f g => ActionLinear.add_actionHomLeft (k := k) f g a) (fun y => R.q y ≫ R.p y) Finset.univ
  rw [R.sum_eq] at h
  simpa using h.symm

/-- The projections and inclusions of a resolution, acted on by an object, sum up to
the identity. -/
theorem sum_actionHomRight {a : M} (R : Resolution Y a) (x : C) :
    ∑ z, x ⊴ₗ R.q z ≫ x ⊴ₗ R.p z = 𝟙 (x ⊙ₗ a) := by
  have h := map_sum (AddMonoidHom.mk' (fun f : a ⟶ a => x ⊴ₗ f)
    (ActionLinear.actionHomRight_add (k := k) x)) (fun z => R.q z ≫ R.p z) Finset.univ
  rw [R.sum_eq] at h
  simpa using h.symm

end Resolution

/-- The string of a strip may be resolved. -/
theorem sum_strip (F : BoundaryExcitation k C M) {z : C} (R : Resolution X z) {a b a' b' : M}
    (u : a' ⟶ z ⊙ₗ a) (v : z ⊙ₗ b ⟶ b') (x : F.obj a b) :
    ∑ y, F.mapRight _ (R.p y ⊵ₗ b ≫ v) (F.mapLeft _ (u ≫ R.q y ⊵ₗ a)
      (F.strip (X (R.c y)) a b x)) = F.mapRight _ v (F.mapLeft _ u (F.strip z a b x)) := by
  simp only [F.mapRight_comp, F.mapRight_mapLeft _ (_ ⊵ₗ b), F.strip_slide, ← F.mapLeft_comp,
    Category.assoc]
  rw [← map_sum, ← LinearMap.sum_apply, ← map_sum, ← Preadditive.comp_sum,
    R.sum_actionHomLeft k, Category.comp_id]

variable (k X Y) in
/-- The states of an excitation between simple labels, acted on by the strips between them. -/
noncomputable def restriction : BoundaryExcitation k C M ⥤ StripModule k X Y where
  obj F :=
    { obj ρ σ := F.obj (Y ρ) (Y σ)
      finite ρ σ := F.finite _ _
      act j {ρ σ γ τ} := LinearMap.mk₂ k
        (fun u v => F.mapRight _ v ∘ₗ F.mapLeft _ u ∘ₗ F.strip (X j) _ _)
        (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp)
        fun _ _ _ => by ext; simp
      act_unit ρ σ x R := by
        refine (sum_strip F R _ _ x).trans ?_
        rw [F.strip_unit, ← F.mapLeft_comp, Iso.inv_hom_id, F.mapLeft_id, ← F.mapRight_comp,
          Iso.inv_hom_id, F.mapRight_id]
      act_act {i j} _ _ _ _ _ _ u v u' v' x R := by
        have h := sum_strip F R (u' ≫ X i ⊴ₗ u ≫ (αₗ _ _ _).inv) ((αₗ _ _ _).hom ≫ X i ⊴ₗ v ≫ v') x
        simp only [Category.assoc] at h
        exact (strip_strip F _ _ u v u' v' x).trans h.symm }
  map f := ⟨fun ρ σ => f.app _ _, fun j ρ σ γ τ u v x => by
    simp [f.mapLeft_app, f.mapRight_app, f.strip_app]⟩

/-! ### The extension of a module to all labels -/

section Extension

variable (hX : IsLabelling k X) (hY : IsLabelling k Y) (E : StripModule k X Y)

/-- The strips with a string from `x` to `y` that passes through the simple string `j`. -/
noncomputable def through {x y : C} {ρ σ γ τ : Λ} (u : Y γ ⟶ x ⊙ₗ Y ρ) (v : y ⊙ₗ Y σ ⟶ Y τ)
    (j : J) : (x ⟶ X j) →ₗ[k] (X j ⟶ y) →ₗ[k] E.obj ρ σ →ₗ[k] E.obj γ τ :=
  LinearMap.mk₂ k (fun q p => E.act j (u ≫ q ⊵ₗ Y ρ) (p ⊵ₗ Y σ ≫ v))
    (fun q q' p => by simp [ActionLinear.add_actionHomLeft (k := k)])
    (fun r q p => by simp [ActionLinear.smul_actionHomLeft])
    (fun q p p' => by simp [ActionLinear.add_actionHomLeft (k := k), Preadditive.add_comp])
    fun r q p => by simp [ActionLinear.smul_actionHomLeft]

/-- The action of a strip with any string. -/
noncomputable def actAny (x : C) {ρ σ γ τ : Λ} : (Y γ ⟶ x ⊙ₗ Y ρ) →ₗ[k] (x ⊙ₗ Y σ ⟶ Y τ) →ₗ[k]
    E.obj ρ σ →ₗ[k] E.obj γ τ :=
  ∑ y, (E.act _).compl₁₂ (Linear.rightComp k _ ((hX.res x).q y ⊵ₗ Y ρ))
    (Linear.leftComp k _ ((hX.res x).p y ⊵ₗ Y σ))

/-- A strip with any string acts as the sum of the strips through the simple strings of a
resolution. -/
theorem actAny_apply (x : C) {ρ σ γ τ : Λ} (u : Y γ ⟶ x ⊙ₗ Y ρ) (v : x ⊙ₗ Y σ ⟶ Y τ) :
    actAny hX E x u v = ∑ y, through E u v _ ((hX.res x).q y) ((hX.res x).p y) := by
  simp [actAny, through, LinearMap.sum_apply]

/-- The string of a strip may be resolved in any way. -/
theorem sum_through {x y : C} {ρ σ γ τ : Λ} (u : Y γ ⟶ x ⊙ₗ Y ρ) (v : y ⊙ₗ Y σ ⟶ Y τ)
    {g : x ⟶ y} {Z : Type} [Fintype Z] {c : Z → J} {q : ∀ z, x ⟶ X (c z)} {p : ∀ z, X (c z) ⟶ y}
    (h : ∑ z, q z ≫ p z = g) :
    ∑ z, through E u v _ (q z) (p z) = actAny hX E x u (g ⊵ₗ Y σ ≫ v) ∧
      ∑ z, through E u v _ (q z) (p z) = actAny hX E y (u ≫ g ⊵ₗ Y ρ) v := by
  constructor
  · rw [actAny_apply, hX.sum_eq_sum (through E u v) (h.trans (hX.sum_res_comp g).symm)]
    simp [through]
  · rw [actAny_apply, hX.sum_eq_sum (through E u v) (h.trans (hX.sum_comp_res g).symm)]
    simp [through]

/-- A morphism of strings slides from one side to the other. -/
theorem actAny_slide {x y : C} {ρ σ γ τ : Λ} (u : Y γ ⟶ x ⊙ₗ Y ρ) (v : y ⊙ₗ Y σ ⟶ Y τ)
    (g : x ⟶ y) : actAny hX E x u (g ⊵ₗ Y σ ≫ v) = actAny hX E y (u ≫ g ⊵ₗ Y ρ) v :=
  have h := sum_through hX E u v (hX.sum_res_comp g)
  h.1.symm.trans h.2

/-- A strip with a simple string acts as it does in the module. -/
theorem actAny_self (j : J) {ρ σ γ τ : Λ} (u : Y γ ⟶ X j ⊙ₗ Y ρ) (v : X j ⊙ₗ Y σ ⟶ Y τ) :
    actAny hX E (X j) u v = E.act j u v := by
  have h := (sum_through hX E u v (Z := Unit) (c := fun _ => j) (q := fun _ => 𝟙 _)
    (p := fun _ => 𝟙 _) (g := 𝟙 _) (by simp)).1
  simpa [through] using h.symm

/-- Homomorphisms commute with the strips of any string. -/
theorem app_actAny {E E' : StripModule k X Y} (f : E ⟶ E') (x : C) {ρ σ γ τ : Λ}
    (u : Y γ ⟶ x ⊙ₗ Y ρ) (v : x ⊙ₗ Y σ ⟶ Y τ) (e : E.obj ρ σ) :
    f.app γ τ (actAny hX E x u v e) = actAny hX E' x u v (f.app ρ σ e) := by
  simp [actAny_apply, through, LinearMap.sum_apply, f.app_act]

/-- In an excitation the strips of any string act as the excitation says. -/
theorem actAny_restriction (F : BoundaryExcitation k C M) (x : C) {ρ σ γ τ : Λ}
    (u : Y γ ⟶ x ⊙ₗ Y ρ) (v : x ⊙ₗ Y σ ⟶ Y τ) (e : F.obj (Y ρ) (Y σ)) :
    actAny hX ((restriction k X Y).obj F) x u v e =
      F.mapRight _ v (F.mapLeft _ u (F.strip x _ _ e)) := by
  rw [actAny_apply]
  exact (LinearMap.sum_apply _ _ _).trans (sum_strip F _ u v e)

/-- The empty strip acts as the identity. -/
theorem actAny_empty {ρ σ : Λ} (x : E.obj ρ σ) :
    actAny hX E (𝟙_ C) (λₗ (Y ρ)).inv (λₗ (Y σ)).hom x = x := by
  rw [actAny_apply, LinearMap.sum_apply]
  exact E.act_unit _ _ x _

include hY in
/-- The empty strip only changes the labels. -/
theorem actAny_unit {a b : M} (e : ∀ ρ σ, (Y ρ ⟶ a) →ₗ[k] (b ⟶ Y σ) →ₗ[k] E.obj ρ σ)
    {ρ σ γ τ : Λ} (h : Y γ ⟶ Y ρ) (h' : Y σ ⟶ Y τ) (f : Y ρ ⟶ a) (g : b ⟶ Y σ) :
    actAny hX E (𝟙_ C) (h ≫ (λₗ _).inv) ((λₗ _).hom ≫ h') (e ρ σ f g) =
      e γ τ (h ≫ f) (g ≫ h') := by
  rcases hY.schur h with rfl | ⟨rfl, r, rfl⟩
  · simp
  rcases hY.schur h' with rfl | ⟨rfl, r', rfl⟩
  · simp
  simp [actAny_empty]

/-- The string `x` around a state of the extension of `E` to all labels. -/
noncomputable def stripAny (x : C) {a b : M} :
    (∀ ρ σ, (Y ρ ⟶ a) →ₗ[k] (b ⟶ Y σ) →ₗ[k] E.obj ρ σ) →ₗ[k]
      ∀ ρ σ, (Y ρ ⟶ x ⊙ₗ a) →ₗ[k] (x ⊙ₗ b ⟶ Y σ) →ₗ[k] E.obj ρ σ where
  toFun e _ _ := LinearMap.mk₂ k (fun s t => ∑ c, ∑ d,
      actAny hX E x (s ≫ x ⊴ₗ (hY.res a).q c) (x ⊴ₗ (hY.res b).p d ≫ t)
        (e _ _ ((hY.res a).p c) ((hY.res b).q d)))
    (fun _ _ _ => by simp [Finset.sum_add_distrib]) (fun _ _ _ => by simp [Finset.smul_sum])
    (fun _ _ _ => by simp [Finset.sum_add_distrib]) (fun _ _ _ => by simp [Finset.smul_sum])
  map_add' _ _ := by
    ext
    simp [Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext
    simp [Finset.smul_sum]

/-- The labels on both sides of the state may be resolved in any way. -/
theorem sum_actAny (x : C) {a a' b b' : M} (e : ∀ ρ σ, (Y ρ ⟶ a) →ₗ[k] (b ⟶ Y σ) →ₗ[k] E.obj ρ σ)
    {f : a' ⟶ a} {g : b ⟶ b'} {Z Z' : Type} [Fintype Z] [Fintype Z'] {c : Z → Λ} {c' : Z' → Λ}
    {q : ∀ z, a' ⟶ Y (c z)} {p : ∀ z, Y (c z) ⟶ a} {q' : ∀ z, b ⟶ Y (c' z)}
    {p' : ∀ z, Y (c' z) ⟶ b'} (hf : ∑ z, q z ≫ p z = f) (hg : ∑ z, q' z ≫ p' z = g) {γ τ : Λ}
    (s : Y γ ⟶ x ⊙ₗ a') (t : x ⊙ₗ b' ⟶ Y τ) :
    ∑ z, ∑ z', actAny hX E x (s ≫ x ⊴ₗ q z) (x ⊴ₗ p' z' ≫ t) (e _ _ (p z) (q' z')) =
      stripAny hX hY E x e γ τ (s ≫ x ⊴ₗ f) (x ⊴ₗ g ≫ t) := by
  let P {σ : Λ} (v : x ⊙ₗ Y σ ⟶ Y τ) (r : b ⟶ Y σ) (ρ : Λ) :
      (a' ⟶ Y ρ) →ₗ[k] (Y ρ ⟶ a) →ₗ[k] E.obj γ τ :=
    LinearMap.mk₂ k (fun q p => actAny hX E x (s ≫ x ⊴ₗ q) v (e _ _ p r))
      (fun _ _ _ => by simp [ActionLinear.actionHomRight_add (k := k)])
      (fun _ _ _ => by simp [ActionLinear.actionHomRight_smul])
      (fun _ _ _ => by simp) fun _ _ _ => by simp
  let P' {ρ : Λ} (u : Y γ ⟶ x ⊙ₗ Y ρ) (r : Y ρ ⟶ a) (σ : Λ) :
      (b ⟶ Y σ) →ₗ[k] (Y σ ⟶ b') →ₗ[k] E.obj γ τ :=
    LinearMap.mk₂ k (fun q p => actAny hX E x u (x ⊴ₗ p ≫ t) (e _ _ r q))
      (fun _ _ _ => by simp) (fun _ _ _ => by simp)
      (fun _ _ _ => by simp [ActionLinear.actionHomRight_add (k := k), Preadditive.add_comp])
      fun _ _ _ => by simp [ActionLinear.actionHomRight_smul]
  calc _ = ∑ z, ∑ d, P' (s ≫ x ⊴ₗ q z) (p z) _ ((hY.res b).q d) ((hY.res b).p d ≫ g) :=
        Finset.sum_congr rfl fun z _ => hY.sum_eq_sum (P' (s ≫ x ⊴ₗ q z) (p z))
          (hg.trans (hY.sum_res_comp g).symm)
    _ = ∑ d, ∑ c, P (x ⊴ₗ (hY.res b).p d ≫ x ⊴ₗ g ≫ t) ((hY.res b).q d) _ (f ≫ (hY.res a).q c)
        ((hY.res a).p c) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← hY.sum_eq_sum (P _ _) (hf.trans (hY.sum_comp_res f).symm)]
        simp [P, P']
    _ = _ := by
        rw [Finset.sum_comm]
        simp [P, stripAny]

variable [MonoidalPreadditive C]

/-- Two strips on top of each other act as the stacked strip. -/
theorem actAny_actAny (x y : C) {ρ σ γ τ γ' τ' : Λ} (u : Y γ ⟶ y ⊙ₗ Y ρ) (v : y ⊙ₗ Y σ ⟶ Y τ)
    (u' : Y γ' ⟶ x ⊙ₗ Y γ) (v' : x ⊙ₗ Y τ ⟶ Y τ') (e : E.obj ρ σ) :
    actAny hX E x u' v' (actAny hX E y u v e) =
      actAny hX E (x ⊗ y) (u' ≫ x ⊴ₗ u ≫ (αₗ x y _).inv) ((αₗ x y _).hom ≫ x ⊴ₗ v ≫ v') e := by
  let A := hX.res x
  let B := hX.res y
  let R (a : Fin A.n) (b : Fin B.n) := hX.res (X (A.c a) ⊗ X (B.c b))
  have h : ∑ z : Σ a : Fin A.n, Σ b : Fin B.n, Fin (R a b).n,
      ((A.q z.1 ⊗ₘ B.q z.2.1) ≫ (R z.1 z.2.1).q z.2.2) ≫
        (R z.1 z.2.1).p z.2.2 ≫ (A.p z.1 ⊗ₘ B.p z.2.1) = 𝟙 (x ⊗ y) := by
    simp only [Fintype.sum_sigma]
    calc _ = ∑ a, ∑ b, (A.q a ≫ A.p a) ⊗ₘ (B.q b ≫ B.p b) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          simp only [Category.assoc, ← Preadditive.comp_sum]
          simp only [← Category.assoc ((R a b).q _), ← Preadditive.sum_comp, (R a b).sum_eq,
            Category.id_comp, tensorHom_comp_tensorHom]
      _ = 𝟙 (x ⊗ y) := by
          simp only [← tensor_sum, ← sum_tensor, A.sum_eq, B.sum_eq, id_tensorHom_id]
  have h2 := (sum_through hX E (u' ≫ x ⊴ₗ u ≫ (αₗ x y _).inv) ((αₗ x y _).hom ≫ x ⊴ₗ v ≫ v') h).1
  rw [id_actionHomLeft, Category.id_comp] at h2
  rw [← h2, actAny_apply, actAny_apply]
  simp only [LinearMap.sum_apply, Fintype.sum_sigma, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [through, LinearMap.mk₂_apply]
  rw [E.act_act _ _ _ _ _ (R a b)]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 2
  · simp only [comp_actionHomLeft, Category.assoc, stack_inv_assoc]
    rfl
  · simp only [comp_actionHomLeft, Category.assoc, stack_hom_assoc]
    rfl

/-- A strip on top of another one with the labels between them resolved. -/
theorem sum_actAny_actAny (x y : C) {a b : M} {ρ σ γ τ : Λ} (s : Y γ ⟶ x ⊙ₗ a) (t : x ⊙ₗ b ⟶ Y τ)
    (u : a ⟶ y ⊙ₗ Y ρ) (v : y ⊙ₗ Y σ ⟶ b) (e : E.obj ρ σ) (A : Resolution Y a)
    (B : Resolution Y b) :
    ∑ c, ∑ d, actAny hX E x (s ≫ x ⊴ₗ A.q c) (x ⊴ₗ B.p d ≫ t)
        (actAny hX E y (A.p c ≫ u) (v ≫ B.q d) e) =
      actAny hX E (x ⊗ y) (s ≫ x ⊴ₗ u ≫ (αₗ x y _).inv) ((αₗ x y _).hom ≫ x ⊴ₗ v ≫ t) e := by
  have h1 : ∑ c, (s ≫ x ⊴ₗ A.q c) ≫ x ⊴ₗ (A.p c ≫ u) ≫ (αₗ x y (Y ρ)).inv =
      s ≫ x ⊴ₗ u ≫ (αₗ x y _).inv := by
    simp only [actionHomRight_comp, Category.assoc]
    rw [← Preadditive.comp_sum]
    simp only [← Category.assoc (x ⊴ₗ A.q _), ← Preadditive.sum_comp]
    rw [A.sum_actionHomRight k, Category.id_comp]
  have h2 : ∑ d, (αₗ x y (Y σ)).hom ≫ x ⊴ₗ (v ≫ B.q d) ≫ x ⊴ₗ B.p d ≫ t =
      (αₗ x y _).hom ≫ x ⊴ₗ v ≫ t := by
    simp only [actionHomRight_comp, Category.assoc]
    rw [← Preadditive.comp_sum, ← Preadditive.comp_sum]
    simp only [← Category.assoc (x ⊴ₗ B.q _), ← Preadditive.sum_comp]
    rw [B.sum_actionHomRight k, Category.id_comp]
  rw [← h1, ← h2]
  simp only [map_sum, LinearMap.sum_apply, actAny_actAny]
  exact Finset.sum_comm

variable [Finite Λ] [IsLocallyFinite k M]

/-- The extension of a module over the simple strips to all labels: a state between `a` and `b`
gives one between simple labels for each morphism from a simple label to `a` and from `b` to a
simple label. -/
noncomputable def extend : BoundaryExcitation k C M where
  obj a b := ModuleCat.of k (∀ ρ σ : Λ, (Y ρ ⟶ a) →ₗ[k] (b ⟶ Y σ) →ₗ[k] E.obj ρ σ)
  finite a b := by
    have (ρ : Λ) : Module.Finite k (Y ρ ⟶ a) := IsLocallyFinite.finite_hom _ _
    have (σ : Λ) : Module.Finite k (b ⟶ Y σ) := IsLocallyFinite.finite_hom _ _
    have := E.finite
    exact inferInstanceAs
      (Module.Finite k (∀ ρ σ : Λ, (Y ρ ⟶ a) →ₗ[k] (b ⟶ Y σ) →ₗ[k] E.obj ρ σ))
  mapLeft {a a'} b := LinearMap.mk₂ k
    (fun (f : a' ⟶ a) (e : ∀ ρ σ : Λ, (Y ρ ⟶ a) →ₗ[k] (b ⟶ Y σ) →ₗ[k] E.obj ρ σ) ρ σ =>
      e ρ σ ∘ₗ Linear.rightComp k _ f)
    (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp)
    fun _ _ _ => by ext; simp
  mapRight a {b b'} := LinearMap.mk₂ k
    (fun (f : b ⟶ b') (e : ∀ ρ σ : Λ, (Y ρ ⟶ a) →ₗ[k] (b ⟶ Y σ) →ₗ[k] E.obj ρ σ) ρ σ =>
      (e ρ σ).compl₂ (Linear.leftComp k _ f))
    (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp)
    fun _ _ _ => by ext; simp
  strip x a b := stripAny hX hY E x
  mapLeft_id a b e := funext₂ fun ρ σ => LinearMap.ext₂ fun s t =>
    congrArg (e ρ σ · t) (Category.comp_id s)
  mapLeft_comp b f g e := funext₂ fun ρ σ => LinearMap.ext₂ fun s t =>
    congrArg (e ρ σ · t) (Category.assoc s f g).symm
  mapRight_id a b e := funext₂ fun ρ σ => LinearMap.ext₂ fun s t =>
    congrArg (e ρ σ s) (Category.id_comp t)
  mapRight_comp a {_ _ _} f g e := funext₂ fun ρ σ => LinearMap.ext₂ fun s t =>
    congrArg (e ρ σ s) (Category.assoc f g t)
  mapRight_mapLeft f g e := rfl
  strip_mapLeft x a a' b f e := funext₂ fun ρ σ => LinearMap.ext₂ fun s t => by
    have h := sum_actAny hX hY E x e (p := fun c => (hY.res a').p c ≫ f) (hY.sum_res_comp f)
      (hY.res b).sum_eq s t
    rw [actionHomRight_id, Category.id_comp] at h
    exact h
  strip_mapRight x a b b' f e := funext₂ fun ρ σ => LinearMap.ext₂ fun s t => by
    have h := sum_actAny hX hY E x e (q' := fun c => f ≫ (hY.res b').q c) (hY.res a).sum_eq
      (hY.sum_comp_res f) s t
    rw [actionHomRight_id, Category.comp_id] at h
    exact h
  strip_slide {x y} g a b e := funext₂ fun ρ σ => LinearMap.ext₂ fun s t => by
    show stripAny hX hY E x e ρ σ s (g ⊵ₗ b ≫ t) = stripAny hX hY E y e ρ σ (s ≫ g ⊵ₗ a) t
    simp only [stripAny, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mk₂_apply]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [action_exchange_assoc, actAny_slide, Category.assoc, Category.assoc, action_exchange]
  strip_tensor x y a b e := funext₂ fun ρ σ => LinearMap.ext₂ fun s t => by
    show stripAny hX hY E (x ⊗ y) e ρ σ s t =
      stripAny hX hY E x (stripAny hX hY E y e) ρ σ (s ≫ (αₗ x y a).hom) ((αₗ x y b).inv ≫ t)
    simp only [stripAny, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mk₂_apply, map_sum]
    rw [sum_comm₄]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [sum_actAny_actAny]
    simp
  strip_unit a b e := funext₂ fun ρ σ => LinearMap.ext₂ fun s t => by
    show stripAny hX hY E (𝟙_ C) e ρ σ s t = e ρ σ (s ≫ (λₗ a).hom) ((λₗ b).inv ≫ t)
    simp only [stripAny, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mk₂_apply]
    refine .trans ?_ ((hY.res a).sum_sum (hY.res b) (e ρ σ) _ _)
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    have h := actAny_unit hX hY E e (s ≫ (λₗ a).hom ≫ (hY.res a).q c)
      ((hY.res b).p d ≫ (λₗ b).inv ≫ t) ((hY.res a).p c) ((hY.res b).q d)
    simpa using h

end Extension

/-! ### The equivalence -/

section Equivalence

variable (hX : IsLabelling k X) (hY : IsLabelling k Y) [MonoidalPreadditive C] [Finite Λ]
  [IsLocallyFinite k M]

/-- The extension to all labels as a functor. -/
noncomputable def extension : StripModule k X Y ⥤ BoundaryExcitation k C M where
  obj E := extend hX hY E
  map {E E'} f :=
    { app a b :=
        { toFun := fun (e : ∀ ρ σ : Λ, (Y ρ ⟶ a) →ₗ[k] (b ⟶ Y σ) →ₗ[k] E.obj ρ σ) ρ σ =>
            (e ρ σ).compr₂ (f.app ρ σ)
          map_add' _ _ := funext₂ fun ρ σ => LinearMap.ext₂ fun _ _ => (f.app ρ σ).map_add _ _
          map_smul' _ _ := funext₂ fun ρ σ => LinearMap.ext₂ fun _ _ => (f.app ρ σ).map_smul _ _ }
      mapLeft_app _ _ _ := rfl
      mapRight_app _ _ _ _ _ := rfl
      strip_app x a b e := funext₂ fun ρ σ => LinearMap.ext₂ fun s t => by
        show f.app ρ σ (stripAny hX hY E x e ρ σ s t) =
          stripAny hX hY E' x (fun ρ σ => (e ρ σ).compr₂ (f.app ρ σ)) ρ σ s t
        simp [stripAny, app_actAny] }

/-- The states of an excitation in terms of those between simple labels. -/
noncomputable def unitHom (F : BoundaryExcitation k C M) :
    F ⟶ (restriction k X Y ⋙ extension hX hY).obj F where
  app a b :=
    { toFun := fun e ρ σ => (LinearMap.mk₂ k (fun p q => F.mapLeft _ p (F.mapRight _ q e))
        (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp) fun _ _ _ => by simp :
        (Y ρ ⟶ a) →ₗ[k] (b ⟶ Y σ) →ₗ[k] F.obj (Y ρ) (Y σ))
      map_add' _ _ := funext₂ fun ρ σ => LinearMap.ext₂ fun p q =>
        (congrArg (F.mapLeft _ p) (map_add (F.mapRight _ q) _ _)).trans (map_add _ _ _)
      map_smul' _ _ := funext₂ fun ρ σ => LinearMap.ext₂ fun p q =>
        (congrArg (F.mapLeft _ p) (map_smul (F.mapRight _ q) _ _)).trans (map_smul _ _ _) }
  mapLeft_app b f e := funext₂ fun ρ σ => LinearMap.ext₂ fun s t => by
    show F.mapLeft _ s (F.mapRight _ t (F.mapLeft _ f e)) = F.mapLeft _ (s ≫ f) (F.mapRight _ t e)
    rw [F.mapRight_mapLeft, F.mapLeft_comp]
  mapRight_app a _ _ f e := funext₂ fun ρ σ => LinearMap.ext₂ fun s t =>
    congrArg (F.mapLeft _ s) (F.mapRight_comp _ f t e).symm
  strip_app x a b e := funext₂ fun ρ σ => LinearMap.ext₂ fun s t => by
    show F.mapLeft _ s (F.mapRight _ t (F.strip x a b e)) =
      ∑ c, ∑ d, actAny hX ((restriction k X Y).obj F) x (s ≫ x ⊴ₗ (hY.res a).q c)
        (x ⊴ₗ (hY.res b).p d ≫ t) (F.mapLeft _ ((hY.res a).p c)
          (F.mapRight _ ((hY.res b).q d) e))
    have h1 : ∑ c, s ≫ x ⊴ₗ (hY.res a).q c ≫ x ⊴ₗ (hY.res a).p c = s := by
      rw [← Preadditive.comp_sum, Resolution.sum_actionHomRight k, Category.comp_id]
    have h2 : ∑ d, x ⊴ₗ (hY.res b).q d ≫ x ⊴ₗ (hY.res b).p d ≫ t = t := by
      simp only [← Category.assoc, ← Preadditive.sum_comp]
      rw [Resolution.sum_actionHomRight k, Category.id_comp]
    simp only [actAny_restriction, F.strip_mapLeft, F.strip_mapRight, F.mapRight_mapLeft,
      ← F.mapLeft_comp, ← F.mapRight_comp, Category.assoc]
    conv_lhs => rw [← h1, ← h2]
    simp only [map_sum, LinearMap.sum_apply]
    exact Finset.sum_comm

/-- The states between simple labels of the extension. -/
noncomputable def counitHom (E : StripModule k X Y) :
    (extension hX hY ⋙ restriction k X Y).obj E ⟶ E where
  app ρ σ :=
    { toFun := fun (e : ∀ ρ' σ' : Λ, (Y ρ' ⟶ Y ρ) →ₗ[k] (Y σ ⟶ Y σ') →ₗ[k] E.obj ρ' σ') =>
        e ρ σ (𝟙 _) (𝟙 _)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  app_act j {ρ σ γ τ} u v e := by
    show stripAny hX hY E (X j) e γ τ (𝟙 _ ≫ u) (v ≫ 𝟙 _) = E.act j u v (e ρ σ (𝟙 _) (𝟙 _))
    have h := sum_actAny hX hY E (X j) e (Z := Unit) (Z' := Unit) (c := fun _ => ρ)
      (c' := fun _ => σ) (q := fun _ => 𝟙 _) (p := fun _ => 𝟙 _) (q' := fun _ => 𝟙 _)
      (p' := fun _ => 𝟙 _) (f := 𝟙 _) (g := 𝟙 _) (by simp) (by simp) u v
    simpa [actAny_self] using h.symm

omit [Preadditive C] [Linear k C] [ActionLinear k C M] [MonoidalPreadditive C] [Finite Λ]
  [IsLocallyFinite k M] in
include hY in
/-- Morphisms between simple labels act on the states through the labels. -/
theorem mapLeft_mapRight (F : BoundaryExcitation k C M) {a b : M}
    (e : ∀ ρ σ, (Y ρ ⟶ a) →ₗ[k] (b ⟶ Y σ) →ₗ[k] F.obj (Y ρ) (Y σ)) {ρ σ γ τ : Λ} (h : Y γ ⟶ Y ρ)
    (h' : Y σ ⟶ Y τ) (p : Y ρ ⟶ a) (q : b ⟶ Y σ) :
    F.mapLeft _ h (F.mapRight _ h' (e ρ σ p q)) = e γ τ (h ≫ p) (q ≫ h') := by
  rcases hY.schur h with rfl | ⟨rfl, r, rfl⟩
  · simp
  rcases hY.schur h' with rfl | ⟨rfl, r', rfl⟩
  · simp
  simp [F.mapLeft_id, F.mapRight_id]

/-- The states of an excitation are determined by, and built from, those between simple labels. -/
theorem unitHom_bijective (F : BoundaryExcitation k C M) (a b : M) :
    Function.Bijective ((unitHom hX hY F).app a b) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun
    (e : ∀ ρ σ, (Y ρ ⟶ a) →ₗ[k] (b ⟶ Y σ) →ₗ[k] F.obj (Y ρ) (Y σ)) => ∑ c, ∑ d,
      F.mapLeft _ ((hY.res a).q c) (F.mapRight _ ((hY.res b).p d)
        (e _ _ ((hY.res a).p c) ((hY.res b).q d))), fun e => ?_,
      fun e => funext₂ fun ρ σ => LinearMap.ext₂ fun p q => ?_⟩
  · show ∑ c, ∑ d, F.mapLeft _ ((hY.res a).q c) (F.mapRight _ ((hY.res b).p d)
      (F.mapLeft _ ((hY.res a).p c) (F.mapRight _ ((hY.res b).q d) e))) = e
    simp only [F.mapRight_mapLeft, ← F.mapLeft_comp, ← F.mapRight_comp]
    simp only [← map_sum, ← LinearMap.sum_apply]
    rw [(hY.res a).sum_eq, (hY.res b).sum_eq, F.mapLeft_id, F.mapRight_id]
  · show F.mapLeft _ p (F.mapRight _ q (∑ c, ∑ d, F.mapLeft _ ((hY.res a).q c)
      (F.mapRight _ ((hY.res b).p d) (e _ _ ((hY.res a).p c) ((hY.res b).q d))))) = e ρ σ p q
    simp only [map_sum, F.mapRight_mapLeft, ← F.mapLeft_comp]
    refine (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
      (congrArg (F.mapLeft _ _) (F.mapRight_comp _ _ _ _).symm).trans
        (mapLeft_mapRight hY F e _ _ _ _)).trans ?_
    have h := (hY.res a).sum_sum (hY.res b) (e ρ σ) p q
    simp only [Category.assoc] at h ⊢
    exact h

/-- The extension has the given states between simple labels. -/
theorem counitHom_bijective (E : StripModule k X Y) (ρ σ : Λ) :
    Function.Bijective ((counitHom hX hY E).app ρ σ) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun x ρ' σ' => (LinearMap.mk₂ k (fun p q =>
    actAny hX E (𝟙_ C) (p ≫ (λₗ (Y ρ)).inv) ((λₗ (Y σ)).hom ≫ q) x)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp) fun _ _ _ => by simp :
      (Y ρ' ⟶ Y ρ) →ₗ[k] (Y σ ⟶ Y σ') →ₗ[k] E.obj ρ' σ'),
    fun e => funext₂ fun ρ' σ' => LinearMap.ext₂ fun p q => ?_, fun x => ?_⟩
  · refine (actAny_unit hX hY E e p q (𝟙 _) (𝟙 _)).trans ?_
    rw [Category.comp_id, Category.id_comp]
  · show actAny hX E (𝟙_ C) (𝟙 _ ≫ (λₗ (Y ρ)).inv) ((λₗ (Y σ)).hom ≫ 𝟙 _) x = x
    rw [Category.id_comp, Category.comp_id, actAny_empty]

include hX hY in
/-- **The boundary excitations are the modules over the strips between chosen simple labels.** -/
theorem isEquivalence_restriction :
    (restriction k X Y : BoundaryExcitation k C M ⥤ StripModule k X Y).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (restriction k X Y) (extension hX hY)
    (NatIso.ofComponents (fun F => @asIso _ _ _ _ (unitHom hX hY F)
      (isIso_of_bijective _ (unitHom_bijective hX hY F))) fun {F F'} f =>
        BoundaryExcitation.Hom.ext (funext₂ fun a b => LinearMap.ext fun e =>
          funext₂ fun ρ σ => LinearMap.ext₂ fun p q => by
            show F'.mapLeft _ p (F'.mapRight _ q (f.app a b e)) =
              f.app _ _ (F.mapLeft _ p (F.mapRight _ q e))
            rw [f.mapLeft_app, f.mapRight_app]))
    (NatIso.ofComponents (fun E => @asIso _ _ _ _ (counitHom hX hY E)
      (StripModule.isIso_of_bijective _ (counitHom_bijective hX hY E)))
        fun f => StripModule.Hom.ext (funext₂ fun ρ σ => LinearMap.ext fun e => rfl))
    ).isEquivalence_functor

/-- The same for chosen representatives `X` and `Y` of the simple objects of the bulk and of the
boundary, finitely many of the latter. -/
theorem isEquivalence_restriction_of_simple [IsAlgClosed k] [IsLocallyFinite k C] [IsSemisimple C]
    [IsSemisimple M] (hX : ∀ j, Simple (X j)) (hX' : ∀ s : C, Simple s → ∃! j, Nonempty (s ≅ X j))
    (hY : ∀ ρ, Simple (Y ρ)) (hY' : ∀ s : M, Simple s → ∃! ρ, Nonempty (s ≅ Y ρ)) :
    (restriction k X Y : BoundaryExcitation k C M ⥤ StripModule k X Y).IsEquivalence :=
  isEquivalence_restriction (isLabelling_of_simple hX hX') (isLabelling_of_simple hY hY')

end Equivalence

end Checks.StripModules
