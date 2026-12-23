import Canon.AlgebraicTopology.Spectrum.Symmetric.SmashProduct
import Canon.AlgebraicTopology.Spectrum.Symmetric.InjectionMonoidHomology
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Pi.Basic

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet.SymmetricSpectrum

/-- The `m`-fold shift `shᵐX`: `(shᵐX)ₙ = X_{m+n}`, `Σn` acting through `1 + γ`, maps `σ_{m+n}`.
See more: Schwede, Symmetric spectra, Example 3.9.
Catalogue: infrastructure (auxiliary for ht-con-induction-functor-left-adjoint-to-shift). -/
def shiftObj (X : SymmetricSpectrum.{u}) (m : ℕ) : SymmetricSpectrum.{u} where
  X n := X.X (m + n)
  base n := X.base (m + n)
  act n := (X.act (m + n)).comp ((Equiv.Perm.blockSum m n).comp (MonoidHom.inr _ _))
  act_base n _ := X.act_base (m + n) _
  σ n := X.σ (m + n)
  σ_base n := X.σ_base (m + n)
  σ_boundary n := X.σ_boundary (m + n)
  equivariant n p γ τ k x v := by
    show iterStructureMap (X := fun j => X.X (m + j)) (fun j => X.σ (m + j)) n k p
        ((X.act (m + n) (Equiv.Perm.blockSum m n (1, γ))).hom.app k x) (fun i => v (τ.symm i)) =
      (X.act (m + (n + p)) (Equiv.Perm.blockSum m (n + p)
        (1, Equiv.Perm.blockSum n p (γ, τ)))).hom.app k
        (iterStructureMap (X := fun j => X.X (m + j)) (fun j => X.σ (m + j)) n k p x v)
    have hσ : ∀ {a b : ℕ}, a = b → ∀ (y : (X.X a).obj k) (z : (X.X b).obj k), HEq y z →
        ∀ t : Δ[1].obj k, HEq ((X.σ a).app k ⟨y, t⟩) ((X.σ b).app k ⟨z, t⟩) := by
      rintro a b rfl y z h t; cases h; rfl
    have hit : ∀ (q : ℕ) (y : (X.X (m + n)).obj k) (w : Fin q → Δ[1].obj k),
        HEq (iterStructureMap (X := fun j => X.X (m + j)) (fun j => X.σ (m + j)) n k q y w)
          (iterStructureMap X.σ (m + n) k q y w) := by
      intro q
      induction q with
      | zero => intro y w; exact HEq.rfl
      | succ q ih => intro y w; exact hσ (Nat.add_assoc m n q).symm _ _ (ih y _) _
    have hact : ∀ {a b : ℕ} (h : a = b) (g : Equiv.Perm (Fin a)) (g' : Equiv.Perm (Fin b)),
        (∀ i, (g' (Fin.cast h i) : ℕ) = g i) → ∀ (y : (X.X a).obj k) (z : (X.X b).obj k),
        HEq y z → HEq ((X.act a g).hom.app k y) ((X.act b g').hom.app k z) := by
      rintro a b rfl g g' hg y z h; cases h
      obtain rfl : g' = g := Equiv.ext fun i => Fin.ext (hg i)
      rfl
    have bL : ∀ {a b : ℕ} (g : Equiv.Perm (Fin a)) (g' : Equiv.Perm (Fin b)) (j : Fin a),
        Equiv.Perm.blockSum a b (g, g') (Fin.castAdd b j) = Fin.castAdd b (g j) := by
      intros
      simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
        MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
        Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
        Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left]
    have bR : ∀ {a b : ℕ} (g : Equiv.Perm (Fin a)) (g' : Equiv.Perm (Fin b)) (j : Fin b),
        Equiv.Perm.blockSum a b (g, g') (Fin.natAdd a j) = Fin.natAdd a (g' j) := by
      intros
      simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
        MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
        Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
        Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right]
    refine eq_of_heq ((hit p _ _).trans ((heq_of_eq (X.equivariant (m + n) p
      (Equiv.Perm.blockSum m n (1, γ)) τ k x v)).trans
      (hact (Nat.add_assoc m n p) _ _ (fun i => ?_) _ _ (hit p x v).symm)))
    refine Fin.addCases (fun j => ?_) (fun l => ?_) i
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
      · rw [show Fin.cast (Nat.add_assoc m n p) (Fin.castAdd p (Fin.castAdd n l)) =
          Fin.castAdd (n + p) l from Fin.ext rfl]
        simp only [bL, Fin.val_castAdd, Equiv.Perm.one_apply]
      · rw [show Fin.cast (Nat.add_assoc m n p) (Fin.castAdd p (Fin.natAdd m l)) =
          Fin.natAdd m (Fin.castAdd p l) from Fin.ext rfl]
        simp only [bL, bR, Fin.val_castAdd, Fin.val_natAdd]
    · rw [show Fin.cast (Nat.add_assoc m n p) (Fin.natAdd (m + n) l) =
        Fin.natAdd m (Fin.natAdd n l) from Fin.ext (Nat.add_assoc m n l)]
      simp only [bR, Fin.val_natAdd]
      omega

/-- The shift functor `shᵐ : Sp_sS → Sp_sS`, `f ↦ (f_{m+n})ₙ`; `sh = shift 1`.
See more: Schwede, Symmetric spectra, Example 3.9.
Catalogue: infrastructure (auxiliary for ht-con-induction-functor-left-adjoint-to-shift). -/
def shift (m : ℕ) : SymmetricSpectrum.{u} ⥤ SymmetricSpectrum.{u} where
  obj X := X.shiftObj m
  map f :=
    { app := fun n => f.app (m + n)
      base := fun n => f.base (m + n)
      act := fun n γ => f.act (m + n) (Equiv.Perm.blockSum m n (1, γ))
      σ := fun n => f.σ (m + n) }
  map_id _ := rfl
  map_comp _ _ := rfl

namespace Induction

/-- Transport a simplex of `Y` along an equality of levels.
See more: Schwede, Symmetric spectra, Example 3.17.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
def castX (Y : SymmetricSpectrum.{u}) {a b : ℕ} (h : a = b) {k : SimplexCategoryᵒᵖ}
    (y : (Y.X a).obj k) : (Y.X b).obj k :=
  h ▸ y

/-- The action of a product, elementwise.
See more: Schwede, Symmetric spectra, Example 3.17.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
private theorem act_mul_apply (Y : SymmetricSpectrum.{u}) (n : ℕ) (γ δ : Equiv.Perm (Fin n))
    (k : SimplexCategoryᵒᵖ) (y : (Y.X n).obj k) :
    (Y.act n (γ * δ)).hom.app k y = (Y.act n γ).hom.app k ((Y.act n δ).hom.app k y) := by
  rw [map_mul]
  rfl

/-- The identity permutation acts trivially, elementwise.
See more: Schwede, Symmetric spectra, Example 3.17.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
private theorem act_one_apply (Y : SymmetricSpectrum.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (y : (Y.X n).obj k) : (Y.act n 1).hom.app k y = y := by
  rw [map_one]
  rfl

variable (X : SymmetricSpectrum.{u})

/-- A generating simplex of level `n` of `⊳X`: the basepoint, or `γ ∧ x` with
`γ ∈ Σ₁₊ₚ`, `x ∈ Xₚ`, `1 + p = n`.
See more: Schwede, Symmetric spectra, Example 3.17.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
inductive Raw (n : ℕ) (k : SimplexCategoryᵒᵖ) : Type u where
  | base (s : (𝟙_ SSet.{u}).obj k)
  | elt (p : ℕ) (h : 1 + p = n) (γ : Equiv.Perm (Fin n)) (x : (X.X p).obj k)

variable {X}

/-- The value of a generating simplex under the map induced by `f : X → sh Y`:
`γ ∧ x ↦ γ · f(x)`.
See more: Schwede, Symmetric spectra, Example 3.17.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
def evr {Y : SymmetricSpectrum.{u}} (f : X ⟶ (shift 1).obj Y) {n : ℕ} {k : SimplexCategoryᵒᵖ}
    (t : Raw X n k) : (Y.X n).obj k :=
  match t with
  | .base s => (Y.base n).app k s
  | .elt p h γ x => (Y.act n γ).hom.app k (castX Y h ((f.app p).app k x))

variable (X) in
/-- Two generating simplices are identified when every map `X → sh Y` sends them to the
same simplex.
See more: Schwede, Symmetric spectra, Example 3.17.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
def Rel (n : ℕ) (k : SimplexCategoryᵒᵖ) (s t : Raw X n k) : Prop :=
  ∀ (Y : SymmetricSpectrum.{u}) (f : X ⟶ (shift 1).obj Y), evr f s = evr f t

/-- The simplicial operators on generating simplices.
See more: Schwede, Symmetric spectra, Example 3.17.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
def Raw.map {n : ℕ} {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (t : Raw X n k) :
    Raw X n k' :=
  match t with
  | .base s => .base ((𝟙_ SSet.{u}).map θ s)
  | .elt p h γ x => .elt p h γ ((X.X p).map θ x)

/-- `evr f` commutes with the simplicial operators.
See more: Schwede, Symmetric spectra, Example 3.17.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
private theorem evr_map {Y : SymmetricSpectrum.{u}} (f : X ⟶ (shift 1).obj Y) {n : ℕ}
    {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (t : Raw X n k) :
    evr f (t.map θ) = (Y.X n).map θ (evr f t) := by
  rcases t with s | ⟨p, rfl, γ, x⟩
  · exact NatTrans.naturality_apply (Y.base n) θ s
  · refine Eq.trans ?_ (NatTrans.naturality_apply (Y.act (1 + p) γ).hom θ _)
    exact congrArg (fun y => (Y.act (1 + p) γ).hom.app k' y)
      (NatTrans.naturality_apply (f.app p) θ x)

variable (X) in
/-- Level `n` of `⊳X`.
See more: Schwede, Symmetric spectra, Example 3.17.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
def level (n : ℕ) : SSet.{u} where
  obj k := Quot (Rel X n k)
  map θ := TypeCat.ofHom (Quot.lift (fun t => Quot.mk _ (t.map θ)) fun s t hst =>
    Quot.sound fun Y f => by rw [evr_map, evr_map, hst Y f])
  map_id k := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk t =>
    exact Quot.sound (r := Rel X n k) (a := t.map (𝟙 k)) (b := t) fun Y f => by
      rw [evr_map, Functor.map_id_apply]
  map_comp {k k' k''} θ θ' := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk t =>
    exact Quot.sound (r := Rel X n k'') (a := t.map (θ ≫ θ')) (b := (t.map θ).map θ')
      fun Y f => by rw [evr_map, evr_map, evr_map, Functor.map_comp_apply]

/-- Maps out of a level of `⊳X` are determined on generators.
See more: Schwede, Symmetric spectra, Example 3.17.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
private theorem level_hom_ext {n : ℕ} {Z : SSet.{u}} {f g : level X n ⟶ Z}
    (h : ∀ k (t : Raw X n k), f.app k (Quot.mk _ t) = g.app k (Quot.mk _ t)) : f = g :=
  NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk t => exact h k t)

/-- The map `⊳X → Y` induced by `f : X → sh Y`, on simplices.
See more: Schwede, Symmetric spectra, Example 3.17.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
def evQ {Y : SymmetricSpectrum.{u}} (f : X ⟶ (shift 1).obj Y) {n : ℕ}
    {k : SimplexCategoryᵒᵖ} (x : (level X n).obj k) : (Y.X n).obj k :=
  Quot.lift (evr f) (fun _ _ h => h Y f) x

/-- Two simplices of `⊳X` agreeing under every induced map are equal.
See more: Schwede, Symmetric spectra, Example 3.17.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
private theorem level_ext {n : ℕ} {k : SimplexCategoryᵒᵖ} (x y : (level X n).obj k)
    (h : ∀ (Y : SymmetricSpectrum.{u}) (f : X ⟶ (shift 1).obj Y), evQ f x = evQ f y) :
    x = y := by
  induction x using Quot.ind
  induction y using Quot.ind
  exact Quot.sound h

/-- The basepoint of level `n` of `⊳X`.
See more: Schwede, Symmetric spectra, Example 3.17.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
def baseL (n : ℕ) : 𝟙_ SSet.{u} ⟶ level X n where
  app _ := TypeCat.ofHom fun s => Quot.mk _ (.base s)
  naturality _ _ _ := rfl

/-- `γ` acting on a generating simplex, `γ · (δ ∧ x) = γδ ∧ x`.
See more: Schwede, Symmetric spectra, Example 3.17.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
def Raw.act {n : ℕ} {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n)) (t : Raw X n k) :
    Raw X n k :=
  match t with
  | .base s => .base s
  | .elt p h δ x => .elt p h (γ * δ) x

/-- `evr f` is equivariant.
See more: Schwede, Symmetric spectra, Example 3.17.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
private theorem evr_act {Y : SymmetricSpectrum.{u}} (f : X ⟶ (shift 1).obj Y) {n : ℕ}
    {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n)) (t : Raw X n k) :
    evr f (t.act γ) = (Y.act n γ).hom.app k (evr f t) := by
  cases t with
  | base s => exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Y.act_base n γ) k) s).symm
  | elt p h δ x => exact act_mul_apply _ _ _ _ _ _

/-- `γ` acting on level `n` of `⊳X`.
See more: Schwede, Symmetric spectra, Example 3.17.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
def actMap (n : ℕ) (γ : Equiv.Perm (Fin n)) : level X n ⟶ level X n where
  app k := TypeCat.ofHom (Quot.lift (fun t => Quot.mk _ (t.act γ)) fun s t h =>
    Quot.sound fun Y f => by rw [evr_act, evr_act, h Y f])
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk t => cases t <;> rfl

/-- `actMap` is multiplicative.
See more: Schwede, Symmetric spectra, Example 3.17.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
private theorem actMap_mul (n : ℕ) (γ δ : Equiv.Perm (Fin n)) :
    actMap (X := X) n δ ≫ actMap n γ = actMap n (γ * δ) :=
  level_hom_ext fun k t => by
    cases t with
    | base s => rfl
    | elt p h ε x =>
      change Quot.mk _ (Raw.elt p h (γ * (δ * ε)) x) = Quot.mk _ (Raw.elt p h (γ * δ * ε) x)
      rw [mul_assoc]

/-- `actMap` is unital.
See more: Schwede, Symmetric spectra, Example 3.17.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
private theorem actMap_one (n : ℕ) : actMap (X := X) n 1 = 𝟙 _ :=
  level_hom_ext fun k t => by
    cases t with
    | base s => rfl
    | elt p h ε x =>
      change Quot.mk _ (Raw.elt p h (1 * ε) x) = Quot.mk _ (Raw.elt p h ε x)
      rw [one_mul]

/-- The `Σₙ`-action on level `n` of `⊳X`.
See more: Schwede, Symmetric spectra, Example 3.17.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
def actHom (n : ℕ) : Equiv.Perm (Fin n) →* Aut (level X n) where
  toFun γ := ⟨actMap n γ, actMap n γ⁻¹, by rw [actMap_mul, inv_mul_cancel, actMap_one],
    by rw [actMap_mul, mul_inv_cancel, actMap_one]⟩
  map_one' := Iso.ext (actMap_one n)
  map_mul' γ δ := Iso.ext (actMap_mul n γ δ).symm

/-- `evQ f` is equivariant.
See more: Schwede, Symmetric spectra, Example 3.17.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
private theorem evQ_act {Y : SymmetricSpectrum.{u}} (f : X ⟶ (shift 1).obj Y) {n : ℕ}
    {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n)) (x : (level X n).obj k) :
    evQ f ((actHom n γ).hom.app k x) = (Y.act n γ).hom.app k (evQ f x) := by
  induction x using Quot.ind with | mk t => exact evr_act f γ t

/-- The structure map on a generating simplex, `(γ ∧ x) ∧ t ↦ (γ + 1) ∧ σₚ(x ∧ t)`.
See more: Schwede, Symmetric spectra, Example 3.17.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
def Raw.shift {n : ℕ} {k : SimplexCategoryᵒᵖ} (t : Raw X n k) (s : (Δ[1] : SSet.{u}).obj k) :
    Raw X (n + 1) k :=
  match t with
  | .base b => .base b
  | .elt p h γ x => .elt (p + 1) (by omega) (Equiv.Perm.blockSum n 1 (γ, 1))
      ((X.σ p).app k ⟨x, s⟩)

/-- `evr f` commutes with the structure maps.
See more: Schwede, Symmetric spectra, Example 3.17.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
private theorem evr_shift {Y : SymmetricSpectrum.{u}} (f : X ⟶ (shift 1).obj Y) {n : ℕ}
    {k : SimplexCategoryᵒᵖ} (t : Raw X n k) (s : (Δ[1] : SSet.{u}).obj k) :
    evr f (t.shift s) = (Y.σ n).app k ⟨evr f t, s⟩ := by
  rcases t with b | ⟨p, rfl, γ, x⟩
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Y.σ_base n) k) ⟨b, s⟩).symm
  · have e := Y.equivariant (1 + p) 1 γ 1 k ((f.app p).app k x) fun _ => s
    have hf := ConcreteCategory.congr_hom (NatTrans.congr_app (f.σ p) k) ⟨x, s⟩
    refine Eq.trans ?_ e.symm
    change (Y.act (1 + p + 1) _).hom.app k ((f.app (p + 1)).app k ((X.σ p).app k ⟨x, s⟩)) =
      (Y.act (1 + p + 1) _).hom.app k ((Y.σ (1 + p)).app k ⟨(f.app p).app k x, s⟩)
    exact congrArg (fun y => (Y.act (1 + p + 1) (Equiv.Perm.blockSum (1 + p) 1 (γ, 1))).hom.app k y)
      hf

/-- The structure maps of `⊳X`.
See more: Schwede, Symmetric spectra, Example 3.17.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
def σL (n : ℕ) : level X n ⊗ Δ[1] ⟶ level X (n + 1) where
  app k := TypeCat.ofHom fun xs => Quot.lift (fun t => Quot.mk _ (t.shift xs.2))
    (fun s t h => Quot.sound fun Y f => by rw [evr_shift, evr_shift, h Y f]) xs.1
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun ⟨x, s⟩ => by
    induction x using Quot.ind with | mk t =>
    rcases t with b | ⟨p, h, γ, x⟩
    · rfl
    · exact congrArg (fun y => (Quot.mk (Rel X (n + 1) k') (Raw.elt (p + 1) (by omega)
        (Equiv.Perm.blockSum n 1 (γ, 1)) y) : (level X (n + 1)).obj k'))
        (NatTrans.naturality_apply (X.σ p) θ ⟨x, s⟩)

/-- `evQ f` commutes with the structure maps.
See more: Schwede, Symmetric spectra, Example 3.17.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
private theorem evQ_σ {Y : SymmetricSpectrum.{u}} (f : X ⟶ (shift 1).obj Y) {n : ℕ}
    {k : SimplexCategoryᵒᵖ} (x : (level X n).obj k) (s : (Δ[1] : SSet.{u}).obj k) :
    evQ f ((σL n).app k ⟨x, s⟩) = (Y.σ n).app k ⟨evQ f x, s⟩ := by
  induction x using Quot.ind with | mk t => exact evr_shift f t s

/-- `evQ f` commutes with the iterated structure maps.
See more: Schwede, Symmetric spectra, Example 3.17.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
private theorem evQ_iter {Y : SymmetricSpectrum.{u}} (f : X ⟶ (shift 1).obj Y) (n : ℕ)
    (k : SimplexCategoryᵒᵖ) : ∀ (m : ℕ) (x : (level X n).obj k)
    (v : Fin m → (Δ[1] : SSet.{u}).obj k),
    evQ f (iterStructureMap σL n k m x v) = iterStructureMap Y.σ n k m (evQ f x) v := by
  intro m
  induction m with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro x v
    refine (evQ_σ f _ _).trans ?_
    exact congrArg (fun y => (Y.σ (n + m)).app k ⟨y, v (Fin.last m)⟩) (ih x (Fin.init v))

/-- `evQ f` commutes with the simplicial operators.
See more: Schwede, Symmetric spectra, Example 3.17.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
private theorem evQ_map {Y : SymmetricSpectrum.{u}} (f : X ⟶ (shift 1).obj Y) {n : ℕ}
    {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (x : (level X n).obj k) :
    evQ f ((level X n).map θ x) = (Y.X n).map θ (evQ f x) := by
  induction x using Quot.ind with | mk t => exact evr_map f θ t

/-- `evr f (1 ∧ x) = f x`.
See more: Schwede, Symmetric spectra, Example 3.17.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
private theorem evr_unit {Y : SymmetricSpectrum.{u}} (f : X ⟶ (shift 1).obj Y) (p : ℕ)
    {k : SimplexCategoryᵒᵖ} (x : (X.X p).obj k) :
    evr f (Raw.elt p rfl 1 x) = (f.app p).app k x :=
  act_one_apply Y (1 + p) k _

/-- The inclusion `Xₚ → (⊳X)₁₊ₚ`, `x ↦ 1 ∧ x`.
See more: Schwede, Symmetric spectra, Example 3.17.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
def unitL (p : ℕ) : X.X p ⟶ level X (1 + p) where
  app _ := TypeCat.ofHom fun x => Quot.mk _ (Raw.elt p rfl 1 x)
  naturality _ _ _ := rfl

end Induction

open Induction

/-- The induced spectrum `⊳X` (Schwede's levelwise formula): `(⊳X)₀ = *`, and `(⊳X)₁₊ₙ =
Σ⁺₁₊ₙ ∧_{1×Σn} Xₙ`, generated by the basepoint and the simplices `γ ∧ x` (`γ ∈ Σ₁₊ₙ`, `x ∈ Xₙ`),
`Σ₁₊ₙ` acting by `γ' · (γ ∧ x) = γ'γ ∧ x`, with structure map `(γ ∧ x) ∧ t ↦ (γ + 1) ∧ σₙ(x ∧ t)`.
Two generators are identified when every map `X → sh Y` sends them to the same simplex of `Y`
(`γ ∧ x ↦ γ · f(x)`); the balanced-smash relations `γ(1 × τ) ∧ x = γ ∧ τx`, `γ ∧ * = *` are
of this kind, and the quotient map into `Σ⁺₁₊ₙ ∧_{1×Σn} Xₙ` is such a map, so none other are.
See more: Schwede, Symmetric spectra, Example 3.17.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
def inducedSpectrum (X : SymmetricSpectrum.{u}) : SymmetricSpectrum.{u} where
  X := level X
  base := baseL
  act := actHom
  act_base _ _ := rfl
  σ := σL
  σ_base _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  σ_boundary n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, b⟩ =>
    level_ext _ _ fun Y f => (evQ_σ f x _).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Y.σ_boundary n) k) ⟨evQ f x, b⟩))
  equivariant n m γ τ k x w := level_ext _ _ fun Y f => by
    rw [evQ_iter, evQ_act, evQ_act, evQ_iter]
    exact Y.equivariant n m γ τ k (evQ f x) w

/-- The unit `X → sh(⊳X)`, `x ↦ 1 ∧ x` in level `1 + n`.
See more: Schwede, Symmetric spectra, Example 3.17.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
def inductionUnit (X : SymmetricSpectrum.{u}) : X ⟶ (shift 1).obj (inducedSpectrum X) where
  app := unitL
  base p := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun s => by
    refine level_ext _ _ fun Y f => ?_
    exact (evr_unit f p _).trans (ConcreteCategory.congr_hom (NatTrans.congr_app (f.base p) k) s))
  act p γ := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => by
    refine level_ext _ _ fun Y f => ?_
    exact (evr_unit f p _).trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (f.act p γ) k) x).trans
      (congrArg (fun g => (Y.act (1 + p) g).hom.app k ((f.app p).app k x)) (mul_one _).symm)))
  σ p := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ =>
    congrArg (fun g => (Quot.mk (Rel X (1 + p + 1) k) (Raw.elt (p + 1) (by omega) g
      ((X.σ p).app k ⟨x, t⟩)) : (level X (1 + p + 1)).obj k))
      (map_one (Equiv.Perm.blockSum (1 + p) 1)).symm)

/-- The map `⊳X → Y` adjoint to `f : X → sh Y`, `γ ∧ x ↦ γ · f(x)`.
See more: Schwede, Symmetric spectra, Example 3.17.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
def inductionDesc {X Y : SymmetricSpectrum.{u}} (f : X ⟶ (shift 1).obj Y) :
    inducedSpectrum X ⟶ Y where
  app _ :=
    { app _ := TypeCat.ofHom (evQ f)
      naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x => evQ_map f θ x }
  base _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  act _ γ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x => evQ_act f γ x)
  σ _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun ⟨x, s⟩ => evQ_σ f x s)

/-- The adjunction bijection `Sp(⊳X, Y) ≃ Sp(X, sh Y)`, `h ↦ sh(h) ∘ η`.
See more: Schwede, Symmetric spectra, Example 3.17.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
def inductionHomEquiv (X Y : SymmetricSpectrum.{u}) :
    (inducedSpectrum X ⟶ Y) ≃ (X ⟶ (shift 1).obj Y) where
  toFun h := inductionUnit X ≫ (shift 1).map h
  invFun f := inductionDesc f
  left_inv h := by
    refine Hom.ext (funext fun n => level_hom_ext fun k t => ?_)
    rcases t with s | ⟨p, rfl, γ, x⟩
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (h.base n) k) s).symm
    · have e : (Quot.mk _ (Raw.elt p rfl γ x) : (level X (1 + p)).obj k) =
          ((inducedSpectrum X).act (1 + p) γ).hom.app k (Quot.mk _ (Raw.elt p rfl 1 x)) := by
        change _ = Quot.mk _ (Raw.elt p rfl (γ * 1) x)
        rw [mul_one]
      exact ((congrArg (fun z => (h.app (1 + p)).app k z) e).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (h.act (1 + p) γ) k) _)).symm
  right_inv f := Hom.ext (funext fun p => NatTrans.ext (funext fun k =>
    ConcreteCategory.hom_ext _ _ fun x => evr_unit f p x))

/-- The adjunction `⊳ ⊣ sh`, with `⊳` the functor `X ↦ ⊳X` built from `inductionHomEquiv`.
See more: Schwede, Symmetric spectra, Example 3.17.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
def inductionAdjunction :
    Adjunction.leftAdjointOfEquiv inductionHomEquiv (fun _ _ _ _ _ => by
      simp only [inductionHomEquiv, Equiv.coe_fn_mk, Functor.map_comp, Category.assoc]) ⊣
      shift.{u} 1 :=
  Adjunction.adjunctionOfEquivLeft _ _

/-- The shift `sh = shift 1` is a right adjoint: its left adjoint is induction `⊳`.
See more: Schwede, Symmetric spectra, Example 3.17.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
instance isRightAdjoint_shift_one : (shift.{u} 1).IsRightAdjoint := ⟨_, ⟨inductionAdjunction⟩⟩

/-- The induction functor `⊳`, left adjoint to `sh` (`inductionAdjunction`):
`(⊳X)₀ = *`, `(⊳X)₁₊ₙ = Σ⁺₁₊ₙ ∧_{1×Σn} Xₙ` (`inducedSpectrum`).
See more: Schwede, Symmetric spectra, Example 3.17.
Catalogue: ht-con-induction-functor-left-adjoint-to-shift. -/
def inductionFunctor : SymmetricSpectrum.{u} ⥤ SymmetricSpectrum.{u} :=
  Adjunction.leftAdjointOfEquiv inductionHomEquiv fun _ _ _ _ _ => by
    simp only [inductionHomEquiv, Equiv.coe_fn_mk, Functor.map_comp, Category.assoc]

/-- The adjunction `Fₙ ⊣ Evₙ`: `Gₙ ⊣ Evₙ` on symmetric sequences composed with `S ⊗ (−) ⊣ U`.
See more: Schwede, Symmetric spectra, p. 187-188, unnumbered (before Proposition 8.40).
Catalogue: ht-con-the-free-spectrum-cotriple-p-and-its-adjunction-counit. -/
noncomputable def freeEvAdjunction (n : ℕ) [toSymmetricSequence.{u}.IsRightAdjoint] :
    free.{u} n ⊣ ev n :=
  (evaluationAdjunctionRight PointedSSet.{u} (⟨n⟩ : PermutationCategory)).comp
    (Adjunction.ofIsRightAdjoint toSymmetricSequence)

/-- The levels functor `Sp_sS → ∏ₙ S∗`, `X ↦ (Xₙ)ₙ`.
See more: Schwede, Symmetric spectra, p. 187-188, unnumbered (before Proposition 8.40).
Catalogue: ht-con-the-free-spectrum-cotriple-p-and-its-adjunction-counit. -/
def levels : SymmetricSpectrum.{u} ⥤ (ℕ → PointedSSet.{u}) := Functor.pi' fun n => ev n

/-- The wedge of free spectra `(Kₙ)ₙ ↦ ⋁ₙ Fₙ Kₙ`, left adjoint to `levels`.
See more: Schwede, Symmetric spectra, p. 187-188, unnumbered (before Proposition 8.40).
Catalogue: ht-con-the-free-spectrum-cotriple-p-and-its-adjunction-counit. -/
noncomputable def wedgeOfFrees [toSymmetricSequence.{u}.IsRightAdjoint]
    [HasCoproductsOfShape ℕ SymmetricSpectrum.{u}] : (ℕ → PointedSSet) ⥤ SymmetricSpectrum.{u} where
  obj K := ∐ fun n => (free n).obj (K n)
  map f := Limits.Sigma.map fun n => (free n).map (f n)
  map_id _ := Limits.Sigma.hom_ext _ _ fun n => by
    simp only [Pi.id_apply, CategoryTheory.Functor.map_id, Sigma.map_id, Category.comp_id]
  map_comp _ _ := Limits.Sigma.hom_ext _ _ fun n => by
    simp only [Pi.comp_apply, Functor.map_comp, Sigma.ι_map, Category.assoc, Sigma.ι_map_assoc]

/-- The adjunction `⋁ₙ Fₙ(−ₙ) ⊣ levels`, summandwise the adjunctions `Fₙ ⊣ Evₙ`.
See more: Schwede, Symmetric spectra, p. 187-188, unnumbered (before Proposition 8.40).
Catalogue: ht-con-the-free-spectrum-cotriple-p-and-its-adjunction-counit. -/
noncomputable def wedgeOfFreesAdjunction [toSymmetricSequence.{u}.IsRightAdjoint]
    [HasCoproductsOfShape ℕ SymmetricSpectrum.{u}] : wedgeOfFrees.{u} ⊣ levels.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun K X =>
        { toFun := fun f n =>
            (freeEvAdjunction n).homEquiv _ _ (Limits.Sigma.ι (fun k => (free k).obj (K k)) n ≫ f)
          invFun := fun g =>
            Limits.Sigma.desc fun n => ((freeEvAdjunction n).homEquiv _ _).symm (g n)
          left_inv := fun f => Limits.Sigma.hom_ext _ _ fun n => by
            simp only [Equiv.symm_apply_apply, colimit.ι_desc, Cofan.mk_pt, Cofan.mk_ι_app]
          right_inv := fun g => funext fun n => by
            simp only [Limits.Sigma.ι_desc]; exact Equiv.apply_symm_apply _ _ }
      homEquiv_naturality_left_symm := fun {K' K X} f g => Limits.Sigma.hom_ext _ _ fun n => by
        show Limits.Sigma.ι _ n ≫ Limits.Sigma.desc (fun k => ((freeEvAdjunction k).homEquiv
            (K' k) X).symm (f k ≫ g k)) = Limits.Sigma.ι (fun k => (free k).obj (K' k)) n ≫
          Limits.Sigma.map (fun k => (free k).map (f k)) ≫ Limits.Sigma.desc (fun k =>
            ((freeEvAdjunction k).homEquiv (K k) X).symm (g k))
        simp only [Limits.Sigma.ι_desc, Limits.Sigma.ι_map_assoc]
        exact (freeEvAdjunction n).homEquiv_naturality_left_symm (f n) (g n)
      homEquiv_naturality_right := fun {K X Y} f g => funext fun n => by
        show (freeEvAdjunction n).homEquiv (K n) Y
            (Limits.Sigma.ι (fun k => (free k).obj (K k)) n ≫ f ≫ g) = (freeEvAdjunction n).homEquiv
            (K n) X (Limits.Sigma.ι (fun k => (free k).obj (K k)) n ≫ f) ≫ (ev n).map g
        exact (congrArg ((freeEvAdjunction n).homEquiv (K n) Y)
          (Category.assoc (Limits.Sigma.ι (fun k => (free k).obj (K k)) n) f g).symm).trans
          ((freeEvAdjunction n).homEquiv_naturality_right _ g) }

/-- The cotriple `PX = ⋁ₙ Fₙ Xₙ` (comonad of `⋁ₙ Fₙ(−ₙ) ⊣ levels`), `ε` adjoint to `𝟙 Xₙ` on Fₙ Xₙ.
See more: Schwede, Symmetric spectra, p. 187-188, unnumbered (before Proposition 8.40).
Catalogue: ht-con-the-free-spectrum-cotriple-p-and-its-adjunction-counit. -/
noncomputable def freeCotriple [toSymmetricSequence.{u}.IsRightAdjoint]
    [HasCoproductsOfShape ℕ SymmetricSpectrum.{u}] : Comonad SymmetricSpectrum.{u} :=
  wedgeOfFreesAdjunction.toComonad

/-- `σ ∈ Σₘ` acting on `Xₘ`, as a based map `Evₘ X → Evₘ X`.
See more: Schwede, Symmetric spectra, Example 3.20, eq. (3.22) and surrounding discussion.
Catalogue: ht-con-right-m-action-on-the-free-coordinates-of-a-free-symmetric-s. -/
def evAct (X : SymmetricSpectrum.{u}) (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    (ev m).obj X ⟶ (ev m).obj X :=
  Under.homMk (X.act m σ).hom (X.act_base m σ)

/-- The endomorphism `− · σ` of `F_m K`, adjoint to `K → (F_m K)_m`, `k ↦ σ · η(k)`.
See more: Schwede, Symmetric spectra, Example 3.20, eq. (3.22) and surrounding discussion.
Catalogue: ht-con-right-m-action-on-the-free-coordinates-of-a-free-symmetric-s. -/
noncomputable def freeRightActHom (m : ℕ) (K : PointedSSet) [toSymmetricSequence.{u}.IsRightAdjoint]
    (σ : Equiv.Perm (Fin m)) : (free m).obj K ⟶ (free m).obj K :=
  ((freeEvAdjunction m).homEquiv _ _).symm ((freeEvAdjunction m).unit.app K ≫ evAct _ m σ)

/-- The right `Σm`-action `[γ ∧ x] · σ = [γ(σ + 1) ∧ x]` on `F_m K` by automorphisms (from `Σmᵐᵒᵖ`).
See more: Schwede, Symmetric spectra, Example 3.20, eq. (3.22) and surrounding discussion.
Catalogue: ht-con-right-m-action-on-the-free-coordinates-of-a-free-symmetric-s. -/
noncomputable def freeRightAct (m : ℕ) (K : PointedSSet.{u})
    [toSymmetricSequence.{u}.IsRightAdjoint] :
    (Equiv.Perm (Fin m))ᵐᵒᵖ →* Aut ((free m).obj K) :=
  have hR (σ : Equiv.Perm (Fin m)) : (freeEvAdjunction m).homEquiv _ _ (freeRightActHom m K σ)
      = (freeEvAdjunction m).unit.app K ≫ evAct _ m σ := Equiv.apply_symm_apply _ _
  have hev (σ τ) : evAct ((free m).obj K) m σ ≫ evAct _ m τ = evAct _ m (τ * σ) :=
    Under.UnderMorphism.ext (congrArg Iso.hom (map_mul (((free m).obj K).act m) τ σ)).symm
  have hnat (σ) (f : (free m).obj K ⟶ (free m).obj K) : evAct _ m σ ≫ (ev m).map f =
      (ev m).map f ≫ evAct _ m σ :=
    Under.UnderMorphism.ext (f.act m σ)
  (Aut.unitsEndEquivAut _).toMonoidHom.comp <| MonoidHom.toHomUnits
    { toFun := fun σ => freeRightActHom m K σ.unop
      map_one' := ((freeEvAdjunction m).homEquiv _ _).injective <| by
        show (freeEvAdjunction m).homEquiv _ _ (freeRightActHom m K 1) =
          (freeEvAdjunction m).homEquiv _ _ (𝟙 _)
        rw [hR, Adjunction.homEquiv_id, show evAct ((free m).obj K) m 1 = 𝟙 _ from
          Under.UnderMorphism.ext (congrArg Iso.hom (map_one (((free m).obj K).act m)))]
        exact Category.comp_id _
      map_mul' := fun σ τ => ((freeEvAdjunction m).homEquiv _ _).injective <| by
        show (freeEvAdjunction m).homEquiv _ _ (freeRightActHom m K (τ.unop * σ.unop)) =
          (freeEvAdjunction m).homEquiv _ _
            (freeRightActHom m K τ.unop ≫ freeRightActHom m K σ.unop)
        rw [Adjunction.homEquiv_naturality_right, hR, hR, Category.assoc, hnat, ← Category.assoc,
          ← Adjunction.homEquiv_unit, hR, Category.assoc, hev] }

end SSet.SymmetricSpectrum

/-- An `I`-set: a functor from Schwede's `I` (the sets `{1, …, n}`, `n ≥ 0`, injections) to sets.
See more: Schwede, Symmetric spectra, Exercise E.I.59(i), unnumbered.
Catalogue: ht-def-i-set. -/
abbrev FinInjOmega.ISet : Type 1 := FinInjOmega.FinitePart ⥤ Type
