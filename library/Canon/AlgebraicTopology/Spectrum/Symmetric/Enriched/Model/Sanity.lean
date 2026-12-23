import Canon.AlgebraicTopology.Spectrum.Symmetric.Enriched.Model
import Canon.AlgebraicTopology.Spectrum.Symmetric.LevelEquivalence
import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject

universe v u

open CategoryTheory Limits MonoidalCategory Simplicial HomotopicalAlgebra

namespace CategoryTheory.SimplicialCategory.SymmetricSpectrum.ModelSanity

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [HasZeroMorphisms C]

/-- `sh₀X = X`: the identifications `X_{0+n} = Xₙ` form a morphism of symmetric spectra
`sh₀X → X` (compatible with the `Σₙ`-actions and structure maps), an isomorphism in every level.
Catalogue: ht-con-shift-of-a-spectrum-2. -/
theorem shift_zero_levelIso (X : SymmetricSpectrum C) :
    ∃ f : X.shift 0 ⟶ X, ∀ n, IsIso (Hom.app f n) := by
  have bR : ∀ {a b : ℕ} (g : Equiv.Perm (Fin a)) (g' : Equiv.Perm (Fin b)) (j : Fin b),
      Equiv.Perm.blockSum a b (g, g') (Fin.natAdd a j) = Fin.natAdd a (g' j) := by
    intros
    simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
      MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
      Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
      Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right]
  have hγ : ∀ n (γ : Equiv.Perm (Fin n)) (i : Fin (0 + n)),
      (γ (Fin.cast (Nat.zero_add n) i) : ℕ) = Equiv.Perm.blockSum 0 n (1, γ) i := by
    intro n γ i
    refine Fin.addCases (fun l => l.elim0) (fun l => ?_) i
    rw [bR, show Fin.cast (Nat.zero_add n) (Fin.natAdd 0 l) = l from Fin.ext (Nat.zero_add _)]
    simp only [Fin.val_natAdd, Nat.zero_add]
  have hact : ∀ {a b : ℕ} (h : a = b) (g : Equiv.Perm (Fin a)) (g' : Equiv.Perm (Fin b)),
      (∀ i, (g' (Fin.cast h i) : ℕ) = g i) →
      (X.act a g).hom ≫ eqToHom (congrArg X.X h) = eqToHom (congrArg X.X h) ≫ (X.act b g').hom := by
    rintro a b rfl g g' hg
    obtain rfl : g' = g := Equiv.ext fun i => Fin.ext (hg i)
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  have hσ : ∀ {a b : ℕ} (h : a = b),
      X.σ a ≫ eHomWhiskerLeft SSet.{v} (X.X a) (eqToHom (congrArg X.X (congrArg (· + 1) h))) =
        X.σ b ≫ eHomWhiskerRight SSet.{v} (eqToHom (congrArg X.X h)) (X.X (b + 1)) := by
    rintro a b rfl
    simp only [eqToHom_refl, eHomWhiskerLeft_id, eHomWhiskerRight_id]
  refine ⟨show Hom _ _ from ⟨fun n => eqToHom (congrArg X.X (Nat.zero_add n)),
    fun n γ => hact (Nat.zero_add n) (Equiv.Perm.blockSum 0 n (1, γ)) γ (hγ n γ),
    fun n => hσ (Nat.zero_add n)⟩, fun n => ?_⟩
  exact inferInstanceAs (IsIso (eqToHom (congrArg X.X (Nat.zero_add n))))

/-- `Σₙ` acts on `(sh₁X)ₙ = X_{1+n}` through `1 + γ`: the transposition `(0 1) ∈ Σ₂` acts on
`(sh₁X)₂ = X₃` as the transposition `(1 2) ∈ Σ₃`, fixing the shifted coordinate `0`.
Catalogue: ht-con-shift-of-a-spectrum-2. -/
theorem shift_one_act_swap (X : SymmetricSpectrum C) :
    (X.shift 1).act 2 (Equiv.swap 0 1) = X.act 3 (Equiv.swap 1 2) :=
  congrArg (X.act 3) (by decide : (Equiv.Perm.blockSum 1 2 (1, Equiv.swap 0 1) :
    Equiv.Perm (Fin 3)) = Equiv.swap 1 2)

/-- `Σₘ` acts on `shₘX` through the shifted coordinates (`τ + 1`): the transposition
`(0 1) ∈ Σ₂` acts on `(sh₂X)₁ = X₃` as the transposition `(0 1) ∈ Σ₃`.
Catalogue: ht-con-shift-of-a-spectrum-2. -/
theorem shiftAct_two_swap (X : SymmetricSpectrum C) :
    X.shiftAct 2 (Equiv.swap 0 1) 1 = X.act 3 (Equiv.swap 0 1) :=
  congrArg (X.act 3) (by decide : (Equiv.Perm.blockSum 2 1 (Equiv.swap 0 1, 1) :
    Equiv.Perm (Fin 3)) = Equiv.swap 0 1)

/-- The structure-map square of a morphism `f` of `SpC`, read on `j`-simplices in `C_j`:
`σₙ(t) ≫ fₙ₊₁ = fₙ ≫ σₙ(t)`.
Catalogue: ht-con-shift-of-a-spectrum-2. -/
theorem hom_σ_level {X Y : SymmetricSpectrum C} (f : X ⟶ Y) (n : ℕ) (j : SimplexCategoryᵒᵖ)
    (t : (Δ[1] : SSet.{v}).obj j) :
    levelHom (C := C) ((X.σ n).app j t) ≫ (toLevel C j).map (Hom.app f (n + 1)) =
      (toLevel C j).map (Hom.app f n) ≫ levelHom (C := C) ((Y.σ n).app j t) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.σ f n) j) t

/-- The structure-map square of a levelwise family is checked on `j`-simplices in `C_j`.
Catalogue: ht-con-shift-of-a-spectrum-2. -/
theorem σ_ext {X Y : SymmetricSpectrum C} {n : ℕ} (a : X.X n ⟶ Y.X n)
    (b : X.X (n + 1) ⟶ Y.X (n + 1))
    (h : ∀ j (t : (Δ[1] : SSet.{v}).obj j),
      levelHom (C := C) ((X.σ n).app j t) ≫ (toLevel C j).map b =
        (toLevel C j).map a ≫ levelHom (C := C) ((Y.σ n).app j t)) :
    X.σ n ≫ eHomWhiskerLeft SSet.{v} (X.X n) b =
      Y.σ n ≫ eHomWhiskerRight SSet.{v} a (Y.X (n + 1)) := by
  ext j t
  exact h j t

/-- The block sum `γ + γ'` on the first block.
Catalogue: ht-con-shift-of-a-spectrum-2. -/
theorem blockSum_castAdd {a b : ℕ} (g : Equiv.Perm (Fin a)) (g' : Equiv.Perm (Fin b)) (j : Fin a) :
    Equiv.Perm.blockSum a b (g, g') (Fin.castAdd b j) = Fin.castAdd b (g j) := by
  simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
    Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left]

/-- The block sum `γ + γ'` on the second block.
Catalogue: ht-con-shift-of-a-spectrum-2. -/
theorem blockSum_natAdd {a b : ℕ} (g : Equiv.Perm (Fin a)) (g' : Equiv.Perm (Fin b)) (j : Fin b) :
    Equiv.Perm.blockSum a b (g, g') (Fin.natAdd a j) = Fin.natAdd a (g' j) := by
  simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
    Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right]

/-- The values of the block sum `γ + γ'`.
Catalogue: ht-con-shift-of-a-spectrum-2. -/
theorem blockSum_val {a b : ℕ} (g : Equiv.Perm (Fin a)) (g' : Equiv.Perm (Fin b))
    (i : Fin (a + b)) :
    (Equiv.Perm.blockSum a b (g, g') i : ℕ) =
      if h : (i : ℕ) < a then (g ⟨i, h⟩ : ℕ) else a + g' ⟨i - a, by omega⟩ := by
  refine Fin.addCases (fun j => ?_) (fun l => ?_) i
  · rw [blockSum_castAdd, dif_pos (by simp)]; rfl
  · rw [blockSum_natAdd, dif_neg (by simp)]
    simp only [Fin.val_natAdd, Nat.add_sub_cancel_left]

/-- `(τ + 1ₙ) + 1₁ = τ + 1ₙ₊₁` in `Σ_{m+n+1}`.
Catalogue: ht-con-shift-of-a-spectrum-2. -/
theorem blockSum_left_one (m n : ℕ) (τ : Equiv.Perm (Fin m)) :
    (Equiv.Perm.blockSum (m + n) 1 (Equiv.Perm.blockSum m n (τ, 1), 1) :
      Equiv.Perm (Fin (m + n + 1))) = Equiv.Perm.blockSum m (n + 1) (τ, 1) := by
  ext i
  simp only [blockSum_val, Equiv.Perm.one_apply]
  split_ifs <;> simp_all; omega

omit [SimplicialCategory C] [HasZeroMorphisms C] in
/-- Commuting permutations act by commuting automorphisms.
Catalogue: ht-con-shift-of-a-spectrum-2. -/
theorem act_comm {A : C} {n : ℕ} (ρ : Equiv.Perm (Fin n) →* Aut A) {a b : Equiv.Perm (Fin n)}
    (h : a * b = b * a) : (ρ a).hom ≫ (ρ b).hom = (ρ b).hom ≫ (ρ a).hom := by
  change (ρ b * ρ a).hom = (ρ a * ρ b).hom
  rw [← map_mul, ← map_mul, h]

/-- The action of `τ ∈ Σₘ` on `shₘX` as a morphism of symmetric spectra `shₘX → shₘX`: levelwise
`shiftAct X m τ`, which commutes with the `Σₙ`-actions (block sums commute) and with the
structure maps (`σ_{m+n}` is equivariant and `(τ + 1ₙ) + 1₁ = τ + 1ₙ₊₁`).
Catalogue: ht-con-shift-of-a-spectrum-2. -/
def shiftActHom (X : SymmetricSpectrum C) (m : ℕ) (τ : Equiv.Perm (Fin m)) :
    X.shift m ⟶ X.shift m :=
  show Hom _ _ from ⟨fun n => (X.shiftAct m τ n).hom, fun n γ => act_comm (X.act (m + n)) (by
    change Equiv.Perm.blockSum m n (1, γ) * Equiv.Perm.blockSum m n (τ, 1) =
      Equiv.Perm.blockSum m n (τ, 1) * Equiv.Perm.blockSum m n (1, γ)
    rw [← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, one_mul, mul_one, one_mul, mul_one]),
    fun n => σ_ext _ _ fun j t => by
      have h := X.equivariant (m + n) 1 (Equiv.Perm.blockSum m n (τ, 1)) 1 j (fun _ => t)
      rw [blockSum_left_one] at h
      have e1 := Category.id_comp (obj := EnrichedLevel C j)
        (levelHom (C := C) ((X.σ (m + n)).app j t))
      exact ((congrArg (· ≫ _) e1).symm.trans h.symm).trans
        (congrArg (_ ≫ ·) e1)⟩

/-- Morphisms of `SpC` agreeing in every level are equal.
Catalogue: ht-con-shift-of-a-spectrum-2. -/
theorem hom_ext {X Y : SymmetricSpectrum C} {f g : X ⟶ Y} (h : ∀ n, Hom.app f n = Hom.app g n) :
    f = g := by
  obtain ⟨a, _, _⟩ := f
  obtain ⟨b, _, _⟩ := g
  obtain rfl : a = b := funext h
  rfl

omit [HasZeroMorphisms C] in
/-- `θ^*` sends the degenerate `k`-simplex of `g` to its degenerate `j`-simplex.
Catalogue: ht-con-function-spectrum-hom-c-of-symmetric-spectra-in-c. -/
theorem levelMap_toLevel {a b : C} {k j : SimplexCategoryᵒᵖ} (θ : k ⟶ j) (g : a ⟶ b) :
    (levelMap C θ).map ((toLevel C k).map g) = (toLevel C j).map g :=
  (NatTrans.naturality_apply (eHomEquiv SSet.{v} g) θ PUnit.unit).symm

/-- Postcomposition `map_C(X, Y₁) ⟶ map_C(X, Y₂)` with a morphism `φ : Y₁ ⟶ Y₂` of `SpC`:
`(fₘ)ₘ ↦ (fₘ ≫ φₘ)ₘ`.
Catalogue: ht-con-function-spectrum-hom-c-of-symmetric-spectra-in-c. -/
def postcomp (X : SymmetricSpectrum C) {Y₁ Y₂ : SymmetricSpectrum C} (φ : Y₁ ⟶ Y₂) :
    mappingSpace X Y₁ ⟶ mappingSpace X Y₂ where
  app k := ↾fun f => ⟨fun m => f.1 m ≫ (toLevel C k).map (Hom.app φ m), fun m γ => by
      refine (Category.assoc (obj := EnrichedLevel C k) _ _ _).symm.trans ?_
      rw [f.2.1 m γ]
      refine (Category.assoc (obj := EnrichedLevel C k) _ _ _).trans ?_
      refine Eq.trans ?_ (Category.assoc (obj := EnrichedLevel C k) _ _ _).symm
      congr 1
      exact ((toLevel C k).map_comp _ _).symm.trans ((congrArg (toLevel C k).map
        (Hom.act φ m γ)).trans ((toLevel C k).map_comp _ _)),
    fun m j θ t => by
      beta_reduce
      have hm : ∀ i, (levelMap C θ).map (f.1 i ≫ (toLevel C k).map (Hom.app φ i)) =
          (levelMap C θ).map (f.1 i) ≫ (toLevel C j).map (Hom.app φ i) := fun i =>
        ((levelMap C θ).map_comp _ _).trans (congrArg _ (levelMap_toLevel θ _))
      refine (congrArg (levelHom (C := C) ((X.σ m).app j t) ≫ ·) (hm (m + 1))).trans ?_
      refine Eq.trans ?_ (congrArg (· ≫ levelHom (C := C) ((Y₂.σ m).app j t)) (hm m)).symm
      refine (Category.assoc (obj := EnrichedLevel C j) _ _ _).symm.trans ?_
      refine (congrArg (· ≫ _) (f.2.2 m j θ t)).trans ?_
      refine (Category.assoc (obj := EnrichedLevel C j) _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) (hom_σ_level φ m j t)).trans ?_
      exact (Category.assoc (obj := EnrichedLevel C j) _ _ _).symm⟩
  naturality k k' θ := by
    ext f
    exact Subtype.ext (funext fun m =>
      (((levelMap C θ).map_comp _ _).trans (congrArg _ (levelMap_toLevel θ _))).symm)

variable (C) in
/-- `map_C(X, −) : SpC ⥤ sS`, postcomposition.
Catalogue: ht-con-function-spectrum-hom-c-of-symmetric-spectra-in-c. -/
def postcompFunctor (X : SymmetricSpectrum C) : SymmetricSpectrum C ⥤ SSet.{v} where
  obj Y := mappingSpace X Y
  map φ := postcomp X φ
  map_id Y := by
    ext k f
    exact Subtype.ext (funext fun m => ((congrArg _ ((toLevel C k).map_id _)).trans
      (Category.comp_id (obj := EnrichedLevel C k) _)))
  map_comp φ ψ := by
    ext k f
    exact Subtype.ext (funext fun m => ((congrArg _ ((toLevel C k).map_comp _ _)).trans
      (Category.assoc (obj := EnrichedLevel C k) _ _ _).symm))

/-- `Σₙ` acting on `shₙY` by automorphisms of symmetric spectra (`shiftActHom`).
Catalogue: ht-con-shift-of-a-spectrum-2. -/
def shiftActAut (Y : SymmetricSpectrum C) (n : ℕ) : Equiv.Perm (Fin n) →* Aut (Y.shift n) where
  toFun γ := ⟨shiftActHom Y n γ, shiftActHom Y n γ⁻¹,
    hom_ext fun m => by
      change (Y.shiftAct n γ⁻¹ m * Y.shiftAct n γ m).hom = 𝟙 _
      rw [← Pi.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl,
    hom_ext fun m => by
      change (Y.shiftAct n γ m * Y.shiftAct n γ⁻¹ m).hom = 𝟙 _
      rw [← Pi.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl⟩
  map_one' := Iso.ext (hom_ext fun m => by
    change (Y.shiftAct n 1 m).hom = 𝟙 _
    rw [map_one]; rfl)
  map_mul' γ δ := Iso.ext (hom_ext fun m => by
    change (Y.shiftAct n (γ * δ) m).hom = (Y.shiftAct n δ m).hom ≫ (Y.shiftAct n γ m).hom
    rw [map_mul]; rfl)

/-- `X_a = X_b` intertwines `g ∈ Σ_a` and `g' ∈ Σ_b` when they agree as maps of `ℕ`.
Catalogue: ht-con-shift-of-a-spectrum-2. -/
theorem act_eqToHom (X : SymmetricSpectrum C) {a b : ℕ} (h : a = b) (g : Equiv.Perm (Fin a))
    (g' : Equiv.Perm (Fin b)) (hg : ∀ i, (g' (Fin.cast h i) : ℕ) = g i) :
    (X.act a g).hom ≫ eqToHom (congrArg X.X h) = eqToHom (congrArg X.X h) ≫ (X.act b g').hom := by
  subst h
  obtain rfl : g' = g := Equiv.ext fun i => Fin.ext (hg i)
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

/-- `X_a = X_b` intertwines the structure maps `σ_a` and `σ_b`.
Catalogue: ht-con-shift-of-a-spectrum-2. -/
theorem σ_eqToHom (X : SymmetricSpectrum C) {a b : ℕ} (h : a = b) :
    X.σ a ≫ eHomWhiskerLeft SSet.{v} (X.X a) (eqToHom (congrArg X.X (congrArg (· + 1) h))) =
      X.σ b ≫ eHomWhiskerRight SSet.{v} (eqToHom (congrArg X.X h)) (X.X (b + 1)) := by
  subst h
  simp only [eqToHom_refl, eHomWhiskerLeft_id, eHomWhiskerRight_id]

/-- `1₀ + γ = γ` under `0 + n = n`.
Catalogue: ht-con-shift-of-a-spectrum-2. -/
theorem blockSum_one_zero_left {n : ℕ} (γ : Equiv.Perm (Fin n)) (i : Fin (0 + n)) :
    (γ (Fin.cast (Nat.zero_add n) i) : ℕ) = Equiv.Perm.blockSum 0 n (1, γ) i := by
  rw [blockSum_val, dif_neg (Nat.not_lt_zero _)]
  simp only [Nat.sub_zero, Nat.zero_add]
  rfl

/-- `sh₀X ≅ X` in `SpC`, through the identifications `X_{0+n} = Xₙ`.
Catalogue: ht-con-shift-of-a-spectrum-2. -/
def shiftZeroIso (X : SymmetricSpectrum C) : X.shift 0 ≅ X where
  hom := show Hom _ _ from ⟨fun n => eqToHom (congrArg X.X (Nat.zero_add n)),
    fun n γ => act_eqToHom X (Nat.zero_add n) _ γ (blockSum_one_zero_left γ),
    fun n => σ_eqToHom X (Nat.zero_add n)⟩
  inv := show Hom _ _ from ⟨fun n => eqToHom (congrArg X.X (Nat.zero_add n).symm),
    fun n γ => act_eqToHom X (Nat.zero_add n).symm γ _ fun i =>
      (blockSum_one_zero_left γ (Fin.cast (Nat.zero_add n).symm i)).symm,
    fun n => σ_eqToHom X (Nat.zero_add n).symm⟩
  hom_inv_id := hom_ext fun n => (eqToHom_trans (congrArg X.X (Nat.zero_add n))
    (congrArg X.X (Nat.zero_add n).symm)).trans (eqToHom_refl _ _)
  inv_hom_id := hom_ext fun n => (eqToHom_trans (congrArg X.X (Nat.zero_add n).symm)
    (congrArg X.X (Nat.zero_add n))).trans (eqToHom_refl _ _)

/-- `Σₘ` acts on `shₘX` by automorphisms of symmetric spectra: each `shiftAct X m τ` is (the
family of components of) a morphism `shₘX → shₘX` of `SpC`.
Catalogue: ht-con-shift-of-a-spectrum-2. -/
theorem shiftAct_isHom (X : SymmetricSpectrum C) (m : ℕ) (τ : Equiv.Perm (Fin m)) :
    ∃ f : X.shift m ⟶ X.shift m, ∀ n, Hom.app f n = (X.shiftAct m τ n).hom :=
  ⟨shiftActHom X m τ, fun _ => rfl⟩

/-- `shₘ` on morphisms: `(shₘf)ₙ = f_{m+n}`.
Catalogue: ht-con-shift-of-a-spectrum-2. -/
theorem shiftFunctor_map_app {X Y : SymmetricSpectrum C} (m : ℕ) (f : X ⟶ Y) (n : ℕ) :
    Hom.app ((shiftFunctor C m).map f) n = Hom.app f (m + n) :=
  rfl

section FunctionSpectrum

variable [PointedSimplicialCategory C] {X Y : SymmetricSpectrum C}

/-- In `Hom_C(X, Y)₂ = map_C(X, sh²Y)`, the transposition `(0 1) ∈ Σ₂` acts on the level-`1`
component `X₁ → (sh²Y)₁ = Y₃` by postcomposition with `(0 1) ∈ Σ₃` (the two shifted coordinates).
Catalogue: ht-con-function-spectrum-hom-c-of-symmetric-spectra-in-c. -/
theorem functionSpectrum_act_swap (F : FunctionSpectrum X Y) (j : SimplexCategoryᵒᵖ)
    (x : (F.obj.X 2).obj j) :
    ((F.levelIso 2).hom.app j ((F.obj.act 2 (Equiv.swap 0 1)).hom.app j x)).1 1 =
      ((F.levelIso 2).hom.app j x).1 1 ≫ (toLevel C j).map (Y.act 3 (Equiv.swap 0 1)).hom := by
  rw [F.act, shiftAct_two_swap]
  rfl

/-- The structure map `Hom_C(X, Y)₀ ∧ S¹ → Hom_C(X, Y)₁` on the level-`1` component is
`f₁ ∧ t ↦ f₁ ≫ σ₁(t) ≫ χ_{1,1}`: `σ₁ : Y₁ ∧ S¹ → Y₂` followed by the transposition `(0 1) ∈ Σ₂`,
moving the new circle coordinate to the front (`λ : Y ∧ S¹ → sh Y`).
Catalogue: ht-con-function-spectrum-hom-c-of-symmetric-spectra-in-c. -/
theorem functionSpectrum_σ_twist (F : FunctionSpectrum X Y) (j : SimplexCategoryᵒᵖ)
    (x : (F.obj.X 0).obj j) (t : (Δ[1] : SSet.{v}).obj j) :
    ((F.levelIso 1).hom.app j ((F.obj.σ 0).app j ⟨x, t⟩)).1 1 =
      ((F.levelIso 0).hom.app j x).1 1 ≫ levelHom (C := C) ((Y.σ 1).app j t) ≫
        (toLevel C j).map (Y.act 2 (Equiv.swap 0 1)).hom := by
  have e : (Equiv.Perm.blockSum 0 (1 + 1) (1, Equiv.Perm.blockShuffle 1 1) :
      Equiv.Perm (Fin (0 + (1 + 1)))) = Equiv.swap 0 1 := by decide
  have h1 : ∀ h : Y.X (0 + (1 + 1)) = Y.X (0 + 1 + 1), eqToHom h = 𝟙 _ :=
    fun h => eqToHom_refl _ h
  rw [F.σ, e, h1, Category.comp_id]

end FunctionSpectrum

section FunctionSpectrumModel

variable [PointedSimplicialCategory C]

/-- The `Σₙ`-action on `map_C(X, shⁿY)`: postcomposition with `Σₙ` acting on `shⁿY`.
Catalogue: ht-con-function-spectrum-hom-c-of-symmetric-spectra-in-c. -/
def fsAct (X Y : SymmetricSpectrum C) (n : ℕ) :
    Equiv.Perm (Fin n) →* Aut (mappingSpace X (Y.shift n)) :=
  ((postcompFunctor C X).mapAut (Y.shift n)).comp (shiftActAut Y n)

/-- `Hom_C(X, Y)₀ = map_C(X, Y)`: `Hom_C(X, Y)₀ ≅ map_C(X, sh⁰Y) ≅ map_C(X, Y)`, the second
isomorphism postcomposing with `Y_{0+k} = Y_k`.
Catalogue: ht-con-function-spectrum-hom-c-of-symmetric-spectra-in-c. -/
theorem functionSpectrum_zero_iso {X Y : SymmetricSpectrum C} (F : FunctionSpectrum X Y) :
    ∃ e : F.obj.X 0 ≅ mappingSpace X Y, ∀ j x k, (e.hom.app j x).1 k =
      ((F.levelIso 0).hom.app j x).1 k ≫
        (toLevel C j).map (eqToHom (congrArg Y.X (Nat.zero_add k))) :=
  ⟨F.levelIso 0 ≪≫ (postcompFunctor C X).mapIso (shiftZeroIso Y), fun _ _ _ => rfl⟩

/-- The structure map `Hom_C(X, Y)₀ ∧ S¹ → Hom_C(X, Y)₁` on the level-`2` component is
`f₂ ∧ t ↦ f₂ ≫ σ₂(t) ≫ χ_{2,1}`, with `χ_{2,1} = (0 1 2) = finRotate 3 ∈ Σ₃` moving the new
circle coordinate (last) to the front; `χ_{1,2} = (0 2 1)` would fail here.
Catalogue: ht-con-function-spectrum-hom-c-of-symmetric-spectra-in-c. -/
theorem functionSpectrum_σ_cycle {X Y : SymmetricSpectrum C} (F : FunctionSpectrum X Y)
    (j : SimplexCategoryᵒᵖ) (x : (F.obj.X 0).obj j) (t : (Δ[1] : SSet.{v}).obj j) :
    ((F.levelIso 1).hom.app j ((F.obj.σ 0).app j ⟨x, t⟩)).1 2 =
      ((F.levelIso 0).hom.app j x).1 2 ≫ levelHom (C := C) ((Y.σ 2).app j t) ≫
        (toLevel C j).map (Y.act 3 (finRotate 3)).hom := by
  have e : (Equiv.Perm.blockSum 0 (2 + 1) (1, Equiv.Perm.blockShuffle 2 1) :
      Equiv.Perm (Fin (0 + (2 + 1)))) = finRotate 3 := by decide
  have h1 : ∀ h : Y.X (0 + (2 + 1)) = Y.X (0 + 1 + 2), eqToHom h = 𝟙 _ :=
    fun h => eqToHom_refl _ h
  rw [F.σ, e, h1, Category.comp_id]

/-- A simplicial set is levelwise subsingleton at `k` once maps `𝟙 ⟶ [Δ[k], S]` are
unique.
Catalogue: ht-con-function-spectrum-hom-c-of-symmetric-spectra-in-c. -/
theorem subsingleton_obj_of_ihom {S : SSet.{v}} {k : SimplexCategoryᵒᵖ}
    (h : Subsingleton (𝟙_ SSet.{v} ⟶ (ihom (SSet.stdSimplex.obj k.unop)).obj S)) :
    Subsingleton (S.obj k) :=
  ((SSet.yonedaEquiv.symm.trans ((ρ_ _).homCongr (Iso.refl S)).symm).trans
    ((ihom.adjunction (SSet.stdSimplex.obj k.unop)).homEquiv _ _)).subsingleton

open ZeroObject in
/-- Composing with the zero map gives the zero map in every `C_k`.
Catalogue: ht-con-function-spectrum-hom-c-of-symmetric-spectra-in-c. -/
theorem comp_toLevel_zero {A B W : C} {k : SimplexCategoryᵒᵖ}
    (f : Quiver.Hom (V := EnrichedLevel C k) A B) :
    f ≫ (toLevel C k).map (0 : B ⟶ W) = (toLevel C k).map (0 : A ⟶ W) := by
  have : Subsingleton ((A ⟶[SSet.{v}] (0 : C)).obj k) := by
    obtain ⟨T⟩ := EnrichedCategory.Tensored.nonempty_tensor (V := SSet.{v})
      (SSet.stdSimplex.obj k.unop) A
    have : Subsingleton (T.obj ⟶ (0 : C)) := ⟨fun _ _ => (isZero_zero C).eq_of_tgt _ _⟩
    exact subsingleton_obj_of_ihom
      ((Iso.refl _).homCongr (T.homIso _) |>.symm.trans (eHomEquiv SSet.{v}).symm).subsingleton
  rw [← zero_comp (X := B) (f := (0 : (0 : C) ⟶ W)), ← zero_comp (X := A) (f := (0 : (0 : C) ⟶ W)),
    (toLevel C k).map_comp, (toLevel C k).map_comp]
  exact (Category.assoc (obj := EnrichedLevel C k) _ _ _).symm.trans
    (congrArg (· ≫ (toLevel C k).map (0 : (0 : C) ⟶ W)) (@Subsingleton.elim _ this _ _))

omit [PointedSimplicialCategory C] in
/-- The zero map followed by a morphism is the zero map in every `C_k`.
Catalogue: ht-con-function-spectrum-hom-c-of-symmetric-spectra-in-c. -/
theorem toLevel_zero_comp {A B W : C} {k : SimplexCategoryᵒᵖ} (g : B ⟶ W) :
    (toLevel C k).map (0 : A ⟶ B) ≫ (toLevel C k).map g = (toLevel C k).map 0 :=
  ((toLevel C k).map_comp _ _).symm.trans (congrArg _ zero_comp)

/-- `f ≫ 0 ≫ g = 0` in `C_k`.
Catalogue: ht-con-function-spectrum-hom-c-of-symmetric-spectra-in-c. -/
theorem comp_zero_comp {A B B' W : C} {k : SimplexCategoryᵒᵖ}
    (f : Quiver.Hom (V := EnrichedLevel C k) A B) (g : B' ⟶ W) :
    f ≫ (toLevel C k).map (0 : B ⟶ B') ≫ (toLevel C k).map g = (toLevel C k).map 0 :=
  (congrArg (f ≫ ·) (toLevel_zero_comp g)).trans (comp_toLevel_zero f)

/-- Postcomposition fixes the zero family.
Catalogue: ht-con-function-spectrum-hom-c-of-symmetric-spectra-in-c. -/
theorem point_postcomp (X : SymmetricSpectrum C) {Y₁ Y₂ : SymmetricSpectrum C} (φ : Y₁ ⟶ Y₂) :
    mappingSpacePoint X Y₁ ≫ postcomp X φ = mappingSpacePoint X Y₂ := by
  ext k u
  exact Subtype.ext (funext fun m => ((toLevel C k).map_comp _ _).symm.trans
    (congrArg (toLevel C k).map zero_comp))

/-- The block sum with the trivial group `Σ₀` on the right is the identity.
Catalogue: ht-con-function-spectrum-hom-c-of-symmetric-spectra-in-c. -/
theorem blockSum_zero_right {n : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin 0)) :
    (Equiv.Perm.blockSum n 0 (γ, τ) : Equiv.Perm (Fin n)) = γ :=
  Equiv.ext fun i => Fin.ext ((blockSum_val γ τ i).trans (dif_pos i.2))

open CartesianMonoidalCategory in
/-- The symmetric spectrum of simplicial sets with levels `map_C(X, shⁿY)` based at the
zero family, `Σₙ` acting by `fsAct` and zero structure maps.
Catalogue: ht-con-function-spectrum-hom-c-of-symmetric-spectra-in-c. -/
def fsObjOfZero (X Y : SymmetricSpectrum C) : SSet.SymmetricSpectrum.{v} where
  X n := mappingSpace X (Y.shift n)
  base n := mappingSpacePoint X (Y.shift n)
  act n := fsAct X Y n
  act_base n γ := point_postcomp X _
  σ n := toUnit _ ≫ mappingSpacePoint X (Y.shift (n + 1))
  σ_base n := by
    rw [← Category.assoc]
    congr 1
  σ_boundary n := by
    rw [← Category.assoc]
    congr 1
  equivariant n m γ τ k x v := by
    cases m with
    | zero =>
      show ((fsAct X Y n) γ).hom.app k x =
        ((fsAct X Y n) (Equiv.Perm.blockSum n 0 (γ, τ))).hom.app k x
      rw [blockSum_zero_right]
    | succ m =>
      show (mappingSpacePoint X (Y.shift (n + m + 1))).app k PUnit.unit =
        ((fsAct X Y (n + m + 1)) _).hom.app k
          ((mappingSpacePoint X (Y.shift (n + m + 1))).app k PUnit.unit)
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (point_postcomp X _) k)
        PUnit.unit).symm

/-- Model (degenerate case): `Hom_C(X, Y)` for `Y` with zero structure maps, `fsObjOfZero` with
the identity level isomorphisms; the structure maps of Example 1.18 are zero here.
Catalogue: ht-con-function-spectrum-hom-c-of-symmetric-spectra-in-c. -/
def functionSpectrumOfσZero (X Y : SymmetricSpectrum C)
    (hY : ∀ m j t, levelHom (C := C) ((Y.σ m).app j t) = (toLevel C j).map 0) :
    FunctionSpectrum X Y :=
  { obj := fsObjOfZero X Y
    levelIso := fun _ => Iso.refl _
    base := fun _ => Category.comp_id _
    act := fun _ _ _ _ _ => rfl
    σ := fun n j x t k => by
      show (toLevel C j).map 0 = _
      rw [hY]
      exact (comp_zero_comp _ _).symm }

/-- Degenerate case: `Hom_C(X, Y)` exists whenever the structure maps of `Y` are zero (the laws of
`FunctionSpectrum` are not contradictory).
Catalogue: ht-con-function-spectrum-hom-c-of-symmetric-spectra-in-c. -/
theorem functionSpectrum_nonempty_of_σ_zero (X Y : SymmetricSpectrum C)
    (hY : ∀ m j t, levelHom (C := C) ((Y.σ m).app j t) = (toLevel C j).map 0) :
    Nonempty (FunctionSpectrum X Y) :=
  ⟨functionSpectrumOfσZero X Y hY⟩

/-- The unit of `Hom_C(X, X)` exists: the identity vertex of `map_C(X, X)`, moved to
`Hom_C(X, X)₀` through `X = sh₀X` and the level isomorphism.
Catalogue: ht-con-function-spectrum-hom-c-of-symmetric-spectra-in-c. -/
theorem functionSpectrum_unit_exists {X : SymmetricSpectrum C} (F : FunctionSpectrum X X) :
    ∃ u : 𝟙_ SSet.{v} ⟶ F.obj.X 0, F.IsUnit u := by
  refine ⟨mappingSpaceId X ≫ (postcompFunctor C X).map (shiftZeroIso X).inv ≫ (F.levelIso 0).inv,
    fun j k => ?_⟩
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (F.levelIso 0).inv_hom_id j)
    (((mappingSpaceId X ≫ (postcompFunctor C X).map (shiftZeroIso X).inv)).app j PUnit.unit)
  refine (congrArg (fun y : (mappingSpace X (X.shift 0)).obj j => y.1 k) h).trans ?_
  exact Category.id_comp (obj := EnrichedLevel C j) _

/-- Left unit law of the composition pairing: `1_Y ∘ f = f` (up to `Y_{q+k} = Y_{0+q+k}`).
Catalogue: ht-con-function-spectrum-hom-c-of-symmetric-spectra-in-c. -/
theorem isComposition_unit_left {X Y : SymmetricSpectrum C} (G : FunctionSpectrum Y Y)
    (F : FunctionSpectrum X Y) (b : SSet.SymmetricSpectrum.Bimorphism G.obj F.obj F.obj)
    (hb : G.IsComposition F F b) (u : 𝟙_ SSet.{v} ⟶ G.obj.X 0) (hu : G.IsUnit u) (q : ℕ)
    (j : SimplexCategoryᵒᵖ) (f : (F.obj.X q).obj j) (k : ℕ) :
    ((F.levelIso (0 + q)).hom.app j ((b.b 0 q (0 + q) rfl).app j ⟨u.app j PUnit.unit, f⟩)).1 k =
      ((F.levelIso q).hom.app j f).1 k ≫
        (toLevel C j).map (eqToHom (congrArg Y.X (by omega : q + k = 0 + q + k))) := by
  rw [hb, hu]
  exact congrArg (_ ≫ ·) (((toLevel C j).map_comp _ _).symm.trans
    (congrArg _ (eqToHom_trans _ _)))

/-- Statement (unproved): for all `Hom_C(Y, Z)`, `Hom_C(X, Y)`, `Hom_C(X, Z)` there
is a bimorphism of `Sp_sS` which is the composition pairing of Example 1.18.
Catalogue: ht-con-function-spectrum-hom-c-of-symmetric-spectra-in-c. -/
def functionSpectrum_composition_statement (X Y Z : SymmetricSpectrum C) : Prop :=
  ∀ (G : FunctionSpectrum Y Z) (F : FunctionSpectrum X Y) (H : FunctionSpectrum X Z),
    ∃ b : SSet.SymmetricSpectrum.Bimorphism G.obj F.obj H.obj,
      FunctionSpectrum.IsComposition G F H b

/-- Statement (not proved here): `Hom_C(X, X)` is a symmetric ring spectrum of
simplicial sets with multiplication the composition pairing `μ` and unit `u`: there is `R`
with levels `Hom_C(X, X)ₙ` (compatibly with basepoints and `Σₙ`-actions), `μ^R = μ` and
`ι₀ = u`.
Catalogue: ht-con-function-spectrum-hom-c-of-symmetric-spectra-in-c. -/
def functionSpectrum_ring_test_statement (X : SymmetricSpectrum C) : Prop :=
  ∀ (F : FunctionSpectrum X X) (μ : SSet.SymmetricSpectrum.Bimorphism F.obj F.obj F.obj)
    (u : 𝟙_ SSet.{v} ⟶ F.obj.X 0), F.IsComposition F F μ → F.IsUnit u →
    ∃ (R : SSet.SymmetricRingSpectrum.{v}) (e : ∀ n, R.R n ≅ F.obj.X n),
      (∀ n, R.base n ≫ (e n).hom = F.obj.base n) ∧
      (∀ n γ, (R.act n γ).hom ≫ (e n).hom = (e n).hom ≫ (F.obj.act n γ).hom) ∧
      (∀ p q, R.μ p q (p + q) rfl ≫ (e (p + q)).hom =
        ((e p).hom ⊗ₘ (e q).hom) ≫ μ.b p q (p + q) rfl) ∧
      R.ι₀ ≫ (e 0).hom = u

end FunctionSpectrumModel

section Level

variable [CategoryWithWeakEquivalences C]

/-- Isomorphisms of `SpC` are level equivalences when the weak equivalences of `C` contain the
isomorphisms (as in any model category).
Catalogue: ht-def-level-equivalence-5. -/
theorem levelEquivalences_of_isIso (h : MorphismProperty.isomorphisms C ≤ weakEquivalences C)
    {X Y : SymmetricSpectrum C} (f : X ⟶ Y) [IsIso f] : levelEquivalences C f := fun n =>
  h _ (inferInstanceAs (IsIso ((ev C n ⋙ Action.forget C _).map f)))

/-- Level equivalences compose when the weak equivalences of `C` do (every level, not some).
Catalogue: ht-def-level-equivalence-5. -/
theorem levelEquivalences_isStableUnderComposition
    [(weakEquivalences C).IsStableUnderComposition] :
    (levelEquivalences C).IsStableUnderComposition :=
  ⟨fun _ _ hf hg n => (weakEquivalences C).comp_mem _ _ (hf n) (hg n)⟩

/-- Level `0` is a level: a level equivalence is a weak equivalence `X₀ → Y₀`.
Catalogue: ht-def-level-equivalence-5. -/
theorem levelEquivalences_app_zero {X Y : SymmetricSpectrum C} {f : X ⟶ Y}
    (hf : levelEquivalences C f) : weakEquivalences C (Hom.app f 0) :=
  hf 0

end Level

section Flat

variable [PointedSimplicialCategory C] [HasPushouts (SymmetricSpectrum C)]
  [∀ k, (ev C k).IsRightAdjoint] [CategoryWithCofibrations C]

/-- `L₀ = 0`, so `ν₀f = f₀`: a flat cofibration is a cofibration `X₀ → Y₀` in level `0`.
Catalogue: ht-def-flat-cofibration-3. -/
theorem flatCofibrations_app_zero {X Y : SymmetricSpectrum C} {f : X ⟶ Y}
    (hf : flatCofibrations C f) : cofibrations C (Hom.app f 0) :=
  hf 0

/-- Test: `∗ → Y` is a flat cofibration iff every absolute latching map
`νₙ : LₙY → Yₙ` is a cofibration (at `n = 0`: `Y₀` cofibrant).
Catalogue: ht-def-flat-cofibration-3. -/
theorem flatCofibrations_fromTrivial_iff (Y : SymmetricSpectrum C) :
    flatCofibrations C (fromTrivial Y) ↔ ∀ n, cofibrations C (latchingMap Y n).hom :=
  Iff.rfl

/-- Test (level `0`): `∗ → Y` is a flat cofibration at level `0` iff `Y₀` is cofibrant, when the
cofibrations of `C` are closed under isomorphism (as in any model category); `ν₀(∗ → Y)` is
`0 → Y₀`.
Catalogue: ht-def-flat-cofibration-3. -/
theorem flatCofibrations_fromTrivial_zero_iff [(cofibrations C).RespectsIso]
    (Y : SymmetricSpectrum C) :
    cofibrations C (relativeLatchingMap (fromTrivial Y) 0).hom ↔ IsCofibrant (Y.X 0) := by
  open ZeroObject in
  have e : (relativeLatchingMap (fromTrivial Y) 0).hom = (0 : (0 : C) ⟶ Y.X 0) := rfl
  rw [e, isCofibrant_iff]
  let i : (⊥_ C) ≅ (0 : C) := (initialIsInitial).uniqueUpToIso HasZeroObject.zeroIsInitial
  have : initial.to (Y.X 0) = i.hom ≫ 0 := initialIsInitial.hom_ext _ _
  rw [this, cofibration_iff]
  exact (MorphismProperty.cancel_left_of_respectsIso (P := cofibrations C) i.hom 0).symm

end Flat

end CategoryTheory.SimplicialCategory.SymmetricSpectrum.ModelSanity

namespace CategoryTheory.SimplicialCategory.SymmetricSpectrum.ModelSanity

/-- Based simplicial sets `sS`, as simplicial objects in pointed sets.
Catalogue: ht-def-level-equivalence-5. -/
abbrev SPt : Type 1 := SimplicialObject Pointed.{0}

/-- Zero morphisms of pointed sets, the constant maps at the basepoint.
Catalogue: ht-def-level-equivalence-5. -/
local instance : HasZeroMorphisms Pointed.{0} where
  zero _ Y := ⟨⟨fun _ => Y.point, rfl⟩⟩
  comp_zero _ _ := rfl
  zero_comp _ _ _ f := Pointed.Hom.ext (funext fun _ => f.map_point)

/-- Zero morphisms of based simplicial sets, levelwise.
Catalogue: ht-def-level-equivalence-5. -/
local instance : HasZeroMorphisms SPt :=
  inferInstanceAs (HasZeroMorphisms (SimplexCategoryᵒᵖ ⥤ _))

/-- Statement (unproved; Schwede, Symmetric spectra, Definition 2.1, `C = sS`): with the weak
equivalences of `sS` those of the underlying simplicial sets, for some comparison `Φ` of the
two encodings of symmetric spectra of simplicial sets (`φ` a simplexwise bijection of levels
natural in the simplex and compatible with basepoints, `Σₙ`-actions and `σ`, as in
`SmashProductSanity.smashProduct_test_sS_statement`), `f` is a level equivalence of `Sp(sS)`
iff the corresponding `g : Φ X ⟶ Φ Y` is one of `SSet.SymmetricSpectrum`.
Catalogue: ht-def-level-equivalence-5. -/
def levelEquivalences_test_sS_statement : Prop :=
  letI : CategoryWithWeakEquivalences SPt := ⟨fun _ _ f => SSet.IsWeakEquivalence
    (((SimplicialObject.whiskering Pointed.{0} Type).obj (forget Pointed.{0})).map f)⟩
  ∃ (Φ : SymmetricSpectrum SPt → SSet.SymmetricSpectrum.{0})
    (φ : ∀ X n j, ((Φ X).X n).obj j ≃ (X.X n).obj j),
    (∀ X n j j' (θ : j ⟶ j') a,
      φ X n j' (((Φ X).X n).map θ a) = ((X.X n).map θ).toFun (φ X n j a)) ∧
    (∀ X n j u, φ X n j (((Φ X).base n).app j u) = ((X.X n).obj j).point) ∧
    (∀ X n γ j a,
      φ X n j (((Φ X).act n γ).hom.app j a) = ((X.act n γ).hom.app j).toFun (φ X n j a)) ∧
    (∀ X n j a t, φ X (n + 1) j (((Φ X).σ n).app j ⟨a, t⟩) =
      ((levelHom (C := SPt) ((X.σ n).app j t)).app j (𝟙 j)).toFun (φ X n j a)) ∧
    ∀ (X Y : SymmetricSpectrum SPt) (f : X ⟶ Y) (g : Φ X ⟶ Φ Y),
      (∀ n j a, φ Y n j ((SSet.SymmetricSpectrum.Hom.app g n).app j a) =
        ((Hom.app f n).app j).toFun (φ X n j a)) →
      (levelEquivalences SPt f ↔ SSet.SymmetricSpectrum.levelEquivalences g)

end CategoryTheory.SimplicialCategory.SymmetricSpectrum.ModelSanity

