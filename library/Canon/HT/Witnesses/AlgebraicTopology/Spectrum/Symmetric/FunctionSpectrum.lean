import Canon.AlgebraicTopology.Spectrum.Symmetric.FunctionSpectrum.Sanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open SSet.SymmetricSpectrum

universe u v

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.FunctionSpectrum

noncomputable section

/-- `S⁰` as the constant simplicial set on `Bool`. -/
def boolSSet : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)

/-- The constant vertex `b` of `S⁰`. -/
def boolPt (b : Bool) : 𝟙_ SSet.{u} ⟶ boolSSet.{u} where
  app _ := TypeCat.ofHom fun _ => ⟨b⟩

/-- The levels of `C`: `S⁰` in level `0`, a point above. -/
def concX (n : ℕ) : SSet.{u} :=
  Nat.casesOn n boolSSet.{u} fun _ => 𝟙_ SSet.{u}

/-- The basepoints of `C`. -/
def concBase (n : ℕ) : 𝟙_ SSet.{u} ⟶ concX.{u} n :=
  Nat.casesOn (motive := fun n => 𝟙_ SSet.{u} ⟶ concX.{u} n) n (boolPt false)
    fun _ => 𝟙 (𝟙_ SSet.{u})

instance (k : SimplexCategoryᵒᵖ) : Subsingleton ((𝟙_ SSet.{u}).obj k) := ⟨fun _ _ => rfl⟩

/-- Two maps into `𝟙_ SSet` agree. -/
theorem hom_unit_ext {W : SSet.{u}} (f g : W ⟶ 𝟙_ SSet.{u}) : f = g :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => Subsingleton.elim _ _)

/-- The symmetric spectrum `C`: `S⁰` in level `0`, the point in every level `n ≥ 1`. -/
def C : SSet.SymmetricSpectrum.{u} where
  X := concX
  base := concBase
  act _ := 1
  act_base _ _ := Category.comp_id _
  σ _ := toUnit _
  σ_base _ := hom_unit_ext _ _
  σ_boundary _ := hom_unit_ext _ _
  equivariant n m γ τ k x v := by
    cases m with
    | zero => rfl
    | succ m => exact Subsingleton.elim (α := (𝟙_ SSet.{u}).obj k) _ _

instance (n : ℕ) (k : SimplexCategoryᵒᵖ) : Subsingleton ((C.{u}.X (n + 1)).obj k) :=
  inferInstanceAs (Subsingleton ((𝟙_ SSet.{u}).obj k))

theorem C_subsingleton {n : ℕ} (hn : n ≠ 0) (k : SimplexCategoryᵒᵖ) :
    Subsingleton ((C.{u}.X n).obj k) := by
  cases n with
  | zero => exact absurd rfl hn
  | succ n => infer_instance

/-- Maps into a positive level of `C` agree. -/
theorem hom_C_ext {W : SSet.{u}} {n : ℕ} (hn : n ≠ 0) (f g : W ⟶ C.{u}.X n) : f = g :=
  NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun _ =>
    (C_subsingleton hn k).elim _ _)

/-- The product `S⁰ × S⁰ → S⁰`, `(x, y) ↦ x ∧ y`. -/
def andMap : boolSSet.{u} ⊗ boolSSet.{u} ⟶ boolSSet.{u} where
  app _ := TypeCat.ofHom fun xy => ⟨xy.1.down && xy.2.down⟩

/-- An equation of simplicial maps, read on a simplex. -/
theorem elem {W Z : SSet.{u}} {f g : W ⟶ Z} (h : f = g) (k : SimplexCategoryᵒᵖ) (x : W.obj k) :
    f.app k x = g.app k x := by
  rw [h]

/-- A bimorphism is determined by its components. -/
theorem bim_ext {X Y Z : SSet.SymmetricSpectrum.{u}} {b b' : Bimorphism X Y Z}
    (h : ∀ p q k hk, b.b p q k hk = b'.b p q k hk) : b = b' := by
  obtain ⟨b, _, _, _, _, _⟩ := b
  obtain ⟨b', _, _, _, _, _⟩ := b'
  have : b = b' := funext fun p => funext fun q => funext fun k => funext fun hk => h p q k hk
  subst this
  rfl

/-- The components `Cₚ × C_q → Cₖ` of the product of `C`: `∧` on `S⁰` in bidegree
`(0, 0)`, the unique map into the point otherwise. -/
def evB : ∀ p q k, p + q = k → (C.{u}.X p ⊗ C.{u}.X q ⟶ C.{u}.X k)
  | 0, 0, 0, _ => andMap
  | _, _, k + 1, _ => toUnit (C.{u}.X _ ⊗ C.{u}.X _)
  | p + 1, _, 0, h => absurd h (by omega)
  | 0, q + 1, 0, h => absurd h (by omega)

/-- The product bimorphism `μ : (C, C) → C`, `μ₀,₀(x, y) = x ∧ y` on `S⁰`. -/
def ev : Bimorphism C.{u} C.{u} C.{u} where
  b := evB
  base_left p q k h := by
    cases k with
    | succ k => exact hom_C_ext (Nat.succ_ne_zero _) _ _
    | zero =>
      obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
      exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  base_right p q k h := by
    cases k with
    | succ k => exact hom_C_ext (Nat.succ_ne_zero _) _ _
    | zero =>
      obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
      refine NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun ⟨⟨x⟩, _⟩ => ?_)
      cases x <;> rfl
  equivariant _ _ _ _ _ _ :=
    NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  σ_right _ _ := hom_C_ext (Nat.succ_ne_zero _) _ _
  σ_left _ _ := hom_C_ext (Nat.succ_ne_zero _) _ _

theorem ev_zero (k : SimplexCategoryᵒᵖ) (x y : (C.{u}.X 0).obj k) :
    (ev.b 0 0 0 rfl).app k (x, y) = (⟨(x : ULift Bool).down && (y : ULift Bool).down⟩ :
      ULift Bool) := rfl

/-- The level-`0` map `z ↦ b₀,₀(z, 1)` of a bimorphism `(Z, C) → W`. -/
def restrictRight {Z W : SSet.SymmetricSpectrum.{u}} (b : Bimorphism Z C.{u} W) : Z.X 0 ⟶ W.X 0 :=
  lift (𝟙 _) (toUnit _ ≫ boolPt true) ≫ b.b 0 0 0 rfl

/-- The map `Z → C` with level-`0` component `φ`. -/
def homToC {Z : SSet.SymmetricSpectrum.{u}} (φ : Z.X 0 ⟶ C.{u}.X 0)
    (hb : Z.base 0 ≫ φ = C.base 0) : Z ⟶ C.{u} where
  app n := Nat.casesOn (motive := fun n => Z.X n ⟶ C.{u}.X n) n φ fun _ => toUnit _
  base n := by
    cases n with
    | zero => exact hb
    | succ n => exact hom_C_ext (Nat.succ_ne_zero _) _ _
  act n γ := by
    cases n with
    | zero =>
      obtain rfl : γ = 1 := Subsingleton.elim _ _
      rw [map_one]
      rfl
    | succ n => exact hom_C_ext (Nat.succ_ne_zero _) _ _
  σ _ := hom_C_ext (Nat.succ_ne_zero _) _ _

/-- Maps into `C` agree once they agree in level `0`. -/
theorem hom_to_C_ext {Z : SSet.SymmetricSpectrum.{u}} {f g : Z ⟶ C.{u}}
    (h : Hom.app f 0 = Hom.app g 0) : f = g := by
  refine SSet.SymmetricSpectrum.Hom.ext (funext fun n => ?_)
  cases n with
  | zero => exact h
  | succ n => exact hom_C_ext (Nat.succ_ne_zero _) _ _

/-- The function spectrum `Hom_S(C, C) = C`, with evaluation the product `μ`: a bimorphism
`b : (Z, C) → C` factors through `z ↦ b₀,₀(z, 1)`.
Catalogue: ht-def-function-spectrum-2.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.2.9. -/
def functionSpectrumC : FunctionSpectrum C.{u} C.{u} where
  obj := C
  ev := ev
  lift b := homToC (restrictRight b) (by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun a => ?_)
    exact elem (b.base_left 0 0 0 rfl) k (a, ⟨true⟩))
  fac b p q k h := by
    cases k with
    | succ k => exact hom_C_ext (Nat.succ_ne_zero _) _ _
    | zero =>
      obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
      refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨z, ⟨y⟩⟩ => ?_)
      cases y
      · change (⟨((b.b 0 0 0 rfl).app k (z, ⟨true⟩) : ULift Bool).down && false⟩ : ULift Bool) =
          (b.b 0 0 0 rfl).app k (z, ⟨false⟩)
        rw [Bool.and_false]
        exact (elem (b.base_right 0 0 0 rfl) k (z, ⟨⟩)).symm
      · change (⟨((b.b 0 0 0 rfl).app k (z, ⟨true⟩) : ULift Bool).down && true⟩ : ULift Bool) =
          (b.b 0 0 0 rfl).app k (z, ⟨true⟩)
        rw [Bool.and_true]
        rfl
  uniq b f hf := by
    refine hom_to_C_ext (NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun z => ?_))
    have e := elem (hf 0 0 0 rfl) k (z, ⟨true⟩)
    change (⟨((Hom.app f 0).app k z : ULift Bool).down && true⟩ : ULift Bool) = _ at e
    rw [Bool.and_true] at e
    exact e

/-- The map `C → Z` with level-`0` component `φ` (the higher levels are points). -/
def homFromC {Z : SSet.SymmetricSpectrum.{u}} (φ : C.{u}.X 0 ⟶ Z.X 0)
    (hb : C.base 0 ≫ φ = Z.base 0)
    (hσ : (φ ▷ SSet.stdSimplex.obj (SimplexCategory.mk 1)) ≫ Z.σ 0 = toUnit _ ≫ Z.base 1) :
    C.{u} ⟶ Z where
  app n := Nat.casesOn (motive := fun n => C.{u}.X n ⟶ Z.X n) n φ fun m => toUnit _ ≫ Z.base (m + 1)
  base n := by
    cases n with
    | zero => exact hb
    | succ n => exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  act n γ := by
    cases n with
    | zero =>
      obtain rfl : γ = 1 := Subsingleton.elim _ _
      rw [map_one, map_one]
      rfl
    | succ n =>
      refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun _ => ?_)
      exact (elem (Z.act_base (n + 1) γ) k ⟨⟩).symm
  σ n := by
    cases n with
    | zero =>
      refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun xt => ?_)
      exact (elem hσ k xt).symm
    | succ n =>
      refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨_, t⟩ => ?_)
      exact (elem (Z.σ_base (n + 1)) k (⟨⟩, t)).symm

/-- Maps out of `C` agree once they agree in level `0`. -/
theorem hom_from_C_ext {Z : SSet.SymmetricSpectrum.{u}} {f g : C.{u} ⟶ Z}
    (h : Hom.app f 0 = Hom.app g 0) : f = g := by
  refine SSet.SymmetricSpectrum.Hom.ext (funext fun n => ?_)
  cases n with
  | zero => exact h
  | succ n =>
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact (elem (f.base (n + 1)) k x).trans (elem (g.base (n + 1)) k x).symm

/-- A bimorphism `(C, Y) → Z` is trivial in bidegrees `(p, q)` with `p ≠ 0`. -/
theorem bim_C_left_pos {Y Z : SSet.SymmetricSpectrum.{u}} (b : Bimorphism C.{u} Y Z)
    (p q k : ℕ) (h : p + q = k) (hp : p ≠ 0) : b.b p q k h = toUnit _ ≫ Z.base k := by
  refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ => ?_)
  obtain rfl : x = (C.base p).app j ⟨⟩ := (C_subsingleton hp j).elim _ _
  exact elem (b.base_left p q k h) j (⟨⟩, y)

/-- A bimorphism `(X, C) → Z` is trivial in bidegrees `(p, q)` with `q ≠ 0`. -/
theorem bim_C_right_pos {X Z : SSet.SymmetricSpectrum.{u}} (b : Bimorphism X C.{u} Z)
    (p q k : ℕ) (h : p + q = k) (hq : q ≠ 0) : b.b p q k h = toUnit _ ≫ Z.base k := by
  refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ => ?_)
  obtain rfl : y = (C.base q).app j ⟨⟩ := (C_subsingleton hq j).elim _ _
  exact elem (b.base_right p q k h) j (x, ⟨⟩)

/-- A simplex sent to the basepoint by a permutation is the basepoint. -/
theorem act_eq_base {Z : SSet.SymmetricSpectrum.{u}} {n : ℕ} (γ : Equiv.Perm (Fin n))
    {k : SimplexCategoryᵒᵖ} {y : (Z.X n).obj k}
    (h : (Z.act n γ).hom.app k y = (Z.base n).app k ⟨⟩) : y = (Z.base n).app k ⟨⟩ := by
  have h1 := elem (Z.act n γ).hom_inv_id k y
  have h2 : (Z.act n γ).inv = (Z.act n γ⁻¹).hom := by rw [map_inv]; rfl
  have h3 := elem (Z.act_base n γ⁻¹) k ⟨⟩
  calc y = (Z.act n γ).inv.app k ((Z.act n γ).hom.app k y) := h1.symm
    _ = (Z.act n γ).inv.app k ((Z.base n).app k ⟨⟩) := by rw [h]
    _ = _ := by rw [h2]; exact h3

/-- A permutation fixes the basepoint, read on a simplex. -/
theorem act_base_app {Z : SSet.SymmetricSpectrum.{u}} {n : ℕ} (γ : Equiv.Perm (Fin n))
    {k : SimplexCategoryᵒᵖ} {y : (Z.X n).obj k} (h : y = (Z.base n).app k ⟨⟩) :
    (Z.act n γ).hom.app k y = (Z.base n).app k ⟨⟩ := by
  subst h
  exact elem (Z.act_base n γ) k ⟨⟩

/-- A corepresentation of `Bimor((X, Y), −)` by `C` from a universal bimorphism `u`, given
the level-`0` map `φ b` classifying each bimorphism `b`. -/
def corepC {X Y : SSet.SymmetricSpectrum.{u}} (u : Bimorphism X Y C.{u})
    (φ : ∀ {Z : SSet.SymmetricSpectrum.{u}}, Bimorphism X Y Z → (C.{u}.X 0 ⟶ Z.X 0))
    (hb : ∀ {Z : SSet.SymmetricSpectrum.{u}} (b : Bimorphism X Y Z), C.base 0 ≫ φ b = Z.base 0)
    (hσ : ∀ {Z : SSet.SymmetricSpectrum.{u}} (b : Bimorphism X Y Z),
      (φ b ▷ SSet.stdSimplex.obj (SimplexCategory.mk 1)) ≫ Z.σ 0 = toUnit _ ≫ Z.base 1)
    (h1 : ∀ {Z : SSet.SymmetricSpectrum.{u}} (b : Bimorphism X Y Z),
      u.comp (homFromC (φ b) (hb b) (hσ b)) = b)
    (h2 : ∀ {Z : SSet.SymmetricSpectrum.{u}} (f : C.{u} ⟶ Z), φ (u.comp f) = Hom.app f 0) :
    (bimorphisms X Y).CorepresentableBy C.{u} where
  homEquiv :=
    { toFun f := u.comp f
      invFun b := homFromC (φ b) (hb b) (hσ b)
      left_inv f := hom_from_C_ext (h2 f)
      right_inv b := h1 b }
  homEquiv_comp _ _ := bim_ext fun _ _ _ _ => (Category.assoc _ _ _).symm

/-- The vertex `1` of `S⁰ = C₀`. -/
abbrev oneC (k : SimplexCategoryᵒᵖ) : (C.{u}.X 0).obj k := (⟨true⟩ : ULift Bool)

/-- The corepresentation `C ∧ C = C`, universal bimorphism the product `μ`. -/
def corepCC : (bimorphisms C.{u} C.{u}).CorepresentableBy C.{u} :=
  corepC ev (fun b => lift (𝟙 _) (toUnit _ ≫ boolPt true) ≫ b.b 0 0 0 rfl)
    (fun b => NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun a =>
      elem (b.base_left 0 0 0 rfl) k (a, oneC k)))
    (fun {Z} b => by
      refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => ?_)
      refine (elem (b.σ_left 0 0) k ((x, oneC k), t)).trans ?_
      have e2 : (b.b 1 0 1 rfl).app k (⟨⟩, oneC k) = (Z.base 1).app k ⟨⟩ :=
        elem (bim_C_left_pos b 1 0 1 rfl one_ne_zero) k (⟨⟩, oneC k)
      change (Z.act 1 _).hom.app k ((b.b 1 0 1 rfl).app k (⟨⟩, oneC k)) = _
      rw [e2]
      exact elem (Z.act_base 1 _) k ⟨⟩)
    (fun {Z} b => bim_ext fun p q k h => by
      by_cases hp : p = 0
      · by_cases hq : q = 0
        · subst hp hq h
          refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨⟨x⟩, ⟨y⟩⟩ => ?_)
          have e1 := elem (b.base_left 0 0 0 rfl) j (⟨⟩, oneC j)
          have e2 := elem (b.base_left 0 0 0 rfl) j (⟨⟩, (⟨false⟩ : ULift Bool))
          have e3 := elem (b.base_right 0 0 0 rfl) j ((⟨true⟩ : ULift Bool), ⟨⟩)
          cases x <;> cases y
          · exact e1.trans e2.symm
          · rfl
          · exact e1.trans e3.symm
          · rfl
        · rw [bim_C_right_pos b p q k h hq]
          change ev.b p q k h ≫ _ = _
          rw [bim_C_right_pos ev p q k h hq, Category.assoc, (homFromC _ _ _).base]
      · rw [bim_C_left_pos b p q k h hp]
        change ev.b p q k h ≫ _ = _
        rw [bim_C_left_pos ev p q k h hp, Category.assoc, (homFromC _ _ _).base])
    (fun f => NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun ⟨x⟩ => by
      cases x <;> rfl))

/-- The non-base vertex of `S⁰`. -/
abbrev s0 (k : SimplexCategoryᵒᵖ) : (sphereSpectrum.{u}.X 0).obj k :=
  some ⟨Fin.elim0, fun i => i.elim0⟩

theorem eq_s0 {k : SimplexCategoryᵒᵖ} (v : SSet.OpenCube.{u} 0 k) :
    (some v : (sphereSpectrum.{u}.X 0).obj k) = s0 k :=
  congrArg some (Subtype.ext (funext fun i => i.elim0))

/-- `C₀ × S⁰ → C₀`, `(x, s) ↦ x` for `s` off the basepoint, the basepoint otherwise. -/
def csMap : boolSSet.{u} ⊗ sphereSpectrum.{u}.X 0 ⟶ boolSSet.{u} where
  app _ := TypeCat.ofHom fun xs => Option.elim xs.2 ⟨false⟩ fun _ => xs.1
  naturality k k' θ := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨x, s⟩ => ?_
    cases s with
    | none => rfl
    | some v =>
      rw [eq_s0 v]
      have hθ : (sphereSpectrum.{u}.X 0).map θ (s0 k) = s0 k' :=
        (ConcreteCategory.congr_hom (SSet.sphereLevelι₀.naturality θ) ⟨⟩).symm
      exact congrArg (fun o => Option.elim o (⟨false⟩ : ULift Bool) fun _ => x) hθ

/-- `S⁰ × C₀ → C₀`, `(s, x) ↦ x` for `s` off the basepoint, the basepoint otherwise. -/
def scMap : sphereSpectrum.{u}.X 0 ⊗ boolSSet.{u} ⟶ boolSSet.{u} where
  app _ := TypeCat.ofHom fun sx => Option.elim sx.1 ⟨false⟩ fun _ => sx.2
  naturality k k' θ := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨s, x⟩ => ?_
    cases s with
    | none => rfl
    | some v =>
      rw [eq_s0 v]
      have hθ : (sphereSpectrum.{u}.X 0).map θ (s0 k) = s0 k' :=
        (ConcreteCategory.congr_hom (SSet.sphereLevelι₀.naturality θ) ⟨⟩).symm
      exact congrArg (fun o => Option.elim o (⟨false⟩ : ULift Bool) fun _ => x) hθ

/-- Components of the unit bimorphism `(C, S) → C`. -/
def csB : ∀ p q k, p + q = k → (C.{u}.X p ⊗ sphereSpectrum.{u}.X q ⟶ C.{u}.X k)
  | 0, 0, 0, _ => csMap
  | _, _, k + 1, _ => toUnit _
  | p + 1, _, 0, h => absurd h (by omega)
  | 0, q + 1, 0, h => absurd h (by omega)

/-- Components of the unit bimorphism `(S, C) → C`. -/
def scB : ∀ p q k, p + q = k → (sphereSpectrum.{u}.X p ⊗ C.{u}.X q ⟶ C.{u}.X k)
  | 0, 0, 0, _ => scMap
  | _, _, k + 1, _ => toUnit _
  | p + 1, _, 0, h => absurd h (by omega)
  | 0, q + 1, 0, h => absurd h (by omega)

/-- The unit bimorphism `(C, S) → C`, `(x, s) ↦ σ^q(x, s)`. -/
def uCS : Bimorphism C.{u} sphereSpectrum.{u} C.{u} where
  b := csB
  base_left p q k h := by
    cases k with
    | succ k => exact hom_C_ext (Nat.succ_ne_zero _) _ _
    | zero =>
      obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
      refine NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun ⟨_, s⟩ => ?_)
      cases s <;> rfl
  base_right p q k h := by
    cases k with
    | succ k => exact hom_C_ext (Nat.succ_ne_zero _) _ _
    | zero =>
      obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
      exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  equivariant p q k h γ τ := by
    cases k with
    | succ k => exact hom_C_ext (Nat.succ_ne_zero _) _ _
    | zero =>
      obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
      obtain rfl : τ = 1 := Subsingleton.elim _ _
      rw [map_one]
      exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  σ_right _ _ := hom_C_ext (Nat.succ_ne_zero _) _ _
  σ_left _ _ := hom_C_ext (Nat.succ_ne_zero _) _ _

/-- The unit bimorphism `(S, C) → C`, `(s, x) ↦ χ σ^q(x, s)`. -/
def uSC : Bimorphism sphereSpectrum.{u} C.{u} C.{u} where
  b := scB
  base_left p q k h := by
    cases k with
    | succ k => exact hom_C_ext (Nat.succ_ne_zero _) _ _
    | zero =>
      obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
      exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  base_right p q k h := by
    cases k with
    | succ k => exact hom_C_ext (Nat.succ_ne_zero _) _ _
    | zero =>
      obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
      refine NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun ⟨s, _⟩ => ?_)
      cases s <;> rfl
  equivariant p q k h γ τ := by
    cases k with
    | succ k => exact hom_C_ext (Nat.succ_ne_zero _) _ _
    | zero =>
      obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
      obtain rfl : γ = 1 := Subsingleton.elim _ _
      rw [map_one]
      exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  σ_right _ _ := hom_C_ext (Nat.succ_ne_zero _) _ _
  σ_left _ _ := hom_C_ext (Nat.succ_ne_zero _) _ _

/-- Every non-base simplex of `S^{q+1}` is `σ(s, t)`: `S.σ` is onto off the basepoint. -/
theorem sphere_σ_init (q : ℕ) (k : SimplexCategoryᵒᵖ) (v : SSet.OpenCube.{u} (q + 1) k) :
    (sphereSpectrum.{u}.σ q).app k
      (some ⟨Fin.init v.1, fun i => v.2 i.castSucc⟩, v.1 (Fin.last q)) = some v := by
  change SSet.OpenCube.normalize (Fin.snoc (α := fun _ => _) (Fin.init v.1) (v.1 (Fin.last q))) = _
  rw [Fin.snoc_init_self, SSet.OpenCube.normalize, dif_pos v.2]

/-- The corepresentation `C ∧ S = C`, universal bimorphism the unit `(x, s) ↦ σ^q(x, s)`. -/
def corepCS : (bimorphisms C.{u} sphereSpectrum.{u}).CorepresentableBy C.{u} :=
  corepC uCS (fun b => lift (𝟙 _) (toUnit _ ≫ SSet.sphereLevelι₀) ≫ b.b 0 0 0 rfl)
    (fun b => NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun a =>
      elem (b.base_left 0 0 0 rfl) k (a, s0 k)))
    (fun {Z} b => by
      refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => ?_)
      refine (elem (b.σ_left 0 0) k ((x, s0 k), t)).trans ?_
      have e2 : (b.b 1 0 1 rfl).app k (⟨⟩, s0 k) = (Z.base 1).app k ⟨⟩ :=
        elem (bim_C_left_pos b 1 0 1 rfl one_ne_zero) k (⟨⟩, s0 k)
      change (Z.act 1 _).hom.app k ((b.b 1 0 1 rfl).app k (⟨⟩, s0 k)) = _
      rw [e2]
      exact elem (Z.act_base 1 _) k ⟨⟩)
    (fun {Z} b => bim_ext fun p q k h => by
      by_cases hp : p = 0
      · subst hp
        cases q with
        | zero =>
          subst h
          refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, s⟩ => ?_)
          cases s with
          | none =>
            exact (elem (b.base_left 0 0 0 rfl) j (⟨⟩, s0 j)).trans
              (elem (b.base_right 0 0 0 rfl) j (x, ⟨⟩)).symm
          | some v =>
            rw [eq_s0 v]
            rfl
        | succ q =>
          have hk : k ≠ 0 := by omega
          change uCS.b 0 (q + 1) k h ≫ _ = _
          rw [hom_C_ext hk (uCS.b 0 (q + 1) k h) (toUnit _ ≫ C.base k), Category.assoc,
            (homFromC _ _ _).base]
          subst h
          refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, w⟩ => ?_)
          cases w with
          | none => exact (elem (b.base_right 0 (q + 1) _ rfl) j (x, ⟨⟩)).symm
          | some v =>
            rw [← sphere_σ_init q j v]
            symm
            have e3 : ∀ y s, (b.b (0 + 1) q (0 + q + 1) (Nat.add_right_comm 0 1 q)).app j (y, s) =
                (Z.base _).app j ⟨⟩ := fun y s =>
              elem (bim_C_left_pos b (0 + 1) q _ _ one_ne_zero) j (y, s)
            refine (elem (b.σ_right 0 q) j (x, (some ⟨Fin.init v.1, fun i => v.2 i.castSucc⟩,
              v.1 (Fin.last q)))).trans ((elem (b.σ_left 0 q) j ((x, some ⟨Fin.init v.1,
                fun i => v.2 i.castSucc⟩), v.1 (Fin.last q))).trans ?_)
            exact act_base_app _ (e3 _ _)
      · rw [bim_C_left_pos b p q k h hp]
        change uCS.b p q k h ≫ _ = _
        rw [bim_C_left_pos uCS p q k h hp, Category.assoc, (homFromC _ _ _).base])
    (fun f => NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))

/-- The corepresentation `S ∧ C = C`, universal bimorphism the unit `(s, x) ↦ χ σ^q(x, s)`. -/
def corepSC : (bimorphisms sphereSpectrum.{u} C.{u}).CorepresentableBy C.{u} :=
  corepC uSC (fun b => lift (toUnit _ ≫ SSet.sphereLevelι₀) (𝟙 _) ≫ b.b 0 0 0 rfl)
    (fun b => NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun a =>
      elem (b.base_right 0 0 0 rfl) k (s0 k, a)))
    (fun {Z} b => by
      refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => ?_)
      exact (elem (b.σ_right 0 0) k (s0 k, (x, t))).symm.trans
        (elem (bim_C_right_pos b 0 1 1 rfl one_ne_zero) k (s0 k, ⟨⟩)))
    (fun {Z} b => bim_ext fun p q k h => by
      by_cases hq : q = 0
      · subst hq
        cases p with
        | zero =>
          subst h
          refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨s, x⟩ => ?_)
          cases s with
          | none =>
            exact (elem (b.base_right 0 0 0 rfl) j (s0 j, ⟨⟩)).trans
              (elem (b.base_left 0 0 0 rfl) j (⟨⟩, x)).symm
          | some v =>
            rw [eq_s0 v]
            rfl
        | succ p =>
          have hk : k ≠ 0 := by omega
          change uSC.b (p + 1) 0 k h ≫ _ = _
          rw [hom_C_ext hk (uSC.b (p + 1) 0 k h) (toUnit _ ≫ C.base k), Category.assoc,
            (homFromC _ _ _).base]
          subst h
          refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨w, x⟩ => ?_)
          cases w with
          | none => exact (elem (b.base_left (p + 1) 0 _ rfl) j (⟨⟩, x)).symm
          | some v =>
            rw [← sphere_σ_init p j v]
            have e1 := elem (b.σ_left p 0) j ((some ⟨Fin.init v.1, fun i => v.2 i.castSucc⟩, x),
              v.1 (Fin.last p))
            have e2 := elem (b.σ_right p 0) j (some ⟨Fin.init v.1, fun i => v.2 i.castSucc⟩,
              (x, v.1 (Fin.last p)))
            have e3 := elem (bim_C_right_pos b p 1 (p + 0 + 1) rfl one_ne_zero) j
              (some ⟨Fin.init v.1, fun i => v.2 i.castSucc⟩, ⟨⟩)
            exact (act_eq_base _ (e1.symm.trans (e2.symm.trans e3))).symm
      · rw [bim_C_right_pos b p q k h hq]
        change uSC.b p q k h ≫ _ = _
        rw [bim_C_right_pos uSC p q k h hq, Category.assoc, (homFromC _ _ _).base])
    (fun f => NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))

/-- The smash product is the chosen corepresenting object, isomorphic to `C`. -/
noncomputable def smashIso {X Y : SSet.SymmetricSpectrum.{u}} [(bimorphisms X Y).IsCorepresentable]
    (R : (bimorphisms X Y).CorepresentableBy C.{u}) : smash X Y ≅ C.{u} :=
  (bimorphisms X Y).corepresentableBy.uniqueUpToIso R

theorem smashι_hom {X Y : SSet.SymmetricSpectrum.{u}} [(bimorphisms X Y).IsCorepresentable]
    (R : (bimorphisms X Y).CorepresentableBy C.{u}) (p q k : ℕ) (h : p + q = k) :
    (smashι X Y).b p q k h ≫ Hom.app (smashIso R).hom k = (R.homEquiv (𝟙 C.{u})).b p q k h := by
  have e : (smashι X Y).comp (smashIso R).hom =
      (bimorphisms X Y).corepresentableBy.homEquiv (smashIso R).hom :=
    ((bimorphisms X Y).corepresentableBy.homEquiv_eq _).symm
  have key : (smashι X Y).comp (smashIso R).hom = R.homEquiv (𝟙 C.{u}) := by
    rw [e]
    exact Equiv.apply_symm_apply _ _
  exact congrArg (fun b => Bimorphism.b b p q k h) key

theorem smashι_eq {X Y : SSet.SymmetricSpectrum.{u}} [(bimorphisms X Y).IsCorepresentable]
    (R : (bimorphisms X Y).CorepresentableBy C.{u}) (p q k : ℕ) (h : p + q = k) :
    (smashι X Y).b p q k h = (R.homEquiv (𝟙 C.{u})).b p q k h ≫ Hom.app (smashIso R).inv k := by
  rw [← smashι_hom R, Category.assoc]
  have hi := congrArg (fun f => Hom.app f k) (smashIso R).hom_inv_id
  change Hom.app _ k ≫ Hom.app _ k = 𝟙 _ at hi
  rw [hi, Category.comp_id]

instance : (bimorphisms C.{u} C.{u}).IsCorepresentable := corepCC.isCorepresentable
instance : (bimorphisms C.{u} sphereSpectrum.{u}).IsCorepresentable := corepCS.isCorepresentable
instance : (bimorphisms sphereSpectrum.{u} C.{u}).IsCorepresentable := corepSC.isCorepresentable

/-- The right unit convention for `C`: `C ∧ S ≅ C`, `i₀,₀(x, s) ↦ x` for `s` off the basepoint.
Catalogue: ht-con-strict-unit-conventions-for-the-sphere-spectrum-in-the-smash.
See more: Schwede, Symmetric spectra, Construction 5.6. -/
noncomputable def smashRightUnitorC : SmashRightUnitor C.{u} where
  iso := smashIso corepCS
  comm p q k x v := by
    by_cases hpq : p + q = 0
    · obtain rfl : p = 0 := by omega
      obtain rfl : q = 0 := by omega
      exact elem (smashι_hom corepCS 0 0 0 rfl) k (x, some v)
    · exact (C_subsingleton hpq k).elim _ _

/-- The left unit convention for `C`: `S ∧ C ≅ C`, `i₀,₀(s, x) ↦ x` for `s` off the basepoint.
Catalogue: ht-con-strict-unit-conventions-for-the-sphere-spectrum-in-the-smash.
See more: Schwede, Symmetric spectra, Construction 5.6. -/
noncomputable def smashLeftUnitorC : SmashLeftUnitor C.{u} where
  iso := smashIso corepSC
  comm p q k x v := by
    by_cases hpq : p + q = 0
    · obtain rfl : p = 0 := by omega
      obtain rfl : q = 0 := by omega
      exact elem (smashι_hom corepSC 0 0 0 rfl) k (some v, x)
    · exact (C_subsingleton hpq k).elim _ _

/-- The symmetry isomorphism of `C ∧ C`: the identity, as `x ∧ y = y ∧ x` on `S⁰`.
Catalogue: ht-con-symmetry-isomorphism-braiding-for-the-smash-product.
See more: Schwede, Symmetric spectra, §5.2, eq. (5.7)-(5.8). -/
noncomputable def smashBraidingC : SmashBraiding C.{u} C.{u} where
  hom := 𝟙 _
  comm p q k h := by
    have hu : ev.b p q k h =
        lift (snd _ _) (fst _ _) ≫ ev.b q p k ((Nat.add_comm q p).trans h) := by
      by_cases hk : k = 0
      · subst hk
        obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
        refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨⟨x⟩, ⟨y⟩⟩ => ?_)
        change (⟨x && y⟩ : ULift Bool) = ⟨y && x⟩
        rw [Bool.and_comm]
      · exact hom_C_ext hk _ _
    unfold smashTwistComponent
    rw [smashι_eq corepCC, smashι_eq corepCC]
    simp only [Category.assoc]
    rw [← Hom.act]
    change (ev.b p q k h ≫ 𝟙 _) ≫ Hom.app (smashIso corepCC).inv k ≫ 𝟙 _ =
      lift _ _ ≫ (ev.b q p k _ ≫ 𝟙 _) ≫ 𝟙 _ ≫ Hom.app (smashIso corepCC).inv k
    simp only [Category.comp_id, Category.id_comp]
    rw [hu, Category.assoc]

/-- A bimorphism `(W', V) → Z` precomposed with `f : W → W'`. -/
def precompLeft {W W' V Z : SSet.SymmetricSpectrum.{u}} (f : W ⟶ W') (b : Bimorphism W' V Z) :
    Bimorphism W V Z where
  b p q k h := (Hom.app f p ▷ V.X q) ≫ b.b p q k h
  base_left p q k h := by rw [← Category.assoc, ← comp_whiskerRight, f.base, b.base_left]
  base_right p q k h := by
    rw [← Category.assoc, whisker_exchange, Category.assoc, b.base_right, ← Category.assoc,
      comp_toUnit]
  equivariant p q k h γ τ := by
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨w, v⟩ => ?_)
    exact (congrArg (fun y => (b.b p q k h).app j (y, (V.act q τ).hom.app j v))
      (elem (f.act p γ) j w)).trans (elem (b.equivariant p q k h γ τ) j ((Hom.app f p).app j w, v))
  σ_right p q := by
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨w, v, t⟩ => ?_)
    exact elem (b.σ_right p q) j ((Hom.app f p).app j w, (v, t))
  σ_left p q := by
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨⟨w, v⟩, t⟩ => ?_)
    exact (elem (b.σ_left p q) j (((Hom.app f p).app j w, v), t)).trans
      (congrArg (fun y => ((Z.act (p + q + 1) (Equiv.Perm.blockSum p (q + 1)
        (1, Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)))).hom).app j
          ((b.b (p + 1) q (p + q + 1) (Nat.add_right_comm p 1 q)).app j (y, v)))
        (elem (f.σ p) j (w, t)).symm)

/-- A bimorphism `(W, V') → Z` precomposed with `g : V → V'`. -/
def precompRight {W V V' Z : SSet.SymmetricSpectrum.{u}} (g : V ⟶ V') (b : Bimorphism W V' Z) :
    Bimorphism W V Z where
  b p q k h := (W.X p ◁ Hom.app g q) ≫ b.b p q k h
  base_left p q k h := by
    rw [← Category.assoc, ← whisker_exchange, Category.assoc, b.base_left, ← Category.assoc,
      comp_toUnit]
  base_right p q k h := by rw [← Category.assoc, ← whiskerLeft_comp, g.base, b.base_right]
  equivariant p q k h γ τ := by
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨w, v⟩ => ?_)
    exact (congrArg (fun y => (b.b p q k h).app j ((W.act p γ).hom.app j w, y))
      (elem (g.act q τ) j v)).trans (elem (b.equivariant p q k h γ τ) j (w, (Hom.app g q).app j v))
  σ_right p q := by
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨w, v, t⟩ => ?_)
    exact (congrArg (fun y => (b.b p (q + 1) (p + q + 1) rfl).app j (w, y))
      (elem (g.σ q) j (v, t))).trans (elem (b.σ_right p q) j (w, ((Hom.app g q).app j v, t)))
  σ_left p q := by
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨⟨w, v⟩, t⟩ => ?_)
    exact elem (b.σ_left p q) j ((w, (Hom.app g q).app j v), t)

theorem precompLeft_precompLeft {W W' V Z : SSet.SymmetricSpectrum.{u}} (f : W ⟶ W')
    (g : W' ⟶ W) (hfg : f ≫ g = 𝟙 W) (b : Bimorphism W V Z) :
    precompLeft f (precompLeft g b) = b := bim_ext fun p q k h => by
  change (Hom.app f p ▷ _) ≫ (Hom.app g p ▷ _) ≫ b.b p q k h = _
  have hi := congrArg (fun e => Hom.app e p) hfg
  change Hom.app f p ≫ Hom.app g p = 𝟙 _ at hi
  rw [← Category.assoc, ← comp_whiskerRight, hi, id_whiskerRight, Category.id_comp]

theorem precompRight_precompRight {W V V' Z : SSet.SymmetricSpectrum.{u}} (f : V ⟶ V')
    (g : V' ⟶ V) (hfg : f ≫ g = 𝟙 V) (b : Bimorphism W V Z) :
    precompRight f (precompRight g b) = b := bim_ext fun p q k h => by
  change (_ ◁ Hom.app f q) ≫ (_ ◁ Hom.app g q) ≫ b.b p q k h = _
  have hi := congrArg (fun e => Hom.app e q) hfg
  change Hom.app f q ≫ Hom.app g q = 𝟙 _ at hi
  rw [← Category.assoc, ← whiskerLeft_comp, hi, whiskerLeft_id, Category.id_comp]

/-- `W ∧ C = C` for `W ≅ C`, transported from `C ∧ C = C`. -/
def corepLeft {W : SSet.SymmetricSpectrum.{u}} (e : W ≅ C.{u}) :
    (bimorphisms W C.{u}).CorepresentableBy C.{u} where
  homEquiv :=
    { toFun f := precompLeft e.hom (corepCC.homEquiv f)
      invFun b := corepCC.homEquiv.symm (precompLeft e.inv b)
      left_inv f := (congrArg corepCC.homEquiv.symm
        (precompLeft_precompLeft _ _ e.inv_hom_id _)).trans (Equiv.symm_apply_apply _ _)
      right_inv b := (congrArg (precompLeft e.hom) (Equiv.apply_symm_apply _ _)).trans
        (precompLeft_precompLeft _ _ e.hom_inv_id _) }
  homEquiv_comp g f := bim_ext fun p q k h => by
    change (Hom.app e.hom p ▷ _) ≫ (ev.b p q k h ≫ Hom.app f k ≫ Hom.app g k) =
      ((Hom.app e.hom p ▷ _) ≫ ev.b p q k h ≫ Hom.app f k) ≫ Hom.app g k
    simp only [Category.assoc]

/-- `C ∧ W = C` for `W ≅ C`, transported from `C ∧ C = C`. -/
def corepRight {W : SSet.SymmetricSpectrum.{u}} (e : W ≅ C.{u}) :
    (bimorphisms C.{u} W).CorepresentableBy C.{u} where
  homEquiv :=
    { toFun f := precompRight e.hom (corepCC.homEquiv f)
      invFun b := corepCC.homEquiv.symm (precompRight e.inv b)
      left_inv f := (congrArg corepCC.homEquiv.symm
        (precompRight_precompRight _ _ e.inv_hom_id _)).trans (Equiv.symm_apply_apply _ _)
      right_inv b := (congrArg (precompRight e.hom) (Equiv.apply_symm_apply _ _)).trans
        (precompRight_precompRight _ _ e.hom_inv_id _) }
  homEquiv_comp g f := bim_ext fun p q k h => by
    change (_ ◁ Hom.app e.hom q) ≫ (ev.b p q k h ≫ Hom.app f k ≫ Hom.app g k) =
      ((_ ◁ Hom.app e.hom q) ≫ ev.b p q k h ≫ Hom.app f k) ≫ Hom.app g k
    simp only [Category.assoc]

/-- `(C ∧ C) ∧ C = C`. -/
def corepL : (bimorphisms (smash C.{u} C.{u}) C.{u}).CorepresentableBy C.{u} :=
  corepLeft (smashIso corepCC)

/-- `C ∧ (C ∧ C) = C`. -/
def corepR : (bimorphisms C.{u} (smash C.{u} C.{u})).CorepresentableBy C.{u} :=
  corepRight (smashIso corepCC)

instance : (bimorphisms (smash C.{u} C.{u}) C.{u}).IsCorepresentable := corepL.isCorepresentable
instance : (bimorphisms C.{u} (smash C.{u} C.{u})).IsCorepresentable := corepR.isCorepresentable

/-- The associativity isomorphism `(C ∧ C) ∧ C ≅ C ∧ (C ∧ C)`, through `C`: on `S⁰` it is
`(x ∧ y) ∧ z = x ∧ (y ∧ z)`.
Catalogue: ht-con-associativity-isomorphism-symmetric-monoidal-structure.
See more: Schwede, Symmetric spectra, §5.2 (associativity isomorphism). -/
noncomputable def smashAssociatorC : SmashAssociator C.{u} C.{u} C.{u} where
  iso := smashIso corepL ≪≫ (smashIso corepR).symm
  comm p q r := by
    have key : (α_ (C.X p) (C.X q) (C.X r)).inv ≫ ((smashι C C).b p q (p + q) rfl ▷ C.X r) ≫
        (corepL.{u}.homEquiv (𝟙 C)).b (p + q) r (p + q + r) rfl =
        (C.X p ◁ (smashι C C).b q r (q + r) rfl) ≫
          (corepR.{u}.homEquiv (𝟙 C)).b p (q + r) (p + q + r) (Nat.add_assoc p q r).symm := by
      refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, y, z⟩ => ?_)
      have h1 : (Hom.app (smashIso corepCC).hom (p + q)).app j
          (((smashι C C).b p q (p + q) rfl).app j (x, y)) = (ev.b p q (p + q) rfl).app j (x, y) :=
        elem (smashι_hom corepCC p q (p + q) rfl) j (x, y)
      have h2 : (Hom.app (smashIso corepCC).hom (q + r)).app j
          (((smashι C C).b q r (q + r) rfl).app j (y, z)) = (ev.b q r (q + r) rfl).app j (y, z) :=
        elem (smashι_hom corepCC q r (q + r) rfl) j (y, z)
      change (ev.b (p + q) r (p + q + r) rfl).app j ((Hom.app (smashIso corepCC).hom (p + q)).app j
          (((smashι C C).b p q (p + q) rfl).app j (x, y)), z) =
        (ev.b p (q + r) (p + q + r) (Nat.add_assoc p q r).symm).app j
          (x, (Hom.app (smashIso corepCC).hom (q + r)).app j
            (((smashι C C).b q r (q + r) rfl).app j (y, z)))
      rw [h1, h2]
      by_cases hz : p + q + r = 0
      · obtain rfl : p = 0 := by omega
        obtain rfl : q = 0 := by omega
        obtain rfl : r = 0 := by omega
        obtain ⟨x⟩ := x
        obtain ⟨y⟩ := y
        obtain ⟨z⟩ := z
        change (⟨(x && y) && z⟩ : ULift Bool) = ⟨x && (y && z)⟩
        rw [Bool.and_assoc]
      · exact (C_subsingleton hz j).elim _ _
    rw [smashι_eq corepR, ← reassoc_of% key]
    change _ ≫ _ ≫ (smashι (smash C C) C).b (p + q) r (p + q + r) rfl ≫
      Hom.app (smashIso corepL).hom _ ≫ Hom.app (smashIso corepR).inv _ = _
    rw [reassoc_of% (smashι_hom corepL (p + q) r (p + q + r) rfl)]

section Perm

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]

/-- The braiding `τ_{X,X}` as an automorphism of `X ⊗ X`. -/
def braidAut (X : D) : Aut (X ⊗ X) := β_ X X

/-- `Σ₂ → Aut (X ⊗ X)`, the transposition going to the braiding `τ_{X,X}`. -/
noncomputable def permActTwo (X : D) : Equiv.Perm (Fin 2) →* Aut (rightTensorPow X 2) where
  toFun γ := if γ = 1 then 1 else braidAut X
  map_one' := if_pos rfl
  map_mul' γ δ := by
    have hγ : ∀ γ : Equiv.Perm (Fin 2), γ = 1 ∨ γ = Equiv.swap 0 1 := by
      intro γ
      have h10 : γ 1 ≠ γ 0 := γ.injective.ne (by decide)
      have hcase : ∀ y : Fin 2, y = 0 ∨ y = 1 := by decide
      rcases hcase (γ 0) with h0 | h0 <;> rcases hcase (γ 1) with h1 | h1
      · exact absurd (h1.trans h0.symm) h10
      · exact Or.inl (Equiv.ext fun i => by fin_cases i <;> simp [h0, h1])
      · exact Or.inr (Equiv.ext fun i => by fin_cases i <;> simp [h0, h1])
      · exact absurd (h1.trans h0.symm) h10
    have hs : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by decide
    have hss : braidAut X * braidAut X = 1 :=
      Iso.ext (SymmetricCategory.symmetry X X)
    rcases hγ γ with rfl | rfl <;> rcases hγ δ with rfl | rfl
    · simp
    · simp only [one_mul, if_neg hs, ↓reduceIte]
    · simp only [mul_one, if_neg hs, ↓reduceIte]
    · simp only [Equiv.swap_mul_self, if_neg hs, ↓reduceIte]
      exact hss.symm

/-- The `Σ₂`-action on `X^(2) = X ⊗ X` in a symmetric monoidal category: the transposition acts
by the symmetry `τ_{X,X}`. -/
noncomputable def tensorPowPermActionTwo (X : D) : TensorPowPermAction X 2 where
  act := permActTwo X
  act_swap i h := by
    obtain rfl : i = 0 := by omega
    have hs : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by decide
    change (permActTwo X (Equiv.swap 0 1)).hom = _
    change (if _ = (1 : Equiv.Perm (Fin 2)) then (1 : Aut (X ⊗ X)) else _).hom = _
    rw [if_neg hs]
    rfl

end Perm

open Simplicial in
/-- The `Σ₂`-action on `Δ[1] × Δ[1]` (cartesian symmetric monoidal structure of simplicial sets):
the transposition swaps the two coordinates.
Catalogue: ht-con-permutation-action-of-n-on-an-n-fold-tensor-smash-power-in-a.
See more: Schwede, Symmetric spectra, Remark 5.12. -/
noncomputable def sigmaTwoActionStdSimplex : TensorPowPermAction (Δ[1] : SSet.{u}) 2 :=
  tensorPowPermActionTwo _

section Sphere

open SSet SSet.OpenCube Simplicial

/-- `Fin.append` read on values. -/
theorem append_val {α : Type*} {n m k : ℕ} (h : n + m = k) (a : Fin n → α) (b : Fin m → α)
    (i : Fin k) : Fin.append a b (Fin.cast h.symm i) =
      if hi : (i : ℕ) < n then a ⟨i, hi⟩ else b ⟨i - n, by omega⟩ := by
  subst h
  refine Fin.addCases (fun c => ?_) (fun c => ?_) i
  · rw [Fin.cast_eq_self, Fin.append_left, dif_pos (by simp)]
    rfl
  · rw [Fin.cast_eq_self, Fin.append_right, dif_neg (by simp)]
    congr 1
    ext
    simp

/-- `Fin.snoc` read on values. -/
theorem snoc_val {α : Type*} {n : ℕ} (a : Fin n → α) (t : α) (i : Fin (n + 1)) :
    Fin.snoc (α := fun _ => α) a t i = if hi : (i : ℕ) < n then a ⟨i, hi⟩ else t := by
  refine Fin.lastCases ?_ (fun c => ?_) i
  · rw [Fin.snoc_last, dif_neg (by simp)]
  · rw [Fin.snoc_castSucc, dif_pos (by simp)]
    rfl

/-- `χ_{m,n}` transported to `Σ_k`, read on values. -/
theorem blockShuffleTo_val (m n k : ℕ) (h : m + n = k) (i : Fin k) :
    (Equiv.Perm.blockShuffleTo m n k h i : ℕ) = if (i : ℕ) < m then i + n else i - m := by
  subst h
  simp only [Equiv.Perm.blockShuffleTo, Equiv.permCongr_apply, finCongr_symm, finCongr_apply,
    Fin.val_cast, FunctionSpectrumSanity.blockShuffle_val]

/-- An interior tuple normalizes to itself. -/
theorem normalize_some {n : ℕ} {k : SimplexCategoryᵒᵖ} (v : Fin n → (Δ[1] : SSet.{u}).obj k)
    (h : ∀ i, CubeInterior k (v i)) : normalize v = some ⟨v, h⟩ := dif_pos h

/-- A tuple with a boundary coordinate normalizes to the basepoint. -/
theorem normalize_none {n : ℕ} {k : SimplexCategoryᵒᵖ} (v : Fin n → (Δ[1] : SSet.{u}).obj k)
    (h : ¬ ∀ i, CubeInterior k (v i)) : normalize v = none := dif_neg h

/-- Concatenation with the basepoint is the basepoint. -/
theorem mul_none {n m p : ℕ} (h : n + m = p) {k : SimplexCategoryᵒᵖ}
    (x : Option (OpenCube.{u} n k)) : mul h x (none : Option (OpenCube.{u} m k)) = none := by
  cases x <;> rfl

/-- The concatenation `Sᵖ ∧ S^q → S^{p+q}` commutes with the block shuffle. -/
theorem mul_comm_shuffle {p q k : ℕ} (h : p + q = k) (h' : q + p = k) {j : SimplexCategoryᵒᵖ}
    (x : Option (OpenCube.{u} p j)) (y : Option (OpenCube.{u} q j)) :
    mul h x y = (sphereSpectrum.{u}.act k (Equiv.Perm.blockShuffleTo q p k h')).hom.app j
      (mul h' y x) := by
  cases x with
  | none => cases y <;> rfl
  | some v =>
    cases y with
    | none => rfl
    | some w =>
      change some (append h v w) = normalize (fun i => (append h' w v).1 _)
      rw [normalize_some]
      · refine congrArg some (Subtype.ext (funext fun i => ?_))
        obtain ⟨i, rfl⟩ := (Equiv.Perm.blockShuffleTo q p k h').surjective i
        simp only [append, Equiv.symm_apply_apply]
        have hv := blockShuffleTo_val q p k h' i
        generalize Equiv.Perm.blockShuffleTo q p k h' i = c at hv ⊢
        rw [append_val h, append_val h']
        split_ifs at hv ⊢ <;> first | omega | exact congrArg _ (Fin.ext (by simp only; omega))
      · intro i
        exact (append h' w v).2 _

/-- `σ(v, t)` is the basepoint when the circle coordinate `t` lies on `∂Δ[1]`. -/
theorem sphere_σ_none {n : ℕ} {j : SimplexCategoryᵒᵖ} (v : OpenCube.{u} n j)
    (t : (Δ[1] : SSet.{u}).obj j) (ht : ¬ CubeInterior j t) :
    (sphereSpectrum.{u}.σ n).app j (some v, t) = none := by
  change normalize _ = none
  exact normalize_none _ fun h => ht (by simpa only [Fin.snoc_last] using h (Fin.last n))

/-- The concatenation bimorphism `μ : (S, S) → S`, `μ_{p,q}(v, w) = (v, w)` (HSS Example 1.2.4:
`S` is a commutative symmetric ring spectrum). -/
def sphereMulBim : Bimorphism sphereSpectrum.{u} sphereSpectrum.{u} sphereSpectrum.{u} where
  b p q k h := sphereLevelμ p q k h
  base_left p q k h := SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.μ_base_left p q k h
  base_right p q k h := SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.μ_base_right p q k h
  equivariant p q k h γ τ := SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.μ_equivariant p q k h γ τ
  σ_right p q := by
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, y, t⟩ => ?_)
    change mul rfl x ((sphereSpectrum.{u}.σ q).app j (y, t)) =
      (sphereSpectrum.{u}.σ (p + q)).app j (mul rfl x y, t)
    cases x with
    | none => rfl
    | some v =>
      cases y with
      | none => rfl
      | some w =>
        by_cases ht : CubeInterior j t
        · rw [FunctionSpectrumSanity.sphere_σ_some w t ht]
          change _ = (sphereSpectrum.{u}.σ (p + q)).app j (some (append rfl v w), t)
          rw [FunctionSpectrumSanity.sphere_σ_some _ t ht]
          refine congrArg some (Subtype.ext (funext fun i => ?_))
          change Fin.append v.1 (Fin.snoc (α := fun _ => _) w.1 t) (Fin.cast _ i) =
            Fin.snoc (α := fun _ => _) (fun i => Fin.append v.1 w.1 (Fin.cast _ i)) t i
          simp only [Nat.add_eq, append_val, snoc_val]
          split_ifs <;> first | omega | rfl
        · rw [sphere_σ_none w t ht, mul_none]
          exact (sphere_σ_none (append rfl v w) t ht).symm
  σ_left p q := by
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨⟨x, y⟩, t⟩ => ?_)
    change (sphereSpectrum.{u}.σ (p + q)).app j (mul rfl x y, t) =
      (sphereSpectrum.{u}.act (p + q + 1) (Equiv.Perm.blockSum p (q + 1)
        (1, Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)))).hom.app j
          (mul (Nat.add_right_comm p 1 q) ((sphereSpectrum.{u}.σ p).app j (x, t)) y)
    cases x with
    | none => rfl
    | some v =>
      cases y with
      | none =>
        generalize (sphereSpectrum.{u}.σ p).app j (some v, t) = z
        cases z <;> rfl
      | some w =>
        by_cases ht : CubeInterior j t
        · rw [FunctionSpectrumSanity.sphere_σ_some v t ht]
          change (sphereSpectrum.{u}.σ (p + q)).app j (some (append rfl v w), t) = _
          rw [FunctionSpectrumSanity.sphere_σ_some _ t ht]
          change _ = (sphereSpectrum.{u}.act (p + q + 1) _).hom.app j (some (append _ _ w))
          rw [FunctionSpectrumSanity.sphere_act_some]
          refine congrArg some (Subtype.ext (funext fun i => ?_))
          obtain ⟨i, rfl⟩ := (Equiv.Perm.blockSum p (q + 1)
            (1, Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q))).surjective i
          simp only [append, Equiv.symm_apply_apply]
          have hv := FunctionSpectrumSanity.blockSum_val p (q + 1) 1
            (Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)) i
          simp only [Equiv.Perm.one_apply, blockShuffleTo_val] at hv
          generalize Equiv.Perm.blockSum p (q + 1)
            (1, Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)) i = c at hv ⊢
          rw [snoc_val, append_val (Nat.add_right_comm p 1 q)]
          simp only [append_val, snoc_val]
          split_ifs at hv ⊢ <;> first | omega | rfl |
            exact congrArg _ (Fin.ext (by simp only; omega))
        · rw [sphere_σ_none v t ht]
          change (sphereSpectrum.{u}.σ (p + q)).app j (some (append rfl v w), t) = _
          rw [sphere_σ_none _ t ht]
          rfl

/-- `μ_{p,0}(x, 1) = x`. -/
theorem sphereMulBim_unit_right (p : ℕ) (j : SimplexCategoryᵒᵖ)
    (x : (sphereSpectrum.{u}.X p).obj j) :
    (sphereMulBim.{u}.b p 0 p rfl).app j (x, s0 j) = x :=
  elem (SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.μ_unit_right p) j (x, ⟨⟩)

/-- `μ_{0,p}(1, x) = x`. -/
theorem sphereMulBim_unit_left (p : ℕ) (j : SimplexCategoryᵒᵖ)
    (x : (sphereSpectrum.{u}.X p).obj j) :
    (sphereMulBim.{u}.b 0 p p (Nat.zero_add p)).app j (s0 j, x) = x :=
  elem (SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.μ_unit_left p) j (⟨⟩, x)

/-- `μ_{p,q}(x, v) = σ^q(x, v)`: `μ` is the unit bimorphism of `S`. -/
theorem sphereMulBim_iter (p q : ℕ) (j : SimplexCategoryᵒᵖ)
    (x : (sphereSpectrum.{u}.X p).obj j) (v : OpenCube.{u} q j) :
    (sphereMulBim.{u}.b p q (p + q) rfl).app j (x, some v) =
      iterStructureMap sphereSpectrum.{u}.σ p j q x v.1 :=
  (FunctionSpectrumSanity.bim_sphere_right sphereMulBim p j x q v).trans
    (congrArg (fun z => iterStructureMap sphereSpectrum.{u}.σ p j q z v.1)
      (sphereMulBim_unit_right p j x))

/-- The function spectrum `Hom_S(S, S) = S` of the sphere spectrum, with evaluation the
concatenation `μ : (S, S) → S`: every bimorphism `b : (Z, S) → S` factors through `z ↦ b(z, 1)`.
Catalogue: ht-def-function-spectrum-2.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 2.2.9. -/
def functionSpectrumS : FunctionSpectrum sphereSpectrum.{u} sphereSpectrum.{u} :=
  FunctionSpectrumSanity.functionSpectrumSphere sphereMulBim fun p q j x v =>
    sphereMulBim_iter p q j x v

/-- The action of `γ ∈ Σₙ` is injective on simplices. -/
theorem act_inj {Z : SSet.SymmetricSpectrum.{u}} {n : ℕ} (γ : Equiv.Perm (Fin n))
    {j : SimplexCategoryᵒᵖ} {y y' : (Z.X n).obj j}
    (h : (Z.act n γ).hom.app j y = (Z.act n γ).hom.app j y') : y = y' :=
  (elem (Z.act n γ).hom_inv_id j y).symm.trans
    ((congrArg ((Z.act n γ).inv.app j) h).trans (elem (Z.act n γ).hom_inv_id j y'))

/-- A level of an isomorphism of spectra is injective on simplices. -/
theorem iso_app_inj {X Y : SSet.SymmetricSpectrum.{u}} (e : X ≅ Y) {n : ℕ}
    {j : SimplexCategoryᵒᵖ} {y y' : (X.X n).obj j}
    (h : (Hom.app e.hom n).app j y = (Hom.app e.hom n).app j y') : y = y' :=
  (elem (congrArg (fun f => Hom.app f n) e.hom_inv_id) j y).symm.trans
    ((congrArg ((Hom.app e.inv n).app j) h).trans
      (elem (congrArg (fun f => Hom.app f n) e.hom_inv_id) j y'))

/-- A corepresentation of `Bimor((X, S), −)` by `X` from a unit bimorphism
`u : (X, S) → X` with `u_{p,0}(x, 1) = x`. -/
def corepRightUnit {X : SSet.SymmetricSpectrum.{u}} (u : Bimorphism X sphereSpectrum.{u} X)
    (hu : ∀ p j x, (u.b p 0 p rfl).app j (x, s0 j) = x) :
    (bimorphisms X sphereSpectrum.{u}).CorepresentableBy X where
  homEquiv :=
    { toFun f := u.comp f
      invFun b := FunctionSpectrumSanity.sphereLift b
      left_inv f := Hom.ext (funext fun p => NatTrans.ext (funext fun j =>
        ConcreteCategory.hom_ext _ _ fun x =>
          congrArg ((Hom.app f p).app j) (hu p j x)))
      right_inv b := bim_ext fun p q k h => by
        subst h
        refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ => ?_)
        cases y with
        | none =>
          exact (elem ((u.comp (FunctionSpectrumSanity.sphereLift b)).base_right p q _ rfl) j
            (x, ⟨⟩)).trans
            (elem (b.base_right p q _ rfl) j (x, ⟨⟩)).symm
        | some v =>
          refine (FunctionSpectrumSanity.bim_sphere_right
            (u.comp (FunctionSpectrumSanity.sphereLift b)) p j x q v).trans
            (Eq.trans ?_ (FunctionSpectrumSanity.bim_sphere_right b p j x q v).symm)
          refine congrArg (fun z => iterStructureMap _ p j q z v.1) ?_
          change (Hom.app (FunctionSpectrumSanity.sphereLift b) p).app j
            ((u.b p 0 p rfl).app j (x, s0 j)) = _
          rw [hu]
          rfl }
  homEquiv_comp _ _ := bim_ext fun _ _ _ _ => (Category.assoc _ _ _).symm

/-- The map `X → W`, `x ↦ b_{0,p}(1, x)`, of a bimorphism `b : (S, X) → W`. -/
def sphereLiftLeft {X W : SSet.SymmetricSpectrum.{u}} (b : Bimorphism sphereSpectrum.{u} X W) :
    X ⟶ W where
  app p := lift (toUnit _ ≫ SSet.sphereLevelι₀) (𝟙 _) ≫ b.b 0 p p (Nat.zero_add p)
  base p := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun a =>
    elem (b.base_right 0 p p _) k (s0 k, a))
  act p γ := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => by
    have e := elem (b.equivariant 0 p p (Nat.zero_add p) 1 γ) k (s0 k, x)
    have hperm : (finCongr (Nat.zero_add p)).permCongr (Equiv.Perm.blockSum 0 p (1, γ)) = γ := by
      ext i
      simp only [Equiv.permCongr_apply, finCongr_symm, finCongr_apply, Fin.val_cast,
        FunctionSpectrumSanity.blockSum_val]
      rw [dif_neg (by omega)]
      exact (Nat.zero_add _).trans (congrArg (fun a => (γ a : ℕ)) (Fin.ext (Nat.sub_zero _)))
    rw [hperm] at e
    exact e)
  σ p := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => by
    have key : ∀ n (hn : 0 + p = n), (b.b 0 (p + 1) (n + 1) (by omega)).app k
        (s0 k, (X.σ p).app k (x, t)) = (W.σ n).app k ((b.b 0 p n hn).app k (s0 k, x), t) := by
      intro n hn
      subst hn
      exact elem (b.σ_right 0 p) k (s0 k, (x, t))
    exact key p (Nat.zero_add p))

/-- A bimorphism `(S, X) → W` is determined by its components `b_{0,p}(1, −)`. -/
theorem bim_ext_left {X W : SSet.SymmetricSpectrum.{u}} {b b' : Bimorphism sphereSpectrum.{u} X W}
    (h0 : ∀ p j x, (b.b 0 p p (Nat.zero_add p)).app j (s0 j, x) =
      (b'.b 0 p p (Nat.zero_add p)).app j (s0 j, x)) : b = b' := by
  have key : ∀ q p k (h : q + p = k) j y x, (b.b q p k h).app j (y, x) =
      (b'.b q p k h).app j (y, x) := by
    intro q
    induction q with
    | zero =>
      intro p k h j y x
      obtain rfl : p = k := by omega
      cases y with
      | none =>
        exact (elem (b.base_left 0 p _ h) j (⟨⟩, x)).trans
          (elem (b'.base_left 0 p _ h) j (⟨⟩, x)).symm
      | some v =>
        rw [eq_s0 v]
        exact h0 p j x
    | succ q ih =>
      intro p k h j y x
      obtain rfl : k = q + p + 1 := by omega
      cases y with
      | none =>
        exact (elem (b.base_left _ p _ h) j (⟨⟩, x)).trans
          (elem (b'.base_left _ p _ h) j (⟨⟩, x)).symm
      | some v =>
        rw [← FunctionSpectrumSanity.sphere_σ_init q j v]
        have e := elem (b.σ_left q p) j ((some ⟨Fin.init v.1, fun i => v.2 i.castSucc⟩, x),
          v.1 (Fin.last q))
        have e' := elem (b'.σ_left q p) j ((some ⟨Fin.init v.1, fun i => v.2 i.castSucc⟩, x),
          v.1 (Fin.last q))
        have hi := ih p (q + p) rfl j (some ⟨Fin.init v.1, fun i => v.2 i.castSucc⟩) x
        exact act_inj _ (e.symm.trans ((congrArg (fun z => (W.σ (q + p)).app j
          (z, v.1 (Fin.last q))) hi).trans e'))
  exact bim_ext fun q p k h => NatTrans.ext (funext fun j =>
    ConcreteCategory.hom_ext _ _ fun ⟨y, x⟩ => key q p k h j y x)

/-- A corepresentation of `Bimor((S, X), −)` by `X` from a unit bimorphism
`u : (S, X) → X` with `u_{0,p}(1, x) = x`. -/
def corepLeftUnit {X : SSet.SymmetricSpectrum.{u}} (u : Bimorphism sphereSpectrum.{u} X X)
    (hu : ∀ p j x, (u.b 0 p p (Nat.zero_add p)).app j (s0 j, x) = x) :
    (bimorphisms sphereSpectrum.{u} X).CorepresentableBy X where
  homEquiv :=
    { toFun f := u.comp f
      invFun b := sphereLiftLeft b
      left_inv f := Hom.ext (funext fun p => NatTrans.ext (funext fun j =>
        ConcreteCategory.hom_ext _ _ fun x =>
          congrArg ((Hom.app f p).app j) (hu p j x)))
      right_inv b := bim_ext_left fun p j x => by
        change (Hom.app (sphereLiftLeft b) p).app j ((u.b 0 p p _).app j (s0 j, x)) = _
        rw [hu]
        rfl }
  homEquiv_comp _ _ := bim_ext fun _ _ _ _ => (Category.assoc _ _ _).symm

/-- The smash product is the chosen corepresenting object, isomorphic to `P`. -/
def smashIsoOf {X Y P : SSet.SymmetricSpectrum.{u}} [(bimorphisms X Y).IsCorepresentable]
    (R : (bimorphisms X Y).CorepresentableBy P) : smash X Y ≅ P :=
  (bimorphisms X Y).corepresentableBy.uniqueUpToIso R

/-- `S ∧ S ≅ P` carries the universal bimorphism to the corepresenting one. -/
theorem smashIsoOf_hom {X Y P : SSet.SymmetricSpectrum.{u}} [(bimorphisms X Y).IsCorepresentable]
    (R : (bimorphisms X Y).CorepresentableBy P) (p q k : ℕ) (h : p + q = k) :
    (smashι X Y).b p q k h ≫ Hom.app (smashIsoOf R).hom k = (R.homEquiv (𝟙 P)).b p q k h := by
  have e : (smashι X Y).comp (smashIsoOf R).hom =
      (bimorphisms X Y).corepresentableBy.homEquiv (smashIsoOf R).hom :=
    ((bimorphisms X Y).corepresentableBy.homEquiv_eq _).symm
  have key : (smashι X Y).comp (smashIsoOf R).hom = R.homEquiv (𝟙 P) := by
    rw [e]
    exact Equiv.apply_symm_apply _ _
  exact congrArg (fun b => Bimorphism.b b p q k h) key

/-- `S ∧ S = S`, universal bimorphism the concatenation `μ`. -/
def corepSphere : (bimorphisms sphereSpectrum.{u} sphereSpectrum.{u}).CorepresentableBy
    sphereSpectrum.{u} :=
  corepRightUnit sphereMulBim sphereMulBim_unit_right

instance : (bimorphisms sphereSpectrum.{u} sphereSpectrum.{u}).IsCorepresentable :=
  corepSphere.isCorepresentable

/-- The isomorphism `S ∧ S ≅ S`, `i_{p,q}(v, w) ↦ (v, w)`. -/
def smashSphereIso : smash sphereSpectrum.{u} sphereSpectrum.{u} ≅ sphereSpectrum.{u} :=
  smashIsoOf corepSphere

/-- `S ∧ S ≅ S` carries `i_{p,q}` to the concatenation `μ_{p,q}`. -/
theorem smashSphereIso_hom (p q k : ℕ) (h : p + q = k) (j : SimplexCategoryᵒᵖ)
    (z : (sphereSpectrum.{u}.X p ⊗ sphereSpectrum.{u}.X q).obj j) :
    (Hom.app smashSphereIso.{u}.hom k).app j
      (((smashι sphereSpectrum.{u} sphereSpectrum.{u}).b p q k h).app j z) =
      (sphereLevelμ p q k h).app j z :=
  elem (smashIsoOf_hom corepSphere p q k h) j z

/-- The right unit convention for the sphere spectrum: `S ∧ S ≅ S` with
`i_{p,q}(x, v) ↦ σ^q(x, v) = (x, v)`.
Catalogue: ht-con-strict-unit-conventions-for-the-sphere-spectrum-in-the-smash.
See more: Schwede, Symmetric spectra, Construction 5.6. -/
def smashRightUnitorSphere : SmashRightUnitor sphereSpectrum.{u} where
  iso := smashSphereIso
  comm p q k x v := (smashSphereIso_hom p q (p + q) rfl k (x, some v)).trans
    (sphereMulBim_iter p q k x v)

/-- The left unit convention for the sphere spectrum: `S ∧ S ≅ S` with
`i_{q,p}(v, x) ↦ χ_{p,q} σ^q(x, v)`, the concatenation `(v, x)`.
Catalogue: ht-con-strict-unit-conventions-for-the-sphere-spectrum-in-the-smash.
See more: Schwede, Symmetric spectra, Construction 5.6. -/
def smashLeftUnitorSphere : SmashLeftUnitor sphereSpectrum.{u} where
  iso := smashSphereIso
  comm p q k x v := by
    have hχ : Equiv.Perm.blockShuffleTo p q (p + q) rfl = Equiv.Perm.blockShuffle p q := by
      ext i
      simp only [Equiv.Perm.blockShuffleTo, Equiv.permCongr_apply, finCongr_symm,
        finCongr_apply, Fin.cast_eq_self]
    refine (smashSphereIso_hom q p (p + q) (Nat.add_comm q p) k (some v, x)).trans ?_
    refine (mul_comm_shuffle (Nat.add_comm q p) rfl (some v) x).trans ?_
    rw [hχ]
    exact congrArg _ (sphereMulBim_iter p q k x v)

/-- The symmetry isomorphism `τ_{S,S}` of `S ∧ S`: the identity, as `(v, w) = χ_{q,p} (w, v)` in
`S` (the sphere spectrum is commutative).
Catalogue: ht-con-symmetry-isomorphism-braiding-for-the-smash-product.
See more: Schwede, Symmetric spectra, §5.2, eq. (5.7)-(5.8). -/
def smashBraidingSphere : SmashBraiding sphereSpectrum.{u} sphereSpectrum.{u} where
  hom := 𝟙 _
  comm p q k h := by
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ => ?_)
    refine iso_app_inj smashSphereIso ?_
    change (Hom.app smashSphereIso.hom k).app j
        (((smashι sphereSpectrum.{u} sphereSpectrum.{u}).b p q k h).app j (x, y)) =
      (Hom.app smashSphereIso.hom k).app j
        ((((smash sphereSpectrum.{u} sphereSpectrum.{u}).act k (Equiv.Perm.blockShuffleTo q p k
          ((Nat.add_comm q p).trans h))).hom.app j)
            (((smashι sphereSpectrum.{u} sphereSpectrum.{u}).b q p k
              ((Nat.add_comm q p).trans h)).app j (y, x)))
    exact (smashSphereIso_hom p q k h j (x, y)).trans ((mul_comm_shuffle h _ x y).trans
      ((congrArg _ (smashSphereIso_hom q p k _ j (y, x))).symm.trans
        (elem (Hom.act smashSphereIso.hom k _) j _).symm))

/-- The unit bimorphism `(S ∧ S, S) → S ∧ S`, `μ` transported along `S ∧ S ≅ S`. -/
def smashSphereUnitRight :
    Bimorphism (smash sphereSpectrum.{u} sphereSpectrum.{u}) sphereSpectrum.{u}
      (smash sphereSpectrum.{u} sphereSpectrum.{u}) :=
  (precompLeft smashSphereIso.hom sphereMulBim).comp smashSphereIso.inv

/-- The unit bimorphism `(S, S ∧ S) → S ∧ S`, `μ` transported along `S ∧ S ≅ S`. -/
def smashSphereUnitLeft :
    Bimorphism sphereSpectrum.{u} (smash sphereSpectrum.{u} sphereSpectrum.{u})
      (smash sphereSpectrum.{u} sphereSpectrum.{u}) :=
  (precompRight smashSphereIso.hom sphereMulBim).comp smashSphereIso.inv

/-- `(S ∧ S) ∧ S = S ∧ S`. -/
def corepSphereL : (bimorphisms (smash sphereSpectrum.{u} sphereSpectrum.{u})
    sphereSpectrum.{u}).CorepresentableBy (smash sphereSpectrum.{u} sphereSpectrum.{u}) :=
  corepRightUnit smashSphereUnitRight fun p j x => by
    change (Hom.app smashSphereIso.inv p).app j ((sphereMulBim.b p 0 p rfl).app j
      ((Hom.app smashSphereIso.hom p).app j x, s0 j)) = x
    rw [sphereMulBim_unit_right]
    exact elem (congrArg (fun f => Hom.app f p) smashSphereIso.hom_inv_id) j x

/-- `S ∧ (S ∧ S) = S ∧ S`. -/
def corepSphereR : (bimorphisms sphereSpectrum.{u}
    (smash sphereSpectrum.{u} sphereSpectrum.{u})).CorepresentableBy
      (smash sphereSpectrum.{u} sphereSpectrum.{u}) :=
  corepLeftUnit smashSphereUnitLeft fun p j x => by
    change (Hom.app smashSphereIso.inv p).app j ((sphereMulBim.b 0 p p _).app j
      (s0 j, (Hom.app smashSphereIso.hom p).app j x)) = x
    rw [sphereMulBim_unit_left]
    exact elem (congrArg (fun f => Hom.app f p) smashSphereIso.hom_inv_id) j x

instance : (bimorphisms (smash sphereSpectrum.{u} sphereSpectrum.{u})
    sphereSpectrum.{u}).IsCorepresentable :=
  corepSphereL.isCorepresentable

instance : (bimorphisms sphereSpectrum.{u}
    (smash sphereSpectrum.{u} sphereSpectrum.{u})).IsCorepresentable :=
  corepSphereR.isCorepresentable

/-- The associativity isomorphism `α_{S,S,S} : (S ∧ S) ∧ S ≅ S ∧ (S ∧ S)`, through `S ∧ S ≅ S`:
both sides send `x ∧ y ∧ z` to the concatenation `(x, y, z)`.
Catalogue: ht-con-associativity-isomorphism-symmetric-monoidal-structure.
See more: Schwede, Symmetric spectra, §5.2 (associativity isomorphism). -/
def smashAssociatorSphere :
    SmashAssociator sphereSpectrum.{u} sphereSpectrum.{u} sphereSpectrum.{u} where
  iso := smashIsoOf corepSphereL ≪≫ (smashIsoOf corepSphereR).symm
  comm p q r := by
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, y, z⟩ => ?_)
    refine iso_app_inj (smashIsoOf corepSphereR) ?_
    have hR := elem (congrArg (fun f => Hom.app f (p + q + r))
      (smashIsoOf corepSphereR).inv_hom_id)
    refine (hR j _).trans ?_
    refine (elem (smashIsoOf_hom corepSphereL (p + q) r (p + q + r) rfl) j _).trans ?_
    refine Eq.trans ?_ (elem (smashIsoOf_hom corepSphereR p (q + r) (p + q + r)
      (Nat.add_assoc p q r).symm) j _).symm
    change (Hom.app smashSphereIso.inv _).app j ((sphereLevelμ (p + q) r (p + q + r) rfl).app j
        ((Hom.app smashSphereIso.hom (p + q)).app j
          (((smashι sphereSpectrum.{u} sphereSpectrum.{u}).b p q (p + q) rfl).app j (x, y)), z)) =
      (Hom.app smashSphereIso.inv _).app j ((sphereLevelμ p (q + r) (p + q + r) _).app j
        (x, (Hom.app smashSphereIso.hom (q + r)).app j
          (((smashι sphereSpectrum.{u} sphereSpectrum.{u}).b q r (q + r) rfl).app j (y, z))))
    refine congrArg _ ((congrArg (fun w => (sphereLevelμ (p + q) r (p + q + r) rfl).app j (w, z))
      (smashSphereIso_hom p q (p + q) rfl j (x, y))).trans (Eq.trans ?_
        (congrArg (fun w => (sphereLevelμ p (q + r) (p + q + r) (Nat.add_assoc p q r).symm).app j
          (x, w)) (smashSphereIso_hom q r (q + r) rfl j (y, z))).symm))
    exact elem (SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.μ_assoc p q r) j ((x, y), z)

end Sphere

end

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.FunctionSpectrum
