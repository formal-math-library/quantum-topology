import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Tower
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Evaluation

/-!
# The functors of one added strand

A multiplicative linear map `σ` of an algebra `B` to itself that need not preserve `1` gives
restriction to `σ 1 • M` and coinduction, an adjunction between them, and natural transformations
for elements that commute with its values. No root datum enters, so these serve any set of
colours; in a tower they are its functors, by definition.

## Main definitions

* `Canon.TwoKacMoody.Strand.res`, `Canon.TwoKacMoody.Strand.coind`: the functors.
* `Canon.TwoKacMoody.Strand.unit`, `Canon.TwoKacMoody.Strand.counit`,
  `Canon.TwoKacMoody.Strand.endo`, `Canon.TwoKacMoody.Strand.swap`: the transformations.
* `Canon.TwoKacMoody.Action.comap`: an action seen by a family of its colours.
-/

noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

namespace Canon.TwoKacMoody

universe u u' v w z

namespace Strand

variable {k : Type z} [CommRing k] {B : Type v} [Ring B] [Algebra k B] (σ : B →ₙₐ[k] B)

/-- The image of `1` absorbs the images on its right. -/
lemma one_mul_apply (b : B) : σ 1 * σ b = σ b := by rw [← map_mul, one_mul]

/-- The image of `1` absorbs the images on its left. -/
lemma apply_mul_one (b : B) : σ b * σ 1 = σ b := by rw [← map_mul, mul_one]

/-- The image of a scalar. -/
lemma apply_algebraMap (r : k) : σ (algebraMap k B r) = r • σ 1 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul]

section modules

variable (M : ModuleCat.{v} B)

/-- The part of a module that `σ 1` fixes. -/
def fixedPart : AddSubgroup M where
  carrier := {m | σ 1 • m = m}
  zero_mem' := smul_zero _
  add_mem' {m n} hm hn := by simp only [Set.mem_ofPred_eq] at *; rw [smul_add, hm, hn]
  neg_mem' {m} hm := by simp only [Set.mem_ofPred_eq] at *; rw [smul_neg, hm]

instance : SMul B (fixedPart σ M) :=
  ⟨fun b m => ⟨σ b • (m : M),
    show σ 1 • σ b • (m : M) = _ by rw [smul_smul, one_mul_apply]⟩⟩

/-- An element acts on the fixed part through `σ`. -/
@[simp] lemma coe_smul_fixedPart (b : B) (m : fixedPart σ M) :
    ((b • m : fixedPart σ M) : M) = σ b • (m : M) := rfl

instance : Module B (fixedPart σ M) where
  one_smul m := Subtype.ext m.2
  mul_smul a b m := Subtype.ext (by simp [mul_smul])
  smul_zero a := Subtype.ext (by simp)
  smul_add a m n := Subtype.ext (by simp)
  add_smul a b m := Subtype.ext (by simp [add_smul])
  zero_smul m := Subtype.ext (by simp)

/-- The maps `B → M` that are equivariant along `σ`. -/
def equivariantMaps : AddSubgroup (B →ₗ[k] M) where
  carrier := {f | (∀ b, f (σ 1 * b) = f b) ∧ ∀ c b, f (σ c * b) = c • f b}
  zero_mem' := ⟨fun _ => rfl, fun c _ => (smul_zero c).symm⟩
  add_mem' {f g} hf hg :=
    ⟨fun b => by simp [hf.1, hg.1], fun c b => by simp [hf.2, hg.2, smul_add]⟩
  neg_mem' {f} hf := ⟨fun b => by simp [hf.1], fun c b => by simp [hf.2, smul_neg]⟩

instance : SMul B (equivariantMaps σ M) :=
  ⟨fun c f => ⟨f.1 ∘ₗ LinearMap.mulRight k c,
    fun b => by simp [mul_assoc, f.2.1], fun a b => by simp [mul_assoc, f.2.2]⟩⟩

/-- An element acts on equivariant maps by multiplying their argument on the right. -/
@[simp] lemma coe_smul_equivariantMaps (c : B) (f : equivariantMaps σ M) (b : B) :
    ((c • f : equivariantMaps σ M) : B →ₗ[k] M) b = f.1 (b * c) := rfl

instance : Module B (equivariantMaps σ M) where
  one_smul f := Subtype.ext (LinearMap.ext fun b => by simp)
  mul_smul a c f := Subtype.ext (LinearMap.ext fun b => by simp [mul_assoc])
  smul_zero c := Subtype.ext (LinearMap.ext fun b => by simp)
  smul_add c f g := Subtype.ext (LinearMap.ext fun b => by simp)
  add_smul a c f := Subtype.ext (LinearMap.ext fun b => by simp [mul_add])
  zero_smul f := Subtype.ext (LinearMap.ext fun b => by simp)

variable {M} {N : ModuleCat.{v} B}

/-- Restriction on a map. -/
def resMap (f : M ⟶ N) : fixedPart σ M →ₗ[B] fixedPart σ N where
  toFun m := ⟨f.hom m, by
    show σ 1 • f.hom m = f.hom m
    rw [← map_smul, m.2]⟩
  map_add' m n := Subtype.ext (map_add f.hom _ _)
  map_smul' b m := Subtype.ext (map_smul f.hom _ _)

/-- Coinduction on a map. -/
def coindMap (f : M ⟶ N) : equivariantMaps σ M →ₗ[B] equivariantMaps σ N where
  toFun g := ⟨(f.hom.restrictScalars k) ∘ₗ g.1, fun b => congrArg f.hom (g.2.1 b),
    fun c b => (congrArg f.hom (g.2.2 c b)).trans (map_smul f.hom c _)⟩
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ => map_add f.hom _ _)
  map_smul' _ _ := Subtype.ext rfl

end modules

/-- Restriction along `σ`. -/
def res : ModuleCat.{v} B ⥤ ModuleCat.{v} B where
  obj M := ModuleCat.of B (fixedPart σ M)
  map f := ModuleCat.ofHom (resMap σ f)

/-- Coinduction along `σ`. -/
def coind : ModuleCat.{v} B ⥤ ModuleCat.{v} B where
  obj M := ModuleCat.of B (equivariantMaps σ M)
  map f := ModuleCat.ofHom (coindMap σ f)

instance : (res σ).Additive where
  map_add := ModuleCat.hom_ext (LinearMap.ext fun _ => Subtype.ext rfl)

instance : (coind σ).Additive where
  map_add :=
    ModuleCat.hom_ext (LinearMap.ext fun _ => Subtype.ext (LinearMap.ext fun _ => rfl))

instance : (res σ).Linear k where
  map_smul {M N} f r := ModuleCat.hom_ext (LinearMap.ext fun m => Subtype.ext (by
    show algebraMap k B r • f.hom m.1 = σ (algebraMap k B r) • f.hom m.1
    conv_rhs => rw [apply_algebraMap, Algebra.smul_def, mul_smul, ← map_smul, m.2]))

instance : (coind σ).Linear k where
  map_smul {M N} f r := ModuleCat.hom_ext (LinearMap.ext fun g =>
    Subtype.ext (LinearMap.ext fun b => by
      show algebraMap k B r • f.hom (g.1 b) = f.hom (g.1 (b * algebraMap k B r))
      rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, ← map_smul]
      rfl))

variable {σ}

/-- The endomorphism of restriction given by an element in the corner that commutes with `σ`. -/
def endo (x : B) (hx : σ 1 * x = x) (hcomm : ∀ b, x * σ b = σ b * x) : res σ ⟶ res σ where
  app M := ModuleCat.ofHom
    { toFun := fun m => ⟨x • (m.1 : M),
        show σ 1 • x • (m.1 : M) = _ by rw [smul_smul, hx]⟩
      map_add' := fun m n => Subtype.ext (smul_add x _ _)
      map_smul' := fun b m => Subtype.ext (by
        show x • σ b • (m.1 : M) = σ b • x • (m.1 : M)
        rw [smul_smul, smul_smul, hcomm]) }
  naturality M N f := ModuleCat.hom_ext (LinearMap.ext fun m =>
    Subtype.ext (map_smul f.hom _ _).symm)

/-- The transformation between two composite restrictions given by an intertwining element. -/
def swap {τ : B →ₙₐ[k] B} (x : B) (hx : σ (τ 1) * x = x)
    (hcomm : ∀ b, x * τ (σ b) = σ (τ b) * x) : res τ ⋙ res σ ⟶ res σ ⋙ res τ where
  app M := ModuleCat.ofHom (X := fixedPart σ ((res τ).obj M))
    (Y := fixedPart τ ((res σ).obj M))
    { toFun := fun m => ⟨⟨x • (m.1.1 : M),
          show σ 1 • x • (m.1.1 : M) = _ by
            rw [smul_smul]
            exact congrArg (· • (m.1.1 : M)) ((congrArg (σ 1 * ·) hx).symm.trans
              ((mul_assoc _ _ _).symm.trans ((congrArg (· * x) (one_mul_apply σ _)).trans hx)))⟩,
        Subtype.ext (show σ (τ 1) • x • (m.1.1 : M) = _ from
          (smul_smul _ _ _).trans (congrArg (· • (m.1.1 : M)) hx))⟩
      map_add' := fun m n => Subtype.ext (Subtype.ext (smul_add x _ _))
      map_smul' := fun b m => Subtype.ext (Subtype.ext (by
        show x • τ (σ b) • (m.1.1 : M) = σ (τ b) • x • (m.1.1 : M)
        rw [smul_smul, smul_smul, hcomm])) }
  naturality M N f := ModuleCat.hom_ext (LinearMap.ext fun m =>
    Subtype.ext (Subtype.ext (map_smul f.hom _ _).symm))

variable (σ)

/-- The unit `m ↦ (b ↦ σ 1 * b • m)`. -/
def unit : 𝟭 (ModuleCat.{v} B) ⟶ res σ ⋙ coind σ where
  app M := ModuleCat.ofHom (Y := equivariantMaps σ ((res σ).obj M))
    { toFun := fun m => ⟨
        { toFun := fun b => ⟨(σ 1 * b) • m,
            show σ 1 • (σ 1 * b) • m = _ by rw [smul_smul, ← mul_assoc, one_mul_apply]⟩
          map_add' := fun a b => Subtype.ext (by
            show (σ 1 * (a + b)) • m = (σ 1 * a) • m + (σ 1 * b) • m
            rw [mul_add, add_smul])
          map_smul' := fun r b => Subtype.ext (by
            show (σ 1 * r • b) • m = σ (algebraMap k B r) • (σ 1 * b) • m
            rw [apply_algebraMap, smul_smul, mul_smul_comm, smul_mul_assoc, ← mul_assoc,
              one_mul_apply]) },
        fun b => Subtype.ext (by
          show (σ 1 * (σ 1 * b)) • m = (σ 1 * b) • m
          rw [← mul_assoc, one_mul_apply]),
        fun c b => Subtype.ext (by
          show (σ 1 * (σ c * b)) • m = σ c • (σ 1 * b) • m
          rw [smul_smul, ← mul_assoc, ← mul_assoc, one_mul_apply, apply_mul_one])⟩
      map_add' := fun m n => Subtype.ext (LinearMap.ext fun b => Subtype.ext (smul_add _ _ _))
      map_smul' := fun c m => Subtype.ext (LinearMap.ext fun b => Subtype.ext (by
        show (σ 1 * b) • c • m = (σ 1 * (b * c)) • m
        rw [smul_smul, mul_assoc])) }
  naturality M N f := ModuleCat.hom_ext (LinearMap.ext fun m =>
    Subtype.ext (LinearMap.ext fun b => Subtype.ext (map_smul f.hom _ _).symm))

/-- The counit `f ↦ f (σ 1)`. -/
def counit : coind σ ⋙ res σ ⟶ 𝟭 (ModuleCat.{v} B) where
  app M := ModuleCat.ofHom (X := fixedPart σ ((coind σ).obj M))
    { toFun := fun f => f.1.1 (σ 1)
      map_add' := fun f g => rfl
      map_smul' := fun c f => by
        show f.1.1 (σ 1 * σ c) = c • f.1.1 (σ 1)
        rw [one_mul_apply, ← f.1.2.2, apply_mul_one] }
  naturality M N f := ModuleCat.hom_ext (LinearMap.ext fun g => rfl)

end Strand

namespace Action

variable {k : Type z} [CommRing k] {C : Type v} [Category.{w} C] [Preadditive C] [Linear k C]
  {I : Type u} {J : Type u'}

/-- An action seen by a family of its colours. -/
def comap (A : Action k C I) (f : J → I) : Action k C J where
  G := fun s => match s with
    | .pos i => A.G (.pos (f i))
    | .neg i => A.G (.neg (f i))
  additive s := by cases s <;> exact A.additive _
  linear s := by cases s <;> exact A.linear _
  dot i := A.dot (f i)
  cross i j := A.cross (f i) (f j)
  unit i := A.unit (f i)
  counit i := A.counit (f i)

variable (A : Action k C I) (f : J → I)

/-- Powers of a dot seen by a family. -/
lemma comap_dotPow (i : J) (m : ℕ) : (A.comap f).dotPow i m = A.dotPow (f i) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [dotPow_succ, dotPow_succ, ih]; rfl

/-- A polynomial in two dots seen by a family. -/
lemma comap_evalTwo (p : MvPolynomial (Fin 2) k) (i j : J) (M : C) :
    (A.comap f).evalTwo p i j M = A.evalTwo p (f i) (f j) M := by
  simp only [evalTwo, comap_dotPow]
  rfl

/-- A divided difference in three dots seen by a family. -/
lemma comap_evalDiff (p : MvPolynomial (Fin 2) k) (i j : J) (M : C) :
    (A.comap f).evalDiff p i j M = A.evalDiff p (f i) (f j) M := by
  simp only [evalDiff, comap_dotPow]
  rfl

/-- A dotted counit seen by a family. -/
lemma comap_dottedCounit (i : J) (m : ℕ) (M : C) :
    (A.comap f).dottedCounit i m M = A.dottedCounit (f i) m M := by
  simp only [dottedCounit, comap_dotPow]
  rfl

/-- A dotted unit seen by a family. -/
lemma comap_dottedUnit (i : J) (m : ℕ) (M : C) :
    (A.comap f).dottedUnit i m M = A.dottedUnit (f i) m M := by
  simp only [dottedUnit, comap_dotPow]
  rfl

/-- An inverse of a comparison seen by a family is one of the action. -/
lemma exists_isInverse_of_comap {i : J} {M : C} {n : ℤ}
    (h : ∃ e : (A.comap f).Entries i M, IsInverse n e) :
    ∃ e : A.Entries (f i) M, IsInverse n e := by
  obtain ⟨e, he⟩ := h
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := he
  simp only [comap_dottedCounit, comap_dottedUnit] at h₁ h₂ h₃ h₅ h₆ h₈
  exact ⟨⟨e.crossInv, e.cupInv, e.capInv⟩, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩⟩

variable {A f} {X : Type*} [AddCommGroup X] {Ca : GeneralizedCartanMatrix J}
  {R : GeneralizedRootDatum Ca X} {Q : J → J → MvPolynomial (Fin 2) k} {HasWeight : C → X → Prop}
  (hA : (A.comap f).IsRepresentation R Q HasWeight) {M : C} {x : X} (hM : HasWeight M x)
include hA hM

open SignedIndex

/-- The first zigzag of a colour of a family. -/
lemma zigzag_pos_of_comap (u : J) :
    (A.G (pos (f u))).map (A.unitApp (f u) M) ≫
      A.counitApp (f u) ((A.G (pos (f u))).obj M) = 𝟙 _ :=
  hA.zigzag_pos u hM

/-- The second zigzag of a colour of a family. -/
lemma zigzag_neg_of_comap (u : J) :
    A.unitApp (f u) ((A.G (neg (f u))).obj M) ≫
      (A.G (neg (f u))).map (A.counitApp (f u) M) = 𝟙 _ :=
  hA.zigzag_neg u hM

/-- The first nil-Hecke relation of a colour of a family. -/
lemma nilHecke_left_of_comap (u : J) :
    (A.dot (f u)).app ((A.G (pos (f u))).obj M) ≫ A.crossApp (f u) (f u) M -
      A.crossApp (f u) (f u) M ≫ (A.G (pos (f u))).map ((A.dot (f u)).app M) = 𝟙 _ :=
  hA.nilHecke_left u hM

/-- The second nil-Hecke relation of a colour of a family. -/
lemma nilHecke_right_of_comap (u : J) :
    A.crossApp (f u) (f u) M ≫ (A.dot (f u)).app ((A.G (pos (f u))).obj M) -
      (A.G (pos (f u))).map ((A.dot (f u)).app M) ≫ A.crossApp (f u) (f u) M = 𝟙 _ :=
  hA.nilHecke_right u hM

/-- A dot on the left slides through a crossing of two colours of a family. -/
lemma dotSlide_left_of_comap {u v : J} (h : u ≠ v) :
    (A.dot (f u)).app ((A.G (pos (f v))).obj M) ≫ A.crossApp (f u) (f v) M =
      A.crossApp (f u) (f v) M ≫ (A.G (pos (f v))).map ((A.dot (f u)).app M) :=
  hA.dotSlide_left u v h hM

/-- A dot on the right slides through a crossing of two colours of a family. -/
lemma dotSlide_right_of_comap {u v : J} (h : u ≠ v) :
    (A.G (pos (f u))).map ((A.dot (f v)).app M) ≫ A.crossApp (f u) (f v) M =
      A.crossApp (f u) (f v) M ≫ (A.dot (f v)).app ((A.G (pos (f u))).obj M) :=
  hA.dotSlide_right u v h hM

/-- Two crossings of colours of a family. -/
lemma cross_square_of_comap (u v : J) :
    A.crossApp (f u) (f v) M ≫ A.crossApp (f v) (f u) M =
      A.evalTwo (Q u v) (f u) (f v) M :=
  (hA.cross_square u v hM).trans (comap_evalTwo A f _ u v M)

/-- The braid relation of colours of a family. -/
lemma braid_of_comap (u v t : J) (h : u = t → u = v) :
    A.crossApp (f u) (f v) ((A.G (pos (f t))).obj M) ≫
        (A.G (pos (f v))).map (A.crossApp (f u) (f t) M) ≫
          A.crossApp (f v) (f t) ((A.G (pos (f u))).obj M) =
      (A.G (pos (f u))).map (A.crossApp (f v) (f t) M) ≫
        A.crossApp (f u) (f t) ((A.G (pos (f v))).obj M) ≫
          (A.G (pos (f t))).map (A.crossApp (f u) (f v) M) :=
  hA.braid u v t h hM

/-- The braid relation with a difference quotient of colours of a family. -/
lemma braid_difference_of_comap {u v : J} (h : u ≠ v) :
    A.crossApp (f u) (f v) ((A.G (pos (f u))).obj M) ≫
        (A.G (pos (f v))).map (A.crossApp (f u) (f u) M) ≫
          A.crossApp (f v) (f u) ((A.G (pos (f u))).obj M) -
      (A.G (pos (f u))).map (A.crossApp (f v) (f u) M) ≫
        A.crossApp (f u) (f u) ((A.G (pos (f v))).obj M) ≫
          (A.G (pos (f u))).map (A.crossApp (f u) (f v) M) =
      A.evalDiff (Q u v) (f u) (f v) M :=
  (hA.braid_difference u v h hM).trans (comap_evalDiff A f _ u v M)

/-- The comparison of two colours of a family is invertible. -/
lemma isIso_sigma_of_comap {u v : J} (h : u ≠ v) : IsIso (A.sigma (f u) (f v) M) :=
  hA.isIso_sigma u v h hM

end Action

end Canon.TwoKacMoody

end
