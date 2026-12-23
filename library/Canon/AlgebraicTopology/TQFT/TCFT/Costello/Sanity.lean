import Canon.AlgebraicTopology.TQFT.TCFT.Costello
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.LinearAlgebra.Dimension.Constructions
import Canon.Models.OddLinePowers

universe w w' v₁ v₁' v₂ v₃ v₅ v₆ v₇ u₁ u₁' u₂ u₃ u₄ u₅ u₆ u₇ v₄

namespace CategoryTheory.TCFTCostelloSanity

open ChainDGCategory DGSymmetricMonoidalCategory DGSymmetricMonoidalFunctor
open scoped TensorProduct

/-- Multiplication of `a + b ε`. -/
def dmul (x y : ℚ × ℚ) : ℚ × ℚ := (x.1 * y.1, x.1 * y.2 + x.2 * y.1)

/-- The degree-`n` part of `ℚ[ε]/ε²`: `ℚ` in degree `0`, `ℚ ε` in degree `1`. -/
def deg (n : ℤ) : Submodule ℚ (ℚ × ℚ) where
  carrier := {x | (n ≠ 0 → x.1 = 0) ∧ (n ≠ 1 → x.2 = 0)}
  add_mem' := by
    rintro a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩
    exact ⟨fun h => by simp [ha0 h, hb0 h], fun h => by simp [ha1 h, hb1 h]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' := by
    rintro r a ⟨h0, h1⟩
    exact ⟨fun h => by simp [h0 h], fun h => by simp [h1 h]⟩

theorem mem_deg {n : ℤ} {x : ℚ × ℚ} : x ∈ deg n ↔ (n ≠ 0 → x.1 = 0) ∧ (n ≠ 1 → x.2 = 0) :=
  Iff.rfl

theorem deg_cases {n : ℤ} {x : ℚ × ℚ} (h : x ∈ deg n) :
    (n = 0 ∧ x.2 = 0) ∨ (n = 1 ∧ x.1 = 0) ∨ x = 0 := by
  obtain ⟨h0, h1⟩ := mem_deg.1 h
  by_cases hn0 : n = 0
  · exact Or.inl ⟨hn0, h1 (by omega)⟩
  · by_cases hn1 : n = 1
    · exact Or.inr (Or.inl ⟨hn1, h0 hn0⟩)
    · exact Or.inr (Or.inr (Prod.ext (h0 hn0) (h1 hn1)))

/-- Projection to degree `0`. -/
def proj0 : ℚ × ℚ →ₗ[ℚ] deg 0 :=
  LinearMap.codRestrict (deg 0) (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ)
    (fun _ => ⟨fun h => absurd rfl h, fun _ => rfl⟩)

/-- Projection to degree `1`. -/
def proj1 : ℚ × ℚ →ₗ[ℚ] deg 1 :=
  LinearMap.codRestrict (deg 1) (LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ)
    (fun _ => ⟨fun _ => rfl, fun h => absurd rfl h⟩)

/-- `a + b ε ↦ (a, b ε)`. -/
def decomposeHom : ℚ × ℚ →+ DirectSum ℤ (fun n => ↥(deg n)) :=
  (DirectSum.of (fun n => ↥(deg n)) 0).comp proj0.toAddMonoidHom +
    (DirectSum.of (fun n => ↥(deg n)) 1).comp proj1.toAddMonoidHom

/-- The grading of `ℚ[ε]/ε²` is a decomposition. -/
@[instance_reducible]
def decomp : DirectSum.Decomposition deg :=
  DirectSum.Decomposition.ofAddHom _ decomposeHom
    (AddMonoidHom.ext fun x => by
      simp [decomposeHom]
      show ((x.1, 0) : ℚ × ℚ) + (0, x.2) = x
      simp)
    (DirectSum.addHom_ext fun i y => by
      obtain ⟨y, hy⟩ := y
      rcases deg_cases hy with ⟨rfl, h2⟩ | ⟨rfl, h1⟩ | rfl
      · have a : proj0 y = ⟨y, hy⟩ := Subtype.ext (Prod.ext rfl h2.symm)
        have b : proj1 y = 0 := Subtype.ext (Prod.ext rfl h2)
        simp [decomposeHom, a, b]
      · have a : proj0 y = 0 := Subtype.ext (Prod.ext h1 rfl)
        have b : proj1 y = ⟨y, hy⟩ := Subtype.ext (Prod.ext h1.symm rfl)
        simp [decomposeHom, a, b]
      · simp
        exact (map_zero (DirectSum.of (fun i => ↥(deg i)) i)).symm)

/-- The differential `a + b ε ↦ c b`. -/
def dd (c : ℚ) : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ where
  toFun x := (c * x.2, 0)
  map_add' a b := Prod.ext (by simp [mul_add]) (by simp)
  map_smul' r a := Prod.ext (by simp; ring) (by simp)

@[simp] theorem dd_apply (c : ℚ) (x : ℚ × ℚ) : dd c x = (c * x.2, 0) := rfl

theorem dmul_one_left (x : ℚ × ℚ) : dmul (1, 0) x = x :=
  Prod.ext (by simp [dmul]) (by simp [dmul])

theorem dmul_one_right (x : ℚ × ℚ) : dmul x (1, 0) = x :=
  Prod.ext (by simp [dmul]) (by simp [dmul])

theorem dmul_assoc (x y z : ℚ × ℚ) : dmul (dmul x y) z = dmul x (dmul y z) :=
  Prod.ext (by simp only [dmul]; ring) (by simp only [dmul]; ring)

theorem dmul_add_left (x x' y : ℚ × ℚ) : dmul (x + x') y = dmul x y + dmul x' y :=
  Prod.ext (by simp only [dmul, Prod.fst_add, Prod.snd_add]; ring)
    (by simp only [dmul, Prod.fst_add, Prod.snd_add]; ring)

theorem dmul_add_right (x y y' : ℚ × ℚ) : dmul x (y + y') = dmul x y + dmul x y' :=
  Prod.ext (by simp only [dmul, Prod.fst_add, Prod.snd_add]; ring)
    (by simp only [dmul, Prod.fst_add, Prod.snd_add]; ring)

theorem dmul_smul_left (r : ℚ) (x y : ℚ × ℚ) : dmul (r • x) y = r • dmul x y :=
  Prod.ext (by simp only [dmul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (by simp only [dmul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

theorem dmul_smul_right (r : ℚ) (x y : ℚ × ℚ) : dmul x (r • y) = r • dmul x y :=
  Prod.ext (by simp only [dmul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (by simp only [dmul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

theorem dd_dd (c : ℚ) (x : ℚ × ℚ) : dd c (dd c x) = 0 := Prod.ext (by simp) (by simp)

theorem dd_mem (c : ℚ) {n : ℤ} {x : ℚ × ℚ} (hx : x ∈ deg n) : dd c x ∈ deg (n - 1) :=
  mem_deg.2 ⟨fun h => by simp [(mem_deg.1 hx).2 (by omega)], fun _ => rfl⟩

theorem dmul_mem {p q : ℤ} {x y : ℚ × ℚ} (hx : x ∈ deg p) (hy : y ∈ deg q) :
    dmul x y ∈ deg (p + q) := by
  obtain ⟨hx1, hx2⟩ := mem_deg.1 hx
  obtain ⟨hy1, hy2⟩ := mem_deg.1 hy
  refine mem_deg.2 ⟨fun h => ?_, fun h => ?_⟩ <;> simp only [dmul]
  · by_cases hp : p = 0
    · rw [hy1 (by omega), mul_zero]
    · rw [hx1 hp, zero_mul]
  · by_cases hp : p = 0
    · rw [hx2 (by omega), hy2 (by omega)]; ring
    · rw [hx1 hp]
      by_cases hp1 : p = 1
      · rw [hy1 (by omega)]; ring
      · rw [hx2 hp1]; ring

theorem leibniz_right (c : ℚ) {q : ℤ} (x : ℚ × ℚ) {y : ℚ × ℚ} (hy : y ∈ deg q) :
    dd c (dmul x y) = dmul x (dd c y) + q.negOnePow • dmul (dd c x) y := by
  rcases deg_cases hy with ⟨rfl, h2⟩ | ⟨rfl, h1⟩ | rfl <;>
    refine Prod.ext ?_ ?_ <;> simp [dmul, *] <;> ring

theorem leibniz_left (c : ℚ) {p : ℤ} {x : ℚ × ℚ} (y : ℚ × ℚ) (hx : x ∈ deg p) :
    dd c (dmul x y) = dmul (dd c x) y + p.negOnePow • dmul x (dd c y) := by
  rcases deg_cases hx with ⟨rfl, h2⟩ | ⟨rfl, h1⟩ | rfl <;>
    refine Prod.ext ?_ ?_ <;> simp [dmul, *] <;> ring

theorem interchange {p q : ℤ} {x : ℚ × ℚ} (x' y : ℚ × ℚ) {y' : ℚ × ℚ} (hx : x ∈ deg p)
    (hy' : y' ∈ deg q) :
    dmul (dmul x y) (dmul x' y') = (p * q).negOnePow • dmul (dmul x x') (dmul y y') := by
  rcases deg_cases hx with ⟨rfl, hx2⟩ | ⟨rfl, hx1⟩ | rfl <;>
  rcases deg_cases hy' with ⟨rfl, hy2⟩ | ⟨rfl, hy1⟩ | rfl <;>
    refine Prod.ext ?_ ?_ <;> simp [dmul, *] <;> ring

theorem comm_sign {p q : ℤ} {x y : ℚ × ℚ} (hx : x ∈ deg p) (hy : y ∈ deg q) :
    dmul (dmul x y) (1, 0) = (p * q).negOnePow • dmul (1, 0) (dmul y x) := by
  rcases deg_cases hx with ⟨rfl, hx2⟩ | ⟨rfl, hx1⟩ | rfl <;>
  rcases deg_cases hy with ⟨rfl, hy2⟩ | ⟨rfl, hy1⟩ | rfl <;>
    refine Prod.ext ?_ ?_ <;> simp [dmul, *] <;> ring

/-- One object; endomorphisms `ℚ[ε]/ε²`. -/
inductive DualObj (c : ℚ) : Type
  | star

namespace DualObj

variable (c : ℚ)

instance : Category (DualObj c) where
  Hom _ _ := ℚ × ℚ
  id _ := (1, 0)
  comp f g := dmul f g
  id_comp f := dmul_one_left f
  comp_id f := dmul_one_right f
  assoc f g h := dmul_assoc f g h

@[simp] theorem comp_def {X Y Z : DualObj c} (f : X ⟶ Y) (g : Y ⟶ Z) : f ≫ g = dmul f g := rfl

@[simp] theorem id_def (X : DualObj c) : 𝟙 X = ((1 : ℚ), (0 : ℚ)) := rfl

instance : Preadditive (DualObj c) where
  homGroup _ _ := inferInstanceAs (AddCommGroup (ℚ × ℚ))
  add_comp _ _ _ f f' g := dmul_add_left f f' g
  comp_add _ _ _ f g g' := dmul_add_right f g g'

instance : Linear ℚ (DualObj c) where
  homModule _ _ := inferInstanceAs (Module ℚ (ℚ × ℚ))
  smul_comp _ _ _ r f g := dmul_smul_left r f g
  comp_smul _ _ _ f r g := dmul_smul_right r f g

instance : ChainDGCategory ℚ (DualObj c) where
  homDeg _ _ := deg
  decomposition _ _ := decomp
  d _ _ := dd c
  d_mem hx := dd_mem c hx
  d_d x := dd_dd c x
  id_mem _ := mem_deg.2 ⟨fun h => absurd rfl h, fun _ => rfl⟩
  comp_mem hf hg := dmul_mem hf hg
  d_comp f _ hg := leibniz_right c f hg

@[simp] theorem d_eq (X Y : DualObj c) (x : X ⟶ Y) : d X Y x = (c * x.2, 0) := rfl

instance : DGSymmetricMonoidalCategory ℚ (DualObj c) where
  tensorObj _ _ := .star
  tensorHom := Linear.comp (S := ℚ) (DualObj.star : DualObj c) .star .star
  tensorHom_mem hf hg := dmul_mem hf hg
  d_tensorHom g hf := leibniz_left c g hf
  tensorHom_id _ _ := Prod.ext (by simp [dmul]) (by simp [dmul])
  tensorHom_comp f' g := fun hf hg' => interchange f' g hf hg'
  associator _ _ _ := Iso.refl _
  associator_mem _ _ _ := (closedDegZero (DualObj c)).id_mem _
  associator_naturality f g h := Prod.ext (by simp [dmul]; ring) (by simp [dmul]; ring)
  braiding _ _ := Iso.refl _
  braiding_mem _ _ := (closedDegZero (DualObj c)).id_mem _
  braiding_naturality hf hg := comm_sign hf hg
  pentagon _ _ _ _ := Prod.ext (by simp [dmul]) (by simp [dmul])
  hexagon _ _ _ := Prod.ext (by simp [dmul]) (by simp [dmul])
  symmetry _ _ := Prod.ext (by simp [dmul]) (by simp [dmul])

/-- `ε`, closed iff `c = 0`, of degree `1`. -/
def eps : (DualObj.star : DualObj c) ⟶ .star := ((0 : ℚ), (1 : ℚ))

/-- The object of `Z₀`. -/
abbrev S : ZeroCycleCategory (DualObj c) := ⟨.star⟩

/-- The zero map of `Z₀`. -/
def zeroZ : S c ⟶ S c := ⟨0, ⟨Submodule.zero_mem _, map_zero _⟩⟩

/-- The object of the closed-morphism category. -/
abbrev T : WideSubcategory (closed (DualObj c)) := ⟨.star⟩

/-- The zero map of the closed-morphism category. -/
def zeroC : T c ⟶ T c := ⟨0, map_zero _⟩

end DualObj

open DualObj

/-- Every closed degree-`0` map of the acyclic `ℚ[ε]/ε²` (`d ε = 1`) is a quasi-isomorphism. -/
theorem quasiIso_acyclic {X Y : ZeroCycleCategory (DualObj 1)} (f : X ⟶ Y) :
    quasiIso (DualObj 1) f := by
  obtain ⟨⟨⟩⟩ := X
  obtain ⟨⟨⟩⟩ := Y
  have h2 : (f.hom : ℚ × ℚ).2 = 0 := (mem_deg.1 f.property.1).2 (by decide)
  have e : (Quotient.functor (zeroBoundaryRel (DualObj 1))).map f =
      (Quotient.functor (zeroBoundaryRel (DualObj 1))).map (𝟙 _) :=
    Quotient.sound _ ⟨((0 : ℚ), (f.hom : ℚ × ℚ).1 - 1),
      mem_deg.2 ⟨fun _ ↦ rfl, fun h ↦ absurd rfl h⟩,
      Prod.ext (by simp; rfl)
        (by show (0 : ℚ) = (f.hom : ℚ × ℚ).2 - (0 : ℚ); rw [h2, sub_zero])⟩
  show IsIso ((Quotient.functor _).map f)
  rw [e, Functor.map_id]
  infer_instance

/-- The identity of `ℚ[ε]/ε²` with `μ = a · 𝟙`. -/
def scaleDGSM (c a : ℚ) : DGSymmetricMonoidalFunctor ℚ (DualObj c) (DualObj c) where
  toFunctor := 𝟭 _
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_mem h := h
  map_d _ := rfl
  μ _ _ := ((a : ℚ), (0 : ℚ))
  μ_mem _ _ := ⟨mem_deg.2 ⟨fun h ↦ absurd rfl h, fun _ ↦ rfl⟩, Prod.ext (by simp) rfl⟩
  μ_natural f g := by
    change dmul (dmul f g) (a, 0) = dmul (a, 0) (dmul f g)
    exact Prod.ext (by simp [dmul]; ring) (by simp [dmul]; ring)
  associativity _ _ _ := by
    change dmul (dmul (a, 0) (1, 0)) (dmul (a, 0) (1, 0)) =
      dmul (1, 0) (dmul (dmul (1, 0) (a, 0)) (a, 0))
    exact Prod.ext (by simp [dmul]) (by simp [dmul])
  symmetry _ _ := by
    change dmul (1, 0) (a, 0) = dmul (a, 0) (1, 0)
    exact Prod.ext (by simp [dmul]) (by simp [dmul])

/-- The zero morphism `F → F` of `A`-modules. -/
def zeroHom {R : Type w} [CommRing R] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear R A]
    [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {B : Type u₂} [Category.{v₂} B]
    [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]
    (F : DGSymmetricMonoidalFunctor R A B) : DGSymmetricMonoidalNatTrans F F where
  app _ := 0
  app_mem _ := ⟨Submodule.zero_mem _, map_zero _⟩
  naturality _ := by simp
  app_μ _ _ := by simp

/-- The empty boundary. -/
def emptyB (Λ : Type) : OpenClosedBoundary Λ := ⟨0, 0, Fin.elim0, Fin.elim0⟩

theorem union_emptyB (Λ : Type) : (emptyB Λ).union (emptyB Λ) = emptyB Λ := by
  show (⟨0, 0, Fin.append (m := 0) (n := 0) Fin.elim0 Fin.elim0,
    Fin.append (m := 0) (n := 0) Fin.elim0 Fin.elim0⟩ : OpenClosedBoundary Λ) = ⟨0, 0, _, _⟩
  congr 1 <;> funext i <;> exact i.elim0

/-- The scalar `a · 𝟙` of `ℚ[ε]/ε²`. -/
def sc (c a : ℚ) : (DualObj.star : DualObj c) ⟶ .star := ((a : ℚ), (0 : ℚ))

/-- `a · 𝟙` is invertible in `ℚ[ε]/ε²` iff `a ≠ 0`. -/
theorem isIso_scalar_iff (c a : ℚ) : IsIso (sc c a) ↔ a ≠ 0 := by
  constructor
  · intro h ha
    have e : (dmul (sc c a) (inv (sc c a))).1 = (1 : ℚ) :=
      congrArg _root_.Prod.fst (IsIso.hom_inv_id (sc c a))
    simp [dmul, sc, ha] at e
  · intro ha
    exact ⟨⟨sc c a⁻¹, Prod.ext (by simp [dmul, sc, ha]) (by simp [dmul, sc]),
      Prod.ext (by simp [dmul, sc, ha]) (by simp [dmul, sc])⟩⟩

/-- The dgsm functor `ℚ[ε]/ε² (d = 0) → ℚ[ε]/ε² (d ε = 1)`, `a + b ε ↦ a`, `μ = 𝟙`. -/
def projDGSM : DGSymmetricMonoidalFunctor ℚ (DualObj 0) (DualObj 1) where
  obj _ := .star
  map f := ((f : ℚ × ℚ).1, (0 : ℚ))
  map_id _ := rfl
  map_comp f g := Prod.ext (by simp [dmul]) (by simp [dmul])
  map_add _ _ := Prod.ext rfl (show (0 : ℚ) = 0 + 0 by simp)
  map_smul r _ := Prod.ext rfl (show (0 : ℚ) = r • (0 : ℚ) by simp)
  map_mem h := mem_deg.2 ⟨fun hn => (mem_deg.1 h).1 hn, fun _ => rfl⟩
  map_d f := Prod.ext (by simp) rfl
  μ _ _ := ((1 : ℚ), (0 : ℚ))
  μ_mem _ _ := ⟨mem_deg.2 ⟨fun h ↦ absurd rfl h, fun _ ↦ rfl⟩, Prod.ext (by simp) rfl⟩
  μ_natural f g := by
    change dmul (dmul ((f : ℚ × ℚ).1, 0) ((g : ℚ × ℚ).1, 0)) (1, 0) =
      dmul (1, 0) ((dmul (f : ℚ × ℚ) (g : ℚ × ℚ)).1, 0)
    exact Prod.ext (by simp [dmul]) (by simp [dmul])
  associativity _ _ _ := by
    change dmul (dmul (1, 0) (1, 0)) (dmul (1, 0) (((1 : ℚ), (0 : ℚ)).1, 0)) =
      dmul (1, 0) (dmul (dmul (1, 0) (1, 0)) (1, 0))
    exact Prod.ext (by simp [dmul]) (by simp [dmul])
  symmetry _ _ := by
    change dmul (1, 0) (1, 0) = dmul (1, 0) (((1 : ℚ), (0 : ℚ)).1, 0)
    exact Prod.ext (by simp [dmul]) (by simp [dmul])

/-- Degenerate case: the identity of `ℚ[ε]/ε²` with `d = 0` (a formal category, its own homology)
is a homological TCFT.
Catalogue: qt-def-homological-tcft. -/
theorem nonempty_homologicalTCFT_d_zero : Nonempty (HomologicalTCFT ℚ (DualObj 0) (DualObj 0)) :=
  ⟨⟨scaleDGSM 0 1, fun _ _ => (isIso_scalar_iff 0 1).2 one_ne_zero,
    fun _ _ _ => Prod.ext (by simp) rfl, fun _ _ _ => Prod.ext (by simp) rfl⟩⟩

/-- The identity of `ℚ[ε]/ε²` with `d = 0` and `μ = 𝟙` as a homological TCFT on the formal
one-object dgsm category (its own homology; `Hom` of rank `2`); the identity functor is split. The
parameter `0` is `c = d ε`, forced by
`source_d_eq_zero` (`isEmpty_homologicalTCFT_acyclic_source` refutes `c = 1`); the term is the one
inside `nonempty_homologicalTCFT_d_zero`.
Catalogue: qt-def-homological-tcft. -/
def homologicalTCFTDualZero : HomologicalTCFT ℚ (DualObj 0) (DualObj 0) :=
  ⟨scaleDGSM 0 1, fun _ _ => (isIso_scalar_iff 0 1).2 one_ne_zero,
    fun _ _ _ => Prod.ext (by simp) rfl, fun _ _ _ => Prod.ext (by simp) rfl⟩

/-- `homologicalTCFTDualZero` is the identity dgsm functor with `μ = 1 · 𝟙`, not the zero
functor: it fixes `ε ≠ 0`, and its structure map is invertible (`isIso_scalar_iff 0 1`). -/
theorem homologicalTCFTDualZero_spec :
    homologicalTCFTDualZero.toDGSymmetricMonoidalFunctor = scaleDGSM 0 1 ∧
      homologicalTCFTDualZero.map (eps 0) = eps 0 ∧ eps 0 ≠ 0 ∧
        IsIso (homologicalTCFTDualZero.μ .star .star) :=
  ⟨rfl, rfl, fun h => by
    have := congrArg _root_.Prod.snd h
    simp [eps] at this, (isIso_scalar_iff 0 1).2 one_ne_zero⟩

/-- `Hom(∗, ∗) = ℚ[ε]/ε²` is two-dimensional: the model is of rank `2`, not the ground field. -/
theorem finrank_hom_dualObj (c : ℚ) :
    Module.finrank ℚ ((DualObj.star : DualObj c) ⟶ .star) = 2 := by
  show Module.finrank ℚ (ℚ × ℚ) = 2
  simp

/-- Non-instance: the split functor `a + b ε ↦ a` into `ℚ[ε]/ε²` with `d ε = 1` is not a
homological TCFT, and there is none: its state spaces are not graded spaces (`d ε ≠ 0`).
Catalogue: qt-def-homological-tcft. -/
theorem isSplit_projDGSM_and_isEmpty_homologicalTCFT :
    (∀ X Y, IsIso (projDGSM.μ X Y)) ∧ IsEmpty (HomologicalTCFT ℚ (DualObj 0) (DualObj 1)) := by
  refine ⟨fun _ _ => (isIso_scalar_iff 1 1).2 one_ne_zero, ⟨fun Φ => ?_⟩⟩
  have key : ∀ Y : DualObj 1, (∀ f : Y ⟶ Y, d Y Y f = 0) → False := by
    rintro ⟨⟩ h
    have := congrArg _root_.Prod.fst (h (eps 1))
    simp [eps] at this
  exact key _ (Φ.target_d_eq_zero .star .star)

/-- Non-instance: no homological TCFT has source `ℚ[ε]/ε²` with `d ε = 1` (not a homology
category: `d ≠ 0`), whatever the target.
Catalogue: qt-def-homological-tcft. -/
theorem isEmpty_homologicalTCFT_acyclic_source {B : Type u₂} [Category.{v₂} B] [Preadditive B]
    [Linear ℚ B] [ChainDGCategory ℚ B] [DGSymmetricMonoidalCategory ℚ B] :
    IsEmpty (HomologicalTCFT ℚ (DualObj 1) B) := by
  refine ⟨fun Φ => ?_⟩
  have := congrArg _root_.Prod.fst (Φ.source_d_eq_zero .star .star (eps 1))
  simp [eps] at this

section Generic

variable {R : Type w} [CommRing R] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {B : Type u₂} [Category.{v₂} B]
  [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]

theorem natTrans_ext {F G : DGSymmetricMonoidalFunctor R A B}
    (θ η : DGSymmetricMonoidalNatTrans F G) (h : θ.app = η.app) : θ = η := by
  cases θ; cases η; subst h; rfl

/-- `Ψ ≅ id^*Ψ`, naturally: pulling back along the identity does nothing. -/
def idPullbackIso : 𝟭 (DGSymmetricMonoidalFunctor R A B) ≅
    (DGSymmetricMonoidalFunctor.id R A).pullback B :=
  NatIso.ofComponents (fun Ψ =>
    { hom := (⟨fun X => 𝟙 (Ψ.obj X), fun _ => (closedDegZero B).id_mem _,
        fun g => by show Ψ.map g ≫ 𝟙 _ = 𝟙 _ ≫ Ψ.map g; simp,
        fun X Y => by
          show Ψ.μ X Y ≫ 𝟙 _ = tensorHom (𝟙 (Ψ.obj X)) (𝟙 (Ψ.obj Y)) ≫ Ψ.μ X Y ≫ Ψ.map (𝟙 _)
          rw [tensorHom_id, Functor.map_id]; simp⟩ :
        DGSymmetricMonoidalNatTrans Ψ ((DGSymmetricMonoidalFunctor.id R A).comp Ψ))
      inv := (⟨fun X => 𝟙 (Ψ.obj X), fun _ => (closedDegZero B).id_mem _,
        fun g => by show Ψ.map g ≫ 𝟙 _ = 𝟙 _ ≫ Ψ.map g; simp,
        fun X Y => by
          show (Ψ.μ X Y ≫ Ψ.map (𝟙 _)) ≫ 𝟙 _ = tensorHom (𝟙 (Ψ.obj X)) (𝟙 (Ψ.obj Y)) ≫ Ψ.μ X Y
          rw [tensorHom_id, Functor.map_id]; simp⟩ :
        DGSymmetricMonoidalNatTrans ((DGSymmetricMonoidalFunctor.id R A).comp Ψ) Ψ)
      hom_inv_id := natTrans_ext _ _ (funext fun X => Category.id_comp (𝟙 (Ψ.obj X)))
      inv_hom_id := natTrans_ext _ _ (funext fun X => Category.id_comp (𝟙 (Ψ.obj X))) })
    (fun {Ψ Ψ'} (θ : DGSymmetricMonoidalNatTrans Ψ Ψ') => natTrans_ext _ _
      (funext fun X => (Category.comp_id (θ.app X)).trans (Category.id_comp (θ.app X)).symm))

instance isRightAdjoint_pullback_id :
    ((DGSymmetricMonoidalFunctor.id R A).pullback B).IsRightAdjoint :=
  ⟨_, ⟨Adjunction.id.ofNatIsoRight idPullbackIso⟩⟩

/-- Characterisation (Costello, §4.3: `f^*` is exact): pullback takes quasi-isomorphisms of
`A' − mod` to quasi-isomorphisms of `A − mod`, component `θ_{f a}` at `a`.
Catalogue: qt-con-inclusion-functors-i-j-and-the-pushforward-pullback-i-i. -/
theorem pullback_map_mem_quasiIsos {A' : Type u₄} [Category.{v₄} A'] [Preadditive A']
    [Linear R A'] [ChainDGCategory R A'] [DGSymmetricMonoidalCategory R A']
    (f : DGSymmetricMonoidalFunctor R A A') {Ψ Ψ' : DGSymmetricMonoidalFunctor R A' B}
    (θ : Ψ ⟶ Ψ') (hθ : quasiIsos R A' B θ) : quasiIsos R A B ((f.pullback B).map θ) :=
  fun X => hθ (f.obj X)

/-- Characterisation: `f_*` is left adjoint to `f^*` (`Hom(f_*M, N) = Hom(M, f^*N)`).
Catalogue: qt-con-inclusion-functors-i-j-and-the-pushforward-pullback-i-i. -/
theorem nonempty_pushforward_adjunction {A' : Type u₄} [Category.{v₄} A'] [Preadditive A']
    [Linear R A'] [ChainDGCategory R A'] [DGSymmetricMonoidalCategory R A']
    (f : DGSymmetricMonoidalFunctor R A A') [(f.pullback B).IsRightAdjoint] :
    Nonempty (f.pushforward B ⊣ f.pullback B) :=
  ⟨Adjunction.ofIsRightAdjoint (f.pullback B)⟩

/-- The iso `id_* ≅ 𝟭`. -/
noncomputable def pushforwardIdIso :
    (DGSymmetricMonoidalFunctor.id R A).pushforward B ≅ 𝟭 _ :=
  Adjunction.leftAdjointUniq (Adjunction.ofIsRightAdjoint _)
    (Adjunction.id.ofNatIsoRight idPullbackIso)

/-- Degenerate case: the pushforward along the identity is the identity.
Catalogue: qt-con-inclusion-functors-i-j-and-the-pushforward-pullback-i-i. -/
theorem nonempty_pushforward_id_iso :
    Nonempty ((DGSymmetricMonoidalFunctor.id R A).pushforward B ≅ 𝟭 _) :=
  ⟨pushforwardIdIso⟩

/-- `(g ∘ f)^* ≅ f^* ∘ g^*`, naturally, with identity components. -/
def compPullbackIso {A' : Type u₄} [Category.{v₄} A'] [Preadditive A'] [Linear R A']
    [ChainDGCategory R A'] [DGSymmetricMonoidalCategory R A'] {A'' : Type u₅} [Category.{v₅} A'']
    [Preadditive A''] [Linear R A''] [ChainDGCategory R A''] [DGSymmetricMonoidalCategory R A'']
    (f : DGSymmetricMonoidalFunctor R A A') (g : DGSymmetricMonoidalFunctor R A' A'') :
    (f.comp g).pullback B ≅ g.pullback B ⋙ f.pullback B :=
  NatIso.ofComponents (fun Ψ =>
    { hom := (⟨fun X => 𝟙 (Ψ.obj (g.obj (f.obj X))), fun _ => (closedDegZero B).id_mem _,
        fun h => by
          show Ψ.map (g.map (f.map h)) ≫ 𝟙 _ = 𝟙 _ ≫ Ψ.map (g.map (f.map h)); simp,
        fun X Y => by
          show (Ψ.μ _ _ ≫ Ψ.map (g.μ _ _ ≫ g.map (f.μ X Y))) ≫ 𝟙 _ =
            tensorHom (𝟙 _) (𝟙 _) ≫ (Ψ.μ _ _ ≫ Ψ.map (g.μ _ _)) ≫ Ψ.map (g.map (f.μ X Y))
          rw [tensorHom_id]; simp⟩ :
        DGSymmetricMonoidalNatTrans ((f.comp g).comp Ψ) (f.comp (g.comp Ψ)))
      inv := (⟨fun X => 𝟙 (Ψ.obj (g.obj (f.obj X))), fun _ => (closedDegZero B).id_mem _,
        fun h => by
          show Ψ.map (g.map (f.map h)) ≫ 𝟙 _ = 𝟙 _ ≫ Ψ.map (g.map (f.map h)); simp,
        fun X Y => by
          show ((Ψ.μ _ _ ≫ Ψ.map (g.μ _ _)) ≫ Ψ.map (g.map (f.μ X Y))) ≫ 𝟙 _ =
            tensorHom (𝟙 _) (𝟙 _) ≫ Ψ.μ _ _ ≫ Ψ.map (g.μ _ _ ≫ g.map (f.μ X Y))
          rw [tensorHom_id]; simp⟩ :
        DGSymmetricMonoidalNatTrans (f.comp (g.comp Ψ)) ((f.comp g).comp Ψ))
      hom_inv_id := natTrans_ext _ _ (funext fun X => Category.id_comp _)
      inv_hom_id := natTrans_ext _ _ (funext fun X => Category.id_comp _) })
    (fun {Ψ Ψ'} (θ : DGSymmetricMonoidalNatTrans Ψ Ψ') => natTrans_ext _ _
      (funext fun X => (Category.comp_id _).trans (Category.id_comp _).symm))

/-- Characterisation (left adjoints compose): the pushforward along a composite is the composite of
the pushforwards, `(g ∘ f)_* ≅ g_* ∘ f_*`.
Catalogue: qt-con-inclusion-functors-i-j-and-the-pushforward-pullback-i-i. -/
theorem nonempty_pushforward_comp_iso {A' : Type u₄} [Category.{v₄} A'] [Preadditive A']
    [Linear R A'] [ChainDGCategory R A'] [DGSymmetricMonoidalCategory R A'] {A'' : Type u₅}
    [Category.{v₅} A''] [Preadditive A''] [Linear R A''] [ChainDGCategory R A'']
    [DGSymmetricMonoidalCategory R A''] (f : DGSymmetricMonoidalFunctor R A A')
    (g : DGSymmetricMonoidalFunctor R A' A'') [(f.pullback B).IsRightAdjoint]
    [(g.pullback B).IsRightAdjoint] [((f.comp g).pullback B).IsRightAdjoint] :
    Nonempty ((f.comp g).pushforward B ≅ f.pushforward B ⋙ g.pushforward B) :=
  ⟨Adjunction.leftAdjointUniq (Adjunction.ofIsRightAdjoint _)
    (((Adjunction.ofIsRightAdjoint (f.pullback B)).comp
      (Adjunction.ofIsRightAdjoint (g.pullback B))).ofNatIsoRight (compPullbackIso f g).symm)⟩

/-- Characterisation (Costello §1.3: `Lf_*` derives `f_*`): if `f_*` is exact, `Lf_*` is `f_*`
on `Ho`, `L ⋙ Lf_* ≅ f_* ⋙ L'`.
Catalogue: qt-con-homotopy-kan-extension. -/
theorem nonempty_derivedPushforward_iso_of_exact {A' : Type u₅} [Category.{v₅} A']
    [Preadditive A'] [Linear R A'] [ChainDGCategory R A'] [DGSymmetricMonoidalCategory R A']
    (f : DGSymmetricMonoidalFunctor R A A') {H : Type u₄} [Category.{v₄} H] {H' : Type u₆}
    [Category.{v₆} H'] (L : DGSymmetricMonoidalFunctor R A B ⥤ H)
    (L' : DGSymmetricMonoidalFunctor R A' B ⥤ H') [L.IsLocalization (quasiIsos R A B)]
    [L'.IsLocalization (quasiIsos R A' B)] [(f.pullback B).IsRightAdjoint]
    [(f.pushforward B ⋙ L').HasLeftDerivedFunctor (quasiIsos R A B)]
    (hf : ∀ ⦃M N : DGSymmetricMonoidalFunctor R A B⦄ (θ : M ⟶ N), quasiIsos R A B θ →
      quasiIsos R A' B ((f.pushforward B).map θ)) :
    Nonempty (L ⋙ f.derivedPushforward B L L' ≅ f.pushforward B ⋙ L') :=
  ⟨@asIso _ _ _ _ ((f.pushforward B ⋙ L').totalLeftDerivedCounit L (quasiIsos R A B))
    (Functor.isIso_of_isLeftDerivedFunctor_of_inverts
      ((f.pushforward B ⋙ L').totalLeftDerived L (quasiIsos R A B))
      ((f.pushforward B ⋙ L').totalLeftDerivedCounit L (quasiIsos R A B))
      (fun _ _ θ hθ => Localization.inverts L' (quasiIsos R A' B) _ (hf θ hθ)))⟩

/-- `L ⋙ 𝟭 ≅ id_* ⋙ L`. -/
noncomputable def derivedIdIso {H : Type u₄} [Category.{v₄} H]
    (L : DGSymmetricMonoidalFunctor R A B ⥤ H) :
    L ⋙ 𝟭 H ≅ (DGSymmetricMonoidalFunctor.id R A).pushforward B ⋙ L :=
  Functor.rightUnitor L ≪≫ (Functor.leftUnitor L).symm ≪≫
    Functor.isoWhiskerRight pushforwardIdIso.symm L

/-- `Li_* ≅ 𝟭` along the identity. -/
noncomputable def derivedPushforwardIdIso {H : Type u₄} [Category.{v₄} H]
    (L : DGSymmetricMonoidalFunctor R A B ⥤ H) [L.IsLocalization (quasiIsos R A B)]
    [((DGSymmetricMonoidalFunctor.id R A).pushforward B ⋙ L).HasLeftDerivedFunctor
      (quasiIsos R A B)] :
    (DGSymmetricMonoidalFunctor.id R A).derivedPushforward B L L ≅ 𝟭 H :=
  haveI := Functor.isLeftDerivedFunctor_of_inverts (quasiIsos R A B) (𝟭 H) (derivedIdIso L)
  Functor.leftDerivedUnique (𝟭 H)
    (((DGSymmetricMonoidalFunctor.id R A).pushforward B ⋙ L).totalLeftDerived L
      (quasiIsos R A B)) (Functor.totalLeftDerivedCounit _ L (quasiIsos R A B))
    (derivedIdIso L).hom (quasiIsos R A B)

/-- Degenerate case: the derived pushforward along the identity is the identity of `Ho(A − mod)`.
Catalogue: qt-con-homotopy-kan-extension. -/
theorem nonempty_derivedPushforward_id_iso {H : Type u₄} [Category.{v₄} H]
    (L : DGSymmetricMonoidalFunctor R A B ⥤ H) [L.IsLocalization (quasiIsos R A B)]
    [((DGSymmetricMonoidalFunctor.id R A).pushforward B ⋙ L).HasLeftDerivedFunctor
      (quasiIsos R A B)] :
    Nonempty ((DGSymmetricMonoidalFunctor.id R A).derivedPushforward B L L ≅ 𝟭 H) :=
  ⟨derivedPushforwardIdIso L⟩

/-- The identities of `A`, all objects labelled by the empty boundary, as inclusions `i`, `j`. -/
abbrev idInclusions (Λ : Type) : OpenClosedInclusions R Λ A A A where
  boundary _ := emptyB Λ
  boundary_tensorObj _ _ := (union_emptyB Λ).symm
  i := .id R A
  j := .id R A
  i_μ _ _ := ⟨rfl, (eqToHom_refl _ _).symm⟩
  j_μ _ _ := ⟨rfl, (eqToHom_refl _ _).symm⟩
  i_injective _ _ h := h
  j_injective _ _ h := h
  range_i := Set.ext fun x => ⟨fun _ => rfl, fun _ => ⟨x, rfl⟩⟩
  range_j := Set.ext fun x => ⟨fun _ => rfl, fun _ => ⟨x, rfl⟩⟩
  i_map_bijective _ _ := ⟨fun _ _ h => h, fun f => ⟨f, rfl⟩⟩
  j_map_injective _ _ _ _ h := h

/-- Degenerate case: with no open or closed distinction (`i = j = id`), `j^* Li_*` is the identity
of `Ho(A − mod)`.
Catalogue: qt-con-the-functor-from-open-to-closed-tcfts-j-li. -/
theorem nonempty_openToClosed_id_iso (Λ : Type) {H : Type u₄} [Category.{v₄} H]
    (L : DGSymmetricMonoidalFunctor R A B ⥤ H) [L.IsLocalization (quasiIsos R A B)]
    [((DGSymmetricMonoidalFunctor.id R A).pushforward B ⋙ L).HasLeftDerivedFunctor
      (quasiIsos R A B)] :
    Nonempty ((idInclusions (R := R) (A := A) Λ).openToClosed B L L L ≅ 𝟭 H) :=
  ⟨Functor.isoWhiskerRight (derivedPushforwardIdIso L) _ ≪≫ Functor.leftUnitor _ ≪≫
    Localization.liftNatIso (h₁ := Localization.liftingLift _ _ L) L (quasiIsos R A B)
      (DGSymmetricMonoidalFunctor.pullback B (idInclusions (R := R) (A := A) Λ).j ⋙ L) L _ (𝟭 H)
      (Functor.isoWhiskerRight idPullbackIso.symm L ≪≫ Functor.leftUnitor L :
        DGSymmetricMonoidalFunctor.pullback B (idInclusions (R := R) (A := A) Λ).j ⋙ L ≅ L)⟩

/-- Characterisation (`Localization.fac`): if `Ψ` represents `Li_*Φ` in `Ho(OC − mod)`, then
`j^* Li_*Φ` is represented by `j^*Ψ` in `Ho(C − mod)`.
Catalogue: qt-con-the-functor-from-open-to-closed-tcfts-j-li. -/
theorem nonempty_openToClosed_obj_iso {Λ : Type w'} {O : Type u₁'} [Category.{v₁'} O]
    [Preadditive O] [Linear R O] [ChainDGCategory R O] [DGSymmetricMonoidalCategory R O]
    {C : Type u₃} [Category.{v₃} C] [Preadditive C] [Linear R C] [ChainDGCategory R C]
    [DGSymmetricMonoidalCategory R C] {OC : Type u₆} [Category.{v₆} OC] [Preadditive OC]
    [Linear R OC] [ChainDGCategory R OC] [DGSymmetricMonoidalCategory R OC]
    (ι : OpenClosedInclusions R Λ O C OC) {HO : Type u₄} [Category.{v₄} HO] {HOC : Type u₅}
    [Category.{v₅} HOC] {HC : Type u₇} [Category.{v₇} HC]
    (LO : DGSymmetricMonoidalFunctor R O B ⥤ HO) (LOC : DGSymmetricMonoidalFunctor R OC B ⥤ HOC)
    (LC : DGSymmetricMonoidalFunctor R C B ⥤ HC) [LO.IsLocalization (quasiIsos R O B)]
    [LOC.IsLocalization (quasiIsos R OC B)] [LC.IsLocalization (quasiIsos R C B)]
    [(ι.i.pullback B).IsRightAdjoint]
    [(ι.i.pushforward B ⋙ LOC).HasLeftDerivedFunctor (quasiIsos R O B)]
    (Φ : DGSymmetricMonoidalFunctor R O B) (Ψ : DGSymmetricMonoidalFunctor R OC B)
    (e : (ι.i.derivedPushforward B LO LOC).obj (LO.obj Φ) ≅ LOC.obj Ψ) :
    Nonempty ((ι.openToClosed B LO LOC LC).obj (LO.obj Φ) ≅
      LC.obj ((ι.j.pullback B).obj Ψ)) :=
  ⟨(Localization.lift (W := quasiIsos R OC B) (ι.j.pullback B ⋙ LC)
      (fun _ _ _ hθ => Localization.inverts LC (quasiIsos R C B) _ fun X => hθ (ι.j.obj X))
      LOC).mapIso e ≪≫
    (Localization.fac (W := quasiIsos R OC B) (ι.j.pullback B ⋙ LC)
      (fun _ _ _ hθ => Localization.inverts LC (quasiIsos R C B) _ fun X => hθ (ι.j.obj X))
      LOC).app Ψ⟩

end Generic

/-- The zero endomorphism of the acyclic identity module (`d ε = 1`) is a quasi-isomorphism, and
its component is not invertible: quasi-isomorphisms are not levelwise isomorphisms.
Catalogue: qt-con-homotopy-kan-extension. -/
theorem quasiIsos_zeroHom_acyclic :
    quasiIsos ℚ (DualObj 1) (DualObj 1) (zeroHom (scaleDGSM 1 1)) ∧
      ¬ IsIso (sc 1 0) :=
  ⟨fun _ => quasiIso_acyclic _, fun h => (isIso_scalar_iff 1 0).1 h rfl⟩

/-- The map `a + b ε ↦ a + t b ε` of `ℚ[ε]/ε²` (`d = 0`) as a dgsm functor, with structure map
`μ = s · 𝟙`. For `t = n` it agrees with the map induced by `z ↦ zⁿ` on the exterior algebra of the
circle (not proved here: the code does not mention the circle). -/
def powMapDGSM (t s : ℚ) : DGSymmetricMonoidalFunctor ℚ (DualObj 0) (DualObj 0) where
  obj _ := .star
  map f := ((f : ℚ × ℚ).1, t * (f : ℚ × ℚ).2)
  map_id _ := Prod.ext rfl (show t * (0 : ℚ) = 0 by ring)
  map_comp f g := by
    change ((dmul f g).1, t * (dmul f g).2) = dmul (f.1, t * f.2) (g.1, t * g.2)
    exact Prod.ext (by simp [dmul]) (by simp [dmul]; ring)
  map_add f g := Prod.ext rfl
    (show t * ((f : ℚ × ℚ).2 + (g : ℚ × ℚ).2) = t * (f : ℚ × ℚ).2 + t * (g : ℚ × ℚ).2 by ring)
  map_smul r f := Prod.ext rfl
    (show t * (r * (f : ℚ × ℚ).2) = r * (t * (f : ℚ × ℚ).2) by ring)
  map_mem h := mem_deg.2 ⟨fun hn => (mem_deg.1 h).1 hn,
    fun hn => by rw [show _ = (0 : ℚ) from (mem_deg.1 h).2 hn, mul_zero]⟩
  map_d f := Prod.ext (by simp) (by simp)
  μ _ _ := ((s : ℚ), (0 : ℚ))
  μ_mem _ _ := ⟨mem_deg.2 ⟨fun h ↦ absurd rfl h, fun _ ↦ rfl⟩, Prod.ext (by simp) rfl⟩
  μ_natural f g := by
    change dmul (dmul ((f : ℚ × ℚ).1, t * (f : ℚ × ℚ).2) ((g : ℚ × ℚ).1, t * (g : ℚ × ℚ).2))
        (s, 0) = dmul (s, 0) ((dmul (f : ℚ × ℚ) (g : ℚ × ℚ)).1,
          t * (dmul (f : ℚ × ℚ) (g : ℚ × ℚ)).2)
    exact Prod.ext (by simp [dmul]; ring) (by simp [dmul]; ring)
  associativity _ _ _ := by
    change dmul (dmul (s, 0) (1, 0)) (dmul (s, 0) (((1 : ℚ), (0 : ℚ)).1, t * (0 : ℚ))) =
      dmul (1, 0) (dmul (dmul (1, 0) (s, 0)) (s, 0))
    exact Prod.ext (by simp [dmul]) (by simp [dmul])
  symmetry _ _ := by
    change dmul (1, 0) (s, 0) = dmul (s, 0) (((1 : ℚ), (0 : ℚ)).1, t * (0 : ℚ))
    exact Prod.ext (by simp [dmul]) (by simp [dmul])

/-- A split dgsm endofunctor of the one-object test category (not Costello's `H_*(C^d)`; no
moduli operations): the graded automorphism of the one-object dgsm category `ℚ[ε]/ε²`
(`|ε| = 1`, `d = 0`, `∗ ⊗ ∗ = ∗`, `⊗ = ∘`), `a + b ε ↦ a + 2 b ε`, with the strict structure
map `μ = 𝟙`. It is split, with zero differential on source and target; it is not an identity
functor: it doubles the degree-one class. Split because `μ = 𝟙` and the tensor is constant;
`isSplit` and both `d = 0` fields are filled as in `homologicalTCFTDualZero`.
The source gives only the definition and no example of this shape: Costello, TCFTs and
Calabi–Yau categories, §2.5, unnumbered, p. 16.
The algebra is that of §2.1 (p. 13) at `M = S¹` up to the sign of the grading; there it is a
Calabi–Yau A∞ category (open data), not `H_*(C^d)` or `H_*(Comp_K)`. §2.1 takes `M` simply
connected, which `S¹` is not. -/
def homologicalTCFTDegreeTwo : HomologicalTCFT ℚ (DualObj 0) (DualObj 0) :=
  ⟨powMapDGSM 2 1, fun _ _ => (isIso_scalar_iff 0 1).2 one_ne_zero,
    fun _ _ _ => Prod.ext (by simp) rfl, fun _ _ _ => Prod.ext (by simp) rfl⟩

/-- Identification: on `Hom(∗, ∗) = ℚ[ε]/ε²` the term is `a + b ε ↦ a + 2 b ε`; it sends the
degree-one generator `ε` to `2 ε`, and its structure map is the unit `1 + 0 ε` (an unfolding of
the definition, not evidence). -/
theorem homologicalTCFTDegreeTwo_map (f : (DualObj.star : DualObj 0) ⟶ .star) :
    homologicalTCFTDegreeTwo.map f = ((f : ℚ × ℚ).1, 2 * (f : ℚ × ℚ).2) ∧
      homologicalTCFTDegreeTwo.map (eps 0) = (2 : ℚ) • eps 0 ∧
        homologicalTCFTDegreeTwo.μ .star .star = ((1 : ℚ), (0 : ℚ)) :=
  ⟨rfl, by
    change ((0 : ℚ), 2 * (1 : ℚ)) = ((2 : ℚ) • (0 : ℚ), (2 : ℚ) • (1 : ℚ))
    simp, rfl⟩

/-- True of every homological TCFT (split implies h-split), here at the term, not a first theorem of the source: its underlying functor is
h-split, so it gives a `ClosedTCFT` with source `ℚ[ε]/ε²` (each structure map is a
quasi-isomorphism, being the identity of `Z₀`). -/
theorem isHSplit_homologicalTCFTDegreeTwo :
    homologicalTCFTDegreeTwo.toDGSymmetricMonoidalFunctor.IsHSplit := by
  rintro ⟨⟩ ⟨⟩
  have e : (⟨homologicalTCFTDegreeTwo.μ .star .star,
      homologicalTCFTDegreeTwo.μ_mem .star .star⟩ : S 0 ⟶ S 0) = 𝟙 (S 0) :=
    WideSubcategory.hom_ext _ rfl
  show IsIso ((Quotient.functor _).map _)
  rw [e, Functor.map_id]
  infer_instance

/-- The term's underlying h-split functor as a `ClosedTCFT` on the test carrier (not `C^d`),
available for every homological TCFT; a degenerate term for `ClosedTCFT`. -/
def closedTCFTDegreeTwo : ClosedTCFT ℚ (DualObj 0) (DualObj 0) :=
  ⟨homologicalTCFTDegreeTwo.toDGSymmetricMonoidalFunctor, isHSplit_homologicalTCFTDegreeTwo⟩

/-- Failing competitor: the same functor `a + b ε ↦ a + 2 b ε` with the structure map `μ = 0` is a
dgsm functor but is not split, so no homological TCFT has it as underlying functor: the split
clause is not implied by the parent; it can bite on this carrier. The same holds at `t = 1` (the
identity, as `scaleDGSM 0 0`), so this does not separate the term from `homologicalTCFTDualZero`;
the second conjunct is the field `isSplit` read back. -/
theorem not_isSplit_powMapDGSM_zero :
    ¬ (∀ X Y, IsIso ((powMapDGSM 2 0).μ X Y)) ∧
      ∀ Φ : HomologicalTCFT ℚ (DualObj 0) (DualObj 0),
        Φ.toDGSymmetricMonoidalFunctor ≠ powMapDGSM 2 0 := by
  have h : ¬ (∀ X Y, IsIso ((powMapDGSM 2 0).μ X Y)) := fun h =>
    (isIso_scalar_iff 0 0).1 (h .star .star) rfl
  exact ⟨h, fun Φ e => h (e ▸ Φ.isSplit)⟩

/-- Difference of underlying functors (a parent's clause) from `homologicalTCFTDualZero`: the two
differ on `ε`, and every `DGSymmetricMonoidalNatTrans` from the identity term to this term is zero
(non-isomorphism is not stated); the difference lies in the parent's `map` only. -/
theorem homologicalTCFTDegreeTwo_ne_dualZero :
    homologicalTCFTDegreeTwo.map (eps 0) ≠ homologicalTCFTDualZero.map (eps 0) ∧
      ∀ θ : DGSymmetricMonoidalNatTrans homologicalTCFTDualZero.toDGSymmetricMonoidalFunctor
          homologicalTCFTDegreeTwo.toDGSymmetricMonoidalFunctor,
        θ.app .star = 0 := by
  refine ⟨fun h => ?_, fun θ => ?_⟩
  · have := congrArg _root_.Prod.snd h
    simp [eps, homologicalTCFTDegreeTwo, homologicalTCFTDualZero, powMapDGSM, scaleDGSM] at this
  · have h2 : (θ.app .star : ℚ × ℚ).2 = 0 := (mem_deg.1 (θ.app_mem .star).1).2 (by decide)
    have n := congrArg _root_.Prod.snd (θ.naturality (eps 0))
    change (dmul (eps 0) (θ.app .star)).2 = (dmul (θ.app .star) ((0 : ℚ), 2 * (1 : ℚ))).2 at n
    simp [dmul, eps, h2] at n
    exact Prod.ext (show _ = (0 : ℚ) by linarith) h2

section OddLine

open OddLineModel OddLineModel.OddPow

/-- The dgsm endofunctor of the tensor powers `V^{⊗n}` of the odd line `V = ℚ[1]`: the identity
on objects, `f ↦ 2^{n - m} f` on maps `V^{⊗m} → V^{⊗n}` (so a degree-one map `V^{⊗m} → V^{⊗(m+1)}`
is doubled), with the structure map `μ = 2 · 𝟙 : F m ⊗ F n → F (m + n)`, an isomorphism that is
not an identity. As a dgsm functor it is isomorphic to the strict identity `oddLineIdDGSM`
(`μ = 𝟙`) by the components `θ_n = 2^{n−1}` (`oddLineIsoId`): `μ = 2 · 𝟙` is a coboundary. -/
def oddLineDGSM : DGSymmetricMonoidalFunctor ℚ OddPow OddPow where
  obj X := X
  map {X Y} f := ofQ ((2 : ℚ) ^ shift X Y * q f)
  map_id X := by
    refine q_inj ?_
    rw [q_ofQ, q_id, show shift X X = 0 by simp [shift]]
    norm_num
  map_comp {X Y Z} f g := by
    refine q_inj ?_
    change (2 : ℚ) ^ shift X Z * (q f * q g) = (2 ^ shift X Y * q f) * (2 ^ shift Y Z * q g)
    rw [show shift X Z = shift X Y + shift Y Z by simp only [shift]; ring,
      zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    ring
  map_add {X Y} f g := by
    refine q_inj ?_
    rw [q_ofQ, q_add, q_add, q_ofQ, q_ofQ]
    ring
  map_smul {X Y} r f := by
    refine q_inj ?_
    rw [q_ofQ, q_smul, q_smul, q_ofQ]
    ring
  map_mem {X Y n f} h := fun hn => by
    change (2 : ℚ) ^ shift X Y * q f = 0
    rw [h hn, mul_zero]
  map_d {X Y} f := by
    refine q_inj ?_
    rw [q_ofQ, OddPow.d_eq, OddPow.d_eq, q_zero, mul_zero]
  μ _ _ := ofQ 2
  μ_mem X Y := ⟨mem_zero_of _ (by simp [shift]), rfl⟩
  μ_natural {X X' Y Y'} f g := by
    refine q_inj ?_
    change q (tens X X' Y Y' _ _) * 2 = 2 * ((2 : ℚ) ^ shift ⟨X.n + Y.n⟩ ⟨X'.n + Y'.n⟩ *
      q (tens X X' Y Y' f g))
    rw [q_tens, q_tens, q_ofQ, q_ofQ,
      show shift ⟨X.n + Y.n⟩ ⟨X'.n + Y'.n⟩ = shift X X' + shift Y Y' by
        simp only [shift]; push_cast; ring,
      zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    ring
  associativity X Y Z := by
    refine q_inj ?_
    change q (tens ⟨X.n + Y.n⟩ ⟨X.n + Y.n⟩ Z Z (ofQ 2) (𝟙 Z)) *
        (2 * ((2 : ℚ) ^ shift ⟨(X.n + Y.n) + Z.n⟩ ⟨X.n + (Y.n + Z.n)⟩ * 1)) =
      1 * (q (tens X X ⟨Y.n + Z.n⟩ ⟨Y.n + Z.n⟩ (𝟙 X) (ofQ 2)) * 2)
    rw [q_tens, q_tens, q_id, q_id]
    simp only [q_ofQ]
    rw [sgn_of_eq_zero (by simp [shift]),
      sgn_of_eq_zero (by simp [shift]), show shift ⟨(X.n + Y.n) + Z.n⟩ ⟨X.n + (Y.n + Z.n)⟩ = 0 by
        simp only [shift]; push_cast; ring]
    norm_num
  symmetry X Y := by
    refine q_inj ?_
    change sgn (X.n * Y.n) * 2 = 2 * ((2 : ℚ) ^ shift ⟨X.n + Y.n⟩ ⟨Y.n + X.n⟩ * sgn (X.n * Y.n))
    rw [show shift ⟨X.n + Y.n⟩ ⟨Y.n + X.n⟩ = 0 by simp only [shift]; push_cast; ring]
    ring

/-- The odd-line homological TCFT: `oddLineDGSM` is split (`μ = 2 · 𝟙` is invertible, with
inverse `½ · 𝟙`), and source and target have zero differential. Objects `ℕ`, `⊗ = +`, state
spaces `F(n) = V^{⊗n}` concentrated in degree `n`, braidings acting by Koszul signs.
It is isomorphic to the strict identity of `OddPow` by `θ_n = 2^{n−1}`
(`nonempty_iso_homologicalTCFTOddLine_id`); `μ = 2 · 𝟙` is a coboundary, so "not an identity"
is not invariant under isomorphism, and the split clause holds because `2 ≠ 0`. The two `d = 0`
fields are one statement twice (source = target, `obj = id`). The carrier is new; the term is
the identity of it in another gauge.
This is a test example, not Costello's `H_*(C^d)`. The source's own example of this kind is not
in the library: Costello, TCFTs and Calabi–Yau categories, Corollary, p. 8. -/
def homologicalTCFTOddLine : HomologicalTCFT ℚ OddPow OddPow :=
  ⟨oddLineDGSM, fun X Y => ⟨⟨ofQ (1 / 2), by
      refine q_inj ?_
      change (2 : ℚ) * (1 / 2) = 1
      norm_num, by
      refine q_inj ?_
      change (1 / 2 : ℚ) * 2 = 1
      norm_num⟩⟩,
    fun X Y f => OddPow.d_eq X Y f, fun X Y f => OddPow.d_eq X Y f⟩

/-- Identification: the term is the identity on objects, sends a map `f : V^{⊗m} → V^{⊗n}` to
`2^{n - m} f`, and has structure maps `μ = 2 · 𝟙`. -/
theorem homologicalTCFTOddLine_spec {X Y : OddPow} (f : X ⟶ Y) :
    homologicalTCFTOddLine.obj X = X ∧
      q (homologicalTCFTOddLine.map f) = (2 : ℚ) ^ shift X Y * q f ∧
        q (homologicalTCFTOddLine.μ X Y) = 2 :=
  ⟨rfl, rfl, rfl⟩

/-- A carrier fact, not a theorem of the term nor of the source: the braiding of `F(V) ⊗ F(V)`,
two odd lines, is `-1`, so it acts on any scalar structure map `F(V) ⊗ F(V) → F(V ⊗ V)` by `-1`
(`μ = 0` included); the second conjunct is `2 ≠ 1`, a fact of the gauge, not invariant under the
isomorphism `oddLineIsoId` with the strict identity. -/
theorem homologicalTCFTOddLine_braiding_sign :
    (braiding (homologicalTCFTOddLine.obj ⟨1⟩) (homologicalTCFTOddLine.obj ⟨1⟩)).hom ≫
        homologicalTCFTOddLine.μ ⟨1⟩ ⟨1⟩ = -homologicalTCFTOddLine.μ ⟨1⟩ ⟨1⟩ ∧
      homologicalTCFTOddLine.μ ⟨1⟩ ⟨1⟩ ≠ 𝟙 _ := by
  refine ⟨q_inj ?_, fun h => ?_⟩
  · change sgn ((1 : ℕ) * (1 : ℕ)) * 2 = -2
    simp [sgn]
  · have := congrArg q h
    change (2 : ℚ) = 1 at this
    norm_num at this

/-- Carrier facts, not a separation of an own clause: both conjuncts hold as well at the strict
identity term `homologicalTCFTOddPowId` (`homologicalTCFTOddPowId_sep`). The first compares maps
with targets `F(Y ⊗ X)` and `F(X ⊗ Y)` and typechecks only because every Hom of `OddPow` is `ℚ`;
the parent's field `symmetry` says that the braiding does intertwine the structure maps. The
second says that the carrier has more than one object. -/
theorem homologicalTCFTOddLine_sep :
    (∃ X Y : OddPow, (braiding (homologicalTCFTOddLine.obj X)
        (homologicalTCFTOddLine.obj Y)).hom ≫ homologicalTCFTOddLine.μ Y X ≠
          homologicalTCFTOddLine.μ X Y) ∧
      ∃ X Y : OddPow, homologicalTCFTOddLine.obj X ≠ homologicalTCFTOddLine.obj Y := by
  refine ⟨⟨⟨1⟩, ⟨1⟩, fun h => ?_⟩, ⟨⟨0⟩, ⟨1⟩, fun h => ?_⟩⟩
  · have := congrArg q h
    change sgn ((1 : ℕ) * (1 : ℕ)) * 2 = 2 at this
    simp [sgn] at this
    norm_num at this
  · exact absurd (congrArg OddPow.n h) (by decide)

/-- The conjunction of `homologicalTCFTOddLine_sep` fails at `homologicalTCFTDegreeTwo`; the proof
uses the second conjunct only (one object, so the functor is constant on objects). Each conjunct
fails on its own: `not_homologicalTCFTDegreeTwo_sep_both`. -/
theorem not_homologicalTCFTDegreeTwo_sep :
    ¬ ((∃ X Y : DualObj 0, (braiding (homologicalTCFTDegreeTwo.obj X)
        (homologicalTCFTDegreeTwo.obj Y)).hom ≫ homologicalTCFTDegreeTwo.μ Y X ≠
          homologicalTCFTDegreeTwo.μ X Y) ∧
      ∃ X Y : DualObj 0, homologicalTCFTDegreeTwo.obj X ≠ homologicalTCFTDegreeTwo.obj Y) := by
  rintro ⟨-, ⟨⟩, ⟨⟩, h⟩
  exact h rfl

/-- Both conjuncts of `homologicalTCFTOddLine_sep` fail, each on its own, at
`homologicalTCFTDegreeTwo`: its one object has the trivial braiding, so the braiding commutes with
the structure map, and its functor is constant on objects. -/
theorem not_homologicalTCFTDegreeTwo_sep_both :
    (¬ ∃ X Y : DualObj 0, (braiding (homologicalTCFTDegreeTwo.obj X)
        (homologicalTCFTDegreeTwo.obj Y)).hom ≫ homologicalTCFTDegreeTwo.μ Y X ≠
          homologicalTCFTDegreeTwo.μ X Y) ∧
      ¬ ∃ X Y : DualObj 0, homologicalTCFTDegreeTwo.obj X ≠ homologicalTCFTDegreeTwo.obj Y :=
  ⟨fun ⟨⟨⟩, ⟨⟩, h⟩ => h (Category.id_comp _), fun ⟨⟨⟩, ⟨⟩, h⟩ => h rfl⟩

/-- The identity dgsm endofunctor of the tensor powers of the odd line, with the strict structure
map `μ = 𝟙`. -/
def oddLineIdDGSM : DGSymmetricMonoidalFunctor ℚ OddPow OddPow where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_mem h := h
  map_d _ := rfl
  μ _ _ := ofQ 1
  μ_mem X Y := ⟨mem_zero_of _ (by simp [shift]), rfl⟩
  μ_natural {X X' Y Y'} f g := by
    refine q_inj ?_
    change q (tens X X' Y Y' f g) * 1 = 1 * q (tens X X' Y Y' f g)
    ring
  associativity X Y Z := by
    refine q_inj ?_
    change q (tens ⟨X.n + Y.n⟩ ⟨X.n + Y.n⟩ Z Z (ofQ 1) (𝟙 Z)) * (1 * 1) =
      1 * (q (tens X X ⟨Y.n + Z.n⟩ ⟨Y.n + Z.n⟩ (𝟙 X) (ofQ 1)) * 1)
    rw [q_tens, q_tens, q_id, q_id]
    simp only [q_ofQ]
    rw [sgn_of_eq_zero (by simp [shift]), sgn_of_eq_zero (by simp [shift])]
    norm_num
  symmetry X Y := by
    refine q_inj ?_
    change sgn (X.n * Y.n) * 1 = 1 * sgn (X.n * Y.n)
    ring

/-- The strict identity of `OddPow` as a homological TCFT (`μ = 𝟙` is invertible; zero
differential). -/
def homologicalTCFTOddPowId : HomologicalTCFT ℚ OddPow OddPow :=
  ⟨oddLineIdDGSM, fun _ _ => ⟨⟨ofQ 1, q_inj (mul_one (1 : ℚ)), q_inj (mul_one (1 : ℚ))⟩⟩,
    fun X Y f => OddPow.d_eq X Y f, fun X Y f => OddPow.d_eq X Y f⟩

/-- The components `θ_n = 2^{n−1} : V^{⊗n} → V^{⊗n}` form a dgsm transformation from the strict
identity to `oddLineDGSM`. -/
def oddLineTheta : DGSymmetricMonoidalNatTrans oddLineIdDGSM oddLineDGSM where
  app X := ofQ ((2 : ℚ) ^ ((X.n : ℤ) - 1))
  app_mem X := ⟨mem_zero_of _ (sub_self (X.n : ℤ)), rfl⟩
  naturality {X Y} f := by
    refine q_inj ?_
    change q f * (2 : ℚ) ^ ((Y.n : ℤ) - 1) = (2 : ℚ) ^ ((X.n : ℤ) - 1) * ((2 : ℚ) ^ shift X Y * q f)
    rw [show (Y.n : ℤ) - 1 = ((X.n : ℤ) - 1) + shift X Y by simp only [shift]; ring,
      zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    ring
  app_μ X Y := by
    refine q_inj ?_
    change 1 * (2 : ℚ) ^ (((X.n + Y.n : ℕ) : ℤ) - 1) =
      q (tens X X Y Y (ofQ ((2 : ℚ) ^ ((X.n : ℤ) - 1))) (ofQ ((2 : ℚ) ^ ((Y.n : ℤ) - 1)))) * 2
    rw [q_tens, sgn_of_eq_zero (by simp [shift]), q_ofQ, q_ofQ,
      show (((X.n + Y.n : ℕ) : ℤ) - 1) = ((X.n : ℤ) - 1) + ((Y.n : ℤ) - 1) + 1 by push_cast; ring,
      zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one]
    ring

/-- The inverse components `2^{1−n}`, a dgsm transformation from `oddLineDGSM` to the strict
identity. -/
def oddLineThetaInv : DGSymmetricMonoidalNatTrans oddLineDGSM oddLineIdDGSM where
  app X := ofQ ((2 : ℚ) ^ (1 - (X.n : ℤ)))
  app_mem X := ⟨mem_zero_of _ (sub_self (X.n : ℤ)), rfl⟩
  naturality {X Y} f := by
    refine q_inj ?_
    change ((2 : ℚ) ^ shift X Y * q f) * (2 : ℚ) ^ (1 - (Y.n : ℤ)) = (2 : ℚ) ^ (1 - (X.n : ℤ)) * q f
    rw [show 1 - (X.n : ℤ) = shift X Y + (1 - (Y.n : ℤ)) by simp only [shift]; ring,
      zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    ring
  app_μ X Y := by
    refine q_inj ?_
    change 2 * (2 : ℚ) ^ (1 - ((X.n + Y.n : ℕ) : ℤ)) =
      q (tens X X Y Y (ofQ ((2 : ℚ) ^ (1 - (X.n : ℤ)))) (ofQ ((2 : ℚ) ^ (1 - (Y.n : ℤ))))) * 1
    rw [q_tens, sgn_of_eq_zero (by simp [shift]), q_ofQ, q_ofQ,
      show (1 - ((X.n + Y.n : ℕ) : ℤ)) = (1 - (X.n : ℤ)) + (1 - (Y.n : ℤ)) + (-1) by
        push_cast; ring,
      zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    norm_num
    ring

/-- The odd-line functor is isomorphic, as a dgsm functor, to the strict identity: the
components are `θ_n = 2^{n−1}` and `2^{1−n}`. -/
def oddLineIsoId : oddLineIdDGSM ≅ oddLineDGSM where
  hom := oddLineTheta
  inv := oddLineThetaInv
  hom_inv_id := natTrans_ext _ _ (funext fun X => q_inj (by
    change (2 : ℚ) ^ ((X.n : ℤ) - 1) * (2 : ℚ) ^ (1 - (X.n : ℤ)) = 1
    rw [← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), show (X.n : ℤ) - 1 + (1 - X.n) = 0 by ring,
      zpow_zero]))
  inv_hom_id := natTrans_ext _ _ (funext fun X => q_inj (by
    change (2 : ℚ) ^ (1 - (X.n : ℤ)) * (2 : ℚ) ^ ((X.n : ℤ) - 1) = 1
    rw [← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), show 1 - (X.n : ℤ) + (X.n - 1) = 0 by ring,
      zpow_zero]))

/-- The odd-line term is isomorphic, as a dgsm functor, to the strict identity term: its
underlying functor is `homologicalTCFTOddPowId`'s up to the iso `θ_n = 2^{n−1}`. -/
theorem nonempty_iso_homologicalTCFTOddLine_id :
    Nonempty (homologicalTCFTOddPowId.toDGSymmetricMonoidalFunctor ≅
      homologicalTCFTOddLine.toDGSymmetricMonoidalFunctor) :=
  ⟨oddLineIsoId⟩

/-- The two conjuncts of `homologicalTCFTOddLine_sep` hold at the strict identity term as well: they
do not separate the odd-line term from an identity. -/
theorem homologicalTCFTOddPowId_sep :
    (∃ X Y : OddPow, (braiding (homologicalTCFTOddPowId.obj X)
        (homologicalTCFTOddPowId.obj Y)).hom ≫ homologicalTCFTOddPowId.μ Y X ≠
          homologicalTCFTOddPowId.μ X Y) ∧
      ∃ X Y : OddPow, homologicalTCFTOddPowId.obj X ≠ homologicalTCFTOddPowId.obj Y := by
  refine ⟨⟨⟨1⟩, ⟨1⟩, fun h => ?_⟩, ⟨⟨0⟩, ⟨1⟩, fun h => ?_⟩⟩
  · have := congrArg q h
    change sgn ((1 : ℕ) * (1 : ℕ)) * 1 = 1 at this
    simp [sgn] at this
    norm_num at this
  · exact absurd (congrArg OddPow.n h) (by decide)

/-- The identity functor of `OddPow` with the structure map `μ = 0`: a dgsm functor that is not
split. -/
def oddLineZeroDGSM : DGSymmetricMonoidalFunctor ℚ OddPow OddPow where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_mem h := h
  map_d _ := rfl
  μ _ _ := ofQ 0
  μ_mem X Y := ⟨mem_zero_of _ (by simp [shift]), rfl⟩
  μ_natural {X X' Y Y'} f g := by
    refine q_inj ?_
    change q (tens X X' Y Y' f g) * 0 = 0 * q (tens X X' Y Y' f g)
    ring
  associativity X Y Z := by
    refine q_inj ?_
    change q (tens ⟨X.n + Y.n⟩ ⟨X.n + Y.n⟩ Z Z (ofQ 0) (𝟙 Z)) * (0 * 1) =
      1 * (q (tens X X ⟨Y.n + Z.n⟩ ⟨Y.n + Z.n⟩ (𝟙 X) (ofQ 0)) * 0)
    ring
  symmetry X Y := by
    refine q_inj ?_
    change sgn (X.n * Y.n) * 0 = 0 * sgn (X.n * Y.n)
    ring

/-- Failing competitor on the odd-line carrier: `oddLineZeroDGSM` is not split, so no homological
TCFT has it as underlying functor; the split clause bites on `OddPow`. -/
theorem not_isSplit_oddLineZeroDGSM :
    ¬ (∀ X Y, IsIso (oddLineZeroDGSM.μ X Y)) ∧
      ∀ Φ : HomologicalTCFT ℚ OddPow OddPow, Φ.toDGSymmetricMonoidalFunctor ≠ oddLineZeroDGSM := by
  have h : ¬ (∀ X Y, IsIso (oddLineZeroDGSM.μ X Y)) := fun h => by
    have := h ⟨0⟩ ⟨0⟩
    have e := congrArg q (IsIso.hom_inv_id (oddLineZeroDGSM.μ ⟨0⟩ ⟨0⟩))
    change (0 : ℚ) * q (inv (oddLineZeroDGSM.μ ⟨0⟩ ⟨0⟩)) = 1 at e
    rw [zero_mul] at e
    exact zero_ne_one e
  exact ⟨h, fun Φ e => h (e ▸ Φ.isSplit)⟩

end OddLine

end CategoryTheory.TCFTCostelloSanity
