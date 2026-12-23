import Canon.CategoryTheory.Monoidal.Fusion.Anyon.Rigid
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Linarith

noncomputable section

namespace CategoryTheory.FusionAnyonRigidSanity

open MonoidalCategory

/-- A line of degree `as`, with a tag invisible to morphisms. -/
structure Ln (G : Type) where
  /-- The degree. -/
  as : G
  /-- The tag. -/
  tag : Bool

variable {G : Type}

/-- The untagged line of degree `g`. -/
def L (g : G) : Ln G := ⟨g, false⟩

/-- The scalars allowed from `X` to `Y`, zero unless the degrees agree. -/
def homSub (X Y : Ln G) : Submodule ℂ ℂ where
  carrier := {z | X.as ≠ Y.as → z = 0}
  add_mem' {a b} ha hb := by
    change X.as ≠ Y.as → a = 0 at ha
    change X.as ≠ Y.as → b = 0 at hb
    change X.as ≠ Y.as → a + b = 0
    intro h; rw [ha h, hb h, add_zero]
  zero_mem' := by change X.as ≠ Y.as → (0 : ℂ) = 0; exact fun _ => rfl
  smul_mem' c z hz := by
    change X.as ≠ Y.as → z = 0 at hz
    change X.as ≠ Y.as → c • z = 0
    intro h; rw [hz h, smul_zero]

/-- Composition multiplies scalars. -/
def lcomp {X Y Z : Ln G} (f : homSub X Y) (g : homSub Y Z) : homSub X Z :=
  ⟨f.1 * g.1, show X.as ≠ Z.as → f.1 * g.1 = 0 from fun h => by
    by_cases hXY : X.as = Y.as
    · rw [(g.2 : Y.as ≠ Z.as → g.1 = 0) (fun e => h (hXY.trans e)), mul_zero]
    · rw [(f.2 : X.as ≠ Y.as → f.1 = 0) hXY, zero_mul]⟩

/-- Graded lines form a category. -/
instance category : Category (Ln G) where
  Hom X Y := homSub X Y
  id X := ⟨1, show X.as ≠ X.as → (1 : ℂ) = 0 from fun h => (h rfl).elim⟩
  comp := lcomp
  id_comp _ := Subtype.ext (one_mul _)
  comp_id _ := Subtype.ext (mul_one _)
  assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)

/-- The scalar of a morphism. -/
def v {X Y : Ln G} (f : X ⟶ Y) : ℂ := Subtype.val (f : homSub X Y)

theorem hom_ext {X Y : Ln G} {f g : X ⟶ Y} (h : v f = v g) : f = g := Subtype.ext h

theorem v_eq_zero {X Y : Ln G} (f : X ⟶ Y) (h : X.as ≠ Y.as) : v f = 0 :=
  ((f : homSub X Y).2 : X.as ≠ Y.as → v f = 0) h

/-- The morphism with scalar `z` between lines of equal degree. -/
def ofEq {X Y : Ln G} (h : X.as = Y.as) (z : ℂ) : X ⟶ Y :=
  ⟨z, show X.as ≠ Y.as → z = 0 from fun h' => (h' h).elim⟩

/-- The morphism with scalar `z`, given that `z = 0` across degrees. -/
def mk {X Y : Ln G} (z : ℂ) (hz : X.as ≠ Y.as → z = 0) : X ⟶ Y := ⟨z, hz⟩

@[simp] theorem v_ofEq {X Y : Ln G} (h : X.as = Y.as) (z : ℂ) : v (ofEq h z) = z := rfl
@[simp] theorem v_mk {X Y : Ln G} (z : ℂ) (hz : X.as ≠ Y.as → z = 0) : v (mk z hz) = z := rfl
@[simp] theorem v_id (X : Ln G) : v (𝟙 X) = 1 := rfl
@[simp] theorem v_comp {X Y Z : Ln G} (f : X ⟶ Y) (g : Y ⟶ Z) : v (f ≫ g) = v f * v g := rfl

/-- Graded lines are preadditive. -/
instance preadditive : Preadditive (Ln G) where
  homGroup X Y := inferInstanceAs (AddCommGroup (homSub X Y))
  add_comp _ _ _ f f' g := hom_ext (add_mul (v f) (v f') (v g))
  comp_add _ _ _ f g g' := hom_ext (mul_add (v f) (v g) (v g'))

/-- Graded lines are `ℂ`-linear. -/
instance linear : Linear ℂ (Ln G) where
  homModule X Y := inferInstanceAs (Module ℂ (homSub X Y))
  smul_comp _ _ _ c f g := hom_ext (mul_assoc c (v f) (v g))
  comp_smul _ _ _ f c g := hom_ext (mul_left_comm (v f) c (v g))

@[simp] theorem v_add {X Y : Ln G} (f g : X ⟶ Y) : v (f + g) = v f + v g := rfl
@[simp] theorem v_smul {X Y : Ln G} (c : ℂ) (f : X ⟶ Y) : v (c • f) = c * v f := rfl
@[simp] theorem v_zero {X Y : Ln G} : v (0 : X ⟶ Y) = 0 := rfl

theorem v_sum {X Y : Ln G} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    v (∑ i ∈ s, f i) = ∑ i ∈ s, v (f i) :=
  map_sum (AddMonoidHom.mk' (fun g : X ⟶ Y => v g) (fun _ _ => rfl)) f s

/-- Every line is simple. -/
instance simple (X : Ln G) : Simple X where
  mono_isIso_iff_nonzero f _ := by
    constructor
    · intro _ h0
      have h1 : v f * v (inv f) = 1 := congrArg v (IsIso.hom_inv_id f)
      have h2 : v f = 0 := by rw [h0]; rfl
      rw [h2, zero_mul] at h1
      exact zero_ne_one h1
    · intro h0
      have hv : v f ≠ 0 := fun h => h0 (hom_ext h)
      have hd := not_not.1 (fun hd => hv (v_eq_zero f hd))
      exact ⟨⟨ofEq hd.symm (v f)⁻¹, hom_ext (mul_inv_cancel₀ hv), hom_ext (inv_mul_cancel₀ hv)⟩⟩

/-- Every line is absolutely simple. -/
instance absolutelySimple (X : Ln G) : IsAbsolutelySimple ℂ X where
  toSimple := simple X
  surjective_algebraMap f :=
    ⟨v f, hom_ext (by rw [Algebra.algebraMap_eq_smul_one]; exact mul_one (v f))⟩

theorem scalar_eq {X : Ln G} (f : X ⟶ X) : IsAbsolutelySimple.scalar ℂ f = v f := by
  have h := congrArg v (Classical.choose_spec
    (IsAbsolutelySimple.surjective_algebraMap (k := ℂ) (X := X) f))
  rw [Algebra.algebraMap_eq_smul_one] at h
  exact (mul_one _).symm.trans h

/-- The dagger is complex conjugation of scalars. -/
instance dagger : DaggerCategory (Ln G) where
  dagger f := mk (starRingEnd ℂ (v f)) (fun h => by rw [v_eq_zero f (fun e => h e.symm), map_zero])
  dagger_id _ := hom_ext (map_one _)
  dagger_comp f g := hom_ext (by
    show starRingEnd ℂ (v f * v g) = starRingEnd ℂ (v g) * starRingEnd ℂ (v f)
    rw [map_mul, mul_comm])
  dagger_dagger f := hom_ext (Complex.conj_conj (v f))

@[simp] theorem v_dagger {X Y : Ln G} (f : X ⟶ Y) : v (f†) = starRingEnd ℂ (v f) := rfl

theorem as_eq_of_iso {X Y : Ln G} (e : X ≅ Y) : X.as = Y.as := by
  by_contra h
  have h1 : v e.hom * v e.inv = 1 := congrArg v e.hom_inv_id
  rw [v_eq_zero e.hom h, zero_mul] at h1
  exact zero_ne_one h1

/-- The isomorphism with scalar `1` between lines of equal degree. -/
def isoOfEq {X Y : Ln G} (h : X.as = Y.as) : X ≅ Y :=
  ⟨ofEq h 1, ofEq h.symm 1, hom_ext (mul_one 1), hom_ext (mul_one 1)⟩

/-- Simple classes of graded lines are the degrees. -/
def simpleClassEquiv : G ≃ SimpleClass (Ln G) where
  toFun g := ⟨_root_.Quotient.mk (isIsomorphicSetoid (Ln G)) (L g), simple _⟩
  invFun i := i.1.out.as
  left_inv g := as_eq_of_iso
    (_root_.Quotient.mk_out (s := isIsomorphicSetoid (Ln G)) (L g)).some
  right_inv i := Subtype.ext ((_root_.Quotient.sound
    (show IsIsomorphic (L i.1.out.as) i.1.out from ⟨isoOfEq rfl⟩)).trans
      (_root_.Quotient.out_eq (s := isIsomorphicSetoid (Ln G)) i.1))

theorem cls_out_as (g : G) : (simpleClassEquiv g).1.out.as = g := simpleClassEquiv.left_inv g

instance fintypeSimpleClass [Fintype G] : Fintype (SimpleClass (Ln G)) :=
  Fintype.ofEquiv G simpleClassEquiv

variable [AddMonoid G]

/-- The tensor product adds degrees and multiplies scalars. -/
instance monoidalStruct : MonoidalCategoryStruct (Ln G) where
  tensorObj X Y := ⟨X.as + Y.as, false⟩
  whiskerLeft X _ _ f := mk (v f) (fun h => v_eq_zero f (fun e => h (congrArg (X.as + ·) e)))
  whiskerRight f Y := mk (v f) (fun h => v_eq_zero f (fun e => h (congrArg (· + Y.as) e)))
  tensorHom {X₁ Y₁ X₂ Y₂} f g := mk (v f * v g) (fun h => by
    by_cases hf : X₁.as = Y₁.as
    · rw [v_eq_zero g (fun e => h (show X₁.as + X₂.as = Y₁.as + Y₂.as by rw [hf, e])),
        mul_zero]
    · rw [v_eq_zero f hf, zero_mul])
  tensorUnit := ⟨0, false⟩
  associator X Y Z := isoOfEq (add_assoc X.as Y.as Z.as)
  leftUnitor X := isoOfEq (zero_add X.as)
  rightUnitor X := isoOfEq (add_zero X.as)

@[simp] theorem tensorObj_as (X Y : Ln G) : (X ⊗ Y).as = X.as + Y.as := rfl
@[simp] theorem tensorUnit_as : (𝟙_ (Ln G)).as = 0 := rfl
@[simp] theorem v_whiskerLeft (X : Ln G) {Y Z : Ln G} (f : Y ⟶ Z) : v (X ◁ f) = v f := rfl
@[simp] theorem v_whiskerRight {X Y : Ln G} (f : X ⟶ Y) (Z : Ln G) : v (f ▷ Z) = v f := rfl
@[simp] theorem v_tensorHom {X₁ Y₁ X₂ Y₂ : Ln G} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    v (f ⊗ₘ g) = v f * v g := rfl
@[simp] theorem v_associator_hom (X Y Z : Ln G) : v (α_ X Y Z).hom = 1 := rfl
@[simp] theorem v_associator_inv (X Y Z : Ln G) : v (α_ X Y Z).inv = 1 := rfl
@[simp] theorem v_leftUnitor_hom (X : Ln G) : v (λ_ X).hom = 1 := rfl
@[simp] theorem v_leftUnitor_inv (X : Ln G) : v (λ_ X).inv = 1 := rfl
@[simp] theorem v_rightUnitor_hom (X : Ln G) : v (ρ_ X).hom = 1 := rfl
@[simp] theorem v_rightUnitor_inv (X : Ln G) : v (ρ_ X).inv = 1 := rfl

/-- Graded lines form a monoidal category. -/
instance monoidal : MonoidalCategory (Ln G) where
  tensorHom_def _ _ := hom_ext (by simp)
  id_tensorHom_id _ _ := hom_ext (by simp)
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext (by simp [mul_left_comm, mul_assoc])
  whiskerLeft_id _ _ := hom_ext (by simp)
  id_whiskerRight _ _ := hom_ext (by simp)
  associator_naturality _ _ _ := hom_ext (by simp [mul_assoc])
  leftUnitor_naturality _ := hom_ext (by simp)
  rightUnitor_naturality _ := hom_ext (by simp)
  pentagon _ _ _ _ := hom_ext (by simp)
  triangle _ _ := hom_ext (by simp)

/-- The tensor product of graded lines is additive in each factor. -/
instance monoidalPreadditive : MonoidalPreadditive (Ln G) where
  whiskerLeft_zero := hom_ext rfl
  zero_whiskerRight := hom_ext rfl
  whiskerLeft_add _ _ := hom_ext rfl
  add_whiskerRight _ _ := hom_ext rfl

/-- The tensor product of graded lines is `ℂ`-linear in each factor. -/
instance monoidalLinear : MonoidalLinear ℂ (Ln G) where
  whiskerLeft_smul _ _ _ _ _ := hom_ext rfl
  smul_whiskerRight _ _ _ _ _ := hom_ext rfl

omit [AddMonoid G] in
@[simp] theorem v_eqToHom {X Y : Ln G} (p : X = Y) : v (eqToHom p) = 1 := by subst p; rfl

theorem v_tensorListAppendIso : ∀ l l' : List (Ln G),
    v (tensorListAppendIso l l').hom = 1 ∧ v (tensorListAppendIso l l').inv = 1
  | [], _ => ⟨rfl, rfl⟩
  | [_], [] => ⟨rfl, rfl⟩
  | [_], _ :: _ => ⟨rfl, rfl⟩
  | _ :: b :: l, l' => by
      have h := v_tensorListAppendIso (b :: l) l'
      exact ⟨show v (tensorListAppendIso (b :: l) l').hom * 1 = 1 by rw [h.1, mul_one],
        show 1 * v (tensorListAppendIso (b :: l) l').inv = 1 by rw [h.2, mul_one]⟩

/-- Normalised cups and caps of phase `z` for lines of opposite degrees. -/
def ncc {g h : G} (hgh : g + h = 0) (hhg : h + g = 0) (z : ℂ) (hz : starRingEnd ℂ z * z = 1) :
    NormalizedCupCap (L g) (L h) where
  cup := ofEq (show (0 : G) = g + h from hgh.symm) z
  cupBar := ofEq (show (0 : G) = h + g from hhg.symm) z
  zigzag_left := hom_ext (show z * (1 * starRingEnd ℂ z) = 1 * 1 by
    rw [one_mul, one_mul, mul_comm]; exact hz)
  zigzag_bar_left := hom_ext (show z * (1 * starRingEnd ℂ z) = 1 * 1 by
    rw [one_mul, one_mul, mul_comm]; exact hz)
  zigzag_right := hom_ext (show z * (1 * starRingEnd ℂ z) = 1 * 1 by
    rw [one_mul, one_mul, mul_comm]; exact hz)
  zigzag_bar_right := hom_ext (show z * (1 * starRingEnd ℂ z) = 1 * 1 by
    rw [one_mul, one_mul, mul_comm]; exact hz)
  loop := hom_ext rfl

@[simp] theorem v_ncc_cup {g h : G} (hgh : g + h = 0) (hhg : h + g = 0) (z : ℂ)
    (hz : starRingEnd ℂ z * z = 1) : v (ncc hgh hhg z hz).cup = z := rfl

@[simp] theorem v_ncc_cupBar {g h : G} (hgh : g + h = 0) (hhg : h + g = 0) (z : ℂ)
    (hz : starRingEnd ℂ z * z = 1) : v (ncc hgh hhg z hz).cupBar = z := rfl

theorem conj_I_mul_I : starRingEnd ℂ Complex.I * Complex.I = 1 := by simp

theorem conj_one_mul_one : starRingEnd ℂ 1 * 1 = 1 := by simp

/-- On lines every normalised cup has `|ξ|² = 1` and `η = ξ`. -/
theorem ln_cup {X Y : Ln G} (P : NormalizedCupCap X Y) :
    Complex.normSq (v P.cup) = 1 ∧ v P.cupBar = v P.cup := by
  have h1 : v P.cup * (1 * starRingEnd ℂ (v P.cupBar)) = 1 * 1 := congrArg v P.zigzag_left
  have h2 : v P.cup * starRingEnd ℂ (v P.cup) = v P.cupBar * starRingEnd ℂ (v P.cupBar) :=
    congrArg v P.loop
  rw [one_mul, one_mul] at h1
  rw [Complex.mul_conj, Complex.mul_conj, Complex.ofReal_inj] at h2
  have h3 : Complex.normSq (v P.cup) * Complex.normSq (v P.cupBar) = 1 := by
    have := congrArg Complex.normSq h1
    rwa [Complex.normSq_mul, Complex.normSq_conj, map_one] at this
  have h4 : Complex.normSq (v P.cup) = Complex.normSq (v P.cupBar) := h2
  have hn : Complex.normSq (v P.cup) = 1 := by
    rw [← h4] at h3
    rcases mul_self_eq_one_iff.1 h3 with h5 | h5
    · exact h5
    · linarith [Complex.normSq_nonneg (v P.cup)]
  refine ⟨hn, ?_⟩
  have hw : v P.cupBar * starRingEnd ℂ (v P.cupBar) = 1 := by
    rw [Complex.mul_conj, ← h4, hn, Complex.ofReal_one]
  calc v P.cupBar = v P.cupBar * (v P.cup * starRingEnd ℂ (v P.cupBar)) := by rw [h1, mul_one]
    _ = v P.cup * (v P.cupBar * starRingEnd ℂ (v P.cupBar)) := by ring
    _ = v P.cup := by rw [hw, mul_one]

section Pairings

variable {C : Type*} [Category C] [MonoidalCategory C] [DaggerCategory C] {a ā : C}
  (P : NormalizedCupCap a ā)

@[simp] theorem pairing_coev : @ExactPairing.coevaluation' C _ _ a ā P.pairing = P.cup := rfl
@[simp] theorem pairing_ev : @ExactPairing.evaluation' C _ _ a ā P.pairing = P.cupBar† := rfl
@[simp] theorem pairingBar_coev : @ExactPairing.coevaluation' C _ _ ā a P.pairingBar = P.cupBar :=
  rfl
@[simp] theorem pairingBar_ev : @ExactPairing.evaluation' C _ _ ā a P.pairingBar = P.cup† := rfl

end Pairings

/-- Over `ℤ/3` every label has an antiparticle (`ā = -a`) with nonzero amplitude (186). -/
theorem dualityAxiom_ln : DualityAxiom (Ln (ZMod 3)) := by
  intro a
  have h : (𝟙_ (Ln (ZMod 3))).as = (a.1.out ⊗ (simpleClassEquiv (-a.1.out.as)).1.out).as := by
    simp [cls_out_as]
  have h' : (𝟙_ (Ln (ZMod 3))).as = ((simpleClassEquiv (-a.1.out.as)).1.out ⊗ a.1.out).as := by
    simp [cls_out_as]
  refine ⟨simpleClassEquiv (-a.1.out.as), ofEq h 1, ofEq h' 1, fun h0 => ?_⟩
  have := congrArg v h0
  simp [vacuumSplitLeft, vacuumSplitRight] at this

/-- Non-instance: over `ℕ` the label `1` has no antiparticle, so the axiom fails. -/
theorem not_dualityAxiom_ln_nat : ¬ DualityAxiom (Ln ℕ) := by
  intro h
  obtain ⟨ā, ξ, η, hne⟩ := h (simpleClassEquiv 1)
  apply hne
  have hξ : v ξ = 0 := v_eq_zero ξ (by simp only [tensorObj_as, tensorUnit_as, cls_out_as]; omega)
  exact hom_ext (by simp [hξ])

/-- Characterisation (191): both loops give `d_a`: `|η†η| = |ξ†ξ|`. -/
theorem NormalizedCupCap.dim_eq_cupBar {C : Type*} [Category C] [MonoidalCategory C]
    [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsAbsolutelySimple ℂ (𝟙_ C)] {a ā : C}
    (P : NormalizedCupCap a ā) :
    P.dim = ‖IsAbsolutelySimple.scalar ℂ (P.cupBar ≫ P.cupBar†)‖ := by
  rw [NormalizedCupCap.dim, P.loop]

/-- Abelian anyons have `d_a = 1`: every normalised cup/cap of `1, 2` over `ℤ/3`. -/
theorem normalizedCupCap_dim_ln (P : NormalizedCupCap (L (1 : ZMod 3)) (L 2)) : P.dim = 1 := by
  rw [NormalizedCupCap.dim, scalar_eq, v_comp, v_dagger, Complex.mul_conj, (ln_cup P).1]
  simp

/-- The cups are defined up to a phase only: `ξ = i` occurs, and `η = ξ` always. -/
theorem normalizedCupCap_phase_ln :
    (∃ P : NormalizedCupCap (L (1 : ZMod 3)) (L 2), v P.cup = Complex.I) ∧
      ∀ P : NormalizedCupCap (L (1 : ZMod 3)) (L 2), v P.cupBar = v P.cup :=
  ⟨⟨ncc (by decide) (by decide) Complex.I conj_I_mul_I, rfl⟩, fun P => (ln_cup P).2⟩

section Lines

variable {C : Type*} [Category C] [MonoidalCategory C] [DaggerCategory C] {a ā : C}
  (P : NormalizedCupCap a ā) (Q : NormalizedCupCap ā a)

/-- Characterisation (192): the canonical zigzag `ξ_a`, `η_a†` (back, forward) is `id_a`. -/
theorem lineSnake_own : P.lineSnake Q 1 ![false, true] = 𝟙 a := by
  have h := P.zigzag_left
  show (λ_ a).inv ≫ P.cup ▷ a ≫ (α_ a ā a).hom ≫ a ◁ P.cupBar† ≫ (ρ_ a).hom ≫ 𝟙 a = 𝟙 a
  rw [Category.comp_id, reassoc_of% h]; simp

/-- Characterisation (192) for `ā`: the canonical zigzag `η_ā`, `ξ_ā†` (forward, back) is `id_a`. -/
theorem lineSnake_bar : P.lineSnake Q 1 ![true, false] = 𝟙 a := by
  have h := Q.zigzag_bar_right
  show (λ_ a).inv ≫ Q.cupBar ▷ a ≫ (α_ a ā a).hom ≫ a ◁ Q.cup† ≫ (ρ_ a).hom ≫ 𝟙 a = 𝟙 a
  rw [Category.comp_id, reassoc_of% h]; simp

/-- Characterisation (191): the canonical closed line (cup back, cap forward) is the loop `ξ†ξ`. -/
theorem lineLoop_own : P.lineLoop Q 0 ![false, true] = P.cup ≫ P.cup† := by
  show P.cup ≫ 𝟙 a ▷ ā ≫ P.cup† = P.cup ≫ P.cup†
  rw [id_whiskerRight, Category.id_comp]

/-- The zigzag with both triangles forward uses `η_ā` and `η_a†`. -/
theorem lineSnake_forward_forward : P.lineSnake Q 1 ![true, true] =
    (λ_ a).inv ≫ Q.cupBar ▷ a ≫ (α_ a ā a).hom ≫ a ◁ P.cupBar† ≫ (ρ_ a).hom ≫ 𝟙 a := rfl

end Lines

/-- Non-instance: a non-canonical decoration (both triangles forward) is not removable: with
`ξ_a = 1`, `ξ_ā = i` over `ℤ/3` the zigzag is `i · id`. -/
theorem lineSnake_forward_forward_ln :
    (ncc (g := (1 : ZMod 3)) (h := 2) (by decide) (by decide) 1 conj_one_mul_one).lineSnake
      (ncc (g := (2 : ZMod 3)) (h := 1) (by decide) (by decide) Complex.I conj_I_mul_I) 1
        ![true, true] ≠ 𝟙 _ := by
  rw [lineSnake_forward_forward]
  intro h
  have := congrArg (fun f => (v f).re) h
  simp at this

theorem v_planarLayer_eval {x y : PlanarCut (Ln G)} (P : PlanarLayer x y) :
    v P.eval = v P.vertex := by
  simp [PlanarLayer.eval, (v_tensorListAppendIso _ _).1, (v_tensorListAppendIso _ _).2]

theorem v_planarGraphValue_cons {x y z : PlanarCut (Ln G)} (p : Quiver.Path x y)
    (P : PlanarLayer y z) :
    v (planarGraphValue (p.cons P)) = v (planarGraphValue p) * v P.vertex := by
  simp [planarGraphValue, v_planarLayer_eval]

/-- The layer with vertex `z ∈ V^2_2` between side edges `1` over `ℤ/3`. -/
def layer (z : ℂ) : PlanarLayer (C := Ln (ZMod 3)) [L 1, L 2, L 1] [L 1, L 2, L 1] :=
  ⟨[L 1], [L 2], [L 2], [L 1], ofEq rfl z, rfl, rfl⟩

/-- A one-vertex graph has the value of its vertex (side edges contribute identities). -/
theorem planarGraphValue_single_ln {x y : PlanarCut (Ln (ZMod 3))} (P : PlanarLayer x y) :
    v (planarGraphValue (Quiver.Path.nil.cons P)) = v P.vertex := by
  simp [planarGraphValue, v_planarLayer_eval]

/-- Stacking two vertices `z₁` (bottom) and `z₂` multiplies their values. -/
theorem planarGraphValue_two_ln (z₁ z₂ : ℂ) :
    v (planarGraphValue ((Quiver.Path.nil.cons (layer z₁)).cons (layer z₂))) = z₁ * z₂ := by
  have h := v_planarGraphValue_cons (Quiver.Path.nil.cons (layer z₁)) (layer z₂)
  exact h.trans (congrArg (· * v (layer z₂).vertex) (planarGraphValue_single_ln (layer z₁)))

/-- Inhabitant: Kitaev's normalised cup `ξ = i : 𝟙 → 1 ⊗ 2`, `η = i : 𝟙 → 2 ⊗ 1` and caps `ξ†`,
`η†` of the line `1` with antiparticle `2` over `ℤ/3` (Eq. (190); `d_1 = 1`). -/
def nccOneTwo : NormalizedCupCap (L (1 : ZMod 3)) (L 2) :=
  ncc (by decide) (by decide) Complex.I conj_I_mul_I

/-- Inhabitant: the normalised cup and cap of the line `2` with antiparticle `1`, phase `1`. -/
def nccTwoOne : NormalizedCupCap (L (2 : ZMod 3)) (L 1) :=
  ncc (by decide) (by decide) 1 conj_one_mul_one

/-- The cup of the inhabitant is not the zero map. -/
theorem nccOneTwo_cup_ne_zero : nccOneTwo.cup ≠ 0 := fun h => by
  have h1 := congrArg v h
  rw [v_zero] at h1
  change Complex.I = 0 at h1
  exact Complex.I_ne_zero h1

/-- Test (191): the loop of the inhabitant is `d_1 = 1`. -/
theorem nccOneTwo_dim : nccOneTwo.dim = 1 := normalizedCupCap_dim_ln nccOneTwo

/-- Test (192) on the inhabitant: the zigzag `ξ ▷ 1 ≫ α ≫ 1 ◁ η†` is the identity of `1`. -/
theorem nccOneTwo_zigzag :
    nccOneTwo.cup ▷ L 1 ≫ (α_ (L 1) (L 2) (L 1)).hom ≫ L 1 ◁ nccOneTwo.cupBar† =
      (λ_ (L 1)).hom ≫ (ρ_ (L 1)).inv :=
  nccOneTwo.zigzag_left

/-- Inhabitant: the layer creating the pair `2, 1` by the cup `η` to the right of a strand `1`:
cut `[1]` below, cut `[1, 2, 1]` above (the lower half of the zigzag (192)). -/
def cupLayer : PlanarLayer (C := Ln (ZMod 3)) [L 1] [L 1, L 2, L 1] :=
  ⟨[L 1], [], [L 2, L 1], [], nccOneTwo.cupBar, rfl, rfl⟩

/-- Inhabitant: the layer annihilating the pair `1, 2` by the cap `ξ†` to the left of a strand `1`:
cut `[1, 2, 1]` below, cut `[1]` above (the upper half of the zigzag (192)). -/
def capLayer : PlanarLayer (C := Ln (ZMod 3)) [L 1, L 2, L 1] [L 1] :=
  ⟨[], [L 1, L 2], [], [L 1], nccOneTwo.cup†, rfl, rfl⟩

/-- The cup layer changes the cut (one edge below, three above). -/
theorem cupLayer_cuts_ne : ([L 1] : PlanarCut (Ln (ZMod 3))) ≠ [L 1, L 2, L 1] := fun h => by
  have h1 := congrArg List.length h
  simp at h1

/-- Test (192) in the planar calculus: the two-layer zigzag graph (cup, then cap) on the strand
`1` has the value `id_1`; on lines `η · ξ† = i · (-i) = 1`. -/
theorem planarGraphValue_zigzag_ln :
    planarGraphValue ((Quiver.Path.nil.cons cupLayer).cons capLayer) = 𝟙 _ := by
  apply hom_ext
  have h := v_planarGraphValue_cons (Quiver.Path.nil.cons cupLayer) capLayer
  have h1 := planarGraphValue_single_ln cupLayer
  refine h.trans ((congrArg (· * v capLayer.vertex) h1).trans ?_)
  change Complex.I * starRingEnd ℂ Complex.I = 1
  rw [mul_comm]
  exact conj_I_mul_I

end CategoryTheory.FusionAnyonRigidSanity
