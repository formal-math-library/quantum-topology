import Canon.AlgebraicGeometry.Hitchin.Support.Basic.Sanity
import Canon.AlgebraicGeometry.Hitchin.Support.CapProduct
import Canon.AlgebraicGeometry.Variety.Zariski
import Canon.Lemmas.ComplementaryLemmas.AbelianReduction.Elliptic
import Canon.Lemmas.ComplementaryLemmas.DerivedCoefficients.Pieces
import Canon.Lemmas.ComplementaryLemmas.GroupDevissage.Connected
import Canon.Lemmas.ComplementaryLemmas.GroupDevissage.Torsion
import Canon.Lemmas.ComplementaryLemmas.GroupDevissage.Witnesses.Lisse
import Canon.Lemmas.ComplementaryLemmas.ReducedSubscheme
import Canon.Lemmas.ComplementaryLemmas.SchemeComponents.TrivialShift
import Canon.Lemmas.ComplementaryLemmas.SchemeComponents.ZerothHomology
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.PointClosure
import Canon.Lemmas.FurtherNotions.EllipticCurve.Integral
import Canon.NT.Witnesses.AlgebraicGeometry.Group.Fppf.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.RingTheory.KrullDimension.PID

noncomputable section

universe v w u

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry

namespace AlgebraicGeometry.GroupScheme

/-- For `|N| ≥ 2` the nodes `N^0, …, N^{2d}` are distinct. -/
theorem injOn_pow_range {N : ℚ} (hN : 2 ≤ |N|) (d : ℕ) :
    Set.InjOn (fun j : ℕ => N ^ j) (Finset.range (2 * d + 1) : Set ℕ) := by
  intro i _ j _ h
  have h' : |N| ^ i = |N| ^ j := by simpa [abs_pow] using congrArg abs h
  exact pow_right_injective₀ (by linarith) (by linarith) h'

open _root_.Polynomial

/-- If `[N]_*` acts by `N^i` (`i ≤ 2d`), the `i`-th Lieberman projector is the identity. -/
theorem liebermanProjector_algebraMap_self {A : Type*} [Ring A] [Algebra ℚ A] {N : ℚ}
    (hN : 2 ≤ |N|) {d i : ℕ} (hi : i ≤ 2 * d) :
    liebermanProjector (algebraMap ℚ A (N ^ i)) N d i = 1 := by
  have h := Lagrange.eval_basis_self (v := fun j : ℕ => N ^ j) (injOn_pow_range hN d)
    (Finset.mem_range.2 (show i < 2 * d + 1 by lia))
  beta_reduce at h
  rw [liebermanProjector, aeval_algebraMap_apply_eq_algebraMap_eval, h, map_one]

/-- If `[N]_*` acts by `N^j` (`j ≤ 2d`, `j ≠ i`), the `i`-th Lieberman projector vanishes. -/
theorem liebermanProjector_algebraMap_of_ne {A : Type*} [Ring A] [Algebra ℚ A] {N : ℚ}
    {d i j : ℕ} (hj : j ≤ 2 * d) (hij : i ≠ j) :
    liebermanProjector (algebraMap ℚ A (N ^ j)) N d i = 0 := by
  have h := Lagrange.eval_basis_of_ne (v := fun k : ℕ => N ^ k) hij
    (Finset.mem_range.2 (show j < 2 * d + 1 by lia))
  beta_reduce at h
  rw [liebermanProjector, aeval_algebraMap_apply_eq_algebraMap_eval, h, map_zero]

/-- The Lieberman projectors `e_0, …, e_{2d}` sum to `1`, whatever `[N]_*` is. -/
theorem sum_liebermanProjector {A : Type*} [Ring A] [Algebra ℚ A] {N : ℚ} (hN : 2 ≤ |N|)
    (x : A) (d : ℕ) : ∑ i ∈ Finset.range (2 * d + 1), liebermanProjector x N d i = 1 := by
  simp only [liebermanProjector, ← map_sum,
    Lagrange.sum_basis (injOn_pow_range hN d) ⟨0, by simp⟩, map_one]

/-- On `ℚ`, `d = 1`, `N = 2`, `x = 2`: `e_1(2) = 1`. -/
theorem liebermanProjector_two_one : liebermanProjector (2 : ℚ) 2 1 1 = 1 := by
  simpa using liebermanProjector_algebraMap_self (A := ℚ) (N := 2)
    (le_of_eq (abs_of_pos (by norm_num : (0 : ℚ) < 2)).symm) (d := 1) (i := 1) (by norm_num)

/-- On `ℚ`, `d = 1`, `N = 2`, `x = 2`: `e_0(2) = 0`. -/
theorem liebermanProjector_two_zero : liebermanProjector (2 : ℚ) 2 1 0 = 0 := by
  simpa using liebermanProjector_algebraMap_of_ne (A := ℚ) (N := 2) (d := 1) (i := 0) (j := 1)
    (by norm_num) (by norm_num)

end AlgebraicGeometry.GroupScheme

namespace AlgebraicGeometry.CompactCohomology

open ComplementaryLemmas

/-- Over a field the schemes separated and of finite type are the varieties. -/
theorem isSeparatedFiniteType_iff_isVariety {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) : IsSeparatedFiniteType (Over.mk f) ↔ IsVariety f :=
  ⟨fun h => { h with }, fun h => { h with }⟩

variable {S : Scheme.{u}} {C : Type w} [Category.{v} C] [MonoidalCategory C] [HasShift C ℤ]
  [∀ A : C, (tensorLeft A).CommShift ℤ] [∀ A : C, (tensorRight A).CommShift ℤ]
  (H : CompactCohomology S C)

/-- Untwisting `P♮` by `Q̄(-d)` gives back `g_!Q̄[2d]`. -/
theorem nonempty_tate_neg_tensor_homologyComplex (P : Over S) (d : ℕ) :
    Nonempty (H.tate (-d) ⊗ H.homologyComplex P d ≅ (H.obj P)⟦(2 * d : ℤ)⟧) :=
  ⟨(α_ _ _ _).symm ≪≫ whiskerRightIso ((H.tateAdd (-d) d 0 (by ring)).symm ≪≫ H.tateZero) _ ≪≫
    λ_ _⟩

/-- The homology of the affine line is `Q̄` in degree `0`. -/
theorem nonempty_homologyComplex_line (L : Over S) [IsSeparatedFiniteType L]
    (e : L.left ≅ 𝔸(PUnit.{u + 1}; S)) (he : e.hom ≫ 𝔸(PUnit.{u + 1}; S) ↘ S = L.hom)
    (hL : SmoothOfRelativeDimension 1 L.hom) : Nonempty (H.homologyComplex L 1 ≅ 𝟙_ C) := by
  have := H.isIso_traceMap (CartesianMonoidalCategory.toUnit L) e he hL
  exact ⟨asIso (H.traceMap (CartesianMonoidalCategory.toUnit L) 1 hL) ≪≫ H.unitIso⟩

/-- A theory of compactly supported cohomology whose traces vanish is zero. -/
theorem isZero_of_traceMap_eq_zero [HasZeroMorphisms C] (X : Over S) [IsSeparatedFiniteType X]
    (h : SmoothOfRelativeDimension 0 (𝟙 X : X ⟶ X).left) (h0 : H.traceMap (𝟙 X) 0 h = 0) :
    IsZero (H.obj X) := by
  rw [IsZero.iff_id_eq_zero, ← (zeroTwistIso H.tateZero (H.obj X)).inv_hom_id,
    ← H.traceMap_id X h, h0, comp_zero]

/-- The cohomology of the empty scheme is zero. -/
theorem isZero_obj_of_isEmpty [HasZeroMorphisms C] (X : Over S) [IsEmpty X.left] :
    IsZero (H.obj X) := by
  have : IsSeparatedFiniteType X :=
    { __ := (inferInstance : IsSeparated X.hom)
      __ := (inferInstance : LocallyOfFiniteType X.hom)
      __ := (inferInstance : QuasiCompact X.hom) }
  have hX (Y : Over S) (f g : X ⟶ Y) : f = g :=
    Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _)
  have h : SmoothOfRelativeDimension 0 (𝟙 X : X ⟶ X).left :=
    inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 X.left))
  obtain ⟨c⟩ := H.nonempty_isColimit (𝟙 X) (𝟙 X) (BinaryCofan.isColimitMk (fun s => s.inl)
    (fun _ => hX _ _ _) (fun _ => hX _ _ _) fun _ _ _ _ => hX _ _ _) h h
  obtain ⟨l, hl, hl'⟩ := BinaryCofan.IsColimit.desc' c (H.traceMap (𝟙 X) 0 h) 0
  exact H.isZero_of_traceMap_eq_zero X h (hl.symm.trans hl')

/-- If all schemes have the same cohomology, then `Q̄ = 0`. -/
theorem isZero_unit_of_const [HasZeroMorphisms C] (h : ∀ X Y, Nonempty (H.obj X ≅ H.obj Y)) :
    IsZero (𝟙_ C) := by
  have : IsEmpty (Over.mk (Scheme.emptyTo S)).left := inferInstanceAs (IsEmpty (∅ : Scheme.{u}))
  obtain ⟨e⟩ := h (𝟙_ (Over S)) (Over.mk (Scheme.emptyTo S))
  exact (H.isZero_obj_of_isEmpty _).of_iso (H.unitIso.symm ≪≫ e)

omit [∀ A : C, (tensorLeft A).CommShift ℤ] [∀ A : C, (tensorRight A).CommShift ℤ] in
theorem zeroTwistIso_naturality {T : ℤ → C} (e : T 0 ≅ 𝟙_ C) {K L : C} (f : K ⟶ L) :
    T (0 : ℕ) ◁ f⟦(2 * (0 : ℕ) : ℤ)⟧' ≫ (zeroTwistIso e L).hom = (zeroTwistIso e K).hom ≫ f := by
  have h := (shiftFunctorZero' C (2 * (0 : ℕ) : ℤ) (by simp)).hom.naturality f
  simp only [Functor.id_map] at h
  simp only [zeroTwistIso, Iso.trans_hom, tensorIso_hom, Iso.app_hom, Category.assoc]
  rw [← leftUnitor_naturality, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, h, Category.id_comp, Category.comp_id]

omit [∀ A : C, (tensorLeft A).CommShift ℤ] in
theorem twistTensor_zeroTwistIso {T : ℤ → C} (e : T 0 ≅ 𝟙_ C) (K L : C) :
    (twistTensor T 0 K L).hom ≫ (zeroTwistIso e (K ⊗ L)).hom = (zeroTwistIso e K).hom ▷ L := by
  simp only [zeroTwistIso, twistTensor, Iso.trans_hom, tensorIso_hom, Iso.app_hom,
    whiskerLeftIso_hom, Category.assoc]
  have h : ((tensorRight L).commShiftIso (2 * (0 : ℕ) : ℤ)).hom.app K =
      (shiftFunctorZero' C (2 * (0 : ℕ) : ℤ) (by simp)).hom.app K ▷ L ≫
        (shiftFunctorZero' C (2 * (0 : ℕ) : ℤ) (by simp)).inv.app (K ⊗ L) := by
    rw [Functor.commShiftIso_zero' _ _ (2 * (0 : ℕ) : ℤ) (by simp)]
    simp [Functor.CommShift.isoZero']
  rw [h, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.assoc, Iso.inv_hom_id_app,
    Category.id_comp]
  simp [MonoidalCategory.tensorHom_def]

/-- The trivial group acts on `f_!Q̄` as `Q̄ ⊗ f_!Q̄ ≅ f_!Q̄`. -/
theorem capProduct_leftUnitor (M : Over S) [IsSeparatedFiniteType M]
    (h : SmoothOfRelativeDimension 0 (λ_ M).hom.left) : H.capProduct 0 (λ_ M).hom h =
      (zeroTwistIso H.tateZero _ ≪≫ H.unitIso).hom ▷ H.obj M ≫ (λ_ (H.obj M)).hom := by
  rw [capProduct, H.traceMap_leftUnitor, reassoc_of% zeroTwistIso_naturality,
    reassoc_of% twistTensor_zeroTwistIso, Iso.inv_hom_id_assoc, Iso.trans_hom,
    comp_whiskerRight_assoc]

/-- Read through Künneth, the cap product is the push-forward of the trace of the action. -/
theorem capProduct_eq_trace {P M : Over S} [IsSeparatedFiniteType P] [IsSeparatedFiniteType M]
    (d : ℕ) (act : P ⊗ M ⟶ M) (hact : SmoothOfRelativeDimension d act.left) :
    H.tate d ◁ (H.kunneth P M).hom⟦(2 * d : ℤ)⟧' ≫
      (twistTensor H.tate d (H.obj P) (H.obj M)).inv ≫ H.capProduct d act hact =
      H.traceMap act d hact := by
  rw [capProduct, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  simp

/-- The cap product vanishes exactly when the trace of the action does. -/
theorem capProduct_eq_zero_iff [Preadditive C] {P M : Over S} [IsSeparatedFiniteType P]
    [IsSeparatedFiniteType M] (d : ℕ) (act : P ⊗ M ⟶ M)
    (hact : SmoothOfRelativeDimension d act.left) :
    H.capProduct d act hact = 0 ↔ H.traceMap act d hact = 0 := by
  constructor
  · intro h
    rw [← H.capProduct_eq_trace d act hact, h]
    simp
  · intro h
    simp [capProduct, h]

/-- The Pontryagin product is the `[2d](d)`-twist of the cap product of the multiplication,
after braiding `P♮` past `Q̄(d)` by `β_{P♮, Q̄(d)}`. -/
theorem pontryaginProduct_eq [BraidedCategory C]
    (P : Over S) [IsSeparatedFiniteType P] [MonObj P] (d : ℕ)
    (hmul : SmoothOfRelativeDimension d (MonObj.mul : P ⊗ P ⟶ P).left) :
    (α_ (H.tate d) (H.homologyComplex P d) ((H.obj P)⟦(2 * d : ℤ)⟧)).inv ≫
      (β_ (H.homologyComplex P d) (H.tate d)).inv ▷ _ ≫
      (α_ (H.homologyComplex P d) (H.tate d) ((H.obj P)⟦(2 * d : ℤ)⟧)).hom ≫
      H.pontryaginProduct P d hmul =
      H.tate d ◁ (((tensorLeft (H.homologyComplex P d)).commShiftIso (2 * d : ℤ)).hom.app
        (H.obj P) ≫ (shiftFunctor C (2 * d : ℤ)).map (H.capProduct d MonObj.mul hmul)) := by
  simp only [pontryaginProduct, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc,
    Iso.inv_hom_id_assoc]

/-- The Pontryagin product vanishes when the trace of the multiplication does. -/
theorem pontryaginProduct_eq_zero [BraidedCategory C]
    [Preadditive C] [MonoidalPreadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] (P : Over S) [IsSeparatedFiniteType P] [MonObj P] (d : ℕ)
    (hmul : SmoothOfRelativeDimension d (MonObj.mul : P ⊗ P ⟶ P).left)
    (h : H.traceMap MonObj.mul d hmul = 0) : H.pontryaginProduct P d hmul = 0 := by
  simp [pontryaginProduct, capProduct, h]

/-- Along the identity `P♮ → P♮` the henselian cap product is the cap product. -/
theorem henselianCapProduct_id {P M : Over S} [IsSeparatedFiniteType P]
    [IsSeparatedFiniteType M] (d : ℕ) (act : P ⊗ M ⟶ M)
    (hact : SmoothOfRelativeDimension d act.left) :
    H.henselianCapProduct d act hact (𝟙 _) = H.capProduct d act hact := by
  simp [henselianCapProduct]

/-- The cap product along `ψ ≫ φ` is the cap product along `φ` restricted along `ψ`. -/
theorem henselianCapProduct_comp {P M : Over S} [IsSeparatedFiniteType P]
    [IsSeparatedFiniteType M] (d : ℕ) (act : P ⊗ M ⟶ M)
    (hact : SmoothOfRelativeDimension d act.left) {E E' : C} (ψ : E' ⟶ E)
    (φ : E ⟶ H.homologyComplex P d) :
    H.henselianCapProduct d act hact (ψ ≫ φ) =
      ψ ▷ H.obj M ≫ H.henselianCapProduct d act hact φ := by
  simp [henselianCapProduct]

/-- Unit law of the cap product (`f_!Q̄` is a unital `P♮`-module, §§7.4.2–7.4.3) under explicit
Künneth and trace hypotheses: `hK` says that the unit `η : Q̄ → P♮`, read through Künneth, is
`u : Q̄ ⊗ f_!Q̄ → Q̄(d) ⊗ (P ×_S M)_!Q̄[2d]` (the class of the unit section `e × id`); `htr` is
trace transitivity for `act ∘ (e × id) = id`: the trace of `act` along it is the identity. -/
theorem capProduct_unit {P M : Over S} [IsSeparatedFiniteType P]
    [IsSeparatedFiniteType M] (d : ℕ) (act : P ⊗ M ⟶ M)
    (hact : SmoothOfRelativeDimension d act.left) (η : 𝟙_ C ⟶ H.homologyComplex P d)
    (u : 𝟙_ C ⊗ H.obj M ⟶ H.tate d ⊗ (H.obj (P ⊗ M))⟦(2 * d : ℤ)⟧)
    (hK : η ▷ H.obj M ≫ (twistTensor H.tate d (H.obj P) (H.obj M)).hom ≫
      H.tate d ◁ (H.kunneth P M).inv⟦(2 * d : ℤ)⟧' = u)
    (htr : u ≫ H.traceMap act d hact = (λ_ (H.obj M)).hom) :
    η ▷ H.obj M ≫ H.capProduct d act hact = (λ_ (H.obj M)).hom := by
  rw [← htr, ← hK, capProduct]
  simp only [Category.assoc]

/-- Unit law of the henselian cap product (§7.6.1): if `η_E : Q̄ → E` lifts the unit of `P♮`
along `φ`, the action of `E` on `f_!Q̄` is unital, under the hypotheses of `capProduct_unit`. -/
theorem henselianCapProduct_unit {P M : Over S} [IsSeparatedFiniteType P]
    [IsSeparatedFiniteType M] (d : ℕ) (act : P ⊗ M ⟶ M)
    (hact : SmoothOfRelativeDimension d act.left) {E : C} (φ : E ⟶ H.homologyComplex P d)
    (ηE : 𝟙_ C ⟶ E) (η : 𝟙_ C ⟶ H.homologyComplex P d) (hφ : ηE ≫ φ = η)
    (u : 𝟙_ C ⊗ H.obj M ⟶ H.tate d ⊗ (H.obj (P ⊗ M))⟦(2 * d : ℤ)⟧)
    (hK : η ▷ H.obj M ≫ (twistTensor H.tate d (H.obj P) (H.obj M)).hom ≫
      H.tate d ◁ (H.kunneth P M).inv⟦(2 * d : ℤ)⟧' = u)
    (htr : u ≫ H.traceMap act d hact = (λ_ (H.obj M)).hom) :
    ηE ▷ H.obj M ≫ H.henselianCapProduct d act hact φ = (λ_ (H.obj M)).hom := by
  rw [henselianCapProduct, ← comp_whiskerRight_assoc, hφ]
  exact H.capProduct_unit d act hact η u hK htr

/-- Left unit law of the Pontryagin product (§7.4.3) under explicit hypotheses: those of
`capProduct_unit` for the multiplication, and `hsh`, the compatibility of `η ⊗ −` with the
shift `[2d]` (the commutation `P♮ ⊗ K[2d] ≅ (P♮ ⊗ K)[2d]` restricts along `η` to the one of
`Q̄ ⊗ −`). -/
theorem pontryaginProduct_unit [BraidedCategory C]
    (P : Over S) [IsSeparatedFiniteType P] [MonObj P] (d : ℕ)
    (hmul : SmoothOfRelativeDimension d (MonObj.mul : P ⊗ P ⟶ P).left)
    (η : 𝟙_ C ⟶ H.homologyComplex P d)
    (u : 𝟙_ C ⊗ H.obj P ⟶ H.tate d ⊗ (H.obj (P ⊗ P))⟦(2 * d : ℤ)⟧)
    (hK : η ▷ H.obj P ≫ (twistTensor H.tate d (H.obj P) (H.obj P)).hom ≫
      H.tate d ◁ (H.kunneth P P).inv⟦(2 * d : ℤ)⟧' = u)
    (htr : u ≫ H.traceMap MonObj.mul d hmul = (λ_ (H.obj P)).hom)
    (hsh : η ▷ (H.obj P)⟦(2 * d : ℤ)⟧ ≫
      ((tensorLeft (H.homologyComplex P d)).commShiftIso (2 * d : ℤ)).hom.app (H.obj P) =
      (λ_ _).hom ≫ (λ_ (H.obj P)).inv⟦(2 * d : ℤ)⟧' ≫
        (shiftFunctor C (2 * d : ℤ)).map (η ▷ H.obj P)) :
    η ▷ H.homologyComplex P d ≫ H.pontryaginProduct P d hmul = (λ_ _).hom := by
  have hcap := H.capProduct_unit d MonObj.mul hmul η u hK htr
  have key : η ▷ (H.obj P)⟦(2 * d : ℤ)⟧ ≫
      ((tensorLeft (H.homologyComplex P d)).commShiftIso (2 * d : ℤ)).hom.app (H.obj P) ≫
      (H.capProduct d MonObj.mul hmul)⟦(2 * d : ℤ)⟧' = (λ_ _).hom := by
    rw [reassoc_of% hsh, ← Functor.map_comp, ← Functor.map_comp, hcap, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have hβ : (β_ (𝟙_ C) (H.tate d)).hom = (λ_ _).hom ≫ (ρ_ _).inv := by
    rw [← leftUnitor_inv_braiding, Iso.hom_inv_id_assoc]
  simp only [pontryaginProduct]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_left, comp_whiskerRight_assoc,
    associator_naturality_middle_assoc, ← whiskerLeft_comp, key, hβ]
  monoidal

section TStructure

variable [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [IsTriangulated C] (t : Triangulated.TStructure C)

omit [IsTriangulated C] in
/-- `P♮` is concentrated in degrees `≤ 0` when `g_!Q̄` is in degrees `≤ 2d` and `Q̄(d) ⊗ −`
is right t-exact. -/
theorem isLE_homologyComplex (P : Over S) (d : ℕ) [t.IsLE (H.obj P) (2 * d : ℤ)]
    (htw : ∀ Z : C, t.IsLE Z 0 → t.IsLE (H.tate d ⊗ Z) 0) :
    t.IsLE (H.homologyComplex P d) 0 :=
  htw _ (t.isLE_shift (H.obj P) (2 * d) (2 * d) 0)

/-- `T_Q̄(P) = 0` when `P♮` is in degrees `≥ 0` (so `T` is not `H^0` or `H^1`). -/
theorem isZero_tateModule_of_isGE (P : Over S) (d : ℕ) [t.IsGE (H.homologyComplex P d) 0] :
    IsZero (H.tateModule t P d).obj := by
  have : t.IsGE ((H.homologyComplex P d)⟦(-1 : ℤ)⟧) 1 := t.isGE_shift _ 0 (-1) 1
  exact (t.truncGE 0).map_isZero (t.isZero_truncLE_obj_of_isGE 0 1 (by lia) _)

/-- `T_Q̄(P) = 0` when `P♮` is in degrees `≤ -2` (so `T` is not `H^{-2}`). -/
theorem isZero_tateModule_of_isLE (P : Over S) (d : ℕ) [t.IsLE (H.homologyComplex P d) (-2)] :
    IsZero (H.tateModule t P d).obj := by
  have : t.IsLE ((H.homologyComplex P d)⟦(-1 : ℤ)⟧) (-1) := t.isLE_shift _ (-2) (-1) (-1)
  have : t.IsLE ((H.homologyComplex P d)⟦(-1 : ℤ)⟧) 0 := t.isLE_of_le _ (-1) 0
  have : t.IsLE ((t.truncLE 0).obj ((H.homologyComplex P d)⟦(-1 : ℤ)⟧)) (-1) :=
    t.isLE_of_iso (X := (H.homologyComplex P d)⟦(-1 : ℤ)⟧) (asIso ((t.truncLEι 0).app _)).symm (-1)
  exact t.isZero_truncGE_obj_of_isLE (-1) 0 (by lia) _

end TStructure

section ZerothHomology

open SchemeComponents

attribute [local instance] TrivialShift.hasShift TrivialShift.commShift

lemma zeroTwistIso_hom {C : Type u} [Category.{v} C] [MonoidalCategory C] (K : C) :
    (zeroTwistIso (T := fun _ => 𝟙_ C) (Iso.refl _) K).hom = (λ_ K).hom := by
  simp only [zeroTwistIso, Iso.trans_hom, tensorIso_hom, Iso.app_hom,
    TrivialShift.shiftFunctorZero'_hom_app, Iso.refl_hom]
  exact (congrArg (· ≫ (λ_ K).hom) (id_tensorHom_id _ _)).trans (Category.id_comp _)

lemma twistTensor_hom {C : Type u} [Category.{v} C] [MonoidalCategory C] (d : ℕ) (K L : C) :
    (twistTensor (fun _ => 𝟙_ C) d K L).hom = (α_ (𝟙_ C) K L).hom := by
  simp only [twistTensor, Iso.trans_hom, whiskerLeftIso_hom, Iso.app_hom,
    TrivialShift.commShiftIso_hom_app]
  exact (congrArg ((α_ (𝟙_ C) K L).hom ≫ ·) (MonoidalCategory.whiskerLeft_id _ _)).trans
    (Category.comp_id _)

lemma twistTwice_hom {C : Type u} [Category.{v} C] [MonoidalCategory C] (d e : ℕ) (K : C) :
    (twistTwice (T := fun _ => 𝟙_ C) (fun _ _ _ _ => (λ_ (𝟙_ C)).symm) d e K).hom =
      (λ_ (𝟙_ C ⊗ K)).inv := by
  simp only [twistTwice, Iso.trans_hom, whiskerLeftIso_hom, Iso.app_hom, tensorIso_hom,
    TrivialShift.commShiftIso_hom_app, TrivialShift.shiftFunctorAdd'_hom_app]
  change ((λ_ (𝟙_ C)).inv ⊗ₘ 𝟙 K) ≫ (α_ (𝟙_ C) (𝟙_ C) K).hom ≫ 𝟙_ C ◁ 𝟙 (𝟙_ C ⊗ K) = _
  monoidal

lemma comp_aux {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y Z : C} (f : X ⟶ Y)
    (g : Y ⟶ Z) : (λ_ X).hom ≫ f ≫ g = (λ_ (𝟙_ C ⊗ X)).inv ≫ 𝟙_ C ◁ ((λ_ X).hom ≫ f) ≫
      (λ_ Y).hom ≫ g := by
  simp

lemma whiskerRight_aux {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y Z V W : C}
    (e : V ≅ X ⊗ Z) (e' : W ≅ Y ⊗ Z) {g : V ⟶ W} {f : X ⟶ Y} (h : g ≫ e'.hom = e.hom ≫ f ▷ Z) :
    (α_ (𝟙_ C) X Z).hom ≫ 𝟙_ C ◁ e.inv ≫ (λ_ V).hom ≫ g = ((λ_ X).hom ≫ f) ▷ Z ≫ e'.inv := by
  rw [← cancel_mono e'.hom]
  simp [h]

/-- The part of degree `0` of the homology of schemes over an algebraically closed field. It has the
products of the cohomology with compact supports, but not its exact triangles. -/
def zerothHomology (k : Type) [Field k] [IsAlgClosed k] :
    CompactCohomology (Spec (.of k)) (ModuleCat.{0} ℚ) where
  obj := homology
  tate _ := 𝟙_ _
  kunneth X Y := prodIso X Y
  traceMap u _ _ := (λ_ _).hom ≫ push u
  unitIso := baseIso
  tateZero := Iso.refl _
  tateAdd _ _ _ _ := (λ_ _).symm
  traceMap_id X _ h := by
    rw [zeroTwistIso_hom, push_id]
    exact Category.comp_id (λ_ (homology X)).hom
  traceMap_comp u v d e hu hv huv := by
    rw [twistTwice_hom, push_comp]
    exact comp_aux (push u) (push v)
  traceMap_whiskerRight u d hu Z _ huZ := by
    rw [twistTensor_hom]
    exact whiskerRight_aux _ _ (push_whiskerRight u Z)
  traceMap_leftUnitor X _ h := by
    rw [zeroTwistIso_hom, ← push_leftUnitor]
    rfl
  traceMap_rightUnitor X _ h := by
    rw [zeroTwistIso_hom, ← push_rightUnitor]
    rfl
  traceMap_associator X Y Z _ _ _ h := by
    rw [zeroTwistIso_hom, ← push_associator]
    exact Category.assoc (λ_ _).hom (push (α_ X Y Z).hom) _
  isIso_traceMap p e he hp := by
    have := isIso_push_line p e he
    exact inferInstanceAs (IsIso ((λ_ _).hom ≫ push p))
  nonempty_isColimit i j h hi hj := by
    obtain ⟨hc⟩ := nonempty_isColimit_push i j h
    exact ⟨BinaryCofan.isColimitCompRightIso _ (λ_ (homology _)).hom
      (BinaryCofan.isColimitCompLeftIso _ (λ_ (homology _)).hom hc)⟩

variable {k : Type} [Field k] [IsAlgClosed k]

open scoped TensorProduct in
/-- The cap product of the component of `p` with the component of `m` is that of `p · m`. -/
theorem zerothHomology_capProduct {P M : Over (Spec (.of k))} [IsSeparatedFiniteType P]
    [IsSeparatedFiniteType M] (d : ℕ) (act : P ⊗ M ⟶ M)
    (h : SmoothOfRelativeDimension d act.left) (c : _root_.ConnectedComponents (P ⊗ M).left) :
    (zerothHomology k).capProduct d act h
      (((1 : ℚ) ⊗ₜ[ℚ] cls (X := P) (map (pullback.fst P.hom M.hom) c)) ⊗ₜ[ℚ]
        cls (X := M) (map (pullback.snd P.hom M.hom) c)) = cls (map act.left c) := by
  have h₁ : (zerothHomology k).capProduct d act h = (α_ (𝟙_ _) (homology P) (homology M)).hom ≫
      𝟙_ _ ◁ (prodIso P M).inv ≫ (λ_ (homology (P ⊗ M))).hom ≫ push act := by
    rw [capProduct]
    exact congrArg (· ≫ _) (twistTensor_hom _ _ _)
  have h₂ : (prodIso P M).inv (cls (X := P) (map (pullback.fst P.hom M.hom) c) ⊗ₜ[ℚ]
      cls (X := M) (map (pullback.snd P.hom M.hom) c)) = cls c := by
    rw [← prodIso_hom]
    exact Iso.hom_inv_id_apply _ _
  rw [h₁]
  exact (congrArg (fun x => push act ((1 : ℚ) • x)) h₂).trans (by rw [one_smul, push_cls])

open scoped TensorProduct in
/-- The Pontryagin product is that of the group algebra of the group of components. -/
theorem zerothHomology_pontryaginProduct {P : Over (Spec (.of k))} [IsSeparatedFiniteType P]
    [MonObj P] (d : ℕ) (h : SmoothOfRelativeDimension d (MonObj.mul : P ⊗ P ⟶ P).left)
    (c : _root_.ConnectedComponents (P ⊗ P).left) :
    (zerothHomology k).pontryaginProduct P d h
      (((1 : ℚ) ⊗ₜ[ℚ] cls (X := P) (map (pullback.fst P.hom P.hom) c)) ⊗ₜ[ℚ]
        ((1 : ℚ) ⊗ₜ[ℚ] cls (X := P) (map (pullback.snd P.hom P.hom) c))) =
      (1 : ℚ) ⊗ₜ[ℚ] cls (X := P) (map (MonObj.mul : P ⊗ P ⟶ P).left c) :=
  congrArg ((1 : ℚ) ⊗ₜ[ℚ] ·) (zerothHomology_capProduct d MonObj.mul h c)

end ZerothHomology

end AlgebraicGeometry.CompactCohomology

namespace CategoryTheory.Triangulated.TStructure

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  [∀ A : C, (tensorLeft A).CommShift ℤ] (t : TStructure C)

/-- On `ᵖH^n(T ⊗ ᵖτ≤n K)` the cap product is `ᵖH^n` of `T ⊗ ᵖτ≤n K → T ⊗ K → K[-1]`. -/
theorem map_comp_capHomology {T K : C} (ψ : T ⊗ K ⟶ K⟦(-1 : ℤ)⟧) (n : ℤ)
    [IsIso ((t.truncGELE 0 0).map (T ◁ (t.truncGEπ 0).app ((t.truncLE 0).obj (K⟦n⟧))))] :
    (t.truncGELE 0 0).map (T ◁ (t.truncGEπ 0).app ((t.truncLE 0).obj (K⟦n⟧))) ≫
      t.capHomology ψ n = (t.truncGELE 0 0).map (T ◁ (t.truncLEι 0).app (K⟦n⟧) ≫
        ((tensorLeft T).commShiftIso n).hom.app K ≫ ψ⟦n⟧' ≫
          (shiftFunctorAdd' C (-1) n (n - 1) (by lia)).inv.app K) := by
  rw [capHomology, IsIso.hom_inv_id_assoc]

/-- The cap product of `ψ = 0` is `0`. -/
theorem capHomology_zero {T K : C} (n : ℤ)
    [IsIso ((t.truncGELE 0 0).map (T ◁ (t.truncGEπ 0).app ((t.truncLE 0).obj (K⟦n⟧))))] :
    t.capHomology (0 : T ⊗ K ⟶ K⟦(-1 : ℤ)⟧) n = 0 := by
  simp [capHomology]

/-- Characterisation 1 of §7.4.6: if `T ⊗ −` is triangulated and preserves every `t.le m` (the
source's `T` in degree `0`), the hypothesis of `capHomology` holds: `ᵖH^0` of
`T ⊗ (ᵖτ≤0 K[n] → ᵖH^n K)` is an isomorphism. -/
theorem isIso_truncGELE_map_whiskerLeft_truncGEπ [IsTriangulated C] {T : C}
    [(tensorLeft T).IsTriangulated] (hT : ∀ (m : ℤ) (X : C), t.IsLE X m → t.IsLE (T ⊗ X) m)
    (K : C) (n : ℤ) :
    IsIso ((t.truncGELE 0 0).map (T ◁ (t.truncGEπ 0).app ((t.truncLE 0).obj (K⟦n⟧)))) := by
  set Y := (t.truncLE 0).obj (K⟦n⟧)
  have h₁ : IsIso ((t.truncGE 0).map (T ◁ (t.truncGEπ 0).app Y)) :=
    t.isIso₂_truncGE_map_of_isLE _ ((tensorLeft T).map_distinguished _
      (t.triangleLTGE_distinguished 0 Y)) (-1) 0 (by lia)
      (hT (-1) _ (t.isLE_truncLT_obj Y 0 (-1)))
  have : t.IsLE (T ⊗ Y) 0 := hT 0 _ inferInstance
  have : t.IsLE (T ⊗ (t.truncGE 0).obj Y) 0 := hT 0 _ inferInstance
  have : IsIso ((t.truncLEι 0).app (T ⊗ Y)) := inferInstance
  have : IsIso ((t.truncLEι 0).app (T ⊗ (t.truncGE 0).obj Y)) := inferInstance
  have e : (t.truncLE 0).map (T ◁ (t.truncGEπ 0).app Y) = (t.truncLEι 0).app (T ⊗ Y) ≫
      (T ◁ (t.truncGEπ 0).app Y) ≫ inv ((t.truncLEι 0).app (T ⊗ (t.truncGE 0).obj Y)) := by
    rw [← cancel_mono ((t.truncLEι 0).app (T ⊗ (t.truncGE 0).obj Y))]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact (t.truncLEι 0).naturality _
  change IsIso ((t.truncGE 0).map ((t.truncLE 0).map _))
  rw [e, Functor.map_comp, Functor.map_comp]
  infer_instance

/-- Under the hypotheses of `isIso_truncGELE_map_whiskerLeft_truncGEπ`, `capHomology ψ n` is the
only map whose composite with `ᵖH^0(T ◁ (ᵖτ≤0 K[n] → ᵖH^n K))` is `ᵖH^0` of
`T ⊗ ᵖτ≤n K → T ⊗ K → K[-1]`: the source's definition through the isomorphism. -/
theorem eq_capHomology_of_isLE [IsTriangulated C] {T K : C} [(tensorLeft T).IsTriangulated]
    (hT : ∀ (m : ℤ) (X : C), t.IsLE X m → t.IsLE (T ⊗ X) m) (ψ : T ⊗ K ⟶ K⟦(-1 : ℤ)⟧) (n : ℤ)
    (h : (t.truncGELE 0 0).obj (T ⊗ (t.truncGELE 0 0).obj (K⟦n⟧)) ⟶
      (t.truncGELE 0 0).obj (K⟦n - 1⟧))
    (hh : (t.truncGELE 0 0).map (T ◁ (t.truncGEπ 0).app ((t.truncLE 0).obj (K⟦n⟧))) ≫ h =
      (t.truncGELE 0 0).map (T ◁ (t.truncLEι 0).app (K⟦n⟧) ≫
        ((tensorLeft T).commShiftIso n).hom.app K ≫ ψ⟦n⟧' ≫
          (shiftFunctorAdd' C (-1) n (n - 1) (by lia)).inv.app K)) :
    haveI := t.isIso_truncGELE_map_whiskerLeft_truncGEπ hT K n
    h = t.capHomology ψ n := by
  have := t.isIso_truncGELE_map_whiskerLeft_truncGEπ hT K n
  exact (cancel_epi _).1 (hh.trans (t.map_comp_capHomology ψ n).symm)

end CategoryTheory.Triangulated.TStructure

namespace CategoryTheory.Pseudofunctor.SupportDecomposition

variable {D : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{v, w}} {S : Scheme.{u}}
  [Preadditive (D.obj ⟨op S⟩)] [HasZeroObject (D.obj ⟨op S⟩)] [HasShift (D.obj ⟨op S⟩) ℤ]
  [∀ n : ℤ, (shiftFunctor (D.obj ⟨op S⟩) n).Additive] [Pretriangulated (D.obj ⟨op S⟩)]
  [IsTriangulated (D.obj ⟨op S⟩)] {t : Triangulated.TStructure (D.obj ⟨op S⟩)}
  {K : D.obj ⟨op S⟩} (A : D.SupportDecomposition t K)

/-- The diagonal component, included back into `ᵖH^{n-1} K`, is the `(α, α)` entry of `c`. -/
theorem diagonalCapProduct_comp [MonoidalCategory (D.obj ⟨op S⟩)] (T : D.obj ⟨op S⟩) {n : ℤ}
    (c : (t.truncGELE 0 0).obj (T ⊗ ((t.homology n).obj K).obj) ⟶
      ((t.homology (n - 1)).obj K).obj) (α : A.ι) :
    A.diagonalCapProduct T c α ≫ t.heart.ι.map ((A.bicone (n - 1)).ι α ≫ (A.ptIso (n - 1)).hom) =
      (t.truncGELE 0 0).map (T ◁ t.heart.ι.map ((A.bicone n).ι α ≫ (A.ptIso n).hom)) ≫ c ≫
        t.heart.ι.map ((A.ptIso (n - 1)).inv ≫ (A.bicone (n - 1)).π α ≫
          (A.bicone (n - 1)).ι α ≫ (A.ptIso (n - 1)).hom) := by
  simp only [diagonalCapProduct, Category.assoc, ← Functor.map_comp]

/-- The diagonal component of the zero map is zero. -/
theorem diagonalCapProduct_zero [MonoidalCategory (D.obj ⟨op S⟩)] (T : D.obj ⟨op S⟩) {n : ℤ}
    (α : A.ι) : A.diagonalCapProduct T (n := n) 0 α = 0 := by
  simp [diagonalCapProduct]

/-- Characterisation 1 of §7.4.7: the diagonal component and the off-diagonal components
`ᵖH^0(T ⊗ K^n_α) → K^{n-1}_β` (`β ≠ α`), each followed by the inclusion of `K^{n-1}_β` into
`ᵖH^{n-1} K`, sum to `c` restricted to `K^n_α` (`(A.isBilimit (n-1)).total`). -/
theorem diagonalCapProduct_add_sum_erase [MonoidalCategory (D.obj ⟨op S⟩)] [DecidableEq A.ι]
    (T : D.obj ⟨op S⟩) {n : ℤ} (c : (t.truncGELE 0 0).obj (T ⊗ ((t.homology n).obj K).obj) ⟶
      ((t.homology (n - 1)).obj K).obj) (α : A.ι) :
    (A.diagonalCapProduct T c α ≫ t.heart.ι.map ((A.bicone (n - 1)).ι α ≫ (A.ptIso (n - 1)).hom) :
      (t.truncGELE 0 0).obj (T ⊗ t.heart.ι.obj (A.piece α n)) ⟶
        t.heart.ι.obj ((t.homology (n - 1)).obj K)) +
      ∑ β ∈ Finset.univ.erase α,
        (t.truncGELE 0 0).map (T ◁ t.heart.ι.map ((A.bicone n).ι α ≫ (A.ptIso n).hom)) ≫ c ≫
          t.heart.ι.map ((A.ptIso (n - 1)).inv ≫ (A.bicone (n - 1)).π β ≫
            (A.bicone (n - 1)).ι β ≫ (A.ptIso (n - 1)).hom) =
      (t.truncGELE 0 0).map (T ◁ t.heart.ι.map ((A.bicone n).ι α ≫ (A.ptIso n).hom)) ≫ c := by
  have key : ∀ β, (A.ptIso (n - 1)).inv ≫ (A.bicone (n - 1)).π β ≫ (A.bicone (n - 1)).ι β ≫
      (A.ptIso (n - 1)).hom = (A.ptIso (n - 1)).inv ≫ ((A.bicone (n - 1)).π β ≫
        (A.bicone (n - 1)).ι β) ≫ (A.ptIso (n - 1)).hom := fun β => by
    simp only [Category.assoc]
  have hsum : ∑ β, ((A.ptIso (n - 1)).inv ≫ (A.bicone (n - 1)).π β ≫
      (A.bicone (n - 1)).ι β ≫ (A.ptIso (n - 1)).hom) = 𝟙 _ := by
    simp only [key, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      IsBilimit.total (A.isBilimit (n - 1)), Category.id_comp, Iso.inv_hom_id]
  rw [diagonalCapProduct_comp]
  refine (Finset.add_sum_erase Finset.univ (fun β =>
    (t.truncGELE 0 0).map (T ◁ t.heart.ι.map ((A.bicone n).ι α ≫ (A.ptIso n).hom)) ≫ c ≫
      t.heart.ι.map ((A.ptIso (n - 1)).inv ≫ (A.bicone (n - 1)).π β ≫
        (A.bicone (n - 1)).ι β ≫ (A.ptIso (n - 1)).hom)) (Finset.mem_univ α)).trans ?_
  rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, ← Functor.map_sum, hsum,
    CategoryTheory.Functor.map_id]
  erw [Category.comp_id]

end CategoryTheory.Pseudofunctor.SupportDecomposition

namespace ComplementaryLemmas

open TopologicalSpace

section Stratum

variable {S : Scheme.{u}} (U : S.Opens) (Z : Set S)

instance : IsReduced (reducedStratum U Z).left := Scheme.isReduced_subscheme_vanishingIdeal _

instance : IsImmersion (reducedStratum U Z).hom :=
  inferInstanceAs (IsImmersion ((Scheme.IdealSheafData.vanishingIdeal _).subschemeι ≫ U.ι))

variable {U Z}

/-- The reduced stratum is the locally closed subset `U ∩ Z`. -/
theorem range_reducedStratum (hZ : IsClosed Z) :
    Set.range (reducedStratum U Z).hom = (U : Set S) ∩ Z := by
  have h : closure (U.ι ⁻¹' Z) = U.ι ⁻¹' Z := (hZ.preimage U.ι.continuous).closure_eq
  change Set.range ((Scheme.IdealSheafData.vanishingIdeal _).subschemeι ≫ U.ι) = _
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  change U.ι '' closure (U.ι ⁻¹' Z) = _
  rw [h, Set.image_preimage_eq_inter_range, U.range_ι, Set.inter_comm]

/-- A morphism from a reduced scheme into `U ∩ Z` comes from one into the reduced stratum. -/
theorem exists_comp_reducedStratum_eq {T : Scheme.{u}} [IsReduced T] (f : T ⟶ S)
    (h : Set.range f ⊆ (U : Set S) ∩ Z) :
    ∃ g : T ⟶ (reducedStratum U Z).left, g ≫ (reducedStratum U Z).hom = f := by
  have hU : Set.range f ⊆ Set.range U.ι := U.range_ι ▸ h.trans Set.inter_subset_left
  have hk := ReducedSubscheme.vanishingIdeal_le_ker (IsOpenImmersion.lift U.ι f hU)
    (.closure (U.ι ⁻¹' Z)) (by
      rintro _ ⟨t, rfl⟩
      refine subset_closure ?_
      change U.ι (IsOpenImmersion.lift U.ι f hU t) ∈ Z
      rw [← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac]
      exact (h ⟨t, rfl⟩).2)
  let i := (Scheme.IdealSheafData.vanishingIdeal (.closure (U.ι ⁻¹' Z))).subschemeι
  have hi : i.ker ≤ _ := (Scheme.IdealSheafData.ker_subschemeι _).trans_le hk
  let g := IsClosedImmersion.lift i _ hi
  have hg : g ≫ i ≫ U.ι = f := by
    rw [IsClosedImmersion.lift_fac_assoc, IsOpenImmersion.lift_fac]
  exact ⟨g, hg⟩

/-- On all of a reduced scheme `S` the reduced stratum is `S`. -/
theorem isIso_reducedStratum_top [IsReduced S] :
    IsIso (reducedStratum (⊤ : S.Opens) Set.univ).hom := by
  obtain ⟨g, hg⟩ := exists_comp_reducedStratum_eq (U := (⊤ : S.Opens)) (Z := Set.univ) (𝟙 S)
    fun _ _ => ⟨trivial, trivial⟩
  exact ⟨g, by rw [← cancel_mono (reducedStratum (⊤ : S.Opens) Set.univ).hom, Category.assoc, hg,
    Category.comp_id, Category.id_comp], hg⟩

end Stratum

section Devissage

open CartesianMonoidalCategory GroupDevissage MonObj
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open NT.Witnesses.AlgebraicGeometry.Group.Fppf.Basic (isExtension_lift_snd)
open scoped Obj

variable {V : Scheme.{u}} {P : CommGrp (Over V)} {ℓ : ℕ} [Fact ℓ.Prime]

section BaseChange

variable {T : Scheme.{u}} (f : T ⟶ V)

instance [IsAbelianScheme P.X] : IsAbelianScheme ((Over.pullback f).mapCommGrp.obj P).X :=
  AbelianReduction.isAbelianScheme_pullback f P.X

instance [IsAffineHom P.X.hom] : IsAffineHom ((Over.pullback f).mapCommGrp.obj P).X.hom :=
  MorphismProperty.of_isPullback (P := @IsAffineHom) (.of_hasPullback P.X.hom f) ‹_›

instance [Smooth P.X.hom] : Smooth ((Over.pullback f).mapCommGrp.obj P).X.hom :=
  inferInstanceAs (Smooth (pullback.snd P.X.hom f))

instance [GeometricallyConnected P.X.hom] :
    GeometricallyConnected ((Over.pullback f).mapCommGrp.obj P).X.hom :=
  inferInstanceAs (GeometricallyConnected (pullback.snd P.X.hom f))

end BaseChange

/-- The Tate module of a group scheme without `ℓ`-torsion is pure of every weight. -/
theorem hasPureTateModule_of_pow_eq_one (h : ∀ (U : Over V) (x : U ⟶ P.X), x ^ ℓ = 1 → x = 1)
    (w : ℤ) : HasPureTateModule P ℓ w :=
  ⟨isLisseEllAdic_of_pow_eq_one P ℓ h, fun _ _ _ x =>
    exists_isPureOfWeight _ ℓ (eq_one_of_pow_eq_one_pullback P ℓ h x) w⟩

/-- The Tate module of the multiplicative group is a local system, pure of weight `-2`. -/
theorem hasPureTateModule_of_unitPoints {k : Type u} [Field k] (hℓ : (ℓ : k) ≠ 0)
    (s : V ⟶ Spec (.of k)) (χ : UnitPoints P) (h : IsFiniteEtaleCover (mulBy P ℓ).left) :
    HasPureTateModule P ℓ (-2) := by
  refine ⟨isLisseEllAdic_of_mulBy h, fun F _ _ x =>
    ((χ.pullback x).exists_isPureOfWeight_iff ℓ ?_ _).2 rfl⟩
  rw [← map_natCast (Spec.preimage (x ≫ s)).hom]
  exact (map_ne_zero _).2 hℓ

/-- It has no other weight. -/
theorem hasPureTateModule_multiplicativeGroup_iff (k : Type u) [Field k] [Fintype k]
    (hℓ : (ℓ : k) ≠ 0) (w : ℤ) : HasPureTateModule (.mk (multiplicativeGroup k)) ℓ w ↔ w = -2 :=
  ⟨fun h => (((gmPoints k).pullback _).exists_isPureOfWeight_iff ℓ hℓ w).1 (h.2 k (𝟙 _)), fun h =>
    h ▸ hasPureTateModule_of_unitPoints hℓ (𝟙 _) (gmPoints k) (isFiniteEtaleCover_mulBy_gm hℓ)⟩

/-- An extension of an abelian scheme by an affine group as in the definition is a dévissage. -/
def GroupDevissage.ofExtension {R A : CommGrp (Over V)} (i : R ⟶ P) (q : P ⟶ A)
    (h : GroupScheme.IsExtension i.hom.hom.hom q.hom.hom.hom) [IsAffineHom R.X.hom]
    [Smooth R.X.hom] [GeometricallyConnected R.X.hom] [IsAbelianScheme A.X]
    (hR : HasPureTateModule ((Over.pullback (𝟙 V)).mapCommGrp.obj R) ℓ (-2)) :
    GroupDevissage P ℓ where
  cover := V
  toBase := 𝟙 V
  isFinite_toBase := inferInstance
  universallyInjective_toBase := inferInstance
  surjective_toBase := inferInstance
  affinePart := (Over.pullback (𝟙 V)).mapCommGrp.obj R
  abelianPart := (Over.pullback (𝟙 V)).mapCommGrp.obj A
  incl := ((Over.pullback (𝟙 V)).mapCommGrp.map i).hom.hom.hom
  proj := ((Over.pullback (𝟙 V)).mapCommGrp.map q).hom.hom.hom
  isExtension := isExtension_pullback h _
  isAffineHom_affinePart := inferInstance
  smooth_affinePart := inferInstance
  geometricallyConnected_affinePart := inferInstance
  isAbelianScheme_abelianPart := inferInstance
  hasPureTateModule_affinePart := hR

/-- An abelian scheme is its own abelian part. -/
def abelianDevissage [IsAbelianScheme P.X] : GroupDevissage P ℓ :=
  have : IsAffineHom (CommGrp.trivial (Over V)).X.hom := inferInstanceAs (IsAffineHom (𝟙 V))
  have : Smooth (CommGrp.trivial (Over V)).X.hom := inferInstanceAs (Smooth (𝟙 V))
  have : GeometricallyConnected (CommGrp.trivial (Over V)).X.hom := geometricallyConnected_id V
  .ofExtension default (𝟙 P) (isExtension_one P.X)
    (hasPureTateModule_of_pow_eq_one (eq_one_of_pow_eq_one_pullback (.trivial _) ℓ
      (fun _ (x : _ ⟶ 𝟙_ (Over V)) _ => toUnit_unique x _) _) _)

/-- The product of the multiplicative group and an abelian scheme, after base changes. -/
def torusDevissage {k : Type u} [Field k] (hℓ : (ℓ : k) ≠ 0) (A : CommGrp (Over (Spec (.of k))))
    [IsAbelianScheme A.X] {S : Scheme.{u}} (f : S ⟶ Spec (.of k)) (g : V ⟶ S) :
    GroupDevissage ((Over.pullback g).mapCommGrp.obj ((Over.pullback f).mapCommGrp.obj
      (.mk (multiplicativeGroup k ⊗ A.X)))) ℓ :=
  have : GeometricallyConnected (CommGrp.mk (multiplicativeGroup k)).X.hom :=
    geometricallyConnected_multiplicativeGroup k
  let i : CommGrp.mk (multiplicativeGroup k) ⟶ .mk (multiplicativeGroup k ⊗ A.X) :=
    InducedCategory.homMk (Grp.ofHom (lift (𝟙 _) (toUnit _ ≫ η)))
  let q : .mk (multiplicativeGroup k ⊗ A.X) ⟶ A := InducedCategory.homMk (Grp.ofHom (snd _ _))
  .ofExtension ((Over.pullback g).mapCommGrp.map ((Over.pullback f).mapCommGrp.map i))
    ((Over.pullback g).mapCommGrp.map ((Over.pullback f).mapCommGrp.map q))
    (isExtension_pullback (isExtension_pullback (isExtension_lift_snd _ A.X) f) g)
    (hasPureTateModule_of_unitPoints hℓ (g ≫ f)
      ((((gmPoints k).pullback f).pullback g).pullback (𝟙 V))
      (isFiniteEtaleCover_mulBy_pullback (isFiniteEtaleCover_mulBy_pullback
        (isFiniteEtaleCover_mulBy_pullback (isFiniteEtaleCover_mulBy_gm hℓ) f) g) _))

/-- The base change `V' → V` of a dévissage is a homeomorphism. -/
theorem GroupDevissage.isHomeomorph_toBase (D : GroupDevissage P ℓ) : IsHomeomorph D.toBase := by
  have := D.isFinite_toBase
  have := D.universallyInjective_toBase
  have := D.surjective_toBase
  exact isHomeomorph_iff_continuous_isClosedMap_bijective.2
    ⟨D.toBase.continuous, D.toBase.isClosedMap, D.toBase.injective, D.toBase.surjective⟩

/-- Over a point, a group scheme with a dévissage is connected. -/
theorem GroupDevissage.connectedSpace [Subsingleton V] [Nonempty V] (D : GroupDevissage P ℓ) :
    ConnectedSpace P.X.left := by
  have : Subsingleton D.cover := D.isHomeomorph_toBase.injective.subsingleton
  have : Nonempty D.cover := D.isHomeomorph_toBase.surjective.nonempty
  have := D.surjective_toBase
  have := D.geometricallyConnected_affinePart
  have := D.isAbelianScheme_abelianPart
  have := D.isMonHom_incl
  have := D.isMonHom_proj
  have := GroupDevissage.connectedSpace_of_isExtension D.isExtension
  have : ConnectedSpace (pullback P.X.hom D.toBase : Scheme.{u}) := this
  exact (pullback.fst P.X.hom D.toBase).surjective.connectedSpace
    (pullback.fst P.X.hom D.toBase).continuous

/-- A nontrivial constant group over a field has no dévissage. -/
theorem isEmpty_groupDevissage_constant [Subsingleton V] [Nonempty V] (A : Type u) [CommGroup A]
    [Finite A] [Nontrivial A] : IsEmpty (GroupDevissage (GroupScheme.constant V A) ℓ) :=
  ⟨fun D => not_subsingleton A
    (GroupDevissage.subsingleton_of_connectedSpace_constant V A D.connectedSpace)⟩

end Devissage

end ComplementaryLemmas

namespace CategoryTheory.Pseudofunctor.SupportDecomposition.DevissageOpen

universe v₁ u₁

open ComplementaryLemmas

variable {k : Type u} [Field k] [Fintype k] {E : Type w} [Field E] [CharZero E] [IsAlgClosed E]
  {H : FrobeniusCohomology.{v₁, u₁} k E} {S : Scheme.{u}}
  [Preadditive (H.formalism.sheaves.obj ⟨op S⟩)] [HasZeroObject (H.formalism.sheaves.obj ⟨op S⟩)]
  [HasShift (H.formalism.sheaves.obj ⟨op S⟩) ℤ]
  [∀ n : ℤ, (shiftFunctor (H.formalism.sheaves.obj ⟨op S⟩) n).Additive]
  [Pretriangulated (H.formalism.sheaves.obj ⟨op S⟩)]
  [IsTriangulated (H.formalism.sheaves.obj ⟨op S⟩)]
  {t : Triangulated.TStructure (H.formalism.sheaves.obj ⟨op S⟩)}
  {K : H.formalism.sheaves.obj ⟨op S⟩} {A : H.formalism.sheaves.SupportDecomposition t K}
  {s : S ⟶ Spec (.of k)} {P : CommGrp (Over S)} {ℓ : ℕ} [Fact ℓ.Prime] {α β : A.ι}

/-- `V_α` is never empty. -/
theorem nonempty (V : A.DevissageOpen s P ℓ α) : ((V.U : Set S) ∩ A.supp α).Nonempty := by
  rw [← range_reducedStratum (A.isClosed_supp α), Set.range_nonempty_iff_nonempty]
  by_contra h
  rw [not_nonempty_iff] at h
  have h' := V.topologicalKrullDim_eq
  have : IsEmpty (TopologicalSpace.IrreducibleCloseds (reducedStratum V.U (A.supp α)).left) :=
    ⟨fun Z => h.elim Z.isIrreducible.nonempty.some⟩
  exact absurd (Order.krullDim_eq_bot.symm.trans h') WithBot.bot_ne_coe

/-- The closure of `V_α` is `Z_α`. -/
theorem closure_inter_supp (V : A.DevissageOpen s P ℓ α) :
    closure ((V.U : Set S) ∩ A.supp α) = A.supp α :=
  (closure_minimal Set.inter_subset_right (A.isClosed_supp α)).antisymm V.subset_closure

/-- `V_α ∩ Z_β = ∅` unless `Z_α ⊆ Z_β`. -/
theorem inter_supp_eq_empty (V : A.DevissageOpen s P ℓ α) (hβ : ¬A.supp α ⊆ A.supp β) :
    (V.U : Set S) ∩ A.supp α ∩ A.supp β = ∅ :=
  Set.not_nonempty_iff_eq_empty.1 fun h => hβ (V.supp_subset β h)

/-- If `Z_α` meets a support that does not contain it, `U_α` is not all of `S`. -/
theorem U_ne_top (V : A.DevissageOpen s P ℓ α) (hβ : ¬A.supp α ⊆ A.supp β)
    (h : (A.supp α ∩ A.supp β).Nonempty) : V.U ≠ ⊤ := by
  intro hU
  have h' := V.inter_supp_eq_empty hβ
  rw [hU, TopologicalSpace.Opens.coe_top, Set.univ_inter] at h'
  exact h.ne_empty h'

end CategoryTheory.Pseudofunctor.SupportDecomposition.DevissageOpen

namespace ComplementaryLemmas

section Constant

open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open DerivedCoefficients Polynomial

attribute [local instance] HasDerivedCategory.standard TensorComplexes.derivedMonoidal

variable {k : Type u} [Field k] [Fintype k] (E : Type v) [Field E] [CharZero E] [IsAlgClosed E]

/-- In the constant formalism the perverse cohomology sheaves of the constant sheaf are, up to a
shift, local systems on every scheme. -/
theorem isLocalSystem_piece {V : Scheme.{u}} (s : V ⟶ Spec (.of k)) (d c n : ℤ) :
    IsLocalSystem (cohomology k E) s ((piece E d c n)⟦-d⟧) :=
  ⟨nonempty_hasRightDual E d c n, fun _ _ _ _ _ _ _ hi => subsingleton_stalk_shift E d c n k _ hi⟩

/-- They are pure if the constant sheaf is placed in degree `0`. -/
theorem isPointwisePure_piece {V : Scheme.{u}} (s : V ⟶ Spec (.of k)) (d n : ℤ) :
    IsPointwisePure (cohomology k E) s n (piece E d 0 n) := by
  intro F _ _ _ _ _ i α hα
  obtain ⟨rfl, h⟩ := eq_of_hasEigenvalue hα
  exact (isWeilNumber_one_iff Fintype.one_lt_card _).2 h

/-- The constant sheaf on a scheme of dimension `d`, with a group that has a dévissage. -/
def constantDevissageOpen {S : Scheme.{u}} (s : S ⟶ Spec (.of k)) {d : ℕ}
    (hd : topologicalKrullDim (reducedStratum (⊤ : S.Opens) Set.univ).left = d)
    {P : CommGrp (Over S)} {ℓ : ℕ} [Fact ℓ.Prime] (D : GroupDevissage
      ((Over.pullback (reducedStratum (⊤ : S.Opens) Set.univ).hom).mapCommGrp.obj P) ℓ) :
    (decomposition E d 0 k S).DevissageOpen s P ℓ () where
  U := ⊤
  subset_closure _ _ := subset_closure ⟨trivial, trivial⟩
  supp_subset _ _ := subset_rfl
  dim := d
  topologicalKrullDim_eq := hd
  isLocalSystem n := isLocalSystem_piece E _ d 0 n
  isPointwisePure n := isPointwisePure_piece E _ d n
  devissage := D

omit [Fintype k] in
/-- The affine line over `k` has dimension `1`. -/
theorem topologicalKrullDim_line :
    topologicalKrullDim (reducedStratum (⊤ : (Spec (.of k[X])).Opens) Set.univ).left = (1 : ℕ) := by
  have := isIso_reducedStratum_top (S := Spec (.of k[X]))
  rw [IsHomeomorph.topologicalKrullDim_eq _
    (reducedStratum (⊤ : (Spec (.of k[X])).Opens) Set.univ).hom.homeomorph.isHomeomorph]
  exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim k[X]).trans
    (IsPrincipalIdealRing.ringKrullDim_eq_one _ (Polynomial.not_isField k))

/-- The constant sheaf on the affine line, with the product of the multiplicative group and the
elliptic curve `y² = x³ - x`. -/
theorem exists_devissageOpen_line (h : (2 : k) ≠ 0) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) :
    ∃ A : CommGrp (Over (Spec (.of k))), IsAbelianScheme A.X ∧ SmoothOfRelativeDimension 1 A.X.hom ∧
      Nonempty ((decomposition E 1 0 k (Spec (.of k[X]))).DevissageOpen
        (Spec.map (CommRingCat.ofHom Polynomial.C))
        ((Over.pullback (Spec.map (CommRingCat.ofHom Polynomial.C))).mapCommGrp.obj
          (.mk (multiplicativeGroup k ⊗ A.X))) ℓ ()) := by
  have := AbelianReduction.isElliptic_cubic (IsUnit.mk0 (2 : k) h)
  obtain ⟨g, -, hA⟩ := AbelianReduction.exists_isAbelianScheme_curve (AbelianReduction.cubic k)
  have : GeometricallyIntegral
      (FurtherNotions.WeierstrassScheme.curve (AbelianReduction.cubic k)).hom :=
    FurtherNotions.WeierstrassScheme.geometricallyIntegral_structureMap _
  have := isCommMonObj_of_isProper_of_geometricallyIntegral
    (FurtherNotions.WeierstrassScheme.curve (AbelianReduction.cubic k))
  let A : CommGrp (Over (Spec (.of k))) :=
    .mk (FurtherNotions.WeierstrassScheme.curve (AbelianReduction.cubic k))
  have : IsAbelianScheme A.X := hA
  exact ⟨A, hA, FurtherNotions.WeierstrassScheme.smoothOfRelativeDimension_structureMap _,
    ⟨constantDevissageOpen E _ topologicalKrullDim_line (torusDevissage hℓ A _ _)⟩⟩

variable {E} in
/-- Over a point only the constant sheaf in degree `0` is pure, and only the usual t-structure has a
shift by the dimension. -/
theorem eq_zero_of_devissageOpen {d c : ℤ} {P : CommGrp (Over (Spec (.of k)))} {ℓ : ℕ}
    [Fact ℓ.Prime] (V : (decomposition E d c k (Spec (.of k))).DevissageOpen (𝟙 _) P ℓ ()) :
    d = 0 ∧ c = 0 := by
  obtain ⟨p, hp, -⟩ := V.nonempty
  obtain ⟨x, hx⟩ := exists_comp_reducedStratum_eq (U := V.U) (Z := Set.univ) (𝟙 (Spec (.of k)))
    fun q _ => ⟨Subsingleton.elim p q ▸ hp, trivial⟩
  have hx' : x ≫ (reducedStratum V.U Set.univ).hom ≫ 𝟙 _ =
      Spec.map (CommRingCat.ofHom (algebraMap k k)) := by
    rw [Category.comp_id, hx]
    exact (Spec.map_id _).symm
  constructor
  · have : Subsingleton (reducedStratum V.U Set.univ).left :=
      (reducedStratum V.U Set.univ).hom.injective.subsingleton
    have hd := V.topologicalKrullDim_eq.symm.trans_le
      (topologicalKrullDim_zero_of_discreteTopology (reducedStratum V.U Set.univ).left)
    have hd' : V.dim = 0 := Nat.le_zero.1 (by exact_mod_cast hd)
    by_contra h
    exact not_subsingleton_stalk_shift E d c k ⟨Module.finrank k k, Module.finrank_pos⟩
      (V.dim - d) V.dim (by lia) ((V.isLocalSystem (c + d)).2 k x hx' (V.dim - d) (by lia))
  · have h := V.isPointwisePure (c + d) k x hx' (-d) 1
      (hasEigenvalue_piece E d c k ⟨Module.finrank k k, Module.finrank_pos⟩)
    rw [isWeilNumber_one_iff Fintype.one_lt_card] at h
    lia

end Constant

end ComplementaryLemmas

namespace CategoryTheory

/-- For `i = id` (`i^* = i_* = 𝟭`, identity projection formula) the restriction is `c` itself. -/
theorem projectionFormulaRestriction_id {DU : Type*} [Category* DU] [MonoidalCategory DU]
    {T L L' : DU} (c : T ⊗ L ⟶ L') :
    projectionFormulaRestriction (𝟭 DU) (𝟭 DU) (Functor.leftUnitor _) (Iso.refl _) c = c := by
  simp [projectionFormulaRestriction]

/-- The restriction of the zero map is zero. -/
theorem projectionFormulaRestriction_zero {DU DV : Type*} [Category* DU] [Category* DV]
    [MonoidalCategory DU] [MonoidalCategory DV] [Preadditive DU] [Preadditive DV]
    (iUpperStar : DU ⥤ DV) [iUpperStar.PreservesZeroMorphisms] (iLowerStar : DV ⥤ DU)
    (counit : iLowerStar ⋙ iUpperStar ≅ 𝟭 DV) {T : DU} {L L' : DV}
    (proj : T ⊗ iLowerStar.obj L ≅ iLowerStar.obj (iUpperStar.obj T ⊗ L)) :
    projectionFormulaRestriction iUpperStar iLowerStar counit proj
      (0 : T ⊗ iLowerStar.obj L ⟶ iLowerStar.obj L') = 0 := by
  simp [projectionFormulaRestriction]

/-- Naturality in `L'` (§7.4.9): restricting `c ≫ i_*g` is restricting `c`, then `g`. -/
theorem projectionFormulaRestriction_comp_map {DU DV : Type*} [Category* DU] [Category* DV]
    [MonoidalCategory DU] [MonoidalCategory DV] (iUpperStar : DU ⥤ DV) (iLowerStar : DV ⥤ DU)
    (counit : iLowerStar ⋙ iUpperStar ≅ 𝟭 DV) {T : DU} {L L' L'' : DV}
    (proj : T ⊗ iLowerStar.obj L ≅ iLowerStar.obj (iUpperStar.obj T ⊗ L))
    (c : T ⊗ iLowerStar.obj L ⟶ iLowerStar.obj L') (g : L' ⟶ L'') :
    projectionFormulaRestriction iUpperStar iLowerStar counit proj (c ≫ iLowerStar.map g) =
      projectionFormulaRestriction iUpperStar iLowerStar counit proj c ≫ g := by
  have h := counit.hom.naturality g
  simp only [Functor.comp_map, Functor.id_map] at h
  simp only [projectionFormulaRestriction, Functor.map_comp, Category.assoc, h]

end CategoryTheory

end
