import Canon.ChainFactorization.FieldTheory
import Canon.Models.ChainFactorization.OddLineTheory
import Canon.Lemmas.ChainFactorization.ChangeOfBranes.Morphisms
import Canon.Lemmas.ChainFactorization.DerivedExtension.Transfer
import Canon.Lemmas.ChainFactorization.OnePointModules
import Canon.Lemmas.ChainFactorization.OnePointThickening
import Canon.Lemmas.ChainFactorization.Rescaling
import Canon.Lemmas.FurtherTheory.Costello.AlgebraModule
import Canon.Lemmas.FurtherTheory.Costello.ClosedPart
import Canon.Lemmas.FurtherTheory.Costello.HomotopyExtension
import Canon.Lemmas.FurtherTheory.Costello.UnitLaw
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.Localization.Construction

/-!
Tests of field theories, of their homotopy categories and of homotopy universality, on the dg
symmetric monoidal category with one object and morphisms `ℚ` in degree zero, and on the categories
of open and closed boundary types, where restriction has a left adjoint, theories with different
sets of branes are compared by restriction, and the morphisms out of the empty boundary type form a
symmetric monoidal functor that is no theory.
-/

namespace ChainFactorization.FieldTheorySanity

noncomputable section

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory
open ChainFactorization.OnePoint (idFunctor regular)
open scoped TensorProduct CategoryTheory.OddLineModel.OddPow

universe w v v'

/-- The regular theory. -/
def regularTheory : FieldTheory.{0, 0, 0, 0} ℚ OnePoint := ⟨regular, OnePoint.isHSplit_regular⟩

/-- The zero functor is a theory: no value is asked at a unit object. -/
def zeroTheory : FieldTheory.{0, 0, 0, 0} ℚ OnePoint := ⟨OnePoint.zero, OnePoint.isHSplit_zero⟩

/-- A theory may have no nonzero value. -/
theorem exists_theory_zero :
    ∃ Φ : FieldTheory.{0, 0, 0, 0} ℚ OnePoint, ∀ a, Subsingleton (Φ.functor.obj a) :=
  ⟨zeroTheory, fun _ => inferInstanceAs (Subsingleton PUnit)⟩

/-- A theory need not send the unit object to the ground ring, and the regular one does. -/
theorem exists_theory_not_unital :
    (∃ Φ : FieldTheory.{0, 0, 0, 0} ℚ OnePoint, ¬ HasUnitHomology Φ.functor OnePoint.pt) ∧
      ∃ Φ : FieldTheory.{0, 0, 0, 0} ℚ OnePoint, HasUnitHomology Φ.functor OnePoint.pt :=
  ⟨⟨zeroTheory, OnePoint.not_isUnital_zero⟩, ⟨regularTheory, OnePoint.isUnital_regular⟩⟩

/-- A symmetric monoidal functor that is not h-split is no theory. -/
theorem zeroPairing_no_theory :
    ¬ ∃ Φ : FieldTheory.{0, 0, 0, 0} ℚ OnePoint, Φ.functor = OnePoint.zeroPairing := by
  rintro ⟨⟨M, hM⟩, rfl⟩
  exact OnePoint.not_isHSplit_zeroPairing hM

/-- A commutative algebra is a symmetric monoidal functor on the one-object category.  That of
`ℚ × ℚ` is no theory: its comparison map, the multiplication, is surjective but not injective. -/
theorem prodAlgebra_no_theory :
    ¬ ∃ Φ : FieldTheory.{0, 0, 0, 0} ℚ OnePoint, Φ.functor = OnePoint.ofAlgebra (ℚ × ℚ) := by
  rintro ⟨⟨M, hM⟩, rfl⟩
  have h := ((OnePoint.isHSplit_ofAlgebra (ℚ × ℚ)).1 hM).1
  have e : (((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] ((0, 1) : ℚ × ℚ)) = 0 := h (by simp)
  have k := congrArg (TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.fst ℚ ℚ ℚ)
    (LinearMap.snd ℚ ℚ ℚ))) e
  simp at k

/-- Of two symmetric monoidal functors with a quasi-isomorphism between them either both are
theories or neither is. -/
theorem exists_theory_iff_of_quasiIso {K A : Type w} [Field K] [Category.{w} A] [Preadditive A]
    [Linear K A] [ChainDGCategory K A] [DGSymmetricMonoidalCategory K A]
    {M N : LeftModule.{w, w, w, w} K A} {φ : M ⟶ N} (hφ : quasiIso φ) :
    (∃ Φ : FieldTheory.{w, w, w, w} K A, Φ.functor = M) ↔
      ∃ Φ : FieldTheory.{w, w, w, w} K A, Φ.functor = N := by
  constructor
  · rintro ⟨Φ, rfl⟩
    exact ⟨⟨N, DerivedExtension.isHSplit_of_quasiIso' hφ Φ.property⟩, rfl⟩
  · rintro ⟨Φ, rfl⟩
    exact ⟨⟨M, DerivedExtension.isHSplit_of_quasiIso hφ Φ.property⟩, rfl⟩

/-- The endomorphism of the regular theory that is zero. -/
def zeroEnd : regularTheory ⟶ regularTheory :=
  ObjectProperty.homMk
    { app := fun _ => 0
      app_mem := fun _ => zero_mem _
      d_app := fun _ => by simp
      app_act := fun _ _ => by simp
      app_μ := fun _ _ => by simp }

/-- The identity is a quasi-isomorphism of theories, the zero endomorphism is none. -/
theorem theoryQuasiIso_id_and_not_zeroEnd :
    theoryQuasiIso ℚ OnePoint (𝟙 regularTheory) ∧ ¬ theoryQuasiIso ℚ OnePoint zeroEnd := by
  refine ⟨fun a => OnePoint.isHomologyIso_of_bijective Function.bijective_id, fun h => ?_⟩
  obtain ⟨y, hy⟩ := (h OnePoint.pt).2.1 (1 : ℚ) rfl ⟨(0 : ℚ), rfl⟩
  have hy : (0 : ℚ) = 1 := hy
  exact zero_ne_one hy

/-- The pairing of the restriction along the identity functor. -/
lemma restrict_idFunctor_μ (M : LeftModule.{0, 0, 0, 0} ℚ OnePoint) (X Y : OnePoint)
    (z : M.obj X ⊗[ℚ] M.obj Y) :
    ((restrict idFunctor).obj M).μ X Y z = M.μ X Y z :=
  M.act_id _

/-- Restriction along the identity functor is the identity of theories. -/
def restrictTheoryIdIso : restrictTheory idFunctor OnePoint.isHSplit_idFunctor ≅ 𝟭 _ :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk _
    { hom :=
        { app := fun a => LinearMap.id (R := ℚ) (M := M.obj.obj a)
          app_mem := fun h => h
          d_app := fun _ => rfl
          app_act := fun _ _ => rfl
          app_μ := fun _ _ => restrict_idFunctor_μ M.obj _ _ _ }
      inv :=
        { app := fun a => LinearMap.id (R := ℚ) (M := M.obj.obj a)
          app_mem := fun h => h
          d_app := fun _ => rfl
          app_act := fun _ _ => rfl
          app_μ := fun _ _ => (restrict_idFunctor_μ M.obj _ _ _).symm }
      hom_inv_id := LeftModule.Hom.ext rfl
      inv_hom_id := LeftModule.Hom.ext rfl })
    (fun _ => ObjectProperty.hom_ext _ (LeftModule.Hom.ext rfl))

/-- Restriction along the identity functor is the identity of the homotopy category. -/
def homotopyRestrictIdIso : homotopyRestrict idFunctor OnePoint.isHSplit_idFunctor ≅ 𝟭 _ :=
  let : Localization.Lifting (theoryQuasiIso ℚ OnePoint).Q (theoryQuasiIso ℚ OnePoint)
      (restrictTheory idFunctor OnePoint.isHSplit_idFunctor ⋙ (theoryQuasiIso ℚ OnePoint).Q)
      (homotopyRestrict idFunctor OnePoint.isHSplit_idFunctor) :=
    ⟨eqToIso (Localization.Construction.fac _ _)⟩
  let : Localization.Lifting (theoryQuasiIso ℚ OnePoint).Q (theoryQuasiIso ℚ OnePoint)
      (𝟭 _ ⋙ (theoryQuasiIso ℚ OnePoint).Q) (𝟭 (HomotopyCategory ℚ OnePoint)) :=
    ⟨(Functor.rightUnitor _).trans (Functor.leftUnitor _).symm⟩
  Localization.liftNatIso (theoryQuasiIso ℚ OnePoint).Q (theoryQuasiIso ℚ OnePoint)
    (restrictTheory idFunctor OnePoint.isHSplit_idFunctor ⋙ (theoryQuasiIso ℚ OnePoint).Q)
    (𝟭 _ ⋙ (theoryQuasiIso ℚ OnePoint).Q) _ _
    (Functor.isoWhiskerRight restrictTheoryIdIso _)

/-- From the zero theory to the regular one and back: the quasi-isomorphism property needs both
halves of the bijection on homology, and neither map has it. -/
theorem not_theoryQuasiIso_zeroTheory :
    (∀ φ : zeroTheory ⟶ regularTheory, ¬ theoryQuasiIso ℚ OnePoint φ) ∧
      ∀ φ : regularTheory ⟶ zeroTheory, ¬ theoryQuasiIso ℚ OnePoint φ := by
  refine ⟨fun φ h => ?_, fun φ h => ?_⟩
  · obtain ⟨x, -, y, hy⟩ := (h OnePoint.pt).2.2 (1 : ℚ) rfl
    have hx : φ.hom.app OnePoint.pt x = 0 := by
      rw [show x = 0 from Subsingleton.elim (α := PUnit) _ _, map_zero]
    rw [hx] at hy
    have hy' : (0 : ℚ) = 1 - 0 := hy
    norm_num at hy'
  · obtain ⟨y, hy⟩ := (h OnePoint.pt).2.1 (1 : ℚ) rfl ⟨0, Subsingleton.elim (α := PUnit) _ _⟩
    exact zero_ne_one (show (0 : ℚ) = 1 from hy)

/-- Quasi-isomorphisms of theories contain the isomorphisms and are closed under composition. -/
theorem theoryQuasiIso_iso_and_comp {Φ Ψ Θ : FieldTheory.{0, 0, 0, 0} ℚ OnePoint}
    (i : Φ ≅ Ψ) {φ : Φ ⟶ Ψ} {ψ : Ψ ⟶ Θ} (hφ : theoryQuasiIso ℚ OnePoint φ)
    (hψ : theoryQuasiIso ℚ OnePoint ψ) :
    theoryQuasiIso ℚ OnePoint i.hom ∧ theoryQuasiIso ℚ OnePoint (φ ≫ ψ) := by
  refine ⟨fun a => ⟨LinearMap.ext fun x => i.hom.hom.d_app x, fun x _ ⟨y, hy⟩ => ?_,
    fun z hz => ⟨i.inv.hom.app a z, ?_, 0, ?_⟩⟩, fun a => (hφ a).comp (hψ a)⟩
  · refine ⟨i.inv.hom.app a y, ?_⟩
    rw [← i.inv.hom.d_app, hy]
    exact congrArg (fun g : Φ ⟶ Φ => g.hom.app a x) i.hom_inv_id
  · rw [← i.inv.hom.d_app, hz, map_zero]
  · rw [map_zero]
    exact (sub_eq_zero.2 (congrArg (fun g : Ψ ⟶ Ψ => g.hom.app a z) i.inv_hom_id).symm).symm

/-- The map out of the zero theory. -/
def fromZero (Φ : FieldTheory.{0, 0, 0, 0} ℚ OnePoint) : zeroTheory ⟶ Φ :=
  ObjectProperty.homMk
    { app := fun _ => 0
      app_mem := fun _ => zero_mem _
      d_app := fun _ => by simp
      app_act := fun _ _ => by simp
      app_μ := fun _ _ => by simp }

/-- Out of the zero theory there is one morphism to each theory. -/
theorem eq_fromZero {Φ : FieldTheory.{0, 0, 0, 0} ℚ OnePoint} (g : zeroTheory ⟶ Φ) :
    g = fromZero Φ :=
  ObjectProperty.hom_ext _ (LeftModule.Hom.ext (funext fun a => LinearMap.ext fun x => by
    rw [show x = 0 from Subsingleton.elim (α := PUnit) _ _, map_zero, map_zero]))

/-- The zero theory stays initial in the homotopy category. -/
theorem subsingleton_hom_zeroTheory (Z : HomotopyCategory.{0, 0, 0, 0} ℚ OnePoint) :
    Subsingleton ((theoryQuasiIso ℚ OnePoint).Q.obj zeroTheory ⟶ Z) := by
  let W := theoryQuasiIso.{0, 0, 0, 0} ℚ OnePoint
  let τ : (Functor.const _).obj (W.Q.obj zeroTheory) ⟶ W.Q :=
    { app := fun Φ => W.Q.map (fromZero Φ)
      naturality := fun Φ Ψ g => by
        refine (Category.id_comp _).trans ?_
        exact (congrArg W.Q.map (eq_fromZero (fromZero Φ ≫ g)).symm).trans (W.Q.map_comp _ _) }
  let : Localization.Lifting W.Q W ((Functor.const _).obj (W.Q.obj zeroTheory))
      ((Functor.const _).obj (W.Q.obj zeroTheory)) := ⟨Iso.refl _⟩
  let T := Localization.liftNatTrans W.Q W ((Functor.const _).obj (W.Q.obj zeroTheory)) W.Q
    ((Functor.const _).obj (W.Q.obj zeroTheory)) (𝟭 _) τ
  have h0 : T.app (W.Q.obj zeroTheory) = 𝟙 (W.Q.obj zeroTheory) := by
    simp [T, τ, Localization.Lifting.iso, ← eq_fromZero (𝟙 zeroTheory)]
    rfl
  refine ⟨fun g g' => ?_⟩
  have e : ∀ k : W.Q.obj zeroTheory ⟶ Z, k = T.app Z := fun k => by
    have h := T.naturality k
    simp only [Functor.id_map, h0] at h
    simpa using h.symm
  rw [e g, e g']

/-- The homology of a theory at the unit object. -/
def totalHomology : FieldTheory.{0, 0, 0, 0} ℚ OnePoint ⥤ Type where
  obj M := LinearMap.ker (M.obj.d OnePoint.pt) ⧸
    (LinearMap.range (M.obj.d OnePoint.pt)).comap (LinearMap.ker (M.obj.d OnePoint.pt)).subtype
  map {M N} φ := ↾(Submodule.mapQ _ _ ((φ.hom.app OnePoint.pt).restrict (fun x hx => by
      simp only [LinearMap.mem_ker] at hx ⊢
      rw [← φ.hom.d_app, hx, map_zero])) (by
    rintro ⟨x, _⟩ ⟨y, hy⟩
    exact ⟨φ.hom.app OnePoint.pt y,
      (φ.hom.d_app y).symm.trans (congrArg (φ.hom.app OnePoint.pt) hy)⟩))
  map_id M := by
    ext x
    induction x using Submodule.Quotient.induction_on
    rfl
  map_comp φ ψ := by
    ext x
    induction x using Submodule.Quotient.induction_on
    rfl

/-- Quasi-isomorphisms are bijective on homology. -/
theorem isInvertedBy_totalHomology : (theoryQuasiIso ℚ OnePoint).IsInvertedBy totalHomology := by
  intro M N φ hφ
  rw [isIso_iff_bijective]
  obtain ⟨-, hi, hs⟩ := hφ OnePoint.pt
  constructor
  · intro x y h
    induction x using Submodule.Quotient.induction_on with
    | H x =>
    induction y using Submodule.Quotient.induction_on with
    | H y =>
    refine (Submodule.Quotient.eq _).2 ?_
    have h := (Submodule.Quotient.eq _).1 h
    exact hi _ (by simp [LinearMap.mem_ker.1 x.2, LinearMap.mem_ker.1 y.2])
      (by simpa using h)
  · intro z
    induction z using Submodule.Quotient.induction_on with
    | H z =>
    obtain ⟨x, hx, hz⟩ := hs z.1 z.2
    refine ⟨Submodule.Quotient.mk ⟨x, hx⟩, (Submodule.Quotient.eq _).2 ?_⟩
    have := neg_mem hz
    simpa using this

/-- The zero endomorphism of the regular theory stays different from the identity in the
homotopy category. -/
theorem map_zeroEnd_ne_id :
    (theoryQuasiIso ℚ OnePoint).Q.map zeroEnd ≠
      (theoryQuasiIso ℚ OnePoint).Q.map (𝟙 regularTheory) := by
  intro h
  have h' := congrArg (fun g => (Localization.Construction.lift totalHomology
    isInvertedBy_totalHomology).map g) h
  erw [Functor.congr_hom (Localization.Construction.fac totalHomology isInvertedBy_totalHomology)
    zeroEnd, Functor.congr_hom (Localization.Construction.fac totalHomology
    isInvertedBy_totalHomology) (𝟙 regularTheory)] at h'
  have h'' := congrArg (fun g => g (Submodule.Quotient.mk ⟨(1 : ℚ), rfl⟩)) h'
  change (totalHomology.map zeroEnd) _ = (totalHomology.map (𝟙 regularTheory)) _ at h''
  obtain ⟨y, hy⟩ := (Submodule.Quotient.eq _).1 h''
  have hy : (0 : ℚ) = 0 - 1 := hy
  norm_num at hy

/-- For the identity functor the identity unit is universal, the zero unit is not. -/
theorem isHomotopyInitial_id_and_not_zero :
    IsHomotopyInitial (f := idFunctor) (hf := OnePoint.isHSplit_idFunctor)
        (homotopyRestrictIdIso.inv.app ((theoryQuasiIso ℚ OnePoint).Q.obj regularTheory)) ∧
      ¬ IsHomotopyInitial (f := idFunctor) (hf := OnePoint.isHSplit_idFunctor)
        ((theoryQuasiIso ℚ OnePoint).Q.map zeroEnd ≫
          homotopyRestrictIdIso.inv.app ((theoryQuasiIso ℚ OnePoint).Q.obj regularTheory)) := by
  set η := homotopyRestrictIdIso
  have key : ∀ {X Y Z : HomotopyCategory.{0, 0, 0, 0} ℚ OnePoint} (u : X ⟶ Y) (g : Y ⟶ Z),
      (u ≫ η.inv.app Y) ≫ (homotopyRestrict idFunctor OnePoint.isHSplit_idFunctor).map g =
        (u ≫ g) ≫ η.inv.app Z := fun u g => by
    rw [Category.assoc, Category.assoc]
    exact congrArg (u ≫ ·) (η.inv.naturality g).symm
  have inv_map : ∀ {Y Z : HomotopyCategory.{0, 0, 0, 0} ℚ OnePoint} (g : Y ⟶ Z),
      η.inv.app Y ≫ (homotopyRestrict idFunctor OnePoint.isHSplit_idFunctor).map g ≫
        η.hom.app Z = g := by
    intro Y Z g
    erw [η.hom.naturality g]
    exact η.inv_hom_id_app_assoc _ g
  refine ⟨fun Z => ⟨fun g g' h => ?_, fun v => ⟨v ≫ η.hom.app Z, ?_⟩⟩, fun h => ?_⟩
  · have h' := congrArg (· ≫ η.hom.app Z) h
    simp only [Category.assoc] at h'
    exact (inv_map g).symm.trans (h'.trans (inv_map g'))
  · refine (cancel_mono (η.app Z).hom).1 ?_
    simp only [Category.assoc]
    exact inv_map _
  · refine map_zeroEnd_ne_id ((h ((theoryQuasiIso ℚ OnePoint).Q.obj regularTheory)).1 ?_)
    change (_ ≫ _) ≫ _ = (_ ≫ _) ≫ _
    rw [key, key, ← Functor.map_comp, ← Functor.map_comp, Category.comp_id]
    exact congrArg (· ≫ _) (congrArg _ (ObjectProperty.hom_ext _ (LeftModule.Hom.ext rfl)))

/-- The tensor powers of an odd line, a theory with several objects and a value in each degree:
its homology is the ground field at the zeroth object alone. -/
theorem exists_theory_powers :
    ∃ Φ : FieldTheory.{0, 0, 0, 0} ℚ CategoryTheory.OddLineModel.OddPow,
      Φ.functor = OddLineTheory.powers ∧
        HasUnitHomology Φ.functor ⟨0⟩ ∧ ¬ HasUnitHomology Φ.functor ⟨1⟩ :=
  ⟨⟨OddLineTheory.powers, OddLineTheory.isHSplit_powers⟩, rfl,
    (OddLineTheory.isUnital_powers_iff _).2 rfl,
    fun h => one_ne_zero ((OddLineTheory.isUnital_powers_iff _).1 h)⟩

/-- The regular theory thickened by a contractible ideal, a theory with a differential. -/
def thickTheory : FieldTheory.{0, 0, 0, 0} ℚ OnePoint := ⟨OnePoint.thick, OnePoint.isHSplit_thick⟩

/-- A theory need not be split: the comparison map of the thickened one is not bijective. -/
theorem exists_theory_not_split :
    ∃ Φ : FieldTheory.{0, 0, 0, 0} ℚ OnePoint,
      ¬ Function.Bijective (Φ.functor.μ OnePoint.pt OnePoint.pt) := by
  refine ⟨thickTheory, fun h => ?_⟩
  have key : OnePoint.tripleMul ((0, 0, 1) : OnePoint.Triple) ((0, 0, 1) : OnePoint.Triple) =
      0 := by
    ext <;> simp [OnePoint.tripleMul]
  have h0 : (((0, 0, 1) : OnePoint.Triple) ⊗ₜ[ℚ] ((0, 0, 1) : OnePoint.Triple)) = 0 :=
    h.1 (key.trans (map_zero _).symm)
  have h1 := congrArg (TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂
    ((LinearMap.snd ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ (ℚ × ℚ)))
    ((LinearMap.snd ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ (ℚ × ℚ))))) h0
  simp at h1

/-- The inclusion of the regular theory into the thickened one. -/
def inclusion : regularTheory ⟶ thickTheory := ObjectProperty.homMk OnePoint.inclusion

/-- A quasi-isomorphism of theories need not be bijective: the inclusion is one, it is no
isomorphism of theories, and it becomes one in the homotopy category. -/
theorem theoryQuasiIso_inclusion_and_not_isIso :
    theoryQuasiIso ℚ OnePoint inclusion ∧ ¬ IsIso inclusion ∧
      IsIso ((theoryQuasiIso ℚ OnePoint).Q.map inclusion) := by
  have hq : theoryQuasiIso ℚ OnePoint inclusion := OnePoint.quasiIso_inclusion
  refine ⟨hq, fun h => OnePoint.not_surjective_inclusion fun y => ?_,
    Localization.inverts (theoryQuasiIso ℚ OnePoint).Q (theoryQuasiIso ℚ OnePoint) _ hq⟩
  exact ⟨(inv inclusion).hom.app OnePoint.pt y,
    congrArg (fun g : thickTheory ⟶ thickTheory => g.hom.app OnePoint.pt y)
      (IsIso.inv_hom_id inclusion)⟩

/-- The existence of a map from `E` for each map into a restriction is not universality, and
neither is its uniqueness alone: the regular theory is not universal under the zero theory, nor
the zero theory under the regular one. -/
theorem not_isHomotopyInitial_zeroTheory :
    (∀ u, ¬ IsHomotopyInitial (f := idFunctor) (hf := OnePoint.isHSplit_idFunctor)
        (X := (theoryQuasiIso ℚ OnePoint).Q.obj zeroTheory)
        (Y := (theoryQuasiIso ℚ OnePoint).Q.obj regularTheory) u) ∧
      ∀ u, ¬ IsHomotopyInitial (f := idFunctor) (hf := OnePoint.isHSplit_idFunctor)
        (X := (theoryQuasiIso ℚ OnePoint).Q.obj regularTheory)
        (Y := (theoryQuasiIso ℚ OnePoint).Q.obj zeroTheory) u := by
  refine ⟨fun u h => map_zeroEnd_ne_id ((h _).1 ((subsingleton_hom_zeroTheory _).elim _ _)),
    fun u h => map_zeroEnd_ne_id ?_⟩
  set η := homotopyRestrictIdIso
  set Y := (theoryQuasiIso ℚ OnePoint).Q.obj regularTheory
  obtain ⟨g, hg⟩ := (h Y).2 ((theoryQuasiIso ℚ OnePoint).Q.map zeroEnd ≫ η.inv.app Y)
  obtain ⟨g', hg'⟩ := (h Y).2 ((theoryQuasiIso ℚ OnePoint).Q.map (𝟙 regularTheory) ≫ η.inv.app Y)
  rw [(subsingleton_hom_zeroTheory Y).elim g g'] at hg
  exact (cancel_mono (η.inv.app Y)).1 (hg.symm.trans hg')

/-- The objects of the homotopy category are the theories: none are identified, not even those
that become isomorphic. -/
theorem exists_bijective_homotopyCategory :
    ∃ i : FieldTheory.{0, 0, 0, 0} ℚ OnePoint → HomotopyCategory.{0, 0, 0, 0} ℚ OnePoint,
      Function.Bijective i :=
  ⟨_, (Localization.Construction.objEquiv (theoryQuasiIso ℚ OnePoint)).bijective⟩

/-- The homotopy category keeps two different endomorphisms of the regular theory. -/
theorem homotopyCategory_not_thin :
    ∃ (X : HomotopyCategory.{0, 0, 0, 0} ℚ OnePoint)
      (g g' : (HomotopyCategory.category ℚ OnePoint).Hom X X), g ≠ g' :=
  ⟨_, _, _, map_zeroEnd_ne_id⟩

section Doubling

/-- The functor of the one-object category to itself with comparison maps `2`. -/
def doubling : DGSymmetricMonoidalFunctor ℚ OnePoint OnePoint where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_mem h := h
  map_d _ := rfl
  μ _ _ := (2 : ℚ)
  μ_mem _ _ := ⟨OnePoint.mem_deg.2 (Or.inl rfl), rfl⟩
  μ_natural f g := (show ∀ a b : ℚ, a * b * 2 = 2 * (a * b) from fun a b => by ring) f g
  associativity _ _ _ := (show (2 : ℚ) * 1 * (2 * 1) = 1 * (1 * 2 * 2) by norm_num)
  symmetry _ _ := (show (1 : ℚ) * 2 = 2 * 1 by norm_num)

/-- The doubling functor is h-split: its comparison maps are invertible. -/
theorem isHSplit_doubling : doubling.IsHSplit := fun X Y => by
  let i : (⟨tensorObj (doubling.obj X) (doubling.obj Y)⟩ : ZeroCycleCategory OnePoint) ≅
      ⟨doubling.obj (tensorObj X Y)⟩ :=
    { hom := ⟨doubling.μ X Y, doubling.μ_mem X Y⟩
      inv := ⟨(1 / 2 : ℚ), OnePoint.mem_deg.2 (Or.inl rfl), rfl⟩
      hom_inv_id := by
        ext
        show (2 : ℚ) * (1 / 2) = 1
        norm_num
      inv_hom_id := by
        ext
        show (1 / 2 : ℚ) * 2 = 1
        norm_num }
  change IsIso ((Quotient.functor (zeroBoundaryRel OnePoint)).map i.hom)
  exact ((Quotient.functor (zeroBoundaryRel OnePoint)).mapIso i).isIso_hom

/-- Restriction along the doubling functor doubles the pairing. -/
lemma restrict_doubling_μ (M : LeftModule.{0, 0, 0, 0} ℚ OnePoint) (X Y : OnePoint)
    (z : M.obj X ⊗[ℚ] M.obj Y) :
    ((restrict doubling).obj M).μ X Y z = (2 : ℚ) • M.μ X Y z := by
  have h : doubling.μ X Y = (2 : ℚ) • 𝟙 (tensorObj X Y) := (mul_one (2 : ℚ)).symm
  show M.act (doubling.μ X Y) (M.μ X Y z) = _
  rw [h, map_smul, LinearMap.smul_apply, M.act_id]

/-- The pairing of two elements multiplied by `c`. -/
lemma μ_smul_smul (M : LeftModule.{0, 0, 0, 0} ℚ OnePoint) (X Y : OnePoint) (c : ℚ)
    (x : M.obj X) (y : M.obj Y) :
    M.μ X Y ((c • x) ⊗ₜ (c • y)) = c • c • M.μ X Y (x ⊗ₜ y) := by
  rw [TensorProduct.smul_tmul_smul, map_smul, smul_smul]

/-- Twice the doubled pairing is the pairing of the doubled elements. -/
lemma two_smul_restrict_μ (M : LeftModule.{0, 0, 0, 0} ℚ OnePoint) (X Y : OnePoint)
    (x : M.obj X) (y : M.obj Y) :
    (2 : ℚ) • ((restrict doubling).obj M).μ X Y (x ⊗ₜ y) =
      M.μ X Y (((2 : ℚ) • x) ⊗ₜ ((2 : ℚ) • y)) :=
  (congrArg ((2 : ℚ) • ·) (restrict_doubling_μ M X Y _)).trans (μ_smul_smul M X Y 2 x y).symm

/-- Half the pairing is the doubled pairing of the halved elements. -/
lemma half_smul_μ (M : LeftModule.{0, 0, 0, 0} ℚ OnePoint) (X Y : OnePoint)
    (x : M.obj X) (y : M.obj Y) :
    (1 / 2 : ℚ) • M.μ X Y (x ⊗ₜ y) =
      ((restrict doubling).obj M).μ X Y (((1 / 2 : ℚ) • x) ⊗ₜ ((1 / 2 : ℚ) • y)) :=
  ((congrArg ((2 : ℚ) • ·) (μ_smul_smul M X Y (1 / 2) x y)).trans
    ((show ∀ w : M.obj (tensorObj X Y), (2 : ℚ) • (1 / 2 : ℚ) • (1 / 2 : ℚ) • w =
        (1 / 2 : ℚ) • w from
      fun w => by rw [smul_smul, smul_smul]; norm_num) _)).symm.trans
    (restrict_doubling_μ M X Y _).symm

/-- Multiplication by `2` carries the restriction along the doubling functor to the identity. -/
def restrictTheoryDoublingIso : restrictTheory doubling isHSplit_doubling ≅ 𝟭 _ :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk _
    { hom :=
        { app := fun a => (2 : ℚ) • LinearMap.id (R := ℚ) (M := M.obj.obj a)
          app_mem := fun h => Submodule.smul_mem _ _ h
          d_app := fun x => (map_smul (M.obj.d _) (2 : ℚ) x).symm
          app_act := fun φ x => (map_smul (M.obj.act φ) (2 : ℚ) x).symm
          app_μ := fun x y => two_smul_restrict_μ M.obj _ _ x y }
      inv :=
        { app := fun a => (1 / 2 : ℚ) • LinearMap.id (R := ℚ) (M := M.obj.obj a)
          app_mem := fun h => Submodule.smul_mem _ _ h
          d_app := fun x => (map_smul (M.obj.d _) (1 / 2 : ℚ) x).symm
          app_act := fun φ x => (map_smul (M.obj.act φ) (1 / 2 : ℚ) x).symm
          app_μ := fun x y => half_smul_μ M.obj _ _ x y }
      hom_inv_id := LeftModule.Hom.ext (funext fun a => LinearMap.ext fun x => by
        show (1 / 2 : ℚ) • (2 : ℚ) • x = x
        rw [smul_smul]
        norm_num)
      inv_hom_id := LeftModule.Hom.ext (funext fun a => LinearMap.ext fun x => by
        show (2 : ℚ) • (1 / 2 : ℚ) • x = x
        rw [smul_smul]
        norm_num) })
    (fun φ => ObjectProperty.hom_ext _ (LeftModule.Hom.ext (funext fun a => LinearMap.ext fun x =>
      (map_smul (φ.hom.app a) (2 : ℚ) x).symm)))

/-- Along a functor other than the identity too a unit can be universal: the regular theory is
the universal theory under itself along the doubling functor, by the unit `1 / 2`. -/
theorem isHomotopyInitial_doubling :
    IsHomotopyInitial (f := doubling) (hf := isHSplit_doubling)
      (Y := (theoryQuasiIso ℚ OnePoint).Q.obj regularTheory)
      ((theoryQuasiIso ℚ OnePoint).Q.map (restrictTheoryDoublingIso.inv.app regularTheory)) := by
  let : Localization.Lifting (theoryQuasiIso ℚ OnePoint).Q (theoryQuasiIso ℚ OnePoint)
      (restrictTheory doubling isHSplit_doubling ⋙ (theoryQuasiIso ℚ OnePoint).Q)
      (homotopyRestrict doubling isHSplit_doubling) :=
    ⟨eqToIso (Localization.Construction.fac _ _)⟩
  let : Localization.Lifting (theoryQuasiIso ℚ OnePoint).Q (theoryQuasiIso ℚ OnePoint)
      (𝟭 _ ⋙ (theoryQuasiIso ℚ OnePoint).Q) (𝟭 (HomotopyCategory ℚ OnePoint)) :=
    ⟨(Functor.rightUnitor _).trans (Functor.leftUnitor _).symm⟩
  let η : homotopyRestrict doubling isHSplit_doubling ≅ 𝟭 _ :=
    Localization.liftNatIso (theoryQuasiIso ℚ OnePoint).Q (theoryQuasiIso ℚ OnePoint)
      (restrictTheory doubling isHSplit_doubling ⋙ (theoryQuasiIso ℚ OnePoint).Q)
      (𝟭 _ ⋙ (theoryQuasiIso ℚ OnePoint).Q) _ _
      (Functor.isoWhiskerRight restrictTheoryDoublingIso _)
  let hff := (Functor.FullyFaithful.id _).ofIso η.symm
  intro Z
  let i := (theoryQuasiIso ℚ OnePoint).Q.mapIso (restrictTheoryDoublingIso.app regularTheory)
  refine Function.Bijective.comp (g := fun v => i.inv ≫ v)
    ⟨fun a b h => (cancel_epi i.inv).1 h, fun v => ⟨i.hom ≫ v, i.inv_hom_id_assoc v⟩⟩
    (hff.map_bijective _ _)

/-- Restriction along the doubling functor doubles the product of the regular theory. -/
theorem restrictTheory_doubling_μ :
    ((restrictTheory doubling isHSplit_doubling).obj regularTheory).functor.μ
      OnePoint.pt OnePoint.pt ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = (2 : ℚ) :=
  (restrict_doubling_μ regular OnePoint.pt OnePoint.pt _).trans
    ((congrArg ((2 : ℚ) • ·) (mul_one (1 : ℚ))).trans (mul_one (2 : ℚ)))

end Doubling

section Universal

universe v₁ v₂ v₃ u₁ u₂

variable {R : Type w} [CommRing R] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {B : Type u₂} [Category.{v₂} B]
  [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]
  {f : DGSymmetricMonoidalFunctor R A B} {hf : f.IsHSplit}

/-- Restriction along the identity keeps the product of the regular theory: one times one is
one. -/
theorem restrictTheory_idFunctor_μ :
    ((restrictTheory idFunctor OnePoint.isHSplit_idFunctor).obj regularTheory).functor.μ
      OnePoint.pt OnePoint.pt ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = (1 : ℚ) :=
  (restrict_idFunctor_μ regular OnePoint.pt OnePoint.pt _).trans (mul_one (1 : ℚ))

/-- Two universal theories under the same one are isomorphic in the homotopy category, by exactly
one isomorphism compatible with the units. -/
theorem existsUnique_iso_of_isHomotopyInitial {X : HomotopyCategory.{w, v₁, v₃, u₁} R A}
    {Y Y' : HomotopyCategory.{w, v₂, v₃, u₂} R B}
    {u : X ⟶ (homotopyRestrict f hf).obj Y} {u' : X ⟶ (homotopyRestrict f hf).obj Y'}
    (h : IsHomotopyInitial u) (h' : IsHomotopyInitial u') :
    ∃! i : Y ≅ Y', u ≫ (homotopyRestrict f hf).map i.hom = u' := by
  obtain ⟨g, hg⟩ := (h Y').2 u'
  obtain ⟨g', hg'⟩ := (h' Y).2 u
  have hg : u ≫ (homotopyRestrict f hf).map g = u' := hg
  have hg' : u' ≫ (homotopyRestrict f hf).map g' = u := hg'
  refine ⟨⟨g, g', (h Y).1 ?_, (h' Y').1 ?_⟩, hg, fun i hi => Iso.ext ((h Y').1 (hi.trans hg.symm))⟩
  · show u ≫ (homotopyRestrict f hf).map (g ≫ g') = u ≫ (homotopyRestrict f hf).map (𝟙 Y)
    rw [Functor.map_comp, ← Category.assoc, hg, hg', CategoryTheory.Functor.map_id,
      Category.comp_id]
  · show u' ≫ (homotopyRestrict f hf).map (g' ≫ g) = u' ≫ (homotopyRestrict f hf).map (𝟙 Y')
    rw [Functor.map_comp, ← Category.assoc, hg', hg, CategoryTheory.Functor.map_id,
      Category.comp_id]

/-- The homotopy universal theories under `X` are the universal arrows from `X` to restriction. -/
theorem isHomotopyInitial_iff_isUniversal {X : HomotopyCategory.{w, v₁, v₃, u₁} R A}
    {Y : HomotopyCategory.{w, v₂, v₃, u₂} R B} (u : X ⟶ (homotopyRestrict f hf).obj Y) :
    IsHomotopyInitial u ↔ Nonempty (StructuredArrow.mk u).IsUniversal := by
  constructor
  · intro h
    exact ⟨Limits.IsInitial.ofUniqueHom
      (fun X => StructuredArrow.homMk ((h X.right).2 X.hom).choose ((h X.right).2 X.hom).choose_spec)
      fun X m => StructuredArrow.hom_ext _ _ ((h X.right).1
        ((StructuredArrow.w m).trans ((h X.right).2 X.hom).choose_spec.symm))⟩
  · rintro ⟨h⟩ E'
    exact ⟨fun g g' hg => h.hom_ext hg, fun k => ⟨h.desc (StructuredArrow.mk k), h.fac _⟩⟩

/-- Restriction to the homotopy category is induced by restriction of theories. -/
theorem homotopyRestrict_obj (E : FieldTheory.{w, v₂, v₃, u₂} R B) :
    (homotopyRestrict f hf).obj ((theoryQuasiIso R B).Q.obj E) =
      (theoryQuasiIso R A).Q.obj ((restrictTheory f hf).obj E) :=
  rfl

/-- On morphisms too, restriction to the homotopy category is restriction of theories. -/
theorem homotopyRestrict_map {E E' : FieldTheory.{w, v₂, v₃, u₂} R B} (φ : E ⟶ E') :
    (homotopyRestrict f hf).map ((theoryQuasiIso R B).Q.map φ) =
      (theoryQuasiIso R A).Q.map ((restrictTheory f hf).map φ) := by
  refine (Functor.congr_hom
    (Localization.Construction.fac _ (isInvertedBy_restrictTheory f hf)) φ).trans ?_
  exact (Category.id_comp _).trans (Category.comp_id _)

end Universal

/-- The value of the regular theory is `ℚ` in degree zero and zero elsewhere. -/
theorem valueComplex_regular :
    Nonempty ((valueComplex regular OnePoint.pt).X 0 ≃ₗ[ℚ] ℚ) ∧
      ∀ n : ℤ, n ≠ 0 → Subsingleton ((valueComplex regular OnePoint.pt).X n) := by
  refine ⟨⟨LinearEquiv.ofBijective (OnePoint.deg 0).subtype
    ⟨Subtype.val_injective, fun x => ⟨⟨x, OnePoint.mem_deg.2 (Or.inl rfl)⟩, rfl⟩⟩⟩,
    fun n hn => ⟨?_⟩⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  rcases OnePoint.mem_deg.1 hx with hx | hx <;> rcases OnePoint.mem_deg.1 hy with hy | hy
  all_goals first | exact absurd hx hn | exact absurd hy hn | exact Subtype.ext (hx.trans hy.symm)

/-- The complex of values has the differential of the module. -/
theorem valueComplex_d {R : Type w} [CommRing R] {A : Type} [Category.{0} A] [Preadditive A]
    [Linear R A] [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A]
    (M : LeftModule.{w, 0, 0, v} R A) (a : A) (n : ℤ) (x : (valueComplex M a).X (n + 1)) :
    ((valueComplex M a).d (n + 1) n x).val = M.d a x.val := by
  simp only [valueComplex, ChainComplex.of_d]
  rfl

/-- In each degree the homology of the complex of values is the homology of the module. -/
theorem nonempty_homology_valueComplex {R : Type w} [CommRing R] {A : Type} [Category.{0} A]
    [Preadditive A] [Linear R A] [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A]
    (M : LeftModule.{w, 0, 0, v} R A) (a : A) (n : ℤ) :
    Nonempty ((valueComplex M a).homology n ≅ homology M.toComplexFamily a n) := by
  let S := (valueComplex M a).sc' (n + 1) n (n - 1)
  let T := cycles M.toComplexFamily a n
  have hg : ∀ x : M.deg a n, S.g.hom x = 0 ↔ M.d a x.1 = 0 := fun x => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have key := valueComplex_d M a m x
    have hm : m + 1 - 1 = m := by omega
    change ((valueComplex M a).d (m + 1) (m + 1 - 1)).hom x = 0 ↔ _
    rw [hm]
    exact ⟨fun h => key ▸ (congrArg Subtype.val h), fun h => Subtype.ext (key.trans h)⟩
  let k : LinearMap.ker S.g.hom ≃ₗ[R] T :=
    { toFun := fun x => ⟨(x.1 : M.deg a n).1, (x.1 : M.deg a n).2, (hg _).1 x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨(⟨y.1, y.2.1⟩ : M.deg a n), (hg _).2 y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨((valueComplex M a).homologyIsoSc' (n + 1) n (n - 1) (by simp) (by simp)) ≪≫
    S.moduleCatHomologyIso ≪≫ (Submodule.Quotient.equiv _ _ k ?_).toModuleIso⟩
  ext y
  constructor
  · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
    exact ⟨(z : M.deg a (n + 1)).1, (z : M.deg a (n + 1)).2, (valueComplex_d M a n z).symm⟩
  · rintro ⟨z, hz, hy⟩
    exact ⟨S.moduleCatToCycles (⟨z, hz⟩ : M.deg a (n + 1)), ⟨_, rfl⟩,
      Subtype.ext ((valueComplex_d M a n ⟨z, hz⟩).trans hy)⟩

/-- The value of a contractible module is the complex `ℚ ⟶ ℚ` in degrees one and zero: the
element of degree one has a nonzero boundary, and nothing sits in other degrees. -/
theorem valueComplex_contractible :
    (∃ x : (valueComplex OnePoint.contractible OnePoint.pt).X 1,
      ((valueComplex OnePoint.contractible OnePoint.pt).d 1 0 x).val ≠ 0) ∧
      ∀ n : ℤ, n ≠ 0 → n ≠ 1 →
        Subsingleton ((valueComplex OnePoint.contractible OnePoint.pt).X n) := by
  refine ⟨⟨⟨((0, 1) : ℚ × ℚ), OnePoint.mem_deg.2 (Or.inr rfl),
    OnePoint.mem_deg.2 (Or.inl (by norm_num))⟩, ?_⟩, fun n h0 h1 => ⟨?_⟩⟩
  · have h := valueComplex_d OnePoint.contractible OnePoint.pt 0
      ⟨((0, 1) : ℚ × ℚ), OnePoint.mem_deg.2 (Or.inr rfl), OnePoint.mem_deg.2 (Or.inl (by norm_num))⟩
    refine fun h' => ?_
    have h'' : ((1, 0) : ℚ × ℚ) = 0 := h.symm.trans h'
    simp at h''
  · have key : ∀ z : ℚ × ℚ, z ∈ OnePoint.pairDeg n → z = 0 := fun z hz => Prod.ext
      ((OnePoint.mem_deg.1 hz.1).resolve_left h0)
      ((OnePoint.mem_deg.1 hz.2).resolve_left (by omega))
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    exact Subtype.ext ((key x hx).trans (key y hy).symm)

/-- Restriction along the identity functor leaves the regular theory as it is. -/
theorem restrictTheory_idFunctor_regular :
    (restrictTheory idFunctor OnePoint.isHSplit_idFunctor).obj regularTheory = regularTheory := by
  refine ObjectProperty.FullSubcategory.ext ?_
  change (restrict idFunctor).obj regular = regular
  have h : ∀ X Y, ((restrict idFunctor).obj regular).μ X Y = regular.μ X Y := fun X Y =>
    LinearMap.ext fun z => restrict_idFunctor_μ regular X Y z
  change LeftModule.mk _ _ _ _ _ _ _ _ _ _ _ _ = LeftModule.mk _ _ _ _ _ _ _ _ _ _ _ _
  congr 1
  exact funext fun X => funext fun Y => h X Y

/-- Restriction along the identity functor leaves the regular theory as it is in the homotopy
category too. -/
theorem homotopyRestrict_idFunctor_regular :
    (homotopyRestrict idFunctor OnePoint.isHSplit_idFunctor).obj
        ((theoryQuasiIso ℚ OnePoint).Q.obj regularTheory) =
      (theoryQuasiIso ℚ OnePoint).Q.obj regularTheory :=
  congrArg (theoryQuasiIso ℚ OnePoint).Q.obj restrictTheory_idFunctor_regular

section HomFunctor

universe u

section Unit

open StrictDGSymmetricMonoidalCategory StrictUnitalDGSymmetricMonoidalCategory

variable (K : Type w) [Field K] (C : Type u) [Category.{v} C] [Preadditive C] [Linear K C]
  [ChainDGCategory K C] [StrictUnitalDGSymmetricMonoidalCategory K C]

omit [StrictUnitalDGSymmetricMonoidalCategory K C] in
variable {K C} in
theorem d_eqToHom_comp {X Y Z : C} (h : X = Y) (f : Y ⟶ Z) :
    d (R := K) X Z (eqToHom h ≫ f) = eqToHom h ≫ d (R := K) Y Z f := by
  subst h
  simp

variable {K C} in
theorem tensorHom_eqToHom_comp {X Y Z X' Y' : C} (h : X = Y) (f : Y ⟶ Z) (g : X' ⟶ Y') :
    tensorHom (R := K) (eqToHom h ≫ f) g =
      eqToHom (congrArg (tensorObj (R := K) · X') h) ≫ tensorHom (R := K) f g := by
  subst h
  simp

variable {K C} in
theorem tensorHom_comp_eqToHom {X Y Z X' Y' : C} (h : X = Y) (f : Y ⟶ Z) (g : X' ⟶ Y') :
    tensorHom (R := K) g (eqToHom h ≫ f) =
      eqToHom (congrArg (tensorObj (R := K) X') h) ≫ tensorHom (R := K) g f := by
  subst h
  simp

/-- The functor of morphisms out of the unit object. -/
def homUnit : LeftModule.{w, v, u, v} K C where
  obj X := ModuleCat.of K (unit (R := K) ⟶ X)
  deg X := homDeg (R := K) _ X
  decomposition X := ChainDGCategory.decomposition _ X
  d X := ChainDGCategory.d (R := K) _ X
  d_mem h := ChainDGCategory.d_mem h
  d_d x := ChainDGCategory.d_d x
  act {X Y} := (Linear.comp (S := K) (unit (R := K)) X Y).flip
  act_mem hφ hx := comp_mem hx hφ
  d_act x hφ := d_comp x hφ
  act_id x := Category.comp_id x
  act_comp φ ψ x := (Category.assoc x φ ψ).symm
  μ X Y := Linear.leftComp K _ (eqToHom (unit_tensor (R := K) (unit (R := K))).symm) ∘ₗ
    TensorProduct.lift (tensorHom (R := K))
  μ_mem hx hy := by
    have := comp_mem (R := K) (FurtherTheory.Costello.eqToHom_mem
      (unit_tensor (R := K) (unit (R := K))).symm) (tensorHom_mem hx hy)
    rwa [zero_add] at this
  d_μ {X Y p x} y hx := by
    change d (R := K) _ _ (eqToHom _ ≫ tensorHom x y) = eqToHom _ ≫ tensorHom (d (R := K) _ _ x) y +
      p.negOnePow • (eqToHom _ ≫ tensorHom x (d (R := K) _ _ y))
    rw [d_eqToHom_comp, d_tensorHom y hx, Preadditive.comp_add, Units.smul_def,
      Preadditive.comp_zsmul, Units.smul_def]
  μ_act {X X' Y Y' p q} φ ψ x y hx hψ := by
    change eqToHom _ ≫ tensorHom (x ≫ φ) (y ≫ ψ) =
      (p * q).negOnePow • ((eqToHom _ ≫ tensorHom x y) ≫ tensorHom φ ψ)
    rw [Category.assoc, tensorHom_comp φ y hx hψ, Units.smul_def, Units.smul_def,
      Preadditive.comp_zsmul, smul_smul, Int.units_coe_mul_self, one_smul]
  μ_assoc {X Y Z} x y z := by
    change (eqToHom _ ≫ tensorHom (eqToHom _ ≫ tensorHom x y) z) ≫ (associator X Y Z).hom =
      eqToHom _ ≫ tensorHom x (eqToHom _ ≫ tensorHom y z)
    rw [tensorHom_eqToHom_comp, tensorHom_comp_eqToHom, Category.assoc, Category.assoc,
      associator_naturality, associator_eq]
    simp only [eqToHom_trans_assoc]
  μ_braiding {X Y p q x y} hx hy := by
    change (eqToHom _ ≫ tensorHom x y) ≫ (braiding X Y).hom =
      (p * q).negOnePow • (eqToHom _ ≫ tensorHom y x)
    rw [Category.assoc, braiding_naturality hx hy, braiding_unit, Units.smul_def, Units.smul_def,
      Preadditive.comp_zsmul, eqToHom_trans_assoc]

end Unit

open FurtherTheory.Costello CellList

variable (K L : Type u) [Field K] [CharZero K]

/-- The surfaces without incoming boundary as a functor on the open boundary types: the morphisms
out of the empty one. -/
def surfacesFromEmpty : LeftModule.{u, u, u, u} K (Open K 0 L) :=
  letI : StrictUnitalDGSymmetricMonoidalCategory K (Open K 0 L) :=
    fullStrictUnital _ OpenClosed.hasNoClosed_tensorObj rfl
  homUnit K (Open K 0 L)

variable {K L} in
/-- The count of points, a surface counting a power of `c` given by its Euler characteristic. -/
def eulerCount (c : Kˣ) {α β : OpenClosedBoundary L} : SurfaceChains K 0 α β →ₗ[K] K :=
  pointChainCount K α β ∘ₗ rescaleChains c 0

variable {K L} in
theorem eulerCount_boundary (c : Kˣ) {X Y : Open K 0 L} (x : X ⟶ Y) :
    eulerCount c (d (R := K) X Y x).hom = 0 := by
  have h := boundary_count ((Open.rescale c).map x)
  rwa [← (Open.rescale c).map_d] at h

/-- The disc without marked points on the brane `b`. -/
abbrev wholeDisc (b : L) :
    CellList (closedCircles K 0 L 0).boundary (closedCircles K 0 L 0).boundary :=
  [.freeDisc b]

omit [Field K] [CharZero K] in
theorem isNodal_wholeDisc (b : L) : (wholeDisc K L b).IsNodal := by
  simp [IsNodal, wholeDisc, slots, closedInSlots, CellItem.word, CellItem.ends,
    CellItem.annulusIndex, CellItem.closedInIndex, CellItem.openInIndex, CellItem.openOutIndex,
    closedCircles]
  exact ⟨fun _ h => (nomatch List.mem_singleton.1 h), fun _ _ h => (nomatch List.mem_singleton.1 h)⟩

/-- The surfaces without incoming boundary form a symmetric monoidal functor that is no open
theory: the empty surface and the disc without marked points are two classes at the empty boundary
type, where a theory has at most one. -/
theorem surfacesFromEmpty_no_theory [Nonempty L] :
    ¬ ∃ Φ : FieldTheory.{u, u, u, u} K (Open K 0 L), Φ.functor = surfacesFromEmpty K L := by
  obtain ⟨b⟩ := ‹Nonempty L›
  rintro ⟨Φ, hΦ⟩
  let E := emptyOpen K 0 L
  let w : E ⟶ E := ObjectProperty.homMk (chainClass K 0 (wholeDisc K L b))
  have hz : d (R := K) E E (𝟙 E) = 0 := (closed (Open K 0 L)).id_mem E
  have hw : d (R := K) E E w = 0 := InducedCategory.hom_ext
    ((boundaryChain_chainClass (isNodal_wholeDisc K L b)).trans (by
      simp [boundarySum, boundaryTerms, splitList, CellItem.mapSlots, CellItem.splitTerms,
        signedSum]
      rfl))
  have cz (c : Kˣ) : eulerCount c (𝟙 E : E ⟶ E).hom = 1 := by
    change pointChainCount K _ _ (rescaleChains c 0 (surfaceRelabel K 0 (BoundaryIso.refl _))) = 1
    rw [rescaleChains_surfaceRelabel, relabel_count]
  have cw (c : Kˣ) : eulerCount c w.hom = c := by
    change pointChainCount K _ _ (rescaleChains c 0 (chainClass K 0 (wholeDisc K L b))) = c
    rw [rescaleChains_chainClass c (isNodal_wholeDisc K L b)]
    erw [map_smul]
    rw [pointChainCount_chainClass (isNodal_wholeDisc K L b)]
    simp [pointWeight, detCount, CellItem.detCount, CellList.degree, CellItem.degree,
      CellItem.cellDim]
  have h : (∀ X, LinearMap.ker (Φ.functor.d X) ≤ LinearMap.range (Φ.functor.d X)) ∨
    HasUnitHomology Φ.functor E := openTCFT_acyclic_or_hasUnitHomology Φ
  rw [hΦ] at h
  rcases h with h | ⟨y, -, -, -, h⟩
  · obtain ⟨v, hv⟩ : ∃ v : E ⟶ E, d (R := K) E E v = 𝟙 E := h E hz
    have := cz 1
    rw [← hv, eulerCount_boundary] at this
    exact zero_ne_one this
  · let y : E ⟶ E := y
    have key (x : E ⟶ E) (hx : d (R := K) E E x = 0) :
        ∃ r : K, ∀ c : Kˣ, eulerCount c x.hom = r * eulerCount c y.hom := by
      obtain ⟨r, -, v, hv⟩ : ∃ r : K, (0 : K →ₗ[K] K) r = 0 ∧ ∃ v : E ⟶ E,
        d (R := K) E E v = x - r • y := h x hx
      refine ⟨r, fun c => ?_⟩
      have := eulerCount_boundary c v
      rw [hv] at this
      have e : (x - r • y).hom = x.hom - r • y.hom := rfl
      rw [e, map_sub, map_smul] at this
      exact sub_eq_zero.1 this
    obtain ⟨r, hr⟩ := key _ hz
    obtain ⟨s, hs⟩ := key _ hw
    simp only [cz, cw] at hr hs
    have h1 := hr 1
    have h2 := hs 1
    have h3 := hr (Units.mk0 2 two_ne_zero)
    have h4 := hs (Units.mk0 2 two_ne_zero)
    have hrs : r = s := by
      have hy : eulerCount (1 : Kˣ) y.hom ≠ 0 := fun h0 => by simp [h0] at h1
      exact mul_right_cancel₀ hy (h1.symm.trans h2)
    rw [hrs, ← h4] at h3
    simp at h3

end HomFunctor

section ConformalFieldTheories

universe u

open FurtherTheory.Costello

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- Let `j` be the inclusion of the boundary types without open boundaries.  For an open–closed
theory `Φ` the restriction `j^* Φ` is a closed theory, whose homology at `n + 1` circles is the
tensor power of that at one circle. -/
theorem exists_restrictTheory_closedInclusion (Φ : OpenClosedTCFT K d L) (n : ℕ) (m : ℤ) :
    Nonempty ((valueComplex ((restrictTheory (closedInclusion K d L)
        (isHSplit_closedInclusion K d L)).obj Φ).functor
          ⟨closedCircles K d L (n + 1), rfl⟩).homology m ≅
      (chainTensorPower (homologyComplex
        (valueComplex Φ.functor (closedCircles K d L 1))) (n + 1)).X m) :=
  nonempty_homology_closedPart Φ (n + 1) (fun h => absurd h n.succ_ne_zero) m

/-- A morphism of open theories `(Λ, Φ) → (Λ', Φ')` is a map `f : Λ → Λ'` with a morphism of field
theories from `Φ` to the restriction of `Φ'` along the functor that `f` induces. -/
theorem nonempty_hom_overBranes_equiv {L' : Type u} (Φ : FieldTheory.{u, u, u, u} K (Open K d L))
    (Φ' : FieldTheory.{u, u, u, u} K (Open K d L')) :
    Nonempty (((⟨L, Φ⟩ : OpenTCFTOverBranes K d) ⟶ ⟨L', Φ'⟩) ≃ Σ f : L → L',
      (Φ ⟶ (restrictTheory (Open.mapBranes f) (Open.isHSplit_mapBranes f)).obj Φ')) :=
  nonempty_openTCFTOverBranes_hom_equiv (K := K) (d := d) ⟨L, Φ⟩ ⟨L', Φ'⟩

/-- The exchange of two branes is an automorphism of a theory with two branes and nonzero values,
over the map that exchanges them. -/
theorem exists_iso_swap_branes (K : Type) [Field K] [CharZero K] :
    ∃ Φ : FieldTheory.{0, 0, 0, 0} K (Open K 0 Bool), (∀ X, Nontrivial (Φ.functor.obj X)) ∧
      Nonempty (Φ ≅ (restrictTheory (Open.mapBranes Bool.not)
        (Open.isHSplit_mapBranes Bool.not)).obj Φ) :=
  ⟨constantOpenTheory K Bool, fun _ => inferInstanceAs (Nontrivial K),
    nonempty_iso_restrictTheory_constantOpenTheory K Bool.not⟩

/-- Let `i` be the inclusion of the open boundary types.  A flat open theory has a push-forward:
an open–closed theory `i_* Φ` with `Φ ≃ i^* i_* Φ` whose morphisms to `Ψ` are those of `Φ` to
`i^* Ψ`. -/
theorem exists_leftAdjoint_restrictTheory (Φ : FieldTheory.{u, u, u, u} K (Open K d L))
    (hΦ : IsFlat Φ.obj) :
    ∃ (E : FieldTheory.{u, u, u, u} K (OpenClosed K d L))
      (η : Φ ⟶ (restrictTheory (openInclusion K d L) (isHSplit_openInclusion K d L)).obj E),
      theoryQuasiIso K (Open K d L) η ∧ ∀ Ψ : FieldTheory.{u, u, u, u} K (OpenClosed K d L),
        Function.Bijective fun g : E ⟶ Ψ =>
          η ≫ (restrictTheory (openInclusion K d L) (isHSplit_openInclusion K d L)).map g :=
  exists_pushforward_of_isFlat Φ hΦ

variable (K d L) in
/-- On the homotopy categories restriction to open theories has a left adjoint, the derived
push-forward, and the restriction of the derived push-forward of a theory is the theory itself. -/
theorem exists_leftAdjoint_homotopyRestrict :
    ∃ (F : HomotopyCategory.{u, u, u, u} K (Open K d L) ⥤
        HomotopyCategory.{u, u, u, u} K (OpenClosed K d L))
      (adj : F ⊣ homotopyRestrict (openInclusion K d L) (isHSplit_openInclusion K d L)),
      IsIso adj.unit :=
  exists_adjunction_openInclusion

end ConformalFieldTheories

end

end ChainFactorization.FieldTheorySanity
