import Canon.ClassicalLanglands.DeRhamCohomology
import Canon.Lemmas.ClassicalLanglands.DeRhamCohomology.ExactSequence
import Canon.Lemmas.ClassicalLanglands.DeRhamCohomology.Line
import Mathlib.RingTheory.SimpleModule.Rank

/-!
# Properties of de Rham cohomology of D-modules

Degree zero is `Hom_D(O, M)`, whose elements for `M = O` are horizontal functions. The affine line
has the cohomology of a point and the punctured line that of a circle. A short exact sequence gives a
long one, and the cup product is associative and unital; on the punctured line it maps degree zero
onto degree one.
-/

namespace ClassicalLanglands.DeRhamCohomologySanity

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry CategoryTheory.Abelian Opposite

noncomputable section

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]

attribute [local instance] hasExt_differentialOperatorSheaf

/-- Degree zero is the space of `D_X`-linear maps `O_X → M`. -/
theorem nonempty_linearEquiv_zero (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Nonempty ((deRhamCohomology X 0).obj M ≃ₗ[k] (structureModule X ⟶ M)) :=
  ⟨Ext.linearEquiv₀⟩

/-- A `D_X`-linear endomorphism of `O_X` sends `1` to a function killed by every differential
operator which kills `1`: degree-zero classes are horizontal. -/
theorem horizontal (f : structureModule X ⟶ structureModule X) (U : X.left.Opens)
    (P : differentialOperatorsOn X U) (hP : P.1 ⟨U, le_rfl⟩ (1 : Γ(X.left, U)) = 0) :
    P.1 ⟨U, le_rfl⟩ ((f.val.app (op U)).hom (1 : Γ(X.left, U))) = 0 := by
  refine ((f.val.app (op U)).hom.map_smul P (1 : Γ(X.left, U))).symm.trans ?_
  exact (congrArg (f.val.app (op U)).hom hP).trans (f.val.app (op U)).hom.map_zero

/-- An endomorphism of `O_X` on the functions over an open. -/
def onFunctions (f : structureModule X ⟶ structureModule X) (U : X.left.Opens)
    (a : Γ(X.left, U)) : Γ(X.left, U) :=
  (f.val.app (op U)).hom a

/-- A `D_X`-linear endomorphism of `O_X` is multiplication by the image of `1`. -/
theorem app_eq_mul (f : structureModule X ⟶ structureModule X) (U : X.left.Opens)
    (a : Γ(X.left, U)) :
    onFunctions X f U a = a * onFunctions X f U 1 := by
  let := sectionsAlgebra X U
  have hm : ∀ b : Γ(X.left, U), (mulOn X U a).1 ⟨U, le_rfl⟩ b = a * b := fun b =>
    congrArg (fun z : Γ(X.left, U) => z * b) (restrictSections_self X U a)
  refine Eq.trans (congrArg (f.val.app (op U)).hom ?_)
    (((f.val.app (op U)).hom.map_smul (mulOn X U a) (1 : Γ(X.left, U))).trans ?_)
  · exact ((hm 1).trans (mul_one a)).symm
  · exact hm _

/-- A `D_X`-linear endomorphism of `O_X` is determined by the image of the global function `1`. -/
theorem eq_of_onFunctions_top_one (f g : structureModule X ⟶ structureModule X)
    (h : onFunctions X f ⊤ 1 = onFunctions X g ⊤ 1) : f = g := by
  have hres (e : structureModule X ⟶ structureModule X) (U : X.left.Opens) :
      onFunctions X e U 1 = restrictSections X le_top (onFunctions X e ⊤ 1) := by
    have hn := PresheafOfModules.naturality_apply e.val (homOfLE (le_top : U ≤ ⊤)).op
      (1 : Γ(X.left, ⊤))
    refine Eq.trans ?_ hn
    exact congrArg (onFunctions X e U) (map_one (restrictSections X le_top)).symm
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext
    (LinearMap.ext fun (a : Γ(X.left, U.unop)) => ?_))
  show onFunctions X f U.unop a = onFunctions X g U.unop a
  rw [app_eq_mul, app_eq_mul X g, hres f, hres g, h]

/-- On the point the de Rham cohomology of `O` in degree zero is the line of constants. -/
theorem bijective_smul_id_point :
    Function.Bijective fun c : k => (c • 𝟙 (structureModule (Over.mk (𝟙 (Spec (CommRingCat.of k))))) :
      structureModule (Over.mk (𝟙 (Spec (CommRingCat.of k)))) ⟶ structureModule _) := by
  let P : Over (Spec (CommRingCat.of k)) := Over.mk (𝟙 (Spec (CommRingCat.of k)))
  let := sectionsAlgebra P ⊤
  have : Smooth P.hom := inferInstanceAs (Smooth (𝟙 _))
  have hone (c : k) : onFunctions P (c • 𝟙 (structureModule P)) ⊤ 1 = algebraMap k Γ(P.left, ⊤) c :=
    (Algebra.algebraMap_eq_smul_one c).symm
  have hbij : Function.Bijective (algebraMap k Γ(P.left, ⊤)) := by
    have : IsIso ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        P.hom.appLE ⊤ ⊤ (le_top.trans_eq P.hom.preimage_top.symm)) := by
      have hi : IsIso (homOfLE (le_top.trans_eq P.hom.preimage_top.symm :
          (⊤ : P.left.Opens) ≤ P.hom ⁻¹ᵁ ⊤)) :=
        ⟨homOfLE le_top, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
      have : IsIso P.hom := inferInstanceAs (IsIso (𝟙 _))
      unfold Scheme.Hom.appLE
      infer_instance
    exact ConcreteCategory.bijective_of_isIso
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        P.hom.appLE ⊤ ⊤ (le_top.trans_eq P.hom.preimage_top.symm))
  refine ⟨fun c d h => hbij.1 ?_, fun f => ?_⟩
  · have h' := congrArg (fun e => onFunctions P e ⊤ 1) h
    exact (hone c).symm.trans (h'.trans (hone d))
  · obtain ⟨c, hc⟩ := hbij.2 (onFunctions P f ⊤ 1)
    exact ⟨c, eq_of_onFunctions_top_one P _ _ ((hone c).trans hc)⟩

/-- Cup product with a class sends the unit, the class of the identity, to that class. -/
theorem cupProduct_one {a : ℕ} (c : Ext (structureModule X) (structureModule X) a) :
    ((cupProduct X c (add_zero a)).app (structureModule X)).hom (Ext.mk₀ (𝟙 _)) = c :=
  Ext.comp_mk₀_id c

section Line

open DifferentialOperatorSheafTests

/-- The de Rham cohomology of `O` on the affine line in degree zero is the line of constants,
not the space of all polynomials. -/
theorem finrank_line (F : Type u) [Field F] [CharZero F] :
    Module.finrank F ((deRhamCohomology (specOver F (Polynomial F)) 0).obj
      (structureModule (specOver F (Polynomial F)))) = 1 :=
  finrank_ext_zero_line

/-- The affine line has no de Rham cohomology in positive degrees. -/
theorem subsingleton_line (F : Type u) [Field F] [CharZero F] (m : ℕ) :
    Subsingleton ((deRhamCohomology (specOver F (Polynomial F)) (m + 1)).obj
      (structureModule (specOver F (Polynomial F)))) :=
  subsingleton_ext_line m

/-- The de Rham cohomology of the punctured line has dimension one in degree zero and in degree one,
where the class of `T⁻¹ dT` is not exact. -/
theorem finrank_puncturedLine (F : Type u) [Field F] [CharZero F] :
    Module.finrank F ((deRhamCohomology (specOver F (LaurentPolynomial F)) 0).obj
        (structureModule (specOver F (LaurentPolynomial F)))) = 1 ∧
      Module.finrank F ((deRhamCohomology (specOver F (LaurentPolynomial F)) 1).obj
        (structureModule (specOver F (LaurentPolynomial F)))) = 1 :=
  ⟨finrank_ext_zero_puncturedLine, finrank_ext_one_puncturedLine⟩

/-- The punctured line has no de Rham cohomology above degree one. -/
theorem subsingleton_puncturedLine (F : Type u) [Field F] [CharZero F] (m : ℕ) :
    Subsingleton ((deRhamCohomology (specOver F (LaurentPolynomial F)) (m + 2)).obj
      (structureModule (specOver F (LaurentPolynomial F)))) :=
  subsingleton_ext_puncturedLine m

/-- On the punctured line the cup product with a class of degree one that is not zero maps degree
zero onto degree one, the unit going to that class. -/
theorem bijective_cupProduct_puncturedLine (F : Type u) [Field F] [CharZero F]
    {c : Ext (structureModule (specOver F (LaurentPolynomial F)))
      (structureModule (specOver F (LaurentPolynomial F))) 1} (hc : c ≠ 0) :
    Function.Bijective ((cupProduct (specOver F (LaurentPolynomial F)) c (add_zero 1)).app
      (structureModule (specOver F (LaurentPolynomial F)))).hom :=
  have := isSimpleModule_iff_finrank_eq_one.2 (finrank_puncturedLine F).1
  have := isSimpleModule_iff_finrank_eq_one.2 (finrank_puncturedLine F).2
  (LinearMap.bijective_or_eq_zero _).resolve_right fun h =>
    hc ((cupProduct_one _ c).symm.trans (LinearMap.congr_fun h _))

end Line

/-- A short exact sequence of sheaves of D-modules gives a long exact sequence. -/
theorem exists_connecting {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hS : S.ShortExact) (m : ℕ) :
    ∃ δ : (deRhamCohomology X m).obj S.X₃ ⟶ (deRhamCohomology X (m + 1)).obj S.X₁,
      Function.Exact ((deRhamCohomology X m).map S.f) ((deRhamCohomology X m).map S.g) ∧
      Function.Exact ((deRhamCohomology X m).map S.g) δ ∧
      Function.Exact δ ((deRhamCohomology X (m + 1)).map S.f) :=
  exists_deRhamCohomology_connecting hS m

/-- The class of the identity of `O_X` acts as the identity. -/
theorem cupProduct_id (m : ℕ) :
    cupProduct X (Ext.mk₀ (𝟙 (structureModule X))) (Nat.zero_add m) = 𝟙 (deRhamCohomology X m) :=
  NatTrans.ext (funext fun M => ModuleCat.hom_ext (LinearMap.ext fun x => Ext.mk₀_id_comp x))

/-- Cup product with a product of classes is the composite of the cup products. -/
theorem cupProduct_comp {a b : ℕ} (c : Ext (structureModule X) (structureModule X) a)
    (d : Ext (structureModule X) (structureModule X) b) (m : ℕ) :
    cupProduct X (d.comp c (rfl : b + a = b + a)) (rfl : b + a + m = b + a + m) =
      cupProduct X c (rfl : a + m = a + m) ≫
        cupProduct X d (show b + (a + m) = b + a + m by omega) :=
  NatTrans.ext (funext fun M => ModuleCat.hom_ext (LinearMap.ext fun x =>
    d.comp_assoc c x rfl rfl (by omega)))

end

end ClassicalLanglands.DeRhamCohomologySanity
