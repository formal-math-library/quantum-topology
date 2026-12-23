import Canon.AlgebraicGeometry.DModule.Twisted.Gerbe
import Canon.Lemmas.ComplementaryLemmas.Crystal.Twist
import Canon.Lemmas.ComplementaryLemmas.UpperShriek.Line
import Canon.Lemmas.ComplementaryLemmas.UpperShriek.TopForms
import Mathlib.Algebra.Category.Ring.Adjunctions
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.RingTheory.Flat.TorsionFree

noncomputable section

universe u u₁ v₁ w₁ v₂

open CategoryTheory Opposite Simplicial MonoidalCategory ChangeOfRings
open scoped TensorProduct

namespace CategoryTheory.CosimplicialObject

variable {A : CosimplicialObject CommRingCat.{u}}

/-- Non-instance: over a nonzero ring `O(V⟨2⟩)` the zero module underlies no object of `G(V)`.
Catalogue: rt-def-g-line-bundles-v-2-associative-multiplicative-structure. -/
theorem MultiplicativeLineBundle.not_subsingleton [Nontrivial (A.obj ⦋1⦌)]
    (P : A.MultiplicativeLineBundle) : ¬ Subsingleton P.R := by
  intro h
  have := P.invertible
  exact one_ne_zero (FaithfulSMul.eq_of_smul_eq_smul (α := P.R)
    fun _ => Subsingleton.elim _ _ : (1 : A.obj ⦋1⦌) = 0)

namespace UnitTwist

variable (A)

/-- The structure sheaf `O` of `Spec A_n`, as an `A_n`-module. -/
abbrev unitMod (n : SimplexCategory) : ModuleCat.{u} (A.obj n) := ModuleCat.of (A.obj n) (A.obj n)

/-- The pullback of `O` is `O`. -/
def pullUnit {m n : SimplexCategory} (f : m ⟶ n) :
    (A.baseChange f).obj (unitMod A m) ≅ unitMod A n :=
  letI := (A.map f).hom.toAlgebra
  (TensorProduct.AlgebraTensorModule.rid (A.obj m) (A.obj n) (A.obj n)).toModuleIso

theorem pullUnit_hom_one_tmul {m n : SimplexCategory} (f : m ⟶ n) :
    (pullUnit A f).hom ((1 : A.obj n) ⊗ₜ[A.obj m, (A.map f).hom] (1 : A.obj m)) = 1 := by
  let := (A.map f).hom.toAlgebra
  exact (TensorProduct.AlgebraTensorModule.rid_tmul (R := A.obj m) (A := A.obj n)
    (M := A.obj n) (1 : A.obj m) (1 : A.obj n)).trans (one_smul _ _)

variable {A}

/-- The element `s ⊗ x` of the pullback `f^* M = A_n ⊗_{A_m} M`. -/
abbrev tm {m n : SimplexCategory} (f : m ⟶ n) {M : ModuleCat.{u} (A.obj m)} (s : A.obj n)
    (x : M) : (A.baseChange f).obj M :=
  s ⊗ₜ[A.obj m, (A.map f).hom] x

theorem tm_smul {m n : SimplexCategory} (f : m ⟶ n) {M : ModuleCat.{u} (A.obj m)}
    (s : A.obj n) (a : A.obj m) (x : M) : tm f s (a • x) = (A.map f).hom a • tm f s x := by
  let m1 : Module (A.obj m) (A.obj n) := Module.compHom _ (A.map f).hom
  have h1 : tm f s (a • x) = tm f ((A.map f).hom a * s) x :=
    (TensorProduct.smul_tmul (R := A.obj m) a s x).symm
  rw [h1]
  exact (ModuleCat.ExtendScalars.smul_tmul (A.map f).hom _ _ _).symm

theorem eqToHom_tmul {R S : Type u} [CommRing R] [CommRing S] {φ₁ φ₂ : R →+* S} (e : φ₁ = φ₂)
    (M : ModuleCat.{u} R)
    (h : (ModuleCat.extendScalars φ₁).obj M = (ModuleCat.extendScalars φ₂).obj M)
    (s : S) (x : M) : (eqToHom h).hom (s ⊗ₜ[R, φ₁] x) = s ⊗ₜ[R, φ₂] x := by
  subst e
  rfl

theorem extendScalarsComp_inv_one_tmul {R₁ R₂ R₃ : Type u} [CommRing R₁] [CommRing R₂]
    [CommRing R₃] (f₁₂ : R₁ →+* R₂) (f₂₃ : R₂ →+* R₃) (M : ModuleCat.{u} R₁) (x : M) :
    (ModuleCat.extendScalarsComp f₁₂ f₂₃).inv.app M
        ((1 : R₃) ⊗ₜ[R₂, f₂₃] ((1 : R₂) ⊗ₜ[R₁, f₁₂] x)) =
      (1 : R₃) ⊗ₜ[R₁, f₂₃.comp f₁₂] x := by
  have h := ((ModuleCat.extendScalarsComp f₁₂ f₂₃).app M).hom_inv_id_apply
    ((1 : R₃) ⊗ₜ[R₁, f₂₃.comp f₁₂] x)
  exact (congrArg _ (ModuleCat.extendScalarsComp_hom_app_one_tmul f₁₂ f₂₃ M x).symm).trans h

theorem baseChangeComp_hom_tm {l m n : SimplexCategory} {f : l ⟶ m} {g : m ⟶ n} {h : l ⟶ n}
    (w : f ≫ g = h) (M : ModuleCat.{u} (A.obj l)) (x : M) :
    (A.baseChangeComp w M).hom (tm g 1 (tm f 1 x)) = tm h 1 x := by
  have e : (A.map g).hom.comp (A.map f).hom = (A.map h).hom := by
    subst w
    exact (congrArg CommRingCat.Hom.hom ((A : SimplexCategory ⥤ CommRingCat).map_comp f g)).symm
  have h0 : (ModuleCat.extendScalars ((A.map g).hom.comp (A.map f).hom)).obj M =
      (ModuleCat.extendScalars (A.map h).hom).obj M :=
    congrArg (fun φ => (ModuleCat.extendScalars φ).obj M) e
  exact (congrArg (eqToHom h0).hom
    (extendScalarsComp_inv_one_tmul (A.map f).hom (A.map g).hom M x)).trans
    (eqToHom_tmul e M h0 1 x)

theorem baseChangeComp_inv_tm {l m n : SimplexCategory} {f : l ⟶ m} {g : m ⟶ n} {h : l ⟶ n}
    (w : f ≫ g = h) (M : ModuleCat.{u} (A.obj l)) (x : M) :
    (A.baseChangeComp w M).inv (tm h 1 x) = tm g 1 (tm f 1 x) := by
  rw [← baseChangeComp_hom_tm w M x]
  exact (A.baseChangeComp w M).hom_inv_id_apply _

theorem pullUnit_inv_one {m n : SimplexCategory} (f : m ⟶ n) :
    (pullUnit A f).inv (1 : A.obj n) = tm f 1 (1 : A.obj m) := by
  have h := (pullUnit A f).hom_inv_id_apply (tm f 1 (1 : A.obj m))
  rw [pullUnit_hom_one_tmul] at h
  exact h

/-- `r ⊗ 1 = s ⊗ 1` on the generator of `f^* O` forces `r = s`. -/
theorem smul_tm_injective {m n : SimplexCategory} (f : m ⟶ n) {r s : A.obj n}
    (h : r • tm (M := unitMod A m) f 1 (1 : A.obj m) = s • tm f 1 (1 : A.obj m)) : r = s := by
  have h' := congrArg (pullUnit A f).hom h
  rw [map_smul, map_smul, pullUnit_hom_one_tmul, smul_eq_mul, smul_eq_mul, mul_one,
    mul_one] at h'
  exact h'

variable (A)

/-- Every element of `e^* O` is a multiple of the generator `1 ⊗ 1`. -/
theorem exists_eq_smul_tm {m n : SimplexCategory} (e : m ⟶ n)
    (x : (A.baseChange e).obj (unitMod A m)) : ∃ r : A.obj n, x = r • tm e 1 (1 : A.obj m) := by
  refine ⟨(pullUnit A e).hom x, ?_⟩
  rw [← pullUnit_inv_one, ← map_smul, smul_eq_mul, mul_one]
  exact ((pullUnit A e).hom_inv_id_apply x).symm

/-- The isomorphism `p_{12}^* O ⊗ p_{23}^* O ≅ O ≅ p_{13}^* O` on `Spec A_2` twisted by
multiplication by `c`. -/
def unitMul (c : (A.obj ⦋2⦌)ˣ) :
    (A.baseChange (SimplexCategory.δ 2)).obj (unitMod A ⦋1⦌) ⊗
        (A.baseChange (SimplexCategory.δ 0)).obj (unitMod A ⦋1⦌) ≅
      (A.baseChange (SimplexCategory.δ 1)).obj (unitMod A ⦋1⦌) :=
  (pullUnit A _ ⊗ᵢ pullUnit A _) ≪≫ λ_ (unitMod A ⦋2⦌) ≪≫
    (LinearEquiv.smulOfUnit c).toModuleIso ≪≫ (pullUnit A _).symm

variable {A}

theorem unitMul_hom_tm (c : (A.obj ⦋2⦌)ˣ) :
    (unitMul A c).hom (tm (SimplexCategory.δ 2) 1 (1 : A.obj ⦋1⦌) ⊗ₜ
        tm (SimplexCategory.δ 0) 1 (1 : A.obj ⦋1⦌)) =
      (c : A.obj ⦋2⦌) • tm (SimplexCategory.δ 1) 1 (1 : A.obj ⦋1⦌) := by
  change (pullUnit A _).inv ((LinearEquiv.smulOfUnit c) ((λ_ (unitMod A ⦋2⦌)).hom
    ((pullUnit A _ ⊗ᵢ pullUnit A _).hom (tm _ 1 _ ⊗ₜ tm _ 1 _)))) = _
  rw [tensorIso_hom, ModuleCat.MonoidalCategory.tensorHom_tmul, pullUnit_hom_one_tmul,
    pullUnit_hom_one_tmul, ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
  change (pullUnit A _).inv ((c : A.obj ⦋2⦌) • ((1 : A.obj ⦋2⦌) • (1 : A.obj ⦋2⦌))) = _
  rw [one_smul, map_smul, pullUnit_inv_one]

theorem smul_tmul_moduleCat {R : Type u} [CommRing R] {X Y : ModuleCat.{u} R} (r : R) (x : X)
    (y : Y) : ((r • x) ⊗ₜ y : ((X ⊗ Y : ModuleCat.{u} R) : Type u)) = r • (x ⊗ₜ y) :=
  (TensorProduct.smul_tmul' r x y).symm

theorem tmul_smul_moduleCat {R : Type u} [CommRing R] {X Y : ModuleCat.{u} R} (r : R) (x : X)
    (y : Y) : (x ⊗ₜ (r • y) : ((X ⊗ Y : ModuleCat.{u} R) : Type u)) = r • (x ⊗ₜ y) :=
  TensorProduct.tmul_smul r x y

theorem μIso_hom_tm {m n : SimplexCategory} (f : m ⟶ n) {X Y : ModuleCat.{u} (A.obj m)} (x : X)
    (y : Y) : (Functor.Monoidal.μIso (A.baseChange f) X Y).hom (tm f 1 x ⊗ₜ tm f 1 y) =
      tm f 1 (x ⊗ₜ y) := by
  have hδ : (Functor.Monoidal.μIso (A.baseChange f) X Y).inv (tm f 1 (x ⊗ₜ y)) =
      tm f 1 x ⊗ₜ tm f 1 y :=
    ModuleCat.extendScalars_δ_tmul (A.map f).hom X Y x y
  rw [← hδ]
  exact (Functor.Monoidal.μIso (A.baseChange f) X Y).inv_hom_id_apply _

theorem mulAt_hom_tm
    (β : (A.baseChange (SimplexCategory.δ 2)).obj (unitMod A ⦋1⦌) ⊗
        (A.baseChange (SimplexCategory.δ 0)).obj (unitMod A ⦋1⦌) ≅
      (A.baseChange (SimplexCategory.δ 1)).obj (unitMod A ⦋1⦌)) (v : A.obj ⦋2⦌)
    (hβ : β.hom (tm (SimplexCategory.δ 2) 1 (1 : A.obj ⦋1⦌) ⊗ₜ
        tm (SimplexCategory.δ 0) 1 (1 : A.obj ⦋1⦌)) =
      v • tm (SimplexCategory.δ 1) 1 (1 : A.obj ⦋1⦌))
    {n : SimplexCategory} (f : ⦋2⦌ ⟶ n) {a b c : ⦋1⦌ ⟶ n} (ha : SimplexCategory.δ 2 ≫ f = a)
    (hb : SimplexCategory.δ 0 ≫ f = b) (hc : SimplexCategory.δ 1 ≫ f = c) :
    (A.mulAt β f ha hb hc).hom (tm a 1 (1 : A.obj ⦋1⦌) ⊗ₜ tm b 1 (1 : A.obj ⦋1⦌)) =
      (A.map f).hom v • tm c 1 (1 : A.obj ⦋1⦌) := by
  change (A.baseChangeComp hc _).hom ((A.baseChange f).map β.hom
    ((Functor.Monoidal.μIso (A.baseChange f) _ _).hom
      (((A.baseChangeComp ha _).inv ⊗ₘ (A.baseChangeComp hb _).inv)
        (tm a 1 (1 : A.obj ⦋1⦌) ⊗ₜ tm b 1 (1 : A.obj ⦋1⦌))))) = _
  rw [ModuleCat.MonoidalCategory.tensorHom_tmul, baseChangeComp_inv_tm, baseChangeComp_inv_tm,
    μIso_hom_tm]
  change (A.baseChangeComp hc _).hom (tm f 1 (β.hom (tm _ 1 _ ⊗ₜ tm _ 1 _))) = _
  rw [hβ, tm_smul, map_smul, baseChangeComp_hom_tm]

theorem ext_tm₃ {m n : SimplexCategory} {e₁ e₂ e₃ : m ⟶ n} {N : ModuleCat.{u} (A.obj n)}
    {F G : ((A.baseChange e₁).obj (unitMod A m) ⊗ (A.baseChange e₂).obj (unitMod A m)) ⊗
      (A.baseChange e₃).obj (unitMod A m) ⟶ N}
    (h : F (tm e₁ 1 (1 : A.obj m) ⊗ₜ tm e₂ 1 (1 : A.obj m) ⊗ₜ tm e₃ 1 (1 : A.obj m)) =
      G (tm e₁ 1 (1 : A.obj m) ⊗ₜ tm e₂ 1 (1 : A.obj m) ⊗ₜ tm e₃ 1 (1 : A.obj m))) :
    F = G := by
  apply ModuleCat.MonoidalCategory.tensor_ext₃'
  intro x y z
  obtain ⟨r, rfl⟩ := exists_eq_smul_tm A e₁ x
  obtain ⟨s, rfl⟩ := exists_eq_smul_tm A e₂ y
  obtain ⟨t, rfl⟩ := exists_eq_smul_tm A e₃ z
  rw [TensorProduct.smul_tmul_smul, TensorProduct.smul_tmul_smul, map_smul, map_smul, h]

/-- The `assoc` field at `β = unitMul c`, evaluated on the generator, is the multiplicative
`2`-cocycle identity `d_3 c · d_1 c = d_0 c · d_2 c` in `A_3`. -/
theorem unitMul_assoc_iff (c : (A.obj ⦋2⦌)ˣ) :
    (A.mulAt (unitMul A c) (SimplexCategory.δ 3) (a := tetraEdge 0 1) (b := tetraEdge 1 2)
        (c := tetraEdge 0 2) (by decide) (by decide) (by decide)).hom ▷
        (A.baseChange (tetraEdge 2 3)).obj (unitMod A ⦋1⦌) ≫
      (A.mulAt (unitMul A c) (SimplexCategory.δ 1) (a := tetraEdge 0 2) (b := tetraEdge 2 3)
        (c := tetraEdge 0 3) (by decide) (by decide) (by decide)).hom =
    (α_ _ _ _).hom ≫ (A.baseChange (tetraEdge 0 1)).obj (unitMod A ⦋1⦌) ◁
      (A.mulAt (unitMul A c) (SimplexCategory.δ 0) (a := tetraEdge 1 2) (b := tetraEdge 2 3)
        (c := tetraEdge 1 3) (by decide) (by decide) (by decide)).hom ≫
      (A.mulAt (unitMul A c) (SimplexCategory.δ 2) (a := tetraEdge 0 1) (b := tetraEdge 1 3)
        (c := tetraEdge 0 3) (by decide) (by decide) (by decide)).hom ↔
    (A.map (SimplexCategory.δ (n := 2) 3)).hom (c : A.obj ⦋2⦌) *
        (A.map (SimplexCategory.δ (n := 2) 1)).hom c =
      (A.map (SimplexCategory.δ (n := 2) 0)).hom c *
        (A.map (SimplexCategory.δ (n := 2) 2)).hom c := by
  constructor
  · intro hc
    have h := ConcreteCategory.congr_hom hc
      (tm (tetraEdge 0 1) 1 (1 : A.obj ⦋1⦌) ⊗ₜ tm (tetraEdge 1 2) 1 (1 : A.obj ⦋1⦌) ⊗ₜ
        tm (tetraEdge 2 3) 1 (1 : A.obj ⦋1⦌))
    rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply, CategoryTheory.comp_apply,
      ModuleCat.MonoidalCategory.whiskerRight_apply, mulAt_hom_tm _ _ (unitMul_hom_tm c),
      ModuleCat.MonoidalCategory.associator_hom_apply,
      ModuleCat.MonoidalCategory.whiskerLeft_apply, mulAt_hom_tm _ _ (unitMul_hom_tm c),
      smul_tmul_moduleCat, tmul_smul_moduleCat, map_smul, map_smul,
      mulAt_hom_tm _ _ (unitMul_hom_tm c), mulAt_hom_tm _ _ (unitMul_hom_tm c), smul_smul,
      smul_smul] at h
    exact smul_tm_injective _ h
  · intro hc
    apply ext_tm₃
    rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply, CategoryTheory.comp_apply,
      ModuleCat.MonoidalCategory.whiskerRight_apply, mulAt_hom_tm _ _ (unitMul_hom_tm c),
      ModuleCat.MonoidalCategory.associator_hom_apply,
      ModuleCat.MonoidalCategory.whiskerLeft_apply, mulAt_hom_tm _ _ (unitMul_hom_tm c),
      smul_tmul_moduleCat, tmul_smul_moduleCat, map_smul, map_smul,
      mulAt_hom_tm _ _ (unitMul_hom_tm c), mulAt_hom_tm _ _ (unitMul_hom_tm c), smul_smul,
      smul_smul, hc]

variable (A)

/-- The object of `G(V)` given by `O` with multiplication twisted by a unit `c ∈ A_2ˣ`
satisfying the multiplicative `2`-cocycle condition. -/
def unitMultiplicativeLineBundle (c : (A.obj ⦋2⦌)ˣ)
    (hc : (A.map (SimplexCategory.δ (n := 2) 3)).hom (c : A.obj ⦋2⦌) *
        (A.map (SimplexCategory.δ (n := 2) 1)).hom c =
      (A.map (SimplexCategory.δ (n := 2) 0)).hom c *
        (A.map (SimplexCategory.δ (n := 2) 2)).hom c) :
    A.MultiplicativeLineBundle where
  R := unitMod A ⦋1⦌
  invertible := inferInstanceAs (Module.Invertible (A.obj ⦋1⦌) (A.obj ⦋1⦌))
  β := unitMul A c
  assoc := (unitMul_assoc_iff c).2 hc

end UnitTwist

open UnitTwist

variable (A) in
/-- The unit object `(O_{V⟨2⟩}, canonical β)` of `G(V)`, on every cosimplicial ring.
Catalogue: rt-def-g-line-bundles-v-2-associative-multiplicative-structure. -/
theorem MultiplicativeLineBundle.exists_unit :
    ∃ P : A.MultiplicativeLineBundle, P.R = ModuleCat.of (A.obj ⦋1⦌) (A.obj ⦋1⦌) :=
  ⟨unitMultiplicativeLineBundle A 1 (by simp only [Units.val_one, map_one, mul_one]), rfl⟩

/-- Characterisation: a morphism of `G(V)` is invertible (`G(V)` is a groupoid).
Catalogue: rt-def-g-line-bundles-v-2-associative-multiplicative-structure. -/
theorem MultiplicativeLineBundle.isIso_hom {P P' : A.MultiplicativeLineBundle} (f : P ⟶ P') :
    IsIso f := by
  refine ⟨⟨⟨f.iso.symm, ?_⟩, ?_, ?_⟩⟩
  · let i := (A.baseChange (SimplexCategory.δ 2)).mapIso f.iso ⊗ᵢ
      (A.baseChange (SimplexCategory.δ 0)).mapIso f.iso
    let j := (A.baseChange (SimplexCategory.δ 1)).mapIso f.iso
    have h : i.hom ≫ P'.β.hom = P.β.hom ≫ j.hom := f.comm
    change i.inv ≫ P.β.hom = P'.β.hom ≫ j.inv
    rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, j.hom_inv_id, Category.comp_id]
  · exact MultiplicativeLineBundle.Hom.ext (Iso.self_symm_id f.iso)
  · exact MultiplicativeLineBundle.Hom.ext (Iso.symm_self_id f.iso)

end CategoryTheory.CosimplicialObject

namespace CategoryTheory.CosimplicialObject.ActionNerve

open UnitTwist

/-- The cosimplicial ring of functions on the nerve of `BG`: `A_n = O(G^n)`, the coordinate
rings of the action nerve `G^n × Z` of a group `G` acting on the point `Z = Spec ℚ`. -/
def actionNerve (G : Type) [Group G] : CosimplicialObject CommRingCat.{0} :=
  (nerve (SingleObj G)).rightOp ⋙ CommRingCat.coyoneda.flip.obj (CommRingCat.of ℚ)

variable {G : Type} [Group G]

/-- A function `c : G × G → ℚˣ` as a unit of `O(G²) = A_2`. -/
def unit₂ (c : G → G → ℚˣ) : ((actionNerve G).obj ⦋2⦌)ˣ where
  val := fun x : ComposableArrows (SingleObj G) 2 => ((c (x.map' 0 1) (x.map' 1 2) : ℚˣ) : ℚ)
  inv := fun x : ComposableArrows (SingleObj G) 2 =>
    (((c (x.map' 0 1) (x.map' 1 2))⁻¹ : ℚˣ) : ℚ)
  val_inv := funext fun x : ComposableArrows (SingleObj G) 2 =>
    Units.mul_inv (c (x.map' 0 1) (x.map' 1 2))
  inv_val := funext fun x : ComposableArrows (SingleObj G) 2 =>
    Units.inv_mul (c (x.map' 0 1) (x.map' 1 2))

theorem unit₂_cocycle_iff (c : G → G → ℚˣ) :
    ((actionNerve G).map (SimplexCategory.δ (n := 2) 3)).hom
        ((unit₂ c : (actionNerve G).obj ⦋2⦌)) *
        ((actionNerve G).map (SimplexCategory.δ (n := 2) 1)).hom (unit₂ c) =
      ((actionNerve G).map (SimplexCategory.δ (n := 2) 0)).hom (unit₂ c) *
        ((actionNerve G).map (SimplexCategory.δ (n := 2) 2)).hom (unit₂ c) ↔
    ∀ g h k : G, c g h * c (h * g) k = c h k * c g (k * h) := by
  constructor
  · intro hc g h k
    let x : ComposableArrows (SingleObj G) 3 := ComposableArrows.mk₃
      (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) (X₂ := SingleObj.star G)
      (X₃ := SingleObj.star G) g h k
    have hx := congrFun hc x
    change ((c (x.map' 0 1) (x.map' 1 2) : ℚˣ) : ℚ) * (c (x.map' 0 2) (x.map' 2 3) : ℚ) =
      (c (x.map' 1 2) (x.map' 2 3) : ℚ) * (c (x.map' 0 1) (x.map' 1 3) : ℚ) at hx
    rw [x.map'_comp 0 1 2, x.map'_comp 1 2 3, SingleObj.comp_as_mul, SingleObj.comp_as_mul,
      ← Units.val_mul, ← Units.val_mul] at hx
    exact Units.ext hx
  · intro hc
    funext (x : ComposableArrows (SingleObj G) 3)
    change ((c (x.map' 0 1) (x.map' 1 2) : ℚˣ) : ℚ) * (c (x.map' 0 2) (x.map' 2 3) : ℚ) =
      (c (x.map' 1 2) (x.map' 2 3) : ℚ) * (c (x.map' 0 1) (x.map' 1 3) : ℚ)
    rw [x.map'_comp 0 1 2, x.map'_comp 1 2 3, SingleObj.comp_as_mul, SingleObj.comp_as_mul,
      ← Units.val_mul, ← Units.val_mul, hc]

/-- Characterisation (sensitive to `assoc`): on the action nerve of `G`, `O` with `β`
multiplication by `c : G × G → ℚˣ` is an object of `G(V)` iff `c` is a `2`-cocycle (in the
nerve's order: `x.map' 0 2 = x.map' 1 2 * x.map' 0 1`).
Catalogue: rt-def-g-line-bundles-v-2-associative-multiplicative-structure. -/
theorem multiplicativeLineBundle_unitMul_iff (c : G → G → ℚˣ) :
    (∃ P : (actionNerve G).MultiplicativeLineBundle,
      P.R = unitMod _ ⦋1⦌ ∧ HEq P.β (unitMul (actionNerve G) (unit₂ c))) ↔
    ∀ g h k : G, c g h * c (h * g) k = c h k * c g (k * h) := by
  rw [← unit₂_cocycle_iff, ← unitMul_assoc_iff]
  constructor
  · rintro ⟨⟨R, _, β, hβc⟩, hR, hβ⟩
    subst hR
    cases eq_of_heq hβ
    exact hβc
  · intro h
    exact ⟨⟨unitMod _ ⦋1⦌, inferInstanceAs (Module.Invertible ((actionNerve G).obj ⦋1⦌)
      ((actionNerve G).obj ⦋1⦌)), _, h⟩, rfl, HEq.rfl⟩

end CategoryTheory.CosimplicialObject.ActionNerve

section UnitTwist

set_option backward.isDefEq.respectTransparency.types false

open TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y Z : Scheme.{u}}

instance finalOpensMap (f : X ⟶ Y) : (Opens.map f.base).Final :=
  Functor.final_of_exists_of_isFiltered _ (fun _ => ⟨⊤, ⟨homOfLE le_top⟩⟩)
    (fun {_ _} _ _ => ⟨_, 𝟙 _, Subsingleton.elim _ _⟩)

/-- `ε_f : f^* 𝒪_Y ⟶ 𝒪_X`, adjoint to `f^♯ : 𝒪_Y ⟶ f_* 𝒪_X`. -/
noncomputable def pullbackUnit (f : X ⟶ Y) :
    (pullback f).obj (SheafOfModules.unit Y.ringCatSheaf) ⟶
      SheafOfModules.unit X.ringCatSheaf :=
  SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom

instance (f : X ⟶ Y) : IsIso (pullbackUnit f) :=
  SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal (F := Opens.map f.base) _

theorem homEquiv_pullbackUnit (f : X ⟶ Y) :
    (pullbackPushforwardAdjunction f).homEquiv _ _ (pullbackUnit f) =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
  SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _

theorem pullbackComp_hom_pullbackUnit (f : X ⟶ Y) (g : Y ⟶ Z) :
    (pullbackComp f g).hom.app _ ≫ pullbackUnit (f ≫ g) =
      (pullback f).map (pullbackUnit g) ≫ pullbackUnit f := by
  rw [← cancel_epi ((pullbackComp f g).inv.app _), ← Category.assoc, Iso.inv_hom_id_app,
    Category.id_comp]
  apply ((pullbackPushforwardAdjunction (f ≫ g)).homEquiv _ _).injective
  rw [homEquiv_pullbackUnit, Adjunction.homEquiv_unit, Functor.map_comp,
    ← Category.assoc, ← unit_conjugateEquiv, conjugateEquiv_pullbackComp_inv, Category.assoc,
    ← (pushforwardComp f g).hom.naturality]
  have h := ((pullbackPushforwardAdjunction g).comp
    (pullbackPushforwardAdjunction f)).homEquiv_unit _ _
      ((pullback f).map (pullbackUnit g) ≫ pullbackUnit f)
  rw [Adjunction.comp_homEquiv] at h
  dsimp only [Equiv.trans_apply] at h
  rw [← Category.assoc]
  erw [← h]
  rw [Adjunction.homEquiv_naturality_left, homEquiv_pullbackUnit,
    Adjunction.homEquiv_naturality_right, homEquiv_pullbackUnit]
  rfl

theorem unit_hom_ext
    {φ ψ : SheafOfModules.unit X.ringCatSheaf ⟶ SheafOfModules.unit X.ringCatSheaf}
    (h : ∀ (U : (X.Opens)ᵒᵖ) (x : X.ringCatSheaf.obj.obj U),
      (φ.val.app U).hom x = (ψ.val.app U).hom x) : φ = ψ :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext (LinearMap.ext (h U)))

/-- The restriction `r|_U` of a global section. -/
noncomputable abbrev restrictTop (r : Γ(X, ⊤)) (U : (X.Opens)ᵒᵖ) : X.ringCatSheaf.obj.obj U :=
  X.ringCatSheaf.obj.map (homOfLE le_top).op (r : X.ringCatSheaf.obj.obj (Opposite.op ⊤))

/-- Multiplication by a global section `r` on `𝒪_X`. -/
noncomputable def gerbeMulSection (r : Γ(X, ⊤)) :
    SheafOfModules.unit X.ringCatSheaf ⟶ SheafOfModules.unit X.ringCatSheaf where
  val :=
    { app U := ModuleCat.ofHom
        (Y := ModuleCat.of (X.ringCatSheaf.obj.obj U) (X.ringCatSheaf.obj.obj U))
        { toFun x := x * restrictTop r U
          map_add' x y := add_mul x y _
          map_smul' a x := mul_assoc a x _ }
      naturality {U V} i := by
        refine ModuleCat.hom_ext (LinearMap.ext fun (x : X.ringCatSheaf.obj.obj U) => ?_)
        change X.ringCatSheaf.obj.map i x * restrictTop r V =
          X.ringCatSheaf.obj.map i (x * restrictTop r U)
        rw [map_mul, restrictTop, restrictTop, ← RingCat.comp_apply, ← Functor.map_comp]
        rfl }

theorem gerbeMulSection_app (r : Γ(X, ⊤)) (U : (X.Opens)ᵒᵖ) (x : X.ringCatSheaf.obj.obj U) :
    ((gerbeMulSection r).val.app U).hom x = x * restrictTop r U :=
  rfl

theorem gerbeMulSection_mul (r s : Γ(X, ⊤)) :
    gerbeMulSection (r * s) = gerbeMulSection r ≫ gerbeMulSection s := by
  refine unit_hom_ext fun U x => ?_
  change x * restrictTop (r * s) U = x * restrictTop r U * restrictTop s U
  rw [mul_assoc]
  exact congrArg (x * ·) ((X.ringCatSheaf.obj.map (homOfLE le_top).op).hom.map_mul r s)

theorem gerbeMulSection_one : gerbeMulSection (1 : Γ(X, ⊤)) = 𝟙 _ := by
  refine unit_hom_ext fun U x => ?_
  change x * restrictTop 1 U = x
  rw [restrictTop]
  exact (congrArg (x * ·) ((X.ringCatSheaf.obj.map (homOfLE le_top).op).hom.map_one)).trans
    (mul_one x)

theorem gerbeMulSection_injective {r s : Γ(X, ⊤)}
    (h : gerbeMulSection r = gerbeMulSection s) : r = s := by
  have := congrArg (fun φ => ((φ : SheafOfModules.Hom _ _).val.app (Opposite.op ⊤)).hom
    (1 : X.ringCatSheaf.obj.obj (Opposite.op ⊤))) h
  simp only [gerbeMulSection_app, one_mul, restrictTop, homOfLE_refl, op_id,
    CategoryTheory.Functor.map_id] at this
  exact this

theorem pullback_map_mulSection (f : X ⟶ Y) (r : Γ(Y, ⊤)) :
    (pullback f).map (gerbeMulSection r) ≫ pullbackUnit f =
      pullbackUnit f ≫ gerbeMulSection (f.appTop r) := by
  apply ((pullbackPushforwardAdjunction f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, homEquiv_pullbackUnit,
    Adjunction.homEquiv_naturality_right, homEquiv_pullbackUnit]
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext (LinearMap.ext fun (x : Y.ringCatSheaf.obj.obj U) => ?_))
  refine ((f.app U.unop).hom.map_mul x (restrictTop r U)).trans
    (congrArg (HMul.hMul ((f.app U.unop).hom x)) ?_)
  exact (CommRingCat.comp_apply _ _ r).symm.trans ((congrArg (fun g => g.hom r)
    (Scheme.Hom.naturality f (homOfLE (le_top : U.unop ≤ ⊤)).op)).trans
      (CommRingCat.comp_apply _ _ r))

/-- Multiplication by a global unit, as an automorphism of `𝒪_X`. -/
noncomputable def mulUnitIso (u : Γ(X, ⊤)ˣ) :
    SheafOfModules.unit X.ringCatSheaf ≅ SheafOfModules.unit X.ringCatSheaf where
  hom := gerbeMulSection u
  inv := gerbeMulSection ↑u⁻¹
  hom_inv_id := by rw [← gerbeMulSection_mul, Units.mul_inv, gerbeMulSection_one]
  inv_hom_id := by rw [← gerbeMulSection_mul, Units.inv_mul, gerbeMulSection_one]

/-- The pullback `h^* u` of a global unit. -/
noncomputable abbrev pullUnit (h : X ⟶ Y) (u : Γ(Y, ⊤)ˣ) : Γ(X, ⊤)ˣ :=
  Units.map (h.appTop.hom : Γ(Y, ⊤) →* Γ(X, ⊤)) u

/-- `f^* 𝒪 ≅ 𝒪 ≅ g^* 𝒪`, twisted by multiplication by the unit `u`. -/
noncomputable def unitTwist (f g : X ⟶ Y) (u : Γ(X, ⊤)ˣ) :
    (pullback f).obj (SheafOfModules.unit Y.ringCatSheaf) ≅
      (pullback g).obj (SheafOfModules.unit Y.ringCatSheaf) :=
  asIso (pullbackUnit f) ≪≫ mulUnitIso u ≪≫ (asIso (pullbackUnit g)).symm

theorem pullbackIsoComp_unitTwist (h : Z ⟶ X) (f g : X ⟶ Y) (u : Γ(X, ⊤)ˣ) :
    pullbackIsoComp h (unitTwist f g u) = unitTwist (h ≫ f) (h ≫ g) (pullUnit h u) := by
  apply Iso.ext
  have hf := pullbackComp_hom_pullbackUnit h f
  have hg := pullbackComp_hom_pullbackUnit h g
  have hm := pullback_map_mulSection h (u : Γ(X, ⊤))
  rw [← cancel_mono (pullbackUnit (h ≫ g))]
  simp only [pullbackIsoComp, unitTwist, mulUnitIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, asIso_hom, asIso_inv, Category.assoc, Functor.map_comp,
    IsIso.inv_hom_id, Category.comp_id, Functor.map_inv]
  have hf' : ((pullbackComp h f).app _).hom ≫ pullbackUnit (h ≫ f) =
      (pullback h).map (pullbackUnit f) ≫ pullbackUnit h := hf
  have hg' : ((pullbackComp h g).app _).hom ≫ pullbackUnit (h ≫ g) =
      (pullback h).map (pullbackUnit g) ≫ pullbackUnit h := hg
  rw [hg', IsIso.inv_hom_id_assoc, hm, ← reassoc_of% hf', Iso.inv_hom_id_assoc]
  rfl

theorem pullbackCongr_unit {f g : X ⟶ Y} (e : f = g) :
    (pullbackCongr e).app (SheafOfModules.unit Y.ringCatSheaf) = unitTwist f g 1 := by
  subst e
  apply Iso.ext
  simp only [unitTwist, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, mulUnitIso,
    Units.val_one, gerbeMulSection_one]
  erw [Category.id_comp, IsIso.hom_inv_id]
  rfl

theorem unitTwist_trans (f g k : X ⟶ Y) (u v : Γ(X, ⊤)ˣ) :
    unitTwist f g u ≪≫ unitTwist g k v = unitTwist f k (u * v) := by
  apply Iso.ext
  simp only [unitTwist, mulUnitIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv,
    Category.assoc, IsIso.inv_hom_id_assoc, Units.val_mul, gerbeMulSection_mul]
  rfl

theorem unitTwist_inj (f g : X ⟶ Y) {u v : Γ(X, ⊤)ˣ} :
    unitTwist f g u = unitTwist f g v ↔ u = v := by
  refine ⟨fun h => Units.ext (gerbeMulSection_injective ?_), fun h => h ▸ rfl⟩
  have h' := congrArg Iso.hom h
  simp only [unitTwist, mulUnitIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv,
    cancel_epi, cancel_mono] at h'
  exact h'

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.LinearizedInvertibleSheaf

open Limits CartesianMonoidalCategory MonObj Scheme.Modules

variable {S : Scheme.{u}} (G Z : Over S) [GrpObj G] [ModObj G Z]

/-- Characterisation (sensitive to both laws): `𝒪_Z` with `φ : σ^* 𝒪_Z ≅ 𝒪 ≅ pr₂^* 𝒪_Z`
multiplication by a unit `u` of `G ×_S Z` is a `G`-linearization iff `u` is a character:
`(e × id)^* u = 1` and `(m × id)^* u = (id × σ)^* u · pr₂₃^* u`. For `Z = S` this says that
`u : G → 𝔾_m` is a homomorphism.
Catalogue: rt-def-g-linearized-invertible-sheaf. -/
theorem unitTwist_iff (u : Γ((G ⊗ Z).left, ⊤)ˣ) :
    (∃ P : LinearizedInvertibleSheaf G Z, ∃ _ : P.L = SheafOfModules.unit Z.left.ringCatSheaf,
      HEq P.iso (unitTwist (γ[G, Z] : G ⊗ Z ⟶ Z).left (snd G Z).left u)) ↔
    pullUnit ((λ_ Z).inv ≫ η[G] ▷ Z).left u = 1 ∧
      pullUnit ((α_ G G Z).inv ≫ μ[G] ▷ Z).left u =
        pullUnit (G ◁ γ[G, Z]).left u * pullUnit (snd G (G ⊗ Z)).left u := by
  constructor
  · rintro ⟨⟨L, _, iso, hu, hc⟩, hL, hiso⟩
    subst hL
    obtain rfl := eq_of_heq hiso
    rw [pullbackIsoComp_unitTwist, pullbackCongr_unit] at hu
    rw [pullbackIsoComp_unitTwist, pullbackIsoComp_unitTwist, pullbackIsoComp_unitTwist,
      pullbackCongr_unit, pullbackCongr_unit, pullbackCongr_unit, unitTwist_trans,
      unitTwist_trans, unitTwist_trans, unitTwist_trans, _root_.one_mul, _root_.one_mul,
      _root_.mul_one] at hc
    exact ⟨(unitTwist_inj _ _).1 hu, (unitTwist_inj _ _).1 hc⟩
  · rintro ⟨hu, hc⟩
    refine ⟨⟨SheafOfModules.unit Z.left.ringCatSheaf, fun x => ⟨⊤, trivial,
      ⟨restrictUnitIso _⟩⟩, unitTwist _ _ u, ?_, ?_⟩, rfl, HEq.rfl⟩
    · rw [pullbackIsoComp_unitTwist, pullbackCongr_unit]
      exact (unitTwist_inj _ _).2 hu
    · rw [pullbackIsoComp_unitTwist, pullbackIsoComp_unitTwist, pullbackIsoComp_unitTwist,
        pullbackCongr_unit, pullbackCongr_unit, pullbackCongr_unit, unitTwist_trans,
        unitTwist_trans, unitTwist_trans, unitTwist_trans, _root_.one_mul, _root_.one_mul,
      _root_.mul_one]
      exact (unitTwist_inj _ _).2 hc

/-- Degenerate case: `𝒪_Z` with the trivial linearization `σ^* 𝒪_Z ≅ 𝒪 ≅ pr₂^* 𝒪_Z`.
Catalogue: rt-def-g-linearized-invertible-sheaf. -/
theorem exists_unit :
    ∃ P : LinearizedInvertibleSheaf G Z, P.L = SheafOfModules.unit Z.left.ringCatSheaf := by
  obtain ⟨P, h, -⟩ := (unitTwist_iff G Z 1).2
    ⟨by simp only [pullUnit, map_one], by simp only [pullUnit, map_one, _root_.mul_one]⟩
  exact ⟨P, h⟩

variable {G Z}

/-- Non-instance: on a nonempty `Z` the zero module carries no linearization; the structure
records an invertible sheaf, not an arbitrary module.
Catalogue: rt-def-g-linearized-invertible-sheaf. -/
theorem not_isZero [Nonempty Z.left] (P : LinearizedInvertibleSheaf G Z) : ¬ IsZero P.L := by
  intro hP
  obtain ⟨x⟩ := ‹Nonempty Z.left›
  obtain ⟨U, hx, ⟨e⟩⟩ := P.locallyTrivial x
  have hU : IsZero (SheafOfModules.unit (U : Scheme).ringCatSheaf) :=
    ((restrictFunctor U.ι).map_isZero hP).of_iso e.symm
  have : Nonempty (⊤ : (U : Scheme).Opens) := ⟨⟨⟨x, hx⟩, trivial⟩⟩
  have h1 := congrArg (fun φ => ((φ : SheafOfModules.Hom _ _).val.app (Opposite.op ⊤)).hom
    (1 : (U : Scheme).ringCatSheaf.obj.obj (Opposite.op ⊤))) (hU.eq_of_src (𝟙 _) 0)
  exact one_ne_zero (α := Γ((U : Scheme), ⊤)) h1

end AlgebraicGeometry.LinearizedInvertibleSheaf

end UnitTwist

namespace CategoryTheory.BandedGerbe

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {𝒜 : Cᵒᵖ ⥤ CommGrpCat.{w₁}}

/-- Characterisation: the automorphism groups of objects of a banded gerbe are abelian (they are
the band).
Catalogue: rt-def-gerbe-banded-sheaf-units. -/
theorem aut_mul_comm (G : BandedGerbe.{u₁, v₁, w₁, v₂} J 𝒜) (U : C) (E : G.F.obj ⟨op U⟩)
    (f g : Aut E) : f * g = g * f := by
  obtain ⟨a, rfl⟩ := (G.band U E).surjective f
  obtain ⟨b, rfl⟩ := (G.band U E).surjective g
  rw [← map_mul, mul_comm, map_mul]

/-- Degenerate case: for the trivial topology (only maximal sieves cover) every fibre of a
gerbe is nonempty.
Catalogue: rt-def-gerbe-banded-sheaf-units. -/
theorem nonempty_of_trivial (G : BandedGerbe.{u₁, v₁, w₁, v₂} (GrothendieckTopology.trivial C) 𝒜)
    (U : C) : Nonempty (G.F.obj ⟨op U⟩) := by
  obtain ⟨S, hS, h⟩ := G.locally_nonempty U
  exact h (𝟙 U) (by rw [GrothendieckTopology.trivial_covering.1 hS]; trivial)

/-- Degenerate case: for the trivial topology any two objects of a fibre are isomorphic (the
gerbe is neutral, each fibre equivalent to the band as a one-object groupoid).
Catalogue: rt-def-gerbe-banded-sheaf-units. -/
theorem nonempty_iso_of_trivial
    (G : BandedGerbe.{u₁, v₁, w₁, v₂} (GrothendieckTopology.trivial C) 𝒜) (U : C)
    (E E' : G.F.obj ⟨op U⟩) : Nonempty (E ≅ E') := by
  obtain ⟨S, hS, h⟩ := G.locally_connected U E E'
  obtain ⟨e⟩ := h (𝟙 U) (by rw [GrothendieckTopology.trivial_covering.1 hS]; trivial)
  let i := Cat.Hom.toNatIso (G.F.mapId ⟨op U⟩)
  exact ⟨(i.app E).symm ≪≫ e ≪≫ i.app E'⟩

/-- Where the empty sieve covers, the band is trivial.
Catalogue: rt-def-gerbe-banded-sheaf-units. -/
theorem subsingleton_of_bot_mem (G : BandedGerbe.{u₁, v₁, w₁, v₂} J 𝒜) {U : C} (h : ⊥ ∈ J U)
    (E : G.F.obj ⟨op U⟩) : Subsingleton (𝒜.obj (op U)) := by
  have := G.isStack
  have h1 := (G.F.isStackFor_iff _).1 (G.F.isStackFor' ⊥ h)
  have : Subsingleton (Aut E) := ⟨fun a b => Iso.ext
    ((G.F.toDescentData fun f : (⊥ : Sieve U).arrows.category => f.obj.hom).map_injective
      (Pseudofunctor.DescentData.hom_ext fun i => i.property.elim))⟩
  exact (G.band U E).toEquiv.subsingleton

end CategoryTheory.BandedGerbe

namespace AlgebraicGeometry.Scheme

variable {k : CommRingCat.{u}} (X : Scheme.{u}) (π : X ⟶ Spec k)

/-- Agreement: on `X_cr^(ii)` the Zariski crystalline topology is coarser than the étale
crystalline topology restricted to `X_cr^(ii)`, since open immersions are étale.
Catalogue: rt-def-zariski-crystalline-site-picard-2-groupoid-gerbes. -/
theorem zariskiCrystallineTopology_le :
    X.zariskiCrystallineTopology π ≤ (etalePrecoverage.comap
      (ObjectProperty.ι _ ⋙ Crystalline.toScheme X π)).toGrothendieck :=
  Precoverage.toGrothendieck_mono (Precoverage.comap_monotone
    (precoverage_mono (P := @IsOpenImmersion) (Q := @Etale) fun _ _ _ _ => inferInstance))

variable {X π}

/-- Degenerate case: a pair `(S, Ŝ)` of `X_cr^(ii)` with `O(Ŝ)` the zero ring (`Ŝ = ∅`) is covered
by the empty sieve.
Catalogue: rt-def-zariski-crystalline-site-picard-2-groupoid-gerbes. -/
theorem bot_mem_zariskiCrystallineTopology (T : Crystalline.variant X π @IsOpenImmersion)
    [Subsingleton T.obj.obj.ring] : ⊥ ∈ X.zariskiCrystallineTopology π T := by
  have : IsEmpty ((ObjectProperty.ι _ ⋙ Crystalline.toScheme X π).obj T) :=
    inferInstanceAs (IsEmpty (PrimeSpectrum T.obj.obj.ring))
  rw [← Sieve.generate_bot]
  apply Precoverage.generate_mem_toGrothendieck
  change Presieve.map _ ⊥ ∈ zariskiPrecoverage _
  rw [Presieve.map_bot]
  exact bot_mem_precoverage _ _

/-- Degenerate case: over a pair with `O(Ŝ) = 0` every object of a Zariski crystalline gerbe has
only the identity automorphism (its automorphisms are the band `O(Ŝ)ˣ = 1`).
Catalogue: rt-def-zariski-crystalline-site-picard-2-groupoid-gerbes. -/
theorem ZariskiCrystallineGerbe.subsingleton_aut (G : X.ZariskiCrystallineGerbe π)
    (T : Crystalline.variant X π @IsOpenImmersion) [Subsingleton T.obj.obj.ring]
    (E : G.F.obj ⟨op T⟩) : Subsingleton (Aut E) := by
  have : Subsingleton (((ObjectProperty.ι _).op ⋙ crystallineUnits X π).obj (op T)) :=
    ⟨fun a b => Units.ext (Subsingleton.elim (α := T.obj.obj.ring) a.val b.val)⟩
  exact (G.band T E).symm.toEquiv.subsingleton

/-- Characterisation: over a pair with `O(Ŝ) ≠ 0` the automorphism group of any object of a
Zariski crystalline gerbe contains `-1 ≠ 1` when `2 ≠ 0` in `O(Ŝ)`: the band is `O*`, not
trivial.
Catalogue: rt-def-zariski-crystalline-site-picard-2-groupoid-gerbes. -/
theorem ZariskiCrystallineGerbe.band_neg_one_ne_one (G : X.ZariskiCrystallineGerbe π)
    (T : Crystalline.variant X π @IsOpenImmersion) (h2 : (2 : T.obj.obj.ring) ≠ 0)
    (E : G.F.obj ⟨op T⟩) : G.band T E (-1 : (T.obj.obj.ring)ˣ) ≠ 1 := by
  intro h
  rw [← map_one (G.band T E)] at h
  have h1 : (-1 : T.obj.obj.ring) = 1 := congrArg Units.val ((G.band T E).injective h)
  apply h2
  rw [eq_comm, ← sub_eq_zero, sub_neg_eq_add, one_add_one_eq_two] at h1
  exact h1

variable (X π)

/-- On a square-zero element the exponential is `exp(x) = 1 + x` (with inverse `1 - x`).
Catalogue: rt-con-rigidified-crystalline-gerbes-x-via-i-cr-gerbes. -/
theorem crystallineExp_app_of_sq_eq_zero [Algebra ℚ k] (T : (X.Crystalline π)ᵒᵖ)
    (x : Multiplicative T.unop.obj.ideal) (hx : (x.toAdd : T.unop.obj.ring) ^ 2 = 0) :
    ((crystallineExp X π).app T).hom x =
      (⟨1 + (x.toAdd : T.unop.obj.ring), 1 - (x.toAdd : T.unop.obj.ring),
        by linear_combination (-1 : T.unop.obj.ring) * hx,
        by linear_combination (-1 : T.unop.obj.ring) * hx⟩ : (T.unop.obj.ring)ˣ) := by
  let _ := T.unop.ratModule
  apply Units.ext
  change IsNilpotent.exp (x.toAdd : T.unop.obj.ring) = 1 + (x.toAdd : T.unop.obj.ring)
  rw [IsNilpotent.exp_eq_sum hx]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]

/-- Degenerate case: on a pair `(S, S)` (ideal `0`) the exponential is trivial.
Catalogue: rt-con-rigidified-crystalline-gerbes-x-via-i-cr-gerbes. -/
theorem crystallineExp_app_of_ideal_eq_bot [Algebra ℚ k] (T : (X.Crystalline π)ᵒᵖ)
    (hT : T.unop.obj.ideal = ⊥) (x : Multiplicative T.unop.obj.ideal) :
    ((crystallineExp X π).app T).hom x = (1 : (T.unop.obj.ring)ˣ) := by
  let _ := T.unop.ratModule
  have h0 : (x.toAdd : T.unop.obj.ring) = 0 :=
    Ideal.mem_bot.1 (hT ▸ x.toAdd.2 : (x.toAdd : T.unop.obj.ring) ∈ (⊥ : Ideal T.unop.obj.ring))
  apply Units.ext
  change IsNilpotent.exp (x.toAdd : T.unop.obj.ring) = 1
  rw [h0, IsNilpotent.exp_zero]

variable {X π} [IsLocallyNoetherian X] {sh : CommRingCat.UpperShriek.{u}}
  {C : X.CrystallineGerbe π}

/-- Characterisation: through `iso φ E`, `φ^!` of multiplication by `f` on `M(E)` is multiplication
by `φ^* f` on `M(φ^* E)`. Combines `map_band` at `T` and `T'`, `iso_natural`
and `C.band_map`.
Catalogue: rt-def-twisted-d-module. -/
theorem TwistedDCrystal.iso_hom_comp_map_smul (M : TwistedDCrystal X π sh C)
    {T T' : X.Crystalline π} (φ : T ⟶ T') (E : C.F.obj ⟨op T'⟩) (f : (T'.obj.ring)ˣ) :
    (M.iso φ E).hom ≫ (sh.functor φ.hom.ringHom φ.hom.quasiFinite φ.hom.finiteType).map
        ((f : T'.obj.ring) • 𝟙 ((M.obj T').obj E)) =
      (φ.hom.ringHom.hom (f : T'.obj.ring) • 𝟙 _) ≫ (M.iso φ E).hom := by
  rw [← M.map_band T' E f, ← M.iso_natural φ (C.band T' E f).hom]
  congr 1
  have h : (C.F.map φ.op.toLoc).toFunctor.map (C.band T' E f).hom = _ :=
    congrArg Iso.hom (C.band_map φ E f)
  rw [h]
  exact M.map_band T _ _

/-- Characterisation: the band element `-1` forces `φ^!` to send `-id` on `M(E)` to `-id`, although `UpperShriek.functor` is not
assumed additive. Combines `map_band`, `iso_natural` and `C.band_map` (through
`iso_hom_comp_map_smul`).
Catalogue: rt-def-twisted-d-module. -/
theorem TwistedDCrystal.map_neg_id (M : TwistedDCrystal X π sh C) {T T' : X.Crystalline π}
    (φ : T ⟶ T') (E : C.F.obj ⟨op T'⟩) :
    (sh.functor φ.hom.ringHom φ.hom.quasiFinite φ.hom.finiteType).map (-𝟙 ((M.obj T').obj E)) =
      -𝟙 _ := by
  have h := M.iso_hom_comp_map_smul φ E (-1)
  rw [Units.val_neg, Units.val_one, map_neg, map_one, neg_one_smul, neg_one_smul,
    Preadditive.neg_comp, Category.id_comp] at h
  rw [← cancel_epi (M.iso φ E).hom, h, Preadditive.comp_neg, Category.comp_id]

end AlgebraicGeometry.Scheme

/-- Characterisation: the action (347) is `τ` followed by the counit `Hom_A(B, M) → M`,
`g ↦ g(1)`, of restriction ⊣ coextension of scalars.
Catalogue: rt-con-rewriting-twisted-d-crystal-d-r-module-datum. -/
theorem ModuleCat.twistedAction_eq {A B : CommRingCat.{u}} (p : A ⟶ B) {N : ModuleCat.{u} B}
    {M : ModuleCat.{u} A} (τ : N ⟶ (ModuleCat.coextendScalars p.hom).obj M) :
    ModuleCat.twistedAction p τ = (ModuleCat.restrictScalars p.hom).map τ ≫
      (ModuleCat.restrictCoextendScalarsAdj p.hom).counit.app M := by
  rw [ModuleCat.twistedAction, Adjunction.homEquiv_counit]

/-- The action (347) on an element is `n ↦ τ(n)(1)`.
Catalogue: rt-con-rewriting-twisted-d-crystal-d-r-module-datum. -/
theorem ModuleCat.twistedAction_apply {A B : CommRingCat.{u}} (p : A ⟶ B) {N : ModuleCat.{u} B}
    {M : ModuleCat.{u} A} (τ : N ⟶ (ModuleCat.coextendScalars p.hom).obj M) (n : N) :
    (ModuleCat.twistedAction p τ).hom n = τ.hom n (1 : B) :=
  rfl

/-- Degenerate case `p = 𝟙 A`: the action is `τ` followed by `Hom_A(A, M) ≅ M`, i.e. `τ(n)` is
`a ↦ a • action(n)`.
Catalogue: rt-con-rewriting-twisted-d-crystal-d-r-module-datum. -/
theorem ModuleCat.twistedAction_id_smul {A : CommRingCat.{u}} {N M : ModuleCat.{u} A}
    (τ : N ⟶ (ModuleCat.coextendScalars (𝟙 A : A ⟶ A).hom).obj M) (n : N) (a : A) :
    τ.hom n a = a • (ModuleCat.twistedAction (𝟙 A) τ).hom n := by
  rw [ModuleCat.twistedAction_apply]
  have h := (ModuleCat.CoextendScalars.equiv (𝟙 A : A ⟶ A).hom M (τ.hom n)).map_smul a (1 : A)
  refine (congrArg _ ?_).trans h
  change a = a * 1
  rw [mul_one]

/-- Characterisation: the action (347) determines `τ` (the adjunction is a bijection).
Catalogue: rt-con-rewriting-twisted-d-crystal-d-r-module-datum. -/
theorem ModuleCat.twistedAction_injective {A B : CommRingCat.{u}} (p : A ⟶ B)
    {N : ModuleCat.{u} B} {M : ModuleCat.{u} A}
    {τ τ' : N ⟶ (ModuleCat.coextendScalars p.hom).obj M}
    (h : ModuleCat.twistedAction p τ = ModuleCat.twistedAction p τ') : τ = τ' :=
  ((ModuleCat.restrictCoextendScalarsAdj p.hom).homEquiv N M).symm.injective h

namespace AlgebraicGeometry

/-- `O_X`, the unit `Bimod.regular` of `Mdi(X, O)`, is a flat
Diff-bimodule (`R` acts on itself by multiplication).
Catalogue: rt-def-flat-diff-bimodule. -/
theorem flatDiffBimodule_unit (k R : Type u) [CommRing k] [CommRing R] [Algebra k R] :
    flatDiffBimodule k R (𝟙_ (DiffBimod k R)) := by
  have h : Module.compHom (𝟙_ (DiffBimod k R)).obj.X
      (actLeftRingHom k R (𝟙_ (DiffBimod k R)).obj) = (Semiring.toModule : Module R R) :=
    Module.ext' _ _ fun _ _ => rfl
  unfold flatDiffBimodule
  rw [h]
  exact inferInstanceAs (Module.Flat R R)

open Polynomial

/-- `A ↦ a ⊗ 1`. -/
abbrev tensorLeft : ℚ[X] →ₐ[ℚ] ℚ[X] ⊗[ℚ] ℚ[X] := Algebra.TensorProduct.includeLeft

/-- `A ↦ 1 ⊗ a`. -/
abbrev tensorRight : ℚ[X] →ₐ[ℚ] ℚ[X] ⊗[ℚ] ℚ[X] := Algebra.TensorProduct.includeRight

/-- `A ⊗_ℚ A` for `A = ℚ[X]` as an `O_X`-bimodule: `a` acts on the left by `a ⊗ 1`, on the right
by `1 ⊗ a`. -/
def tensorSquareBimod : Bimod (structureMon ℚ ℚ[X]) (structureMon ℚ ℚ[X]) where
  X := ModuleCat.of ℚ (ℚ[X] ⊗[ℚ] ℚ[X])
  actLeft := ModuleCat.ofHom (LinearMap.mul' ℚ (ℚ[X] ⊗[ℚ] ℚ[X]) ∘ₗ
    TensorProduct.map tensorLeft.toLinearMap LinearMap.id)
  actRight := ModuleCat.ofHom (LinearMap.mul' ℚ (ℚ[X] ⊗[ℚ] ℚ[X]) ∘ₗ
    TensorProduct.map LinearMap.id tensorRight.toLinearMap)
  one_actLeft := ModuleCat.MonoidalCategory.tensor_ext fun r (m : ℚ[X] ⊗[ℚ] ℚ[X]) => by
    change tensorLeft (algebraMap ℚ ℚ[X] r) * m = r • m
    rw [AlgHom.commutes]
    exact (Algebra.smul_def (r : ℚ) m).symm
  left_assoc := ModuleCat.MonoidalCategory.tensor_ext₃' fun (a b : ℚ[X])
      (m : ℚ[X] ⊗[ℚ] ℚ[X]) => by
    change tensorLeft (a * b) * m = tensorLeft a * (tensorLeft b * m)
    rw [map_mul, mul_assoc]
  actRight_one := ModuleCat.MonoidalCategory.tensor_ext fun (m : ℚ[X] ⊗[ℚ] ℚ[X]) r => by
    change m * tensorRight (algebraMap ℚ ℚ[X] r) = r • m
    rw [AlgHom.commutes, mul_comm]
    exact (Algebra.smul_def (r : ℚ) m).symm
  right_assoc := ModuleCat.MonoidalCategory.tensor_ext₃ fun (m : ℚ[X] ⊗[ℚ] ℚ[X])
      (a b : ℚ[X]) => by
    change m * tensorRight (a * b) = m * tensorRight a * tensorRight b
    rw [map_mul, mul_assoc]
  middle_assoc := ModuleCat.MonoidalCategory.tensor_ext₃' fun (a : ℚ[X])
      (m : ℚ[X] ⊗[ℚ] ℚ[X]) (b : ℚ[X]) => by
    change tensorLeft a * m * tensorRight b = tensorLeft a * (m * tensorRight b)
    exact mul_assoc _ _ _

/-- Non-instance: `A ⊗ A` itself, for `A = ℚ[X]`, is not a Diff-bimodule: `ad(X)` is
multiplication by `X ⊗ 1 - 1 ⊗ X`, and no power of it kills `1`.
Catalogue: rt-def-flat-diff-bimodule. -/
theorem tensorSquareBimod_not_mem_diffBimodule : ¬ diffBimodule ℚ ℚ[X] tensorSquareBimod := by
  intro h
  obtain ⟨n, hn⟩ := h (1 : ℚ[X] ⊗[ℚ] ℚ[X])
  have key : ∀ (m : ℕ) (x : ℚ[X] ⊗[ℚ] ℚ[X]), (List.replicate m (X : ℚ[X])).foldl
      (fun x a => tensorSquareBimod.actLeft.hom (a ⊗ₜ[ℚ] x) -
        tensorSquareBimod.actRight.hom (x ⊗ₜ[ℚ] a)) x =
      (tensorLeft X - tensorRight X) ^ m * x := by
    intro m
    induction m with
    | zero => intro x; rw [pow_zero, one_mul]; rfl
    | succ m ih =>
      intro x
      refine (ih (tensorLeft X * x - x * tensorRight X)).trans ?_
      rw [pow_succ, mul_assoc, mul_comm x (tensorRight X), ← sub_mul]
  have h1 := (key n 1).symm.trans (hn _ List.length_replicate)
  rw [mul_one] at h1
  have h2 := congrArg (Algebra.TensorProduct.lift (aeval (1 : ℚ)) (aeval (0 : ℚ))
    fun _ _ => Commute.all _ _) h1
  simp only [map_pow, map_sub, tensorLeft, tensorRight,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.lift_tmul, aeval_X, map_one, mul_one, one_mul, sub_zero,
    one_pow] at h2
  exact one_ne_zero h2

/-- `ℚ[X]/(X)`. -/
abbrev QuotX : Type := ℚ[X] ⧸ Ideal.span {(X : ℚ[X])}

/-- `ℚ[X] → ℚ[X]/(X)`. -/
abbrev quotXMk : ℚ[X] →ₐ[ℚ] QuotX := Ideal.Quotient.mkₐ ℚ _

/-- `ℚ[X]/(X)` as a symmetric `O_X`-bimodule, `X = Spec ℚ[X]`: `a` acts on both sides by
multiplication by the class of `a`. -/
def quotXBimod : Bimod (structureMon ℚ ℚ[X]) (structureMon ℚ ℚ[X]) where
  X := ModuleCat.of ℚ QuotX
  actLeft := ModuleCat.ofHom (LinearMap.mul' ℚ QuotX ∘ₗ
    TensorProduct.map quotXMk.toLinearMap LinearMap.id)
  actRight := ModuleCat.ofHom (LinearMap.mul' ℚ QuotX ∘ₗ
    TensorProduct.map LinearMap.id quotXMk.toLinearMap)
  one_actLeft := ModuleCat.MonoidalCategory.tensor_ext fun r (m : QuotX) => by
    change quotXMk (algebraMap ℚ ℚ[X] r) * m = r • m
    rw [AlgHom.commutes]
    exact (Algebra.smul_def (r : ℚ) m).symm
  left_assoc := ModuleCat.MonoidalCategory.tensor_ext₃' fun (a b : ℚ[X]) (m : QuotX) => by
    change quotXMk (a * b) * m = quotXMk a * (quotXMk b * m)
    rw [map_mul, mul_assoc]
  actRight_one := ModuleCat.MonoidalCategory.tensor_ext fun (m : QuotX) r => by
    change m * quotXMk (algebraMap ℚ ℚ[X] r) = r • m
    rw [AlgHom.commutes, mul_comm]
    exact (Algebra.smul_def (r : ℚ) m).symm
  right_assoc := ModuleCat.MonoidalCategory.tensor_ext₃ fun (m : QuotX) (a b : ℚ[X]) => by
    change m * quotXMk (a * b) = m * quotXMk a * quotXMk b
    rw [map_mul, mul_assoc]
  middle_assoc := ModuleCat.MonoidalCategory.tensor_ext₃' fun (a : ℚ[X]) (m : QuotX)
      (b : ℚ[X]) => by
    change quotXMk a * m * quotXMk b = quotXMk a * (m * quotXMk b)
    exact mul_assoc _ _ _

/-- The symmetric bimodule `ℚ[X]/(X)` is a Diff-bimodule: every `ad(a)` is zero, so a single
commutator (`n = 1`) kills each element. -/
theorem quotXBimod_mem_diffBimodule : diffBimodule ℚ ℚ[X] quotXBimod := by
  intro (m : QuotX)
  refine ⟨1, fun l hl => ?_⟩
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hl
  change quotXMk a * m - m * quotXMk a = 0
  rw [mul_comm, sub_self]

/-- `ℚ[X]/(X)` as an object of `Mdi(X, O) = DiffBimod ℚ ℚ[X]`. -/
def quotXDiffBimod : DiffBimod ℚ ℚ[X] := ⟨quotXBimod, quotXBimod_mem_diffBimodule⟩

/-- Non-instance: the Diff-bimodule `ℚ[X]/(X)` (symmetric, `R = ℚ[X]`) is not flat: it is
torsion as a left `O_X`-module, `X` killing the class of `1`.
Catalogue: rt-def-flat-diff-bimodule. -/
theorem not_flatDiffBimodule_quotXDiffBimod : ¬ flatDiffBimodule ℚ ℚ[X] quotXDiffBimod := by
  intro h
  let _ : Module ℚ[X] quotXDiffBimod.obj.X :=
    Module.compHom quotXDiffBimod.obj.X (actLeftRingHom ℚ ℚ[X] quotXDiffBimod.obj)
  have hreg : IsSMulRegular quotXDiffBimod.obj.X (X : ℚ[X]) :=
    @Module.Flat.isSMulRegular_of_isRegular _ _ _ _ _ _ (IsRegular.of_ne_zero X_ne_zero) h
  have h0 : (X : ℚ[X]) • (1 : QuotX) = (X : ℚ[X]) • (0 : QuotX) := by
    change quotXMk X * 1 = quotXMk X * 0
    rw [mul_zero, mul_one]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  have h1 : (1 : QuotX) = 0 := hreg h0
  have hne : Ideal.span {(X : ℚ[X])} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact not_isUnit_X
  have := Ideal.Quotient.nontrivial_iff.2 hne
  exact one_ne_zero h1

end AlgebraicGeometry

namespace Algebra

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- Agreement (rank one): for an `A`-linear 1-form `θ`, `∇_ξ = ξ + θ(ξ)` on `O` is a
projectively flat connection with curvature `ω(ξ, η) = ξ(θη) - η(θξ) - θ[ξ, η]` (`dθ`),
nonzero in general: twisted, not flat.
Catalogue: rt-def-twisted-d-module-3. -/
theorem ProjectivelyFlatConnection.exists_rankOne (θ : Derivation k A A →ₗ[A] A) :
    ∃ P : ProjectivelyFlatConnection k A A, (∀ ξ m, P.conn ξ m = ξ m + θ ξ * m) ∧
      ∀ ξ η, P.twist ξ η = ξ (θ η) - η (θ ξ) - θ ⁅ξ, η⁆ := by
  refine ⟨{
    conn := fun ξ =>
      { toFun := fun m => ξ m + θ ξ * m
        map_add' := fun m m' => by simp only [map_add]; ring
        map_smul' := fun c m => by
          rw [Derivation.map_smul, RingHom.id_apply, smul_add, Algebra.smul_def c m,
            Algebra.smul_def c (ξ m), Algebra.smul_def c (θ ξ * m)]
          ring }
    conn_add := fun ξ η => LinearMap.ext fun m => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
        Derivation.add_apply]; ring
    conn_smul := fun a ξ m => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, Derivation.smul_apply,
        smul_eq_mul]; ring
    leibniz := fun ξ a m => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, Derivation.leibniz]; ring
    twist := fun ξ η => ξ (θ η) - η (θ ξ) - θ ⁅ξ, η⁆
    curvature := fun ξ η m => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, map_add, Derivation.leibniz,
        Derivation.commutator_apply]; ring },
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- Non-instance: the zero operator on `ℚ[X]` is not a connection (Leibniz fails for
`d/dX` on `X · 1`).
Catalogue: rt-def-twisted-d-module-3. -/
theorem ProjectivelyFlatConnection.not_conn_eq_zero :
    ¬ ∃ P : ProjectivelyFlatConnection ℚ (Polynomial ℚ) (Polynomial ℚ), ∀ ξ, P.conn ξ = 0 := by
  rintro ⟨P, hP⟩
  have h := P.leibniz Polynomial.derivative' Polynomial.X 1
  rw [hP] at h
  simp only [LinearMap.zero_apply, add_zero, Polynomial.derivative'_apply,
    Polynomial.derivative_X, smul_eq_mul, mul_one, mul_zero] at h
  exact zero_ne_one h

end Algebra

namespace ComplementaryLemmas.Crystal

open AlgebraicGeometry Scheme Limits

variable {k : CommRingCat.{u}} {X : Scheme.{u}} {π : X ⟶ Spec k} [IsLocallyNoetherian X]

/-- `f^!` takes zero to zero. -/
theorem isZero_functor_obj (sh : CommRingCat.UpperShriek.{u}) {A B : CommRingCat.{u}}
    [IsNoetherianRing A] (f : A ⟶ B) (hq : f.hom.QuasiFinite) (ht : f.hom.FiniteType)
    {M : ModuleCat.{u} A} (hM : IsZero M) : IsZero ((sh.functor f hq ht).obj M) := by
  obtain ⟨_, g, h, _, _, _, e⟩ := UpperShriek.exists_functor_iso f hq ht
  obtain ⟨e⟩ := e sh
  refine IsZero.of_iso ?_ (e.app M)
  exact (ModuleCat.extendScalars h.hom).map_isZero ((ModuleCat.coextendScalars g.hom).map_isZero hM)

/-- Each crystalline gerbe has twisted D-crystals, at least the zero one.
Catalogue: rt-def-twisted-d-module. -/
theorem nonempty_twistedDCrystal (sh : CommRingCat.UpperShriek.{u}) (C : X.CrystallineGerbe π) :
    Nonempty (TwistedDCrystal X π sh C) := by
  have h0 (T : X.Crystalline π) : IsZero (ModuleCat.of T.obj.ring PUnit.{u + 1}) :=
    ModuleCat.isZero_of_subsingleton _
  have h1 {T T' : X.Crystalline π} (φ : T ⟶ T') :=
    isZero_functor_obj sh φ.hom.ringHom φ.hom.quasiFinite φ.hom.finiteType (h0 T')
  exact ⟨{
    obj T := (Functor.const _).obj (ModuleCat.of T.obj.ring PUnit.{u + 1})
    map_band T E f := (h0 T).eq_of_src _ _
    iso {T T'} φ E := (h0 T).iso (h1 φ)
    iso_natural {T _} φ _ _ e := (h0 T).eq_of_src _ _
    iso_comp {T _ _} φ ψ E := (h0 T).eq_of_src _ _ }⟩

/-- The invertible modules `E` form a crystalline gerbe, and `E ↦ E ⊗ M` is a twisted D-crystal on
it for each D-crystal `M`.
Catalogue: rt-def-twisted-d-module. -/
theorem exists_twistedDCrystal {sh : CommRingCat.UpperShriek.{u}} (M : DCrystal sh X π) :
    ∃ (C : X.CrystallineGerbe π) (S : ∀ T, C.F.obj ⟨op T⟩ ⥤ ModuleCat.{u} T.obj.ring)
      (N : TwistedDCrystal X π sh C), (∀ T E (f : (T.obj.ring)ˣ),
        (S T).map (C.band T E f).hom = (f : T.obj.ring) • 𝟙 _) ∧
      (∀ (T : X.Crystalline π) (L : ModuleCat.{u} T.obj.ring),
        Module.Invertible T.obj.ring L ↔ ∃ E, Nonempty ((S T).obj E ≅ L)) ∧
      ∀ T, Nonempty (N.obj T ≅ S T ⋙ tensorRight (M.obj T)) := by
  let L := lineStack (crystallineStructurePresheaf X π)
  refine ⟨gerbe L, sections L, twist L M, fun T E f => ?_, fun T P => ⟨L.exists_obj P, ?_⟩,
    fun T => ⟨Iso.refl _⟩⟩
  · exact ModuleCat.hom_ext (LinearMap.ext (L.band_apply E f))
  · rintro ⟨E, ⟨e⟩⟩
    have : Module.Invertible T.obj.ring ((sections L T).obj E) := L.invertible E
    exact Module.Invertible.congr e.toLinearEquiv

/-- On the affine line there are twisted D-crystals other than zero.
Catalogue: rt-def-twisted-d-module. -/
theorem exists_nontrivial_twistedDCrystal (k : CommRingCat.{u}) [IsNoetherianRing k]
    [Nontrivial k] : ∃ (C : (Spec (.of (Polynomial k))).CrystallineGerbe (UpperShriek.lineMap k))
      (N : TwistedDCrystal _ _ upperShriek C) (T : _) (E : C.F.obj ⟨op T⟩),
        Nontrivial ((N.obj T).obj E) := by
  obtain ⟨C, S, N, -, hL, hN⟩ :=
    exists_twistedDCrystal (UpperShriek.lineCrystal (UpperShriek.topForms k))
  let T := UpperShriek.lineSelf k
  obtain ⟨E, ⟨e⟩⟩ := (hL T (ModuleCat.of _ T.obj.ring)).1 inferInstance
  obtain ⟨i⟩ := hN T
  obtain ⟨e'⟩ := UpperShriek.nonempty_lineCrystal_obj_iso (UpperShriek.topForms k)
  have b : (N.obj T).obj E ≅ ModuleCat.of T.obj.ring T.obj.ring := i.app E ≪≫ (e ⊗ᵢ e') ≪≫ λ_ _
  exact ⟨C, N, T, E, b.toLinearEquiv.toEquiv.nontrivial_congr.2
    (inferInstanceAs (Nontrivial (Polynomial k)))⟩

end ComplementaryLemmas.Crystal
