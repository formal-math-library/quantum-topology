import Canon.AlgebraicTopology.TQFT.OpenClosed.Hochschild
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.SimpleModule.Basic

open CategoryTheory Limits

universe u

namespace CategoryTheory.FrobeniusTrace

variable {K : Type*} [Field K] {B : Type*} [Category B] [Preadditive B] [Linear K B]
  (θ : FrobeniusTrace K B)

/-- Characterisation of `j^b`: `θ_a(j^b(ψ)_a ≫ x) = tr_{O_ab}(z ↦ ψ ≫ z ≫ x)`. -/
theorem trace_cardyCentre_comp {a b : B} (ψ : b ⟶ b) (x : a ⟶ a) :
    θ.trace a ((θ.cardyCentre ψ).app a ≫ x) =
      LinearMap.trace K (b ⟶ a) (Linear.leftComp K a ψ ∘ₗ Linear.rightComp K b x) := by
  have := θ.finiteDimensional a a
  refine (LinearMap.BilinForm.apply_toDual_symm_apply (B := θ.pairing a) _ x).trans ?_
  simp only [cardyFunctional, LinearMap.comp_apply]
  congr 1

/-- Easiest instance (`x = 𝟙`): `θ_a(j^b(ψ)_a) = tr_{O_ab}(z ↦ ψ ≫ z)`. -/
theorem trace_cardyCentre {a b : B} (ψ : b ⟶ b) :
    θ.trace a ((θ.cardyCentre ψ).app a) =
      LinearMap.trace K (b ⟶ a) (Linear.leftComp K a ψ) := by
  have h := θ.trace_cardyCentre_comp ψ (𝟙 a)
  rw [Category.comp_id] at h
  rw [h]
  congr 1
  ext z
  simp

/-- Degenerate case: `j^b(0) = 0`. -/
theorem cardyCentre_zero (b : B) : θ.cardyCentre (0 : b ⟶ b) = 0 := by
  refine CatCenter.ext _ _ fun a => ?_
  rw [show (0 : CatCenter B).app a = 0 from NatTrans.app_zero a]
  refine θ.nondegenerate _ fun x => ?_
  have h0 : Linear.leftComp K a (0 : b ⟶ b) = 0 := by
    ext z
    simp only [Linear.leftComp_apply, Limits.zero_comp, LinearMap.zero_apply]
  rw [θ.trace_cardyCentre_comp, h0, LinearMap.zero_comp, map_zero]

end CategoryTheory.FrobeniusTrace

namespace OpenSectorAlgebra

open CategoryTheory

variable {K : Type*} [Field K] {B₀ : Type*} (A : OpenSectorAlgebra K B₀)

/-- Inhabitant and agreement bridge: the boundary category of an open sector algebra with
perfect pairings (Moore–Segal (2.4)-(2.5)) is a Frobenius category with the traces `θ_a`. -/
noncomputable def frobeniusTrace (h : A.HasPerfectPairing) :
    FrobeniusTrace K A.BoundaryCondition where
  trace (a : B₀) := A.trace a
  trace_comp_comm {a b : B₀} f g := h.symm a b g f
  finiteDimensional (a b : B₀) :=
    have := h.isPerfPair b a
    have : Module.IsReflexive K (A.O b a) := .of_isPerfPair (A.pairing b a)
    inferInstanceAs (FiniteDimensional K (A.O b a))
  nondegenerate {a b : B₀} (f : A.O b a) hf := by
    have := h.isPerfPair a b
    refine (LinearMap.IsPerfPair.bijective_right (p := A.pairing a b)).1 ?_
    rw [map_zero]
    exact LinearMap.ext fun g => hf g

/-- Agreement: the traces of `frobeniusTrace` are the open-sector traces `θ_a`. -/
theorem frobeniusTrace_trace (h : A.HasPerfectPairing) (a : B₀) :
    (A.frobeniusTrace h).trace a = A.trace a := rfl

/-- Agreement: the trace form of `frobeniusTrace` on `O_aa` is the pairing `(2.4)`, flipped
(composition in `B` is the product in the opposite order). -/
theorem frobeniusTrace_pairing (h : A.HasPerfectPairing) (a : B₀) :
    (A.frobeniusTrace h).pairing a = (A.pairing a a).flip := rfl

variable (K) in
/-- The one-object open sector algebra: `O = K`, the product of `K`, and `θ = id`. -/
noncomputable def ground : OpenSectorAlgebra K PUnit.{1} where
  O _ _ := K
  mul _ _ _ := LinearMap.mul K K
  one _ := 1
  mul_assoc _ _ _ _ x y z := _root_.mul_assoc (G := K) x y z
  one_mul _ _ x := _root_.one_mul (M := K) x
  mul_one _ _ x := _root_.mul_one (M := K) x
  trace _ := LinearMap.id
  finite _ := inferInstanceAs (Module.Finite K K)
  nondegenerate _ := ⟨fun x hx => by
      have := hx 1; change x * 1 = 0 at this; rwa [_root_.mul_one] at this,
    fun y hy => by have := hy 1; change 1 * y = 0 at this; rwa [_root_.one_mul] at this⟩

variable (K) in
/-- The one-object open sector algebra has perfect pairings. -/
theorem ground_hasPerfectPairing : (ground K).HasPerfectPairing where
  isPerfPair a b := by
    have : FiniteDimensional K ((ground K).O a b) := inferInstanceAs (Module.Finite K K)
    refine .of_injective (fun x y hxy => ?_) (fun x y hxy => ?_)
    · have := LinearMap.congr_fun hxy (show (ground K).O b a from (1 : K))
      change (show K from x) * 1 = (show K from y) * 1 at this
      rwa [_root_.mul_one, _root_.mul_one] at this
    · have := LinearMap.congr_fun hxy (show (ground K).O a b from (1 : K))
      change (1 : K) * (show K from x) = (1 : K) * (show K from y) at this
      rwa [_root_.one_mul, _root_.one_mul] at this
  symm _ _ x y := _root_.mul_comm (G := K) x y

variable (K) in
/-- The one object of the boundary category of `ground K`. -/
def groundObj : (ground K).BoundaryCondition := PUnit.unit

variable (K) in
/-- Concrete value: for one object with `End = K` and `θ = id`, `j(ψ) = ψ`. -/
theorem ground_cardyCentre_app (ψ : groundObj K ⟶ groundObj K) :
    (((ground K).frobeniusTrace (ground_hasPerfectPairing K)).cardyCentre ψ).app (groundObj K) =
      ψ := by
  have h := ((ground K).frobeniusTrace (ground_hasPerfectPairing K)).trace_cardyCentre
    (a := groundObj K) ψ
  have : Module.Free K (groundObj K ⟶ groundObj K) := inferInstanceAs (Module.Free K K)
  have : Module.Finite K (groundObj K ⟶ groundObj K) := inferInstanceAs (Module.Finite K K)
  have hr : Module.finrank K (groundObj K ⟶ groundObj K) = 1 := Module.finrank_self K
  have e : Linear.leftComp K (groundObj K) ψ = (show K from ψ) • LinearMap.id :=
    LinearMap.ext fun z =>
      _root_.mul_comm (G := K) (show K from z) (show K from ψ)
  rw [e, map_smul, LinearMap.trace_id, hr, Nat.cast_one, smul_eq_mul, _root_.mul_one] at h
  exact h

end OpenSectorAlgebra

namespace OpenClosedTransition

variable {K : Type*} [Field K] {B₀ : Type*} {C : ClosedStringAlgebra.{u} K}
  {A : OpenSectorAlgebra.{u} K B₀} (T : OpenClosedTransition C A)

/-- The component of the closed-to-open map at `a` is `ι_a`. -/
theorem toCatCenter_app (φ : C.carrier) (a : B₀) :
    (T.toCatCenter φ).app a = T.closedToOpen a φ := rfl

/-- Degenerate case: with no boundary conditions `HH⁰(B) = 0`, so the map is zero. -/
theorem toCatCenter_eq_zero_of_isEmpty [IsEmpty B₀] (φ : C.carrier) : T.toCatCenter φ = 0 :=
  CatCenter.ext _ _ fun (a : B₀) => isEmptyElim a

/-- Compatibility with Mathlib's scalars: `ξ = k • 1 ∈ C` goes to `k • 𝟭`, the image of `k`
under `Linear.toCatCenter` (each `ι_a` is `K`-linear and unital). -/
theorem toCatCenter_algebraMap (k : K) :
    T.toCatCenter (algebraMap K C.carrier k) = Linear.toCatCenter K A.BoundaryCondition k := by
  refine CatCenter.ext _ _ fun (a : B₀) => ?_
  change T.closedToOpen a (algebraMap K C.carrier k) = k • A.one a
  rw [Algebra.algebraMap_eq_smul_one, map_smul, T.map_one]

/-- The map `C → HH⁰(B)` is injective as soon as one `ι_a` is (its components are the `ι_a`). -/
theorem toCatCenter_injective {a : B₀} (h : Function.Injective (T.closedToOpen a)) :
    Function.Injective T.toCatCenter := fun _ _ e =>
  h (congrArg (fun z : CatCenter A.BoundaryCondition => z.app a) e)

end OpenClosedTransition

namespace CochainComplex

/-- `ℤ/2` in degree `0` is not an object of `K` (its component is not free). -/
theorem not_isBoundedFGFree_zmod_two :
    ¬ IsBoundedFGFree ((HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj
      (ModuleCat.of ℤ (ZMod 2))) := by
  rintro ⟨-, h⟩
  obtain ⟨hfree, -⟩ := h 0
  have : Module.Free ℤ (ZMod 2) := Module.Free.of_equiv
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      (ModuleCat.of ℤ (ZMod 2))).toLinearEquiv
  have := Module.Free.infinite (R := ℤ) (M := ZMod 2)
  exact not_finite (ZMod 2)

/-- `ℤ` in degree `0` is an object of `K`. -/
theorem isBoundedFGFree_int :
    IsBoundedFGFree
      ((CochainComplex.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)) := by
  refine (show CochainComplex.bounded _ _ ∧ ∀ n, _ from
    ⟨(CochainComplex.bounded_iff _ _).2 ⟨0, 0, inferInstance, inferInstance⟩, fun n => ?_⟩)
  by_cases hn : n = 0
  · subst hn
    let e :=
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ ℤ)).toLinearEquiv
    exact ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm⟩
  · have : Subsingleton ((((CochainComplex.singleFunctor (ModuleCat.{0} ℤ) 0).obj
        (ModuleCat.of ℤ ℤ)).X n)) := ModuleCat.subsingleton_of_isZero
          (HomologicalComplex.isZero_single_obj_X (c := ComplexShape.up ℤ) (j := 0) (i := n)
            (hi := hn) ..)
    exact ⟨inferInstance, inferInstance⟩

variable {A F : Type} [AddCommGroup A] [AddCommGroup F] [Module.Free ℤ F]
  (p : F →ₗ[ℤ] A) (hp : Function.Surjective p)

/-- `C_A` vanishes in degree `1`: it is concentrated in degrees `-1` and `0`. -/
theorem twoTermComplex_isZero_X_one : IsZero ((twoTermComplex p hp).X 1) :=
  HomologicalComplex.isZero_double_X _ _ 1 (by decide) (by decide)

/-- The differential `R_A → F_A` of `C_A` is a monomorphism, so `H^{-1}(C_A) = 0`. -/
theorem mono_twoTermComplex_d : Mono ((twoTermComplex p hp).d (-1) 0) := by
  rw [twoTermComplex, HomologicalComplex.double_d _ _ (show (-1 : ℤ) ≠ 0 by decide)]
  have : Mono (ModuleCat.ofHom (LinearMap.ker p).subtype) :=
    (ModuleCat.mono_iff_injective (f := ModuleCat.ofHom (LinearMap.ker p).subtype)).2
      Subtype.val_injective
  infer_instance

/-- The dual of `C_A` vanishes in degree `-1`: `(C_A^*)^{-1} = Hom(C_A^1, ℤ) = 0`. -/
theorem dual_twoTermComplex_isZero_X_neg_one : IsZero ((twoTermComplex p hp).dual.X (-1)) := by
  have : Subsingleton ((twoTermComplex p hp).X 1) :=
    ModuleCat.subsingleton_of_isZero (twoTermComplex_isZero_X_one p hp)
  show IsZero (ModuleCat.of ℤ (Module.Dual ℤ ((twoTermComplex p hp).X 1)))
  exact ModuleCat.isZero_of_subsingleton _

/-- The dual of `C_A` vanishes in degree `2`: `(C_A^*)^2 = Hom(C_A^{-2}, ℤ) = 0`. -/
theorem dual_twoTermComplex_isZero_X_two : IsZero ((twoTermComplex p hp).dual.X 2) := by
  have : Subsingleton ((twoTermComplex p hp).X (-2)) := ModuleCat.subsingleton_of_isZero
    (HomologicalComplex.isZero_double_X _ _ (-2) (by decide) (by decide))
  show IsZero (ModuleCat.of ℤ (Module.Dual ℤ ((twoTermComplex p hp).X (-2))))
  exact ModuleCat.isZero_of_subsingleton _

/-- The differential of the dual tests the transpose: for `A = ℤ/n` (`n ≠ 0`), `C_A^*` has
`H^0 = Hom(ℤ/n, ℤ) = 0`, i.e. `d^0 : Hom(ℤ, ℤ) → Hom(nℤ, ℤ)` is injective. -/
theorem isZero_homology_zero_dual_twoTermComplex_zmod (n : ℕ) [NeZero n] :
    IsZero ((twoTermComplex (Int.castAddHom (ZMod n)).toIntLinearMap
      ZMod.intCast_surjective).dual.homology 0) := by
  set p := (Int.castAddHom (ZMod n)).toIntLinearMap
  set C := twoTermComplex p ZMod.intCast_surjective
  have hX : IsZero (C.dual.X (-1)) := dual_twoTermComplex_isZero_X_neg_one p _
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ (-1) 0 1 (by simp) (by simp),
    ShortComplex.exact_iff_mono _ (hX.eq_of_src _ _)]
  change Mono (C.dual.d 0 (0 + 1))
  have hd0 : C.dual.d 0 (0 + 1) = ModuleCat.ofHom (C.d (-(0 + 1)) (-0)).hom.dualMap :=
    CochainComplex.of_d (fun i => ModuleCat.of ℤ (Module.Dual ℤ (C.X (-i))))
      (fun i => ModuleCat.ofHom (C.d (-(i + 1)) (-i)).hom.dualMap) 0
  rw [ModuleCat.mono_iff_injective, hd0]
  change Function.Injective (C.d (-(0 + 1)) (-0)).hom.dualMap
  rw [ ← LinearMap.ker_eq_bot,
    LinearMap.ker_eq_bot']
  intro φ hφ
  let f := ModuleCat.ofHom (LinearMap.ker p).subtype
  have hrel : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
  let e₀ := HomologicalComplex.doubleXIso₀ f hrel
  let e₁ := HomologicalComplex.doubleXIso₁ f hrel (by decide)
  let D := HomologicalComplex.double f hrel
  have hd : e₀.inv ≫ D.d (-1) 0 = f ≫ e₁.inv := by
    rw [HomologicalComplex.double_d f hrel (by decide), Iso.inv_hom_id_assoc]
  have hker : ∀ k : LinearMap.ker p, φ (e₁.inv.hom k.1) = 0 := fun k =>
    (congrArg φ (congrArg (fun g => g.hom k) hd)).symm.trans
      (LinearMap.congr_fun hφ (e₀.inv.hom k))
  let ψ : ℤ →ₗ[ℤ] ℤ := φ ∘ₗ e₁.inv.hom
  have hψn : ψ n = 0 := hker ⟨(n : ℤ), LinearMap.mem_ker.2
    (show ((n : ℤ) : ZMod n) = 0 by rw [Int.cast_natCast, ZMod.natCast_self])⟩
  have hψ1 : ψ 1 = 0 := by
    have : (n : ℤ) * ψ 1 = 0 := by rw [← smul_eq_mul, ← map_zsmul, smul_eq_mul, mul_one, hψn]
    exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast NeZero.ne n)
  have hψ : ψ = 0 := LinearMap.ext_ring hψ1
  ext x
  have hx : e₁.inv.hom (e₁.hom.hom x) = x := congrArg (fun g => g.hom x) e₁.hom_inv_id
  calc φ x = φ (e₁.inv.hom (e₁.hom.hom x)) := (congrArg φ hx).symm
    _ = ψ (e₁.hom.hom x) := rfl
    _ = 0 := by rw [hψ, LinearMap.zero_apply]

/-- `K0` is not closed under duality. For `A = ℤ/n`, `n ≥ 2`, `C_A ∈ K0` but `C_A^*` has
`H^1 = Ext(ℤ/n, ℤ) ≠ 0`: `d^0 : Hom(ℤ, ℤ) → Hom(nℤ, ℤ)` misses `k ↦ k / n`. -/
theorem not_isZero_homology_one_dual_twoTermComplex_zmod (n : ℕ) (hn : 2 ≤ n) :
    ¬ IsZero ((twoTermComplex (Int.castAddHom (ZMod n)).toIntLinearMap
      ZMod.intCast_surjective).dual.homology 1) := by
  set p := (Int.castAddHom (ZMod n)).toIntLinearMap
  set C := twoTermComplex p ZMod.intCast_surjective
  have hX : IsZero (C.dual.X 2) := dual_twoTermComplex_isZero_X_two p _
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp),
    ShortComplex.exact_iff_epi _ (hX.eq_of_tgt _ _)]
  change ¬ Epi (C.dual.d 0 (0 + 1))
  have hd0 : C.dual.d 0 (0 + 1) = ModuleCat.ofHom (C.d (-(0 + 1)) (-0)).hom.dualMap :=
    CochainComplex.of_d (fun i => ModuleCat.of ℤ (Module.Dual ℤ (C.X (-i))))
      (fun i => ModuleCat.ofHom (C.d (-(i + 1)) (-i)).hom.dualMap) 0
  rw [ModuleCat.epi_iff_surjective, hd0]
  change ¬ Function.Surjective (C.d (-(0 + 1)) (-0)).hom.dualMap
  intro hsurj
  have hmem (k : LinearMap.ker p) : (n : ℤ) ∣ k.1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (LinearMap.mem_ker.1 k.2)
  let g : LinearMap.ker p →ₗ[ℤ] ℤ :=
    { toFun := fun k => k.1 / n
      map_add' := fun k l => Int.add_ediv_of_dvd_right (hmem l)
      map_smul' := fun m k => by
        change m * k.1 / n = m * (k.1 / n)
        exact Int.mul_ediv_assoc m (hmem k) }
  let f := ModuleCat.ofHom (LinearMap.ker p).subtype
  have hrel : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
  let e₀ := HomologicalComplex.doubleXIso₀ f hrel
  let e₁ := HomologicalComplex.doubleXIso₁ f hrel (by decide)
  let D := HomologicalComplex.double f hrel
  have hd : e₀.inv ≫ D.d (-1) 0 = f ≫ e₁.inv := by
    rw [HomologicalComplex.double_d f hrel (by decide), Iso.inv_hom_id_assoc]
  obtain ⟨φ, hφ⟩ := hsurj (g ∘ₗ e₀.hom.hom)
  have hn0 : (n : ℤ) ≠ 0 := by omega
  let k₀ : LinearMap.ker p := ⟨(n : ℤ), LinearMap.mem_ker.2
    (show ((n : ℤ) : ZMod n) = 0 by rw [Int.cast_natCast, ZMod.natCast_self])⟩
  have h1 : φ (e₁.inv.hom (n : ℤ)) = 1 := by
    have hx : e₀.hom.hom (e₀.inv.hom k₀) = k₀ := congrArg (fun h => h.hom k₀) e₀.inv_hom_id
    have := LinearMap.congr_fun hφ (e₀.inv.hom k₀)
    change φ ((C.d (-(0 + 1)) (-0)).hom (e₀.inv.hom k₀)) =
      g (e₀.hom.hom (e₀.inv.hom k₀)) at this
    rw [hx] at this
    refine Eq.trans ?_ (this.trans (Int.ediv_self hn0))
    exact congrArg φ (congrArg (fun h => h.hom k₀) hd).symm
  let ψ : ℤ →ₗ[ℤ] ℤ := φ ∘ₗ e₁.inv.hom
  have hψ : (n : ℤ) * ψ 1 = 1 := by
    rw [← smul_eq_mul, ← map_zsmul, smul_eq_mul, mul_one]
    exact h1
  have := Int.eq_one_of_mul_eq_one_right (by omega) hψ
  omega

end CochainComplex

namespace HomotopyCategory.BoundedFGFree

/-- `ℤ` in degree `0` as an object of `K`. -/
noncomputable def intObj : BoundedFGFree.{0} :=
  ⟨(HomotopyCategory.quotient _ _).obj
    ((CochainComplex.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)),
    CochainComplex.isBoundedFGFree_int⟩

/-- `H^0(ℤ[0]) ≅ ℤ`. -/
theorem nonempty_cohomology_zero_intObj :
    Nonempty ((cohomology 0).obj intObj ≅ ModuleCat.of ℤ ℤ) :=
  ⟨(HomotopyCategory.homologyFunctorFactors _ _ 0).app _ ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 _⟩

/-- `H^1(ℤ[0]) = 0` (catches a shifted or misindexed cohomology). -/
theorem isZero_cohomology_one_intObj : IsZero ((cohomology 1).obj intObj) :=
  (HomologicalComplex.isZero_single_obj_homology (c := ComplexShape.up ℤ) (j := 0)
    (ModuleCat.of ℤ ℤ) 1 (by decide)).of_iso
    ((HomotopyCategory.homologyFunctorFactors _ _ 1).app _)

end HomotopyCategory.BoundedFGFree

namespace CompHaus.CochainFunctor

universe w

variable {P : ObjectProperty CompHaus.{0}} [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)]
  (Φ : CompHaus.CochainFunctor.{w} P)

/-- The cochains of the point have `H^0 ≅ ℤ`. -/
theorem nonempty_cohomology_point :
    Nonempty ((HomotopyCategory.BoundedFGFree.cohomology 0).obj
      (Φ.functor.obj (Opposite.op ⟨_, Φ.point_mem⟩)) ≅ ModuleCat.of ℤ ℤ) :=
  ⟨(HomotopyCategory.homologyFunctor _ _ 0).mapIso Φ.pointIso ≪≫
    (HomotopyCategory.homologyFunctorFactors _ _ 0).app _ ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 _⟩

/-- The cochains of the point are not a zero object of `K`. -/
theorem not_isZero_point : ¬ IsZero (Φ.functor.obj (Opposite.op ⟨_, Φ.point_mem⟩)) := by
  intro h
  obtain ⟨e⟩ := Φ.nonempty_cohomology_point
  have h1 := ((HomotopyCategory.BoundedFGFree.cohomology 0).map_isZero h).of_iso e.symm
  have := ModuleCat.subsingleton_of_isZero h1
  exact one_ne_zero (@Subsingleton.elim ℤ this 1 0)

/-- The comparison on cohomology groups, derived from the field `cochainIso`: in each degree the
cohomology of the value at `X` is the singular cohomology of `X`, naturally in `X`. The
isomorphism in the derived category is carried to cohomology by `DerivedCategory.homologyFunctor`
(`DerivedCategory.homologyFunctorFactorsh` on the side of `K`,
`DerivedCategory.homologyFunctorFactors` on the side of the singular cochains). -/
noncomputable def cohomologyIso (n : ℤ) :
    Φ.functor ⋙ HomotopyCategory.BoundedFGFree.cohomology.{0} n ≅
      P.ι.op ⋙ singularCochains ⋙ HomologicalComplex.homologyFunctor _ _ n :=
  (show Φ.functor ⋙ HomotopyCategory.BoundedFGFree.cohomology.{0} n ≅
      (Φ.functor ⋙ HomotopyCategory.boundedFGFree.{0}.ι ⋙ DerivedCategory.Qh) ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) n from
    Functor.isoWhiskerLeft Φ.functor (Functor.isoWhiskerLeft HomotopyCategory.boundedFGFree.{0}.ι
      (DerivedCategory.homologyFunctorFactorsh (ModuleCat.{0} ℤ) n).symm)) ≪≫
  Functor.isoWhiskerRight Φ.cochainIso (DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) n) ≪≫
  (show (P.ι.op ⋙ singularCochains ⋙ DerivedCategory.Q) ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) n ≅
      P.ι.op ⋙ singularCochains ⋙ HomologicalComplex.homologyFunctor _ _ n from
    Functor.isoWhiskerLeft P.ι.op (Functor.isoWhiskerLeft singularCochains
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} ℤ) n)))

include Φ in
/-- Through `cohomologyIso`, a cochain functor computes the singular cohomology of the point:
`H^0(pt; ℤ) ≅ ℤ`. -/
theorem nonempty_singularCohomology_point :
    Nonempty ((singularCochains.obj (Opposite.op (CompHaus.of PUnit))).homology 0 ≅
      ModuleCat.of ℤ ℤ) := by
  obtain ⟨e⟩ := Φ.nonempty_cohomology_point
  exact ⟨((Φ.cohomologyIso 0).app (Opposite.op ⟨_, Φ.point_mem⟩)).symm ≪≫ e⟩

end CompHaus.CochainFunctor

namespace Ring

/-- Agreement: the first term of the socle series is the socle `Ring.socle A`. -/
theorem socleSeries_one (A : Type*) [CommRing A] [IsArtinianRing A] :
    socleSeries A 1 = Ring.socle A := by
  ext x
  change Ideal.Quotient.mk ⊥ x ∈ Ring.socle (A ⧸ (⊥ : Ideal A)) ↔ x ∈ Ring.socle A
  simp only [Ring.socle, Submodule.mem_annihilator, mem_nilradical, smul_eq_mul]
  constructor
  · intro h z hz
    have h' := h _ (hz.map (Ideal.Quotient.mk ⊥))
    rwa [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot] at h'
  · intro h y hy
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hz : IsNilpotent z := by
      obtain ⟨k, hk⟩ := hy
      exact ⟨k, by rwa [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot] at hk⟩
    rw [← map_mul, h z hz, map_zero]

/-- The nilpotents of `ℤ/4` are `0` and `2`: each is killed by `2`. -/
theorem zmod_four_mul_two_of_isNilpotent (z : ZMod 4) (hz : IsNilpotent z) : z * 2 = 0 := by
  have : Fact (1 < 4) := ⟨by decide⟩
  fin_cases z
  · decide
  · exact absurd isUnit_one hz.not_isUnit
  · decide
  · exact absurd (IsUnit.of_mul_eq_one (a := (3 : ZMod 4)) 3 (by decide)) hz.not_isUnit

/-- `ℤ/4` has Loewy length `2`: `N_1 = (2) ≠ ℤ/4`. -/
theorem socleSeries_zmod_four_one_ne_top : socleSeries (ZMod 4) 1 ≠ ⊤ := by
  rw [socleSeries_one]
  intro h
  have h1 : (1 : ZMod 4) ∈ Ring.socle (ZMod 4) := h ▸ Submodule.mem_top
  rw [Ring.socle, Submodule.mem_annihilator] at h1
  exact absurd (h1 2 (mem_nilradical.2 ⟨2, by decide⟩)) (by decide)

/-- `ℤ/4` has Loewy length `2`: `N_2 = ℤ/4`. -/
theorem socleSeries_zmod_four_two : socleSeries (ZMod 4) 2 = ⊤ := by
  have h2 : (2 : ZMod 4) ∈ socleSeries (ZMod 4) 1 := by
    rw [socleSeries_one, Ring.socle, Submodule.mem_annihilator]
    intro z hz
    rw [smul_eq_mul, mul_comm]
    exact zmod_four_mul_two_of_isNilpotent z (mem_nilradical.1 hz)
  refine eq_top_iff.2 fun x _ => ?_
  change Ideal.Quotient.mk (socleSeries (ZMod 4) 1) x ∈
    Ring.socle (ZMod 4 ⧸ socleSeries (ZMod 4) 1)
  rw [Ring.socle, Submodule.mem_annihilator]
  intro y hy
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hy' : IsNilpotent (Ideal.Quotient.mk (socleSeries (ZMod 4) 1) z) := mem_nilradical.1 hy
  suffices Ideal.Quotient.mk (socleSeries (ZMod 4) 1) z = 0 by rw [this, smul_zero]
  have unit_case : IsUnit (Ideal.Quotient.mk (socleSeries (ZMod 4) 1) z) →
      Ideal.Quotient.mk (socleSeries (ZMod 4) 1) z = 0 := fun hu => by
    rcases subsingleton_or_nontrivial (ZMod 4 ⧸ socleSeries (ZMod 4) 1) with hQ | hQ
    · exact Subsingleton.elim _ _
    · exact absurd hu hy'.not_isUnit
  fin_cases z
  · exact map_zero _
  · exact unit_case (isUnit_one.map _)
  · exact Ideal.Quotient.eq_zero_iff_mem.2 h2
  · exact unit_case ((IsUnit.of_mul_eq_one (a := (3 : ZMod 4)) 3 (by decide)).map _)

end Ring

namespace LinearMap.IsNilpotentFrobenius

variable {K : Type*} [Field K] {A : Type*} [CommRing A] [Algebra K A] {τ : A →ₗ[K] K}
  (h : IsNilpotentFrobenius K τ)

/-- The socle element lies in the socle. -/
theorem socleElement_mem : h.socleElement ∈
    ⨅ (x : A) (_ : _root_.IsNilpotent x), LinearMap.ker (LinearMap.mulLeft K x) :=
  Submodule.smul_mem _ _ h.exists_mem_socle_ne_zero.choose_spec.1

/-- `τ(s) = 1`. -/
theorem map_socleElement : τ h.socleElement = 1 := by
  rw [socleElement, map_smul, smul_eq_mul, inv_mul_cancel₀ h.exists_mem_socle_ne_zero.choose_spec.2]

/-- Uniqueness: `s` is the only socle element with `τ(s) = 1` (the socle is one-dimensional). -/
theorem eq_socleElement {t : A}
    (ht : t ∈ ⨅ (x : A) (_ : _root_.IsNilpotent x), LinearMap.ker (LinearMap.mulLeft K x))
    (hτ : τ t = 1) : t = h.socleElement := by
  have hs : (⟨h.socleElement, h.socleElement_mem⟩ :
      ↥(⨅ (x : A) (_ : _root_.IsNilpotent x), LinearMap.ker (LinearMap.mulLeft K x))) ≠ 0 :=
    fun h0 => by
      have := h.map_socleElement
      rw [show h.socleElement = 0 from congrArg Subtype.val h0, map_zero] at this
      exact zero_ne_one this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hs).1 h.finrank_socle ⟨t, ht⟩
  have hc' : c • h.socleElement = t := congrArg Subtype.val hc
  have : c = 1 := by rw [← hc', map_smul, h.map_socleElement, smul_eq_mul, mul_one] at hτ; exact hτ
  rw [← hc', this, one_smul]

end LinearMap.IsNilpotentFrobenius

namespace CompHaus.CochainFunctor

open MonoidalCategory HomologicalComplex
open scoped TensorProduct

/-- The functor sending an abelian group to the cochain complex concentrated in degree `0`, for
cochain complexes of abelian groups. -/
local notation "S₀" => HomologicalComplex.single (ModuleCat ℤ) (ComplexShape.up ℤ) 0

/-- A tensor product of components of two complexes concentrated in degree `0` vanishes away
from bidegree `(0, 0)`. -/
theorem isZero_single_tensor_single (A B : ModuleCat.{0} ℤ) (i j : ℤ) (h : ¬ (i = 0 ∧ j = 0)) :
    IsZero (((S₀).obj A).X i ⊗ ((S₀).obj B).X j) := by
  by_cases hi : i = 0
  · exact (tensorLeft _).map_isZero (isZero_single_obj_X _ _ _ _ fun hj => h ⟨hi, hj⟩)
  · exact (tensorRight _).map_isZero (isZero_single_obj_X _ _ _ _ hi)

/-- The tensor product of two complexes concentrated in degree `0` vanishes in degree `n ≠ 0`. -/
theorem isZero_tensorObj_single_X (A B : ModuleCat.{0} ℤ) (n : ℤ) (hn : n ≠ 0) :
    IsZero ((HomologicalComplex.tensorObj ((S₀).obj A) ((S₀).obj B)).X n) := by
  rw [IsZero.iff_id_eq_zero]
  refine mapBifunctor.hom_ext fun i j h => ?_
  refine (isZero_single_tensor_single A B i j fun hij => hn ?_).eq_of_src _ _
  rw [← h, hij.1, hij.2]
  rfl

/-- `A[0] ⊗ B[0] ≅ (A ⊗ B)[0]` for cochain complexes of abelian groups. -/
noncomputable def singleTensorSingleIso (A B : ModuleCat.{0} ℤ) :
    HomologicalComplex.tensorObj ((S₀).obj A) ((S₀).obj B) ≅ (S₀).obj (A ⊗ B) where
  hom := mkHomToSingle (mapBifunctorDesc fun i j _ =>
      if hij : i = 0 ∧ j = 0 then
        (singleObjXIsoOfEq _ 0 A i hij.1).hom ⊗ₘ (singleObjXIsoOfEq _ 0 B j hij.2).hom
      else 0)
    fun i hi => (isZero_tensorObj_single_X A B i (by simp at hi; omega)).eq_of_src _ _
  inv := mkHomFromSingle (((singleObjXSelf _ 0 A).inv ⊗ₘ (singleObjXSelf _ 0 B).inv) ≫
      ιTensorObj _ _ 0 0 0 (add_zero 0))
    fun k hk => (isZero_tensorObj_single_X A B k (by simp at hk; omega)).eq_of_tgt _ _
  hom_inv_id := by
    ext n : 1
    by_cases hn : n = 0
    · subst hn
      rw [comp_f, mkHomToSingle_f, Category.assoc, mkHomFromSingle_f, Iso.inv_hom_id_assoc, id_f]
      refine mapBifunctor.hom_ext fun i j h => ?_
      by_cases hij : i = 0 ∧ j = 0
      · obtain ⟨rfl, rfl⟩ := hij
        rw [ι_mapBifunctorDesc_assoc, dif_pos ⟨rfl, rfl⟩]
        simp [singleObjXSelf]
      · exact (isZero_single_tensor_single A B i j hij).eq_of_src _ _
    · exact (isZero_tensorObj_single_X A B n hn).eq_of_src _ _
  inv_hom_id := by
    apply from_single_hom_ext
    rw [comp_f, mkHomFromSingle_f, Category.assoc, mkHomToSingle_f, Category.assoc,
      ι_mapBifunctorDesc_assoc, dif_pos ⟨rfl, rfl⟩]
    simp [singleObjXSelf]

/-- The class of finite compact Hausdorff spaces (finite discrete spaces); it contains the point
and is closed under products. -/
def finiteSpaces : ObjectProperty CompHaus.{0} := fun X => Finite X

/-- `ℤ^X`, the `ℤ`-valued (necessarily locally constant) functions on a finite space `X`, with
pullback along continuous maps: the cochains `H⁰(X; ℤ)` of a finite space. -/
noncomputable def cochainModule : finiteSpaces.FullSubcategoryᵒᵖ ⥤ ModuleCat.{0} ℤ where
  obj X := ModuleCat.of ℤ (X.unop.obj → ℤ)
  map f := ModuleCat.ofHom (LinearMap.funLeft ℤ ℤ f.unop.hom)

/-- `ℤ^X` in degree `0` is an object of `K` when `X` is finite. -/
theorem isBoundedFGFree_cochainModule (X : finiteSpaces.FullSubcategoryᵒᵖ) :
    CochainComplex.IsBoundedFGFree ((S₀).obj (cochainModule.obj X)) := by
  have : Finite X.unop.obj := X.unop.property
  refine ⟨(CochainComplex.bounded_iff _ _).2 ⟨0, 0, inferInstance, inferInstance⟩, fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn
    let e : _ ≃ₗ[ℤ] (X.unop.obj → ℤ) :=
      (singleObjXSelf (ComplexShape.up ℤ) 0 (cochainModule.obj X)).toLinearEquiv
    exact ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm⟩
  · have : Subsingleton (((S₀).obj (cochainModule.obj X)).X n) :=
      ModuleCat.subsingleton_of_isZero (isZero_single_obj_X _ _ _ _ hn)
    exact ⟨inferInstance, inferInstance⟩

/-- `ℤ^(X × Y) ≅ ℤ^X ⊗ ℤ^Y` for `Y` finite (Künneth in degree `0`). -/
noncomputable def prodCochainEquiv (X Y : Type) [Finite Y] :
    (X × Y → ℤ) ≃ₗ[ℤ] (X → ℤ) ⊗[ℤ] (Y → ℤ) :=
  letI := Fintype.ofFinite Y
  haveI := Classical.decEq Y
  LinearEquiv.funCongrLeft ℤ ℤ (Equiv.prodComm Y X) ≪≫ₗ
    LinearEquiv.curry ℤ ℤ Y X ≪≫ₗ (TensorProduct.piScalarRight ℤ ℤ (X → ℤ) Y).symm

end CompHaus.CochainFunctor

namespace HochschildSanity

open CompHaus.CochainFunctor

/-- Chan–Paton dimensions `dim W_false = 1`, `dim W_true = 2`. -/
abbrev chanPatonDim (a : Bool) : ℕ := if a then 2 else 1

/-- Rectangular matrix product `M_{l×m}(ℚ) ⊗ M_{m×n}(ℚ) → M_{l×n}(ℚ)` as a bilinear map. -/
abbrev matMul (l m n : ℕ) :
    Matrix (Fin l) (Fin m) ℚ →ₗ[ℚ] Matrix (Fin m) (Fin n) ℚ →ₗ[ℚ] Matrix (Fin l) (Fin n) ℚ :=
  LinearMap.mk₂ ℚ (· * ·) Matrix.add_mul (fun c x y => Matrix.smul_mul c x y) Matrix.mul_add
    (fun c x y => Matrix.mul_smul x c y)

/-- The trace pairing on rectangular matrices separates the left factor (Mathlib only). -/
theorem matMul_trace_eq_zero_left {l m : ℕ} (x : Matrix (Fin l) (Fin m) ℚ)
    (hx : ∀ y : Matrix (Fin m) (Fin l) ℚ, (x * y).trace = 0) : x = 0 := by
  rw [Matrix.ext_iff_trace_mul_right]
  intro z; simpa using hx z

/-- The trace pairing on rectangular matrices separates the right factor (Mathlib only). -/
theorem matMul_trace_eq_zero_right {l m : ℕ} (y : Matrix (Fin m) (Fin l) ℚ)
    (hy : ∀ x : Matrix (Fin l) (Fin m) ℚ, (x * y).trace = 0) : y = 0 := by
  rw [Matrix.ext_iff_trace_mul_left]
  intro z; simpa using hy z

/-- The trace form `(x, y) ↦ tr(x y)` on `M_k(ℚ)` is nondegenerate (Mathlib only). -/
theorem matMul_trace_nondegenerate (k : ℕ) :
    ((matMul k k k).compr₂ (Matrix.traceLinearMap (Fin k) ℚ ℚ)).Nondegenerate := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · rw [Matrix.ext_iff_trace_mul_right]
    intro z; simpa using hx z
  · rw [Matrix.ext_iff_trace_mul_left]
    intro z; simpa using hy z

/-- Boundary conditions `Bool` with Chan–Paton spaces `W_a = ℚ^{dim a}`, `O_ab = Hom(W_b, W_a)`
as `dim a × dim b` matrices, product the matrix product, `θ_a = tr` (Moore–Segal §3.1). -/
abbrev chanPatonSector : OpenSectorAlgebra.{0} ℚ Bool where
  O a b := Matrix (Fin (chanPatonDim a)) (Fin (chanPatonDim b)) ℚ
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  mul _ _ _ := matMul _ _ _
  one _ := 1
  mul_assoc _ _ _ _ x y z := Matrix.mul_assoc x y z
  one_mul _ _ x := Matrix.one_mul x
  mul_one _ _ x := Matrix.mul_one x
  trace a := Matrix.traceLinearMap (Fin (chanPatonDim a)) ℚ ℚ
  finite _ := inferInstance
  nondegenerate a := matMul_trace_nondegenerate (chanPatonDim a)

/-- The pairings `(ψ₁, ψ₂) ↦ tr(ψ₁ ψ₂)` on the rectangular Chan–Paton matrices are perfect and
`tr(ψ₁ ψ₂) = tr(ψ₂ ψ₁)` (2.5). -/
theorem chanPatonSector_hasPerfectPairing : chanPatonSector.HasPerfectPairing where
  isPerfPair a b := by
    refine LinearMap.IsPerfPair.of_injective ((injective_iff_map_eq_zero _).2 fun x hx =>
      matMul_trace_eq_zero_left x fun y => ?_) ((injective_iff_map_eq_zero _).2 fun y hy =>
        matMul_trace_eq_zero_right y fun x => ?_)
    · simpa [OpenSectorAlgebra.pairing] using LinearMap.congr_fun hx y
    · simpa [OpenSectorAlgebra.pairing] using LinearMap.congr_fun hy x
  symm a b x y := by
    simp only [OpenSectorAlgebra.pairing, LinearMap.compr₂_apply, LinearMap.mk₂_apply,
      Matrix.traceLinearMap_apply]
    exact Matrix.trace_mul_comm x y

/-- Instance: the boundary category `B` of the Chan–Paton sector (`B₀ = Bool`, `W_false = ℚ`,
`W_true = ℚ²`, `Hom_B(b, a) = O_ab = Hom(W_b, W_a)` as rectangular matrices, `θ_a = tr`) as a
Frobenius category: `tr(f g) = tr(g f)` and every pairing `O_ab × O_ba → ℚ` is perfect, so
Moore–Segal's `π_a^b` and `j^b : O_bb → HH⁰(B)` are defined. Not a line: `O_true,true = M₂(ℚ)`
has dimension `4` (`finrank_cpTrue_end`). -/
noncomputable def chanPatonFrobeniusTrace :
    FrobeniusTrace ℚ chanPatonSector.BoundaryCondition :=
  chanPatonSector.frobeniusTrace chanPatonSector_hasPerfectPairing

/-- The boundary condition `W_false = ℚ` as an object of `B`. -/
def cpFalse : chanPatonSector.BoundaryCondition := false

/-- The boundary condition `W_true = ℚ²` as an object of `B`. -/
def cpTrue : chanPatonSector.BoundaryCondition := true

/-- `O_true,true = End(ℚ²) = M₂(ℚ)` has dimension `4`. -/
theorem finrank_cpTrue_end : Module.finrank ℚ (cpTrue ⟶ cpTrue) = 4 := by
  change Module.finrank ℚ (Matrix (Fin 2) (Fin 2) ℚ) = 4
  simp [Module.finrank_matrix]

/-- The trace of `chanPatonFrobeniusTrace` is the matrix trace. -/
theorem chanPatonFrobeniusTrace_trace (a : Bool) (x : Matrix (Fin (chanPatonDim a))
    (Fin (chanPatonDim a)) ℚ) : chanPatonFrobeniusTrace.trace a x = x.trace := rfl

/-- Test (`trace_cardyCentre` at `ψ = 𝟙_b`): `θ_a(j^b(1_b)_a) = dim O_ab`; for `a = false`,
`b = true` this is `dim Hom(ℚ², ℚ) = 2`, the Chan–Paton dimension of `b`. -/
theorem chanPatonFrobeniusTrace_trace_cardyCentre_id :
    chanPatonFrobeniusTrace.trace cpFalse
      ((chanPatonFrobeniusTrace.cardyCentre (𝟙 cpTrue)).app cpFalse) = 2 := by
  rw [FrobeniusTrace.trace_cardyCentre]
  have e : Linear.leftComp ℚ cpFalse (𝟙 cpTrue) = LinearMap.id := by
    ext z
    simp
  have : Module.Free ℚ (cpTrue ⟶ cpFalse) :=
    inferInstanceAs (Module.Free ℚ (Matrix (Fin 1) (Fin 2) ℚ))
  have : Module.Finite ℚ (cpTrue ⟶ cpFalse) :=
    inferInstanceAs (Module.Finite ℚ (Matrix (Fin 1) (Fin 2) ℚ))
  have hr : Module.finrank ℚ (cpTrue ⟶ cpFalse) = 2 := by
    change Module.finrank ℚ (Matrix (Fin 1) (Fin 2) ℚ) = 2
    simp [Module.finrank_matrix]
  rw [e, LinearMap.trace_id, hr]
  norm_num

/-- The two-point space as an object of `finiteSpaces`. -/
def twoPoint : finiteSpaces.FullSubcategory :=
  ⟨CompHaus.of Bool, show Finite Bool from inferInstance⟩

/-- The cochains `ℤ^X` of the two-point space are `ℤ²`, so the candidate cochain functor
`X ↦ ℤ^X[0]` is neither the zero functor nor a line. -/
theorem finrank_cochainModule_twoPoint :
    Module.finrank ℤ (cochainModule.obj (Opposite.op twoPoint)) = 2 := by
  change Module.finrank ℤ (Bool → ℤ) = 2
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_bool]

end HochschildSanity

