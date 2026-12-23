/-
A semisimple Lie algebra with Chevalley generators is the sum of Serre's algebras of the
components of its Cartan datum.
-/
import Canon.Goldman.VerlindeAsymptotic.Proofs.SerreSimple
import Canon.Lemmas.LowDimensionalTopology.LieDecomposition.Components
import Canon.Lemmas.Lie.BasisRootBase
import Canon.Lemmas.Lie.Split.Serre
import Mathlib.Algebra.Lie.DirectSum
import Mathlib.Algebra.Lie.Weights.Killing

/-!
# The decomposition by components

The Chevalley generators of a component satisfy Serre's relations of its datum, so they give a
homomorphism from Serre's algebra.  Different components commute, hence are orthogonal for every
invariant form, and the Killing form is not zero on `(e i, f i)`: the sum of the homomorphisms is
bijective.

## Main results

* `LowDimensionalTopology.SerreDecomposition.decompositionEquiv`: the isomorphism.
* `LowDimensionalTopology.SerreDecomposition.isSimple_componentIdeal`: its summands are simple ideals.
-/

open Canon.SerreAlgebra QuantumGroup
open LowDimensionalTopology.CartanComponents
open scoped DirectSum

noncomputable section

namespace LowDimensionalTopology.SerreDecomposition

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {b : LieAlgebra.Basis ι H} {C : CartanDatum ι}
  (hA : ∀ i j, C.cartan i j = b.A j i)

omit [DecidableEq ι] in
include hA in
/-- The generators of a component satisfy the relations of its datum. -/
theorem isSerreFamily (c : Component C) : IsSerreFamily (Matrix.of (component C c).toOther.a) L
    (fun i => b.h i.1) (fun i => b.e i.1) (fun i => b.f i.1) where
  lie_H_H i j := b.lie_h_h _ _
  lie_E_F_self i := (b.sl2 _).lie_e_f
  lie_E_F_ne i j hij := b.lie_e_f_ne _ _ (Subtype.coe_injective.ne hij)
  lie_H_E i j := (b.lie_h_e j.1 i.1).trans (by rw [← hA]; rfl)
  lie_H_F i j := (b.lie_h_f j.1 i.1).trans (by rw [← hA, neg_smul]; rfl)
  serre_E i j := by
    rcases eq_or_ne i j with rfl | hij
    · rw [lie_self]
      exact Function.iterate_fixed (lie_zero _) _
    have hij' : i.1 ≠ j.1 := Subtype.coe_injective.ne hij
    have h := b.ad_e_pow_apply_e hij'
    have hn := C.cartan_nonpos _ _ hij'
    rw [hA] at hn
    rw [show (1 - b.A j.1 i.1).toNat = (-b.A j.1 i.1).toNat + 1 by omega, pow_succ,
      Module.End.mul_apply, Module.End.pow_apply] at h
    change ((fun y => ⁅b.e i.1, y⁆)^[(-(C.cartan i.1 j.1)).toNat]) ⁅b.e i.1, b.e j.1⁆ = 0
    rw [hA]
    exact h
  serre_F i j := by
    rcases eq_or_ne i j with rfl | hij
    · rw [lie_self]
      exact Function.iterate_fixed (lie_zero _) _
    have hij' : i.1 ≠ j.1 := Subtype.coe_injective.ne hij
    have h := b.ad_f_pow_apply_f hij'
    have hn := C.cartan_nonpos _ _ hij'
    rw [hA] at hn
    rw [show (1 - b.A j.1 i.1).toNat = (-b.A j.1 i.1).toNat + 1 by omega, pow_succ,
      Module.End.mul_apply, Module.End.pow_apply] at h
    change ((fun y => ⁅b.f i.1, y⁆)^[(-(C.cartan i.1 j.1)).toNat]) ⁅b.f i.1, b.f j.1⁆ = 0
    rw [hA]
    exact h

/-- Serre's algebra of a component maps to the Lie algebra. -/
def componentHom (c : Component C) :
    Matrix.ToLieAlgebra ℂ (component C c).cartan →ₗ⁅ℂ⁆ L :=
  lift (isSerreFamily hA c)

/-- The values on the generators. -/
theorem componentHom_gen (c : Component C) (i : Index C c) :
    componentHom hA c (genH ℂ (component C c).cartan i) = b.h i.1 ∧
      componentHom hA c (genE ℂ (component C c).cartan i) = b.e i.1 ∧
      componentHom hA c (genF ℂ (component C c).cartan i) = b.f i.1 :=
  lift_gen (isSerreFamily hA c) i

/-- What commutes with the images of the `e` and `f` of a component commutes with its image. -/
theorem lie_componentHom_eq_zero {c : Component C} {x : L}
    (h : ∀ i : Index C c, ⁅x, b.e i.1⁆ = 0 ∧ ⁅x, b.f i.1⁆ = 0)
    (y : Matrix.ToLieAlgebra ℂ (component C c).cartan) : ⁅x, componentHom hA c y⁆ = 0 := by
  let S : LieSubalgebra ℂ (Matrix.ToLieAlgebra ℂ (component C c).cartan) :=
    { LinearMap.ker ((LieAlgebra.ad ℂ L x) ∘ₗ (componentHom hA c).toLinearMap) with
      lie_mem' := fun {u v} hu hv => by
        change ⁅x, componentHom hA c ⁅u, v⁆⁆ = 0
        have hu' : ⁅x, componentHom hA c u⁆ = 0 := hu
        have hv' : ⁅x, componentHom hA c v⁆ = 0 := hv
        rw [LieHom.map_lie, leibniz_lie, hu', hv', zero_lie, lie_zero, add_zero] }
  have := eq_top_of_genE_genF_mem (component C c).cartan S
    (fun i => show ⁅x, componentHom hA c _⁆ = 0 by
        rw [(componentHom_gen hA c i).2.1]; exact (h i).1)
    (fun i => show ⁅x, componentHom hA c _⁆ = 0 by
        rw [(componentHom_gen hA c i).2.2]; exact (h i).2)
    y
  exact this

omit [DecidableEq ι] in
include hA in
/-- Generators of different components commute. -/
theorem lie_generators_eq_zero {i j : ι} (h : componentOf C i ≠ componentOf C j) :
    ⁅b.e i, b.e j⁆ = 0 ∧ ⁅b.e i, b.f j⁆ = 0 ∧ ⁅b.f i, b.f j⁆ = 0 := by
  have hij : i ≠ j := fun e => h (congrArg _ e)
  have ha : b.A j i = 0 := (hA i j).symm.trans (cartan_eq_zero C h)
  refine ⟨?_, b.lie_e_f_ne i j hij, ?_⟩
  · simpa [ha] using b.ad_e_pow_apply_e hij
  · simpa [ha] using b.ad_f_pow_apply_f hij

/-- The images of different components commute. -/
theorem lie_componentHom_componentHom {c c' : Component C} (h : c ≠ c')
    (x : Matrix.ToLieAlgebra ℂ (component C c).cartan)
    (y : Matrix.ToLieAlgebra ℂ (component C c').cartan) :
    ⁅componentHom hA c x, componentHom hA c' y⁆ = 0 := by
  refine lie_componentHom_eq_zero hA (fun j => ?_) y
  have key : ∀ i : Index C c, componentOf C i.1 ≠ componentOf C j.1 := fun i e =>
    h (i.2.symm.trans (e.trans j.2))
  refine ⟨?_, ?_⟩ <;> rw [← lie_skew, neg_eq_zero] <;>
    refine lie_componentHom_eq_zero hA (fun i => ?_) x
  · refine ⟨?_, ?_⟩
    · rw [← lie_skew, (lie_generators_eq_zero hA (key i)).1, neg_zero]
    · exact (lie_generators_eq_zero hA (key i).symm).2.1
  · refine ⟨?_, ?_⟩
    · rw [← lie_skew, (lie_generators_eq_zero hA (key i)).2.1, neg_zero]
    · rw [← lie_skew, (lie_generators_eq_zero hA (key i)).2.2, neg_zero]

/-- The sum of the homomorphisms of the components. -/
def decompositionHom :
    (⨁ c, Matrix.ToLieAlgebra ℂ (component C c).cartan) →ₗ⁅ℂ⁆ L :=
  DirectSum.toLieAlgebra L (componentHom hA) fun _ _ h => lie_componentHom_componentHom hA h

/-- Its restriction to a summand. -/
theorem decompositionHom_of (c : Component C) (x : Matrix.ToLieAlgebra ℂ (component C c).cartan) :
    decompositionHom hA (DirectSum.of (fun d => Matrix.ToLieAlgebra ℂ (component C d).cartan) c x) =
      componentHom hA c x :=
  DirectSum.toModule_lof (φ := fun i => (componentHom hA i).toLinearMap) ℂ c x

/-- Different components are orthogonal for an invariant form. -/
theorem apply_componentHom_eq_zero {κ : LinearMap.BilinForm ℂ L} (hκ : κ.lieInvariant L)
    {c c' : Component C} (h : c ≠ c') (x : Matrix.ToLieAlgebra ℂ (component C c).cartan)
    (y : Matrix.ToLieAlgebra ℂ (component C c').cartan) :
    κ (componentHom hA c x) (componentHom hA c' y) = 0 := by
  let S : LieSubalgebra ℂ (Matrix.ToLieAlgebra ℂ (component C c).cartan) :=
    { LinearMap.ker ((κ.flip (componentHom hA c' y)) ∘ₗ (componentHom hA c).toLinearMap) with
      lie_mem' := fun {u v} _ _ => by
        change κ (componentHom hA c ⁅u, v⁆) (componentHom hA c' y) = 0
        rw [LieHom.map_lie, hκ, lie_componentHom_componentHom hA h, map_zero, neg_zero] }
  have hinv : ∀ u v w, κ ⁅u, v⁆ w = -κ v ⁅u, w⁆ := hκ
  have := eq_top_of_genE_genF_mem (component C c).cartan S (fun i => ?_) (fun i => ?_) x
  · exact this
  · change κ (componentHom hA c _) (componentHom hA c' y) = 0
    have hs := (isSerreFamily_gen (k := ℂ) (A := (component C c).cartan)).lie_H_E i i
    have hz : κ (componentHom hA c ⁅genH ℂ (component C c).cartan i,
        genE ℂ (component C c).cartan i⁆) (componentHom hA c' y) = 0 := by
      rw [LieHom.map_lie, hinv, lie_componentHom_componentHom hA h, map_zero, neg_zero]
    rw [hs, (component C c).cartan_diag, map_zsmul, map_zsmul, LinearMap.smul_apply] at hz
    exact (smul_eq_zero.1 hz).resolve_left two_ne_zero
  · change κ (componentHom hA c _) (componentHom hA c' y) = 0
    have hs := (isSerreFamily_gen (k := ℂ) (A := (component C c).cartan)).lie_H_F i i
    have hz : κ (componentHom hA c ⁅genH ℂ (component C c).cartan i,
        genF ℂ (component C c).cartan i⁆) (componentHom hA c' y) = 0 := by
      rw [LieHom.map_lie, hinv, lie_componentHom_componentHom hA h, map_zero, neg_zero]
    rw [hs, (component C c).cartan_diag, map_neg, map_zsmul, map_neg, map_zsmul,
      LinearMap.neg_apply, neg_eq_zero, LinearMap.smul_apply] at hz
    exact (smul_eq_zero.1 hz).resolve_left two_ne_zero

variable [LieAlgebra.IsKilling ℂ L]

omit [DecidableEq ι] in
/-- The Killing form is not zero on `(f i, e i)`. -/
theorem killingForm_f_e_ne_zero (b : LieAlgebra.Basis ι H) (i : ι) :
    killingForm ℂ L (b.f i) (b.e i) ≠ 0 := by
  have := b.isCartanSubalgebra
  exact b.apply_f_e_ne_zero_of_bijective (LieModule.traceForm_lieInvariant ℂ L L)
    (LieAlgebra.IsKilling.cartanEquivDual (K := ℂ) (L := L) H).bijective i

/-- **The sum of the components is the Lie algebra.** -/
theorem bijective_decompositionHom (hC : C.IsFiniteType) :
    Function.Bijective (decompositionHom hA) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => DFinsupp.ext fun c => ?_, ?_⟩
  · let s := (componentHom hA c).toLinearMap
    refine SerreSimple.eq_zero_of_invariantForm (isFiniteType_component C hC c)
      (B := (killingForm ℂ L).compl₁₂ s s) (fun u v => LieModule.traceForm_comm ℂ L L _ _)
      (fun u v w => ?_) (fun i => ?_) fun y => ?_
    · change killingForm ℂ L (componentHom hA c ⁅u, v⁆) _ =
        killingForm ℂ L _ (componentHom hA c ⁅v, w⁆)
      rw [LieHom.map_lie, LieHom.map_lie]
      exact LieModule.traceForm_apply_lie_apply ℂ L L _ _ _
    · change killingForm ℂ L (componentHom hA c (genE ℂ (component C c).cartan i))
        (componentHom hA c (genF ℂ (component C c).cartan i)) ≠ 0
      rw [(componentHom_gen hA c i).2.1, (componentHom_gen hA c i).2.2,
        LieModule.traceForm_comm]
      exact killingForm_f_e_ne_zero b i.1
    · have key : ∀ z, killingForm ℂ L (decompositionHom hA z) (componentHom hA c y) =
          killingForm ℂ L (componentHom hA c (z c)) (componentHom hA c y) := by
        intro z
        induction z using DirectSum.induction_on with
        | zero => simp
        | of d u =>
          rw [decompositionHom_of]
          rcases eq_or_ne d c with rfl | hd
          · rw [DirectSum.of_eq_same]
          · rw [DirectSum.of_eq_of_ne _ _ _ hd.symm, map_zero, LinearMap.map_zero₂,
              apply_componentHom_eq_zero hA (LieModule.traceForm_lieInvariant ℂ L L) hd]
        | add u v hu hv =>
          rw [map_add, LinearMap.map_add₂, hu, hv, DirectSum.add_apply, map_add,
            LinearMap.map_add₂]
      change killingForm ℂ L (componentHom hA c (x c)) (componentHom hA c y) = 0
      rw [← key x, hx, LinearMap.map_zero₂]
  · rw [← LieHom.range_eq_top, eq_top_iff, ← b.span_ef, LieSubalgebra.lieSpan_le]
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨_, (decompositionHom_of hA (componentOf C i)
        (genE ℂ (component C (componentOf C i)).cartan ⟨i, rfl⟩)).trans
          (componentHom_gen hA _ _).2.1⟩
    · exact ⟨_, (decompositionHom_of hA (componentOf C i)
        (genF ℂ (component C (componentOf C i)).cartan ⟨i, rfl⟩)).trans
          (componentHom_gen hA _ _).2.2⟩

/-- The isomorphism of the sum of the components with the Lie algebra. -/
def decompositionEquiv (hC : C.IsFiniteType) :
    (⨁ c, Matrix.ToLieAlgebra ℂ (component C c).cartan) ≃ₗ⁅ℂ⁆ L :=
  LieEquiv.ofBijective (decompositionHom hA) (bijective_decompositionHom hA hC)

/-- The isomorphism on a summand. -/
theorem decompositionEquiv_of (hC : C.IsFiniteType) (c : Component C)
    (x : Matrix.ToLieAlgebra ℂ (component C c).cartan) :
    decompositionEquiv hA hC
      (DirectSum.of (fun d => Matrix.ToLieAlgebra ℂ (component C d).cartan) c x) =
      componentHom hA c x :=
  decompositionHom_of hA c x

/-- The homomorphism of a component is injective. -/
theorem injective_componentHom (hC : C.IsFiniteType) (c : Component C) :
    Function.Injective (componentHom hA c) := fun x y h =>
  DirectSum.of_injective c ((bijective_decompositionHom hA hC).1 (by
    rwa [decompositionHom_of, decompositionHom_of]))

/-- The image of a component as an ideal. -/
def componentIdeal (hC : C.IsFiniteType) (c : Component C) : LieIdeal ℂ L where
  __ := LinearMap.range (componentHom hA c).toLinearMap
  lie_mem {z m} hm := by
    obtain ⟨y, rfl⟩ := hm
    obtain ⟨x, rfl⟩ := (bijective_decompositionHom hA hC).2 z
    refine ⟨⁅x c, y⁆, ?_⟩
    change componentHom hA c ⁅x c, y⁆ = ⁅decompositionHom hA x, componentHom hA c y⁆
    rw [← decompositionHom_of hA c y, ← LieHom.map_lie, ← decompositionHom_of hA c]
    congr 1
    refine DFinsupp.ext fun d => ?_
    rw [DirectSum.bracket_apply]
    rcases eq_or_ne d c with rfl | hd
    · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ hd, DirectSum.of_eq_of_ne _ _ _ hd, lie_zero]

/-- The image of a component is a simple ideal. -/
theorem isSimple_componentIdeal (hC : C.IsFiniteType) (c : Component C) :
    LieAlgebra.IsSimple ℂ (componentIdeal hA hC c) := by
  have hS : LieAlgebra.IsSimple ℂ (Matrix.ToLieAlgebra ℂ (component C c).cartan) :=
    SerreSimple.isSimple_toLieAlgebra (isFiniteType_component C hC c)
      (isIndecomposable_component C c)
  let f : Matrix.ToLieAlgebra ℂ (component C c).cartan →ₗ⁅ℂ⁆ componentIdeal hA hC c :=
    { toFun := fun x => ⟨componentHom hA c x, x, rfl⟩
      map_add' := fun x y => Subtype.ext (map_add (componentHom hA c) x y)
      map_smul' := fun r x => Subtype.ext (map_smul (componentHom hA c) r x)
      map_lie' := fun {x y} => Subtype.ext (LieHom.map_lie (componentHom hA c) x y) }
  have hinj : Function.Injective f := fun x y h =>
    injective_componentHom hA hC c (congrArg Subtype.val h)
  have hsurj : Function.Surjective f := fun z => by
    obtain ⟨x, hx⟩ := z.2
    exact ⟨x, Subtype.ext hx⟩
  constructor
  swap
  · intro h
    refine hS.non_abelian ⟨fun x y => hinj ?_⟩
    rw [LieHom.map_lie, map_zero, h.trivial]
  intro J
  rcases hS.eq_bot_or_eq_top (J.comap f) with h | h
  · refine Or.inl ((LieSubmodule.eq_bot_iff J).2 fun z hz => ?_)
    obtain ⟨x, rfl⟩ := hsurj z
    have hx : x ∈ J.comap f := hz
    rw [h, LieSubmodule.mem_bot] at hx
    rw [hx, map_zero]
  · refine Or.inr (eq_top_iff.2 fun z _ => ?_)
    obtain ⟨x, rfl⟩ := hsurj z
    have hx : x ∈ J.comap f := h ▸ LieSubmodule.mem_top x
    exact hx

end LowDimensionalTopology.SerreDecomposition

end
