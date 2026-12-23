import Canon.Lemmas.DerivedGeometry.Cells.PushExtension
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Amplitude.Perfect
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Invariance.LinearComplex
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.SingularLocus.Fibre
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Smooth.Cells
import Mathlib.RingTheory.Kaehler.Basic

/-!
# The amplitude of a pushout of smooth algebras

Let `E` be a cell extension of a semifree algebra `B` and `φ : B → B'` a map. If the linear
complexes of `B`, of `E` and of `B'` are exact in positive degrees with coefficients in every
module, as for smooth algebras, that of the cobase change of `E` along `φ` is exact above degree
one, and its classes of degree one embed into the differentials of `H₀ B`, so that they are
finitely generated when `H₀ B` is of finite type.

* `DerivedGeometry.linearDWith_coefficientMap_linearPart`: maps of linear complexes with
  coefficients;
* `DerivedGeometry.CellExtension.isExactAfterTensor_push`: exactness above degree one;
* `DerivedGeometry.CellExtension.isFiniteDegreeOne_push`: finiteness in degree one.
-/

universe u

open CategoryTheory CommDGAlgCat
open scoped TensorProduct

namespace DerivedGeometry

open Amplitude

variable {k : Type u} [CommRing k] [Algebra ℚ k]

section Functoriality

variable {A B : CommDGAlgCat.{u} k} (GA : FreeGenerators A) (GB : FreeGenerators B) (φ : B ⟶ A)
  (N : Type u) [AddCommGroup N] [Module A.zeroHomology N] [Module B.zeroHomology N]

/-- A map of linear complexes with coefficients commutes with the differentials. -/
theorem linearDWith_coefficientMap_linearPart
    (hN : ∀ (c : B.zeroHomology) (y : N), c • y = mapZeroHomology φ c • y) (x : GB.Index →₀ N) :
    GA.linearDWith N (coefficientMap N (fun i => GA.linearPart (φ.hom.toAlgHom (GB.gen i))) x) =
      coefficientMap N (fun i => GA.linearPart (φ.hom.toAlgHom (GB.gen i)))
        (GB.linearDWith N x) := by
  let P : GB.Index → GA.LinearModule := fun i => GA.linearPart (φ.hom.toAlgHom (GB.gen i))
  let DA : GA.Index → GA.LinearModule := fun i => GA.linearPart (A.obj.d (GA.gen i))
  let DB : GB.Index → GB.Index →₀ A.zeroHomology := fun i =>
    push (mapZeroHomology φ).toRingHom (GB.linearPart (B.obj.d (GB.gen i)))
  have hDB : ∀ y, GB.linearDWith N y = coefficientMap N DB y := fun y => by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | single i c =>
      refine Finsupp.ext fun j => ?_
      rw [GB.linearDWith_single, coefficientMap_single, hN]
      rfl
  have hPD : ∀ i, Finsupp.linearCombination A.zeroHomology DA (P i) =
      Finsupp.linearCombination A.zeroHomology P (DB i) := fun i => by
    show GA.linearD (GA.linearPart _) = _
    rw [← GA.linearPart_d, ← φ.hom.map_d, linearPart_map GA GB φ,
      linearComplexMap_eq_linearCombination]
  rw [hDB, show GA.linearDWith N (coefficientMap N P x) = coefficientMap N DA (coefficientMap N P x)
    from rfl, coefficientMap_comp, coefficientMap_comp, funext hPD]

omit [Module B.zeroHomology N] in
/-- A map of linear complexes with coefficients keeps degrees. -/
theorem coefficientMap_linearPart_apply_of_degree {d : ℕ} {x : GB.Index →₀ N}
    (hx : ∀ i, GB.degree i ≠ d → x i = 0) (l : GA.Index) (hl : GA.degree l ≠ d) :
    coefficientMap N (fun i => GA.linearPart (φ.hom.toAlgHom (GB.gen i))) x l = 0 :=
  coefficientMap_apply_eq_zero N _ x l fun i => by
    by_cases hi : GB.degree i = d
    · exact Or.inr (GA.linearPart_apply_eq_zero (φ.hom.map_mem (GB.gen_mem i))
        (by rw [hi]; exact_mod_cast hl))
    · exact Or.inl (hx i hi)

end Functoriality

namespace CellExtension

attribute [local instance] CellExtension.order FreeGenerators.order

variable {B B' : CommDGAlgCat.{u} k} (E : CellExtension B) (φ : B ⟶ B') (G : FreeGenerators B)
  (G' : FreeGenerators B')
  (hB : ∀ (N : Type u) [AddCommGroup N] [Module B.zeroHomology N] (d : ℕ), 1 ≤ d →
    ∀ x : G.Index →₀ N, (∀ i, G.degree i ≠ d → x i = 0) → G.linearDWith N x = 0 →
      ∃ η : G.Index →₀ N, (∀ i, G.degree i ≠ d + 1 → η i = 0) ∧ G.linearDWith N η = x)
  (hE : ∀ (N : Type u) [AddCommGroup N] [Module E.total.zeroHomology N] (d : ℕ), 1 ≤ d →
    ∀ x : (E.generators G).Index →₀ N, (∀ i, (E.generators G).degree i ≠ d → x i = 0) →
      (E.generators G).linearDWith N x = 0 →
        ∃ η : (E.generators G).Index →₀ N, (∀ i, (E.generators G).degree i ≠ d + 1 → η i = 0) ∧
          (E.generators G).linearDWith N η = x)
  (hB' : ∀ (N : Type u) [AddCommGroup N] [Module B'.zeroHomology N] (d : ℕ), 1 ≤ d →
    ∀ x : G'.Index →₀ N, (∀ i, G'.degree i ≠ d → x i = 0) → G'.linearDWith N x = 0 →
      ∃ η : G'.Index →₀ N, (∀ i, G'.degree i ≠ d + 1 → η i = 0) ∧ G'.linearDWith N η = x)

variable (N : Type u) [AddCommGroup N] [Module (E.push φ).total.zeroHomology N]

/-- The cell components of a chain of the cobase change, as a chain of the extension. -/
noncomputable def cellChain (w : ((E.push φ).generators G').Index →₀ N) :
    (E.generators G).Index →₀ N :=
  Finsupp.mapDomain (E.cellIndex G)
    (Finsupp.comapDomain ((E.push φ).cellIndex G') w fun _ _ _ _ h =>
      ((E.push φ).cellIndex_inj G').1 h)

omit [Module (E.push φ).total.zeroHomology N] in
theorem cellChain_cell (w : ((E.push φ).generators G').Index →₀ N) (j : E.Index) :
    E.cellChain φ G G' N w (E.cellIndex G j) = w ((E.push φ).cellIndex G' j) := by
  rw [cellChain, Finsupp.mapDomain_apply fun _ _ h => (E.cellIndex_inj G).1 h]
  rfl

omit [Module (E.push φ).total.zeroHomology N] in
theorem cellChain_apply_of_degree {d : ℕ} {w : ((E.push φ).generators G').Index →₀ N}
    (hw : ∀ l, ((E.push φ).generators G').degree l ≠ d → w l = 0) (l : (E.generators G).Index)
    (hl : (E.generators G).degree l ≠ d) : E.cellChain φ G G' N w l = 0 := by
  rcases E.generators_cases G l with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact Finsupp.mapDomain_of_notMem_range _ _ (by
      rintro ⟨j, h⟩; exact E.baseIndex_ne_cellIndex G i j h.symm)
  · rw [cellChain_cell]
    exact hw _ hl

/-- The cell components of an image are the cell components. -/
theorem coefficientMap_pushHom_cell (x : (E.generators G).Index →₀ N) (j : E.Index) :
    coefficientMap N (fun i => ((E.push φ).generators G').linearPart
        ((E.pushHom φ).hom.toAlgHom ((E.generators G).gen i))) x ((E.push φ).cellIndex G' j) =
      x (E.cellIndex G j) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, hp, hq]
  | single i y =>
    rw [coefficientMap_single, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
      LinearMap.toSpanSingleton_apply]
    rcases E.generators_cases G i with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [E.gen_baseIndex, show (E.pushHom φ).hom.toAlgHom (E.incl.hom.toAlgHom (G.gen a)) =
        (E.push φ).incl.hom.toAlgHom (φ.hom.toAlgHom (G.gen a)) from
          congrArg (fun F : B ⟶ (E.push φ).total => F.hom.toAlgHom (G.gen a)) (E.incl_pushHom φ),
        (E.push φ).linearPart_incl_cell, zero_smul,
        Finsupp.single_eq_of_ne fun h => E.baseIndex_ne_cellIndex G a j h.symm]
    · rw [E.gen_cellIndex, E.pushHom_gen, ← (E.push φ).gen_cellIndex G' b,
        FreeGenerators.linearPart_gen, Finsupp.single_apply, Finsupp.single_apply]
      simp only [(E.push φ).cellIndex_inj G', E.cellIndex_inj G]
      split_ifs <;> simp_all

variable [Module E.total.zeroHomology N] [Module B.zeroHomology N]
  (hN : ∀ (c : E.total.zeroHomology) (y : N), c • y = mapZeroHomology (E.pushHom φ) c • y)
  (hN' : ∀ (c : B.zeroHomology) (y : N), c • y = mapZeroHomology E.incl c • y)

omit [Module B.zeroHomology N] in
include hN in
/-- The differential of the cell components of a cycle lies in the base. -/
theorem exists_linearDWith_cellChain (w : ((E.push φ).generators G').Index →₀ N) {d : ℕ}
    (hw : ∀ l, ((E.push φ).generators G').degree l ≠ d + 1 → w l = 0)
    (hdw : ((E.push φ).generators G').linearDWith N w = 0) :
    (E.generators G).linearDWith N (E.cellChain φ G G' N w) =
        Finsupp.mapDomain (E.baseIndex G)
          (Finsupp.comapDomain (E.baseIndex G)
            ((E.generators G).linearDWith N (E.cellChain φ G G' N w))
            fun _ _ _ _ h => (E.baseIndex_inj G).1 h) ∧
      ∀ i, G.degree i ≠ d →
        (E.generators G).linearDWith N (E.cellChain φ G G' N w) (E.baseIndex G i) = 0 := by
  classical
  let R := (E.push φ).generators G'
  let : Module B'.zeroHomology N := Module.compHom N (mapZeroHomology (E.push φ).incl).toRingHom
  let x := E.cellChain φ G G' N w
  let P := fun i => R.linearPart ((E.pushHom φ).hom.toAlgHom ((E.generators G).gen i))
  refine ⟨Finsupp.ext fun l => ?_, fun i hi => Amplitude.linearDWith_apply_of_degree _ _
    (E.cellChain_apply_of_degree φ G G' N hw) hi⟩
  rcases E.generators_cases G l with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rw [Finsupp.mapDomain_apply (fun _ _ h => (E.baseIndex_inj G).1 h)]
    rfl
  · rw [Finsupp.mapDomain_of_notMem_range _ _ (by
      rintro ⟨i, h⟩; exact E.baseIndex_ne_cellIndex G i j h),
      ← E.coefficientMap_pushHom_cell φ G G' N,
      ← linearDWith_coefficientMap_linearPart R (E.generators G) (E.pushHom φ) N hN]
    have hu : ∀ j', (coefficientMap N P x - w) ((E.push φ).cellIndex G' j') = 0 := fun j' => by
      rw [Finsupp.sub_apply, E.coefficientMap_pushHom_cell, E.cellChain_cell, sub_self]
    have hu' : coefficientMap N P x - w = Finsupp.mapDomain ((E.push φ).baseIndex G')
        (Finsupp.comapDomain ((E.push φ).baseIndex G') (coefficientMap N P x - w)
          fun _ _ _ _ h => ((E.push φ).baseIndex_inj G').1 h) := by
      ext l
      rcases (E.push φ).generators_cases G' l with ⟨i, rfl⟩ | ⟨j', rfl⟩
      · rw [Finsupp.mapDomain_apply (fun _ _ h => ((E.push φ).baseIndex_inj G').1 h)]
        rfl
      · rw [hu, Finsupp.mapDomain_of_notMem_range _ _ (by
          rintro ⟨i, h⟩; exact (E.push φ).baseIndex_ne_cellIndex G' i j' h)]
    have key : R.linearDWith N (coefficientMap N P x) =
        R.linearDWith N (coefficientMap N P x - w) := by rw [map_sub, hdw, sub_zero]
    rw [key, hu', (E.push φ).linearDWith_mapDomain G' N (fun _ _ => rfl)]
    exact Finsupp.mapDomain_of_notMem_range _ _ (by
      rintro ⟨i, h⟩; exact (E.push φ).baseIndex_ne_cellIndex G' i j h)

include hE hB' hN hN' in
/-- A cycle whose cell components have, up to boundaries of the base, no differential bounds. -/
theorem exists_primitive_of_cellChain {d : ℕ} (w : ((E.push φ).generators G').Index →₀ N)
    (hw : ∀ l, ((E.push φ).generators G').degree l ≠ d + 1 → w l = 0)
    (hdw : ((E.push φ).generators G').linearDWith N w = 0) (η₀ : G.Index →₀ N)
    (hη₀ : ∀ i, G.degree i ≠ d + 1 → η₀ i = 0)
    (hdη₀ : G.linearDWith N η₀ = Finsupp.comapDomain (E.baseIndex G)
      ((E.generators G).linearDWith N (E.cellChain φ G G' N w))
      fun _ _ _ _ h => (E.baseIndex_inj G).1 h) :
    ∃ η : ((E.push φ).generators G').Index →₀ N,
      (∀ l, ((E.push φ).generators G').degree l ≠ d + 2 → η l = 0) ∧
        ((E.push φ).generators G').linearDWith N η = w := by
  classical
  let R := (E.push φ).generators G'
  let : Module B'.zeroHomology N := Module.compHom N (mapZeroHomology (E.push φ).incl).toRingHom
  let x := E.cellChain φ G G' N w
  let P := fun i => R.linearPart ((E.pushHom φ).hom.toAlgHom ((E.generators G).gen i))
  let x' := x - Finsupp.mapDomain (E.baseIndex G) η₀
  obtain ⟨ζ, hζ, hdζ⟩ := hE N (d + 1) (by omega) x'
    (fun l hl => by
      rw [Finsupp.sub_apply, E.cellChain_apply_of_degree φ G G' N hw l hl, zero_sub, neg_eq_zero]
      rcases E.generators_cases G l with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · rw [Finsupp.mapDomain_apply (fun _ _ h => (E.baseIndex_inj G).1 h)]
        exact hη₀ i hl
      · exact Finsupp.mapDomain_of_notMem_range _ _ (by
          rintro ⟨i, h⟩; exact E.baseIndex_ne_cellIndex G i j h))
    (by rw [map_sub, E.linearDWith_mapDomain G N hN', hdη₀,
      ← (E.exists_linearDWith_cellChain φ G G' N hN w hw hdw).1, sub_self])
  let u := w - R.linearDWith N (coefficientMap N P ζ)
  have hu : ∀ j, u ((E.push φ).cellIndex G' j) = 0 := fun j => by
    rw [Finsupp.sub_apply, linearDWith_coefficientMap_linearPart R (E.generators G)
      (E.pushHom φ) N hN, hdζ, E.coefficientMap_pushHom_cell, Finsupp.sub_apply,
      E.cellChain_cell, Finsupp.mapDomain_of_notMem_range _ _ (by
        rintro ⟨i, h⟩; exact E.baseIndex_ne_cellIndex G i j h), sub_zero, sub_self]
  have hu' : u = Finsupp.mapDomain ((E.push φ).baseIndex G')
      (Finsupp.comapDomain ((E.push φ).baseIndex G') u
        fun _ _ _ _ h => ((E.push φ).baseIndex_inj G').1 h) := by
    ext l
    rcases (E.push φ).generators_cases G' l with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [Finsupp.mapDomain_apply (fun _ _ h => ((E.push φ).baseIndex_inj G').1 h)]
      rfl
    · rw [hu, Finsupp.mapDomain_of_notMem_range _ _ (by
        rintro ⟨i, h⟩; exact (E.push φ).baseIndex_ne_cellIndex G' i j h)]
  have hζ' := coefficientMap_linearPart_apply_of_degree R (E.generators G) (E.pushHom φ) N hζ
  have hud : ∀ l, R.degree l ≠ d + 1 → u l = 0 := fun l hl => by
    rw [Finsupp.sub_apply, hw l hl, Amplitude.linearDWith_apply_of_degree R N hζ' hl, sub_zero]
  have hdu : R.linearDWith N u = 0 := by
    rw [map_sub, hdw, Amplitude.linearDWith_linearDWith, sub_zero]
  rw [hu', (E.push φ).linearDWith_mapDomain G' N (fun _ _ => rfl)] at hdu
  obtain ⟨η', hη', hdη'⟩ := hB' N (d + 1) (by omega) _
    (fun i hi => hud ((E.push φ).baseIndex G' i) hi)
    (Finsupp.mapDomain_injective (fun _ _ h => ((E.push φ).baseIndex_inj G').1 h)
      (hdu.trans Finsupp.mapDomain_zero.symm))
  refine ⟨Finsupp.mapDomain ((E.push φ).baseIndex G') η' + coefficientMap N P ζ,
    fun l hl => ?_, ?_⟩
  · rw [Finsupp.add_apply, hζ' l hl, add_zero]
    rcases (E.push φ).generators_cases G' l with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [Finsupp.mapDomain_apply (fun _ _ h => ((E.push φ).baseIndex_inj G').1 h)]
      exact hη' i hl
    · exact Finsupp.mapDomain_of_notMem_range _ _ (by
        rintro ⟨i, h⟩; exact (E.push φ).baseIndex_ne_cellIndex G' i j h)
  · rw [map_add, (E.push φ).linearDWith_mapDomain G' N (fun _ _ => rfl), hdη', ← hu',
      sub_add_cancel]

include hB hE hB' in
/-- **The linear complex of a pushout of smooth algebras is exact above degree one.** -/
theorem isExactAfterTensor_push : IsExactAfterTensor ((E.push φ).generators G') := by
  refine Amplitude.isExactAfterTensor _ fun N _ _ d hd w hw hdw => ?_
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  let : Module E.total.zeroHomology N := Module.compHom N (mapZeroHomology (E.pushHom φ)).toRingHom
  let : Module B.zeroHomology N := Module.compHom N (mapZeroHomology E.incl).toRingHom
  obtain ⟨hbase, hdeg⟩ := E.exists_linearDWith_cellChain φ G G' N (fun _ _ => rfl) w hw hdw
  have hz := congrArg ((E.generators G).linearDWith N) hbase
  rw [Amplitude.linearDWith_linearDWith, E.linearDWith_mapDomain G N (fun _ _ => rfl)] at hz
  obtain ⟨η₀, hη₀, hdη₀⟩ := hB N d (by omega) _ hdeg
    (Finsupp.mapDomain_injective (fun _ _ h => (E.baseIndex_inj G).1 h)
      (hz.symm.trans Finsupp.mapDomain_zero.symm))
  exact E.exists_primitive_of_cellChain φ G G' hE hB' N (fun _ _ => rfl) (fun _ _ => rfl) w hw
    hdw η₀ hη₀ hdη₀

include hE hB' in
/-- **The classes of degree one of a pushout of smooth algebras are finitely generated**: they
embed into the differentials of `H₀ B`. -/
theorem isFiniteDegreeOne_push [Algebra.FiniteType k B.zeroHomology]
    [IsNoetherianRing (E.push φ).total.zeroHomology] :
    IsFiniteDegreeOne ((E.push φ).generators G') := by
  classical
  let R := (E.push φ).generators G'
  let T := (E.push φ).total.zeroHomology
  let : Algebra B.zeroHomology T :=
    ((mapZeroHomology (E.pushHom φ)).comp (mapZeroHomology E.incl)).toRingHom.toAlgebra
  let : Module E.total.zeroHomology T := Module.compHom T (mapZeroHomology (E.pushHom φ)).toRingHom
  have hN' : ∀ (c : B.zeroHomology) (y : T), c • y = mapZeroHomology E.incl c • y :=
    fun c y => (Algebra.smul_def c y).trans rfl
  let D := fun i => KaehlerDifferential.D k B.zeroHomology (G.classZero (G.gen i))
  let DE : (E.generators G).Index → (E.generators G).Index →₀ T := fun i =>
    Amplitude.push (mapZeroHomology (E.pushHom φ)).toRingHom
      ((E.generators G).linearPart (E.total.obj.d ((E.generators G).gen i)))
  have hDE : ∀ y, (E.generators G).linearDWith T y = coefficientMap T DE y := fun y => by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | single i c =>
      refine Finsupp.ext fun j => ?_
      rw [(E.generators G).linearDWith_single, coefficientMap_single]
      rfl
  let z : R.LinearModule →ₗ[T] (G.Index →₀ T) :=
    Finsupp.lcomapDomain (E.baseIndex G) (fun _ _ h => (E.baseIndex_inj G).1 h) ∘ₗ
      coefficientMap T DE ∘ₗ Finsupp.lmapDomain T T (E.cellIndex G) ∘ₗ
        Finsupp.lcomapDomain ((E.push φ).cellIndex G') fun _ _ h =>
          ((E.push φ).cellIndex_inj G').1 h
  have hz : ∀ w, z w = Finsupp.comapDomain (E.baseIndex G)
      ((E.generators G).linearDWith T (E.cellChain φ G G' T w))
      fun _ _ _ _ h => (E.baseIndex_inj G).1 h := fun w => by
    rw [hDE]
    rfl
  let κ : R.LinearModule →ₗ[T] T ⊗[B.zeroHomology] Ω[B.zeroHomology⁄k] :=
    Finsupp.linearCombination T (fun i => (1 : T) ⊗ₜ[B.zeroHomology] D i) ∘ₗ z
  let Z : Submodule T R.LinearModule := R.linearPiece 1 ⊓ LinearMap.ker R.linearD
  obtain ⟨m, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian (Z.map κ))
  choose c₀ hc₀ hcv using fun j : Fin m =>
    Submodule.mem_map.1 (hv.le (Submodule.subset_span (Set.mem_range_self j)))
  refine ⟨m, c₀, fun j => ⟨(hc₀ j).1, LinearMap.mem_ker.1 (hc₀ j).2⟩, fun w hw hdw => ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun T).1
    (hv.ge (Submodule.mem_map_of_mem (f := κ) (show w ∈ Z from ⟨hw, hdw⟩)))
  have hmem : w - ∑ j, c j • c₀ j ∈ Z :=
    sub_mem ⟨hw, hdw⟩ (sum_mem fun j _ => Z.smul_mem _ (hc₀ j))
  have hzero : κ (w - ∑ j, c j • c₀ j) = 0 := by
    simp only [map_sub, map_sum, map_smul, hcv, hc, sub_self]
  let w' := w - ∑ j, c j • c₀ j
  have hw' : ∀ l, R.degree l ≠ 0 + 1 → w' l = 0 := (R.mem_linearPiece).1 hmem.1
  have hdw' : R.linearDWith T w' = 0 :=
    (LinearMap.congr_fun R.linearDWith_self _).trans hmem.2
  obtain ⟨η₀, hη₀, hdη₀⟩ := G.exists_linearDWith_eq_of_kaehler T (z w')
    (fun i hi => by
      rw [hz]
      exact (E.exists_linearDWith_cellChain φ G G' T (fun _ _ => rfl) w' hw' hdw').2 i hi)
    (by
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hzero
      show _ = z w' i • ((1 : T) ⊗ₜ[B.zeroHomology] D i)
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one])
  obtain ⟨η, hη, hdη⟩ := E.exists_primitive_of_cellChain φ G G' hE hB' T (fun _ _ => rfl) hN'
    w' hw' hdw' η₀ hη₀ (hdη₀.trans (hz w'))
  refine ⟨c, η, (R.mem_linearPiece).2 hη, ?_⟩
  rw [← LinearMap.congr_fun R.linearDWith_self η, hdη]
  exact (add_sub_cancel _ w).symm

end CellExtension

end DerivedGeometry
