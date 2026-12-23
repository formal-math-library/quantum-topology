import Canon.Lemmas.DerivedGeometry.EtaleLift.DerivationTest
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Localisation.Locality
import Canon.Lemmas.DerivedGeometry.SingularSupport.CellLinear

/-!
# The linear complex along an extension with null tests

When the tests of degree `d` of a cell extension are null, a chain of the extension with any
coefficients whose differential has no cell component of degree `d - 1` has, up to boundaries, no
cell component of degree `d`.  So for tests null in positive degrees the linear complex of the
base, with coefficients over `H₀` of the extension, has in positive degrees the homology of that
of the extension.

## Main results

* `DerivedGeometry.CellExtension.exists_sub_linearDWith_cell_eq_zero`: cell components bound.
* `DerivedGeometry.CellExtension.exists_eq_mapDomain_add_linearDWith`: cycles come from the base.
* `DerivedGeometry.CellExtension.exists_linearDWith_eq_of_mapDomain`: boundaries come from the base.
-/

universe u

open CategoryTheory CommDGAlgCat

noncomputable section

namespace DerivedGeometry

attribute [local instance] CellExtension.order FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : CommDGAlgCat.{u} k}

namespace Amplitude

variable (G : FreeGenerators A) (N : Type u) [AddCommGroup N] [Module A.zeroHomology N]

omit [Algebra ℚ k] in
/-- The differential with coefficients of a basis chain. -/
theorem linearDWith_single_eq (i : G.Index) (y : N) :
    G.linearDWith N (Finsupp.single i y) = Finsupp.mapRange.linearMap
      (LinearMap.toSpanSingleton A.zeroHomology N y) (G.linearPart (A.obj.d (G.gen i))) :=
  Finsupp.ext fun j => G.linearDWith_single N i y j

/-- The differential with coefficients squares to zero. -/
theorem linearDWith_linearDWith (z : G.Index →₀ N) :
    G.linearDWith N (G.linearDWith N z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq]
  | single i y =>
    rw [linearDWith_single_eq, linearDWith_mapRange, G.linearDWith_self, ← G.linearPart_d,
      A.obj.d_d, map_zero, map_zero]

/-- The differential with coefficients lowers the degree by one. -/
theorem linearDWith_apply_of_degree {d : ℕ} {z : G.Index →₀ N}
    (hz : ∀ i, G.degree i ≠ d + 1 → z i = 0) {j : G.Index} (hj : G.degree j ≠ d) :
    G.linearDWith N z j = 0 := by
  rw [← z.sum_single, map_finsuppSum, Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' : G.degree i = d + 1 := by_contra fun h => Finsupp.mem_support_iff.1 hi (hz i h)
  show G.linearDWith N (Finsupp.single i (z i)) j = 0
  rw [G.linearDWith_single, G.linearPart_apply_eq_zero (A.obj.d_mem (G.gen_mem i)) (by omega),
    zero_smul]

end Amplitude

namespace CellExtension

open Amplitude

variable (E : CellExtension A) (G : FreeGenerators A)

/-- A chain of the base keeps its degree in the extension. -/
theorem mapDomain_apply_of_degree {N : Type u} [AddCommGroup N] {d : ℕ} {x : G.Index →₀ N}
    (hx : ∀ i, G.degree i ≠ d → x i = 0) {i : (E.generators G).Index}
    (hi : (E.generators G).degree i ≠ d) : x.mapDomain (E.baseIndex G) i = 0 := by
  rcases E.generators_cases G i with ⟨j, rfl⟩ | ⟨l, rfl⟩
  · rw [Finsupp.mapDomain_apply (baseIndex_injective E G)]
    exact hx j (by rwa [degree_baseIndex] at hi)
  · exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨j, hj⟩ => E.baseIndex_ne_cellIndex G j l hj

/-- **Cell components bound.** If the tests of degree `d` are null, a chain whose differential
has no cell component of degree `d - 1` has none of degree `d` up to a boundary. -/
theorem exists_sub_linearDWith_cell_eq_zero {d : ℕ}
    (hnull : NullTests E.incl (E.generators G).classZero (d : ℤ)) (N : Type u) [AddCommGroup N]
    [Module E.total.zeroHomology N] (w : (E.generators G).Index →₀ N)
    (hw : ∀ l, E.degree l + 1 = d → (E.generators G).linearDWith N w (E.cellIndex G l) = 0) :
    ∃ η : (E.generators G).Index →₀ N, (∀ i, (E.generators G).degree i ≠ d + 1 → η i = 0) ∧
      ∀ l, E.degree l = d → (w - (E.generators G).linearDWith N η) (E.cellIndex G l) = 0 := by
  classical
  let T := E.total.zeroHomology
  let GE := E.generators G
  let P : Set GE.Index := {i | ∀ l, E.cellIndex G l = i → E.degree l ≠ d}
  let S : Submodule T (GE.Index →₀ N) := Finsupp.supported N T P ⊔
    (Finsupp.supported N T {i | GE.degree i = d + 1}).map (GE.linearDWith N)
  suffices hmem : w ∈ S by
    obtain ⟨s, hs, _, ⟨η, hη, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hmem
    refine ⟨η, (Finsupp.mem_supported' _ _).1 hη, fun l hl => ?_⟩
    rw [add_sub_cancel_right]
    exact (Finsupp.mem_supported' _ _).1 hs _ fun h => h l rfl hl
  -- the class modulo `S` of a chain as a derivation with values in functionals of coefficients
  let : Module k (N →ₗ[T] (GE.Index →₀ N) ⧸ S) := Module.compHom _ (algebraMap k T)
  have : IsScalarTower k T (N →ₗ[T] (GE.Index →₀ N) ⧸ S) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let φ : GE.LinearModule →ₗ[T] N →ₗ[T] (GE.Index →₀ N) ⧸ S :=
    Finsupp.linearCombination T fun i => S.mkQ.comp (Finsupp.lsingle i)
  have hφ : ∀ z y, φ z y =
      S.mkQ (Finsupp.mapRange.linearMap (LinearMap.toSpanSingleton T N y) z) := fun z y => by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
    | single i c =>
      rw [Finsupp.linearCombination_single, LinearMap.smul_apply, LinearMap.comp_apply,
        ← map_smul, Finsupp.lsingle_apply, Finsupp.smul_single, Finsupp.mapRange.linearMap_apply,
        Finsupp.mapRange_single, LinearMap.toSpanSingleton_apply]
  have hP : ∀ z : GE.LinearModule, (∀ i, i ∉ P → z i = 0) → φ z = 0 := fun z hz =>
    LinearMap.ext fun y => by
      rw [hφ]
      exact (Submodule.Quotient.mk_eq_zero S).2 (Submodule.mem_sup_left
        ((Finsupp.mem_supported' _ _).2 fun i hi => by
          show LinearMap.toSpanSingleton T N y (z i) = 0
          rw [hz i hi, map_zero]))
  have hbdy : ∀ v, S.mkQ (GE.linearDWith N v) = 0 := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq, add_zero]
    | single i y =>
      refine (Submodule.Quotient.mk_eq_zero S).2 ?_
      by_cases hi : GE.degree i = d + 1
      · exact Submodule.mem_sup_right
          ⟨_, (Finsupp.mem_supported' _ _).2 fun j hj => Finsupp.single_eq_of_ne
            fun e => hj (by rw [e]; exact hi), rfl⟩
      · refine Submodule.mem_sup_left ((Finsupp.mem_supported' _ _).2 fun j hj => ?_)
        obtain ⟨l, rfl, hl⟩ : ∃ l, E.cellIndex G l = j ∧ E.degree l = d := by
          simpa [P] using hj
        rw [GE.linearDWith_single, GE.linearPart_apply_eq_zero
          (E.total.obj.d_mem (GE.gen_mem i)) (by rw [E.degree_cellIndex]; omega), zero_smul]
  let D : E.total.obj.carrier →ₗ[k] N →ₗ[T] (GE.Index →₀ N) ⧸ S :=
    { toFun := fun x => φ (GE.linearPart x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun c x => by
        rw [map_smul, ← algebraMap_smul T c (GE.linearPart x), map_smul]
        rfl }
  have hD : IsDerivationInto E.incl GE.classZero D d := by
    refine ⟨fun m hm x hx => hP _ fun i hi => ?_, fun r => hP _ fun i hi => ?_, fun a b => ?_⟩
    · obtain ⟨l, rfl, hl⟩ : ∃ l, E.cellIndex G l = i ∧ E.degree l = d := by simpa [P] using hi
      exact GE.linearPart_apply_eq_zero hx (by rw [E.degree_cellIndex]; omega)
    · obtain ⟨l, rfl, -⟩ : ∃ l, E.cellIndex G l = i ∧ E.degree l = d := by simpa [P] using hi
      exact E.linearPart_incl_cell G r l
    · show φ (GE.linearPart (a * b)) = _
      rw [GE.linearPart_mul, map_add, map_smul, map_smul]
      rfl
  obtain ⟨h, hh, hDh⟩ := hnull _ D hD fun x => LinearMap.ext fun y => by
    show φ (GE.linearPart (E.total.obj.d x)) y = 0
    rw [hφ, GE.linearPart_d, ← GE.linearDWith_self, ← linearDWith_mapRange, hbdy]
  let ψ : GE.Index → N →ₗ[T] (GE.Index →₀ N) ⧸ S := fun j => h (GE.gen j)
  have hψ : ∀ x, h x = Finsupp.linearCombination T ψ (GE.linearPart x) := fun x => by
    induction x using GE.induction_on with
    | hone => rw [hh.map_one, GE.linearPart_one, map_zero]
    | hzero => simp
    | hadd a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | hsmul c a ha =>
      rw [map_smul, map_smul, ha, ← algebraMap_smul T c (GE.linearPart a), map_smul]
      rfl
    | hgen i a ha =>
      rw [hh.leibniz, GE.linearPart_mul, map_add, map_smul, map_smul, ← ha, GE.linearPart_gen,
        Finsupp.linearCombination_single, one_smul]
  let Ψ : (GE.Index →₀ N) →ₗ[T] (GE.Index →₀ N) ⧸ S := Finsupp.lsum T ψ
  have hΨ : ∀ z y, Ψ (Finsupp.mapRange.linearMap (LinearMap.toSpanSingleton T N y) z) =
      Finsupp.linearCombination T ψ z y := fun z y => by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
    | single i c =>
      rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
        LinearMap.toSpanSingleton_apply, Finsupp.linearCombination_single, LinearMap.smul_apply,
        show Ψ (Finsupp.single i (c • y)) = ψ i (c • y) from Finsupp.lsum_single _ _ _ _, map_smul]
  have hkey : S.mkQ = Ψ.comp (GE.linearDWith N) := Finsupp.lhom_ext fun i y => by
    rw [LinearMap.comp_apply, linearDWith_single_eq, hΨ, ← hψ, ← hDh]
    show _ = φ (GE.linearPart (GE.gen i)) y
    rw [GE.linearPart_gen, hφ, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
      LinearMap.toSpanSingleton_apply, one_smul]
  refine (Submodule.Quotient.mk_eq_zero S).1 ((LinearMap.congr_fun hkey w).trans ?_)
  rw [LinearMap.comp_apply, ← (GE.linearDWith N w).sum_single, map_finsuppSum]
  refine Finset.sum_eq_zero fun j hj => ?_
  show Ψ (Finsupp.single j (GE.linearDWith N w j)) = 0
  rw [show Ψ (Finsupp.single j _) = ψ j _ from Finsupp.lsum_single _ _ _ _]
  rcases E.generators_cases G j with ⟨i, rfl⟩ | ⟨l, rfl⟩
  · rw [show ψ (E.baseIndex G i) = 0 from
      (congrArg h (E.gen_baseIndex G i)).trans (hh.map_image _), LinearMap.zero_apply]
  · by_cases hl : E.degree l + 1 = d
    · exact absurd (hw l hl) (Finsupp.mem_support_iff.1 hj)
    · rw [show ψ (E.cellIndex G l) = 0 from hh.eq_zero_of_ne (GE.degree (E.cellIndex G l))
        (by rw [E.degree_cellIndex]; omega) _ (GE.gen_mem _), LinearMap.zero_apply]

variable {E} {d : ℕ} (N : Type u) [AddCommGroup N] [Module E.total.zeroHomology N]
  [Module A.zeroHomology N]
  (hN : ∀ (c : A.zeroHomology) (y : N), c • y = mapZeroHomology E.incl c • y)
  (hnull : ∀ j : ℕ, 1 ≤ j → NullTests E.incl (E.generators G).classZero j)

include hN hnull

/-- **Cycles come from the base.** In positive degrees a cycle of the extension is, up to a
boundary, one of the base. -/
theorem exists_eq_mapDomain_add_linearDWith (hd : 1 ≤ d) (w : (E.generators G).Index →₀ N)
    (hw : ∀ i, (E.generators G).degree i ≠ d → w i = 0)
    (hdw : (E.generators G).linearDWith N w = 0) :
    ∃ (z : G.Index →₀ N) (η : (E.generators G).Index →₀ N),
      (∀ i, G.degree i ≠ d → z i = 0) ∧ G.linearDWith N z = 0 ∧
        (∀ i, (E.generators G).degree i ≠ d + 1 → η i = 0) ∧
          w = z.mapDomain (E.baseIndex G) + (E.generators G).linearDWith N η := by
  obtain ⟨η, hη, hcell⟩ := E.exists_sub_linearDWith_cell_eq_zero G (hnull d hd) N w fun l _ => by
    rw [hdw, Finsupp.zero_apply]
  have hdeg : ∀ i, (E.generators G).degree i ≠ d →
      (w - (E.generators G).linearDWith N η) i = 0 := fun i hi => by
    rw [Finsupp.sub_apply, hw i hi, linearDWith_apply_of_degree _ N hη hi, sub_zero]
  obtain ⟨z, hz⟩ := E.exists_eq_mapDomain G N (z := w - (E.generators G).linearDWith N η) fun l =>
    if hl : E.degree l = d then hcell l hl else hdeg _ (by rwa [E.degree_cellIndex])
  refine ⟨z, η, fun i hi => ?_, ?_, hη, by rw [hz, sub_add_cancel]⟩
  · rw [← Finsupp.mapDomain_apply (baseIndex_injective E G) z i, hz]
    exact hdeg _ (by rwa [degree_baseIndex])
  · refine Finsupp.mapDomain_injective (baseIndex_injective E G) ?_
    rw [← E.linearDWith_mapDomain G N hN, hz, map_sub, hdw, linearDWith_linearDWith, sub_zero,
      Finsupp.mapDomain_zero]

/-- **Boundaries come from the base.** A chain of the base of degree `d` that bounds in the
extension bounds in the base. -/
theorem exists_linearDWith_eq_of_mapDomain {z : G.Index →₀ N}
    {η : (E.generators G).Index →₀ N} (hη : ∀ i, (E.generators G).degree i ≠ d + 1 → η i = 0)
    (hηz : (E.generators G).linearDWith N η = z.mapDomain (E.baseIndex G)) :
    ∃ η₀ : G.Index →₀ N, (∀ i, G.degree i ≠ d + 1 → η₀ i = 0) ∧ G.linearDWith N η₀ = z := by
  obtain ⟨ξ, hξ, hcell⟩ := E.exists_sub_linearDWith_cell_eq_zero G (hnull (d + 1) d.succ_pos) N η
    fun l _ => by
      rw [hηz, Finsupp.mapDomain_of_notMem_range _ _
        fun ⟨i, hi⟩ => E.baseIndex_ne_cellIndex G i l hi]
  have hdeg : ∀ i, (E.generators G).degree i ≠ d + 1 →
      (η - (E.generators G).linearDWith N ξ) i = 0 := fun i hi => by
    rw [Finsupp.sub_apply, hη i hi, linearDWith_apply_of_degree _ N hξ hi, sub_zero]
  obtain ⟨η₀, hη₀⟩ := E.exists_eq_mapDomain G N (z := η - (E.generators G).linearDWith N ξ) fun l =>
    if hl : E.degree l = d + 1 then hcell l hl else hdeg _ (by rwa [E.degree_cellIndex])
  refine ⟨η₀, fun i hi => ?_, Finsupp.mapDomain_injective (baseIndex_injective E G) ?_⟩
  · rw [← Finsupp.mapDomain_apply (baseIndex_injective E G) η₀ i, hη₀]
    exact hdeg _ (by rwa [degree_baseIndex])
  · rw [← E.linearDWith_mapDomain G N hN, hη₀, map_sub, hηz, linearDWith_linearDWith, sub_zero]

end CellExtension

end DerivedGeometry

end
