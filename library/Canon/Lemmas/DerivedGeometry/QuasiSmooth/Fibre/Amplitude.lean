import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Amplitude.Perfect
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.SingularLocus.Fibre
import Mathlib.RingTheory.Noetherian.Basic

/-!
# The amplitude of a derived fibre

Let finitely many cells of degree one bound cycles of a semifree algebra `B` whose linear complex
is exact in positive degrees with coefficients in every module, as when `B` is smooth. The
extension has no new generators above degree one, so its linear complex is exact above degree one
with coefficients in every module, and a class of degree one is known by its coefficients on the
cells, so over a Noetherian `H₀` there are finitely many up to combinations.

* `DerivedGeometry.CellExtension.exists_linearDWith_eq_generators`,
  `DerivedGeometry.CellExtension.isExactAfterTensor_generators`: exactness above degree one;
* `DerivedGeometry.CellExtension.isFiniteDegreeOne_generators`: finiteness in degree one.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry.CellExtension

attribute [local instance] CellExtension.order FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {B : CommDGAlgCat.{u} k} (E : CellExtension B)
  (G : FreeGenerators B) (hdeg : ∀ j, E.degree j = 1)
  (hB : ∀ (N : Type u) [AddCommGroup N] [Module B.zeroHomology N] (d : ℕ), 1 ≤ d →
    ∀ x : G.Index →₀ N, (∀ i, G.degree i ≠ d → x i = 0) → G.linearDWith N x = 0 →
      ∃ η : G.Index →₀ N, (∀ i, G.degree i ≠ d + 1 → η i = 0) ∧ G.linearDWith N η = x)

include hdeg hB in
/-- With cells of degree one only, exactness in positive degrees gives exactness above degree one
with coefficients in every module. -/
theorem exists_linearDWith_eq_generators (N : Type u) [AddCommGroup N]
    [Module E.total.zeroHomology N] (d : ℕ) (hd : 2 ≤ d) (w : (E.generators G).Index →₀ N)
    (hw : ∀ l, (E.generators G).degree l ≠ d → w l = 0)
    (hdw : (E.generators G).linearDWith N w = 0) :
    ∃ η : (E.generators G).Index →₀ N, (∀ l, (E.generators G).degree l ≠ d + 1 → η l = 0) ∧
      (E.generators G).linearDWith N η = w := by
  let : Module B.zeroHomology N := Module.compHom N (mapZeroHomology E.incl).toRingHom
  have hcell : ∀ j, w (E.cellIndex G j) = 0 := fun j =>
    hw _ (by rw [E.degree_cellIndex, hdeg]; omega)
  have hinj : Function.Injective (E.baseIndex G) := fun _ _ h => (E.baseIndex_inj G).1 h
  have hw' : w = Finsupp.mapDomain (E.baseIndex G)
      (Finsupp.comapDomain (E.baseIndex G) w hinj.injOn) := by
    ext l
    rcases E.generators_cases G l with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [Finsupp.mapDomain_apply hinj]
      rfl
    · rw [hcell, Finsupp.mapDomain_of_notMem_range _ _ (by
        rintro ⟨i, h⟩; exact E.baseIndex_ne_cellIndex G i j h)]
  rw [hw'] at hdw ⊢
  rw [E.linearDWith_mapDomain G N (fun _ _ => rfl)] at hdw
  obtain ⟨η, hη, hdη⟩ := hB N d (by omega) _ (fun i hi => hw (E.baseIndex G i) hi)
    (Finsupp.mapDomain_injective hinj (hdw.trans Finsupp.mapDomain_zero.symm))
  refine ⟨Finsupp.mapDomain (E.baseIndex G) η, fun l hl => ?_,
    (E.linearDWith_mapDomain G N (fun _ _ => rfl) η).trans (congrArg _ hdη)⟩
  rcases E.generators_cases G l with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rw [Finsupp.mapDomain_apply hinj]
    exact hη i hl
  · exact Finsupp.mapDomain_of_notMem_range _ _ (by
      rintro ⟨i, h⟩; exact E.baseIndex_ne_cellIndex G i j h)

include hdeg hB in
/-- With cells of degree one only, exactness in positive degrees gives exactness above degree
one. -/
theorem isExactAfterTensor_generators : Amplitude.IsExactAfterTensor (E.generators G) :=
  Amplitude.isExactAfterTensor _ (E.exists_linearDWith_eq_generators G hdeg hB)

include hB in
/-- With finitely many cells and a Noetherian `H₀`, exactness of the base in degree one gives
finitely many classes of degree one. -/
theorem isFiniteDegreeOne_generators [Finite E.Index] [IsNoetherianRing E.total.zeroHomology] :
    Amplitude.IsFiniteDegreeOne (E.generators G) := by
  classical
  let G' := E.generators G
  let R := E.total.zeroHomology
  let : Module B.zeroHomology R := Module.compHom R (mapZeroHomology E.incl).toRingHom
  let cellPart : G'.LinearModule →ₗ[R] (E.Index → R) :=
    LinearMap.pi fun j => Finsupp.lapply (E.cellIndex G j)
  let Z : Submodule R G'.LinearModule := G'.linearPiece 1 ⊓ LinearMap.ker G'.linearD
  obtain ⟨m, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian (Z.map cellPart))
  choose z hz hzv using fun j : Fin m =>
    Submodule.mem_map.1 (hv.le (Submodule.subset_span (Set.mem_range_self j)))
  refine ⟨m, z, fun j => ⟨(hz j).1, LinearMap.mem_ker.1 (hz j).2⟩, fun w hw hdw => ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1
    (hv.ge (Submodule.mem_map_of_mem (f := cellPart) (show w ∈ Z from ⟨hw, hdw⟩)))
  have hmem : w - ∑ j, c j • z j ∈ Z :=
    sub_mem ⟨hw, hdw⟩ (sum_mem fun j _ => Z.smul_mem _ (hz j))
  have hzero : cellPart (w - ∑ j, c j • z j) = 0 := by
    simp only [map_sub, map_sum, map_smul, hzv, hc, sub_self]
  obtain ⟨η, hη, hdη⟩ := E.exists_primitive_of_cell_eq_zero G R (fun _ _ => rfl)
    (hB R 1 le_rfl) _ ((G'.mem_linearPiece).1 hmem.1)
    ((LinearMap.congr_fun G'.linearDWith_self _).trans hmem.2) (fun j => congrFun hzero j)
  refine ⟨c, η, (G'.mem_linearPiece).2 hη, ?_⟩
  rw [← LinearMap.congr_fun G'.linearDWith_self η, hdη, add_sub_cancel]

end DerivedGeometry.CellExtension
