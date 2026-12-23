/-
Lemmas only: the ranks of the groups of the discs that avoid the basepoint of a diagram.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.Degrees.DegreeRanks
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.ReadGroups
import Canon.Lemmas.FurtherNotions.KnotFloer.NonVanishing
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.Proofs.HatAtBasepoints
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.TopDegree

/-!
# Ranks of the groups without marks

On a diagram with two basepoints the discs that avoid the first one give a group in every Maslov
grading.  When the hat group over the integers is free, its rank is the dimension of the homology
modulo two.  So are the groups in the single gradings, and their ranks add up to its rank.

## Main results

* `ComparisonTheorems.HatHomology.finrank_differentialHomology`: the rank of the hat group.
* `ComparisonTheorems.HatHomology.nonempty_group_univ_linearEquiv`: the groups in the single gradings.
* `ComparisonTheorems.HatHomology.free_and_finrank_integralHomology`: free groups in the single gradings.
* `ComparisonTheorems.HatHomology.finrank_group_univ`: their ranks when the hat group is free.
-/

open scoped Manifold ContDiff ENNReal
open Set Finsupp Module HeegaardFloer FloerAnalysis FarFloer FarFloer.Signs
open FarFloer.Based (hatSigned)
open FarFloer.Sutured (hatSigned_single restrictMap restrictMap_single)
open FurtherNotions FurtherNotions.KnotFloer FurtherNotions.LinkKnotFloer
open FurtherNotions.SignedKnotFloer (IsComplex)

noncomputable section

namespace ComparisonTheorems.HatHomology

/-- The homology of an endomorphism is that of all its cycles. -/
theorem nonempty_cyclesModBoundaries_equiv_univ {α k : Type*} [CommRing k]
    (d : (α →₀ k) →ₗ[k] (α →₀ k)) :
    Nonempty (CyclesModBoundaries d ≃ₗ[k] supportedHomology d univ univ) := by
  have h : LinearMap.ker d = LinearMap.ker d ⊓ supported k k univ := by
    rw [supported_univ, inf_top_eq]
  have h' : (supported k k univ).map d = LinearMap.range d := by
    rw [supported_univ, Submodule.map_top]
  refine ⟨Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ h) (Submodule.ext fun v => ?_)⟩
  rw [Submodule.mem_map_equiv, Submodule.mem_comap, h']
  rfl

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}
  (hd : 0 < D.genus + 1 - 1) (hD : D.IsAdmissible) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
  (hp' : p ≠ ⊤) (or : D.Orientations) {J : D.StructurePath} (hJ : (hatData D hd).IsPath J)
  (hr : (hatDiagram D hd).IsHatRegular p J)

include hD hp hp' hJ hr

/-- The hat group over the integers is the homology of the signed counts. -/
theorem nonempty_integralHomology_linearEquiv :
    Nonempty (D.integralHomology or J .hat univ ≃ₗ[ℤ]
      supportedHomology (countMap ℤ (hatCount hd or J)) univ univ) := by
  obtain ⟨e⟩ := nonempty_integralHomology_hat_equiv hd or (J := J)
    (SuturedPaths.finite_hatOrbit (hatData D hd) hp hp' (isAdmissible_hatDiagram D hd hD) hJ hr)
    (Equiv.Set.univ D.Generator)
  obtain ⟨f⟩ := nonempty_cyclesModBoundaries_equiv_univ (countMap ℤ (hatCount hd or J))
  exact ⟨e.toIntLinearEquiv.trans f⟩

/-- The signed counts make a complex. -/
theorem countMap_hatCount_comp_self [Fintype D.Generator] :
    countMap ℤ (hatCount hd or J) ∘ₗ countMap ℤ (hatCount hd or J) = 0 :=
  LinearMap.ext (countMap_countMap_int (sum_hatCount_mul_hatCount hd hD hp hp' or hJ hr))

/-- Modulo two they are the entries of the hat differential. -/
theorem hatAt_single_one_apply (x y : D.Generator) : hatAt D J D.basepoint (single x 1) y =
    (countMap ℤ (hatCount hd or J) (single x 1) y : ℤ) := by
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  rw [hatAt, hatDifferential_eq_countMap hd hD hp hp' or hJ hr,
    linearCombination_finsum_single_apply, linearCombination_finsum_single_apply, Int.cast_id]

/-- **The rank of the hat group**, when it is free, is the dimension modulo two. -/
theorem finrank_differentialHomology (hf : Module.Free ℤ (D.integralHomology or J .hat univ)) :
    finrank (ZMod 2) (differentialHomology (hatAt D J D.basepoint)) =
      finrank ℤ (D.integralHomology or J .hat univ) := by
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have := Fintype.ofFinite D.Generator
  obtain ⟨e⟩ := nonempty_integralHomology_linearEquiv hd hD hp hp' or hJ hr
  obtain ⟨e'⟩ := nonempty_cyclesModBoundaries_equiv_univ (hatAt D J D.basepoint)
  have key := finrank_supportedHomology_eq (ι := ℤ) (e := 0) (T := fun _ => univ)
    (d := countMap ℤ (hatCount hd or J)) (δ := hatAt D J D.basepoint)
    ⟨fun _ _ _ v _ => by rw [supported_univ]; trivial, fun _ v _ =>
      LinearMap.congr_fun (countMap_hatCount_comp_self hd hD hp hp' or hJ hr) v⟩
    (fun x y => hatAt_single_one_apply hd hD hp hp' or hJ hr x y)
    (fun _ => Module.Free.of_equiv e) 0
  exact e'.finrank_eq.trans (key.trans e.finrank_eq.symm)

/-- The signed counts are the entries of the signed hat differential. -/
theorem countMap_hatCount_single_apply (x y : D.Generator) :
    countMap ℤ (hatCount hd or J) (single x 1) y = hatSigned (A := toBasedData
      (AnalyticBridge.data D hd)) or J (single ⟨x, mem_univ _⟩ 1) ⟨y, mem_univ _⟩ := by
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  rw [linearCombination_finsum_single_apply, Int.cast_id,
    hatCount_eq_signedCount hd hD hp hp' or hJ hr]
  exact Eq.trans (congrArg _ (funext fun φ => propext ((isCounted_iff_avoids hd φ).symm.trans
    ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 0⟩⟩))) (hatSigned_single
      (A := toBasedData (AnalyticBridge.data D hd)) (o := or) (J := J) ⟨x, mem_univ _⟩
      ⟨y, mem_univ _⟩).symm

/-- **The groups without marks** of a graded part with all generators are those of the signed counts
of the discs off the basepoint. -/
theorem nonempty_group_univ_linearEquiv {z : Finset D.Surface}
    (N : GradedPart (toBasedDiagram (AnalyticBridge.pointed D hd)) z) (hN : N.gens = univ) (e : ℤ) :
    Nonempty (N.group (A := toBasedData (AnalyticBridge.data D hd)) or J univ e ≃ₗ[ℤ]
      supportedHomology (countMap ℤ (hatCount hd or J)) {x | N.maslov x = e}
        {x | N.maslov x = e + 1}) := by
  let v : ↥(N.levels univ) → D.Generator := fun x => x.1.1
  have hv : Function.Injective v := fun x y h => Subtype.ext (Subtype.ext h)
  have hv' : ∀ x, ∃ y, v y = x := fun x => ⟨⟨⟨x, mem_univ _⟩, hN.ge (mem_univ _), mem_univ _⟩, rfl⟩
  have himage : ∀ k, v '' {x | N.maslov x.1.1 = k} = {x | N.maslov x = k} := fun k => by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · obtain ⟨y, rfl⟩ := hv' x
      exact fun hx => ⟨y, hx, rfl⟩
  have hcomm : countMap ℤ (hatCount hd or J) ∘ₗ lmapDomain ℤ ℤ v = lmapDomain ℤ ℤ v ∘ₗ
      restrictMap (N.levels univ) (N.levels univ)
        (hatSigned (A := toBasedData (AnalyticBridge.data D hd)) or J) := by
    refine lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
    obtain ⟨y, rfl⟩ := hv' y
    change countMap ℤ (hatCount hd or J) (mapDomain v (single x 1)) (v y) =
      mapDomain v (restrictMap _ _ _ (single x 1)) (v y)
    rw [mapDomain_single, mapDomain_apply hv, restrictMap_single]
    exact countMap_hatCount_single_apply hd hD hp hp' or hJ hr _ _
  have key := Grid.nonempty_cyclesModBoundaries_map_equiv
    (restrictMap (N.levels univ) (N.levels univ)
      (hatSigned (A := toBasedData (AnalyticBridge.data D hd)) or J))
    (countMap ℤ (hatCount hd or J)) (lmapDomain ℤ ℤ v) (mapDomain_injective hv)
    (LinearMap.congr_fun hcomm) (supported ℤ ℤ {x | N.maslov x.1.1 = e})
    (supported ℤ ℤ {x | N.maslov x.1.1 = e + 1})
  rwa [lmapDomain_supported, lmapDomain_supported, himage, himage] at key

/-- **The hat group is free** if the groups without marks are, and its rank is the sum of theirs. -/
theorem free_and_finrank_integralHomology {z : Finset D.Surface}
    (hz : ∀ p ∈ z, p ∉ (⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j))
    (N : GradedPart (toBasedDiagram (AnalyticBridge.pointed D hd)) z) (hN : N.gens = univ)
    (hf : ∀ e, Module.Free ℤ
      (N.group (A := toBasedData (AnalyticBridge.data D hd)) or J univ e)) :
    Module.Free ℤ (D.integralHomology or J .hat univ) ∧
      finrank ℤ (D.integralHomology or J .hat univ) = ∑ᶠ e, finrank ℤ
        (N.group (A := toBasedData (AnalyticBridge.data D hd)) or J univ e) := by
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have hM : ∀ x, countMap ℤ (hatCount hd or J) (single x 1) ∈
      supported ℤ ℤ {y | N.maslov y = N.maslov x - 1} := fun x => by
    refine (mem_supported _ _).2 fun y hy => ?_
    rw [Finset.mem_coe, Finsupp.mem_support_iff,
      countMap_hatCount_single_apply hd hD hp hp' or hJ hr] at hy
    exact ((N.isFilteredMap_hatSigned hz (A := toBasedData (AnalyticBridge.data D hd)) or hJ _ _
      hy).2 (hN.ge (mem_univ _))).1
  let f := fun m => (nonempty_group_univ_linearEquiv hd hD hp hp' or hJ hr N hN m).some
  have (m : ℤ) := Module.Free.of_equiv (f m)
  obtain ⟨e⟩ := nonempty_supportedHomology_univ_equiv_pi hM
  have := Module.Free.of_equiv e.symm
  obtain ⟨e'⟩ := nonempty_integralHomology_linearEquiv hd hD hp hp' or hJ hr
  refine ⟨.of_equiv e'.symm, ?_⟩
  rw [e'.finrank_eq, ← (free_and_finsum_finrank hM).2]
  exact finsum_congr fun m => (f m).finrank_eq.symm

variable {z : D.Surface} {M A : D.Generator → ℤ}
  (hz : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
  (h : IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk (range ∘ D.lower)
    (range ∘ D.upper) D.basepoint z M A)

/-- **The ranks of the groups without marks.** -/
theorem finrank_group_univ (hf : Module.Free ℤ (D.integralHomology or J .hat univ)) :
    (∀ e, Module.Free ℤ ((gradedPart hd hz h).group (A := toBasedData (AnalyticBridge.data D hd)) or
        J univ e) ∧
      finrank ℤ ((gradedPart hd hz h).group (A := toBasedData (AnalyticBridge.data D hd)) or J univ
        e) = finrank (ZMod 2) (supportedHomology (hatAt D J D.basepoint) {x | M x = e}
          {x | M x = e + 1})) ∧
      ∑ᶠ e, finrank ℤ ((gradedPart hd hz h).group (A := toBasedData (AnalyticBridge.data D hd)) or J
        univ e) = finrank ℤ (D.integralHomology or J .hat univ) := by
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have := Fintype.ofFinite D.Generator
  obtain ⟨e⟩ := nonempty_integralHomology_linearEquiv hd hD hp hp' or hJ hr
  have := Module.Free.of_equiv e
  let f : ∀ m, _ ≃ₗ[ℤ] supportedHomology (countMap ℤ (hatCount hd or J)) {x | M x = m}
      {x | M x = m + 1} := fun m =>
    (nonempty_group_univ_linearEquiv hd hD hp hp' or hJ hr (gradedPart hd hz h) rfl m).some
  have hM : ∀ x, countMap ℤ (hatCount hd or J) (single x 1) ∈
      supported ℤ ℤ {y | M y = M x - 1} := fun x => (mem_supported _ _).2 fun y hy => by
    rw [Finset.mem_coe, Finsupp.mem_support_iff, linearCombination_finsum_single_apply,
      Int.cast_id] at hy
    exact eq_sub_of_add_eq (grading_of_hatCount_ne_zero hd or hJ hz h hy).1.symm
  obtain ⟨hfree, hsum⟩ := free_and_finsum_finrank hM
  refine ⟨fun m => ⟨Module.Free.of_equiv (f m).symm, ?_⟩, ?_⟩
  · rw [(f m).finrank_eq]
    refine (finrank_supportedHomology_eq (ι := ℤ) (e := 1) (T := fun m => {x | M x = m})
      (d := countMap ℤ (hatCount hd or J)) (δ := hatAt D J D.basepoint) ⟨fun k k' hk v hv => ?_,
        fun _ v _ => LinearMap.congr_fun (countMap_hatCount_comp_self hd hD hp hp' or hJ hr) v⟩
      (fun x y => hatAt_single_one_apply hd hD hp hp' or hJ hr x y) hfree m).symm
    have := SignedKnotFloer.apply_mem_supported_of_homogeneous (N := M) (N' := M) (c := -1) hM hv
    rwa [hk, add_neg_cancel_right] at this
  · rw [e.finrank_eq, ← hsum]
    exact finsum_congr fun m => (f m).finrank_eq

/-- Their ranks are not zero in the degrees of the homology modulo two. -/
theorem finrank_group_univ_ne_zero_iff (hf : Module.Free ℤ (D.integralHomology or J .hat univ))
    (e : ℤ) : finrank ℤ ((gradedPart hd hz h).group (A := toBasedData (AnalyticBridge.data D hd)) or
      J univ e) ≠ 0 ↔ e ∈ classDegrees (hatAt D J D.basepoint) M := by
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  rw [((finrank_group_univ hd hD hp hp' or hJ hr hz h hf).1 e).2, ← pos_iff_ne_zero,
    finrank_pos_iff, mem_classDegrees_iff]
  intro x y hy
  rw [Finsupp.mem_support_iff, hatAt_single_one_apply hd hD hp hp' or hJ hr,
    linearCombination_finsum_single_apply, Int.cast_id] at hy
  exact eq_sub_of_add_eq (grading_of_hatCount_ne_zero hd or hJ hz h
    fun h₀ => hy (by rw [h₀, Int.cast_zero])).1.symm

end ComparisonTheorems.HatHomology

end
