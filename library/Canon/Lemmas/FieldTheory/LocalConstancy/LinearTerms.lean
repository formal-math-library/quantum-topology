/-
The complex of linear functionals with compact support as a cosheaf on boxes.
-/
import Canon.Lemmas.FieldTheory.BV.Descent
import Canon.Lemmas.FieldTheory.BV.DiffOp.Field
import Canon.Lemmas.FieldTheory.BV.Koszul
import Canon.Lemmas.FieldTheory.LocalConstancy.BoxCosheaf
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.BigOperators

/-!
# Linear functionals as a cosheaf of complexes

For a square-zero operator of degree one on the fields, the functionals of polynomial degree one
with compact support form a complex for every open set of Euclidean space, and these complexes
are a compactly supported cosheaf in the sense of `BoxCosheaf.IsCompactCosheaf`.

## Main results

* `BVTheory.opDerivation_opDerivation_one`: the differential squares to zero.
* `BVTheory.isCompactCosheaf_linearPart`: the cosheaf.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k : ℕ} {p : ℤ}

open scoped Classical in
/-- The derivation of functionals induced by an operator, with the value zero on arrays that are
not smooth, as a linear map. -/
def opDerivationSmooth (A : FieldOp E) : Functional E k →ₗ[ℝ] Functional E k where
  toFun F := fun w => if IsSmoothKernel w then opDerivation A F w else 0
  map_add' F G := funext fun w => by
    by_cases hw : IsSmoothKernel w <;> simp [opDerivation, hw, Finset.sum_add_distrib]
  map_smul' c F := funext fun w => by
    by_cases hw : IsSmoothKernel w <;> simp [opDerivation, hw, Finset.mul_sum]

open scoped Classical in
/-- The value of the derivation on a smooth array. -/
theorem opDerivationSmooth_apply (A : FieldOp E) (F : Functional E k) {w : Kernel E k}
    (hw : IsSmoothKernel w) : opDerivationSmooth A F w = opDerivation A F w :=
  if_pos hw

/-- A map to fields with the sign of the degree in each component. -/
def signField (E : FieldBundle n M) (u : M → Fin E.size → ℝ) : M → Fin E.size → ℝ :=
  fun x a => (-1 : ℝ) ^ E.degree a * u x a

/-- An operator of degree one anticommutes with the sign of the degree. -/
theorem IsFieldOperator.apply_signField {A : FieldOp E} (hA : IsFieldOperator 1 A)
    {u : M → Fin E.size → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) :
    A (signField E u) = -signField E (A u) := by
  obtain ⟨r, hr⟩ := hA.isDiffOp
  funext x a
  set ε : ℝ := (-1) ^ (E.degree a - 1)
  have hsu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (signField E u) :=
    contMDiff_pi_space.2 fun c => contMDiff_const.mul (contMDiff_pi_space.1 hu c)
  have hεu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ ((-ε) • u) :=
    (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := -ε)).smul hu
  have hsum : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (signField E u + (-ε) • u) := hsu.add hεu
  have h0 := hA.apply_eq_zero _ hsum a x fun y c hc => by
    simp [signField, ε, show E.degree a - 1 = E.degree c by omega]
  rw [hr.map_add _ _ hsu hεu, hr.map_smul _ _ hu] at h0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
  have he : ε = -(-1 : ℝ) ^ E.degree a := by
    simp only [ε]
    rw [zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]
    ring
  simp only [Pi.neg_apply, signField]
  rw [he] at h0
  linarith

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- The derivation of a square-zero operator of degree one squares to zero on linear functionals
with compact support. -/
theorem opDerivation_opDerivation_one {A : FieldOp E} (hA : IsFieldOperator 1 A)
    (hA2 : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → A (A u) = 0)
    {F : Functional E 1} (hF : IsDistribution F) :
    opDerivationSmooth A (opDerivationSmooth A F) = 0 := by
  funext w
  by_cases hw : IsSmoothKernel w
  · have h1 := hA.isSmoothKernel_applyAt 1 (0 : Fin 1) hw.parity
    rw [opDerivationSmooth_apply _ _ hw]
    simp only [opDerivation, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero]
    rw [opDerivationSmooth_apply _ _ h1]
    simp only [opDerivation, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero]
    let v : M → Fin E.size → ℝ := fun y c => parity w (fun _ => y) fun _ => c
    have hv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ v :=
      contMDiff_pi_space.2 fun c => (contMDiff_pi_space.1 hw.parity _).comp
        (contMDiff_pow_iff.2 fun _ => contMDiff_id)
    have hslot : ∀ (s : Kernel E 1) x α,
        slotField (0 : Fin 1) x α s = fun y c => s (fun _ => y) fun _ => c := fun s x α => by
      funext y c
      simp only [slotField]
      congr 1
      · funext j; rw [Fin.fin_one_eq_zero j, Function.update_self]
      · funext j; rw [Fin.fin_one_eq_zero j, Function.update_self]
    have e : applyAt 1 A (0 : Fin 1) (parity (applyAt 1 A (0 : Fin 1) (parity w))) = 0 := by
      funext x α
      rw [applyAt_eq]
      have hsl : slotField (0 : Fin 1) x α (parity (applyAt 1 A (0 : Fin 1) (parity w))) =
          signField E (A v) := by
        rw [hslot]
        funext y c
        simp only [parity, applyAt_eq, signField, hslot]
        simp [FieldBundle.wordDegree, v, parity]
      rw [hsl, hA.apply_signField (by
        obtain ⟨r, hr⟩ := hA.isDiffOp
        exact hr.contMDiff_apply v hv), hA2 v hv]
      simp [signField]
    rw [e, hF.map_zero]
    rfl
  · exact if_neg hw

/-- The derivation of an operator of degree one takes the coefficients of linear observables of
degree `p` to those of degree `p + 1`. -/
theorem opDerivationSmooth_mem {A : FieldOp E} (hA : IsFieldOperator 1 A) {U : Set M}
    {F : Functional E 1} (hF : F ∈ observableTerms E 1 U p) {q : ℤ} (hq : p + 1 = q) :
    opDerivationSmooth A F ∈ observableTerms E 1 U q := by
  obtain ⟨hd, hU, -, hdeg⟩ := hF
  obtain ⟨h, hs⟩ := hA.opDerivation_spec hd hU.isCompact_distSupport
  obtain ⟨C, hCU, hC, hFC⟩ := hU
  refine ⟨h, ⟨C, hCU, hC, hs.trans hFC⟩, fun π t _ => ?_, fun t ht h0 => ?_⟩
  · rw [Subsingleton.elim π 1, reindex_one]
  · rw [opDerivationSmooth_apply A F ht.1]
    exact hA.isOfDegree_opDerivation hdeg t ht (fun x α hα => h0 x α (hq ▸ hα))

/-- A linear functional with compact support in a union of two opens is a sum of functionals with
compact supports in them. -/
theorem observableTerms_one_union {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) :
    observableTerms E 1 (U ∪ V) p = observableTerms E 1 U p ⊔ observableTerms E 1 V p := by
  refine le_antisymm (fun F hF => ?_) (sup_le (observableTerms_mono subset_union_left)
    (observableTerms_mono subset_union_right))
  obtain ⟨C, hCUV, hC, hFC⟩ := hF.2.1
  have hU' : IsOpen {x : Fin 1 → M | x 0 ∈ U} := hU.preimage (continuous_apply 0)
  obtain ⟨χ, hχ, hχc, hχU, h1⟩ := exists_pow_cutoff (n := n)
    (K := (univ.pi fun _ : Fin 1 => C) \ {x | x 0 ∈ V})
    ((isCompact_univ_pi fun _ => hC).diff (hV.preimage (continuous_apply 0))) hU'
    fun x hx => (hCUV (hx.1 0 trivial)).resolve_right hx.2
  obtain ⟨hd, hs⟩ := hF.1.mulFunctional_spec hF.2.1.isCompact_distSupport hχ
  have hsymm : IsSymmetric (mulFunctional χ F) := hF.2.2.1.mulFunctional hχ
    fun π x => by rw [Subsingleton.elim π 1]; rfl
  have h₁ : mulFunctional χ F ∈ observableTerms E 1 U p := by
    refine ⟨hd, ⟨(fun x : Fin 1 → M => x 0) '' tsupport χ, image_subset_iff.2 hχU,
      hχc.image (continuous_apply 0), fun x hx i _ => ?_⟩, hsymm, hF.2.2.2.mulFunctional hχ⟩
    rw [Fin.fin_one_eq_zero i]
    exact ⟨x, (hs hx).2, rfl⟩
  have h₂' : F - mulFunctional χ F ∈ observableTerms E 1 univ p :=
    sub_mem (observableTerms_mono (subset_univ _) hF)
      (observableTerms_mono (subset_univ _) h₁)
  have hsub : distSupport (F - mulFunctional χ F) ⊆
      (univ.pi fun _ : Fin 1 => C) \ interior {x | χ x = 1} := by
    refine fun x hx => ⟨?_, fun hxi => ?_⟩
    · by_contra hxC
      refine notMem_distSupport (isCompact_univ_pi fun _ => hC).isClosed.isOpen_compl hxC
        (fun t ht hts => ?_) hx
      have hts' : tsupport (χ • t) ⊆ tsupport t := tsupport_smul_subset_right χ t
      rw [Pi.sub_apply, mulFunctional_apply ht.1,
        hF.1.apply_of_disjoint t (ht.isAdmissible F)
          (disjoint_left.2 fun y hy hyF => hts hy (hFC hyF)),
        hF.1.apply_of_disjoint _
          ((isAdmissible_iff hF.2.1.isCompact_distSupport).2 (ht.1.mul_fun hχ))
          (disjoint_left.2 fun y hy hyF => hts (hts' hy) (hFC hyF)), sub_zero]
    · refine notMem_distSupport isOpen_interior hxi (fun t ht hts => ?_) hx
      rw [Pi.sub_apply, mulFunctional_apply ht.1,
        mul_fun_eq_self (fun y hy => interior_subset (s := {x | χ x = 1}) hy) hts, sub_self]
  have h₂ : F - mulFunctional χ F ∈ observableTerms E 1 V p := by
    refine ⟨h₂'.1, ⟨(fun x : Fin 1 → M => x 0) ''
      ((univ.pi fun _ : Fin 1 => C) \ interior {x | χ x = 1}), ?_,
      ((isCompact_univ_pi fun _ => hC).diff isOpen_interior).image (continuous_apply 0),
      fun x hx i _ => by rw [Fin.fin_one_eq_zero i]; exact ⟨x, hsub hx, rfl⟩⟩, h₂'.2.2⟩
    rintro _ ⟨x, hx, rfl⟩
    by_contra hxV
    exact hx.2 (mem_interior_iff_mem_nhds.2 (h1 x ⟨hx.1, hxV⟩))
  exact Submodule.mem_sup.2 ⟨_, h₁, _, h₂, by abel⟩

/-- Compact support in two opens is compact support in their intersection. -/
theorem observableTerms_one_inter {U V : Set M} :
    observableTerms E 1 (U ∩ V) p = observableTerms E 1 U p ⊓ observableTerms E 1 V p := by
  refine le_antisymm (le_inf (observableTerms_mono inter_subset_left)
    (observableTerms_mono inter_subset_right)) fun F hF => ?_
  obtain ⟨hFU, hFV⟩ := hF
  obtain ⟨C, hCU, hC, hFC⟩ := hFU.2.1
  obtain ⟨D, hDV, hD, hFD⟩ := hFV.2.1
  exact ⟨hFU.1, ⟨C ∩ D, inter_subset_inter hCU hDV, hC.inter_right hD.isClosed,
    fun x hx i hi => ⟨hFC hx i hi, hFD hx i hi⟩⟩, hFU.2.2⟩

section Euclidean

variable {E : FieldBundle n (EuclideanSpace ℝ (Fin n))}

/-- The set of the points with coordinates in `W`. -/
def coordPreimage (W : Set (Fin n → ℝ)) : Set (EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' W

variable (E) in
/-- The families, one member for each cohomological degree, of linear functionals with compact
support over the points with coordinates in `W`. -/
def linearPart (W : Set (Fin n → ℝ)) : Submodule ℝ (ℤ → Functional E 1) where
  carrier := {a | ∀ q, a q ∈ observableTerms E 1 (coordPreimage W) q}
  add_mem' ha hb q := add_mem (ha q) (hb q)
  zero_mem' _ := zero_mem _
  smul_mem' c _ ha q := Submodule.smul_mem _ c (ha q)

/-- Membership of a family of linear functionals. -/
theorem mem_linearPart {W : Set (Fin n → ℝ)} {a : ℤ → Functional E 1} :
    a ∈ linearPart E W ↔ ∀ q, a q ∈ observableTerms E 1 (coordPreimage W) q := Iff.rfl

/-- The differential of families of linear functionals on the whole space. -/
def linearDifferential {A : FieldOp E} (hA : IsFieldOperator 1 A) :
    linearPart E (univ : Set (Fin n → ℝ)) →ₗ[ℝ] linearPart E (univ : Set (Fin n → ℝ)) where
  toFun a := ⟨fun q => opDerivationSmooth A (a.1 (q - 1)),
    fun q => opDerivationSmooth_mem hA (a.2 (q - 1)) (sub_add_cancel q 1)⟩
  map_add' _ _ := Subtype.ext <| funext fun _ => map_add _ _ _
  map_smul' c a := Subtype.ext <| funext fun q => map_smul (opDerivationSmooth A) c (a.1 (q - 1))

/-- Functionals of a degree which the negatives of the degrees of the fields do not take vanish. -/
theorem eq_zero_of_forall_degree_ne {F : Functional E 1} {U : Set (EuclideanSpace ℝ (Fin n))}
    {q : ℤ} (hF : F ∈ observableTerms E 1 U q) (hq : ∀ a, E.degree a + q ≠ 0) : F = 0 := by
  funext s
  by_cases hs : IsSmoothKernel s
  · refine hF.2.2.2.apply_eq_zero hF.1 hF.2.1.isCompact_distSupport hs fun x α hα => ?_
    exact absurd (by simpa [FieldBundle.wordDegree] using hα) (hq (α 0))
  · exact hF.1.apply_of_not_isAdmissible s fun h => hs h.1

/-- **Linear functionals with compact support form a compactly supported cosheaf** of complexes
on the open subsets of the coordinate space. -/
theorem isCompactCosheaf_linearPart {A : FieldOp E} (hA : IsFieldOperator 1 A)
    (hA2 : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → A (A u) = 0) :
    BoxCosheaf.IsCompactCosheaf (linearDifferential hA)
      fun W => (linearPart E W).comap (linearPart E (univ : Set (Fin n → ℝ))).subtype := by
  have hopen : ∀ {W : Set (Fin n → ℝ)}, IsOpen W → IsOpen (coordPreimage W) :=
    fun h => h.preimage (EuclideanSpace.equiv (Fin n) ℝ).continuous
  refine ⟨fun a => Subtype.ext <| funext fun q => ?_, fun U _ a ha q => ?_, fun U V _ _ => ?_,
    fun U V hU hV => ?_, fun U hU a ha => ?_⟩
  · exact opDerivation_opDerivation_one hA hA2 (a.2 (q - 1 - 1)).1
  · exact opDerivationSmooth_mem hA (ha (q - 1)) (sub_add_cancel q 1)
  · ext a
    simp only [Submodule.mem_comap, Submodule.mem_inf, mem_linearPart, Submodule.coe_subtype,
      show coordPreimage (U ∩ V) = coordPreimage U ∩ coordPreimage V from rfl,
      observableTerms_one_inter, forall_and]
  · refine le_antisymm (fun a ha => ?_) (sup_le
      (fun a ha q => observableTerms_mono (preimage_mono subset_union_left) (ha q))
      (fun a ha q => observableTerms_mono (preimage_mono subset_union_right) (ha q)))
    have h : ∀ q, a.1 q ∈ observableTerms E 1 (coordPreimage U) q ⊔
        observableTerms E 1 (coordPreimage V) q := fun q => by
      rw [← observableTerms_one_union (hopen hU) (hopen hV)]
      exact ha q
    choose f hf g hg hfg using fun q => Submodule.mem_sup.1 (h q)
    exact Submodule.mem_sup.2 ⟨⟨f, fun q => observableTerms_mono (subset_univ _) (hf q)⟩, hf,
      ⟨g, fun q => observableTerms_mono (subset_univ _) (hg q)⟩, hg, Subtype.ext (funext hfg)⟩
  · choose C hCU hC hs using fun q => (ha q).2.1
    let D : Finset ℤ := Finset.univ.image fun b => -E.degree b
    refine ⟨(EuclideanSpace.equiv (Fin n) ℝ) '' ⋃ q ∈ D, C q, ?_, ?_, fun V hV hCV q => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨q, -, hxq⟩ := mem_iUnion₂.1 hx
      exact hCU q hxq
    · exact (D.isCompact_biUnion fun q _ => hC q).image (EuclideanSpace.equiv (Fin n) ℝ).continuous
    · by_cases hq : q ∈ D
      · exact ⟨(ha q).1, ⟨C q, fun x hx => hCV ⟨x, mem_biUnion hq hx, rfl⟩, hC q, hs q⟩, (ha q).2.2⟩
      · rw [show (Submodule.subtype _ a : ℤ → Functional E 1) q = 0 from
          eq_zero_of_forall_degree_ne (ha q) fun b hb =>
            hq (Finset.mem_image.2 ⟨b, Finset.mem_univ b, by omega⟩)]
        exact zero_mem _

end Euclidean

end BVTheory
