/-
The functions on the group of the entries of weight representations.
-/
import Canon.FockRosly.Bracket
import Canon.Lemmas.DefectTQFT.FockRosly.CoefficientIndependence
import Canon.Lemmas.DefectTQFT.FockRosly.EntryCoend
import Canon.Lemmas.DefectTQFT.FockRosly.FunctionFamilies
import Canon.Lemmas.DefectTQFT.FockRosly.Lifts

/-!
# The functions of entries

An entry `φ ⊗ v` of a weight representation gives the matrix coefficient `g ↦ φ₀ (R g (π v))` of
its classical limit. This is a map of the coend of entries to the functions on the group with
kernel the multiples of `ħ`, multiplicative for the tensor product, and the products of these
functions over a finite set of factors form a basis of the regular functions on the power of the
group.

## Main definitions

* `DefectTQFT.FockRosly.IsEntryFun`: the map sends every entry to its matrix coefficient.

## Main results

* `DefectTQFT.FockRosly.exists_isEntryFun`
* `DefectTQFT.FockRosly.IsEntryFun.eq_zero_iff`
* `DefectTQFT.FockRosly.IsEntryFun.linearIndependent_prodFun_basis`, `span_prodFun_basis`
-/

open PowerSeries TensorProduct CategoryTheory MonoidalCategory LinearAlgebraicGroup QuantumGroup
  QuantumGroup.HadicWeightRep Lie.SplitReductive

noncomputable section

namespace DefectTQFT.FockRosly

section Reduction

variable {k : Type} [Field k] {M : Type} [AddCommGroup M] [Module k⟦X⟧ M]
  {V : Type*} [AddCommGroup V] [Module k V]

/-- **The forms of a free finite module reduce to the forms of a reduction of it.** -/
theorem IsReduction.exists_dual [Module.Free k⟦X⟧ M] [Module.Finite k⟦X⟧ M]
    {π : M →ₛₗ[(constantCoeff : k⟦X⟧ →+* k)] V} (h : IsReduction π) :
    ∃ D : Module.Dual k⟦X⟧ M →ₛₗ[(constantCoeff : k⟦X⟧ →+* k)] Module.Dual k V,
      IsReduction D ∧ ∀ φ w, D φ (π w) = constantCoeff (φ w) := by
  choose D hD using fun φ : Module.Dual k⟦X⟧ M => h.exists_comp
    ({ toFun := fun w => constantCoeff (φ w)
       map_add' := fun a b => by simp
       map_smul' := fun c a => by simp } : M →ₛₗ[(constantCoeff : k⟦X⟧ →+* k)] k)
  let b := Module.Free.chooseBasis k⟦X⟧ M
  refine ⟨{ toFun := D
            map_add' := fun φ ψ => h.hom_ext fun w => by simp [hD]
            map_smul' := fun c φ => h.hom_ext fun w => by simp [hD] },
    ⟨fun φ₀ => ⟨b.constr k⟦X⟧ fun i => C (φ₀ (π (b i))), h.hom_ext fun w => ?_⟩, fun φ hφ => ?_⟩,
    hD⟩
  · simp only [LinearMap.coe_mk, AddHom.coe_mk, hD]
    conv_rhs => rw [← b.sum_repr w]
    conv_lhs => rw [← b.sum_repr w]
    simp only [map_sum, map_smul, map_smulₛₗ, smul_eq_mul, Module.Basis.constr_basis, map_mul,
      constantCoeff_C]
  · choose t ht using fun i => X_dvd_iff.2
      ((hD φ (b i)).symm.trans (LinearMap.congr_fun hφ (π (b i))))
    exact ⟨b.constr k⟦X⟧ t, b.ext fun i => by
      rw [LinearMap.smul_apply, b.constr_basis, smul_eq_mul]
      exact ht i⟩

end Reduction

variable {n : Type} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)}

/-- The matrix coefficients of a representation. -/
def coeffFun {V : Type*} [AddCommGroup V] [Module ℂ V] (R : Representation ℂ G V) :
    Module.Dual ℂ V ⊗[ℂ] V →ₗ[ℂ] (G → ℂ) :=
  LinearMap.pi fun g => (endPairing V).flip (R g)

/-- The matrix coefficient of a pure tensor. -/
theorem coeffFun_tmul {V : Type*} [AddCommGroup V] [Module ℂ V] (R : Representation ℂ G V)
    (φ : Module.Dual ℂ V) (v : V) (g : G) : coeffFun R (φ ⊗ₜ v) g = φ (R g v) :=
  rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → Module.Dual ℂ (lieSubalgebra G T)}
  {Λ : AddSubgroup (Module.Dual ℂ (lieSubalgebra G T))}

section Entry

variable {B : LinearMap.BilinForm ℂ (Module.Dual ℂ (lieSubalgebra G T))} [IsCartanForm B α]
  [Fact (∀ i, α i ∈ Λ)]

/-- The map sends the entry `φ ⊗ v` of every weight representation to the matrix coefficient of
`φ₀` and `π v` of each of its classical limits. -/
def IsEntryFun (e f : ι → lieAlgebra G)
    (θ : EntryCoend Λ B α →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] (G → ℂ)) : Prop :=
  ∀ (W : HadicWeightRep Λ B α) (V : Type) [AddCommGroup V] [Module ℂ V]
    (R : Representation ℂ G V) (π : W.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V),
    W.IsClassicalLimit G T e f R π → ∀ (φ : Module.Dual ℂ⟦X⟧ W.M) (φ₀ : Module.Dual ℂ V),
      (∀ w, φ₀ (π w) = constantCoeff (φ w)) →
        ∀ (v : W.M) (g : G), θ (EntryCoend.incl W (φ ⊗ₜ v)) g = φ₀ (R g (π v))

variable {e f : ι → lieAlgebra G}
  {θ : EntryCoend Λ B α →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] (G → ℂ)}

/-- The value of an entry of the trivial representation is constant. -/
theorem IsEntryFun.trivial (hθ : IsEntryFun e f θ) (hdata : IsGroupData G T B α e f)
    (φ : Module.Dual ℂ⟦X⟧ ℂ⟦X⟧) (v : ℂ⟦X⟧)
    (g : G) :
    θ (EntryCoend.incl (HadicWeightRep.trivial Λ B α) (φ ⊗ₜ[ℂ⟦X⟧] v)) g =
      constantCoeff (φ v) := by
  obtain ⟨π, hπ, hlim⟩ :=
    isClassicalLimit_trivial (Λ := Λ) (B := B) hdata
  have key : ∀ w : ℂ⟦X⟧, constantCoeff (φ w) = constantCoeff (φ 1) * constantCoeff w := fun w => by
    have h : φ w = w * φ 1 := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    rw [h, map_mul, mul_comm]
  refine (hθ _ ℂ _ π hlim φ (constantCoeff (φ 1) • LinearMap.id) (fun w => ?_) v g).trans ?_
  · rw [LinearMap.smul_apply, LinearMap.id_apply, hπ, smul_eq_mul]
    exact (key w).symm
  · rw [LinearMap.smul_apply, LinearMap.id_apply, Representation.trivial_apply]
    erw [hπ]
    exact (key v).symm

/-- The value of a tensor product of entries at given classical limits. -/
theorem IsEntryFun.tensor_apply (hθ : IsEntryFun e f θ) {W W' : HadicWeightRep Λ B α}
    {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    {R : Representation ℂ G V} {R' : Representation ℂ G V'}
    {π : W.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V} {π' : W'.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V'}
    (h : W.IsClassicalLimit G T e f R π) (h' : W'.IsClassicalLimit G T e f R' π')
    {φ : Module.Dual ℂ⟦X⟧ W.M} {ψ : Module.Dual ℂ⟦X⟧ W'.M} {φ₀ : Module.Dual ℂ V}
    {ψ₀ : Module.Dual ℂ V'} (hφ : ∀ a, φ₀ (π a) = constantCoeff (φ a))
    (hψ : ∀ a, ψ₀ (π' a) = constantCoeff (ψ a)) (v : W.M) (w : W'.M) (g : G) :
    θ (EntryCoend.incl (W ⊗ W')
        (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (φ ⊗ₜ ψ) ⊗ₜ[ℂ⟦X⟧] (v ⊗ₜ[ℂ⟦X⟧] w))) g =
      φ₀ (R g (π v)) * ψ₀ (R' g (π' w)) := by
  have hz : ∀ z : W.M ⊗[ℂ⟦X⟧] W'.M,
      TensorProduct.dualDistrib ℂ V V' (φ₀ ⊗ₜ ψ₀) (TensorProduct.map π π' z) =
        constantCoeff (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (φ ⊗ₜ ψ) z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [TensorProduct.map_tmul, TensorProduct.dualDistrib_apply, TensorProduct.dualDistrib_apply,
        hφ, hψ, map_mul]
    | add a b ha hb => simp only [map_add, ha, hb]
  refine (hθ (W ⊗ W') (V ⊗[ℂ] V') (R.tprod R') (TensorProduct.map π π')
    (IsClassicalLimit.tensor h h') (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (φ ⊗ₜ ψ))
    (TensorProduct.dualDistrib ℂ V V' (φ₀ ⊗ₜ ψ₀)) hz (v ⊗ₜ[ℂ⟦X⟧] w) g).trans ?_
  change TensorProduct.dualDistrib ℂ V V' (φ₀ ⊗ₜ ψ₀) (R g (π v) ⊗ₜ R' g (π' w)) = _
  rw [TensorProduct.dualDistrib_apply]

omit [Fintype ι] in
/-- A space of functions that contains the functions of the entries of the representations of
highest weights contains all of them. -/
theorem mem_of_forall_entry (P : Submodule ℂ (G → ℂ))
    (h : ∀ (μ : HighestWeight Λ B α) (φ : Module.Dual ℂ⟦X⟧ (highestRep μ).M) (v : (highestRep μ).M),
      θ (EntryCoend.incl (highestRep μ) (φ ⊗ₜ v)) ∈ P) (c : EntryCoend Λ B α) : θ c ∈ P := by
  classical
  induction c using DirectSum.induction_on with
  | zero => rw [map_zero θ]; exact zero_mem _
  | add a a' ha ha' => rw [map_add θ]; exact add_mem ha ha'
  | of μ z =>
    have e : θ (EntryCoend.incl (highestRep μ) z) ∈ P := by
      induction z using TensorProduct.induction_on with
      | zero => rw [map_zero (EntryCoend.incl _), map_zero θ]; exact zero_mem _
      | add a a' ha ha' =>
        rw [map_add (EntryCoend.incl _), map_add θ]
        exact add_mem ha ha'
      | tmul φ v => exact h μ φ v
    rw [EntryCoend.incl_highestRep μ] at e
    exact e

/-- The matrix coefficients of classical limits are functions of entries. -/
theorem IsEntryFun.exists_eq (hθ : IsEntryFun e f θ) {W : HadicWeightRep Λ B α} {V : Type}
    [AddCommGroup V] [Module ℂ V] {R : Representation ℂ G V}
    {π : W.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V} (h : W.IsClassicalLimit G T e f R π)
    (φ₀ : Module.Dual ℂ V) (u : V) : ∃ c, θ c = fun g => φ₀ (R g u) := by
  obtain ⟨D, hD, hDπ⟩ := (isReduction_of_isClassicalLimit h).exists_dual
  obtain ⟨φ, rfl⟩ := hD.surjective φ₀
  obtain ⟨v, rfl⟩ := h.2.1 u
  exact ⟨_, funext (hθ W V R π h φ _ (hDπ φ) v)⟩

/-- The functions of the entries of the representation of a highest weight. -/
theorem IsEntryFun.lof_apply (hθ : IsEntryFun e f θ) {μ : HighestWeight Λ B α} {V : Type}
    [AddCommGroup V] [Module ℂ V] {R : Representation ℂ G V}
    {π : (highestRep μ).M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V}
    (h : (highestRep μ).IsClassicalLimit G T e f R π)
    {D : Module.Dual ℂ⟦X⟧ (highestRep μ).M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] Module.Dual ℂ V}
    (hD : ∀ φ w, D φ (π w) = constantCoeff (φ w)) (z : EntryPair (highestRep μ)) (g : G) :
    θ (EntryCoend.lof μ z) g = endPairing V (TensorProduct.map D π z) (R g) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul φ v =>
    rw [← EntryCoend.incl_highestRep μ, hθ _ _ _ _ h φ (D φ) (hD φ) v g,
      TensorProduct.map_tmul, endPairing_tmul]
  | add a b ha hb => simp only [map_add, Pi.add_apply, LinearMap.add_apply, ha, hb]

/-- The restriction of functions on `GL n ℂ` to the group. -/
def restrictFun (G : Subgroup (GL n ℂ)) : (GL n ℂ → ℂ) →ₐ[ℂ] (G → ℂ) :=
  AlgHom.pi fun g => Pi.evalAlgHom ℂ _ (g : GL n ℂ)

end Entry

variable {κ : LinearMap.BilinForm ℂ (lieAlgebra G)}
  {S : IsDatum (lieSubalgebra G T) κ (definingHom G)}
  [IsCartanForm ((lieSubalgebra G T).dualForm κ) α]
  (C : Chevalley S α) (hG : IsReductive G)
  (hconn : @IsConnected _ (zariskiTopology n ℂ) (G : Set (GL n ℂ))) (hT : IsMaximalTorus G T)

section Any

variable [Fact (∀ i, α i ∈ Λ)] (hΛ : Λ ≤ characterLattice G T)
  {θ : EntryCoend Λ ((lieSubalgebra G T).dualForm κ) α →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] (G → ℂ)}

include hG hconn hT hΛ

/-- **The matrix coefficients of the classical limits are a map of the coend.** -/
theorem exists_isEntryFun :
    ∃ θ : EntryCoend Λ ((lieSubalgebra G T).dualForm κ) α →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)]
      (G → ℂ), IsEntryFun C.e C.f θ := by
  choose V hV hV' R π hlim using exists_classicalLimit C hG hconn hT hΛ
  let _ := hV
  let _ := hV'
  choose D hD hDπ using fun W => (isReduction_of_isClassicalLimit (hlim W)).exists_dual
  let _ : Module ℂ⟦X⟧ (G → ℂ) := Module.compHom (G → ℂ) (constantCoeff : ℂ⟦X⟧ →+* ℂ)
  let Φ : ∀ W : HadicWeightRep Λ ((lieSubalgebra G T).dualForm κ) α,
      EntryPair W →ₗ[ℂ⟦X⟧] (G → ℂ) := fun W =>
    { toFun := fun z => coeffFun (R W) (TensorProduct.map (D W) (π W) z)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun c z => by
        rw [map_smulₛₗ, map_smul]
        rfl }
  have hΦ : IsEntryNatural Φ := fun W W' k φ v => by
    obtain ⟨f₀, hf₀⟩ := (isReduction_of_isClassicalLimit (hlim W)).exists_comp
      ((π W').comp k.hom)
    have hD' : D W (LinearMap.dualMap k.hom φ) = D W' φ ∘ₗ f₀ :=
      (isReduction_of_isClassicalLimit (hlim W)).hom_ext fun w => by
        rw [LinearMap.comp_apply, hf₀, hDπ]
        exact (hDπ W' φ (k.hom w)).symm
    refine funext fun g => ?_
    change coeffFun (R W) (TensorProduct.map (D W) (π W) (LinearMap.dualMap k.hom φ ⊗ₜ v)) g =
      coeffFun (R W') (TensorProduct.map (D W') (π W') (φ ⊗ₜ k.hom v)) g
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, coeffFun_tmul, coeffFun_tmul, hD',
      LinearMap.comp_apply,
      (classicalLimit_comp_eq C hG hconn hT (hlim W) (hlim W') k hf₀).1 g, hf₀]
    rfl
  refine ⟨{ toFun := EntryCoend.desc Φ
            map_add' := map_add _
            map_smul' := fun c z => by rw [map_smul]; rfl },
    fun W V' _ _ R' π' hlim' φ φ₀ hφ₀ v g => ?_⟩
  change EntryCoend.desc Φ (EntryCoend.incl W (φ ⊗ₜ v)) g = _
  rw [EntryCoend.desc_incl hΦ]
  change coeffFun (R W) (TensorProduct.map (D W) (π W) (φ ⊗ₜ v)) g = _
  obtain ⟨f₀, hf₀⟩ := (isReduction_of_isClassicalLimit (hlim W)).exists_comp π'
  have hφ : D W φ = φ₀ ∘ₗ f₀ :=
    (isReduction_of_isClassicalLimit (hlim W)).hom_ext fun w => by
      rw [LinearMap.comp_apply, hf₀, hφ₀, hDπ]
  rw [TensorProduct.map_tmul, coeffFun_tmul, hφ, LinearMap.comp_apply,
    (classicalLimit_comp_eq C hG hconn hT (hlim W) hlim' (𝟙 W) (f₀ := f₀) fun w => hf₀ w).1 g, hf₀]

/-- **The functions of entries multiply by the tensor product of the representations.** -/
theorem IsEntryFun.tensor (hθ : IsEntryFun C.e C.f θ)
    (W W' : HadicWeightRep Λ ((lieSubalgebra G T).dualForm κ) α) (φ : Module.Dual ℂ⟦X⟧ W.M)
    (v : W.M) (ψ : Module.Dual ℂ⟦X⟧ W'.M) (w : W'.M) :
    θ (EntryCoend.incl (W ⊗ W')
        (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (φ ⊗ₜ ψ) ⊗ₜ[ℂ⟦X⟧] (v ⊗ₜ[ℂ⟦X⟧] w))) =
      θ (EntryCoend.incl W (φ ⊗ₜ v)) * θ (EntryCoend.incl W' (ψ ⊗ₜ w)) := by
  have hW := exists_classicalLimit C hG hconn hT hΛ W
  obtain ⟨V, _, _, R, π, h⟩ := hW
  have hW' := exists_classicalLimit C hG hconn hT hΛ W'
  obtain ⟨V', _, _, R', π', h'⟩ := hW'
  have hd := (isReduction_of_isClassicalLimit h).exists_dual
  obtain ⟨D, -, hD⟩ := hd
  have hd' := (isReduction_of_isClassicalLimit h').exists_dual
  obtain ⟨D', -, hD'⟩ := hd'
  exact funext fun g => (hθ.tensor_apply h h' (hD φ) (hD' ψ) v w g).trans
    (congrArg₂ (· * ·) (hθ W V R π h φ (D φ) (hD φ) v g)
      (hθ W' V' R' π' h' ψ (D' ψ) (hD' ψ) w g)).symm

/-- **The functions of entries kill only the multiples of `ħ`.** -/
theorem IsEntryFun.eq_zero_iff (hθ : IsEntryFun C.e C.f θ)
    (c : EntryCoend Λ ((lieSubalgebra G T).dualForm κ) α) :
    θ c = 0 ↔ c ∈ varSubmodule (EntryCoend Λ ((lieSubalgebra G T).dualForm κ) α) := by
  classical
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  swap
  · obtain ⟨c', hc'⟩ := hc
    exact (congrArg θ hc').symm.trans
      ((θ.map_smulₛₗ (X : ℂ⟦X⟧) c').trans (by rw [constantCoeff_X, zero_smul]))
  choose V hV hV' R π hlim using fun μ : HighestWeight Λ ((lieSubalgebra G T).dualForm κ) α =>
    exists_classicalLimit C hG hconn hT hΛ (highestRep μ)
  let _ := hV
  let _ := hV'
  choose D hD hDπ using fun μ => (isReduction_of_isClassicalLimit (hlim μ)).exists_dual
  have hval : ∀ μ z (g : G), θ (EntryCoend.lof μ z) g =
      endPairing (V μ) (TensorProduct.map (D μ) (π μ) z) (R μ g) := fun μ =>
    hθ.lof_apply (hlim μ) (hDπ μ)
  have hsum : c = ∑ μ ∈ DFinsupp.support c, EntryCoend.lof μ (c μ) :=
    (DirectSum.sum_support_of c).symm
  have hzero : ∀ g : G, ∑ j : (DFinsupp.support c : Finset _),
      endPairing (V j.1) (TensorProduct.map (D j.1) (π j.1) (c j.1)) (R j.1 g) = 0 := by
    intro g
    have e : ∑ μ ∈ DFinsupp.support c, θ (EntryCoend.lof μ (c μ)) g = 0 := by
      rw [← Finset.sum_apply, ← map_sum, ← hsum, hc, Pi.zero_apply]
    refine Eq.trans ?_ e
    refine Eq.trans ?_ (Finset.sum_coe_sort (DFinsupp.support c) _)
    exact Finset.sum_congr rfl fun j _ => (hval j.1 (c j.1) g).symm
  have key := eq_zero_of_sum_endPairing hG.1 (J := (DFinsupp.support c : Finset _))
    (M := fun j => highestRep j.1) (μ := fun j => j.1.1) (v := fun j => highestVec j.1)
    (V := fun j => V j.1) (R := fun j => R j.1) (π := fun j => π j.1)
    (fun a b h => Subtype.ext (Subtype.ext h)) (fun j => isGeneratedBy_highestVec j.1)
    (fun j => highestVec_ne_zero j.1) (fun j => hlim j.1)
    (fun j => TensorProduct.map (D j.1) (π j.1) (c j.1)) hzero
  rw [hsum]
  refine sum_mem fun μ hμ => ?_
  have hz' := ((hD μ).tensor (isReduction_of_isClassicalLimit (hlim μ))).exists_smul_eq (c μ)
    (congrFun key ⟨μ, hμ⟩)
  obtain ⟨z, hz⟩ := hz'
  exact ⟨EntryCoend.lof μ z,
    ((EntryCoend.lof μ).map_smul (X : ℂ⟦X⟧) z).symm.trans (congrArg (EntryCoend.lof μ) hz.symm)⟩

/-- **The products over a finite set of factors of the functions of a basis are independent.** -/
theorem IsEntryFun.linearIndependent_prodFun_basis (hθ : IsEntryFun C.e C.f θ) {E I : Type*}
    [Fintype E] (b : Module.Basis I ℂ⟦X⟧ (EntryCoend Λ ((lieSubalgebra G T).dualForm κ) α)) :
    LinearIndependent ℂ fun J : E → I => prodFun fun s => θ (b (J s)) := by
  refine linearIndependent_prodFun (f := fun i => θ (b i)) ?_
  refine linearIndependent_iff'.2 fun s c hc i hi => ?_
  obtain ⟨y, hy⟩ := (IsEntryFun.eq_zero_iff C hG hconn hT hΛ hθ
    (∑ j ∈ s, PowerSeries.C (c j) • b j)).1 (by simpa [map_smulₛₗ] using hc)
  have e := congrArg (fun x => constantCoeff (b.repr x i)) hy
  classical
  simpa [Finsupp.single_apply, hi] using e.symm

/-- **The functions of entries multiply by the composition on products in the group.** -/
theorem IsEntryFun.apply_mul (hθ : IsEntryFun C.e C.f θ)
    (W : HadicWeightRep Λ ((lieSubalgebra G T).dualForm κ) α) (J : Type) [Fintype J]
    (b : Module.Basis J ℂ⟦X⟧ W.M) (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M) (x y : G) :
    θ (EntryCoend.incl W (φ ⊗ₜ v)) (x * y) = ∑ k,
      θ (EntryCoend.incl W (φ ⊗ₜ b k)) x * θ (EntryCoend.incl W (b.coord k ⊗ₜ v)) y := by
  obtain ⟨V, _, _, R, π, h⟩ := exists_classicalLimit C hG hconn hT hΛ W
  obtain ⟨D, -, hD⟩ := (isReduction_of_isClassicalLimit h).exists_dual
  simp only [fun φ v g => hθ W V R π h φ (D φ) (hD φ) v g]
  obtain ⟨w, hw⟩ := h.2.1 (R y (π v))
  rw [map_mul, Module.End.mul_apply, ← hw]
  conv_lhs => rw [← b.sum_repr w]
  simp only [map_sum, map_smulₛₗ, smul_eq_mul, RingHom.id_apply, hD, Module.Basis.coord_apply,
    mul_comm]

end Any

section Any'

variable [Fact (∀ i, α i ∈ Λ)] (hΛ : Λ ≤ characterLattice G T)
  {θ : EntryCoend Λ ((lieSubalgebra G T).dualForm κ) α →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] (G → ℂ)}

include hG hconn hT hΛ

/-- The functions of entries are regular. -/
theorem IsEntryFun.exists_regular (hθ : IsEntryFun C.e C.f θ)
    (c : EntryCoend Λ ((lieSubalgebra G T).dualForm κ) α) :
    θ c ∈ (regularFunctions n ℂ).map (restrictFun G) := by
  refine mem_of_forall_entry
    (Subalgebra.toSubmodule ((regularFunctions n ℂ).map (restrictFun G))) (fun μ φ v => ?_) c
  have hW := exists_classicalLimit C hG hconn hT hΛ (highestRep μ)
  obtain ⟨V, _, _, R, π, h⟩ := hW
  have hd := (isReduction_of_isClassicalLimit h).exists_dual
  obtain ⟨D, -, hD⟩ := hd
  have hr := h.2.2.2.1 (π v) (D φ)
  obtain ⟨a, ha, ha'⟩ := hr
  exact ⟨a, ha, funext fun g => (ha' g).symm.trans (hθ _ V R π h φ (D φ) (hD φ) v g).symm⟩

/-- The functions of entries are closed under products. -/
theorem IsEntryFun.exists_mul (hθ : IsEntryFun C.e C.f θ)
    (c c' : EntryCoend Λ ((lieSubalgebra G T).dualForm κ) α) : θ c * θ c' ∈ Set.range θ := by
  let P : Submodule ℂ (G → ℂ) :=
    { carrier := Set.range θ
      add_mem' := fun ⟨a, ha⟩ ⟨a', ha'⟩ => ⟨a + a', by rw [map_add, ha, ha']⟩
      zero_mem' := ⟨0, map_zero θ⟩
      smul_mem' := fun r _ ⟨a, ha⟩ =>
        ⟨PowerSeries.C r • a, (θ.map_smulₛₗ _ a).trans (by rw [constantCoeff_C, ha])⟩ }
  refine mem_of_forall_entry (P.comap (LinearMap.mulRight ℂ (θ c'))) (fun μ φ v => ?_) c
  let x := θ (EntryCoend.incl (highestRep μ) (φ ⊗ₜ v))
  have h := mem_of_forall_entry (θ := θ) (P.comap (LinearMap.mulLeft ℂ x))
    (fun ν ψ w => ⟨_, IsEntryFun.tensor C hG hconn hT hΛ hθ (highestRep μ) (highestRep ν) φ v ψ w⟩)
    c'
  exact h

end Any'

section Span

variable [Fact (∀ i, α i ∈ characterLattice G T)]
  {θ : EntryCoend (characterLattice G T) ((lieSubalgebra G T).dualForm κ) α
    →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] (G → ℂ)}

include hG hconn hT

/-- **The functions of entries are the regular functions on the group.** -/
theorem IsEntryFun.range_eq (hθ : IsEntryFun C.e C.f θ) (x : G → ℂ) :
    x ∈ Set.range θ ↔ x ∈ (regularFunctions n ℂ).map (restrictFun G) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, rfl⟩
    exact IsEntryFun.exists_regular C hG hconn hT le_rfl hθ c
  rintro ⟨a, ha, rfl⟩
  change restrictFun G a ∈ Set.range θ
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with ⟨⟨i, j⟩, rfl⟩ | rfl
    · have hlift := exists_isClassicalLimit_definingRep C hG hconn hT
      obtain ⟨W, π, h⟩ := hlift
      have hc := hθ.exists_eq h (LinearMap.proj i) (Pi.single j 1)
      obtain ⟨c, hc⟩ := hc
      exact ⟨c, hc.trans (funext fun g => by simp [restrictFun, definingRep])⟩
    · have hlift := exists_isClassicalLimit_detInv C hG hconn hT
      obtain ⟨R, W, π, hR, h⟩ := hlift
      have hc := hθ.exists_eq h LinearMap.id 1
      obtain ⟨c, hc⟩ := hc
      exact ⟨c, hc.trans (funext fun g => by simp [restrictFun, hR])⟩
  | algebraMap r =>
    refine ⟨PowerSeries.C r • EntryCoend.incl (HadicWeightRep.trivial _ _ α)
      ((LinearMap.id : Module.Dual ℂ⟦X⟧ ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (1 : ℂ⟦X⟧)), ?_⟩
    rw [map_smulₛₗ, constantCoeff_C]
    refine funext fun g => ?_
    rw [Pi.smul_apply, hθ.trivial (isGroupData_chevalley C hG hconn hT)]
    simp [restrictFun]
  | add x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨c', hc'⟩ := hy
    exact ⟨c + c', by rw [map_add, hc, hc', map_add]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨c', hc'⟩ := hy
    rw [map_mul, ← hc, ← hc']
    exact IsEntryFun.exists_mul C hG hconn hT le_rfl hθ c c'

/-- **The functions of the entries of a basis span the regular functions.** -/
theorem IsEntryFun.span_basis (hθ : IsEntryFun C.e C.f θ) {I : Type*}
    (b : Module.Basis I ℂ⟦X⟧
      (EntryCoend (characterLattice G T) ((lieSubalgebra G T).dualForm κ) α)) :
    Submodule.span ℂ (Set.range fun i => θ (b i)) =
      Subalgebra.toSubmodule ((regularFunctions n ℂ).map (restrictFun G)) := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun x hx => ?_
  · rintro _ ⟨i, rfl⟩
    exact IsEntryFun.exists_regular C hG hconn hT le_rfl hθ (b i)
  · have hx' := (IsEntryFun.range_eq C hG hconn hT hθ x).2 hx
    obtain ⟨c, rfl⟩ := hx'
    rw [← b.linearCombination_repr c, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    exact sum_mem fun i _ => by
      rw [map_smulₛₗ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **The products over a finite set of factors of the functions of a basis span the regular
functions on the power of the group.** -/
theorem IsEntryFun.span_prodFun_basis (hθ : IsEntryFun C.e C.f θ) {E I : Type*} [Fintype E]
    (b : Module.Basis I ℂ⟦X⟧
      (EntryCoend (characterLattice G T) ((lieSubalgebra G T).dualForm κ) α)) :
    Submodule.span ℂ (Set.range fun J : E → I => prodFun fun s => θ (b (J s))) =
      Subalgebra.toSubmodule (powerRegularFunctions G E) := by
  rw [span_prodFun_eq_adjoin (f := fun i => θ (b i)) _
    (IsEntryFun.span_basis C hG hconn hT hθ b), powerRegularFunctions]
  congr 2
  refine Set.ext fun x => ⟨?_, ?_⟩
  · rintro ⟨⟨s, a, a', ha', rfl⟩, rfl⟩
    exact ⟨(s, ⟨a', ha'⟩), rfl⟩
  · rintro ⟨⟨s, a⟩, rfl⟩
    exact ⟨(s, ⟨_, a.1, a.2, rfl⟩), rfl⟩

end Span

end DefectTQFT.FockRosly
