/-
The coend of the spaces of matrix entries.
-/
import Canon.Lemmas.DefectTQFT.FockRosly.Semisimple
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.DirectSum.TensorProduct

/-!
# The coend of matrix entries

The entries `φ ⊗ v` of all representations, natural in the representation, have a universal
target: by complete reducibility it is the direct sum of the entry spaces of the representations
of the highest weights, a free module.

## Main definitions

* `DefectTQFT.FockRosly.EntryCoend`: the module.
* `DefectTQFT.FockRosly.EntryCoend.incl`, `EntryCoend.desc`: its universal property.
-/

open PowerSeries CategoryTheory TensorProduct DirectSum QuantumGroup
  QuantumGroup.HadicWeightRep

noncomputable section

namespace DefectTQFT.FockRosly

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- The entries of a representation, with the forms as a dual module. -/
abbrev EntryPair (W : HadicWeightRep Λ B α) : Type :=
  Module.Dual ℂ⟦X⟧ W.M ⊗[ℂ⟦X⟧] W.M

variable (Λ B α) in
/-- The coend of the entry spaces, through the representations of the highest weights. -/
abbrev EntryCoend : Type _ :=
  ⨁ μ : HighestWeight Λ B α, EntryPair (highestRep μ)

instance : AddCommGroup (EntryCoend Λ B α) :=
  Module.addCommMonoidToAddCommGroup ℂ⟦X⟧

/-- A family of maps on the entries is natural in the representation. -/
def IsEntryNatural {N : Type*} [AddCommMonoid N] [Module ℂ⟦X⟧ N]
    (Φ : ∀ W : HadicWeightRep Λ B α, EntryPair W →ₗ[ℂ⟦X⟧] N) : Prop :=
  ∀ (W W' : HadicWeightRep Λ B α) (g : W ⟶ W') (φ : Module.Dual ℂ⟦X⟧ W'.M) (v : W.M),
    Φ W (LinearMap.dualMap g.hom φ ⊗ₜ[ℂ⟦X⟧] v) = Φ W' (φ ⊗ₜ[ℂ⟦X⟧] g.hom v)

/-- The map on the entries of `M` induced by a morphism to `M` and one from `M`. -/
def entryPairMap {M L : HadicWeightRep Λ B α} (i : L ⟶ M) (p : M ⟶ L) :
    EntryPair M →ₗ[ℂ⟦X⟧] EntryPair L :=
  TensorProduct.map (LinearMap.dualMap i.hom) p.hom

/-- A vector is the sum of its components in a decomposition. -/
theorem sum_hom_apply {M : HadicWeightRep Λ B α} {J : Type*} [Fintype J]
    {L : J → HadicWeightRep Λ B α} {i : ∀ j, L j ⟶ M} {p : ∀ j, M ⟶ L j}
    (h : (∑ j, p j ≫ i j) = 𝟙 M) (x : M.M) : ∑ j, (i j).hom ((p j).hom x) = x :=
  (map_sum ({ toFun := fun a : M ⟶ M => a.hom x
              map_zero' := rfl
              map_add' := fun _ _ => rfl } : (M ⟶ M) →+ M.M) (fun j => p j ≫ i j)
      Finset.univ).symm.trans (LinearMap.congr_fun (congrArg Hom.hom h) x)

namespace EntryCoend

open scoped Classical in
/-- The inclusion of the entries of a highest weight representation. -/
def lof (μ : HighestWeight Λ B α) : EntryPair (highestRep μ) →ₗ[ℂ⟦X⟧] EntryCoend Λ B α :=
  DirectSum.lof ℂ⟦X⟧ _ (fun ν => EntryPair (highestRep ν)) μ

/-- A morphism of highest weight representations may be moved from the vector to the form. -/
theorem lof_move {μ ν : HighestWeight Λ B α} (f : highestRep μ ⟶ highestRep ν)
    (φ : Module.Dual ℂ⟦X⟧ (highestRep ν).M) (v : (highestRep μ).M) :
    lof μ (LinearMap.dualMap f.hom φ ⊗ₜ[ℂ⟦X⟧] v) = lof ν (φ ⊗ₜ[ℂ⟦X⟧] f.hom v) := by
  rcases eq_or_ne μ ν with rfl | h
  · obtain ⟨c, rfl⟩ := exists_hom_highestRep_eq_smul f
    have h : ∀ x : (highestRep μ).M, (c • 𝟙 (highestRep μ)).hom x = c • x := fun _ => rfl
    have h' : LinearMap.dualMap (c • 𝟙 (highestRep μ)).hom φ = c • φ :=
      LinearMap.ext fun x => by simp [h]
    rw [h', h, ← smul_tmul', tmul_smul]
  · rw [hom_highestRep_eq_zero h f, show (0 : highestRep μ ⟶ highestRep ν).hom = 0 from rfl]
    simp [show LinearMap.dualMap (0 : (highestRep μ).M →ₗ[ℂ⟦X⟧] (highestRep ν).M) φ = 0 from
      LinearMap.ext fun x => map_zero φ]

/-- The inclusion of the entries of a representation. -/
def incl (W : HadicWeightRep Λ B α) : EntryPair W →ₗ[ℂ⟦X⟧] EntryCoend Λ B α :=
  letI := (exists_decomposition W).choose_spec.choose
  let h := (exists_decomposition W).choose_spec.choose_spec
  ∑ j, lof (h.choose j) ∘ₗ
    entryPairMap (h.choose_spec.choose j) (h.choose_spec.choose_spec.choose j)

/-- The inclusion through a decomposition. -/
theorem exists_incl_eq (W : HadicWeightRep Λ B α) :
    ∃ (J : Type) (_ : Fintype J) (μ : J → HighestWeight Λ B α)
      (i : ∀ j, highestRep (μ j) ⟶ W) (p : ∀ j, W ⟶ highestRep (μ j)),
      (∑ j, p j ≫ i j) = 𝟙 W ∧
        ∀ z, incl W z = ∑ j, lof (μ j) (entryPairMap (i j) (p j) z) := by
  let := (exists_decomposition W).choose_spec.choose
  let h := (exists_decomposition W).choose_spec.choose_spec
  exact ⟨_, this, h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.1, fun z => LinearMap.sum_apply _ _ _⟩

/-- **The inclusions are natural in the representation.** -/
theorem isEntryNatural_incl : IsEntryNatural (incl (Λ := Λ) (B := B) (α := α)) := by
  intro W W' g φ v
  obtain ⟨J, _, μ, i, p, hsum, hW⟩ := exists_incl_eq W
  obtain ⟨J', _, μ', i', p', hsum', hW'⟩ := exists_incl_eq W'
  rw [hW, hW']
  simp only [entryPairMap, TensorProduct.map_tmul]
  have key : ∀ j, lof (μ j) (LinearMap.dualMap (i j).hom (LinearMap.dualMap g.hom φ) ⊗ₜ[ℂ⟦X⟧]
      (p j).hom v) = ∑ k, lof (μ' k) (LinearMap.dualMap (i' k).hom φ ⊗ₜ[ℂ⟦X⟧]
        (p' k).hom (g.hom ((i j).hom ((p j).hom v)))) := by
    intro j
    have hk : ∀ k, lof (μ' k) (LinearMap.dualMap (i' k).hom φ ⊗ₜ[ℂ⟦X⟧]
        (p' k).hom (g.hom ((i j).hom ((p j).hom v)))) =
          lof (μ j) (LinearMap.dualMap (i j ≫ g ≫ p' k).hom (LinearMap.dualMap (i' k).hom φ)
            ⊗ₜ[ℂ⟦X⟧] (p j).hom v) := fun k =>
      (lof_move (i j ≫ g ≫ p' k) _ _).symm
    rw [Finset.sum_congr rfl fun k _ => hk k, ← map_sum, ← sum_tmul]
    congr 2
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.sum_apply]
    simp only [LinearMap.dualMap_apply]
    rw [← map_sum]
    exact congrArg φ (sum_hom_apply hsum' _).symm
  rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← map_sum, ← tmul_sum, ← map_sum, ← map_sum, sum_hom_apply hsum]

/-- The inclusion of the entries of a highest weight representation is the given one. -/
theorem incl_highestRep (μ : HighestWeight Λ B α) : incl (highestRep μ) = lof μ := by
  refine TensorProduct.ext' fun φ v => ?_
  obtain ⟨J, _, μ', i, p, hsum, hW⟩ := exists_incl_eq (highestRep μ)
  rw [hW]
  simp only [entryPairMap, TensorProduct.map_tmul, ← lof_move (p _)]
  rw [← map_sum, ← sum_tmul]
  congr 2
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.sum_apply]
  simp only [LinearMap.dualMap_apply]
  rw [← map_sum, sum_hom_apply hsum]

variable {N : Type*} [AddCommMonoid N] [Module ℂ⟦X⟧ N]

open scoped Classical in
/-- The map out of the coend of a natural family of maps on the entries. -/
def desc (Φ : ∀ W : HadicWeightRep Λ B α, EntryPair W →ₗ[ℂ⟦X⟧] N) :
    EntryCoend Λ B α →ₗ[ℂ⟦X⟧] N :=
  DirectSum.toModule ℂ⟦X⟧ _ N fun μ => Φ (highestRep μ)

/-- **A natural family of maps on the entries factors through the coend.** -/
theorem desc_incl {Φ : ∀ W : HadicWeightRep Λ B α, EntryPair W →ₗ[ℂ⟦X⟧] N}
    (hΦ : IsEntryNatural Φ) {W : HadicWeightRep Λ B α} (z : EntryPair W) :
    desc Φ (incl W z) = Φ W z := by
  classical
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul φ v =>
    obtain ⟨J, _, μ, i, p, hsum, hW⟩ := exists_incl_eq W
    rw [hW, map_sum]
    simp only [entryPairMap, TensorProduct.map_tmul, desc, lof, DirectSum.toModule_lof]
    rw [Finset.sum_congr rfl fun j _ => hΦ _ _ (i j) φ ((p j).hom v), ← map_sum, ← tmul_sum,
      sum_hom_apply hsum]

/-- Maps out of the coend are equal when they agree on all entries. -/
theorem hom_ext {f g : EntryCoend Λ B α →ₗ[ℂ⟦X⟧] N}
    (h : ∀ (W : HadicWeightRep Λ B α) (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M),
      f (incl W (φ ⊗ₜ[ℂ⟦X⟧] v)) = g (incl W (φ ⊗ₜ[ℂ⟦X⟧] v))) : f = g := by
  classical
  refine DirectSum.linearMap_ext _ fun μ => TensorProduct.ext' fun φ v => ?_
  have e := h (highestRep μ) φ v
  rw [incl_highestRep] at e
  exact e

/-- Maps out of a product with the coend are equal when they agree on all entries. -/
theorem hom_ext₂ {Y : Type*} [AddCommGroup Y] [Module ℂ⟦X⟧ Y]
    {f g : Y ⊗[ℂ⟦X⟧] EntryCoend Λ B α →ₗ[ℂ⟦X⟧] N}
    (h : ∀ (y : Y) (W : HadicWeightRep Λ B α) (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M),
      f (y ⊗ₜ[ℂ⟦X⟧] incl W (φ ⊗ₜ[ℂ⟦X⟧] v)) = g (y ⊗ₜ[ℂ⟦X⟧] incl W (φ ⊗ₜ[ℂ⟦X⟧] v))) : f = g :=
  TensorProduct.ext' fun y c =>
    LinearMap.congr_fun (hom_ext (f := f ∘ₗ TensorProduct.mk ℂ⟦X⟧ Y _ y)
      (g := g ∘ₗ TensorProduct.mk ℂ⟦X⟧ Y _ y) (h y)) c

end EntryCoend

/-- The coend of the entries is a free module. -/
theorem free_entryCoend : Module.Free ℂ⟦X⟧ (EntryCoend Λ B α) :=
  inferInstanceAs (Module.Free ℂ⟦X⟧ (Π₀ μ : HighestWeight Λ B α, EntryPair (highestRep μ)))

end DefectTQFT.FockRosly
