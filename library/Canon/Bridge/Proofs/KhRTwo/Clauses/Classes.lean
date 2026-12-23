/-
The foam homology of drawn links as the Khovanov homology of records of their mirror images.
-/
import Canon.Bridge.Proofs.KhRTwo.Clauses.RecordClasses
import Canon.Bridge.Proofs.KhRTwo.Compare
import Canon.Lemmas.Algebra.Homology.FlatClasses
import Canon.Lemmas.LinkPoly.FoamEvaluation.ChainPartInternal
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Foam homology on classes

A comparison of the foam complex of a drawn link with the labelled states of its mirror image makes
an isomorphism of the homologies, also after an extension of the coefficients.

## Main definitions and results

* `KhRTwo.reducedStates`: the comparison at `x₁ = x₂ = 0`.
* `KhRTwo.IsClassMap`: the map of reduced cycles to classes of Khovanov homology.
* `KhRTwo.exists_classEquiv`: the isomorphism of the homologies over a field.
-/

noncomputable section

open BarNatan FoamCat GlFoam Lasagna
open scoped Manifold TensorProduct DirectSum
open Canon.LinkHomology (exists_mem_khovanovChains_of_mem_range khovanovChains khovanovDifferential
  heightChains)

namespace KhRTwo

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-! ### Reduced chains -/

variable {X : DrawnLink} {φ : ∀ i, X.diagram.Chain 2 ℤ i →+ MirrorChains X}
  (hφ : IsComparison X φ) {i j : ℤ}

include hφ in
/-- The comparison at `x₁ = x₂ = 0`. -/
def reducedStates (i : ℤ) : X.diagram.ReducedChain 2 ℤ i →+ MirrorChains X :=
  QuotientAddGroup.lift _ (φ i) fun x hx => (hφ.apply_eq_zero_iff i x).2 hx

theorem reducedStates_injective : Function.Injective (reducedStates hφ i) := by
  refine (injective_iff_map_eq_zero _).2 fun q => ?_
  induction q using Submodule.Quotient.induction_on with
  | _ x => exact fun h => (Submodule.Quotient.mk_eq_zero _).2 ((hφ.apply_eq_zero_iff i x).1 h)

theorem khovanovDifferential_reducedStates {i' : ℤ} (h : i + 1 = i')
    (q : X.diagram.ReducedChain 2 ℤ i) :
    khovanovDifferential ℤ (mirrorDrawn X).diagram (reducedStates hφ i q) =
      reducedStates hφ i' (X.diagram.reducedDifferential 2 ℤ i i' q) := by
  subst h
  induction q using Submodule.Quotient.induction_on with
  | _ x => exact hφ.comm i x

theorem reducedStates_mem (q : X.diagram.ReducedChain 2 ℤ i) :
    reducedStates hφ i q ∈ heightChains ℤ (mirrorDrawn X).diagram i := by
  induction q using Submodule.Quotient.induction_on with
  | _ x => exact (hφ.mem_range_iff i _).1 ⟨x, rfl⟩

theorem exists_reducedStates_eq {v : MirrorChains X}
    (hv : v ∈ heightChains ℤ (mirrorDrawn X).diagram i) : ∃ q, reducedStates hφ i q = v := by
  obtain ⟨x, rfl⟩ := (hφ.mem_range_iff i _).2 hv
  exact ⟨Submodule.Quotient.mk x, rfl⟩

variable (X i j) in
/-- The reduced chains of one degree. -/
abbrev reducedPart : Submodule ℤ (X.diagram.ReducedChain 2 ℤ i) :=
  (X.diagram.chainPart 2 ℤ i j).map
    ((Submodule.mkQ (DrawnDiagram.augmentationIdeal 2 ℤ •
      (⊤ : Submodule (SymPoly 2 ℤ) (X.diagram.Chain 2 ℤ i)))).restrictScalars ℤ)

include hφ in
theorem mem_khovanovChains_of_mem_chainPart {x : X.diagram.Chain 2 ℤ i}
    (hx : x ∈ X.diagram.chainPart 2 ℤ i j) :
    φ i x ∈ khovanovChains ℤ (mirrorDrawn X).diagram i (-j) := fun g hg => by
  by_contra hne
  exact hg ⟨by_contra fun h => hne ((hφ.mem_range_iff i _).1 ⟨x, rfl⟩ g h),
    hφ.quantumDegree i j x hx g hne⟩

/-- **The degrees correspond.** -/
theorem mem_reducedPart_iff {q : X.diagram.ReducedChain 2 ℤ i} : q ∈ reducedPart X i j ↔
    reducedStates hφ i q ∈ khovanovChains ℤ (mirrorDrawn X).diagram i (-j) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact mem_khovanovChains_of_mem_chainPart hφ hx
  · induction q using Submodule.Quotient.induction_on with
    | _ x =>
      intro h
      have hx : x ∈ ⨆ j, X.diagram.chainPart 2 ℤ i j := by
        rw [X.diagram.iSup_chainPart]
        exact Submodule.mem_top
      obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hx
      refine ⟨f j, hf j, reducedStates_injective hφ ?_⟩
      show φ i (f j) = φ i (f.sum fun _ x => x)
      funext g
      have e : φ i (f.sum fun _ x => x : X.diagram.Chain 2 ℤ i) g = f.sum fun _ x => φ i x g :=
        (congrFun (map_finsuppSum (φ i) f fun _ x => x) g).trans (Finset.sum_apply _ _ _)
      by_cases hg : g.quantumDegree = -j
      · refine Eq.trans (Eq.symm ?_) e.symm
        refine Finset.sum_eq_single j (fun l _ hl => ?_) fun hj => ?_
        · by_contra hne
          exact hl (neg_injective ((hφ.quantumDegree i l _ (hf l) g hne).symm.trans hg))
        · rw [Finsupp.notMem_support_iff.1 hj]
          exact congrFun (map_zero (φ i)) g
      · have h₁ : φ i (f j) g = 0 :=
          mem_khovanovChains_of_mem_chainPart hφ (hf j) g fun h => hg h.2
        exact h₁.trans (h g fun h => hg h.2).symm

/-! ### Cycles -/

variable (X) in
/-- The differential of the reduced chains. -/
abbrev reducedMap (i i' : ℤ) : X.diagram.ReducedChain 2 ℤ i →ₗ[ℤ] X.diagram.ReducedChain 2 ℤ i' :=
  (X.diagram.reducedDifferential 2 ℤ i i').restrictScalars ℤ

variable (X i j) in
/-- The reduced cycles of one bidegree. -/
abbrev reducedCycles : Submodule ℤ (X.diagram.ReducedChain 2 ℤ i) :=
  reducedPart X i j ⊓ LinearMap.ker (reducedMap X i (i + 1))

/-- The differential of a reduced chain is a cycle of the same degree. -/
theorem reducedMap_mem {i' : ℤ} (h : i' + 1 = i) {q : X.diagram.ReducedChain 2 ℤ i'}
    (hq : q ∈ reducedPart X i' j) : reducedMap X i' i q ∈ reducedCycles X i j := by
  subst h
  obtain ⟨x, hx, rfl⟩ := hq
  exact ⟨⟨_, (X.diagram.isComplex 2 ℤ).2.1 i' j ⟨x, hx, rfl⟩, rfl⟩,
    LinearMap.congr_fun (X.diagram.reducedDifferential_comp 2 ℤ (X.diagram.isComplex 2 ℤ) i') _⟩

variable {so : StateOrders}

/-- A reduced cycle is compared with a cycle of the record. -/
theorem exists_cycleStates_eq_reducedStates (q : reducedCycles X i j) :
    ∃ z, cycleStates so (mirrorRecord X) i z = reducedStates hφ i q.1 :=
  exists_cycleStates_eq (reducedStates_mem hφ q.1)
    ((khovanovDifferential_reducedStates hφ rfl q.1).trans
      ((congrArg (reducedStates hφ (i + 1)) q.2.2).trans (map_zero _)))

/-! ### Classes -/

/-- Lifts of additive maps along injective ones are linear. -/
theorem exists_lift {A V Z : Type*} [AddCommGroup A] [Module ℤ A] [AddCommGroup V] [Module ℤ V]
    [AddCommGroup Z] [Module ℤ Z] (σ : A →+ V) (τ : Z →ₗ[ℤ] V) (hτ : Function.Injective τ)
    (h : ∀ a, ∃ z, τ z = σ a) : ∃ l : A →ₗ[ℤ] Z, ∀ a, τ (l a) = σ a := by
  choose z hz using h
  let c : A →+ Z := AddMonoidHom.mk' z fun a b => hτ (by rw [hz, map_add, map_add, hz, hz])
  exact ⟨{ c with map_smul' := fun n x => by simpa using map_intCast_smul c ℤ ℤ n x }, hz⟩

/-- The map `c` sends a reduced cycle to the class of the cycle that it is compared with. -/
def IsClassMap (c : reducedCycles X i j →ₗ[ℤ] khTotal so (mirrorRecord X).diagram i) : Prop :=
  ∀ q z, cycleStates so (mirrorRecord X) i z = reducedStates hφ i q.1 →
    c q = cycleClass so (mirrorRecord X) i z

variable (so i j) in
theorem exists_isClassMap :
    ∃ c : reducedCycles X i j →ₗ[ℤ] khTotal so (mirrorRecord X).diagram i, IsClassMap hφ c := by
  obtain ⟨l, hl⟩ := exists_lift
    ((reducedStates hφ i).comp (reducedCycles X i j).subtype.toAddMonoidHom)
    (cycleStates so (mirrorRecord X) i) cycleStates_injective
    (exists_cycleStates_eq_reducedStates hφ)
  exact ⟨cycleClass so (mirrorRecord X) i ∘ₗ l, fun q z h =>
    congrArg (cycleClass so (mirrorRecord X) i) (cycleStates_injective ((hl q).trans h.symm))⟩

variable {hφ} {c : reducedCycles X i j →ₗ[ℤ] khTotal so (mirrorRecord X).diagram i}

/-- The boundaries are the cycles of class zero. -/
theorem IsClassMap.eq_zero_iff (hc : IsClassMap hφ c) (q : reducedCycles X i j) :
    c q = 0 ↔ q.1 ∈ (reducedPart X (i - 1) j).map (reducedMap X (i - 1) i) := by
  obtain ⟨z, hz⟩ := exists_cycleStates_eq_reducedStates (so := so) hφ q
  rw [hc q z hz, cycleClass_eq_zero_iff, hz]
  constructor
  · intro h
    obtain ⟨u, hu, e⟩ := exists_mem_khovanovChains_of_mem_range
      (Canon.LinkHomology.isPlanar_diagram (mirrorDrawn X)) ((mem_reducedPart_iff hφ).1 q.2.1) h
    obtain ⟨q', rfl⟩ := exists_reducedStates_eq hφ fun g hg => hu g fun h => hg h.1
    exact ⟨q', (mem_reducedPart_iff hφ).2 hu, reducedStates_injective hφ
      ((khovanovDifferential_reducedStates hφ (sub_add_cancel i 1) q').symm.trans e)⟩
  · rintro ⟨q', -, e⟩
    exact ⟨_, (khovanovDifferential_reducedStates hφ (sub_add_cancel i 1) q').trans
      (congrArg (reducedStates hφ i) e)⟩

/-- The classes are those of one quantum degree. -/
theorem IsClassMap.range_eq (hc : IsClassMap hφ c) :
    LinearMap.range c = khPart so (mirrorRecord X).diagram i (-j) := by
  ext x
  rw [mem_khPart_iff]
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨z, hz⟩ := exists_cycleStates_eq_reducedStates (so := so) hφ q
    exact ⟨z, hz ▸ (mem_reducedPart_iff hφ).1 q.2.1, (hc q z hz).symm⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨q, hq⟩ := exists_reducedStates_eq hφ fun g hg => hz g fun h => hg h.1
    refine ⟨⟨q, (mem_reducedPart_iff hφ).2 (hq ▸ hz), reducedStates_injective hφ ?_⟩,
      hc _ z hq.symm⟩
    refine (khovanovDifferential_reducedStates hφ rfl q).symm.trans ?_
    rw [hq, khovanovDifferential_cycleStates, map_zero]

/-- **The classes of foams** over a field are those of Khovanov homology. -/
theorem exists_classEquiv (k : Type) [Field k] [CharZero k] (hc : IsClassMap hφ c) :
    ∃ ρ : (X.diagram.specialHomology 2 ℤ k i j : Type) ≃ₗ[k]
        ↥((khPart so (mirrorRecord X).diagram i (-j)).baseChange k),
      ∀ q, (ρ (Submodule.Quotient.mk ⟨1 ⊗ₜ q.1, FlatClasses.tmul_mem q.2 1⟩) :
          k ⊗[ℤ] khTotal so (mirrorRecord X).diagram i) = 1 ⊗ₜ c q := by
  rw [← hc.range_eq]
  exact FlatClasses.exists_equiv (S := k) c (fun a ha => reducedMap_mem (sub_add_cancel i 1) ha)
    hc.eq_zero_iff

end KhRTwo

end
