/-
Strict maps of local L∞ algebras over maps of manifolds.
-/
import Canon.Lemmas.FieldTheory.BV.Insertion.Brackets
import Canon.Lemmas.FieldTheory.BV.SubstArray

/-!
# Strict maps of theories

Fields of one theory are taken to fields of another one along a map of the manifolds and a partial
map of the components, compatibly with all brackets.  Then observables of the second theory are
observables of the first, and the differentials agree.

## Main definitions

* `BVTheory.IsStrictMap κ p`: such maps.
* `BVTheory.substJet κ p O`: the observable `O` of the second theory as one of the first.

## Main results

* `BVTheory.IsStrictMap.substJet_mem`: it is an observable.
* `BVTheory.IsStrictMap.ceDifferential_substJet`: the differentials agree.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set

noncomputable section

universe u v

namespace BVTheory

variable {n n' : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] {M' : Type v} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin n')) M'] [MeasurableSpace M']

/-- The map of fields along `κ` and `p` is a **strict map** from the theory `T` to `T'`. -/
structure IsStrictMap (T : LInfinityTheory n M) (T' : LInfinityTheory n' M') (κ : M' → M)
    (p : Fin T'.bundle.size → Option (Fin T.bundle.size)) : Prop where
  proj_eq : ∀ x, T.bundle.proj x = 1
  proj_eq' : ∀ x, T'.bundle.proj x = 1
  contMDiff : ContMDiff (𝓡 n') (𝓡 n) ∞ κ
  degree_eq : ∀ b a, p b = some a → T'.bundle.degree b = T.bundle.degree a
  bracket_substArray : ∀ k s, IsSmoothKernel s → ∀ y b,
    T'.bracket k (substArray κ p k s) y b = (p b).elim 0 (T.bracket k s (κ y))

/-- An observable of the second theory as one of the first. -/
def substJet {E : FieldBundle n M} {E' : FieldBundle n' M'} (κ : M' → M)
    (p : Fin E'.size → Option (Fin E.size)) (O : Jet E') : Jet E :=
  fun m => onSmooth fun s => O m (substArray κ p m s)

namespace IsStrictMap

variable [T2Space M'] [IsManifold (𝓡 n') ∞ M'] {T : LInfinityTheory n M}
  {T' : LInfinityTheory n' M'} {κ : M' → M}
  {p : Fin T'.bundle.size → Option (Fin T.bundle.size)} (h : IsStrictMap T T' κ p) {k l m : ℕ}
include h

/-- The map commutes with a bracket in the first places. -/
theorem substArray_applyFirst {s : Kernel T.bundle (k + l)} (hs : IsSmoothKernel s) :
    substArray κ p (1 + l) (applyFirst (T.bracket k) s) =
      applyFirst (T'.bracket k) (substArray κ p (k + l) s) := by
  have hcomp : ∀ {a b : ℕ} (x : Fin a → M') (z : Fin b → M'),
      κ ∘ Fin.append x z = Fin.append (κ ∘ x) (κ ∘ z) := fun x z => funext fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  funext y γ
  obtain ⟨α, hα⟩ | ⟨i, hi⟩ := exists_word_or p (γ ∘ Fin.natAdd 1)
  · let t : Kernel T.bundle k := fun x α' =>
      s (Fin.append x (κ ∘ y ∘ Fin.natAdd 1)) (Fin.append α' α)
    have ht : IsSmoothKernel t := contMDiff_pi_space.2 fun α' => (contMDiff_pi_space.1 hs _).comp
      (contMDiff_append.comp (contMDiff_id.prodMk contMDiff_const))
    have e : (fun x β => substArray κ p (k + l) s (Fin.append x (y ∘ Fin.natAdd 1))
        (Fin.append β (γ ∘ Fin.natAdd 1))) = substArray κ p k t := by
      funext x β
      obtain ⟨α', hα'⟩ | ⟨i, hi⟩ := exists_word_or p β
      · rw [substArray_eq _ _ hα', substArray_eq (α := Fin.append α' α), hcomp]
        refine fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i
        · simpa using hα' i
        · simpa using hα i
      · rw [substArray_eq_zero _ _ hi, substArray_eq_zero (i := Fin.castAdd l i)]
        simpa using hi
    rw [applyFirst, e, h.bracket_substArray k t ht]
    cases hb : p (γ (Fin.castAdd l 0)) with
    | none => rw [substArray_eq_zero _ _ hb, Option.elim_none]
    | some a =>
      rw [substArray_eq (α := Fin.append ![a] α)]
      · simp [applyFirst, t, Function.comp_def]
      · refine fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i
        · obtain rfl := Subsingleton.elim i 0
          simpa using hb
        · simpa using hα i
  · rw [substArray_eq_zero (i := Fin.natAdd 1 i) _ _ hi, applyFirst]
    have e : (fun x β => substArray κ p (k + l) s (Fin.append x (y ∘ Fin.natAdd 1))
        (Fin.append β (γ ∘ Fin.natAdd 1))) = (0 : Kernel T'.bundle k) := by
      funext x β
      rw [substArray_eq_zero (i := Fin.natAdd k i)]
      · rfl
      · simpa using hi
    have h0 := (T'.isInsertion_bracket k).map_smul 0 (isSmoothKernel_zero (E := T'.bundle) (k := k))
    rw [zero_smul, zero_smul] at h0
    rw [e, h0]
    rfl

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- **Observables of the second theory are observables of the first.** -/
theorem substJet_mem {U : Set M'} {V : Set M} (hκ : MapsTo κ U V) {d : ℤ} {O : Jet T'.bundle}
    (hO : IsClassicalObservable U d O) : IsClassicalObservable V d (substJet κ p O) :=
  isClassicalObservable_comp
    (fun m => isLocalArrayMap_substArray h.proj_eq h.proj_eq' h.contMDiff p m)
    (fun m y hy i _ => hκ (hy i trivial)) (fun m π s _ => substArray_reindex h.degree_eq π s)
    (fun m s _ β h0 y => by
      obtain ⟨α, hα⟩ | ⟨i, hi⟩ := exists_word_or p β
      · rw [substArray_eq _ _ hα]
        exact h0 α (Finset.sum_congr rfl fun i _ => (h.degree_eq _ _ (hα i)).symm) _
      · exact substArray_eq_zero _ _ hi) hO

/-- **The differentials agree.** -/
theorem ceDifferential_substJet (O : Jet T'.bundle) :
    T.ceDifferential (substJet κ p O) = substJet κ p (T'.ceDifferential O) := by
  funext m w
  by_cases hw : IsSmoothKernel w
  swap
  · rw [LInfinityTheory.ceDifferential, substJet, onSmooth_of_not _ hw, onSmooth_of_not _ hw]
  have hA := fun m => (isLocalArrayMap_substArray h.proj_eq h.proj_eq' h.contMDiff p m)
  rw [T.ceDifferential_apply _ hw, substJet, onSmooth_apply _ hw,
    T'.ceDifferential_apply _ ((hA m).isSmoothKernel hw)]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun π _ => ?_
  have h1 := (hw.parity.castKernel (Finset.mem_antidiagonal.mp q.2).symm).reindex π
  rw [substJet, onSmooth_apply _ (T.isSmoothKernel_ceArray _ π hw), LInfinityTheory.ceArray,
    h.substArray_applyFirst h1, substArray_reindex h.degree_eq, substArray_castKernel,
    substArray_parity h.degree_eq]
  rfl

end IsStrictMap

end BVTheory
