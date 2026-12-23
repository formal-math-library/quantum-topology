/-
Local linear maps of arrays and their transposes on functionals.
-/
import Canon.Lemmas.FieldTheory.BV.Convenient.CommonSupport
import Canon.Lemmas.FieldTheory.BV.Convenient.SectionPairing

/-!
# Functionals composed with local maps of arrays

A linear map from arrays on one power of a manifold to arrays on another, whose values near a point
`y` depend only on the argument near `κ y`, turns functionals with compact support into such
functionals: translations of the arguments, derivatives and insertions of a fixed section are of
this kind.

## Main definitions

* `BVTheory.IsLocalArrayMap`: such maps.

## Main results

* `BVTheory.IsLocalArrayMap.comp_spec`: the composite with a functional is one.
* `BVTheory.isClassicalObservable_comp`: composition with local maps keeps observables.
* `BVTheory.isScalarlyBoundedMap_comp`: it is bounded on them.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

universe u v

namespace BVTheory

variable {n n' : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {M' : Type v} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin n')) M']
  {E : FieldBundle n M} {E' : FieldBundle n' M'} {k l : ℕ}

/-- `A` takes smooth arrays on `M^k` to smooth arrays on `M'^l`, linearly, smoothly in families and
compatibly with the projection to the fields, and its value near `y` depends only on the argument
near `κ y`. -/
structure IsLocalArrayMap (A : Kernel E k → Kernel E' l) (κ : (Fin l → M') → Fin k → M) : Prop where
  continuous : Continuous κ
  map_add : ∀ s t, IsSmoothKernel s → IsSmoothKernel t → A (s + t) = A s + A t
  map_smul : ∀ (c : ℝ) s, IsSmoothKernel s → A (c • s) = c • A s
  congr : ∀ s t, IsSmoothKernel s → IsSmoothKernel t → ∀ y, s =ᶠ[𝓝 (κ y)] t → A s =ᶠ[𝓝 y] A t
  projectKernel : ∀ s, IsSmoothKernel s → A (E.projectKernel s) = E'.projectKernel (A s)
  family : ∀ (m : ℕ) (σ : EuclideanSpace ℝ (Fin m) → Kernel E k),
    ContMDiff ((𝓡 m).prod (powModel n k)) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞
      (fun p : EuclideanSpace ℝ (Fin m) × (Fin k → M) => σ p.1 p.2) →
    ContMDiff ((𝓡 m).prod (powModel n' l)) 𝓘(ℝ, (Fin l → Fin E'.size) → ℝ) ∞
      fun p : EuclideanSpace ℝ (Fin m) × (Fin l → M') => A (σ p.1) p.2

variable {A : Kernel E k → Kernel E' l} {κ : (Fin l → M') → Fin k → M}

/-- Smooth arrays go to smooth arrays. -/
theorem IsLocalArrayMap.isSmoothKernel (hA : IsLocalArrayMap A κ) {s : Kernel E k}
    (hs : IsSmoothKernel s) : IsSmoothKernel (A s) :=
  (hA.family 0 (fun _ => s) (hs.comp contMDiff_snd)).comp
    ((contMDiff_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk contMDiff_id)

/-- **The composite of a functional with a local map** is a functional, with support over that of
the given one. -/
theorem IsLocalArrayMap.comp_spec [IsManifold (𝓡 n) ∞ M] [T2Space M] [IsManifold (𝓡 n') ∞ M']
    [T2Space M'] (hA : IsLocalArrayMap A κ) {F : Functional E' l} (hF : IsDistribution F)
    (hFc : IsCompact (distSupport F)) :
    IsDistribution (onSmooth fun s => F (A s)) ∧
      distSupport (onSmooth fun s => F (A s)) ⊆ κ '' distSupport F := by
  have hadm : ∀ {s : Kernel E k}, IsSmoothKernel s → IsAdmissible F (A s) := fun hs =>
    (isAdmissible_iff hFc).2 (hA.isSmoothKernel hs)
  refine isDistribution_of_localised (hFc.image hA.continuous) (fun s t hs ht => ?_)
    (fun c s hs => ?_) (fun s hs => onSmooth_of_not _ hs) (fun φ hφ h1 s hs => ?_)
    (fun s hs => ?_) fun m σ hσ => ?_
  · rw [onSmooth_apply _ (hs.add ht), onSmooth_apply _ hs, onSmooth_apply _ ht,
      hA.map_add _ _ hs ht, hF.map_add _ _ (hadm hs) (hadm ht)]
  · rw [onSmooth_apply _ (hs.const_smul c), onSmooth_apply _ hs, hA.map_smul c _ hs,
      hF.map_smul c _ (hadm hs)]
  · rw [onSmooth_apply _ (hs.mul_fun hφ), onSmooth_apply _ hs]
    refine hF.apply_congr hFc (hA.isSmoothKernel (hs.mul_fun hφ)) (hA.isSmoothKernel hs)
      fun y hy => hA.congr _ _ (hs.mul_fun hφ) hs y ?_
    filter_upwards [h1 _ ⟨y, hy, rfl⟩] with x hx
    simp [hx]
  · rw [onSmooth_apply _ hs.projectKernel, onSmooth_apply _ hs, hA.projectKernel _ hs,
      hF.apply_projectKernel _ (hadm hs)]
  · have hσ' : ∀ t, IsSmoothKernel (σ t) := fun t => hσ.comp (contMDiff_const.prodMk contMDiff_id)
    simp only [onSmooth_apply _ (hσ' _)]
    exact hF.contDiff_family m _ (hA.family m σ hσ)
      fun t₀ => ⟨univ, Filter.univ_mem, _, hFc, fun _ _ => inter_subset_right⟩

/-- **Composition with local maps that respect permutations and degrees keeps observables.** -/
theorem isClassicalObservable_comp [IsManifold (𝓡 n) ∞ M] [T2Space M] [IsManifold (𝓡 n') ∞ M']
    [T2Space M'] {U : Set M'} {V : Set M} {d : ℤ} {A : ∀ m, Kernel E m → Kernel E' m}
    {κ : ∀ m, (Fin m → M') → Fin m → M} (hA : ∀ m, IsLocalArrayMap (A m) (κ m))
    (hκ : ∀ m, MapsTo (κ m) (univ.pi fun _ => U) (univ.pi fun _ => V))
    (hre : ∀ m (π : Equiv.Perm (Fin m)) s, IsSmoothKernel s →
      A m (reindex π s) = reindex π (A m s))
    (hdeg : ∀ m s, IsSmoothKernel s → ∀ α, (∀ β, E.wordDegree β = E'.wordDegree α →
      ∀ x, s x β = 0) → ∀ x, A m s x α = 0)
    {O : Jet E'} (hO : IsClassicalObservable U d O) :
    IsClassicalObservable V d fun m => onSmooth fun s => O m (A m s) := by
  have hc := fun m => (hO.hasCompactSupportIn m).isCompact_distSupport
  have h := fun m => (hA m).comp_spec (hO.isDistribution m) (hc m)
  refine ⟨fun m => (h m).1, fun m π s hs => ?_, fun m s hs h0 => ?_, fun m => ?_⟩
  · rw [onSmooth_apply _ (hs.1.reindex π), onSmooth_apply _ hs.1, hre m π s hs.1,
      (hO.isSymmetric m).apply_reindex (hO.isDistribution m) (hc m) π ((hA m).isSmoothKernel hs.1)]
  · rw [onSmooth_apply _ hs.1]
    exact (hO.isOfDegree m).apply_eq_zero (hO.isDistribution m) (hc m)
      ((hA m).isSmoothKernel hs.1) fun x α hα => hdeg m s hs.1 α (fun β hβ x => h0 x β (hβ ▸ hα)) x
  · have hK := (hc m).image (hA m).continuous
    exact hasCompactSupportIn_iff.2 ⟨hK.of_isClosed_subset (isClosed_distSupport _) (h m).2,
      (h m).2.trans (image_subset_iff.2 fun y hy =>
        hκ m ((hO.hasCompactSupportIn m).distSupport_subset hy))⟩

/-- **Composition with local maps is bounded** on the observables. -/
theorem isScalarlyBoundedMap_comp [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M]
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (d : ℤ) {f : ℕ → ℕ}
    {A : ∀ m, Kernel E m → Kernel E (f m)} {κ : ∀ m, (Fin (f m) → M) → Fin m → M}
    (hA : ∀ m, IsLocalArrayMap (A m) (κ m))
    (hκ : ∀ m, MapsTo (κ m) (univ.pi fun _ => U) (univ.pi fun _ => V)) :
    IsScalarlyBoundedMap (observableValue U) (observableValue V)
      {O : Jet E | IsClassicalObservable U d O}
      fun O m => onSmooth fun s => O (f m) (A m s) := by
  intro B hBS hbd a
  obtain ⟨C, hCU, hC, hsupp⟩ := exists_common_support hU (fun O hO => hBS hO) hbd (f a.degree)
  obtain ⟨w, hw, hrep⟩ := exists_representative hV a
    ((isCompact_univ_pi fun _ => hC).image (hA a.degree).continuous)
    (image_subset_iff.2 fun y hy => hκ _ (pi_mono (fun _ _ => hCU) hy))
  obtain ⟨c, hc⟩ := exists_bound_of_isScalarlyBounded hU (fun O hO => hBS hO) hbd
    ((hA a.degree).isSmoothKernel hw)
  refine ⟨c, ?_⟩
  rintro _ ⟨O, hO, rfl⟩
  obtain ⟨h1, h2⟩ := (hA a.degree).comp_spec ((hBS hO).isDistribution _)
    ((hBS hO).hasCompactSupportIn _).isCompact_distSupport
  rw [hrep _ h1 (h2.trans (image_mono (hsupp O hO)))]
  exact (congrArg abs (onSmooth_apply _ hw)).trans_le (hc O hO)

end BVTheory
