/-
The Seiberg-Witten count as a sum over the moduli space of monopoles.
-/
import Canon.Lemmas.SeibergWitten.Reduction.GaugeInvariance

/-!
# The Seiberg-Witten count as a sum over the moduli space

On a closed three-manifold the monopoles of a perturbation `η`, modulo gauge equivalence, form the
moduli space.  A perturbation off the wall is suitable when this space is finite and its points are
irreducible and non-degenerate, and then the count is the sum of the signs of its points.

## Main definitions

* `Checks.SeibergWittenValues.ModuliSpace`: the monopoles modulo gauge equivalence.
* `Checks.SeibergWittenValues.ModuliSpace.sign`: the sign of a point.

## Main results

* `Checks.SeibergWittenValues.isSuitable_iff`: suitable perturbations.
* `Checks.SeibergWittenValues.isMonopoleCount_iff`: the count.
-/

open Set MeasureTheory Manifold Module SeibergWitten
open scoped Manifold ContDiff

noncomputable section

namespace Checks.SeibergWittenValues

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

variable (he u η) in
/-- The moduli space of `η`-monopoles: the monopoles modulo gauge equivalence. -/
def ModuliSpace : Type _ :=
  Quot fun c c' : {c : Configuration he // IsMonopole he u η c} => GaugeEquivalent he u c c'

/-- The point of the moduli space of a monopole. -/
def ModuliSpace.mk {c : Configuration he} (hc : IsMonopole he u η c) : ModuliSpace he u η :=
  Quot.mk _ ⟨c, hc⟩

variable [T2Space M] [CompactSpace M]

/-- The sign of a point of the moduli space, which all its monopoles have. -/
def ModuliSpace.sign (hE : finrank ℝ E = 3) : ModuliSpace he u η → ℤ :=
  Quot.lift (fun c => monopoleSign he u c.1) fun _ _ h => (h.monopoleSign_eq hE).symm

/-- Two monopoles give one point of the moduli space exactly when they are gauge equivalent. -/
theorem ModuliSpace.mk_eq_mk_iff (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {c c' : Configuration he} (hc : IsMonopole he u η c) (hc' : IsMonopole he u η c') :
    ModuliSpace.mk hc = ModuliSpace.mk hc' ↔ GaugeEquivalent he u c c' := by
  let s : Setoid {c : Configuration he // IsMonopole he u η c} :=
    ⟨fun c c' => GaugeEquivalent he u c.1 c'.1,
      ⟨fun c => gaugeEquivalent_refl_of_compactSpace hu c.1, fun h => GaugeEquivalent.symm h,
        fun h h' => GaugeEquivalent.trans hE h h'⟩⟩
  exact Quotient.eq (r := s) (x := ⟨c, hc⟩) (y := ⟨c', hc'⟩)

/-- A finite set of monopoles that represents every gauge equivalence class once is the moduli
space. -/
theorem exists_equiv_moduliSpace (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {R : Finset (Configuration he)} (hR : ∀ r ∈ R, IsMonopole he u η r)
    (hRu : ∀ c : Configuration he, IsMonopole he u η c →
      ∃! r, r ∈ R ∧ GaugeEquivalent he u c r) :
    ∃ f : R ≃ ModuliSpace he u η, ∀ r : R, (f r).sign hE = monopoleSign he u r := by
  refine ⟨Equiv.ofBijective (fun r => ModuliSpace.mk (hR r r.2)) ⟨fun r r' h => ?_, fun q => ?_⟩,
    fun _ => rfl⟩
  · exact Subtype.ext ((hRu r (hR r r.2)).unique
      ⟨r.2, gaugeEquivalent_refl_of_compactSpace hu r.1⟩
      ⟨r'.2, (ModuliSpace.mk_eq_mk_iff hE hu _ _).1 h⟩)
  · obtain ⟨⟨c, hc⟩, rfl⟩ := Quot.exists_rep q
    obtain ⟨r, ⟨hr, hcr⟩, -⟩ := hRu c hc
    exact ⟨⟨r, hr⟩, ((ModuliSpace.mk_eq_mk_iff hE hu hc (hR r hr)).2 hcr).symm⟩

/-- **Suitable perturbations.**  A restricted perturbation is suitable exactly when its moduli space
is finite and its points are irreducible and non-degenerate. -/
theorem isSuitable_iff (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {k : ℕ} : IsSuitable he u k η ↔ η ∈ restrictedPerturbations he u k ∧
      Finite (ModuliSpace he u η) ∧ ∀ c : Configuration he, IsMonopole he u η c →
        IsIrreducible he u c ∧ IsNondegenerate he u η c := by
  constructor
  · intro h
    obtain ⟨R, hR, hRu⟩ := h.exists_representatives hE
    obtain ⟨f, -⟩ := exists_equiv_moduliSpace hE hu hR hRu
    exact ⟨h.1, Finite.of_equiv _ f, h.2.1⟩
  · rintro ⟨h1, h2, h3⟩
    classical
    cases nonempty_fintype (ModuliSpace he u η)
    refine ⟨h1, h3, ⟨Finset.univ.image fun q : ModuliSpace he u η => (Quot.out q).1, fun c hc =>
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (ModuliSpace.mk hc)), ?_⟩⟩, hu⟩
    exact (ModuliSpace.mk_eq_mk_iff hE hu hc (Quot.out (ModuliSpace.mk hc)).2).1
      (Quot.out_eq (ModuliSpace.mk hc)).symm

/-- **The count** of a suitable perturbation is the sum of the signs of the points of its moduli
space. -/
theorem isMonopoleCount_iff (hE : finrank ℝ E = 3) {k : ℕ} (h : IsSuitable he u k η) {n : ℤ} :
    IsMonopoleCount he u η n ↔ n = ∑ᶠ q : ModuliSpace he u η, q.sign hE := by
  obtain ⟨R, hR, hRu⟩ := h.exists_representatives hE
  obtain ⟨f, hf⟩ := exists_equiv_moduliSpace hE h.2.2.2 hR hRu
  rw [isMonopoleCount_iff_eq_sum h.2.2.2 (fun _ _ _ _ hc => (hc.monopoleSign_eq hE).symm) hR hRu,
    ← finsum_comp_equiv f, finsum_eq_sum_of_fintype]
  simp only [hf]
  rw [Finset.sum_coe_sort R (monopoleSign he u)]

end Checks.SeibergWittenValues
