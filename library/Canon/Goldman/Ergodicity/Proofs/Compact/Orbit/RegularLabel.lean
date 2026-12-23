/-
The tuples of regular values met by an open set of pairs: open, invariant and full over a label.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.ConullTuples
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.CriticalNull
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.CrossTuples

/-!
# Regular tuples over a label

Fix the product `k` of the lifted commutators.  The tuples all of whose entries, the last one
included, are regular values and values of a given open set of pairs fixing only central vectors
form an open set.  It is invariant under conjugation when the set of pairs is, and if that set
is conull then almost every class over `k` has its tuple there and all its handles in the set.

## Main results

* `Goldman.CompactErgodicity.Orbit.isOpen_image_of_forall_fixed_mem_center`
* `Goldman.CompactErgodicity.Orbit.exists_regularLabel`
-/

open Filter Function MeasureTheory Module Set LieGroup LieGroup.ChartCalculus
open CharacterVariety (HomConj)
open scoped Manifold ContDiff Topology commutatorElement Matrix.Norms.L2Operator

noncomputable section

universe u

namespace Goldman.CompactErgodicity.Orbit

/-- An element of a discrete kernel of a homomorphism of a connected group is central. -/
theorem commute_of_map_eq_one {G P : Type*} [Group G] [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [ConnectedSpace P] {j : P →* G} [DiscreteTopology j.ker] {k : P}
    (hk : j k = 1) (h : P) : h * k * h⁻¹ = k := by
  have hf : Continuous fun y : P =>
      (⟨y * k * y⁻¹, (MonoidHom.normal_ker j).conj_mem _ (MonoidHom.mem_ker.2 hk) y⟩ : j.ker) :=
    ((continuous_id.mul continuous_const).mul continuous_inv).subtype_mk _
  simpa using congrArg Subtype.val
    (PreconnectedSpace.constant (α := P) inferInstance hf (x := h) (y := 1))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]

variable {Bc : E →L[ℝ] E →L[ℝ] ℝ}
  (hB : ∀ (h : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) h a) (chartAd 𝓘(ℝ, E) h b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
  {N : ℕ} {ι : G →* Matrix (Fin N) (Fin N) ℂ} (hι : Continuous ι) (hinj : Injective ι)
  {P : Type*} [TopologicalSpace P] {p : P → G ⧸ Subgroup.center G} (hp : IsCoveringMap p)
  {c : G → G → P} (hc : Continuous fun x : G × G => c x.1 x.2)
  (hpc : ∀ a b, p (c a b) = ((⁅a, b⁆ : G) : G ⧸ Subgroup.center G))

include hB hsym hpos hι hinj hp hc hpc in
/-- The values of an open set of pairs fixing only central vectors form an open set. -/
theorem isOpen_image_of_forall_fixed_mem_center {O : Set (G × G)} (hO : IsOpen O)
    (hirr : ∀ a b, (a, b) ∈ O → ∀ x, chartAd 𝓘(ℝ, E) a x = x → chartAd 𝓘(ℝ, E) b x = x →
      x ∈ centerSubmodule 𝓘(ℝ, E) G) :
    IsOpen ((fun q : G × G => c q.1 q.2) '' O) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨ex, hex, hexs, hex0, -⟩ := exists_smooth_exponential (E := E) hι hinj
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨⟨a, b⟩, hab, rfl⟩
  exact commutatorLift_image_mem_nhds hι hinj hex hexs hex0 Bc hB hsym hpos hp hc hpc
    (hirr a b hab) (hO.mem_nhds hab)

variable {π : Type} [Group π] {n : ℕ} (e : π ≃* SurfaceGroup (n + 1))
  (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) (hBc : ∀ X Y, Bc X Y = B X Y)
  {z : π × π →₀ ℤ}
  (hcyc : ∀ h : π → ℝ, ∑ ab ∈ z.support, (z ab : ℝ) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0)
  {U : Set (π →* G)} (hUW : U ⊆ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π)
  (hUo : IsOpen[homTopology π G] U)
  {ν : letI : TopologicalSpace (HomConj π G) := homConjTopology π G
    @Measure (HomConj π G) (borel (HomConj π G))}
  (hν : IsLiouvilleMeasure 𝓘(ℝ, E) B z U ν)
  {r : ℝ} (hr : r ≠ 0)
  (hval : ∀ f : π → π → ℝ, (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
    ∑ ab ∈ z.support, (z ab : ℝ) * f ab.1 ab.2 =
      r * Goldman.handleSum (surfaceA (n + 1)) (surfaceB (n + 1)) fun a b =>
        f (e.symm a) (e.symm b))
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

include hBc hB hsym hpos hι hinj hcyc hUW hUo hν hr hval in
/-- **Regular tuples over a label.**  For an open, invariant, conull set `O` of pairs fixing only
central vectors there is an open set `R` of tuples, invariant under conjugation when `k` lies in
the kernel of `j`, over each entry of which all pairs fix only central vectors and some pair is in
`O`; almost every class over `k` lies over `R` with all handles in `O`. -/
theorem exists_regularLabel (hn : 1 ≤ n) {P : Type*} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [T2Space P] [ConnectedSpace P] {p : P →* G ⧸ Subgroup.center G}
    (hp : IsCoveringMap p) {j : P →* G} [DiscreteTopology j.ker]
    (hjp : ∀ x, ((j x : G) : G ⧸ Subgroup.center G) = p x) {c : G → G → P}
    (hc : Continuous fun x : G × G => c x.1 x.2) (hcomm : ∀ a b, j (c a b) = ⁅a, b⁆)
    (hcconj : ∀ (h : P) (h' : G), p h = h' → ∀ a b,
      c (h' * a * h'⁻¹) (h' * b * h'⁻¹) = h * c a b * h⁻¹)
    (k : P) {O : Set (G × G)} (hO : IsOpen O) (hOnull : μ.prod μ Oᶜ = 0)
    (hOinv : ∀ a b K, (a, b) ∈ O → (K * a * K⁻¹, K * b * K⁻¹) ∈ O)
    (hirr : ∀ a b, (a, b) ∈ O → ∀ x, chartAd 𝓘(ℝ, E) a x = x → chartAd 𝓘(ℝ, E) b x = x →
      x ∈ centerSubmodule 𝓘(ℝ, E) G) :
    ∃ R : Set (Fin n → P), IsOpen R ∧
      (j k = 1 → ∀ M ∈ R, ∀ h, (fun i => h * M i * h⁻¹) ∈ R) ∧
      (∀ M ∈ R, ∀ i : Fin (n + 1), ∀ y, y = (Fin.snoc M ((List.ofFn M).prod⁻¹ * k) :
          Fin (n + 1) → P) i →
        (∀ a b, c a b = y → ∀ x, chartAd 𝓘(ℝ, E) a x = x → chartAd 𝓘(ℝ, E) b x = x →
          x ∈ centerSubmodule 𝓘(ℝ, E) G) ∧ ∃ a b, (a, b) ∈ O ∧ c a b = y) ∧
      ν (HomConj.mk '' {φ ∈ {φ : π →* G |
          (List.ofFn fun i => c (genValues e φ (.inl i)) (genValues e φ (.inr i))).prod = k} |
        (fun i : Fin n =>
            c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))) ∉ R ∨
          ∃ i, (genValues e φ (.inl i), genValues e φ (.inr i)) ∉ O}) = 0 := by
  let _ := homConjTopology π G
  let ext : (Fin n → P) → Fin (n + 1) → P := fun M => Fin.snoc M ((List.ofFn M).prod⁻¹ * k)
  have hext : Continuous ext := by
    refine Continuous.finSnoc (A := fun _ : Fin (n + 1) => P) continuous_id ?_
    simp only [List.ofFn_eq_map]
    exact (continuous_list_prod _ fun i _ => continuous_apply i).inv.mul continuous_const
  let Y : Set P := {y | ∀ a b, c a b = y → ∀ x, chartAd 𝓘(ℝ, E) a x = x →
    chartAd 𝓘(ℝ, E) b x = x → x ∈ centerSubmodule 𝓘(ℝ, E) G} ∩ (fun q : G × G => c q.1 q.2) '' O
  have hY : IsOpen Y := (isOpen_setOf_regularValue hc).inter
    (isOpen_image_of_forall_fixed_mem_center hB hsym hpos hι hinj hp hc
      (fun a b => by rw [← hjp, hcomm]) hO hirr)
  have hconj : ∀ y ∈ Y, ∀ h, h * y * h⁻¹ ∈ Y := by
    rintro _ ⟨hreg, ⟨a, b⟩, hab, rfl⟩ h
    refine ⟨fun a' b' h' x ha hb => mem_center_of_conj_fixed (a := (j h)⁻¹ * a' * j h)
      (b := (j h)⁻¹ * b' * j h) (hreg _ _ ?_) (j h) (x := x) (by simpa [mul_assoc] using ha)
      (by simpa [mul_assoc] using hb), _, hOinv a b (j h) hab, hcconj h _ (hjp h).symm a b⟩
    have h1 := hcconj h⁻¹ (j h)⁻¹ (by rw [← map_inv, hjp]) a' b'
    rw [inv_inv, h', inv_inv] at h1
    rw [h1]
    group
  refine ⟨ext ⁻¹' univ.pi fun _ => Y, (isOpen_set_pi finite_univ fun _ _ => hY).preimage hext,
    fun hk M hM h i _ => ?_, fun M hM i y hy => ?_, ?_⟩
  · convert hconj _ (hM i (mem_univ i)) h using 1
    have hprod : (List.ofFn fun i => h * M i * h⁻¹).prod = h * (List.ofFn M).prod * h⁻¹ := by
      have := map_list_prod (MulAut.conj h).toMonoidHom (List.ofFn M)
      simpa [List.map_ofFn, Function.comp_def] using this.symm
    induction i using Fin.lastCases with
    | cast i => simp [ext]
    | last =>
      simp only [ext, Fin.snoc_last, hprod]
      conv_lhs => rw [← commute_of_map_eq_one hk h]
      group
  · obtain ⟨hreg, ⟨a, b⟩, hab, habc⟩ := hM i (mem_univ i)
    exact ⟨fun a' b' h' => hreg a' b' (h'.trans hy), a, b, hab, habc.trans hy.symm⟩
  refine measure_mono_null (image_mono ?_) (image_union .. ▸ measure_union_null
    (measure_exists_handle_notMem_eq_zero e B hBc hB hsym hpos hcyc hUW hUo hν hr hval μ hOnull
      hOinv (by omega))
    (measure_exists_not_regularValue_eq_zero e B hBc hB hsym hpos hcyc hUW hUo hν hr hval
      (by omega) (c := c) hcomm))
  rintro φ ⟨hφk, hbad⟩
  by_contra hne
  simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_not] at hne
  obtain ⟨hOall, hregall⟩ := hne
  refine hbad.elim (fun h => h fun i _ => ?_) fun ⟨i, hi⟩ => hi (hOall i)
  show ext _ i ∈ Y
  rw [show ext _ i = _ from congrFun ((prod_eq_and_init_eq_iff k).1 ⟨hφk, rfl⟩).symm i]
  exact ⟨hregall i, _, hOall i, rfl⟩

end Goldman.CompactErgodicity.Orbit
