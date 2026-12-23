/-
Removing components that bound discs from a framed link without crossings, framed along fibres.
-/
import Canon.Lemmas.Export.Skein.VerticalBands
import Canon.Lemmas.Skein.Fibred.SectionedBasis

/-!
# Removing trivial components of a link without crossings

Let `p : M → F` be a fibred map with a smooth section.  The diagram map is injective on the skein
module, and it sends a framed link without crossings which is framed along the fibres exactly to
the class of its shadow diagram.  Hence the class of such a link is `(-A² - A⁻²)ᵏ` times that of
a link of the same kind whose shadow lacks `k` components bounding smooth discs.

## Main results

* `Export.exists_injective_linearMap_shadow`: the diagram map is injective.
* `Export.linearMap_mk_eq_of_vertical`: its value on links framed along the fibres.
* `Export.loopSkein_mk_eq_pow_smul`: removing components bounding discs from a diagram.
* `Export.skeinModule_mk_eq_pow_smul`: removing them from a framed link.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Export

open Skein Skein.Fibred Skein.SurfaceDiagram Surface

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- Removing from a diagram without crossings a set of trivial loops multiplies its class by one
loop value for each of them. -/
theorem loopSkein_mk_eq_pow_smul {T : Set F → Prop} {B : Set F} (R : Type*) [CommRing R] (A : Rˣ)
    {D D' : SurfaceDiagram B} (hD : D.crossings = ∅) {S : Set (Set F)} (hS : S ⊆ loops T D)
    (hD' : D'.carrier = D.carrier \ ⋃₀ S) (hm : D'.mark = D.mark) :
    LoopSkein.mk T R A D =
      (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) ^ S.ncard •
        LoopSkein.mk T R A D' := by
  have hSc : ∀ C ∈ S, ∃ p ∈ D.carrier, C = connectedComponentIn D.carrier p := fun C hC =>
    exists_eq_connectedComponentIn_of_mem_loops T D C (hS hC)
  have hD'0 : D'.crossings = ∅ := by
    rw [crossings_eq_of_carrier_eq_diff_sUnion hSc (fun C hC => by
      rw [hD]; exact disjoint_empty _) hD' hm, hD]
  have hloops : loops T D' = loops T D \ S := by
    ext C
    constructor
    · rintro ⟨q, hq, rfl, hT, -⟩
      rw [hD'] at hq
      have hC : connectedComponentIn D'.carrier q = connectedComponentIn D.carrier q := by
        rw [hD', connectedComponentIn_diff_sUnion hSc hq]
      rw [hC] at hT ⊢
      exact ⟨⟨q, hq.1, rfl, hT, hD ▸ disjoint_empty _⟩,
        fun hCS => hq.2 ⟨_, hCS, mem_connectedComponentIn hq.1⟩⟩
    · rintro ⟨⟨q, hq, rfl, hT, -⟩, hCS⟩
      have hq' : q ∈ D.carrier \ ⋃₀ S := by
        refine ⟨hq, ?_⟩
        rintro ⟨C, hC, hqC⟩
        obtain ⟨r, -, rfl⟩ := hSc C hC
        exact hCS (connectedComponentIn_eq hqC ▸ hC)
      refine ⟨q, hD'.symm ▸ hq', ?_, hT, hD'0 ▸ disjoint_empty _⟩
      rw [hD', connectedComponentIn_diff_sUnion hSc hq']
  have hstrip : strip T D' = strip T D := by
    refine ext' ?_ ?_
    · rw [carrier_strip, carrier_strip, hD', hloops, sdiff_sdiff, ← sUnion_union,
        union_sdiff_cancel hS]
    · rw [mark_strip, mark_strip, hm]
  have hfin := finite_loops T D
  have hncard : (loops T D).ncard = S.ncard + (loops T D').ncard := by
    rw [hloops, add_comm, ncard_sdiff_add_ncard_of_subset hS hfin]
  rw [LoopSkein.mk_eq_pow_smul_strip T R A _ D hD rfl,
    LoopSkein.mk_eq_pow_smul_strip T R A _ D' hD'0 rfl, smul_smul, ← pow_add, hncard, hstrip]

variable [T2Space F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M} {p : M → F}
  {s : F → M} {R : Type*} [CommRing R] {A : Rˣ}

/-- **The diagram map of a fibred map with a section is injective.** -/
theorem exists_injective_linearMap_shadow (hE : Module.finrank ℝ E = 3)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hfib : IsFibred o p) :
    ∃ Φ : SkeinModule o R A →ₗ[R] LoopSkein IsTrivialLoop R A (∅ : Set F),
      Function.Injective Φ ∧
      ∀ L, IsLinkValue R A IsTrivialLoop o p L (Φ (SkeinModule.mk o R A L)) := by
  classical
  have hp := isSmoothlyFibred_of_isSectioned hfib hps
  obtain ⟨Φ, hval, hΦ⟩ := exists_linearMap_shadow hp R A (T := IsTrivialLoop)
    fun C hC => Or.inl hC
  obtain ⟨b₀, hb₀⟩ := exists_basis_loopSkein_smoothMulticurveClass (F := F) R A
  have h : ∀ c : SmoothMulticurveClass F, ∃ L : FramedLink I M,
      ∃ C ∈ c, L.IsFramingOf (s '' C) := fun c => by
    obtain ⟨⟨C, hC⟩, rfl⟩ := Quot.exists_rep c
    obtain ⟨L, hL⟩ := exists_framedLink_isFramingOf hE hps hC
    exact ⟨L, C, ⟨hC, rfl⟩, hL⟩
  choose L C hC hL using h
  obtain ⟨b, hb⟩ := exists_basis_mk_of_isSectioned hE hps o hfib R A
    (fun c => ⟨C c, hC c, hL c⟩)
  have hv : ∀ c, ∃ k : ℤ, Φ (b c) = (((-(A ^ 3)) ^ k : Rˣ) : R) • b₀ c := fun c => by
    obtain ⟨hCm, hCc⟩ := hC c
    obtain ⟨D, k, hDC, hD0, hk⟩ := exists_surfaceDiagram_of_isSectioned hps o hfib hΦ (hL c)
    refine ⟨k, ?_⟩
    have h1 : IsSmoothMulticurve D.carrier := hDC.symm ▸ hCm
    rw [hb, hk, ← hb₀ D h1 hD0, ← hCc]
    congr 2
    exact congrArg _ (Subtype.ext hDC)
  choose k hk using hv
  refine ⟨Φ, fun x y hxy => ?_, hval⟩
  have hli : LinearIndependent R fun c => Φ (b c) := by
    simp only [hk]
    exact b₀.linearIndependent.units_smul fun c => (-(A ^ 3)) ^ k c
  exact LinearMap.injective_of_linearIndependent (by rw [b.span_eq]) hli hxy

/-- **The value of a link framed along the fibres.**  A framed link framed along the fibres
with regular shadow has the class of its shadow diagram. -/
theorem linearMap_mk_eq_of_vertical (hp : IsSmoothlyFibred o p)
    (hsm : ContMDiff I (𝓡∂ 2) ∞ p) {T : Set F → Prop} (hT : ∀ C, BoundsSmoothDisk C → T C)
    {Φ : SkeinModule o R A →ₗ[R] LoopSkein T R A (∅ : Set F)}
    (hΦ : ∀ L, IsLinkValue R A T o p L (Φ (SkeinModule.mk o R A L))) {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hreg : IsRegularOver o p (fun i s => b i (s, 0)) univ)
    (hv : ∀ i s, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => p (b i q)) (s, 0) ((0, 1) : ℝ × ℝ) = 0)
    {L : FramedLink I M} (hL : (L : Set M) = bandSet b) {D : SurfaceDiagram (∅ : Set F)}
    (hD : IsShadowDiagram o p (fun i s => b i (s, 0)) D) :
    Φ (SkeinModule.mk o R A L) = LoopSkein.mk T R A D := by
  obtain ⟨g, hreach, hg, hcore, h0⟩ := exists_reaches_of_vertical hp hsm hb hreg hv hL
  have hfun : (fun i s => g i (s, 0)) = fun i s => b i (s, 0) :=
    funext fun i => funext fun s => hcore i s
  have hvalue : IsValue R A T o p g (LoopSkein.mk T R A D) :=
    ⟨D, 0, hfun.symm ▸ hD, h0, by simp⟩
  exact IsLinkValue.unique hp hT (hΦ L) (hreach.isLinkValue hp hT hg hvalue)

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] [T2Space M] in
/-- The shadows of the cores of a link without crossings are the components of their union. -/
theorem connectedComponentIn_shadow (hfib : IsFibred o p) {n : ℕ} {c : Fin n → ℝ → M}
    (hc : IsCoreSystem I c) (h0 : crossingSet p c = ∅) (i : Fin n) (u : ℝ) :
    connectedComponentIn {y | ∃ j v, p (c j v) = y} (p (c i u)) =
      range fun v => p (c i v) := by
  have hcont : ∀ j, Continuous fun v => p (c j v) := fun j =>
    hfib.continuous_comp (hc.1 j).continuous (hc.2.2.2.2 j)
  have hclosed : ∀ j, IsClosed (range fun v => p (c j v)) := fun j =>
    (Function.Periodic.compact_of_continuous (c := (1 : ℝ))
      (fun v => congrArg p (hc.2.1 j v)) one_ne_zero (hcont j)).isClosed
  have hU : {y | ∃ j v, p (c j v) = y} =
      (range fun v => p (c i v)) ∪ ⋃ j ∈ ({i}ᶜ : Set (Fin n)), range fun v => p (c j v) := by
    ext y
    simp only [mem_ofPred_eq, mem_union, mem_range, mem_iUnion, mem_compl_iff, mem_singleton_iff,
      exists_prop]
    constructor
    · rintro ⟨j, v, hv⟩
      rcases eq_or_ne j i with rfl | hji
      exacts [Or.inl ⟨v, hv⟩, Or.inr ⟨j, hji, v, hv⟩]
    · rintro (⟨v, hv⟩ | ⟨j, -, v, hv⟩)
      exacts [⟨i, v, hv⟩, ⟨j, v, hv⟩]
  rw [hU]
  refine connectedComponentIn_union_left (isPreconnected_range (hcont i)) (hclosed i) ?_ ?_
    ⟨u, rfl⟩
  · exact (Set.toFinite _).isClosed_biUnion fun j _ => hclosed j
  · refine Set.disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨v, rfl⟩ := hy
    obtain ⟨j, hj, w, hw⟩ := mem_iUnion₂.1 hy'
    have : p (c i v) ∈ crossingSet p c := ⟨i, j, v, w, rfl, hw, fun h => hj h.1.symm⟩
    rw [h0] at this
    exact this

/-- **Removing components which bound discs.**  Let `L` and `L'` be framed along the fibres,
their cores having regular shadows without crossings, and let the shadow of `L'` be that of `L`
without the shadows of the components in `K`, each of which bounds a smooth disc.  Then the class
of `L` is the class of `L'` times one loop value for each component in `K`. -/
theorem skeinModule_mk_eq_pow_smul (hE : Module.finrank ℝ E = 3)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hfib : IsFibred o p)
    {n n' : ℕ} {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (hreg : IsRegularOver o p (fun i s => b i (s, 0)) univ)
    (h0 : crossingSet p (fun i s => b i (s, 0)) = ∅)
    (hreg' : IsRegularOver o p (fun i s => b' i (s, 0)) univ)
    (h0' : crossingSet p (fun i s => b' i (s, 0)) = ∅)
    (hv : ∀ i s, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => p (b i q)) (s, 0) ((0, 1) : ℝ × ℝ) = 0)
    (hv' : ∀ i s, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => p (b' i q)) (s, 0) ((0, 1) : ℝ × ℝ) = 0)
    {L L' : FramedLink I M} (hL : (L : Set M) = bandSet b) (hL' : (L' : Set M) = bandSet b')
    {K : Set (Fin n)} (hK : ∀ i ∈ K, BoundsSmoothDisk (range fun u => p (b i (u, 0))))
    (hsh : {y | ∃ i u, p (b' i (u, 0)) = y} = {y | ∃ i, i ∉ K ∧ ∃ u, p (b i (u, 0)) = y}) :
    SkeinModule.mk o R A L =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ K.ncard • SkeinModule.mk o R A L' := by
  have hp := isSmoothlyFibred_of_isSectioned hfib hps
  have hc := isCoreSystem_of_isBandFamily hb
  have hc' := isCoreSystem_of_isBandFamily hb'
  obtain ⟨D, hD⟩ := exists_isShadowDiagram hp hc hreg
  obtain ⟨D', hD'⟩ := exists_isShadowDiagram hp hc' hreg'
  have hD0 := hD.crossings_eq_empty hp hc hreg h0
  have hD'0 := hD'.crossings_eq_empty hp hc' hreg' h0'
  obtain ⟨Φ, hinj, hΦ⟩ := exists_injective_linearMap_shadow (R := R) (A := A) hE hps hfib
  have e := linearMap_mk_eq_of_vertical hp hps.contMDiff_proj (T := IsTrivialLoop)
    (fun C hC => Or.inl hC) hΦ hb hreg
    hv hL hD
  have e' := linearMap_mk_eq_of_vertical hp hps.contMDiff_proj (T := IsTrivialLoop)
    (fun C hC => Or.inl hC) hΦ hb' hreg'
    hv' hL' hD'
  refine hinj ?_
  rw [map_smul, e, e']
  set S : Set (Set F) := (fun i => range fun u => p (b i (u, 0))) '' K with hS
  have hdisj : ∀ i j u v, p (b i (u, 0)) = p (b j (v, 0)) → i = j := fun i j u v h => by
    by_contra hne
    have : p (b i (u, 0)) ∈ crossingSet p (fun i s => b i (s, 0)) :=
      ⟨i, j, u, v, rfl, h.symm, fun h' => hne h'.1⟩
    rw [h0] at this
    exact this
  have hSl : S ⊆ loops IsTrivialLoop D := by
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨p (b i (0, 0)), ?_, ?_, Or.inl (hK i hi), by rw [hD0]; exact disjoint_empty _⟩
    · rw [hD.1]; exact ⟨i, 0, rfl⟩
    · rw [hD.1]; exact (connectedComponentIn_shadow hfib hc h0 i 0).symm
  have hcar : D'.carrier = D.carrier \ ⋃₀ S := by
    rw [hD'.1, hD.1, hsh]
    ext y
    simp only [hS, mem_ofPred_eq, mem_sdiff, mem_sUnion, mem_image]
    constructor
    · rintro ⟨i, hi, u, rfl⟩
      refine ⟨⟨i, u, rfl⟩, ?_⟩
      rintro ⟨_, ⟨j, hj, rfl⟩, v, hv⟩
      exact hi (hdisj _ _ _ _ hv ▸ hj)
    · rintro ⟨⟨i, u, rfl⟩, hy⟩
      exact ⟨i, fun hi => hy ⟨_, ⟨i, hi, rfl⟩, u, rfl⟩, u, rfl⟩
  have hmark : D'.mark = D.mark := by
    funext y
    rw [D.mark_eq_false_of_notMem (by rw [hD0]; exact notMem_empty y),
      D'.mark_eq_false_of_notMem (by rw [hD'0]; exact notMem_empty y)]
  have hncard : S.ncard = K.ncard := by
    refine InjOn.ncard_image fun i _ j _ hij => ?_
    obtain ⟨v, hv⟩ := (Set.ext_iff.1 hij (p (b i (0, 0)))).1 ⟨0, rfl⟩
    exact hdisj _ _ _ _ hv.symm
  rw [loopSkein_mk_eq_pow_smul R A hD0 hSl hcar hmark, hncard]
  congr 2
  ring

end Export
