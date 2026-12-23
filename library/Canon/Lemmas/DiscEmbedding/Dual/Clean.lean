/-
Pushing all stray branches of a map off an immersed disc.
-/
import Canon.Lemmas.DiscEmbedding.Dual.Finger
import Canon.Lemmas.DiscEmbedding.Dual.RegularHomotopy

/-!
# Clearing an immersed disc of stray branches

Finitely many isolated points of a map over an immersed disc `q '' Z` are removed one after the
other by finger moves along segments. The segments avoid a closed set `G`, so the points over `G`
stay where they were, with the map unchanged near them, and no new point comes to lie over the
disc or over `G`.

## Main results

* `DiscEmbedding.exists_isImplantChain_clean`: the clearing.
-/

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
  {J : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [T2Space X]
  [LocallyCompactSpace X]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {q : E₁ × E₂ → M} {N Z : Set (E₁ × E₂)} {G : Set M} {s O : Set X}

/-- The segment from `(z, 0)` along `v` ends off `Z`, stays in `N`, has no other coincidences
with `Z` under `q` and misses `G`; and `Z` holds a neighbourhood of its start in the plane. -/
structure IsFingerPath (q : E₁ × E₂ → M) (N Z : Set (E₁ × E₂)) (G : Set M) (z v : E₁) : Prop where
  /-- The start lies inside `Z`. -/
  start_mem : ∀ᶠ w in 𝓝 z, ((w, 0) : E₁ × E₂) ∈ Z
  /-- The end lies off `Z`. -/
  end_notMem : ((z + v, 0) : E₁ × E₂) ∉ Z
  /-- The segment stays in `N`. -/
  mem : ∀ r ∈ Icc (0 : ℝ) 1, ((z + r • v, 0) : E₁ × E₂) ∈ N
  /-- The segment has no other coincidences with `Z`. -/
  coincidence : ∀ r ∈ Icc (0 : ℝ) 1, ∀ d ∈ Z, q d = q (z + r • v, 0) → d = (z + r • v, 0)
  /-- The segment misses `G`. -/
  notMem : ∀ r ∈ Icc (0 : ℝ) 1, q (z + r • v, 0) ∉ G

/-- One finger move removes one isolated point over the disc. -/
theorem exists_isImplantStep_finger (hN : IsOpen N)
    (hq : ∀ z ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, E₁ × E₂) I ∞ q z) (hZ : IsCompact Z) (hZN : Z ⊆ N)
    (hZplane : ∀ d ∈ Z, d.2 = 0) (hG : IsClosed G) (hO : IsOpen O) (hOs : O ⊆ s)
    {f : X → M} (hf : ContinuousOn f s) {x₀ : X} (hx₀ : x₀ ∈ O)
    {z v : E₁} (hfx : f x₀ = q (z, 0)) (hpath : IsFingerPath q N Z G z v)
    (hiso : ∀ᶠ x in 𝓝 x₀, f x ∈ q '' Z → x = x₀) :
    ∃ f', IsImplantStep (E₁ × E₂) I O f f' ∧
      (∀ x, f' x ∈ G ∪ q '' Z → x ≠ x₀ ∧ f' =ᶠ[𝓝 x] f) ∧
      ∀ x, f x ∈ G ∨ (f x ∈ q '' Z ∧ x ≠ x₀) → f' =ᶠ[𝓝 x] f := by
  obtain ⟨C, Θ, U, K, ι, -, hCN, hΘ, h0, hadd, hfix, hι, hK, hKU, hxK, hUO, hfixE, hG', honly, hZ'⟩ :=
    exists_finger hN hq hZ hZN hZplane hpath.start_mem hpath.end_notMem hpath.mem
      hpath.coincidence hG hpath.notMem hO hx₀ (hf.mono hOs) hfx hiso
  have hfixU : ∀ t, ∀ y ∈ U, y ∉ K → Θ t (ι y) = ι y := fun t y hy hyK =>
    (hfixE y hy hyK).self_of_nhds t
  have heq : ∀ x, x ∉ K → domainImplant f q U ι (Θ 1) =ᶠ[𝓝 x] f := fun x hx =>
    mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hx)
      fun y hy => hι.domainImplant_eq (hfixU 1) hy
  refine ⟨_, ⟨q, N, C, Θ, U, K, ι, hN, hq, hCN, hΘ, h0, hadd, hfix, hι, hK, hKU, hUO, hfixE,
    rfl⟩, fun x hx => ?_, fun x hx => ?_⟩
  · have hxU : x ∉ U := fun hxU => by
      rw [domainImplant_of_mem _ hxU] at hx
      rcases hx with hx | hx
      exacts [hG' 1 (right_mem_Icc.2 zero_le_one) x hxU hx, hZ' x hxU hx]
    exact ⟨fun h => hxU (h ▸ hKU hxK), heq x fun h => hxU (hKU h)⟩
  · refine heq x fun h => ?_
    rcases hx with hx | ⟨hx, hne⟩
    · refine hG' 0 (left_mem_Icc.2 zero_le_one) x (hKU h) ?_
      rwa [h0, hι.apply_eq x (hKU h)]
    · exact hne (honly x (hKU h) hx)

/-- **Clearing the disc.** The points of the finite set `B`, isolated over the disc and each with
a finger path, are pushed off; points over the disc or over `G` afterwards are points from
outside `B` near which nothing has changed. -/
theorem exists_isImplantChain_clean (hN : IsOpen N)
    (hq : ∀ z ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, E₁ × E₂) I ∞ q z) (hZ : IsCompact Z) (hZN : Z ⊆ N)
    (hZplane : ∀ d ∈ Z, d.2 = 0) (hG : IsClosed G) (hO : IsOpen O) (hOs : O ⊆ s)
    (hs : UniqueMDiffOn J s) {f : X → M} (hf : ContMDiffOn J I ∞ f s)
    (hinj : ∀ x ∈ s, Injective (mfderivWithin J I f s x)) {B : Set X} (hB : B.Finite)
    (hBO : B ⊆ O) (hpath : ∀ x ∈ B, ∃ z v, f x = q (z, 0) ∧ IsFingerPath q N Z G z v)
    (hiso : ∀ x ∈ B, ∀ᶠ y in 𝓝 x, f y ∈ q '' Z → y = x) :
    ∃ f', IsImplantChain (E₁ × E₂) I O f f' ∧
      (∀ x, f' x ∈ G ∪ q '' Z → x ∉ B ∧ f' =ᶠ[𝓝 x] f) ∧
      ∀ x, f x ∈ G ∨ (f x ∈ q '' Z ∧ x ∉ B) → f' =ᶠ[𝓝 x] f := by
  induction B, hB using Set.Finite.induction_on with
  | empty => exact ⟨f, .refl, fun x _ => ⟨notMem_empty x, .rfl⟩, fun x _ => .rfl⟩
  | @insert a B ha _ ih =>
    obtain ⟨f', hf', hkeep, hkeepG⟩ := ih ((subset_insert a B).trans hBO)
      (fun x hx => hpath x (mem_insert_of_mem a hx)) (fun x hx => hiso x (mem_insert_of_mem a hx))
    obtain ⟨z, v, hfa, hpa⟩ := hpath a (mem_insert a B)
    have hweak : ∀ x, f x ∈ G ∨ (f x ∈ q '' Z ∧ x ∉ insert a B) → f' =ᶠ[𝓝 x] f := fun x hx =>
      hkeepG x (hx.imp_right fun h => ⟨h.1, fun hxB => h.2 (mem_insert_of_mem a hxB)⟩)
    by_cases hmem : f' a ∈ q '' Z
    · have hfa' : f' =ᶠ[𝓝 a] f := (hkeep a (Or.inr hmem)).2
      obtain ⟨f'', hf'', hkeep', hkeepG'⟩ := exists_isImplantStep_finger hN hq hZ hZN
        hZplane hG hO hOs (hf'.isRegularHomotopicOn hs hf hinj).contMDiffOn.continuousOn
        (hBO (mem_insert a B)) (hfa'.self_of_nhds.trans hfa) hpa
        ((hiso a (mem_insert a B)).and hfa' |>.mono fun y hy h => hy.1 (hy.2 ▸ h))
      refine ⟨f'', hf'.tail hf'', fun x hx => ?_, fun x hx => ?_⟩
      · obtain ⟨hne, heq⟩ := hkeep' x hx
        have := hkeep x (heq.self_of_nhds ▸ hx)
        exact ⟨fun h => h.elim hne this.1, heq.trans this.2⟩
      · refine (hkeepG' x ?_).trans (hweak x hx)
        rw [(hweak x hx).self_of_nhds]
        exact hx.imp_right fun h => ⟨h.1, fun hxa => h.2 (hxa ▸ mem_insert a B)⟩
    · refine ⟨f', hf', fun x hx => ⟨fun h => h.elim (fun hxa => ?_) (hkeep x hx).1,
        (hkeep x hx).2⟩, hweak⟩
      subst hxa
      rcases hx with hx | hx
      · refine hpa.notMem 0 (left_mem_Icc.2 zero_le_one) ?_
        simpa [← hfa, ← (hkeep x (Or.inl hx)).2.self_of_nhds] using hx
      · exact hmem hx

end DiscEmbedding
