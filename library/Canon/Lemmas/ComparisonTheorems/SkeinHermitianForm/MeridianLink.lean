/-
Existence of framed meridian links on the Heegaard surface of a splitting of the 3-sphere.
-/
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.LinkingMatrix
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Systems of meridians are meridian links

## Main statements

* `ComparisonTheorems.SkeinHermitianForm.isMeridianLink_iff`: meridian links are the framed links with the
  framing zero whose components are a system of meridians on the Heegaard surface.
* `ComparisonTheorems.SkeinHermitianForm.exists_isMeridianLink`: every system of meridians gives one.
-/

open scoped Manifold ContDiff
open Metric Set WRT

noncomputable section

namespace ComparisonTheorems.SkeinHermitianForm

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- A link of the Heegaard surface whose components are a system of meridians is a meridian link,
for some framing. -/
theorem exists_isMeridianLink_of_link (s : HeegaardSplitting oF g) (K : Knot.Link J F g)
    (hK : s.IsMeridianSystem fun i => range (K i)) :
    ∃ L, IsMeridianLink s L ∧ ∀ i t, L.toLink i t = s.bicollar (K i t, 0) := by
  obtain ⟨L, T, hL, hT⟩ := exists_tube_of_link s K
  refine ⟨⟨L, fun i => (T.corePair i).sphereLinkingNumber 0 1⟩,
    ⟨_, T, hK, fun _ => rfl, fun i => ⟨?_, fun t r _ => hT i t r⟩⟩, hL⟩
  rw [← range_comp]
  exact congrArg range (funext (hL i))

/-- **Meridian links**: the framed links with the framing zero whose components are a system of
meridians on the Heegaard surface. -/
theorem isMeridianLink_iff {s : HeegaardSplitting oF g}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) g} :
    IsMeridianLink s L ↔ L.framing = 0 ∧ ∃ γ, s.IsMeridianSystem γ ∧
      ∀ i, range (L.toLink i) = (fun x => s.bicollar (x, 0)) '' γ i := by
  have hfr : ∀ L, IsMeridianLink s L → L.framing = 0 := fun L h => funext fun i => by
    simpa [Knot.Link.linkingMatrix] using congrFun (congrFun h.linkingMatrix_eq_zero i) i
  constructor
  · intro h
    refine ⟨hfr L h, ?_⟩
    obtain ⟨γ, _, hγ, -, h⟩ := h
    exact ⟨γ, hγ, fun i => (h i).1⟩
  rintro ⟨h0, γ, hγ, h⟩
  obtain ⟨K, hK⟩ := exists_link_of_range_subset s L.toLink fun i => by
    rw [h i]
    exact image_subset_range _ _
  have hKγ : (fun i => range (K i)) = γ := funext fun i => by
    have hinj : Function.Injective fun x => s.bicollar (x, 0) := fun y z h =>
      congrArg Prod.fst (s.injective h)
    rw [← hinj.image_injective.eq_iff, ← h i, ← range_comp]
    exact congrArg range (funext (hK i))
  obtain ⟨L', hL', hL''⟩ := exists_isMeridianLink_of_link s K (hKγ ▸ hγ)
  have : L' = L := by
    have h1 : L'.toLink = L.toLink := Knot.Link.ext fun i t => (hL'' i t).trans (hK i t)
    have h2 : L'.framing = L.framing := (hfr L' hL').trans h0.symm
    cases L; cases L'
    simp_all
  exact this ▸ hL'

/-- **Every system of meridians gives a framed link**, and the framing is zero. -/
theorem exists_isMeridianLink (s : HeegaardSplitting oF g) {γ : Fin g → Set F}
    (hγ : s.IsMeridianSystem γ) : ∃ L, IsMeridianLink s L ∧ L.framing = 0 ∧
      ∀ i, range (L.toLink i) = (fun x => s.bicollar (x, 0)) '' γ i := by
  choose c hc hi hd hr using hγ.1
  have hr' i : range (c i ∘ Circle.exp) = γ i := by
    rw [range_comp, Circle.exp_surjective.range_eq, image_univ, hr]
  let K : Knot.Link J F g := ⟨fun i => c i ∘ Circle.exp, fun i => (hc i).comp contMDiff_circleExp,
    fun i => Circle.periodic_exp.comp (c i), fun i t =>
      Manifold.mfderiv_comp_circleExp_ne_zero ((hc i).mdifferentiableAt (by simp)) (hd i _),
    fun i j t t' h => by
      obtain rfl : i = j := by
        by_contra hij
        exact disjoint_left.1 (hγ.2.1 hij) (hr' i ▸ mem_range_self t)
          (hr' j ▸ h ▸ mem_range_self t')
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hi i h)
      exact ⟨rfl, m, by linarith⟩⟩
  have hK : (fun i => range (K i)) = γ := funext hr'
  obtain ⟨L, hL, hL'⟩ := exists_isMeridianLink_of_link s K (hK ▸ hγ)
  refine ⟨L, hL, (isMeridianLink_iff.1 hL).1, fun i => ?_⟩
  rw [← hr' i, ← range_comp]
  exact congrArg range (funext (hL' i))

end ComparisonTheorems.SkeinHermitianForm
