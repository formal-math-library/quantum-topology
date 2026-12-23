/-
Tangles made by a surgery map of the column from vertical lines, towards Habiro's Theorem 5.12
on pure braid commutators.
-/
import Canon.Bridge.Proofs.Clasper.RootedSlab.Picture

/-!
# Pictures exist

A surgery realised within the column carries vertical lines that miss the cores of its tubes to
a tangle in the coordinates of a product chart, as the surgery map is the identity near the two
faces of the slab.

## Main results

* `Clasper.RootedSlab.exists_map_eq`: the tangle made by a surgery map from vertical lines.
* `Clasper.RootedSlab.exists_isPicture`: the same tangle, as a picture.
* `Clasper.RootedSlab.IsRootPicture.exists_isPicture`: a rooted picture has a tangle for every
  choice of the vertical lines.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Clasper.RootedSlab

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

namespace ProductChart

variable (Θ : ProductChart)

/-- The inverse of a product chart. -/
def inv (y : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(Θ.plane.symm y.2).re, (Θ.plane.symm y.2).im, Θ.height.symm y.1]

/-- The inverse undoes a product chart on the right. -/
theorem map_inv (y : ℝ × ℂ) : Θ.map (Θ.inv y) = y := by
  refine Prod.ext ?_ ?_
  · simp [map, inv]
  · simp [map, inv]

/-- The inverse undoes a product chart on the left. -/
theorem inv_map (x : EuclideanSpace ℝ (Fin 3)) : Θ.inv (Θ.map x) = x := by
  ext j
  fin_cases j <;> simp [map, inv]

/-- A product chart is injective. -/
theorem map_injective : Function.Injective Θ.map :=
  Function.LeftInverse.injective Θ.inv_map

/-- The inverse of a product chart is smooth. -/
theorem contDiff_inv : ContDiff ℝ ∞ Θ.inv := by
  have h : ContDiff ℝ ∞ fun y : ℝ × ℂ => Θ.plane.symm y.2 :=
    Θ.plane.symm.contMDiff.contDiff.comp contDiff_snd
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j
  · exact Complex.reCLM.contDiff.comp h
  · exact Complex.imCLM.contDiff.comp h
  · exact Θ.height.symm.contMDiff.contDiff.comp contDiff_fst

/-- A product chart is smooth. -/
theorem contDiff_map : ContDiff ℝ ∞ Θ.map := by
  have h0 : ∀ j : Fin 3, ContDiff ℝ ∞ fun x : V => x j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have hc : ContDiff ℝ ∞ fun x : V => (⟨x 0, x 1⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.contDiff.comp ((h0 0).prodMk (h0 1))
  exact (Θ.height.contMDiff.contDiff.comp (h0 2)).prodMk (Θ.plane.contMDiff.contDiff.comp hc)

/-- The heights never stand still. -/
theorem deriv_height_ne_zero (z : ℝ) : deriv Θ.height z ≠ 0 := fun h => by
  simpa [h] using Θ.pos 0 z

/-- The heights of the column come from parameters away from the ends of the slab. -/
theorem exists_margin : ∃ δ > (0 : ℝ), ∀ t : ℝ, |Θ.height t| ≤ 95 / 100 →
    δ ≤ t ∧ t ≤ 1 - δ := by
  have hK : IsCompact (Θ.height.symm '' Icc (-(95 / 100 : ℝ)) (95 / 100)) :=
    isCompact_Icc.image Θ.height.symm.continuous
  have hne : (Θ.height.symm '' Icc (-(95 / 100 : ℝ)) (95 / 100)).Nonempty :=
    (nonempty_Icc.2 (by norm_num)).image _
  have hmem : ∀ t, |Θ.height t| ≤ 95 / 100 ↔
      t ∈ Θ.height.symm '' Icc (-(95 / 100 : ℝ)) (95 / 100) := fun t => by
    rw [abs_le]
    refine ⟨fun h => ⟨_, h, Θ.height.symm_apply_apply t⟩, ?_⟩
    rintro ⟨r, hr, rfl⟩
    simpa using hr
  have hio : ∀ t ∈ Θ.height.symm '' Icc (-(95 / 100 : ℝ)) (95 / 100), t ∈ Ioo (0 : ℝ) 1 :=
    fun t ht => by
      obtain ⟨z, hz, hzt⟩ := Θ.covers _ ((hmem t).2 ht)
      rwa [← Θ.height.injective hzt]
  obtain ⟨a, haK, ha⟩ := hK.exists_isLeast hne
  obtain ⟨b, hbK, hb⟩ := hK.exists_isGreatest hne
  refine ⟨min a (1 - b), lt_min (hio a haK).1 (by linarith [(hio b hbK).2]), fun t ht => ?_⟩
  have h := (hmem t).1 ht
  exact ⟨(min_le_left _ _).trans (ha h), by linarith [hb h, min_le_right a (1 - b)]⟩

end ProductChart

variable {ι : Type*} {τ ν : ι → ℝ × ℂ → ℝ × ℂ} {f : ℝ × ℂ → ℝ × ℂ} {S : Set (ℝ × ℂ)}

/-- Outside the cores the map of a surgery realised within a set `S` keeps `S`. -/
theorem apply_mem_of_mem (hf : IsSupportedExchange stdOr τ ν f S) {q : ℝ × ℂ}
    (hq : q ∉ GraphClasper.tubeCores τ) (hS : q ∈ S) : f q ∈ S := by
  by_contra hn
  have h1 : f q ∉ GraphClasper.tubeCores τ := fun h => hn (hf.cores_subset h)
  exact hn ((hf.exchange.2.1 h1 hq (hf.apply_of_notMem _ hn)).symm ▸ hS)

/-- **A surgery map makes a tangle.**  If the lines over the points `p i` miss the cores of a
surgery realised within the column by `f`, then `f` carries the segments of these lines to the
strands of a tangle, in the coordinates of a product chart. -/
theorem exists_map_eq (Θ : ProductChart) {n : ℕ} {p : Fin n → ℂ}
    (hf : IsSupportedExchange stdOr τ ν f S) (hS : S ⊆ column)
    (hp : ∀ i : Fin n, Θ.plane ⟨(i : ℝ) + 1, 0⟩ = p i)
    (hline : ∀ i r, (r, p i) ∉ GraphClasper.tubeCores τ) :
    ∃ X : Canon.SlabTangle n 0,
      ∀ i t, Θ.map (X.toFun i t) = f (Θ.height t, p i) := by
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ f (GraphClasper.tubeCores τ)ᶜ :=
    hf.exchange.1
  have hinj : InjOn f (GraphClasper.tubeCores τ)ᶜ := hf.exchange.2.1
  have hat : ∀ q, q ∉ GraphClasper.tubeCores τ → ContDiffAt ℝ ∞ f q := fun q hq =>
    (hsm.contMDiffAt (hf.isClosed_cores.isOpen_compl.mem_nhds hq)).contDiffAt
  obtain ⟨δ, hδ, hm⟩ := Θ.exists_margin
  have hline' : ∀ i t, (Θ.height t, p i) ∉ GraphClasper.tubeCores τ :=
    fun i t => hline i _
  have hfix : ∀ i t, t < δ ∨ 1 - δ < t →
      f (Θ.height t, p i) = (Θ.height t, p i) := fun i t ht =>
    hf.apply_of_notMem _ fun h => by
      obtain ⟨h1, h2⟩ := hm t (hS h).1.le
      rcases ht with ht | ht <;> linarith
  have hst : ∀ i t,
      Θ.map (!₂[((i : Fin n) : ℝ) + 1, 0, t]) = (Θ.height t, p i) := fun i t => by
    simp [ProductChart.map, hp]
  refine ⟨{
    toFun := fun i t => Θ.inv (f (Θ.height t, p i))
    smooth := fun i => contDiff_iff_contDiffAt.2 fun t =>
      Θ.contDiff_inv.contDiffAt.comp t ((hat _ (hline' i t)).comp t
        (Θ.height.contMDiff.contDiff.contDiffAt.prodMk contDiffAt_const))
    deriv_ne_zero := ?_
    vertical := ⟨δ, hδ, fun i t ht => by rw [hfix i t ht, ← hst, Θ.inv_map]⟩
    mem_slab := ?_
    injective := fun i j s _ t _ he => ?_
    avoids := fun i t _ ⟨j, _⟩ => j.elim0 }, fun i t => Θ.map_inv _⟩
  · intro i t _ hd
    have hg : HasDerivAt (fun t : ℝ => (Θ.height t, p i)) (deriv Θ.height t, (0 : ℂ)) t := by
      exact ((Θ.height.contMDiff.contDiff.differentiable (by simp)) t).hasDerivAt.prodMk
        (hasDerivAt_const t (p i))
    have hA := ((hat _ (hline' i t)).differentiableAt (by simp)).hasFDerivAt
    have hB : HasDerivAt (fun t => f (Θ.height t, p i))
        (fderiv ℝ f (Θ.height t, p i) (deriv Θ.height t, 0)) t :=
      hA.comp_hasDerivAt t hg
    have hC := ((Θ.contDiff_inv.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t hB
    have hD := ((Θ.contDiff_map.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t
      (hC : HasDerivAt (fun t => Θ.inv (f (Θ.height t, p i))) _ t)
    have he : (fun t => Θ.map (Θ.inv (f (Θ.height t, p i)))) =
        fun t => f (Θ.height t, p i) := funext fun t => Θ.map_inv _
    have h0 : fderiv ℝ f (Θ.height t, p i) (deriv Θ.height t, 0) = 0 := by
      have h1 := hC.deriv
      rw [show deriv (Θ.inv ∘ fun t => f (Θ.height t, p i)) t = 0 from hd] at h1
      rw [← h1, map_zero] at hD
      exact (hB.unique (he ▸ hD))
    have hb := Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt
      (hf.exchange.2.2.1 _ (hline' i t))
    rw [mfderiv_eq_fderiv] at hb
    have := hb.injective (h0.trans (map_zero _).symm)
    exact Θ.deriv_height_ne_zero t (congrArg Prod.fst this)
  · intro i t ht
    by_cases h : (Θ.height t, p i) ∈ S
    · obtain ⟨z, hz, hzr⟩ := Θ.covers _ (hS (apply_mem_of_mem hf (hline' i t) h)).1.le
      simp [ProductChart.inv, ← hzr, hz.1, hz.2]
    · simp [ProductChart.inv, hf.apply_of_notMem _ h, ht.1, ht.2]
  · have h1 := congrArg Θ.map he
    rw [Θ.map_inv, Θ.map_inv] at h1
    have h2 := hinj (hline' i s) (hline' j t) h1
    rw [← hst i s, ← hst j t] at h2
    have h3 := Θ.map_injective h2
    have e0 := congrArg (fun x : V => x 0) h3
    have e2 := congrArg (fun x : V => x 2) h3
    simp at e0 e2
    exact ⟨Fin.ext e0, e2⟩

/-- **Pictures exist.**  If the lines over the points `p i` miss the cores of a surgery realised
within the column by `f`, then some tangle is the picture of these lines under `f`. -/
theorem exists_isPicture (Θ : ProductChart) {n : ℕ} {p : Fin n → ℂ}
    (hf : IsSupportedExchange stdOr τ ν f S) (hS : S ⊆ column)
    (hp : ∀ i : Fin n, Θ.plane ⟨(i : ℝ) + 1, 0⟩ = p i)
    (hline : ∀ i r, (r, p i) ∉ GraphClasper.tubeCores τ) :
    ∃ X : Canon.SlabTangle n 0, IsPicture Θ f p X := by
  obtain ⟨X, hX⟩ := exists_map_eq Θ hf hS hp hline
  refine ⟨X, hp, fun i => ?_⟩
  simp only [image_image, hX, Canon.SlabTangle.straight_toFun]
  refine image_congr fun t _ => ?_
  simp [ProductChart.map, hp]

/-- In a rooted picture the lines over the band points, over the hole of the root and outside
miss the cores of the tubes. -/
theorem IsRootPicture.notMem_tubeCores {k : ℕ} {r : ι} {Z : Set ℂ}
    (h : IsRootPicture k τ r Z f) {ζ : ℂ} (hζ : ζ ∈ Z ∪ hole ∪ outer) (s : ℝ) :
    (s, ζ) ∉ GraphClasper.tubeCores τ := by
  intro hc
  obtain ⟨x, t, ht⟩ := mem_iUnion.1 hc
  have h2 : (τ x (t, 0)).2 = ζ := congrArg Prod.snd ht
  rcases hζ with (hZ | hhole) | hout
  · exact h.avoid x t 0 (by simp) (h2 ▸ hZ)
  · rcases eq_or_ne x r with rfl | hx
    · rw [h.root] at h2
      have hn : ‖ζ - 1‖ = 2 := by simp [← h2, stdTube, Complex.norm_exp_ofReal_mul_I]
      linarith [hhole.1]
    · linarith [hhole.2, (h2 ▸ h.branch x hx t 0 (by simp) : ζ ∈ band).1]
  · rcases eq_or_ne x r with rfl | hx
    · rw [h.root] at h2
      have hn : ‖ζ - 1‖ = 2 := by simp [← h2, stdTube, Complex.norm_exp_ofReal_mul_I]
      linarith [hout.1]
    · exact hout.2 (h2 ▸ h.branch x hx t 0 (by simp))

/-- In a rooted picture every choice of vertical lines over band points, over the hole of the
root and outside has a tangle as its picture. -/
theorem IsRootPicture.exists_isPicture {k : ℕ} {r : ι} {Z : Set ℂ}
    (h : IsRootPicture k τ r Z f) (Θ : ProductChart) {n : ℕ} {p : Fin n → ℂ}
    (hp : ∀ i : Fin n, Θ.plane ⟨(i : ℝ) + 1, 0⟩ = p i) (hZ : range p ⊆ Z ∪ hole ∪ outer) :
    ∃ X : Canon.SlabTangle n 0, IsPicture Θ f p X := by
  obtain ⟨ν, S, hf, hS⟩ := h.exchange
  exact RootedSlab.exists_isPicture Θ hf hS hp fun i s =>
    h.notMem_tubeCores (hZ (mem_range_self i)) s

end Clasper.RootedSlab
