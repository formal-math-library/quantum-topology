/-
Small neighbourhoods of the points of a graphic are normal coordinate neighbourhoods.
-/
import Canon.Geometry.Manifold.GenericMap.SheetData
import Canon.Lemmas.ComplementaryLemmas.GenericMap.CuspFold
import Canon.Lemmas.ComplementaryLemmas.GenericMap.DoubleCrossing
import Canon.Lemmas.ComplementaryLemmas.GenericMap.FoldForm
import Canon.Lemmas.ComplementaryLemmas.GenericMap.TriangularGerm
import Canon.Lemmas.ComplementaryLemmas.GenericMap.TripleCrossing
import Canon.Lemmas.ComplementaryLemmas.PlanarDiagram.MorseForm
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Small neighbourhoods of the points of a graphic

Table 1.11 of the thesis of Schommer-Pries lists the models of normal coordinate neighbourhoods of a
graphic in `ℝ² × I` (`GenericMap.LocalKind.Model3D`). If the picture near a point is one of the
pictures of a generic map, then all small neighbourhoods of the point are of this kind:

* `exists_model_fold`, `exists_model_crossing`, `exists_model_triple`: one, two or three smooth fold
  surfaces in general position;
* `exists_model_inversion`: two fold surfaces that touch in the time slice;
* `exists_model_morseFold`, `exists_model_cuspFold`: a fold surface that crosses an arc of 2D Morse
  points or of cusps.

The picture `S` with its fold labels `L` need only be of this form in a region `R`, so that the
points may lie on the boundary of `X × I`.
-/

open Set Filter
open scoped ContDiff Topology Manifold

namespace ComplementaryLemmas.FoldGraphic

open GenericMap SingularityIndex

/-- The derivative of a chart that keeps the projections is upper triangular with positive
diagonal. -/
theorem exists_isUpper_of_isFlagChartAt {ψ : (Fin 3 → ℝ) → Fin 3 → ℝ} {b : Fin 3 → ℝ}
    (h : IsFlagChartAt ψ b) : ∃ D : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ),
      HasStrictFDerivAt ψ (D : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) b ∧ IsUpper D := by
  obtain ⟨U, hU, hc⟩ := h.contDiffOn
  obtain ⟨D, hD⟩ := h.hasFDerivAt
  have hs := (hc.contDiffAt hU).hasStrictFDerivAt (by simp)
  have hpos := h.pos
  rw [hD.fderiv] at hs hpos
  have key : ∀ i j : Fin 3, (∀ s : ℝ, ψ (b + s • Pi.single i 1) j = ψ b j) →
      D (Pi.single i 1) j = 0 := fun i j hij => by
    have := fderiv_apply_eq (v := Pi.single i 1) (i := j) hD.differentiableAt
      ((hasDerivAt_const (0 : ℝ) (ψ b j)).congr_of_eventuallyEq (.of_forall hij))
    rwa [hD.fderiv] at this
  refine ⟨D, hs, fun i => ⟨hpos i, fun j hij => key i j fun s => ?_⟩⟩
  obtain rfl | rfl : j = 1 ∨ j = 2 := by lia
  · exact h.comp_one _ _ (by simp [hij.ne]) (by simp [show (2 : Fin 3) ≠ i by lia])
  · exact h.comp_two _ _ (by simp [hij.ne])

/-- Charts that keep the projections compose. -/
theorem isFlagChartAt_comp {ψ χ : (Fin 3 → ℝ) → Fin 3 → ℝ} {b : Fin 3 → ℝ}
    (hψ : IsFlagChartAt ψ b) (hχ : IsFlagChartAt χ (ψ b)) : IsFlagChartAt (χ ∘ ψ) b := by
  obtain ⟨U, hU, hs⟩ := hψ.contDiffOn
  obtain ⟨W, hW, hs'⟩ := hχ.contDiffOn
  obtain ⟨D, hD, hD'⟩ := exists_isUpper_of_isFlagChartAt hψ
  obtain ⟨E, hE, hE'⟩ := exists_isUpper_of_isFlagChartAt hχ
  have hDE : HasFDerivAt (χ ∘ ψ) (D.trans E : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) b :=
    hE.hasFDerivAt.comp b hD.hasFDerivAt
  exact ⟨⟨U ∩ ψ ⁻¹' W, inter_mem hU ((hs.continuousOn.continuousAt hU).preimage_mem_nhds hW),
    hs'.comp (hs.mono inter_subset_left) fun y hy => hy.2⟩, ⟨_, hDE⟩,
    fun y y' h => hχ.comp_two _ _ (hψ.comp_two _ _ h),
    fun y y' h h' => hχ.comp_one _ _ (hψ.comp_one _ _ h h') (hψ.comp_two _ _ h'),
    fun i => hDE.fderiv ▸ (hD'.trans hE' i).1⟩

variable {R S : Set (Fin 3 → ℝ)} {L : ℤˣ → Set (Fin 3 → ℝ)} {p : Fin 3 → ℝ}
  {ψ : (Fin 3 → ℝ) → Fin 3 → ℝ}

/-- If the picture `S` with its fold labels `L` is near `p` the one of the models `Fs` in a chart
that keeps the projections, then all small neighbourhoods of `p` are normal coordinate
neighbourhoods for these models. -/
theorem eventually_isModelNbhd {Fs : List ((Fin 3 → ℝ) → Fin 3 → ℝ)} (hψ : IsFlagChartAt ψ p)
    (h0 : ψ p = 0) (hS : ∀ᶠ y in 𝓝 p, y ∈ R →
      (y ∈ S ↔ ∃ F ∈ Fs, ψ y ∈ Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) F))
    (hL : ∀ᶠ y in 𝓝 p, y ∈ R → ∀ ε, y ∈ L ε ↔ ∃ F ∈ Fs, ψ y ∈ foldGraphic F ε) :
    ∀ᶠ V in (𝓝 p).smallSets, p ∈ V → V ⊆ R → IsModelNbhd S L V Fs := by
  obtain ⟨U, hU, hc⟩ := hψ.contDiffOn
  obtain ⟨D, hD, -⟩ := exists_isUpper_of_isFlagChartAt hψ
  have hi : (hD.toOpenPartialHomeomorph ψ).source ∈ 𝓝 p :=
    (hD.toOpenPartialHomeomorph ψ).open_source.mem_nhds hD.mem_toOpenPartialHomeomorph_source
  filter_upwards [eventually_smallSets.2 ⟨_, hU, fun V hV => hV⟩,
    eventually_smallSets.2 ⟨_, hi, fun V hV => hV⟩, hS.smallSets, hL.smallSets]
    with V h1 h2 h3 h4 hp hR
  refine ⟨p, hp, ψ, hψ, h0, hc.mono h1, (hD.toOpenPartialHomeomorph ψ).injOn.mono h2, ?_,
    fun ε => ?_⟩
  · ext z
    simp only [mem_image, mem_inter_iff, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨y, ⟨hy, hyV⟩, rfl⟩
      exact ⟨(h3 y hyV (hR hyV)).1 hy, y, hyV, rfl⟩
    · rintro ⟨hz, y, hyV, rfl⟩
      exact ⟨y, ⟨(h3 y hyV (hR hyV)).2 hz, hyV⟩, rfl⟩
  · ext z
    simp only [mem_image, mem_inter_iff, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨y, ⟨hy, hyV⟩, rfl⟩
      exact ⟨(h4 y hyV (hR hyV) ε).1 hy, y, hyV, rfl⟩
    · rintro ⟨hz, y, hyV, rfl⟩
      exact ⟨y, ⟨(h4 y hyV (hR hyV) ε).2 hz, hyV⟩, rfl⟩

/-- The same for a picture that consists of smooth graphs through the point, where `e i` is the
label of the `i`-th graph. -/
theorem eventually_isModelNbhd_of_graphs {m : ℕ} {g : Fin m → ℝ × ℝ → ℝ} {h : Fin m → ℝ → ℝ → ℝ}
    (hh : ∀ i, Differentiable ℝ fun q : ℝ × ℝ => h i q.1 q.2) (e : Fin m → ℤˣ)
    (hψ : IsFlagChartAt ψ p) (h0 : ψ p = 0)
    (hg : ∀ᶠ y in 𝓝 p, ∀ i, y 0 = g i (y 1, y 2) ↔ ψ y 0 = h i (ψ y 1) (ψ y 2))
    (hS : ∀ᶠ y in 𝓝 p, y ∈ R → (y ∈ S ↔ ∃ i, y 0 = g i (y 1, y 2)))
    (hL : ∀ᶠ y in 𝓝 p, y ∈ R → ∀ ε, y ∈ L ε ↔ ∃ i, ε = e i ∧ y 0 = g i (y 1, y 2)) :
    ∀ᶠ V in (𝓝 p).smallSets, p ∈ V → V ⊆ R →
      IsModelNbhd S L V (List.ofFn fun i => foldOver (e i) (h i)) := by
  have hF : ∀ i, foldOver (e i) (h i) = FoldForm.foldF (((e i : ℤˣ) : ℤ) : ℝ)
      fun q => h i q.1 q.2 := fun i => rfl
  have he : ∀ i, (((e i : ℤˣ) : ℤ) : ℝ) ≠ 0 := fun i => by exact_mod_cast (e i).ne_zero
  have hε : ∀ (ε : ℤˣ) i, 0 < ((ε : ℤ) : ℝ) * (((e i : ℤˣ) : ℤ) : ℝ) ↔ ε = e i := fun ε i => by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or (e i) with h | h <;>
      rw [h] <;> norm_num
  refine eventually_isModelNbhd hψ h0 ?_ ?_
  · filter_upwards [hg, hS] with y h1 h2 hy
    rw [h2 hy]
    simp only [List.mem_ofFn, exists_exists_eq_and, hF, FoldForm.graphic_foldF (he _) (hh _)]
    exact exists_congr h1
  · filter_upwards [hg, hL] with y h1 h2 hy ε
    rw [h2 hy]
    simp only [List.mem_ofFn, exists_exists_eq_and, hF, FoldForm.foldGraphic_foldF (he _) (hh _)]
    exact exists_congr fun i => by rw [and_comm, h1 i, ← hε]; rfl

/-- A fold surface has small normal coordinate neighbourhoods. -/
theorem exists_model_fold {g : ℝ × ℝ → ℝ} (hg : ∀ᶠ q in 𝓝 (p 1, p 2), ContDiffAt ℝ ∞ g q)
    (hp : g (p 1, p 2) = p 0) (e : ℤˣ)
    (hS : ∀ᶠ y in 𝓝 p, y ∈ R → (y ∈ S ↔ y 0 = g (y 1, y 2)))
    (hL : ∀ᶠ y in 𝓝 p, y ∈ R → ∀ ε, y ∈ L ε ↔ ε = e ∧ y 0 = g (y 1, y 2)) :
    ∃ Fs, (LocalKind.folds 1).Model3D Fs ∧
      ∀ᶠ V in (𝓝 p).smallSets, p ∈ V → V ⊆ R → IsModelNbhd S L V Fs := by
  -- another graph through the point that crosses the given one
  have hd : HasFDerivAt (fun q : ℝ × ℝ => g q + (q.1 - p 1))
      (fderiv ℝ g (p 1, p 2) + .fst ℝ ℝ ℝ) (p 1, p 2) :=
    (hg.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.add (hasFDerivAt_fst.sub_const _)
  obtain ⟨ψ, hψ, h0, hy⟩ := exists_isFlagChartAt_crossing (g' := fun q => g q + (q.1 - p 1)) hg
    (hg.mono fun q hq => hq.add (contDiffAt_fst.sub contDiffAt_const)) hp (by simpa using hp)
    (by simp [hd.fderiv])
  refine ⟨_, Or.inl ⟨e, rfl⟩, ?_⟩
  have := eventually_isModelNbhd_of_graphs (g := fun _ : Fin 1 => g) (h := fun _ _ _ => 0)
    (fun _ => by simp) (fun _ => e) hψ h0 (hy.mono fun y hy _ => hy.1) (by simpa using hS)
    (by simpa using hL)
  have hF : SingularityType.fold.normalForm e = foldOver e fun _ _ => 0 := by
    ext x i
    fin_cases i <;> simp [foldOver]
  rwa [hF]

/-- Two fold surfaces that cross with different slopes in the time slice have small normal
coordinate neighbourhoods. -/
theorem exists_model_crossing {g : Fin 2 → ℝ × ℝ → ℝ}
    (hg : ∀ i, ∀ᶠ q in 𝓝 (p 1, p 2), ContDiffAt ℝ ∞ (g i) q) (hp : ∀ i, g i (p 1, p 2) = p 0)
    (slope : Function.Injective fun i => fderiv ℝ (g i) (p 1, p 2) (1, 0)) (e : Fin 2 → ℤˣ)
    (hS : ∀ᶠ y in 𝓝 p, y ∈ R → (y ∈ S ↔ ∃ i, y 0 = g i (y 1, y 2)))
    (hL : ∀ᶠ y in 𝓝 p, y ∈ R → ∀ ε, y ∈ L ε ↔ ∃ i, ε = e i ∧ y 0 = g i (y 1, y 2)) :
    ∃ Fs, (LocalKind.folds 2).Model3D Fs ∧
      ∀ᶠ V in (𝓝 p).smallSets, p ∈ V → V ⊆ R → IsModelNbhd S L V Fs := by
  wlog h : StrictMono fun i => fderiv ℝ (g i) (p 1, p 2) (1, 0) generalizing g e
  · let π := Tuple.sort fun i => fderiv ℝ (g i) (p 1, p 2) (1, 0)
    refine this (g := g ∘ π) (fun i => hg _) (fun i => hp _) (slope.comp π.injective) (e ∘ π) ?_ ?_
      ((Tuple.monotone_sort _).strictMono_of_injective (slope.comp π.injective))
    · exact hS.mono fun y h hy => (h hy).trans π.surjective.exists
    · exact hL.mono fun y h hy ε => (h hy ε).trans π.surjective.exists
  obtain ⟨ψ, hψ, h0, hy⟩ := exists_isFlagChartAt_crossing (hg 0) (hg 1) (hp 0) (hp 1)
    (h Fin.zero_lt_one)
  exact ⟨_, Or.inl ⟨e 0, e 1, rfl⟩,
    eventually_isModelNbhd_of_graphs (h := ![fun _ _ => 0, fun u _ => u])
      (Fin.forall_fin_two.2 ⟨by simp, differentiable_fst⟩) e hψ h0
      (hy.mono fun y hy => Fin.forall_fin_two.2 hy) hS hL⟩

/-- Three fold surfaces in general position have small normal coordinate neighbourhoods. -/
theorem exists_model_triple {g : Fin 3 → ℝ × ℝ → ℝ}
    (hg : ∀ i, ∀ᶠ q in 𝓝 (p 1, p 2), ContDiffAt ℝ ∞ (g i) q) (hp : ∀ i, g i (p 1, p 2) = p 0)
    (slope : Function.Injective fun i => fderiv ℝ (g i) (p 1, p 2) (1, 0))
    (general : ∀ v : Fin 3 → ℝ, (∀ i, v 0 = fderiv ℝ (g i) (p 1, p 2) (v 1, v 2)) → v = 0)
    (e : Fin 3 → ℤˣ) (hS : ∀ᶠ y in 𝓝 p, y ∈ R → (y ∈ S ↔ ∃ i, y 0 = g i (y 1, y 2)))
    (hL : ∀ᶠ y in 𝓝 p, y ∈ R → ∀ ε, y ∈ L ε ↔ ∃ i, ε = e i ∧ y 0 = g i (y 1, y 2)) :
    ∃ Fs, (LocalKind.folds 3).Model3D Fs ∧
      ∀ᶠ V in (𝓝 p).smallSets, p ∈ V → V ⊆ R → IsModelNbhd S L V Fs := by
  wlog h : StrictMono fun i => fderiv ℝ (g i) (p 1, p 2) (1, 0) generalizing g e
  · let π := Tuple.sort fun i => fderiv ℝ (g i) (p 1, p 2) (1, 0)
    refine this (g := g ∘ π) (fun i => hg _) (fun i => hp _) (slope.comp π.injective)
      (fun v hv => general v (π.surjective.forall.2 hv)) (e ∘ π) ?_ ?_
      ((Tuple.monotone_sort _).strictMono_of_injective (slope.comp π.injective))
    · exact hS.mono fun y h hy => (h hy).trans π.surjective.exists
    · exact hL.mono fun y h hy ε => (h hy ε).trans π.surjective.exists
  obtain ⟨c, σ, ψ, hc, -, hψ, h0, hy⟩ := exists_isFlagChartAt_tripleCrossing hg hp h general
  exact ⟨_, ⟨e 0, e 1, e 2, c, hc, σ, rfl⟩,
    eventually_isModelNbhd_of_graphs
      (h := ![fun _ _ => 0, fun u _ => u, fun u v => c * u + ((σ : ℤ) : ℝ) * v])
      (fun i => by fin_cases i <;> simp; fun_prop) e hψ h0
      (hy.mono fun y hy i => by fin_cases i; exacts [hy.1, hy.2.1, hy.2.2]) hS hL⟩

/-- Two fold surfaces that touch in the time slice, with different curvatures there and different
slopes in the direction of time, have small normal coordinate neighbourhoods. -/
theorem exists_model_inversion {g : Fin 2 → ℝ × ℝ → ℝ}
    (hg : ∀ i, ∀ᶠ q in 𝓝 (p 1, p 2), ContDiffAt ℝ ∞ (g i) q) (hp : ∀ i, g i (p 1, p 2) = p 0)
    (touch : fderiv ℝ (g 0) (p 1, p 2) (1, 0) = fderiv ℝ (g 1) (p 1, p 2) (1, 0))
    (curved : iteratedDeriv 2 (fun s => g 1 (p 1 + s, p 2) - g 0 (p 1 + s, p 2)) 0 ≠ 0)
    (time : fderiv ℝ (g 0) (p 1, p 2) (0, 1) ≠ fderiv ℝ (g 1) (p 1, p 2) (0, 1)) (e : Fin 2 → ℤˣ)
    (hS : ∀ᶠ y in 𝓝 p, y ∈ R → (y ∈ S ↔ ∃ i, y 0 = g i (y 1, y 2)))
    (hL : ∀ᶠ y in 𝓝 p, y ∈ R → ∀ ε, y ∈ L ε ↔ ∃ i, ε = e i ∧ y 0 = g i (y 1, y 2)) :
    ∃ Fs, (LocalKind.folds 2).Model3D Fs ∧
      ∀ᶠ V in (𝓝 p).smallSets, p ∈ V → V ⊆ R → IsModelNbhd S L V Fs := by
  wlog h : 0 < iteratedDeriv 2 (fun s => g 1 (p 1 + s, p 2) - g 0 (p 1 + s, p 2)) 0
    generalizing g e
  · have hneg : iteratedDeriv 2 (fun s => g 0 (p 1 + s, p 2) - g 1 (p 1 + s, p 2)) 0 =
        -iteratedDeriv 2 (fun s => g 1 (p 1 + s, p 2) - g 0 (p 1 + s, p 2)) 0 := by
      rw [← iteratedDeriv_fun_neg]
      simp
    refine this (g := g ∘ Fin.revPerm) (fun i => hg _) (fun i => hp _) touch.symm
      (hneg.trans_ne (neg_ne_zero.2 curved)) time.symm (e ∘ Fin.revPerm) ?_ ?_
      ((neg_pos.2 ((not_lt.1 h).lt_of_ne curved)).trans_eq hneg.symm)
    · exact hS.mono fun y h hy => (h hy).trans Fin.revPerm.surjective.exists
    · exact hL.mono fun y h hy ε => (h hy ε).trans Fin.revPerm.surjective.exists
  obtain ⟨σ, ψ, hψ, h0, -, hy⟩ := exists_isFlagChartAt_inversion (hg 0) (hg 1) (hp 0) (hp 1) touch h
    time
  exact ⟨_, Or.inr (Or.inl ⟨e 0, e 1, σ, rfl⟩),
    eventually_isModelNbhd_of_graphs (h := ![fun _ _ => 0, fun u v => u ^ 2 + ((σ : ℤ) : ℝ) * v])
      (Fin.forall_fin_two.2 ⟨by simp, by simp; fun_prop⟩) e hψ h0
      (hy.mono fun y hy => Fin.forall_fin_two.2 hy) hS hL⟩

/-- A fold surface that crosses an arc of Morse points or cusps with normal form `F`: if there are
coordinates that keep the picture of `F` and take the surface to `y₀ = h(y₁, y₂)`, then all small
neighbourhoods of the point are normal coordinate neighbourhoods for `F` and the fold over `h`. -/
theorem eventually_isModelNbhd_of_arc {F : (Fin 3 → ℝ) → Fin 3 → ℝ} {g : ℝ × ℝ → ℝ}
    {h : ℝ → ℝ → ℝ} (hh : Differentiable ℝ fun q : ℝ × ℝ => h q.1 q.2) {e : ℤˣ}
    (hψ : IsFlagChartAt ψ p) (h0 : ψ p = 0) (hS : ∀ᶠ y in 𝓝 p, y ∈ R → (y ∈ S ↔
      ψ y ∈ Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) F ∨ ψ y 0 = g (ψ y 1, ψ y 2)))
    (hL : ∀ᶠ y in 𝓝 p, y ∈ R → ∀ ε, y ∈ L ε ↔
      ψ y ∈ foldGraphic F ε ∨ ε = e ∧ ψ y 0 = g (ψ y 1, ψ y 2)) {χ : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hχ : IsFlagChartAt χ 0) (h0' : χ 0 = 0) (hy : ∀ᶠ y in 𝓝 0,
      (y ∈ Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) F ↔
        χ y ∈ Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) F) ∧
      (∀ δ, y ∈ foldGraphic F δ ↔ χ y ∈ foldGraphic F δ) ∧
      (y 0 = g (y 1, y 2) ↔ χ y 0 = h (χ y 1) (χ y 2))) :
    ∀ᶠ V in (𝓝 p).smallSets, p ∈ V → V ⊆ R → IsModelNbhd S L V [F, foldOver e h] := by
  have ht : Tendsto ψ (𝓝 p) (𝓝 0) := by
    obtain ⟨D, hD⟩ := hψ.hasFDerivAt
    simpa [h0] using hD.continuousAt.tendsto
  have hF : foldOver e h = FoldForm.foldF ((e : ℤ) : ℝ) fun q => h q.1 q.2 := rfl
  have he : ((e : ℤ) : ℝ) ≠ 0 := by exact_mod_cast e.ne_zero
  have hε : ∀ ε : ℤˣ, 0 < ((ε : ℤ) : ℝ) * ((e : ℤ) : ℝ) ↔ ε = e := fun ε => by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or e with rfl | rfl <;>
      norm_num
  refine eventually_isModelNbhd (isFlagChartAt_comp hψ (h0 ▸ hχ)) (by simp [h0, h0']) ?_ ?_
  · filter_upwards [ht.eventually hy, hS] with y h1 h2 hy
    rw [h2 hy, h1.1, h1.2.2]
    simp [hF, FoldForm.graphic_foldF he hh]
  · filter_upwards [ht.eventually hy, hL] with y h1 h2 hy ε
    rw [h2 hy, h1.2.1, h1.2.2, and_comm (a := ε = e)]
    simp [hF, FoldForm.foldGraphic_foldF he hh, hε]

/-- A fold surface that crosses an arc of cusps, transversely to it and to the direction of the
cusps in the time slice, has small normal coordinate neighbourhoods. -/
theorem exists_model_cuspFold {i : SingularityType.cusp.Index} {g : ℝ × ℝ → ℝ}
    (hg : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ g q) (g0 : g 0 = 0) (h₁ : fderiv ℝ g 0 (1, 0) ≠ 0)
    (h₂ : fderiv ℝ g 0 (0, 1) ≠ 0) (e : ℤˣ) (hψ : IsFlagChartAt ψ p) (h0 : ψ p = 0)
    (hS : ∀ᶠ y in 𝓝 p, y ∈ R → (y ∈ S ↔ ψ y ∈ Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ)
      (SingularityType.cusp.normalForm i) ∨ ψ y 0 = g (ψ y 1, ψ y 2)))
    (hL : ∀ᶠ y in 𝓝 p, y ∈ R → ∀ ε, y ∈ L ε ↔
      ψ y ∈ foldGraphic (SingularityType.cusp.normalForm i) ε ∨ ε = e ∧ ψ y 0 = g (ψ y 1, ψ y 2)) :
    ∃ Fs, (LocalKind.cusp 1).Model3D Fs ∧
      ∀ᶠ V in (𝓝 p).smallSets, p ∈ V → V ⊆ R → IsModelNbhd S L V Fs := by
  obtain ⟨σ, τ, χ, hχ, h0', hy⟩ := exists_isFlagChartAt_cuspFold hg g0 h₁ h₂ i
  exact ⟨_, ⟨i, e, σ, τ, rfl⟩, eventually_isModelNbhd_of_arc
    (h := fun u v => ((σ : ℤ) : ℝ) * u + ((τ : ℤ) : ℝ) * v) (by fun_prop) hψ h0 hS hL hχ h0' hy⟩

/-- A fold surface that crosses an arc of 2D Morse points transversely has small normal coordinate
neighbourhoods. -/
theorem exists_model_morseFold {i : SingularityType.morse2D.Index} {g : ℝ × ℝ → ℝ}
    (hg : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ g q) (g0 : g 0 = 0) (hd : fderiv ℝ g 0 (0, 1) ≠ 0) (e : ℤˣ)
    (hψ : IsFlagChartAt ψ p) (h0 : ψ p = 0)
    (hS : ∀ᶠ y in 𝓝 p, y ∈ R → (y ∈ S ↔ ψ y ∈ Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ)
      (SingularityType.morse2D.normalForm i) ∨ ψ y 0 = g (ψ y 1, ψ y 2)))
    (hL : ∀ᶠ y in 𝓝 p, y ∈ R → ∀ ε, y ∈ L ε ↔
      ψ y ∈ foldGraphic (SingularityType.morse2D.normalForm i) ε ∨
        ε = e ∧ ψ y 0 = g (ψ y 1, ψ y 2)) :
    ∃ Fs, (LocalKind.folds 2).Model3D Fs ∧
      ∀ᶠ V in (𝓝 p).smallSets, p ∈ V → V ⊆ R → IsModelNbhd S L V Fs := by
  obtain ⟨a, b⟩ : ℤˣ × ℤˣ := i
  obtain ⟨σ, χ, hχ, h0', hy⟩ := exists_isFlagChartAt_morseFold hg g0 hd a
  refine ⟨_, Or.inr (Or.inr ⟨(a, b), e, σ, rfl⟩), eventually_isModelNbhd_of_arc
    (h := fun _ v => ((σ : ℤ) : ℝ) * v) (by fun_prop) hψ h0 hS hL hχ h0' (hy.mono fun y hy => ?_)⟩
  have ha : ((a : ℤ) : ℝ) ≠ 0 := by exact_mod_cast a.ne_zero
  have hb : ((b : ℤ) : ℝ) ≠ 0 := by exact_mod_cast b.ne_zero
  rw [MorseForm.normalForm_morse2D, MorseForm.graphic_morseF hb]
  refine ⟨hy.1, fun δ => ?_, hy.2.2⟩
  rw [MorseForm.foldGraphic_morseF ha hb]
  show _ ∧ _ ↔ _ ∧ _
  rw [← hy.1]
  refine and_congr_right fun h => ?_
  obtain ⟨r, hr, hr'⟩ := hy.2.1 h
  rw [hr', mul_left_comm, ← mul_neg r, mul_pos_iff_of_pos_left hr]

end ComplementaryLemmas.FoldGraphic
