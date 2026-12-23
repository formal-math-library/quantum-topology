/-
Lemmas only: framings of tori with an added pair of circles that are products at one crossing.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.CrossingFields
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.SplitFrame
import Canon.Lemmas.FloerAnalysis.Stab.SplitData

/-!
# Framings with an added pair of circles

Two new circles that meet at two points `c`, `c'` and miss the old circles of their families
extend framings of the old tori to framings of the new tori: each frame is completed by a field
of directions along the new circle.  At `c` the fields are those of a crossing coordinate, so
that the framings are there the product framings of a flat crossing; near `c'` the second field
is scaled by a positive function, so that there too the frames differ by a rotation.

## Main results

* `FarFloer.Signs.gluedFrame_smul_spec`: a glued frame with its new column scaled.
* `FarFloer.Signs.exists_pairFramedTori`: the framings.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter SymmetricProductSpace HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.Stab

noncomputable section

namespace FarFloer.Signs

section Scale

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {e : OpenPartialHomeomorph S S'} {W A : Set S'} {ξ : S' → ℂ} {a : Fin d → Set S}
  {T : Set (SymmetricProductSpace S' (d + 1))}

/-- The map that scales the last component by a real number. -/
def scaleLast (d : ℕ) (t : ℝ) : (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ) :=
  blockMap (lastSplitting d) 1 0 + t • blockMap (lastSplitting d) 0 1

/-- The value of the scaling. -/
theorem scaleLast_apply (t : ℝ) (v : Fin (d + 1) → ℂ) : scaleLast d t v =
    (lastSplitting d).inl ((lastSplitting d).fst v) +
      (lastSplitting d).inr (t • (lastSplitting d).snd v) := by
  simp [scaleLast, blockMap]

/-- The scaling keeps the real vectors. -/
theorem scaleLast_mem_realVectors (t : ℝ) {v : Fin (d + 1) → ℂ} (hv : v ∈ realVectors (d + 1)) :
    scaleLast d t v ∈ realVectors (d + 1) := fun k => by
  obtain ⟨h1, h2⟩ := (lastSplitting d).fst_snd_mem_realVectors hv
  have h1' := (lastSplitting d).inl_mem_realVectors h1 k
  have h2' := (lastSplitting d).inr_mem_realVectors
    (w := t • (lastSplitting d).snd v) (fun i => by simp [h2 i]) k
  rw [scaleLast_apply, Pi.add_apply, Complex.add_im, h1', h2', add_zero]

/-- Scalings compose. -/
theorem scaleLast_scaleLast (t t' : ℝ) (v : Fin (d + 1) → ℂ) :
    scaleLast d t (scaleLast d t' v) = scaleLast d (t * t') v := by
  simp [scaleLast_apply, smul_smul]

/-- The scaling by one is the identity. -/
theorem scaleLast_one (v : Fin (d + 1) → ℂ) : scaleLast d 1 v = v := by
  simp [scaleLast_apply, FibreSplitting.inl_add_inr]

variable (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source)
  (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target)

include he hes in
/-- The glued frame with the field scaled is the glued frame after the scaling. -/
theorem gluedFrame_smul_gluePoint (hW : IsOpen W) (hd : Disjoint e.target W) (m : S' → ℝ)
    (frame : SymmetricProductSpace S d → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))
    {q : SymmetricProductSpace S d × S'} (hq : q ∈ piece d e W) (v : Fin (d + 1) → ℂ) :
    gluedFrame e W hW hd (fun p => ξ p * m p) frame (gluePoint e q) v =
      gluedFrame e W hW hd ξ frame (gluePoint e q) (scaleLast d (m q.2) v) := by
  rw [gluedFrame_gluePoint he hes hW hd frame hq, gluedFrame_gluePoint he hes hW hd frame hq]
  refine congrArg (glueDeriv e q) ?_
  rw [scaleLast_apply]
  simp [blockMap, smul_smul, ← Complex.coe_smul]

include he hes in
/-- **A glued frame with its new column scaled** by a smooth function without zeros is a frame of
the glued torus. -/
theorem gluedFrame_smul_spec (hW : IsOpen W) (hd : Disjoint e.target W) (hAW : A ⊆ W)
    (ha : ∀ i, a i ⊆ e.source) (hT : T = torus (Fin.cons A fun i => e '' a i))
    (hflat : ∀ p ∈ A, ∃ ψ : OpenPartialHomeomorph S' ℂ, p ∈ ψ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ ψ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target ∧
      (∀ q ∈ ψ.source ∩ A, ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ q (ξ q * v : ℂ) = v) ∧
      ∀ q ∈ ψ.source, q ∈ A ↔ (ψ q).im = 0)
    {frame : SymmetricProductSpace S d → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (hbij : ∀ x ∈ torus a, Function.Bijective (frame x))
    (himg : ∀ x ∈ torus a, frame x '' realVectors d = tangentVectors (torus a) x)
    (hext : ExtendsLocallyAlong (torus a) frame)
    {m : S' → ℝ} (hm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ m) (hm0 : ∀ p, m p ≠ 0) :
    (∀ y ∈ T, Function.Bijective (gluedFrame e W hW hd (fun p => ξ p * m p) frame y) ∧
      gluedFrame e W hW hd (fun p => ξ p * m p) frame y '' realVectors (d + 1) =
        tangentVectors T y) ∧
      ExtendsLocallyAlong T (gluedFrame e W hW hd (fun p => ξ p * m p) frame) := by
  obtain ⟨hs, hse⟩ := gluedFrame_spec he hes hW hd hAW ha hT hflat hbij himg hext
  set σ := splitChart (d := d) e hW hd
  have hmem : ∀ y ∈ T, ∃ q ∈ piece d e W, gluePoint e q = y := fun y hy => by
    rw [hT, torus_cons] at hy
    obtain ⟨⟨x, p⟩, ⟨hx, hp⟩, rfl⟩ := hy
    exact ⟨(x, p), mem_piece_of_mem_torus ha hx (hAW hp), rfl⟩
  have hinv : ∀ t : ℝ, t ≠ 0 → ∀ v, scaleLast d t (scaleLast d t⁻¹ v) = v := fun t ht v => by
    rw [scaleLast_scaleLast, mul_inv_cancel₀ ht, scaleLast_one]
  refine ⟨fun y hy => ?_, fun y₀ hy₀ => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := hmem y hy
    have hv := gluedFrame_smul_gluePoint (ξ := ξ) he hes hW hd m frame hq
    rw [funext hv]
    refine ⟨(hs _ hy).1.comp ⟨fun v w h => ?_, fun v => ⟨_, hinv _ (hm0 q.2) v⟩⟩, ?_⟩
    · have h' := congrArg (scaleLast d (m q.2)⁻¹) h
      simp only [scaleLast_scaleLast, inv_mul_cancel₀ (hm0 q.2), scaleLast_one] at h'
      exact h'
    · rw [← image_image (g := gluedFrame e W hW hd ξ frame (gluePoint e q))
        (f := scaleLast d (m q.2))]
      refine Eq.trans (congrArg (image _) (subset_antisymm ?_ fun v hv' => ?_)) (hs _ hy).2
      · rintro _ ⟨v, hv', rfl⟩
        exact scaleLast_mem_realVectors _ hv'
      · exact ⟨_, scaleLast_mem_realVectors _ hv', hinv _ (hm0 q.2) v⟩
  obtain ⟨O, hO, hy₀O, hOs, f, hf, hfz⟩ := hse y₀ hy₀
  have hyσ : y₀ ∈ σ.target := by
    obtain ⟨q, hq, rfl⟩ := hmem y₀ hy₀
    exact σ.map_source (by rw [splitChart_source]; exact hq)
  set E := extChartAt 𝓘(ℝ, Fin (d + 1) → ℂ) y₀
  refine ⟨O ∩ σ.target, hO.inter σ.open_target, ⟨hy₀O, hyσ⟩, inter_subset_left.trans hOs,
    fun ζ => (f ζ).comp (scaleLast d (m (σ.symm (E.symm ζ)).2)), ?_, ?_⟩
  · refine ContDiffOn.clm_comp (hf.mono (image_mono inter_subset_left)) ?_
    refine contDiffOn_const.add (ContDiffOn.smul
      (f := fun ζ => m (σ.symm (E.symm ζ)).2) ?_ contDiffOn_const)
    rintro _ ⟨z, ⟨hzO, hzσ⟩, rfl⟩
    have hz : z ∈ E.source := hOs hzO
    have hEs : ContMDiffAt 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ E.symm (E z) :=
      (contMDiffOn_extChartAt_symm y₀).contMDiffAt
        ((isOpen_extChartAt_target _).mem_nhds (E.map_source hz))
    have hσs : ContMDiffAt 𝓘(ℝ, Fin (d + 1) → ℂ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) ∞ σ.symm
        (E.symm (E z)) := by
      rw [E.left_inv hz]
      exact (contMDiffOn_splitChart_symm e hW hd he hes).contMDiffAt
        (σ.open_target.mem_nhds hzσ)
    exact (contMDiffAt_iff_contDiffAt.1 (hm.contMDiffAt.comp _
      (contMDiffAt_snd.comp _ (hσs.comp (g := σ.symm) (f := E.symm) _ hEs)))).contDiffWithinAt
  · rintro z ⟨hzT, hzO, -⟩
    obtain ⟨q, hq, rfl⟩ := hmem z hzT
    have hE : E.symm (E (gluePoint e q)) = gluePoint e q := E.left_inv (hOs hzO)
    have hσq : σ.symm (gluePoint e q) = q := by
      rw [← coe_splitChart e hW hd]
      exact σ.left_inv (by rw [splitChart_source]; exact hq)
    ext1 v
    show chartDeriv y₀ (gluePoint e q)
        (gluedFrame e W hW hd (fun p => ξ p * m p) frame (gluePoint e q) v) = _
    rw [gluedFrame_smul_gluePoint he hes hW hd m frame hq]
    simp only [E, hE, hσq, ContinuousLinearMap.comp_apply]
    exact DFunLike.congr_fun (hfz _ ⟨hzT, hzO⟩) _

end Scale

section Pair

variable {d : ℕ}

/-- A rotation with a further angle added splits. -/
theorem endRotation_snoc_block (a : Fin d → ℝ) (θ : ℝ) (s : ℝ) :
    TR.endRotation (Fin.snoc a θ) s =
      blockMap (lastSplitting d) (TR.endRotation a s) (TR.endRotation (fun _ => θ) s) := by
  ext z k
  refine Fin.lastCases ?_ (fun i => ?_) k <;>
    simp [blockMap, lastSplitting, FibreSplitting.inl, FibreSplitting.inr, FibreSplitting.fst,
      FibreSplitting.snd, TR.endRotation_apply, Fin.init]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S]

/-- Glued frames by two partial identities differ at a point of both pieces by the rotation when
the frames and the fields do. -/
theorem gluedFrame_rotation {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
    [Nonempty S'] {e e' : OpenPartialHomeomorph S S'} {W W' : Set S'}
    (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source) (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target)
    (he' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e' e'.source)
    (hes' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e'.symm e'.target)
    (hW : IsOpen W) (hd : Disjoint e.target W) (hW' : IsOpen W') (hd' : Disjoint e'.target W')
    (heq : gluePoint (d := d) e = gluePoint e') {x : SymmetricProductSpace S d} {p : S'}
    (hq : (x, p) ∈ piece d e W) (hq' : (x, p) ∈ piece d e' W')
    {frame frame' : SymmetricProductSpace S d → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    {a : Fin d → ℝ} (hrot : ∀ v, frame x v = frame' x (TR.endRotation a 1 v))
    {ξ η : S' → ℂ} {θ : ℝ} (hfield : ∀ w : ℂ, ξ p * w = η p * (Complex.exp (θ * Complex.I) * w))
    (v : Fin (d + 1) → ℂ) :
    gluedFrame e W hW hd ξ frame (gluePoint e (x, p)) v =
      gluedFrame e' W' hW' hd' η frame' (gluePoint e (x, p))
        (TR.endRotation (Fin.snoc a θ) 1 v) := by
  rw [gluedFrame_gluePoint he hes hW hd frame hq, endRotation_snoc_block, heq,
    gluedFrame_gluePoint he' hes' hW' hd' frame' hq',
    show glueDeriv e (x, p) = glueDeriv e' (x, p) by rw [glueDeriv, glueDeriv, heq]]
  refine congrArg (glueDeriv e' (x, p)) ?_
  rw [← (lastSplitting d).inl_add_inr (blockMap (lastSplitting d)
      ((frame x).restrictScalars ℝ) (scalarBlock (ξ p)) v),
    ← (lastSplitting d).inl_add_inr (blockMap (lastSplitting d)
      ((frame' x).restrictScalars ℝ) (scalarBlock (η p)) _)]
  simp only [fst_blockMap, snd_blockMap]
  rw [show scalarBlock (η p) (TR.endRotation (fun _ => θ) 1 ((lastSplitting d).snd v)) =
    scalarBlock (ξ p) ((lastSplitting d).snd v) from funext fun i => by
      simp [scalarBlock_apply, TR.endRotation_apply, hfield]]
  rw [show (frame x).restrictScalars ℝ ((lastSplitting d).fst v) = _ from hrot _]
  rfl

omit [Nonempty S] [CompactSpace S] in
/-- Two compact families in disjoint pieces: an inclusion of one and a neighbourhood of the
other. -/
theorem exists_piece {A : Set S} {a : Fin d → Set S} (hA : IsCompact A)
    (ha : ∀ i, IsCompact (a i)) (h : ∀ i, Disjoint A (a i)) :
    ∃ (U W : Set S) (hU : IsOpen U), IsOpen W ∧ Disjoint U W ∧ A ⊆ W ∧
      ∀ i, a i ⊆ ((OpenPartialHomeomorph.refl S).restrOpen U hU).source := by
  obtain ⟨W, U, hW, hU, hAW, haU, hd⟩ := SeparatedNhds.of_isCompact_isCompact hA
    (isCompact_iUnion ha) (disjoint_iUnion_right.2 h)
  exact ⟨U, W, hU, hW, hd.symm, hAW,
    fun i q hq => ⟨mem_univ q, haU (mem_iUnion_of_mem i hq)⟩⟩

omit [RiemannSurface S] [Nonempty S] [CompactSpace S] [ChartedSpace ℂ S] in
/-- A common point of the tori with the new sets is a common point of the old with a common point
of the new. -/
theorem exists_split_pair {A B : Set S} {a b : Fin d → Set S} (hAb : ∀ i, Disjoint A (b i))
    {y : SymmetricProductSpace S (d + 1)}
    (hy : y ∈ torus (Fin.cons A a) ∩ torus (Fin.cons B b)) :
    ∃ x p, x ∈ torus a ∩ torus b ∧ p ∈ A ∩ B ∧
      gluePoint (OpenPartialHomeomorph.refl S) (x, p) = y := by
  have himg : ∀ a : Fin d → Set S, (fun i => (OpenPartialHomeomorph.refl S) '' a i) = a :=
    fun a => funext fun i => image_id' _
  have hT : ∀ (A : Set S) (a : Fin d → Set S), torus (Fin.cons A a) =
      gluePoint (OpenPartialHomeomorph.refl S) '' (torus a ×ˢ A) := fun A a => by
    rw [← torus_cons, himg]
  rw [hT, hT] at hy
  obtain ⟨⟨⟨x, p⟩, ⟨hx, hp⟩, rfl⟩, ⟨x', p'⟩, ⟨hx', hp'⟩, he⟩ := hy
  have hpts := congrArg points he
  simp only [points_gluePoint, OpenPartialHomeomorph.refl_apply, id_eq, Multiset.map_id'] at hpts
  have hpp : p = p' := by
    rcases Multiset.mem_cons.1 (hpts ▸ Multiset.mem_cons_self _ _ : p ∈ p' ::ₘ points x') with h | h
    · exact h
    · obtain ⟨g, hg, rfl⟩ := hx'
      obtain ⟨k, hk⟩ := mem_points_mk.1 h
      exact absurd (hk ▸ hg k) (disjoint_left.1 (hAb k) hp)
  subst hpp
  obtain rfl : x' = x := SymmetricProductSpace.ext ((Multiset.cons_inj_right _).1 hpts)
  exact ⟨x', p, ⟨hx, hx'⟩, ⟨hp, hp'⟩, rfl⟩

/-- Real multiples of two independent vectors have a ratio that is not real. -/
theorem im_div_ne_zero {r r' : ℝ} (hr : r ≠ 0) (hr' : r' ≠ 0) {v w : ℂ}
    (h : ((starRingEnd ℂ) v * w).im ≠ 0) : ((r * v : ℂ) / (r' * w)).im ≠ 0 := by
  intro h0
  refine h ?_
  have hw : w ≠ 0 := fun hw => h (by simp [hw])
  have hr'' : (r' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr'
  set ρ := (r * v : ℂ) / (r' * w)
  have h1 : (r * v : ℂ) = ρ * (r' * w) := (div_mul_cancel₀ _ (mul_ne_zero hr'' hw)).symm
  have hv : v = ((ρ.re * r' / r : ℝ) : ℂ) * w := by
    have hρ : ρ = (ρ.re : ℂ) := Complex.ext rfl (by simp [h0])
    rw [hρ] at h1
    have hr''' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
    push_cast
    field_simp
    linear_combination h1
  rw [hv, map_mul, Complex.conj_ofReal, mul_assoc, Complex.im_ofReal_mul,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_im, mul_zero]

omit [Nonempty S] in
/-- A positive smooth function with the value one at a point and a given one at another. -/
theorem exists_posFunction {c c' : S} (hne : c ≠ c') {k : ℝ} (hk : 0 < k) :
    ∃ m : S → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ m ∧ (∀ q, 0 < m q) ∧ m c = 1 ∧ m c' = k := by
  obtain ⟨χ, hχ, hχI, hχ0, hχ1⟩ := exists_cutoff (S' := S) (A := {c'}) (K := {c}ᶜ)
    isClosed_singleton (by
      rw [isOpen_compl_singleton.interior_eq]
      exact singleton_subset_iff.2 hne.symm)
  refine ⟨fun q => 1 + χ q * (k - 1),
    (contDiff_const.add (contDiff_id.mul contDiff_const) :
      ContDiff ℝ ∞ fun x : ℝ => 1 + x * (k - 1)).contMDiff.comp hχ, fun q => ?_,
    by simp [hχ0 c (by simp)], by simp [hχ1.self_of_nhdsSet c' rfl]⟩
  obtain ⟨h0, h1⟩ := hχI q
  show 0 < 1 + χ q * (k - 1)
  rcases lt_or_ge (χ q) 1 with h | h
  · nlinarith
  · rw [le_antisymm h1 h]
    linarith

variable {a b : Fin d → Set S} {α β : Circle → S} {c c' : S} {W₀ : Set S}
  {φ : OpenPartialHomeomorph S ℂ} {Tα Tβ : Set (SymmetricProductSpace S (d + 1))}

/-- **Framings with an added pair of circles** that are products at the crossing `c`: the fields
are those of a crossing coordinate there and straighten along the circles. -/
theorem exists_pairFramedTori {F : FramedTori (d := d) (torus a) (torus b)}
    (hF : F.ExtendsLocally) (ha : ∀ i, IsCompact (a i)) (hb : ∀ i, IsCompact (b i))
    (hα : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => α (Circle.exp θ))
    (hβ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => β (Circle.exp θ))
    (hαc : Continuous α) (hβc : Continuous β)
    (hαi : Function.Injective α) (hβi : Function.Injective β)
    (hαv : ∀ s, velocity α s ≠ 0) (hβv : ∀ s, velocity β s ≠ 0)
    (htr : ∀ s t, α s = β t → ((starRingEnd ℂ) (velocity α s) * velocity β t).im ≠ 0)
    (hαa : ∀ i, Disjoint (range α) (a i)) (hβb : ∀ i, Disjoint (range β) (b i))
    (hαb : ∀ i, Disjoint (range α) (b i))
    (hinter : range α ∩ range β = {c, c'}) (hne : c ≠ c')
    (hφ : IsCrossingCoord φ W₀ (range α) (range β) c)
    (hTα : Tα = torus (Fin.cons (range α) a)) (hTβ : Tβ = torus (Fin.cons (range β) b)) :
    ∃ (ξ η : S → ℂ) (F' : FramedTori (d := d + 1) Tα Tβ), F'.ExtendsLocally ∧
      η c = Complex.I * ξ c ∧
      (∀ p ∈ range α, ∃ ψ : OpenPartialHomeomorph S ℂ, p ∈ ψ.source ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ ψ.source ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target ∧
        (∀ q ∈ ψ.source ∩ range α, ∀ v : ℂ,
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ q (ξ q * v : ℂ) = v) ∧
        ∀ q ∈ ψ.source, q ∈ range α ↔ (ψ q).im = 0) ∧
      (∀ p ∈ range β, ∃ ψ : OpenPartialHomeomorph S ℂ, p ∈ ψ.source ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ ψ.source ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target ∧
        (∀ q ∈ ψ.source ∩ range β, ∀ v : ℂ,
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ q (η q * v : ℂ) = v) ∧
        ∀ q ∈ ψ.source, q ∈ range β ↔ (ψ q).im = 0) ∧
      (∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm 0 v = (ξ c * v : ℂ)) ∧
      (∀ z ∈ torus a, ∀ v, F'.frameα (gluePoint (OpenPartialHomeomorph.refl S) (z, c)) v =
        glueDeriv (OpenPartialHomeomorph.refl S) (z, c)
          (blockMap (lastSplitting d) ((F.frameα z).restrictScalars ℝ) (scalarBlock (ξ c)) v)) ∧
      (∀ z ∈ torus b, ∀ v, F'.frameβ (gluePoint (OpenPartialHomeomorph.refl S) (z, c)) v =
        glueDeriv (OpenPartialHomeomorph.refl S) (z, c)
          (blockMap (lastSplitting d) ((F.frameβ z).restrictScalars ℝ) (scalarBlock (η c)) v)) ∧
      ∀ z ∈ torus a ∩ torus b, F'.angle (gluePoint (OpenPartialHomeomorph.refl S) (z, c)) =
        withCrossing (F.angle z) := by
  classical
  obtain ⟨ξ, η, hcross, hA, hB, hφd, rα, rβ, hrα, hrβ, hξ, hη⟩ :=
    exists_crossingFields hα hβ hαi hβi hαv hβv hφ
  obtain ⟨UA, WA, hUA, hWA, hdA, hαW, haU⟩ := exists_piece (isCompact_range hαc) ha hαa
  obtain ⟨UB, WB, hUB, hWB, hdB, hβW, hbU⟩ := exists_piece (isCompact_range hβc) hb hβb
  set eA := (OpenPartialHomeomorph.refl S).restrOpen UA hUA with heA
  set eB := (OpenPartialHomeomorph.refl S).restrOpen UB hUB with heB
  have hdA' : Disjoint eA.target WA := hdA.mono_left fun q hq => hq.2
  have hdB' : Disjoint eB.target WB := hdB.mono_left fun q hq => hq.2
  have heAs : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω eA eA.source := contMDiffOn_id
  have heAt : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω eA.symm eA.target := contMDiffOn_id
  have heBs : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω eB eB.source := contMDiffOn_id
  have heBt : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω eB.symm eB.target := contMDiffOn_id
  have hTα' : Tα = torus (Fin.cons (range α) fun i => eA '' a i) := by
    simpa [eA] using hTα
  have hTβ' : Tβ = torus (Fin.cons (range β) fun i => eB '' b i) := by
    simpa [eB] using hTβ
  -- the ratio of the fields at the second point
  obtain ⟨⟨s, hs⟩, t, ht⟩ : c' ∈ range α ∩ range β := hinter ▸ Or.inr rfl
  set ρ : ℂ := ξ c' / η c' with hρ
  have hηne : η c' ≠ 0 := by
    rw [← ht, hη]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hrβ) (hβv t)
  have hρim : ρ.im ≠ 0 := by
    rw [hρ, ← hs, hξ, hs, ← ht, hη]
    exact im_div_ne_zero hrα hrβ (htr s t (hs.trans ht.symm))
  have hρ0 : ρ ≠ 0 := fun h => hρim (by rw [h]; rfl)
  -- a positive function, one at the first point and the modulus of the ratio at the second
  obtain ⟨m, hms, hmpos, hmc, hmc'⟩ := exists_posFunction hne (norm_pos_iff.2 hρ0)
  obtain ⟨hFA, hFAe⟩ := gluedFrame_spec heAs heAt hWA hdA' hαW haU hTα' hA F.bijective_α
    F.image_α hF.1
  obtain ⟨hFB, hFBe⟩ := gluedFrame_smul_spec heBs heBt hWB hdB' hβW hbU hTβ' hB F.bijective_β
    F.image_β hF.2 hms fun q => (hmpos q).ne'
  have hfun : (gluePoint (d := d) eA = gluePoint (OpenPartialHomeomorph.refl S)) ∧
      gluePoint (d := d) eB = gluePoint (OpenPartialHomeomorph.refl S) := ⟨rfl, rfl⟩
  set σ := splitChart (d := d) eA hWA hdA'
  have hσ : ∀ q ∈ piece d eA WA, σ.symm (gluePoint eA q) = q := fun q hq => by
    rw [← coe_splitChart eA hWA hdA']
    exact σ.left_inv (by rw [splitChart_source]; exact hq)
  have hgen : ∀ y ∈ Tα ∩ Tβ, ∃ x ∈ torus a ∩ torus b, ∃ p, (p = c ∨ p = c') ∧
      (x, p) ∈ piece d eA WA ∧ (x, p) ∈ piece d eB WB ∧ gluePoint eA (x, p) = y := fun y hy => by
    obtain ⟨x, p, hx, hp, rfl⟩ := exists_split_pair hαb (hTα ▸ hTβ ▸ hy)
    exact ⟨x, hx, p, by simpa using (hinter ▸ hp : p ∈ ({c, c'} : Set S)),
      mem_piece_of_mem_torus haU hx.1 (hαW hp.1), mem_piece_of_mem_torus hbU hx.2 (hβW hp.2), rfl⟩
  let θ : S → ℝ := fun p => if p = c then crossAngle 0 else ρ.arg
  refine ⟨ξ, η,
    { frameα := gluedFrame eA WA hWA hdA' ξ F.frameα
      frameβ := gluedFrame eB WB hWB hdB' (fun q => η q * m q) F.frameβ
      angle := fun y => Fin.snoc (F.angle (σ.symm y).1) (θ (σ.symm y).2)
      bijective_α := fun y hy => (hFA y hy).1
      bijective_β := fun y hy => (hFB y hy).1
      image_α := fun y hy => (hFA y hy).2
      image_β := fun y hy => (hFB y hy).2
      smooth_α := fun γ s hγ hm v => contMDiffOn_frame_of_extendsLocallyAlong hFAe hγ hm v
      smooth_β := fun γ s hγ hm v => contMDiffOn_frame_of_extendsLocallyAlong hFBe hγ hm v
      isGeneric := fun y hy k n => by
        obtain ⟨x, hx, p, hp, hqA, -, rfl⟩ := hgen y hy
        rw [hσ _ hqA]
        refine Fin.lastCases ?_ (fun i => ?_) k
        · simp only [Fin.snoc_last, θ]
          split_ifs
          · exact isGeneric_crossAngle 0 n
          · intro h
            have h1 := Complex.norm_mul_sin_arg ρ
            rw [h, Real.sin_int_mul_pi, mul_zero] at h1
            exact hρim h1.symm
        · simpa using F.isGeneric x hx i n
      rotation := fun y hy v => by
        obtain ⟨x, hx, p, hp, hqA, hqB, rfl⟩ := hgen y hy
        rw [hσ _ hqA]
        refine gluedFrame_rotation heAs heAt heBs heBt hWA hdA' hWB hdB' rfl hqA hqB
          (F.rotation x hx) (fun w => ?_) v
        rcases hp with rfl | rfl
        · rw [show θ p = crossAngle 0 from if_pos rfl, hmc, Complex.ofReal_one, mul_one, hcross,
            show ((crossAngle 0 : ℝ) : ℂ) = ((-(Real.pi / 2) : ℝ) : ℂ) from rfl]
          have h1 := I_mul_exp_crossAngle 1
          rw [Complex.ofReal_one, mul_one, Stab.turn_one] at h1
          linear_combination -(ξ p * w) * h1
        · rw [show θ p = ρ.arg from if_neg hne.symm, hmc', mul_assoc, ← mul_assoc (‖ρ‖ : ℂ),
            Complex.norm_mul_exp_arg_mul_I, ← mul_assoc, hρ, mul_div_cancel₀ _ hηne] },
    ⟨hFAe, hFBe⟩, hcross, hA, hB, hφd, fun z hz v => ?_, fun z hz v => ?_, fun z hz => ?_⟩
  · have hc : c ∈ range α := (hinter ▸ Or.inl rfl : c ∈ range α ∩ range β).1
    rw [← hfun.1, show glueDeriv (OpenPartialHomeomorph.refl S) (z, c) = glueDeriv eA (z, c) by
      rw [glueDeriv, glueDeriv, hfun.1]]
    exact gluedFrame_gluePoint heAs heAt hWA hdA' F.frameα
      (mem_piece_of_mem_torus haU hz (hαW hc)) v
  · have hc : c ∈ range β := (hinter ▸ Or.inl rfl : c ∈ range α ∩ range β).2
    dsimp only
    rw [← hfun.2, show glueDeriv (OpenPartialHomeomorph.refl S) (z, c) = glueDeriv eB (z, c) by
      rw [glueDeriv, glueDeriv, hfun.2]]
    rw [gluedFrame_gluePoint heBs heBt hWB hdB' F.frameβ
      (mem_piece_of_mem_torus hbU hz (hβW hc)) v]
    dsimp only
    rw [hmc, Complex.ofReal_one, mul_one]
  · have hc : c ∈ range α := (hinter ▸ Or.inl rfl : c ∈ range α ∩ range β).1
    dsimp only
    rw [← hfun.1, hσ _ (mem_piece_of_mem_torus haU hz.1 (hαW hc))]
    simp [θ, withCrossing]

end Pair

end FarFloer.Signs

end
