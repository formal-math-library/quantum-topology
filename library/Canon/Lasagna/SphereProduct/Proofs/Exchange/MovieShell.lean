/-
Framed diagrams over the cobordism of a movie of equations.
-/
import Canon.Lasagna.SphereProduct.Proofs.Exchange.TubeMovie
import Canon.Lemmas.Lasagna.Twist.Handle.Exists.FramedShell
import Canon.Lemmas.Lasagna.Twist.Handle.Exists.UpField
import Canon.Lemmas.Lasagna.Twist.Reduction.Framed
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Ball.ShellDiagram

/-!
# Framing the cobordism of a movie

A cobordism whose points are at each time the zeros of a movie of equations in a tube is framed by
every field of the coordinates along which the equations do not stand still.  If the field keeps
the time at both ends it gives a diagram in the shell between the framed links at the two ends.

## Main results

* `Knot.IsTubeMovie.exists_isShellOver`: the diagram between given framed links.
* `Knot.IsTubeMovie.exists_isShellOver_of_source`: the diagram out of a given framed link.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric
open Lasagna.GlTwo

noncomputable section

namespace Knot

variable {n m m' : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Fin n → ℝ × ℝ × ℂ → ℂ} {N : Fin n → ℝ × ℝ × ℂ → ℝ × ℝ × ℂ}
  {X : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {Y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'}

/-- The field of space-time given by fields of the coordinates of the tubes. -/
def Tube.spaceField (T : Tube L) (N : Fin n → ℝ × ℝ × ℂ → ℝ × ℝ × ℂ)
    (y : EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  ∑ j, T.onImage j (fun q : ℝ × ℝ × ℂ => (fderiv ℝ (T j) q.2 (N j q).2, (N j q).1)) (y.2, y.1)

/-- The field at a point of a tube. -/
theorem Tube.spaceField_apply (T : Tube L)
    (hN : ∀ j t θ z, N j (t, θ + 2 * Real.pi, z) = N j (t, θ, z)) (j : Fin n) (t : ℝ) (p : ℝ × ℂ) :
    T.spaceField N (T j p, t) = (fderiv ℝ (T j) p (N j (t, p)).2, (N j (t, p)).1) := by
  rw [Tube.spaceField, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · refine Tube.onImage_apply (fun t θ z => ?_) t p
    rw [hN, T.fderiv_apply_eq_of_apply_eq (T.periodic j θ z)]
  · rintro j' - hj
    rw [Tube.onImage, dif_neg]
    rintro ⟨p', h⟩
    exact hj (T.injective (show T j' (p'.1, p'.2) = T j (p.1, p.2) from h)).1

/-- The field is smooth on the image of the tubes. -/
theorem Tube.contDiffOn_spaceField (T : Tube L) (hNs : ∀ j, ContDiff ℝ ∞ (N j))
    (hN : ∀ j t θ z, N j (t, θ + 2 * Real.pi, z) = N j (t, θ, z)) :
    ContDiffOn ℝ ∞ (T.spaceField N) {y | ∃ j, y.1 ∈ range (T j)} := by
  rintro ⟨_, t⟩ ⟨j, p, rfl⟩
  refine ContDiffAt.contDiffWithinAt ?_
  have hf : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => (fderiv ℝ (T j) q.2 (N j q).2, (N j q).1) :=
    ((((T.contDiff_apply j).fderiv_right (m := ∞) (by simp)).comp contDiff_snd).clm_apply
      (contDiff_snd.comp (hNs j))).prodMk (contDiff_fst.comp (hNs j))
  have hp : ∀ t θ z, (fderiv ℝ (T j) (θ + 2 * Real.pi, z) (N j (t, θ + 2 * Real.pi, z)).2,
      (N j (t, θ + 2 * Real.pi, z)).1) = (fderiv ℝ (T j) (θ, z) (N j (t, θ, z)).2,
      (N j (t, θ, z)).1) := fun t θ z => by
    rw [hN, T.fderiv_apply_eq_of_apply_eq (T.periodic j θ z)]
  have h := Tube.contDiffAt_onImage (T := T) (j := j) hp (hf.contDiffAt (x := (t, p)))
  refine (h.comp (T j p, t) (contDiffAt_snd.prodMk contDiffAt_fst)).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_fst.tendsto (T j p, t)).eventually
    ((T.isOpen_range j).mem_nhds (mem_range_self p))] with ⟨x, u⟩ ⟨p', hp'⟩
  obtain rfl : T j p' = x := hp'
  rw [T.spaceField_apply hN]
  exact (Tube.onImage_apply (T := T) (j := j)
    (f := fun q : ℝ × ℝ × ℂ => (fderiv ℝ (T j) q.2 (N j q).2, (N j q).1)) hp u p').symm

namespace IsTubeMovie

/-- Beyond the ends too the cobordism consists of the zeros. -/
theorem mem_carrier_iff (hF : IsTubeMovie F) {T : Tube L} {S : LinkCobordism X Y}
    (hS : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ S.carrier ↔ x ∈ T.zeroSet fun j p => F j (t, p))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (x, t) ∈ S.carrier ↔ x ∈ T.zeroSet fun j p => F j (t, p) := by
  obtain ⟨δ, hδ, hrest⟩ := hF.rest
  obtain ⟨ε, hε, hb⟩ := S.bottom'
  obtain ⟨η, hη, ht⟩ := S.top'
  rcases lt_or_ge t 0 with h | h
  · rw [(hb t (by linarith)).1 x, ← (hb 0 hε).1 x, hS x 0 (by simp)]
    simp only [fun j p => (hrest j p t).1 (by linarith)]
  rcases le_or_gt t 1 with h' | h'
  · exact hS x t ⟨h, h'⟩
  · rw [(ht t (by linarith)).1 x, ← (ht 1 (by linarith)).1 x, hS x 1 (by simp)]
    simp only [fun j p => (hrest j p t).2 (by linarith)]

/-- **The field is nowhere tangent** to a cobordism made of the zeros, if the equations do not
stand still along it. -/
theorem spaceField_notMem_range (hF : IsTubeMovie F) {T : Tube L} {S : LinkCobordism X Y}
    (hS : ∀ x t, (x, t) ∈ S.carrier ↔ x ∈ T.zeroSet fun j p => F j (t, p))
    (hN : ∀ j t θ z, N j (t, θ + 2 * Real.pi, z) = N j (t, θ, z)) {V : Set (ℝ × ℝ)}
    {χ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} (hχ : IsPositiveChart S.carrier S.coframe V χ)
    {q : ℝ × ℝ} (hq : q ∈ V)
    (hNF : ∀ j p, F j ((χ q).2, p) = 0 →
      fderiv ℝ (F j) ((χ q).2, p) (N j ((χ q).2, p)) ≠ 0) :
    T.spaceField N (χ q) ∉
      LinearMap.range (fderiv ℝ χ q : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ) := by
  rintro ⟨v, hv⟩
  have hmem : ∀ r ∈ V, χ r ∈ S.carrier := fun r hr => hχ.mapsTo hr
  obtain ⟨j, p, h0, hp⟩ := (hS (χ q).1 (χ q).2).1 (hmem q hq)
  have hqp : ((χ q).2, (χ q).1) = ((χ q).2, T j p) := by rw [hp]
  have hg := Tube.contDiffAt_onImage (T := T) (j := j) (hF.periodic j)
    ((hF.contDiff j).contDiffAt (x := ((χ q).2, p)))
  have hd := hχ.differentiableAt hq
  have h1 := (hqp ▸ hg.differentiableAt (by simp) : DifferentiableAt ℝ (T.onImage j (F j))
    ((χ q).2, (χ q).1)).hasFDerivAt.comp q (hd.hasFDerivAt.snd.prodMk hd.hasFDerivAt.fst)
  have hev : (T.onImage j (F j) ∘ fun r => ((χ r).2, (χ r).1)) =ᶠ[𝓝 q] fun _ => (0 : ℂ) := by
    filter_upwards [hχ.isOpen.mem_nhds hq, hd.fst.continuousAt.preimage_mem_nhds
      ((T.isOpen_range j).mem_nhds ⟨p, hp⟩)] with r hr ⟨p', hp'⟩
    obtain ⟨j', p'', h0', hp''⟩ := (hS (χ r).1 (χ r).2).1 (hmem r hr)
    obtain ⟨rfl, -⟩ := T.injective
      (show T j' (p''.1, p''.2) = T j (p'.1, p'.2) from hp''.trans hp'.symm)
    show T.onImage j' (F j') ((χ r).2, (χ r).1) = 0
    rw [← hp'', Tube.onImage_apply (hF.periodic j')]
    exact h0'
  have h2 := h1.fderiv.symm.trans (hev.fderiv_eq.trans (fderiv_const_apply (0 : ℂ)))
  have h3 := DFunLike.congr_fun h2 v
  have hv' : fderiv ℝ χ q v = T.spaceField N (T j p, (χ q).2) := by
    rw [hp]
    exact hv
  rw [T.spaceField_apply hN] at hv'
  refine hNF j p h0 ?_
  have h4 := Tube.fderiv_onImage (T := T) (j := j) (hF.periodic j)
    ((hF.contDiff j).contDiffAt (x := ((χ q).2, p))) (N j ((χ q).2, p)).1 (N j ((χ q).2, p)).2
  refine h4.symm.trans ?_
  rw [← hqp]
  refine Eq.trans ?_ h3
  show _ = fderiv ℝ (T.onImage j (F j)) ((χ q).2, (χ q).1)
    ((fderiv ℝ χ q v).2, (fderiv ℝ χ q v).1)
  rw [hv']

/-- **The diagram over the cobordism of a movie.**  A cobordism whose points are the zeros of a
movie and a field of the coordinates along which the equations do not stand still, without time
component at the ends, give a diagram between the links framed by the field. -/
theorem exists_isShellOver (hF : IsTubeMovie F) {T : Tube L} {S : LinkCobordism X Y}
    (hS : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ S.carrier ↔ x ∈ T.zeroSet fun j p => F j (t, p))
    (hNs : ∀ j, ContDiff ℝ ∞ (N j))
    (hN : ∀ j t θ z, N j (t, θ + 2 * Real.pi, z) = N j (t, θ, z))
    (hNF : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, F j (t, p) = 0 →
      fderiv ℝ (F j) (t, p) (N j (t, p)) ≠ 0)
    {K K' : Lasagna.SphereLink}
    (hK : K.tangents = {v | ∃ i t, ∃ a : ℝ, 0 < a ∧ v = ⟨X.toSphere i t,
      a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (X.toSphere i) t (1 : ℝ)⟩})
    (hK' : K'.tangents = {v | ∃ i t, ∃ a : ℝ, 0 < a ∧ v = ⟨Y.toSphere i t,
      a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Y.toSphere i) t (1 : ℝ)⟩})
    (hn : ∀ v ∈ K.framing, ∃ j p, F j (0, p) = 0 ∧ (N j (0, p)).1 = 0 ∧
      v = Lasagna.spaceVec (T j p) (fderiv ℝ (T j) p (N j (0, p)).2))
    (hn' : ∀ v ∈ K'.framing, ∃ j p, F j (1, p) = 0 ∧ (N j (1, p)).1 = 0 ∧
      v = Lasagna.spaceVec (T j p) (fderiv ℝ (T j) p (N j (1, p)).2)) :
    ∃ E : Lasagna.Diagram (fun _ : Unit => K) K', E.IsShellOver S := by
  have hS' := hF.mem_carrier_iff hS
  refine Lasagna.exists_isShellOver_of_field S hK hK' (ν := T.spaceField N)
    (O := {y | ∃ j, y.1 ∈ range (T j)}) ?_ ?_ (T.contDiffOn_spaceField hNs hN) ?_ ?_ ?_
  · simp only [ofPred_exists]
    exact isOpen_iUnion fun j => (T.isOpen_range j).preimage continuous_fst
  · rintro ⟨x, t⟩ ⟨hx, -⟩
    obtain ⟨j, p, -, hp⟩ := (hS' x t).1 hx
    exact ⟨j, p, hp⟩
  · exact fun V χ hχ q hq hqS => hF.spaceField_notMem_range hS' hN hχ hq
      fun j p h => hNF j _ hqS.2 p h
  · intro v hv
    obtain ⟨j, p, h0, h1, rfl⟩ := hn v hv
    refine ⟨T j p, ?_, ?_, ?_⟩
    · obtain ⟨ε, hε, hb⟩ := S.bottom'
      exact ((hb 0 hε).1 _).1 ((hS' _ 0).2 ⟨j, p, h0, rfl⟩)
    · rw [T.spaceField_apply hN]
      exact h1
    · rw [T.spaceField_apply hN]
      rfl
  · intro v hv
    obtain ⟨j, p, h0, h1, rfl⟩ := hn' v hv
    refine ⟨T j p, ?_, ?_, ?_⟩
    · obtain ⟨ε, hε, hb⟩ := S.top'
      exact ((hb 1 (by linarith)).1 _).1 ((hS' _ 1).2 ⟨j, p, h0, rfl⟩)
    · rw [T.spaceField_apply hN]
      exact h1
    · rw [T.spaceField_apply hN]
      rfl

/-- **The diagram out of a framed link over the cobordism of a movie**, the framing of its end
being given by the field. -/
theorem exists_isShellOver_of_source (hF : IsTubeMovie F) {T : Tube L} {S : LinkCobordism X Y}
    (hS : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ S.carrier ↔ x ∈ T.zeroSet fun j p => F j (t, p))
    (hNs : ∀ j, ContDiff ℝ ∞ (N j))
    (hN : ∀ j t θ z, N j (t, θ + 2 * Real.pi, z) = N j (t, θ, z))
    (hNF : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, F j (t, p) = 0 →
      fderiv ℝ (F j) (t, p) (N j (t, p)) ≠ 0)
    {K : Lasagna.SphereLink}
    (hK : K.tangents = {v | ∃ i t, ∃ a : ℝ, 0 < a ∧ v = ⟨X.toSphere i t,
      a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (X.toSphere i) t (1 : ℝ)⟩})
    (hn : ∀ v ∈ K.framing, ∃ j p, F j (0, p) = 0 ∧ (N j (0, p)).1 = 0 ∧
      v = Lasagna.spaceVec (T j p) (fderiv ℝ (T j) p (N j (0, p)).2))
    (hn' : ∀ j p, F j (1, p) = 0 → (N j (1, p)).1 = 0) :
    ∃ (K' : Lasagna.SphereLink) (E : Lasagna.Diagram (fun _ : Unit => K) K'),
      K'.tangents = {v | ∃ i t, ∃ a : ℝ, 0 < a ∧ v = ⟨Y.toSphere i t,
        a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Y.toSphere i) t (1 : ℝ)⟩} ∧ E.IsShellOver S := by
  have hY : Y.carrier ⊆ T.zeroSet fun j p => F j (1, p) := fun x hx => by
    obtain ⟨ε, hε, hb⟩ := S.top'
    exact (hS x 1 (by simp)).1 (((hb 1 (by linarith)).1 x).2 hx)
  have hV : Lasagna.IsFramingField Y fun i s => (T.spaceField N (Y i s, 1)).1 := by
    refine ⟨fun i => contDiff_iff_contDiffAt.2 fun s => ?_, fun i s => ?_, fun i s a h => ?_⟩
    · obtain ⟨j, p, -, hp⟩ := hY (Y.mem_carrier.2 ⟨i, s, rfl⟩)
      refine contDiffAt_fst.comp s (((T.contDiffOn_spaceField hNs hN).contDiffAt ?_).comp s
        ((Y.contDiff i).contDiffAt.prodMk contDiffAt_const))
      filter_upwards [(continuous_fst.tendsto (Y i s, (1 : ℝ))).eventually
        ((T.isOpen_range j).mem_nhds ⟨p, hp⟩)] with y hy using ⟨j, hy⟩
    · show (T.spaceField N (Y i (s + 2 * Real.pi), 1)).1 = _
      rw [Y.periodic i s]
    · obtain ⟨j, p, h0, hp⟩ := hY (Y.mem_carrier.2 ⟨i, s, rfl⟩)
      obtain ⟨v, hv⟩ := (T.bijective_fderiv j p).2 (deriv (Y i) s)
      rw [← hv, ← hp, T.spaceField_apply hN, ← map_smul] at h
      have h1 := (T.bijective_fderiv j p).1 h
      refine hNF j 1 (by simp) p h0 ?_
      have h2 : N j (1, p) = a • ((0 : ℝ), v) := Prod.ext (by simp [hn' j p h0]) h1.symm
      rw [h2, map_smul, hF.fderiv_eq_zero T hY hp hv, smul_zero]
  obtain ⟨K', hK'⟩ := Lasagna.exists_isFramedBy Y hV
  have hKt : K'.tangents = {v | ∃ i t, ∃ a : ℝ, 0 < a ∧ v = ⟨Y.toSphere i t,
      a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Y.toSphere i) t (1 : ℝ)⟩} := by
    rw [hK'.tangents_eq]
    simp only [FurtherProofs.HaydenSundberg.velocity_toSphere]
  obtain ⟨E, hE⟩ := hF.exists_isShellOver hS hNs hN hNF hK hKt hn fun v hv => by
    rw [hK'.framing_eq] at hv
    obtain ⟨i, s, rfl⟩ := hv
    obtain ⟨j, p, h0, hp⟩ := hY (Y.mem_carrier.2 ⟨i, s, rfl⟩)
    exact ⟨j, p, h0, hn' j p h0, by rw [← hp, T.spaceField_apply hN]⟩
  exact ⟨K', E, hKt, hE⟩

end IsTubeMovie

end Knot

end
