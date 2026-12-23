/-
The class of a threading in the 3-sphere as a multiple of the class of the empty link.
-/
import Canon.Bridge.Proofs.Export.TQFT.SurgeryFunctional
import Canon.Lemmas.Skein.ThreadIsotopy
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Transfer.BandThreading

/-!
# Threadings in the 3-sphere

A threading along strips of the 3-sphere which a rotation moves into the image of space is the
bracket of the threading in space times the class of the empty link.

## Main results

* `Export.threadFamily_congr_strip`: a threading depends only on the values on the strips.
* `Export.threadFamily_sphere_eq_smul`: the class of a threading in the sphere.
* `Export.exists_surgeryPairFunctional_sphere`, `Export.exists_surgeryFunctional_sphere`: the
  functional of a surgery, with the bracket read in the skein module of the sphere.
* `Export.smul_mk_empty_sphere_injective`: scalars act freely on the empty link of the sphere.
-/

open scoped Manifold ContDiff
open Set Metric Polynomial

noncomputable section

namespace Export

open Skein

section Congr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {R : Type*} [CommRing R]

/-- A threading depends on the maps only through their values on the strips of width one. -/
theorem threadFamily_congr_strip (o : Manifold.Orientation I M) (A : Rˣ) {n : ℕ}
    (P : Fin n → R[X]) {b b' : Fin n → ℝ × ℝ → M}
    (h : ∀ i q, |q.2| ≤ 1 → b i q = b' i q) : threadFamily o A P b = threadFamily o A P b' := by
  unfold threadFamily
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2
  unfold cable
  refine congrArg (FramedLink.ofSet I) (Set.ext fun x => ?_)
  exact exists_congr fun i => exists_congr fun s => exists_congr fun t =>
    and_congr_right fun ht => by rw [h i (s, t) (parallelStrip_subset _ ht)]

end Congr

/-- **A threading in the 3-sphere.**  If the end of a path of rotations carries the strips `d` of
the sphere to the images of the bands `c` of space, then the threading along `d` is the bracket of
the threading along `c` times the class of the empty link. -/
theorem threadFamily_sphere_eq_smul {K : Type*} [CommRing K] (a : Kˣ) {n : ℕ} (P : Fin n → K[X])
    {R : ℝ → EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hR0 : R 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4)))
    (hRs : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 4) => R q.1 q.2)
    {c : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hc : IsBandFamily (𝓡 3) c)
    {d : Fin n → ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hd : ∀ i q, |q.2| ≤ 1 → Knot.stereoInv (c i q) = Manifold.sphereEquiv (R 1) (d i q)) :
    threadFamily (Manifold.sphereOrientation 3) a P d =
      SkeinModule.bracketEquiv a (threadFamily (Manifold.Orientation.euclidean 3) a P c) •
        SkeinModule.mk (Manifold.sphereOrientation 3) K a ∅ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hj := Knot.contMDiff_stereoInv
  have hinj := Knot.stereoInv_injective
  have hjo := Knot.preserves_stereoInv
  -- pulling the rotation back
  let Θ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    Manifold.sphereEquiv (R 1).symm
  have hΘ : ∀ x, Θ (Manifold.sphereEquiv (R 1) x) = x :=
    (Manifold.sphereEquiv (R 1)).symm_apply_apply
  have hΘ' : ∀ x, Manifold.sphereEquiv (R 1) (Θ x) = x :=
    (Manifold.sphereEquiv (R 1)).apply_symm_apply
  rw [threadFamily_congr_strip _ a P (b := d) (b' := fun i q => Θ (Knot.stereoInv (c i q)))
    fun i q hq => by rw [hd i q hq, hΘ]]
  have h1 : threadFamily (Manifold.sphereOrientation 3) a P
      (fun i q => Θ (Knot.stereoInv (c i q))) =
      threadFamily (Manifold.sphereOrientation 3) a P fun i q => Knot.stereoInv (c i q) := by
    unfold threadFamily
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have hcb : IsBandFamily (𝓡 3) fun i q => Knot.stereoInv (c i q) :=
      hc.comp_of_preserves hj hinj hjo
    have hΘo : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Θ := by
      refine preserves_sphereEquiv_of_det_pos _ _ ?_
      have h := det_pos_of_path hR0 hRs 1
      have h' : LinearMap.det ((R 1).symm.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] _) *
          LinearMap.det ((R 1).toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] _) = 1 :=
        LinearEquiv.det_symm_mul_det _
      exact (pos_iff_pos_of_mul_pos (by rw [h']; exact one_pos)).2 h
    have hd' : IsBandFamily (𝓡 3) fun i q => Θ (Knot.stereoInv (c i q)) :=
      hcb.comp_of_preserves ((Manifold.contMDiff_sphereEquiv _).of_le le_top)
        (Manifold.sphereEquiv _).injective hΘo
    refine congrArg (fun q => Submodule.Quotient.mk (Finsupp.single q (1 : K)))
      (Quotient.sound (FramedLink.isotopic_of_coe_eq_image_sphereEquiv hR0 hRs ?_))
    rw [coe_cable hd' k, coe_cable hcb k]
    ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨Θ (Knot.stereoInv (c i (s, t))), ⟨i, s, t, ht, rfl⟩, hΘ' _⟩
    · rintro ⟨y, ⟨i, s, t, ht, rfl⟩, rfl⟩
      exact ⟨i, s, t, ht, (hΘ' _).symm⟩
  rw [h1, ← SkeinModule.map_thread_comp hj hinj hjo P hc]
  conv_lhs => rw [← (SkeinModule.bracketEquiv a).symm_apply_apply
    (threadFamily (Manifold.Orientation.euclidean 3) a P c)]
  show SkeinModule.map _ _ K a Knot.stereoInv
    (SkeinModule.bracketEquiv a (threadFamily (Manifold.Orientation.euclidean 3) a P c) •
      SkeinModule.mk (Manifold.Orientation.euclidean 3) K a ∅) = _
  rw [map_smul, SkeinModule.map_mk_of_coe_eq hj hinj hjo (L' := ∅)]
  simp only [FramedLink.coe_empty, image_empty]

/-- Scalars act freely on the class of the empty link of the 3-sphere. -/
theorem smul_mk_empty_sphere_injective {K : Type*} [CommRing K] (a : Kˣ)
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    Function.Injective fun z : K => z • SkeinModule.mk o K a ∅ := by
  intro z z' h
  obtain ⟨e, -, -, he, -⟩ := SkeinModule.exists_linearEquiv_sphere o a
  have := congrArg e h
  simpa [map_smul, he] using this

/-- **The pair functional of a surgery, read in the sphere.**  Surgery along the solid tori of a
tube gives a functional whose values are those of the pairs of the manifold and its links.  On the
image of bands off the closed tori the value, times the empty link, is the normalised threading of
the bands beside the radial strips of the tube with the Kirby colour. -/
theorem exists_surgeryPairFunctional_sphere {p : ℕ} {a : ℂˣ} (hp : 3 ≤ p)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) {k : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (T : Knot.Tube L.toLink) (hfr : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i)
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} (h : WRT.IsSurgeryAlong T o g) :
    ∃ Φ : SkeinModule o ℂ a →ₗ[ℂ] ℂ,
      (∀ (Λ : FramedLink (𝓡 3) M) (z : ℂ), WRT.IsPairValue p a M o Λ z →
        z = Φ (SkeinModule.mk o ℂ a Λ)) ∧
      ∀ (l : ℕ) (b : Fin l → ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        IsBandFamily (𝓡 3) b → (∀ j q, |q.2| ≤ 1 → b j q ∉ T.closedTube) →
        ∀ Λ : FramedLink (𝓡 3) M, (Λ : Set M) = g '' bandSet b →
          Φ (SkeinModule.mk o ℂ a Λ) • SkeinModule.mk (Manifold.sphereOrientation 3) ℂ a ∅ =
            (WRT.eta p a ^ (1 + k) * WRT.kappa p a ^ (-L.surgerySignature)) •
              threadFamily (Manifold.sphereOrientation 3) a
                (Fin.append (fun _ : Fin l => (X : ℂ[X]))
                  fun _ : Fin k => WRT.twistedColor a (WRT.levelColours p) 0)
                (Fin.append b fun i q => T.periodOne i (q.1, (q.2 : ℂ))) := by
  obtain ⟨Φ, hv, hΦ⟩ := exists_surgeryFunctional_bridge hp ha T hfr h
  refine ⟨Φ, hv, fun l b hb hbT Λ hΛ => ?_⟩
  obtain ⟨b', hb', hb'T, hev⟩ := Canon.exists_bandFamily_mem hb T.isClosed_closedTube.isOpen_compl
    fun j s u hu => hbT j (s, u) hu
  have hbb : ∀ j q, |q.2| ≤ 1 → b' j q = b j q := fun j q hq =>
    (hev j q.1 q.2 hq).eq_of_nhds
  obtain ⟨A, c, -, ⟨R, hR0, rfl, hRs⟩, hc, hcb, hcT, hval⟩ := hΦ l b' hb' hb'T
  have hset : bandSet b = bandSet b' := by
    ext x
    exact exists_congr fun j => exists_congr fun s => exists_congr fun t =>
      and_congr_right fun ht => by rw [hbb j (s, t) ht]
  rw [hval Λ (hset ▸ hΛ), threadFamily_sphere_eq_smul a _ hR0 hRs hc
    (d := Fin.append b fun i q => T.periodOne i (q.1, (q.2 : ℂ))), smul_smul]
  refine fun x q hq => ?_
  induction x using Fin.addCases with
  | left j => rw [Fin.append_left, hcb, hbb j q hq]
  | right i => rw [Fin.append_right, hcT i q hq]

/-- **The functional of a surgery, read in the sphere.**  Surgery along the solid tori of a tube
gives a functional whose value on the image of bands off the closed tori, times the empty link, is
the normalised threading of the bands beside the radial strips of the tube with the Kirby colour. -/
theorem exists_surgeryFunctional_sphere {p : ℕ} {a : ℂˣ} (hp : 3 ≤ p)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) {k : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (T : Knot.Tube L.toLink) (hfr : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i)
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} (h : WRT.IsSurgeryAlong T o g) :
    ∃ Φ : SkeinModule o ℂ a →ₗ[ℂ] ℂ,
      ∀ (l : ℕ) (b : Fin l → ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        IsBandFamily (𝓡 3) b → (∀ j q, |q.2| ≤ 1 → b j q ∉ T.closedTube) →
        ∀ Λ : FramedLink (𝓡 3) M, (Λ : Set M) = g '' bandSet b →
          Φ (SkeinModule.mk o ℂ a Λ) • SkeinModule.mk (Manifold.sphereOrientation 3) ℂ a ∅ =
            (WRT.eta p a ^ (1 + k) * WRT.kappa p a ^ (-L.surgerySignature)) •
              threadFamily (Manifold.sphereOrientation 3) a
                (Fin.append (fun _ : Fin l => (X : ℂ[X]))
                  fun _ : Fin k => WRT.twistedColor a (WRT.levelColours p) 0)
                (Fin.append b fun i q => T.periodOne i (q.1, (q.2 : ℂ))) :=
  let ⟨Φ, _, hΦ⟩ := exists_surgeryPairFunctional_sphere hp ha T hfr h
  ⟨Φ, hΦ⟩

end Export
