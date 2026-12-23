/-
Lemmas only: systems of orientations carried to the image of a marked diagram.
-/
import Canon.Lemmas.FloerApplications.Signs.Chain.Proofs.BlockedClass
import Canon.Lemmas.FloerApplications.Sutured.OrientationPullback
import Canon.Lemmas.FloerAnalysis.CONT.Family.PulledComplex

/-!
# Systems carried to an image diagram

Let `h` be an orientation preserving diffeomorphism of the surface of a marked diagram and `Φ` a
diffeomorphism of the symmetric products that is entrywise `h` on the two tori and homotopic to
it on Whitney discs.  Then `Φ` matches the classes that meet neither kind of points, and a system
of orientations for tamed paths gives one for the paths on the image whose pullbacks are tamed,
with the same signed counts.

## Main results

* `FarFloer.Signs.isBlockedClass_classImage_iff`: the classes are matched.
* `FarFloer.Signs.exists_pushed_system`: the system.
* `FarFloer.Signs.finite_unparametrizedModuli_pullbackPath`: finitely many orbits.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.SymFamily
  FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.Signs

variable {D : PointedDiagram} {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
  [RiemannSurface T] [Nonempty T] {h : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T}
  {hh : IsOrientationPreservingOn h univ}
  {Φ : SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace T D.d}

/-- A diffeomorphism that is entrywise `h` on a torus carries it to the torus of the images. -/
theorem image_torus_of_entrywise {c : Fin D.d → Circle → D.Surface}
    (hc : ∀ s ∈ torus (range ∘ c), Φ s = symmetricHomeomorph h s) :
    Φ '' torus (range ∘ c) = torus (range ∘ fun i => h ∘ c i) := by
  refine (image_congr fun s hs => hc s hs).trans (subset_antisymm ?_ fun s hs => ?_)
  · exact (D.mapsTo_push h c).image_subset
  · exact ⟨_, D.mapsTo_push_symm h c hs, (symmetricHomeomorph h).apply_symm_apply s⟩

variable (hA : ∀ s ∈ torus (range ∘ D.lower), Φ s = symmetricHomeomorph h s)
  (hB : ∀ s ∈ torus (range ∘ D.upper), Φ s = symmetricHomeomorph h s)
  (hΦ : ∀ (x y : D.Generator)
    (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
    IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y u →
      ((Φ.toHomeomorph : C(_, _)).comp u).HomotopicWith
        ((symmetricMap h).comp u)
        (IsWhitneyDisk (torus (range ∘ (D.pushforward h hh).lower))
          (torus (range ∘ (D.pushforward h hh).upper))
          (symmetricHomeomorph h x.1) (symmetricHomeomorph h y.1)))

include hA hB hΦ

/-- **The blocked classes are matched.** -/
theorem isBlockedClass_classImage_iff (z : Finset D.Surface) {x y : D.Generator}
    {x' y' : (D.pushforward h hh).Generator} (hx : Φ x.1 = x'.1) (hy : Φ y.1 = y'.1)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) :
    IsBlockedClass (D.pushforward h hh) (z.map h.toEquiv.toEmbedding) x' y'
        (Sutured.classImage (image_torus_of_entrywise hA) (image_torus_of_entrywise hB) hx hy φ) ↔
      IsBlockedClass D z x y φ := by
  obtain rfl : x' = D.pushGenerator h hh x := Subtype.ext (hx.symm.trans (hA _ x.2.1))
  obtain rfl : y' = D.pushGenerator h hh y := Subtype.ext (hy.symm.trans (hA _ y.2.1))
  have hmatch : Sutured.classImage (image_torus_of_entrywise hA) (image_torus_of_entrywise hB)
      hx hy φ = D.pushClass h hh x.1 y.1 φ := by
    induction φ using Quot.ind with
    | mk u => exact Quot.sound (hΦ x y u.1 u.2)
  rw [hmatch]
  refine and_congr (forall_congr' fun μ => imp_congr_left
    (D.isMaslovIndex_pushClass_iff h hh x y φ μ)) (and_congr (forall_congr' fun i =>
      forall_congr' fun n => iff_congr
        (D.isClassMultiplicity_pushClass_iff h hh x.1 y.1 φ (D.w i) n) Iff.rfl) ?_)
  rw [Finset.forall_mem_map]
  exact forall₂_congr fun p _ => forall_congr' fun n =>
    iff_congr (D.isClassMultiplicity_pushClass_iff h hh x.1 y.1 φ p n) Iff.rfl

/-- **The pushed system.**  A system for all tamed paths gives one for paths on the image whose
pullbacks are tamed, with the same signed counts of the blocked classes. -/
theorem exists_pushed_system (z : Finset D.Surface)
    (õ : CoherentOrientation
      {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace T D.d))}
    (hac : ∀ K ∈ 𝒥, IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) K)
    (hP : ∀ K ∈ 𝒥, IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (pullbackPath Φ K)) :
    ∃ o : CoherentOrientation 𝒥 (torus (range ∘ (D.pushforward h hh).lower))
        (torus (range ∘ (D.pushforward h hh).upper)),
      ∀ K ∈ 𝒥, ∀ x y : D.Generator,
        o.signedCount K (D.pushGenerator h hh x) (D.pushGenerator h hh y)
            (IsBlockedClass (D.pushforward h hh) (z.map h.toEquiv.toEmbedding)
              (D.pushGenerator h hh x) (D.pushGenerator h hh y)) =
          õ.signedCount (pullbackPath Φ K) x y (IsBlockedClass D z x y) := by
  have hα := image_torus_of_entrywise hA
  have hβ := image_torus_of_entrywise hB
  have hα' := Sutured.image_symm_eq hα
  have hβ' := Sutured.image_symm_eq hβ
  have hPc : ContinuousOn (pullbackPath Φ) 𝒥 := fun K hK =>
    (tendsto_pullbackPath Φ (hac K hK)).mono_left (nhdsWithin_mono _ hac)
  have hPi : ∀ K ∈ 𝒥, Intertwines Φ.symm K (pullbackPath Φ K) := fun K _ =>
    (intertwines_pullbackPath Φ K).symm
  have hP' : MapsTo (pullbackPath Φ) 𝒥
      {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J} := hP
  refine ⟨Sutured.pullbackOrientation hα' hβ' hP' hPc hPi õ, fun K hK x y => ?_⟩
  set x' := D.pushGenerator h hh x with hx'
  set y' := D.pushGenerator h hh y with hy'
  have hback : ∀ w : D.Generator,
      Sutured.intersectionImage hα' hβ' (D.pushGenerator h hh w) = w := fun w => Subtype.ext
    ((congrArg Φ.symm (hA _ w.2.1).symm).trans (Φ.symm_apply_apply _))
  have key := Sutured.signedCount_pullback hα' hβ' hP' hPc hPi õ hK
    (C := IsBlockedClass (D.pushforward h hh) (z.map h.toEquiv.toEmbedding) x' y')
    (C' := IsBlockedClass D z (Sutured.intersectionImage hα' hβ' x')
      (Sutured.intersectionImage hα' hβ' y')) fun φ => ?_
  · refine key.symm.trans ?_
    rw [hx', hy', hback x, hback y]
  · refine ((isBlockedClass_classImage_iff hA hB hΦ z (x := Sutured.intersectionImage hα' hβ' x')
      (y := Sutured.intersectionImage hα' hβ' y') (x' := x') (y' := y') (Φ.apply_symm_apply _)
      (Φ.apply_symm_apply _) _).symm.trans (iff_of_eq (congrArg _ ?_)))
    induction φ using Quot.ind with
    | mk u =>
      exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun w => Φ.apply_symm_apply _))

/-- **Finitely many orbits.**  If a path on the image has finitely many orbits in every class that
meets neither kind of points, so has its pullback. -/
theorem finite_unparametrizedModuli_pullbackPath (z : Finset D.Surface)
    {K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace T D.d)}
    (hfin : ∀ x' y' ψ, IsBlockedClass (D.pushforward h hh) (z.map h.toEquiv.toEmbedding) x' y' ψ →
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ (D.pushforward h hh).lower))
        (torus (range ∘ (D.pushforward h hh).upper)) x'.1 y'.1 ψ).Finite)
    {x y : D.Generator} {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y} (hφ : IsBlockedClass D z x y φ) :
    (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) (pullbackPath Φ K) (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ).Finite := by
  have hα := image_torus_of_entrywise hA
  have hβ := image_torus_of_entrywise hB
  have hb := (isBlockedClass_classImage_iff hA hB hΦ z
    (x' := Sutured.intersectionImage hα hβ x) (y' := Sutured.intersectionImage hα hβ y) rfl rfl
    φ).2 hφ
  exact Set.Finite.of_finite_image
    ((Sutured.unparametrizedModuli_classImage hα hβ (intertwines_pullbackPath Φ K) φ) ▸
      hfin _ _ _ hb)
    (Set.image_injective.2 (compEquiv Φ).injective).injOn

end FarFloer.Signs

end
