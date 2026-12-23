import Canon.Lemmas.GukovManolescu.TorusPlumbing.Stage
import Canon.Lemmas.Manifold3.SlamDunk.MeridianUnique

/-!
# Trees of meridians are unique

Two links in the 3-sphere, each grown from its first component by adding meridians in the same
order, correspond under a diffeomorphism that preserves orientation as soon as their first
components do.

## Main results

* `Disproofs.GukovManolescu.isMeridianTree_sublink`
* `Disproofs.GukovManolescu.exists_diffeomorph_of_isMeridianTree`

Lemma-level file: no notion of the library is defined here.
-/

open scoped Manifold ContDiff
open Metric Knot Plumbing

noncomputable section

namespace Disproofs.GukovManolescu

/-- Some components of a tree of meridians, kept in their order, form a tree of meridians when the
parent of each but the first is among them. -/
theorem isMeridianTree_sublink {n k : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {par par' : ℕ → ℕ}
    (h : IsMeridianTree L par) (f : Fin k ↪ Fin n) (hf : StrictMono f)
    (hpar : ∀ i : Fin k, i.val ≠ 0 →
      ∃ hlt : par' i < i.val, (f ⟨par' i, hlt.trans i.isLt⟩).val = par (f i)) :
    IsMeridianTree (L.sublink f) par' := by
  intro i hi
  obtain ⟨hlt, he⟩ := hpar i hi
  have hfi : (f i).val ≠ 0 := by
    have := hf (show (⟨par' i, hlt.trans i.isLt⟩ : Fin k) < i from hlt)
    rw [Fin.lt_def] at this
    omega
  obtain ⟨hp, U, hU, hL⟩ := h (f i) hfi
  let g : Fin i.val ↪ Fin (f i).val :=
    ⟨fun a => ⟨f (Fin.castLE i.isLt.le a), hf (show Fin.castLE i.isLt.le a < i from a.isLt)⟩,
      fun a c e => Fin.castLE_injective i.isLt.le (f.injective (Fin.ext (congrArg Fin.val e :)))⟩
  refine ⟨hlt, (U.sublink g).copy _ fun a t => rfl, fun a => hU (g a), fun t => (hL t).trans ?_⟩
  exact congrArg (fun c => U c (0, Complex.exp (t * Complex.I))) (Fin.ext he.symm)

/-- **Trees of meridians are unique** up to a diffeomorphism of the sphere. -/
theorem exists_diffeomorph_of_isMeridianTree {par : ℕ → ℕ} : ∀ {n : ℕ}
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)},
    IsMeridianTree L par → IsMeridianTree L' par →
    (∃ Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ ∧
        ∀ t, Φ (L 0 t) = L' 0 t) →
    ∃ Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ ∧
        ∀ i t, Φ (L i t) = L' i t := by
  intro n
  induction n with
  | zero =>
    rintro L L' - - ⟨Φ, hΦ, h0⟩
    exact ⟨Φ, hΦ, fun i t => by rw [Fin.fin_one_eq_zero i]; exact h0 t⟩
  | succ n ih =>
    intro L L' h h' h0
    have hsub : ∀ {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1 + 1)},
        IsMeridianTree K par → IsMeridianTree (K.sublink Fin.castSuccEmb) par := fun hK =>
      isMeridianTree_sublink hK _ (Fin.strictMono_castSucc) fun i hi =>
        ⟨(hK i.castSucc hi).1, rfl⟩
    obtain ⟨Φ, hΦ, hL⟩ := ih (hsub h) (hsub h') h0
    obtain ⟨hp, U, hU, hm⟩ := h (Fin.last (n + 1)) (by simp)
    obtain ⟨hp', U', hU', hm'⟩ := h' (Fin.last (n + 1)) (by simp)
    let V := (U.mapDiffeo Φ).copy (L'.sublink (Fin.castLEEmb (Fin.last (n + 1)).isLt.le))
      fun i t => (hL i t).symm
    have hV : V.PreservesOrientation (Manifold.sphereOrientation 3) := hU.mapDiffeo hΦ
    have hiso : (L.mapDiffeo Φ).IsotopicB L' := by
      refine Link.isotopicB_of_isotopicOff_last (D := V.meridian ⟨_, hp⟩)
        (D' := U'.meridian ⟨_, hp⟩) (fun i t => (hL i t).symm) (fun t => ?_) (fun t => ?_)
        (Tube.isotopicOff_meridian_of_preservesOrientation U' V hU' hV ⟨_, hp⟩) fun i => ?_
      · exact congrArg Φ (hm t).symm
      · exact (hm' t).symm
      · rintro x ⟨t, rfl⟩
        exact ⟨i, t, (hL i t).symm⟩
    obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hiso.exists_diffeomorph_family_sphere
    have hψo : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (ψ 1) :=
      Manifold.Orientation.preserves_of_diffeomorph_family _ ψ hψ hψ0 1
    refine ⟨Φ.trans (ψ 1), fun x => (hψo _).comp (hΦ x) ((ψ 1).mdifferentiable (by simp) _)
      (Φ.mdifferentiable (by simp) _), fun i t => hψ1 i t⟩

end Disproofs.GukovManolescu

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
