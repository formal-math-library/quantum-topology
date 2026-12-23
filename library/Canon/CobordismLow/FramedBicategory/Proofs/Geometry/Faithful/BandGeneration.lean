import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.BandTwistUnique
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.SystemGeneration

/-!
# One twist for each curve of a system and of its duals

A connected surface is cut along a non-separating system of curves with a system of duals. With
the isotopies and the diffeomorphisms supported off the system, one twist about each of these
curves generates the orientation-preserving diffeomorphisms with compact support.

## Main results

* `CobordismLow.mem_of_band_twists`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace CobordismLow

open Canon

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {G : (F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) → Prop}

/-- One twist about a curve gives all twists about it, up to isotopy. -/
theorem twist_mem_of_bandTwist (htrans : ∀ φ ψ, G φ → G ψ → G (φ.trans ψ))
    (hsymm : ∀ φ, G φ → G φ.symm)
    (hiso : ∀ φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, IsCompactlyIsotopicToId (𝓡 2) φ → G φ) {α e : ℝ × ℝ → F}
    (hα : IsAnnularBand (𝓡 2) α) (hG : G (bandTwist hα 1)) (he : IsAnnularBand (𝓡 2) e)
    (hcore : range (fun x ↦ e (x, 0)) = range fun x ↦ α (x, 0)) (n : ℤ) {φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F}
    (hφ : ⇑φ = Band.twist e n) : G φ := by
  have hall : ∀ m : ℤ, G (bandTwist hα m) := fun m ↦ by
    have hadd : ∀ p q : ℤ, (bandTwist hα q).trans (bandTwist hα p) = bandTwist hα (p + q) :=
      fun p q ↦ Diffeomorph.ext fun x ↦ (Band.twist_add hα p q x).symm
    induction m using Int.induction_on with
    | zero =>
      refine hiso _ ?_
      rw [show ⇑(bandTwist hα 0) = id from funext (Band.twist_zero hα)]
      exact (IsIsotopicToIdIn.id (U := univ)).isCompactlyIsotopicToId
    | succ k ih => exact hadd k 1 ▸ htrans _ _ hG ih
    | pred k ih =>
      have h := hadd (-k) (-1)
      exact h ▸ htrans _ _ (show G (bandTwist hα (-1)) from
        (Diffeomorph.ext fun _ ↦ rfl : (bandTwist hα 1).symm = bandTwist hα (-1)) ▸ hsymm _ hG) ih
  refine diffeomorph_twist_mem_of_core htrans hiso he hα hcore (fun ψ m hψ ↦ ?_) φ n hφ
  exact (Diffeomorph.ext (congrFun hψ) : ψ = bandTwist hα m) ▸ hall m

/-- A class of diffeomorphisms closed under composition and inversion holds every
orientation-preserving diffeomorphism with compact support, if it holds the isotopies, the maps
supported off a non-separating system of curves and one twist about each curve of the system and
of a system of duals. -/
theorem mem_of_band_twists [ConnectedSpace F] (o : ManifoldOrientation (𝓡 2) F) {g : ℕ}
    {a b : Fin g → SimpleClosedCurve (𝓡 2) F} (ha : IsSystemIn univ a)
    (hab : ∀ i, (a i).IsTransverse (b i)) (hab1 : ∀ i, ((a i).range ∩ (b i).range).ncard = 1)
    (hba : ∀ i j, j ≠ i → Disjoint (a j).range (b i).range)
    (htrans : ∀ φ ψ, G φ → G ψ → G (φ.trans ψ)) (hsymm : ∀ φ, G φ → G φ.symm)
    (hiso : ∀ φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, IsCompactlyIsotopicToId (𝓡 2) φ → G φ)
    (hsupp : ∀ φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, IsOrientationPreserving o o φ →
      HasCompactSupportIn (⋃ i, (a i).range)ᶜ φ → G φ)
    {α β : Fin g → ℝ × ℝ → F} (hα : ∀ i, IsAnnularBand (𝓡 2) (α i))
    (hβ : ∀ i, IsAnnularBand (𝓡 2) (β i))
    (hαcore : ∀ i, range (fun x ↦ α i (x, 0)) = (a i).range)
    (hβcore : ∀ i, range (fun x ↦ β i (x, 0)) = (b i).range)
    (hαG : ∀ i, G (bandTwist (hα i) 1)) (hβG : ∀ i, G (bandTwist (hβ i) 1))
    {f : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F} (hf : IsOrientationPreserving o o f)
    (hfc : HasCompactSupportIn univ f) : G f := by
  refine mem_of_system_twists ha hab hab1 hba htrans hsymm hiso hsupp (fun φ n e i he hc hφ ↦ ?_)
    hf hfc
  rcases hc with hc | hc
  · exact twist_mem_of_bandTwist htrans hsymm hiso (hα i) (hαG i) he
      (hc.trans (hαcore i).symm) n hφ
  · exact twist_mem_of_bandTwist htrans hsymm hiso (hβ i) (hβG i) he
      (hc.trans (hβcore i).symm) n hφ

end CobordismLow
