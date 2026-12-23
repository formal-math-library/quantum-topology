/-
The support bound for the end links of the product of two spheres.
-/
import Canon.Knot.Legendrian.Proofs
import Canon.Lasagna.SkeinModule
import Canon.Lemmas.Khovanov.Torsion.LinkTorsion
import Canon.Lemmas.Lasagna.SphereSquare.NormalForm

/-!
# The support bound from Ng's inequality

If every end link is shown by a framed link that is isotopic to a Legendrian link whose
Thurston–Bennequin number falls short of the framing number by at most a bound depending on the
number of meridians, and the value of the lasagna algebra on a shown link vanishes where the
Khovanov cohomology of the framed link does, then the values on end links vanish for large
`h + q`.

## Main results

* `Lasagna.SphereSquare.exists_bound_endLink`: the bound.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Lasagna.SphereSquare

/-- **The bound.**  By Ng's inequality `z ≤ j - i`, and `j = w - q`, `i = h`, the values vanish
for `h + q > w - z`. -/
theorem exists_bound_endLink {k : Type} [Field k] {A : Theory.{0} k 2}
    (model : ∃ C : ℕ → ℤ, ∀ (k₁ k₂ : ℕ) (D : EndData k₁ k₂) (K : SphereLink), 1 ≤ k₁ →
      D.IsEndLink K → ∃ (n : ℕ) (Lf : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n)
        (Λ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (w z : ℤ),
        1 ≤ n ∧ IsShownBy K Lf ∧ HasFramingNumber Lf w ∧ Lf.toLink.IsotopicB Λ ∧
          Λ.IsThurstonBennequinNumber z ∧ w - z ≤ C k₂)
    (support : ∀ (K : SphereLink) (n : ℕ) (Lf : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n)
      (w : ℤ), IsShownBy K Lf → HasFramingNumber Lf w → ∀ h q : ℤ,
        Subsingleton (Lf.toLink.khovanovCohomology h (-q + w)) → Subsingleton (A.space K (h, q))) :
    ∃ C : ℕ → ℤ, ∀ (k₁ k₂ : ℕ) (D : EndData k₁ k₂) (K : SphereLink), 1 ≤ k₁ →
      D.IsEndLink K → ∀ p : ℤ × ℤ, C k₂ < p.1 + p.2 → Subsingleton (A.space K p) := by
  obtain ⟨C, hC⟩ := model
  refine ⟨C, fun k₁ k₂ D K hk hK p hp => ?_⟩
  obtain ⟨n, Lf, Λ, w, z, hn, hshown, hw, hiso, hz, hle⟩ := hC k₁ k₂ D K hk hK
  obtain ⟨h, q⟩ := p
  refine support K n Lf w hshown hw h q ?_
  rw [← not_nontrivial_iff_subsingleton]
  intro hnt
  obtain ⟨P, o, hP⟩ := Diagram.PD.exists_isDiagramOf_link Lf.toLink
  obtain ⟨e⟩ := KhovanovB.nonempty_khovanovCohomology_addEquiv Lf.toLink P o hP h (-q + w)
  obtain ⟨e'⟩ := KhovanovB.nonempty_khovanovCohomology_addEquiv Λ P o (hP.of_isotopic hiso) h
    (-q + w)
  have hΛ : Nontrivial (Λ.khovanovCohomology h (-q + w)) :=
    (e.trans e'.symm).toEquiv.nontrivial_congr.1 hnt
  have hb := (Knot.Link.isThurstonBennequinNumber_le_khovanovCohomology_proved hn Λ hz.1).2.2.2
    z hz h (-q + w) hΛ
  simp only at hp
  omega

end Lasagna.SphereSquare

end
