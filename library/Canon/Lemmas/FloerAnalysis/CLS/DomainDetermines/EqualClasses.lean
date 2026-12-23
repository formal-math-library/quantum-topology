/-
Classes with one domain, when disks with constant boundary contract.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.BoundaryConstant
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass

/-!
# The domain of a class determines it

Let every disk in the symmetric product with constant boundary at a generator and winding zero
about the points off the curves be homotopic to the constant relative to the boundary.  Then a
class with zero domain is the constant class, so two classes with the same ends and the same
domain are equal.

## Main results

* `FloerAnalysis.DomainDetermines.eq_refl_of_isDomain_zero`: zero domain.
* `FloerAnalysis.DomainDetermines.eq_of_isDomain`: equal domains.
-/

open Set Metric HeegaardFloer HeegaardFloer.WhitneyPath

noncomputable section

namespace FloerAnalysis.DomainDetermines

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Circle → S} {x y : SymmetricProductSpace S d}
  (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
  (hab : CurveFamily.Crosses a b) (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
  (hdisk : ∀ v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
    (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → v z = x) →
    (∀ w, (∀ k, w ∉ range (a k)) → (∀ k, w ∉ range (b k)) → HasWindingAt w v 0) →
      v.HomotopicRel (ContinuousMap.const _ x) {z | ‖(z : ℂ)‖ = 1})

include ha hb hab hdisk in
/-- When the disks with constant boundary and no winding contract, a class from a generator to
itself with zero domain is the class of the constant disk. -/
theorem eq_refl_of_isDomain_zero
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x} {f : S → ℤ}
    (hf : IsDomain (range ∘ a) (range ∘ b) φ f)
    (hf0 : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), f p = 0) :
    φ = (classEquiv hx hx).symm (Path.Homotopic.Quotient.refl _) := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
  have hz : IsDomain (range ∘ a) (range ∘ b) (Quot.mk _ ⟨u, hu⟩) fun _ => 0 :=
    fun p hp n => by rw [hf p hp n, hf0 p hp]
  obtain ⟨v, hv, huv, hbd⟩ := exists_homotopicWith_boundary_const ha hb hab hu
    fun w hwa hwb => hasWindingAt_of_isDomain hu hz hwa hwb
  have e : (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x) =
      Quot.mk _ ⟨v, hv⟩ := Quot.sound huv
  rw [e] at hz ⊢
  obtain ⟨-, hvc⟩ := CLS.homotopicWith_of_homotopicRel hv
    (hdisk v hbd fun w hwa hwb => hasWindingAt_of_isDomain hv hz hwa hwb)
  refine Quot.sound ?_
  rwa [show (toDisk (Path.refl (constArc x hx))).1 = ContinuousMap.const _ x from
    ContinuousMap.ext fun w => rfl]

include ha hb hab hx hdisk in
/-- When the disks with constant boundary and no winding contract at `x`, two classes from `x`
to `y` with one domain are equal. -/
theorem eq_of_isDomain (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    {φ ψ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y} {f g : S → ℤ}
    (hf : IsDomain (range ∘ a) (range ∘ b) φ f) (hg : IsDomain (range ∘ a) (range ∘ b) ψ g)
    (hfg : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), f p = g p) : φ = ψ := by
  obtain ⟨χ, -, hχ, hdom, -⟩ := exists_inverse_class ha hb hab hx hy φ
  have h := eq_refl_of_isDomain_zero ha hb hab hx hdisk
    (isDomain_juxtapose hx hy hx hg (hdom f hf)) fun p hp => by
      simp [hfg p hp]
  calc φ = juxtapose ((classEquiv hx hx).symm (Path.Homotopic.Quotient.refl _)) φ :=
        (juxtapose_refl hx hy φ).2.symm
    _ = juxtapose (juxtapose ψ χ) φ := by rw [h]
    _ = juxtapose ψ (juxtapose χ φ) := juxtapose_assoc hx hy hx hy ψ χ φ
    _ = ψ := by rw [hχ, (juxtapose_refl hx hy ψ).1]

end FloerAnalysis.DomainDetermines
