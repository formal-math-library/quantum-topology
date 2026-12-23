/-
Signs of the functions on regions with the corners of two generators.
-/
import Canon.Lemmas.FloerApplications.Based.HAT.DiagramCurves
import Canon.Lemmas.FloerApplications.Signs.Triangle.Characters
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromJumps
import Canon.Lemmas.FloerAnalysis.HS.DomainCorners

/-!
# Signs of classes read from domains

Two systems of orientations differ by a sign of the classes that multiplies under juxtaposition
and is one on constant domains.  To pass such a sign to a diagram with one more pair of circles it
is read as a sign of the functions on the regions with the corners of two generators, whether or
not they are domains of classes.  This can always be done when there are two circles in each
family, as all these functions are then domains of classes.

## Main definitions

* `FarFloer.Based.IsDomainBetween`: the functions.
* `FarFloer.Based.IsClassSign`, `FarFloer.Based.IsDomainSign`: the signs.
* `FarFloer.Based.HasDomainSigns`: signs of classes are signs of domains off the basepoints.

## Main results

* `FarFloer.Based.IsClassSign.eq_of_add_const`: such a sign depends on the domain alone.
* `FarFloer.Based.exists_isDomainSign_of_two_le`, `FarFloer.Based.hasDomainSigns_of_two_le`: two
  circles in each family suffice.
-/

open Set Filter Topology HeegaardFloer HeegaardFloer.WhitneyPath FloerAnalysis

noncomputable section

namespace FarFloer.Based

variable {B : BasedDiagram}

/-- A function on the regions of the diagram with the corners of `x` less those of `y`. -/
structure IsDomainBetween (B : BasedDiagram) (x y : B.Generator) (F : B.Surface → ℤ) : Prop where
  /-- It is constant on the regions. -/
  eq_on_regions : ∀ p ∈ offCurves (range ∘ B.lower) (range ∘ B.upper),
    ∀ q ∈ connectedComponentIn (offCurves (range ∘ B.lower) (range ∘ B.upper)) p, F q = F p
  /-- It has the corners. -/
  hasCorners : DomainBoundary.HasCorners (⋃ k, range (B.lower k)) (⋃ k, range (B.upper k)) F
    x.1 y.1

/-- A sign of the classes between generators that multiplies under juxtaposition and is one on
loops with constant domains. -/
structure IsClassSign (B : BasedDiagram)
    (χ : ∀ ⦃x y : B.Generator⦄, WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
      (x : SymmetricProductSpace B.Surface B.d) y → ℤˣ) : Prop where
  /-- It multiplies. -/
  mul : ∀ ⦃x y z : B.Generator⦄ (φ : WhitneyClass (torus (range ∘ B.lower))
      (torus (range ∘ B.upper)) (x : SymmetricProductSpace B.Surface B.d) y)
    (φ' : WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
      (y : SymmetricProductSpace B.Surface B.d) z),
    χ (x := x) (y := z) (juxtapose φ φ') = χ φ * χ φ'
  /-- It is one on constant domains. -/
  eq_one_of_const : ∀ (x : B.Generator) (φ : WhitneyClass (torus (range ∘ B.lower))
      (torus (range ∘ B.upper)) (x : SymmetricProductSpace B.Surface B.d) x)
    (F : B.Surface → ℤ) (k : ℤ), IsDomain (range ∘ B.lower) (range ∘ B.upper) φ F →
    (∀ p ∈ offCurves (range ∘ B.lower) (range ∘ B.upper), F p = k) → χ (x := x) (y := x) φ = 1

/-- A sign of the functions between generators that multiplies under sums and does not see
constants. -/
structure IsDomainSign (B : BasedDiagram)
    (κ : B.Generator → B.Generator → (B.Surface → ℤ) → ℤˣ) : Prop where
  /-- It multiplies. -/
  mul : ∀ {x y z : B.Generator} {F F' : B.Surface → ℤ}, IsDomainBetween B x y F →
    IsDomainBetween B y z F' → κ x z (F + F') = κ x y F * κ y z F'
  /-- It does not see constants. -/
  add_const : ∀ {x y : B.Generator} {F F' : B.Surface → ℤ} (k : ℤ), IsDomainBetween B x y F →
    IsDomainBetween B x y F' →
    (∀ p ∈ offCurves (range ∘ B.lower) (range ∘ B.upper), F' p = F p + k) → κ x y F' = κ x y F

/-- Every sign of classes is, at the classes of discs off the basepoints, a sign of their
domains. -/
def HasDomainSigns (B : BasedDiagram) : Prop :=
  ∀ χ : ∀ ⦃x y : B.Generator⦄, WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
      (x : SymmetricProductSpace B.Surface B.d) y → ℤˣ,
    IsClassSign B χ → ∃ κ, IsDomainSign B κ ∧
      ∀ ⦃x y : B.Generator⦄ (u : C(Metric.closedBall (0 : ℂ) 1,
          SymmetricProductSpace B.Surface B.d))
        (hu : IsWhitneyDisk (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
          (x : SymmetricProductSpace B.Surface B.d) y u) (F : B.Surface → ℤ),
        IsDomain (range ∘ B.lower) (range ∘ B.upper) (Quot.mk _ ⟨u, hu⟩ : WhitneyClass
          (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
          (x : SymmetricProductSpace B.Surface B.d) y) F →
        (∀ z m, B.w m ∉ SymmetricProductSpace.points (u z)) →
        χ (x := x) (y := y) (Quot.mk _ ⟨u, hu⟩) = κ x y F

/-- The domain of a class lies between its ends. -/
theorem isDomainBetween_of_isDomain {x y : B.Generator}
    {φ : WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
      (x : SymmetricProductSpace B.Surface B.d) y} {F : B.Surface → ℤ}
    (hF : IsDomain (range ∘ B.lower) (range ∘ B.upper) φ F) : IsDomainBetween B x y F :=
  ⟨fun _ hp _ hq => hF.eq_of_mem_connectedComponentIn (fun k => (B.isClosed_circles k).1)
      (fun k => (B.isClosed_circles k).2) hp hq,
    hF.hasCorners B.isCurveFamily_lower B.isCurveFamily_upper B.crosses⟩

variable {χ : ∀ ⦃x y : B.Generator⦄, WhitneyClass (torus (range ∘ B.lower))
  (torus (range ∘ B.upper)) (x : SymmetricProductSpace B.Surface B.d) y → ℤˣ}

/-- **A sign of classes depends on the domain alone, up to constants.** -/
theorem IsClassSign.eq_of_add_const (h : IsClassSign B χ) {x y : B.Generator}
    {φ φ' : WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
      (x : SymmetricProductSpace B.Surface B.d) y} {F F' : B.Surface → ℤ} (k : ℤ)
    (hF : IsDomain (range ∘ B.lower) (range ∘ B.upper) φ F)
    (hF' : IsDomain (range ∘ B.lower) (range ∘ B.upper) φ' F')
    (hk : ∀ p ∈ offCurves (range ∘ B.lower) (range ∘ B.upper), F' p = F p + k) : χ φ' = χ φ := by
  obtain ⟨ψ, -, hψ⟩ := Signs.exists_inverse x.2 y.2 φ
  have h₀ := h.eq_one_of_const x (juxtapose φ ψ) (F + -F) 0
    (isDomain_juxtapose x.2 y.2 x.2 hF (hψ F hF)) fun p _ => by simp
  have h₁ := h.eq_one_of_const x (juxtapose φ' ψ) (F' + -F) k
    (isDomain_juxtapose x.2 y.2 x.2 hF' (hψ F hF)) fun p hp => by simp [hk p hp]
  rw [h.mul] at h₀ h₁
  exact mul_right_cancel (h₁.trans h₀.symm)

/-- **With two circles in each family a sign of classes is a sign of domains.** -/
theorem exists_isDomainSign_of_two_le (hd : 2 ≤ B.d) (h : IsClassSign B χ) :
    ∃ κ, IsDomainSign B κ ∧ ∀ ⦃x y : B.Generator⦄
      (φ : WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
        (x : SymmetricProductSpace B.Surface B.d) y) (F : B.Surface → ℤ),
      IsDomain (range ∘ B.lower) (range ∘ B.upper) φ F → χ φ = κ x y F := by
  classical
  have hex : ∀ {x y : B.Generator} {F : B.Surface → ℤ}, IsDomainBetween B x y F →
      ∃ φ : WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
        (x : SymmetricProductSpace B.Surface B.d) y,
        IsDomain (range ∘ B.lower) (range ∘ B.upper) φ F := fun {x y F} hF =>
    FloerAnalysis.exists_isDomain_of_hasCorners B.isCurveFamily_lower B.isCurveFamily_upper
      B.crosses hd hF.eq_on_regions hF.hasCorners x.2 y.2
  set κ : B.Generator → B.Generator → (B.Surface → ℤ) → ℤˣ := fun x y F =>
    if hF : IsDomainBetween B x y F then χ (hex hF).choose else 1
  have hκ : ∀ ⦃x y : B.Generator⦄ (φ : WhitneyClass (torus (range ∘ B.lower))
      (torus (range ∘ B.upper)) (x : SymmetricProductSpace B.Surface B.d) y) (F : B.Surface → ℤ),
      IsDomain (range ∘ B.lower) (range ∘ B.upper) φ F → χ φ = κ x y F := fun x y φ F hF => by
    simp only [κ, dif_pos (isDomainBetween_of_isDomain hF)]
    exact h.eq_of_add_const 0 (hex (isDomainBetween_of_isDomain hF)).choose_spec hF fun p _ =>
      (add_zero _).symm
  refine ⟨κ, ⟨fun {x y z F F'} hF hF' => ?_, fun {x y F F'} k hF hF' hk => ?_⟩, hκ⟩
  · obtain ⟨φ, hφ⟩ := hex hF
    obtain ⟨φ', hφ'⟩ := hex hF'
    rw [← hκ φ F hφ, ← hκ φ' F' hφ', ← hκ _ _ (isDomain_juxtapose x.2 y.2 z.2 hφ hφ'), h.mul]
  · obtain ⟨φ, hφ⟩ := hex hF
    obtain ⟨φ', hφ'⟩ := hex hF'
    rw [← hκ φ F hφ, ← hκ φ' F' hφ', h.eq_of_add_const k hφ hφ' hk]

/-- **With two circles in each family signs of classes are signs of domains.** -/
theorem hasDomainSigns_of_two_le (hd : 2 ≤ B.d) : HasDomainSigns B := fun _ h =>
  let ⟨κ, hκ, heq⟩ := exists_isDomainSign_of_two_le hd h
  ⟨κ, hκ, fun _ _ _ _ F hF _ => heq _ F hF⟩

end FarFloer.Based

end
