/-
A system for triangles that matches given systems of two of the pairs on a closed surface.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Matching
import Canon.Lemmas.FloerApplications.Sutured.Proofs.DomainHalving

/-!
# Matching two given systems on a closed connected surface

There half an even domain of a loop is that of a loop up to a constant, whatever the genus and
the number of circles, so the ratio of two systems is one on loops with one parity everywhere.
Two systems of the first two pairs then carry a system for triangles after a change of both on
the classes alone that reach further points, one in each block of the middle family.

## Main results

* `FarFloer.Signs.eq_one_of_parity`: characters are one on loops with one parity everywhere.
* `FarFloer.Signs.exists_triangleOrientation_of_blocks`: the system exists up to the classes
  that reach the further points.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.WhitneyPath FloerAnalysis
  FloerAnalysis.Orientation FarFloer.ContactIndependence

noncomputable section

namespace FarFloer.Signs

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] [ConnectedSpace S] {d : ℕ} [T2Space (SymmetricProductSpace S d)]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω (SymmetricProductSpace S d)]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)] {a b c : Fin d → Circle → S}

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω (SymmetricProductSpace S d)]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)]
  [T2Space (SymmetricProductSpace S d)] in
/-- A multiplicative sign that is one on constant domains is one on loops with one parity
everywhere. -/
theorem eq_one_of_parity (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b)
    {χ : ∀ ⦃x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄,
      WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (x : SymmetricProductSpace S d) y → ℤˣ}
    (hmul : ∀ ⦃x y z : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄
      (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (x : SymmetricProductSpace S d) y)
      (φ' : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
        (y : SymmetricProductSpace S d) z), χ (x := x) (y := z) (juxtapose φ φ') = χ φ * χ φ')
    (hconst : ∀ (x : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
      (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
        (x : SymmetricProductSpace S d) x) (F : S → ℤ) (k : ℤ),
      IsDomain (range ∘ a) (range ∘ b) φ F →
      (∀ p ∈ offCurves (range ∘ a) (range ∘ b), F p = k) → χ (x := x) (y := x) φ = 1)
    (x : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (x : SymmetricProductSpace S d) x)
    (F : S → ℤ) (e : ℤ) (hF : IsDomain (range ∘ a) (range ∘ b) φ F)
    (he : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), (2 : ℤ) ∣ F p - e) :
    χ (x := x) (y := x) φ = 1 :=
  character_eq_one_of_parity hmul x (hconst x)
    (fun H k hH => exists_isDomain_half_of_closed ha hb hab hH) hF he

variable {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {o₀ab oab : CoherentOrientation 𝒥ab (torus (range ∘ a)) (torus (range ∘ b))}
  {o₀bc obc : CoherentOrientation 𝒥bc (torus (range ∘ b)) (torus (range ∘ c))}
  {o₀ac : CoherentOrientation 𝒥ac (torus (range ∘ a)) (torus (range ∘ c))}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {G : Set ↥(torus (range ∘ a) ∩ torus (range ∘ b))}
  (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c) (hac : Crosses a c)
  (hcorner : ∀ ⦃x x' : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄
    ⦃y y' : ↥(torus (range ∘ b) ∩ torus (range ∘ c))⦄
    ⦃v v' : ↥(torus (range ∘ a) ∩ torus (range ∘ c))⦄,
    TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      (x : SymmetricProductSpace S d) y v →
    TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      (x' : SymmetricProductSpace S d) y' v' →
    Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ c))
      (v : SymmetricProductSpace S d) v') →
    Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
      (x : SymmetricProductSpace S d) x') ∧
    Nonempty (WhitneyClass (torus (range ∘ b)) (torus (range ∘ c))
      (y : SymmetricProductSpace S d) y'))

variable [NeZero d] (hab : Crosses a b) (hbc : Crosses b c)
  (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
  (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
  (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ))
  (h𝒥ab : ∀ J ∈ 𝒥ab, IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J)
  (h𝒥bc : ∀ J ∈ 𝒥bc, IsTamedPath (torus (range ∘ b)) (torus (range ∘ c)) J)
  (hjoinab : ∀ J₀ ∈ 𝒥ab, ∀ J₁ ∈ 𝒥ab,
    ∃ K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
      (∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ 𝒥ab) ∧ ContinuousOn K (Icc 0 1) ∧ K 0 = J₀ ∧ K 1 = J₁)
  (hjoinbc : ∀ J₀ ∈ 𝒥bc, ∀ J₁ ∈ 𝒥bc,
    ∃ K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
      (∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ 𝒥bc) ∧ ContinuousOn K (Icc 0 1) ∧ K 0 = J₀ ∧ K 1 = J₁)
  {Ji Ji' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  (hJi : Ji ∈ 𝒥ab) (hJi' : Ji' ∈ 𝒥bc)
  (hi : ∀ (s : ℝ) (q : SymmetricProductSpace S d) (v : Fin d → ℂ),
    Ji s q v = (Complex.I • v : Fin d → ℂ))
  (hi' : ∀ (s : ℝ) (q : SymmetricProductSpace S d) (v : Fin d → ℂ),
    Ji' s q v = (Complex.I • v : Fin d → ℂ))

include ha hb hc hac hcorner hab hbc has hbs hcs h𝒥ab h𝒥bc hjoinab hjoinbc hJi hJi' hi hi'

/-- **Matching up to further points.**  With points off the three families in every block of the
middle one, any two systems of the first two pairs carry a system for triangles after a change on
classes whose multiplicities at these points differ. -/
theorem exists_triangleOrientation_of_blocks {ι : Type*} {p : ι → S}
    (hp : ∀ i, p i ∈ offTriple (range ∘ a) (range ∘ b) (range ∘ c))
    (hcover : ∀ z ∈ (⋃ i, range (b i))ᶜ,
      ∃ i, p i ∈ connectedComponentIn (⋃ i, range (b i))ᶜ z)
    (o : TriangleOrientation o₀ab o₀bc o₀ac Jab Jbc Jac 𝒦 G) :
    ∃ (oab' : CoherentOrientation 𝒥ab (torus (range ∘ a)) (torus (range ∘ b)))
      (obc' : CoherentOrientation 𝒥bc (torus (range ∘ b)) (torus (range ∘ c)))
      (oac : CoherentOrientation 𝒥ac (torus (range ∘ a)) (torus (range ∘ c))),
      (∀ ⦃x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄
        (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
          (x : SymmetricProductSpace S d) y) (F : S → ℤ),
        IsDomain (range ∘ a) (range ∘ b) φ F → (∀ i j, F (p i) = F (p j)) →
          HasSignRatio oab oab' φ 1) ∧
      (∀ ⦃x y : ↥(torus (range ∘ b) ∩ torus (range ∘ c))⦄
        (φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c))
          (x : SymmetricProductSpace S d) y) (F : S → ℤ),
        IsDomain (range ∘ b) (range ∘ c) φ F → (∀ i j, F (p i) = F (p j)) →
          HasSignRatio obc obc' φ 1) ∧
      Nonempty (TriangleOrientation oab' obc' oac Jab Jbc Jac 𝒦 G) := by
  obtain ⟨χab, hrab, hmab, hcab⟩ :=
    exists_ratio_character ha hb hab has hbs h𝒥ab hjoinab hJi hi o₀ab oab
  obtain ⟨χbc, hrbc, hmbc, hcbc⟩ :=
    exists_ratio_character hb hc hbc hbs hcs h𝒥bc hjoinbc hJi' hi' o₀bc obc
  obtain ⟨hsab, hsbc, -⟩ :=
    offTriple_subset (a := range ∘ a) (b := range ∘ b) (c := range ∘ c)
  obtain ⟨κab, hκm, hκd, hκ1, hκ⟩ := exists_block_factor hmab
    (eq_one_of_parity ha hb hab hmab hcab) (V := (⋃ i, range (b i))ᶜ)
    (fun _ h h' => h (Or.inr h')) (fun i => hsab (hp i)) hcover
  obtain ⟨κbc, hκm', hκd', hκ1', hκ'⟩ := exists_block_factor hmbc
    (eq_one_of_parity hb hc hbc hmbc hcbc) (V := (⋃ i, range (b i))ᶜ)
    (fun _ h h' => h (Or.inl h')) (fun i => hsbc (hp i)) hcover
  obtain ⟨oab', hab'⟩ := exists_orientation_of_character ha hb hab oab hκm hκd
  obtain ⟨obc', hbc'⟩ := exists_orientation_of_character hb hc hbc obc hκm' hκd'
  obtain ⟨oac, ho⟩ := exists_triangleOrientation_of_characters (oab := oab') (obc := obc')
    ha hb hc hac hcorner (χab := fun x y φ => χab φ * κab φ) (χbc := fun x y φ => χbc φ * κbc φ)
    (fun x y φ J r hJ hr β hβ => by
      rw [hab' φ J r hJ hr β hβ, hrab φ J r hJ hr β hβ, Units.val_mul]
      ring)
    (fun x y φ J r hJ hr β hβ => by
      rw [hbc' φ J r hJ hr β hβ, hrbc φ J r hJ hr β hβ, Units.val_mul]
      ring)
    (fun x y z φ φ' => by rw [hmab, hκm, mul_mul_mul_comm])
    (fun x y z φ φ' => by rw [hmbc, hκm', mul_mul_mul_comm]) hκ hκ' o
  exact ⟨oab', obc', oac, fun x y φ F hF h => hκ1 φ F hF h ▸ hab' φ,
    fun x y φ F hF h => hκ1' φ F hF h ▸ hbc' φ, ho⟩

end FarFloer.Signs

end
