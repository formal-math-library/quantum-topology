/-
Systems for triangles around one pair of corners, for any three families.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.MatchingClosed

/-!
# Systems for triangles around one pair of corners

Let some systems of the three pairs of a triple carry systems for triangles, the middle family not
separating the surface.  Around one generator of the first pair and one of the second, any two
systems of these pairs do so too, with one system of the third pair: the ratios to the base
systems have a common character of domains there, which is taken everywhere.

## Main results

* `FarFloer.Signs.exists_system_forall_at`: the three systems, for all paths.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.WhitneyPath FloerAnalysis
  FloerAnalysis.Orientation FarFloer.ContactIndependence

noncomputable section

namespace FarFloer.Signs

section Character

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {A B : Fin d → Set S} {U : Set S}

/-- A character of functions on a set off the families, changed at the generators, gives a
multiplicative sign of the classes that depends on the domain up to a constant. -/
theorem exists_character_of_domains (hU : U ⊆ offCurves A B) {G : (↥U → ℤ) → ℤˣ}
    (hG : ∀ f h, G (f + h) = G f * G h) (hG1 : ∀ n : ℤ, G (fun _ => n) = 1)
    (k : ↥(torus A ∩ torus B) → ℤˣ) :
    ∃ κ : ∀ ⦃x y : ↥(torus A ∩ torus B)⦄,
        WhitneyClass (torus A) (torus B) (x : SymmetricProductSpace S d) y → ℤˣ,
      (∀ ⦃x y z : ↥(torus A ∩ torus B)⦄
        (φ : WhitneyClass (torus A) (torus B) (x : SymmetricProductSpace S d) y)
        (φ' : WhitneyClass (torus A) (torus B) (y : SymmetricProductSpace S d) z),
        κ (x := x) (y := z) (juxtapose φ φ') = κ φ * κ φ') ∧
      (∀ ⦃x y : ↥(torus A ∩ torus B)⦄
        (φ φ' : WhitneyClass (torus A) (torus B) (x : SymmetricProductSpace S d) y)
        (F F' : S → ℤ) (n : ℤ), IsDomain A B φ F → IsDomain A B φ' F' →
        (∀ q ∈ offCurves A B, F' q = F q + n) → κ φ' = κ φ) ∧
      ∀ ⦃x y : ↥(torus A ∩ torus B)⦄
        (φ : WhitneyClass (torus A) (torus B) (x : SymmetricProductSpace S d) y) (F : S → ℤ),
        IsDomain A B φ F → κ φ = k x * k y * G (fun p => F p) := by
  choose dom hdom using fun (x y : ↥(torus A ∩ torus B))
    (φ : WhitneyClass (torus A) (torus B) (x : SymmetricProductSpace S d) y) => exists_isDomain φ
  have hread : ∀ ⦃x y : ↥(torus A ∩ torus B)⦄
      (φ : WhitneyClass (torus A) (torus B) (x : SymmetricProductSpace S d) y) (F : S → ℤ),
      IsDomain A B φ F → (fun p : ↥U => dom x y φ p) = fun p : ↥U => F p := fun x y φ F hF =>
    funext fun p => (hdom x y φ).eqOn hF (hU p.2)
  refine ⟨fun x y φ => k x * k y * G fun p => dom x y φ p, fun x y z φ φ' => ?_,
    fun x y φ φ' F F' n hF hF' h => ?_, fun x y φ F hF => by rw [← hread φ F hF]⟩
  · dsimp only
    rw [hread _ _ (isDomain_juxtapose x.2 y.2 z.2 (hdom x y φ) (hdom y z φ')),
      show (fun p : ↥U => (dom x y φ + dom y z φ') p) =
        (fun p : ↥U => dom x y φ p) + fun p : ↥U => dom y z φ' p from rfl, hG]
    calc _ = k x * (k y * k y) * k z * (G (fun p : ↥U => dom x y φ p) *
          G fun p : ↥U => dom y z φ' p) := by rw [Int.units_mul_self, mul_one]
      _ = _ := by ac_rfl
  · dsimp only
    rw [hread φ F hF, hread φ' F' hF', show (fun p : ↥U => F' p) =
      (fun p : ↥U => F p) + fun _ => n from funext fun p => h p (hU p.2), hG, hG1, mul_one]

end Character

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] [ConnectedSpace S] {d : ℕ} [T2Space (SymmetricProductSpace S d)]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω (SymmetricProductSpace S d)]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)] {a b c : Fin d → Circle → S}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {o₀ab : CoherentOrientation 𝒥ab (torus (range ∘ a)) (torus (range ∘ b))}
  {o₀bc : CoherentOrientation 𝒥bc (torus (range ∘ b)) (torus (range ∘ c))}
  [NeZero d]

/-- **Systems around one pair of corners.**  Where base systems carry a system for triangles, so do
some systems that agree with given ones of the first two pairs on all classes at generators joined
to `x₀` and to `y₀`. -/
theorem exists_system_forall_at
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ))
    (hconn : IsPreconnected (⋃ i, range (b i))ᶜ)
    (h𝒥ab : ∀ J ∈ 𝒥ab, IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J)
    (hjoinab : ∀ J₀ ∈ 𝒥ab, ∀ J₁ ∈ 𝒥ab,
      ∃ K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
        (∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ 𝒥ab) ∧ ContinuousOn K (Icc 0 1) ∧ K 0 = J₀ ∧ K 1 = J₁)
    {Ji : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} (hJi : Ji ∈ 𝒥ab)
    (hi : ∀ (s : ℝ) (q : SymmetricProductSpace S d) (v : Fin d → ℂ),
      Ji s q v = (Complex.I • v : Fin d → ℂ))
    (h𝒥bc : ∀ J ∈ 𝒥bc, IsTamedPath (torus (range ∘ b)) (torus (range ∘ c)) J)
    (hjoinbc : ∀ J₀ ∈ 𝒥bc, ∀ J₁ ∈ 𝒥bc,
      ∃ K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
        (∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ 𝒥bc) ∧ ContinuousOn K (Icc 0 1) ∧ K 0 = J₀ ∧ K 1 = J₁)
    {Ji' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} (hJi' : Ji' ∈ 𝒥bc)
    (hi' : ∀ (s : ℝ) (q : SymmetricProductSpace S d) (v : Fin d → ℂ),
      Ji' s q v = (Complex.I • v : Fin d → ℂ))
    (o₀ac : CoherentOrientation 𝒥ac (torus (range ∘ a)) (torus (range ∘ c)))
    (oab : CoherentOrientation 𝒥ab (torus (range ∘ a)) (torus (range ∘ b)))
    (obc : CoherentOrientation 𝒥bc (torus (range ∘ b)) (torus (range ∘ c)))
    (x₀ : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
    (y₀ : ↥(torus (range ∘ b) ∩ torus (range ∘ c))) :
    ∃ (oab' : CoherentOrientation 𝒥ab (torus (range ∘ a)) (torus (range ∘ b)))
      (obc' : CoherentOrientation 𝒥bc (torus (range ∘ b)) (torus (range ∘ c)))
      (oac : CoherentOrientation 𝒥ac (torus (range ∘ a)) (torus (range ∘ c))),
      (∀ ⦃x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄
        (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
          (x : SymmetricProductSpace S d) y),
        Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
          (x₀ : SymmetricProductSpace S d) y) → HasSignRatio oab oab' φ 1) ∧
      (∀ ⦃x y : ↥(torus (range ∘ b) ∩ torus (range ∘ c))⦄
        (φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c))
          (x : SymmetricProductSpace S d) y),
        Nonempty (WhitneyClass (torus (range ∘ b)) (torus (range ∘ c))
          (y₀ : SymmetricProductSpace S d) y) → HasSignRatio obc obc' φ 1) ∧
      ∀ (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
        (𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
        (G : Set ↥(torus (range ∘ a) ∩ torus (range ∘ b))),
        TriangleOrientation o₀ab o₀bc o₀ac Jab Jbc Jac 𝒦 G →
          Nonempty (TriangleOrientation oab' obc' oac Jab Jbc Jac 𝒦 G) := by
  obtain ⟨χab, hrab, hmab, hcab⟩ :=
    exists_ratio_character ha hb hab has hbs h𝒥ab hjoinab hJi hi o₀ab oab
  obtain ⟨χbc, hrbc, hmbc, hcbc⟩ :=
    exists_ratio_character hb hc hbc hbs hcs h𝒥bc hjoinbc hJi' hi' o₀bc obc
  obtain ⟨hsab, hsbc, hsac⟩ :=
    offTriple_subset (a := range ∘ a) (b := range ∘ b) (c := range ∘ c)
  -- loops with one parity off the middle family have one parity everywhere
  have hone : ∀ {A B : Fin d → Set S} {F : S → ℤ}, offCurves A B ⊆ (⋃ i, range (b i))ᶜ →
      HasBlockParity A B (⋃ i, range (b i))ᶜ F → ∃ e : ℤ, ∀ p ∈ offCurves A B, (2 : ℤ) ∣ F p - e :=
    fun {A B F} hV hF => by
      rcases (offCurves A B).eq_empty_or_nonempty with h | ⟨q, hq⟩
      · exact ⟨0, fun p hp => absurd hp (h ▸ notMem_empty p)⟩
      · exact ⟨F q, fun p hp => hF _ hconn Subset.rfl p ⟨hV hp, hp⟩ q ⟨hV hq, hq⟩⟩
  obtain ⟨G, k, l, hG, hG1, hkl⟩ := exists_common_signs (χ := χab) (χ' := χbc)
    (U := offTriple (range ∘ a) (range ∘ b) (range ∘ c)) hmab hmbc
    (fun x y φ φ' F F' n hF hF' h => by
      obtain ⟨p₁, p₂⟩ := hasBlockParity_of_congruent ha hb hc (finite_curves_inter ha hc hac)
        (fun q hq => hF.eventually_eq ha hb hq) (fun q hq => hF'.eventually_eq hb hc hq) h
      obtain ⟨e, he⟩ := hone (fun _ h h' => h (Or.inr h')) p₁
      obtain ⟨e', he'⟩ := hone (fun _ h h' => h (Or.inl h')) p₂
      rw [eq_one_of_parity ha hb hab hmab hcab x φ F e hF he,
        eq_one_of_parity hb hc hbc hmbc hcbc y φ' F' e' hF' he'])
    (fun x y => Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
        (x₀ : SymmetricProductSpace S d) x) ∧
      Nonempty (WhitneyClass (torus (range ∘ b)) (torus (range ∘ c))
        (y₀ : SymmetricProductSpace S d) y))
    fun x x' y y' h h' => ⟨(joinedSetoid _ _).trans ((joinedSetoid _ _).symm h.1) h'.1,
      (joinedSetoid _ _).trans ((joinedSetoid _ _).symm h.2) h'.2⟩
  obtain ⟨κab, hm₁, hd₁, h₁⟩ := exists_character_of_domains hsab hG hG1 k
  obtain ⟨κbc, hm₂, hd₂, h₂⟩ := exists_character_of_domains hsbc hG hG1 l
  obtain ⟨κac, hm₃, hd₃, h₃⟩ := exists_character_of_domains hsac hG hG1 fun _ => 1
  obtain ⟨oab', hab'⟩ := exists_orientation_of_character ha hb hab o₀ab hm₁ hd₁
  obtain ⟨obc', hbc'⟩ := exists_orientation_of_character hb hc hbc o₀bc hm₂ hd₂
  obtain ⟨oac, hac'⟩ := exists_orientation_of_character ha hc hac o₀ac hm₃ hd₃
  have hfree : ∀ p : ↥(offTriple (range ∘ a) (range ∘ b) (range ∘ c)),
      (∀ i, (p : S) ∉ range (a i)) ∧ (∀ i, (p : S) ∉ range (b i)) ∧ ∀ i, (p : S) ∉ range (c i) :=
    fun p => ⟨(notMem_of_mem_offCurves (hsab p.2)).1, (notMem_of_mem_offCurves (hsab p.2)).2,
      (notMem_of_mem_offCurves (hsbc p.2)).2⟩
  choose dtri hdtri using fun (x : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
    (y : ↥(torus (range ∘ b) ∩ torus (range ∘ c))) (v : ↥(torus (range ∘ a) ∩ torus (range ∘ c)))
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      (x : SymmetricProductSpace S d) y v)
    (p : ↥(offTriple (range ∘ a) (range ∘ b) (range ∘ c))) =>
      exists_isTriangleMultiplicity (hfree p).1 (hfree p).2.1 (hfree p).2.2 ψ
  have huniq : ∀ {x : ↥(torus (range ∘ a) ∩ torus (range ∘ b))}
      {y : ↥(torus (range ∘ b) ∩ torus (range ∘ c))} {v : ↥(torus (range ∘ a) ∩ torus (range ∘ c))}
      (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
        (x : SymmetricProductSpace S d) y v)
      (p : ↥(offTriple (range ∘ a) (range ∘ b) (range ∘ c))) {n : ℤ},
      IsTriangleMultiplicity (p : S) ψ n → dtri x y v ψ p = n := fun ψ p n hn =>
    (existsUnique_isTriangleMultiplicity (hfree p).1 (hfree p).2.1 (hfree p).2.2 ψ).unique
      (hdtri _ _ _ ψ p) hn
  have hsq : ∀ u v w z : ℤˣ, u * v * w * (v * z) = u * (w * z) := fun u v w z => by
    calc _ = u * (v * v) * (w * z) := by ac_rfl
      _ = _ := by rw [Int.units_mul_self, mul_one]
  refine ⟨oab', obc', oac, fun x y φ hy J r hJ hr β hβ => ?_, fun x y φ hy J r hJ hr β hβ => ?_,
    fun _ _ _ _ _ o => ⟨twistTriangle o (fun x y v ψ => k x * l y * G (dtri x y v ψ))
      hab' hbc' hac' (fun x' x y v φ ψ => ?_) (fun x y' y v φ ψ => ?_) fun x y v v' ψ φ => ?_⟩⟩
  · obtain ⟨F, hF⟩ := exists_isDomain φ
    rw [hab' φ J r hJ hr β hβ, hrab φ J r hJ hr β hβ, h₁ φ F hF,
      (hkl y y₀ ⟨hy, (joinedSetoid _ _).refl y₀⟩).1 x φ F hF, Units.val_one, one_mul]
  · obtain ⟨F, hF⟩ := exists_isDomain φ
    rw [hbc' φ J r hJ hr β hβ, hrbc φ J r hJ hr β hβ, h₂ φ F hF,
      (hkl x₀ y ⟨(joinedSetoid _ _).refl x₀, hy⟩).2 x φ F hF, Units.val_one, one_mul]
  · obtain ⟨F, hF⟩ := exists_isDomain φ
    rw [h₁ φ F hF, show dtri x' y v (spliceFirst φ ψ) =
      (fun p : ↥(offTriple (range ∘ a) (range ∘ b) (range ∘ c)) => F p) + dtri x y v ψ from
        funext fun p => huniq _ p (isTriangleMultiplicity_spliceFirst (hfree p).1 (hfree p).2.1
          (hfree p).2.2 ((hF _ (hsab p.2) _).2 rfl) (hdtri x y v ψ p)), hG, mul_assoc (k x) (l y),
      hsq]
    ac_rfl
  · obtain ⟨F, hF⟩ := exists_isDomain φ
    rw [h₂ φ F hF, show dtri x y' v (spliceSecond φ ψ) =
      (fun p : ↥(offTriple (range ∘ a) (range ∘ b) (range ∘ c)) => F p) + dtri x y v ψ from
        funext fun p => huniq _ p (isTriangleMultiplicity_spliceSecond (hfree p).1 (hfree p).2.1
          (hfree p).2.2 ((hF _ (hsbc p.2) _).2 rfl) (hdtri x y v ψ p)), hG,
      mul_comm (k x) (l y), mul_assoc (l y) (k x), hsq]
    ac_rfl
  · obtain ⟨F, hF⟩ := exists_isDomain φ
    rw [h₃ φ F hF, show dtri x y v' (spliceThird ψ φ) =
        dtri x y v ψ + fun p : ↥(offTriple (range ∘ a) (range ∘ b) (range ∘ c)) => F p from
      funext fun p => huniq _ p (isTriangleMultiplicity_spliceThird (hfree p).1 (hfree p).2.1
        (hfree p).2.2 (hdtri x y v ψ p) ((hF _ (hsac p.2) _).2 rfl)), hG, one_mul, one_mul,
      ← mul_assoc]

end FarFloer.Signs

end
