/-
A chain map of the flavours given by numbers of points over classes of index zero.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.DiscCounts

/-!
# Chain maps given by points of index zero

Let points over the classes of index zero, such as the solutions of a continuation equation, be
non-negative at the basepoint and finitely many of each multiplicity there, and let the broken
pairs over every class of index one be even in number.  Then their numbers modulo two, sorted by
the multiplicity, intertwine the coefficients of the differentials of the two paths: all
multiplicities enter, as for the map of Ozsváth and Szabó, p.52.

## Main definitions

* `FloerAnalysis.DiscLevels.pointCount N z x y n`: the number modulo two of the points.
* `FloerAnalysis.DiscLevels.MapInputs α β z J J' N G`: finiteness, positivity and even ends.

## Main results

* `FloerAnalysis.DiscLevels.MapInputs.convolve_comm`: the chain map identity.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis.Degeneration

noncomputable section

namespace FloerAnalysis.DiscLevels

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β : Fin d → Circle → S} {T : Type*}

/-- The number modulo two of the points from `x` to `y` of multiplicity `n` at `z`. -/
def pointCount (N : ∀ x y : Gen α β, Cls α β x y → Set T) (z : S) (x y : Gen α β) (n : ℤ) :
    ZMod 2 :=
  (Nat.card (Counted (A := Point N) (fun _ _ t => t.1.1) z x y n) : ZMod 2)

variable (α β) in
/-- On the generators in `G`: finitely many points of each multiplicity, none negative, and evenly
many broken pairs over the classes of index one. -/
structure MapInputs (z : S)
    (J J' : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (N : ∀ x y : Gen α β, Cls α β x y → Set T) (G : Set (Gen α β)) : Prop where
  /-- Each multiplicity has finitely many points. -/
  finite : ∀ x ∈ G, ∀ y ∈ G, ∀ n,
    Finite (Counted (A := Point N) (fun _ _ t => t.1.1) z x y n)
  /-- The points are not negative at the basepoint. -/
  nonneg : ∀ (x y : Gen α β) (φ : Cls α β x y), (N x y φ).Nonempty →
    ∀ n, IsClassMultiplicity (range ∘ α) (range ∘ β) z φ n → 0 ≤ n
  /-- The broken pairs are even over every class of index one. -/
  ends : ∀ (x v : Gen α β) (χ : Cls α β x v), IsMaslovIndex (range ∘ α) (range ∘ β) χ 1 →
    (Nat.card ((Σ (y : Gen α β) (φ : {φ : Cls α β x y //
          IsMaslovIndex (range ∘ α) (range ∘ β) φ 1})
        (ψ : {ψ : Cls α β y v // IsMaslovIndex (range ∘ α) (range ∘ β) ψ 0 ∧
          juxtapose φ.1 ψ = χ}), ↥(Orbits α β J φ.1) × ↥(N y v ψ.1)) ⊕
      (Σ (y : Gen α β) (φ : {φ : Cls α β x y //
          IsMaslovIndex (range ∘ α) (range ∘ β) φ 0})
        (ψ : {ψ : Cls α β y v // IsMaslovIndex (range ∘ α) (range ∘ β) ψ 1 ∧
          juxtapose φ.1 ψ = χ}), ↥(N x y φ.1) × ↥(Orbits α β J' ψ.1))) : ZMod 2) = 0

variable {z : S}
  {J J' : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {N : ∀ x y : Gen α β, Cls α β x y → Set T} {G : Set (Gen α β)}
  (h : MapInputs α β z J J' N G)

include h in
/-- The numbers of points vanish for negative multiplicities. -/
theorem MapInputs.pointCount_of_neg (x y : Gen α β) {n : ℤ} (hn : n < 0) :
    pointCount N z x y n = 0 := by
  have : IsEmpty (Counted (A := Point N) (fun _ _ t => t.1.1) z x y n) :=
    ⟨fun t => absurd (h.nonneg x y _ ⟨_, t.1.2.2⟩ n t.2) (not_le.2 hn)⟩
  simp [pointCount]

include h in
/-- **The numbers of points intertwine the differentials.** -/
theorem MapInputs.convolve_comm [Finite G] (hα : CurveFamily.IsCurveFamily α)
    (hβ : CurveFamily.IsCurveFamily β) (hαβ : CurveFamily.Crosses α β)
    (hz : z ∈ offCurves (range ∘ α) (range ∘ β))
    (hclosed : ∀ x y : Gen α β, x ∈ G → Nonempty (Cls α β x y) → y ∈ G)
    (hfin : ∀ x ∈ G, ∀ y ∈ G, ∀ n, Finite (LevelDisc α β z J x y n))
    (hfin' : ∀ x ∈ G, ∀ y ∈ G, ∀ n, Finite (LevelDisc α β z J' x y n))
    (hnn : ∀ (x y : Gen α β) (φ : Cls α β x y), (Orbits α β J φ).Nonempty →
      ∀ n, IsClassMultiplicity (range ∘ α) (range ∘ β) z φ n → 0 ≤ n)
    (hnn' : ∀ (x y : Gen α β) (φ : Cls α β x y), (Orbits α β J' φ).Nonempty →
      ∀ n, IsClassMultiplicity (range ∘ α) (range ∘ β) z φ n → 0 ≤ n) (x v : G) (n : ℤ) :
    FlavourLevels.convolve (fun a b : G => count α β z J a b)
        (fun a b : G => pointCount N z a b) x v n =
      FlavourLevels.convolve (fun a b : G => pointCount N z a b)
        (fun a b : G => count α β z J' a b) x v n := by
  have hN : ∀ x y (t : Point N x y) n,
      IsClassMultiplicity (range ∘ α) (range ∘ β) z t.1.1 n → 0 ≤ n :=
    fun x y t => h.nonneg x y _ ⟨_, t.2.2⟩
  have hc : ∀ (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x),
      (∀ x ∈ G, ∀ y ∈ G, ∀ n, Finite (LevelDisc α β z J x y n)) → ∀ (a b : G) k, 0 ≤ k →
      count α β z J a b k = (Nat.card (LevelDisc α β z J a.1 b.1 k) : ZMod 2) :=
    fun J hJ a b k hk => levelCount_eq_natCard hα hβ hαβ hz hk (hJ a.1 a.2 b.1 b.2 k)
  refine Eq.trans (convolve_eq_natCard (A := Disc α β J) (B := Point N) (f := fun _ _ t => t.1.1)
      (g := fun _ _ t => t.1.1) hz (fun a b t => hnn a b _ ⟨_, t.2.2⟩) hN hclosed
      hfin h.finite (a := fun a b : G => count α β z J a b)
      (b := fun a b : G => pointCount N z a b) (hc J hfin) (fun _ _ _ _ => rfl) x v n)
    (Eq.trans ?_ (convolve_eq_natCard (A := Point N) (B := Disc α β J')
      (f := fun _ _ t => t.1.1) (g := fun _ _ t => t.1.1) hz hN
      (fun a b t => hnn' a b _ ⟨_, t.2.2⟩) hclosed h.finite hfin'
      (a := fun a b : G => pointCount N z a b) (b := fun a b : G => count α β z J' a b)
      (fun _ _ _ _ => rfl) (hc J' hfin') x v n).symm)
  refine CharTwo.add_eq_zero.1 ?_
  have := finite_pairs (A := Disc α β J) (B := Point N) (f := fun _ _ t => t.1.1)
    (g := fun _ _ t => t.1.1) hz (fun a b t => hnn a b _ ⟨_, t.2.2⟩) hN hclosed
    hfin h.finite x.2 v.2 n
  have := finite_pairs (A := Point N) (B := Disc α β J') (f := fun _ _ t => t.1.1)
    (g := fun _ _ t => t.1.1) hz hN (fun a b t => hnn' a b _ ⟨_, t.2.2⟩) hclosed
    h.finite hfin' x.2 v.2 n
  rw [← Nat.cast_add, ← Nat.card_sum]
  refine BrokenCount.natCard_eq_zero_of_fibers
    (Sum.elim (fun t => juxtapose t.1.2.1.1.1 t.1.2.2.1.1)
      fun t => juxtapose t.1.2.1.1.1 t.1.2.2.1.1) fun χ => ?_
  by_cases hχ : IsMaslovIndex (range ∘ α) (range ∘ β) χ 1 ∧
      IsClassMultiplicity (range ∘ α) (range ∘ β) z χ n
  · rw [← h.ends x.1 v.1 χ hχ.1]
    refine congrArg Nat.cast (Nat.card_congr (Equiv.subtypeSum.trans (Equiv.sumCongr ?_ ?_)))
    · exact
        { toFun := fun t => ⟨t.1.1.1, t.1.1.2.1.1, ⟨t.1.1.2.2.1.1, t.1.1.2.2.1.2, t.2⟩,
            t.1.1.2.1.2, t.1.1.2.2.2⟩
          invFun := fun s => ⟨⟨⟨s.1, ⟨s.2.1, s.2.2.2.1⟩, ⟨s.2.2.1.1, s.2.2.1.2.1⟩, s.2.2.2.2⟩,
            s.2.2.1.2.2.symm ▸ hχ.2⟩, s.2.2.1.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    · exact
        { toFun := fun t => ⟨t.1.1.1, t.1.1.2.1.1, ⟨t.1.1.2.2.1.1, t.1.1.2.2.1.2, t.2⟩,
            t.1.1.2.1.2, t.1.1.2.2.2⟩
          invFun := fun s => ⟨⟨⟨s.1, ⟨s.2.1, s.2.2.2.1⟩, ⟨s.2.2.1.1, s.2.2.1.2.1⟩, s.2.2.2.2⟩,
            s.2.2.1.2.2.symm ▸ hχ.2⟩, s.2.2.1.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
  · refine Eq.trans (congrArg Nat.cast (Nat.card_eq_zero.2 (.inl ⟨?_⟩))) Nat.cast_zero
    rintro ⟨t | t, ht⟩ <;>
    · refine hχ ⟨ht ▸ (isMaslovIndex_juxtapose hα hβ hαβ x.1.2 t.1.1.2 v.1.2 t.1.2.1.1.2
        t.1.2.2.1.2 1).2 rfl, ht ▸ t.2⟩

end FloerAnalysis.DiscLevels
