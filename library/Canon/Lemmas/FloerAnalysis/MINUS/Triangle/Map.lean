/-
The triangle map of the minus complexes, with the multiplicities at the basepoints as exponents.
-/
import Canon.FloerAnalysis.TriangleMap
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Lemmas.FloerAnalysis.HAT.BrokenCount
import Canon.Lemmas.FloerAnalysis.MINUS.FilteredLaws

/-!
# Triangle maps on minus complexes

For three families of curves and a family of structures over the triangle, the entry of the minus
triangle map at three generators is the polynomial whose coefficient of `U^k` is the number,
modulo two, of the holomorphic triangles connecting them in the classes of index zero with
multiplicities `k` at the basepoints.  With all the variables set to zero it is the map on hat
complexes.

## Main definitions

* `FloerAnalysis.MinusTriangle.Triangles`: the triangles of one monomial.
* `FloerAnalysis.MinusTriangle.RigidTriangles`: the triangles in classes of index zero.
* `FloerAnalysis.MinusTriangle.map`: the bilinear map over the polynomial ring.

## Main results

* `FloerAnalysis.MinusTriangle.coeff_map_apply`: its coefficients.
* `FloerAnalysis.MinusTriangle.exists_class_of_mem_support`: a monomial has a triangle.
* `FloerAnalysis.MinusTriangle.constantCoeff_map_apply`: the entries with no variables are those
  of the map on hat complexes.
-/

open scoped Manifold ContDiff TensorProduct

open HeegaardFloer

noncomputable section

namespace FloerAnalysis.MinusTriangle

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d l : ℕ} (a b c : Fin d → Set S) (w : Fin l → S)
  (J : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- The triangles that give the monomial `U^k v` at `x` and `y`: a class whose only index is zero
and whose only multiplicities at the basepoints are `k`, and a holomorphic triangle in it. -/
abbrev Triangles (k : Fin l →₀ ℕ) (x y v : SymmetricProductSpace S d) : Type _ :=
  Σ ψ : {ψ : TriangleClass (torus a) (torus b) (torus c) x y v //
      (∀ μ, IsTriangleIndex a b c ψ μ ↔ μ = 0) ∧
        ∀ i n, IsTriangleMultiplicity (w i) ψ n ↔ n = k i},
    triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ.1

/-- The triangles in the classes of index zero, whatever their multiplicities. -/
abbrev RigidTriangles (x y v : SymmetricProductSpace S d) : Type _ :=
  Σ ψ : {ψ : TriangleClass (torus a) (torus b) (torus c) x y v // IsTriangleIndex a b c ψ 0},
    triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ.1

/-- The entry at three points: the coefficient of `U^k` is the number of its triangles. -/
def entry (x y v : SymmetricProductSpace S d) : MvPolynomial (Fin l) (ZMod 2) :=
  ∑ᶠ k : Fin l →₀ ℕ, MvPolynomial.monomial k (Nat.card (Triangles a b c w J k x y v) : ZMod 2)

/-- The triangle map of the minus complexes, bilinear over the polynomial ring. -/
def map :
    (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (↥(torus b ∩ torus c) →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (↥(torus a ∩ torus c) →₀ MvPolynomial (Fin l) (ZMod 2)) :=
  Finsupp.linearCombination _ fun x : ↥(torus a ∩ torus b) =>
    Finsupp.linearCombination _ fun y : ↥(torus b ∩ torus c) =>
      ∑ᶠ v : ↥(torus a ∩ torus c), Finsupp.single v (entry a b c w J x y v)

variable {a b c w J}

/-- The triangles of one monomial are among those of index zero. -/
theorem finite_triangles {x y v : SymmetricProductSpace S d}
    (hfin : Finite (RigidTriangles a b c J x y v)) (k : Fin l →₀ ℕ) :
    Finite (Triangles a b c w J k x y v) := by
  refine Finite.of_injective
    (fun p => (⟨⟨p.1.1, (p.1.2.1 0).2 rfl⟩, p.2⟩ : RigidTriangles a b c J x y v)) ?_
  rintro ⟨⟨ψ, hψ⟩, u⟩ ⟨⟨ψ', hψ'⟩, u'⟩ h
  cases h
  rfl

/-- Only finitely many monomials have triangles. -/
theorem finite_exponents {x y v : SymmetricProductSpace S d}
    (hfin : Finite (RigidTriangles a b c J x y v)) :
    {k : Fin l →₀ ℕ | Nonempty (Triangles a b c w J k x y v)}.Finite := by
  classical
  let f : RigidTriangles a b c J x y v → (Fin l →₀ ℕ) := fun p =>
    if h : ∃ k : Fin l →₀ ℕ, ∀ i n, IsTriangleMultiplicity (w i) p.1.1 n ↔ n = k i then h.choose
    else 0
  refine (Set.finite_range f).subset ?_
  rintro k ⟨p⟩
  obtain ⟨⟨ψ, h0, hk⟩, u⟩ := p
  have h : ∃ k : Fin l →₀ ℕ, ∀ i n, IsTriangleMultiplicity (w i) ψ n ↔ n = k i := ⟨k, hk⟩
  refine ⟨(⟨⟨ψ, (h0 0).2 rfl⟩, u⟩ : RigidTriangles a b c J x y v), ?_⟩
  simp only [f, dif_pos h]
  ext i
  exact_mod_cast (hk i (h.choose i)).1 ((h.choose_spec i _).2 rfl)

/-- The coefficient of `U^k` in an entry is the number of its triangles. -/
theorem coeff_entry {x y v : SymmetricProductSpace S d}
    (hfin : Finite (RigidTriangles a b c J x y v)) (k : Fin l →₀ ℕ) :
    MvPolynomial.coeff k (entry a b c w J x y v) =
      (Nat.card (Triangles a b c w J k x y v) : ZMod 2) := by
  classical
  have hs := finite_exponents (w := w) hfin
  have hz : ∀ k ∉ hs.toFinset, (Nat.card (Triangles a b c w J k x y v) : ZMod 2) = 0 :=
    fun k hk => by
      have : IsEmpty (Triangles a b c w J k x y v) :=
        not_nonempty_iff.1 fun h => hk (hs.mem_toFinset.2 h)
      simp
  rw [entry, finsum_eq_sum_of_support_subset _ (s := hs.toFinset) (fun j hj => ?_)]
  · simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · exact (hz k h).symm
  · by_contra hjs
    rw [Function.mem_support, hz j hjs] at hj
    exact hj (map_zero _)

/-- The entries of the map. -/
theorem map_single_single_apply [Finite ↥(torus a ∩ torus c)] (x : ↥(torus a ∩ torus b))
    (y : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c)) :
    map a b c w J (Finsupp.single x 1) (Finsupp.single y 1) v = entry a b c w J x y v := by
  simp only [map, Finsupp.linearCombination_single, one_smul,
    BrokenCount.finsum_single_apply]

/-- **The coefficients of the triangle map.** -/
theorem coeff_map_apply [Finite ↥(torus a ∩ torus c)] {x : ↥(torus a ∩ torus b)}
    {y : ↥(torus b ∩ torus c)} {v : ↥(torus a ∩ torus c)}
    (hfin : Finite (RigidTriangles a b c J x y v)) (k : Fin l →₀ ℕ) :
    MvPolynomial.coeff k (map a b c w J (Finsupp.single x 1) (Finsupp.single y 1) v) =
      (Nat.card (Triangles a b c w J k x y v) : ZMod 2) := by
  rw [map_single_single_apply, coeff_entry hfin]

/-- A monomial of the image of two generators comes from a counted class with a triangle. -/
theorem exists_class_of_mem_support [Finite ↥(torus a ∩ torus c)] {x : ↥(torus a ∩ torus b)}
    {y : ↥(torus b ∩ torus c)} {v : ↥(torus a ∩ torus c)}
    (hfin : Finite (RigidTriangles a b c J x y v)) {k : Fin l →₀ ℕ}
    (hk : k ∈ (map a b c w J (Finsupp.single x 1) (Finsupp.single y 1) v).support) :
    ∃ ψ : TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v,
      IsTriangleIndex a b c ψ 0 ∧ (∀ i, IsTriangleMultiplicity (w i) ψ (k i)) ∧
        (triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ).Nonempty := by
  rw [MvPolynomial.mem_support_iff, coeff_map_apply hfin] at hk
  have : Nonempty (Triangles a b c w J k (x : SymmetricProductSpace S d) y v) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hk
  obtain ⟨⟨⟨ψ, h0, hw⟩, u⟩⟩ := this
  exact ⟨ψ, (h0 0).2 rfl, fun i => (hw i _).2 rfl, ⟨u.1, u.2⟩⟩

/-- With no variable the entries are those of the map on hat complexes. -/
theorem constantCoeff_map_apply [Finite ↥(torus a ∩ torus c)] (x : ↥(torus a ∩ torus b))
    (y : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c))
    (hfin : Finite (RigidTriangles a b c J x y v)) :
    MvPolynomial.constantCoeff (map a b c w J (Finsupp.single x 1) (Finsupp.single y 1) v) =
      triangleMap a b c w J (Finsupp.single x 1 ⊗ₜ[ZMod 2] Finsupp.single y 1) v := by
  classical
  have hhat : triangleMap a b c w J (Finsupp.single x 1 ⊗ₜ[ZMod 2] Finsupp.single y 1) v =
      ((rigidTriangles a b c w J (x : SymmetricProductSpace S d) y v).ncard : ZMod 2) := by
    simp [triangleMap, finsuppTensorFinsupp'_single_tmul_single, BrokenCount.finsum_single_apply]
  rw [hhat, MvPolynomial.constantCoeff_eq, coeff_map_apply hfin, ← Nat.card_coe_set_eq]
  refine congrArg Nat.cast (Nat.card_eq_of_bijective (fun p => ⟨p.2.1, p.1.1,
    fun i n => (p.1.2.2 i n).trans (by simp), p.1.2.1, p.2.2⟩) ⟨?_, ?_⟩)
  · rintro ⟨⟨ψ, h⟩, u, hu⟩ ⟨⟨ψ', h'⟩, u', hu'⟩ e
    obtain rfl : u = u' := congrArg Subtype.val e
    obtain rfl : ψ = ψ' := hu.choose_spec.1.symm.trans hu'.choose_spec.1
    rfl
  · rintro ⟨u, ψ, hw, h0, hu⟩
    exact ⟨⟨⟨ψ, h0, fun i n => (hw i n).trans (by simp)⟩, u, hu⟩, rfl⟩

end FloerAnalysis.MinusTriangle
