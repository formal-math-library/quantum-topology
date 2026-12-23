/-
The torsion of the exterior of a closed braid as a torsion of a covering of a piece of a gluing.
-/
import Canon.Lemmas.Alexander.BraidExteriorTorsion.Meridian
import Canon.Lemmas.Alexander.BraidExteriorTorsion.Piece
import Canon.Lemmas.CWComplex.TorsionModel
import Canon.Lemmas.Knot.ExteriorTriangulation

/-!
# The torsion of a covering of a closed braid exterior

The exterior of a closed braid has a finite CW structure, so a covering with commutative group
and path connected total space of a space homeomorphic to it has the torsion `Δ(t) / (t - 1)` up
to units along a class that is one on one meridian of each component, with no cell structure in
the hypotheses: the form in which it enters the surgery formula.

* `Alexander.exists_isModelTorsion_exterior_of_colours`: the torsion of the piece along a class
  with a value `1` on some meridian.
* `Alexander.exists_isModelTorsion_exterior_of_isClosedBraidFrom`: along the class one on every
  meridian.
-/

open scoped Manifold LaurentPolynomial
open LaurentPolynomial Topology

namespace Alexander

variable {n m : ℕ} [NeZero m] {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- **The torsion of a covering of the exterior of a closed braid along a class.**  Let
`π : F → A` be a covering with commutative group and path connected total space of a space `A`
homeomorphic to the exterior of a closed braid, and let `ψ` be `t ^ a i` on a translation to which
a meridian of the component `i` lifts, with `a (lab q) = 1`.  In a field `K` containing
`ℤ[t, t⁻¹]` the torsion of `F` along `ψ` is `ι u * ι Δ / (ι t - 1)` for a unit `u` and the
cofactor `Δ` at `q` of the free differentials of the Artin relators. -/
theorem exists_isModelTorsion_exterior_of_colours (hw : w ≠ [])
    (hL : Braid.IsClosedBraidFrom w f L) (N : Knot.Tube L.toSphere)
    {A F G : Type} [TopologicalSpace A] [TopologicalSpace F] [PathConnectedSpace F] [CommGroup G]
    [MulAction G F] [ContinuousConstSMul G F] {π : F → A} (hπ : IsQuotientCoveringMap π G)
    (h : A ≃ₜ ↥N.exterior) (ψ : G →* Multiplicative ℤ) (a : Fin m → ℤ) {lab : Fin n → Fin m}
    (hlab : ∀ k, (Braid.strandPerm w).SameCycle (f (lab k)) k) (q : Fin n) (hq₁ : a (lab q) = 1)
    (hψ : ∀ i, ∃ (e : F) (g : G) (γ : Path (h (π e)) (h (π e))) (c : Path e (g • e)),
      (∀ t, h (π (c t)) = γ t) ∧ L.toSphere.IsMeridian i
        (FundamentalGroup.map N.exteriorInclusion (h (π e))
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) ∧
      ψ g = Multiplicative.ofAdd (a i))
    {K : Type} [Field K] (ι : ℤ[T;T⁻¹] →+* K) (hι : Function.Injective ι) :
    ∃ u : ℤ[T;T⁻¹]ˣ, RelCWComplex.IsModelTorsion F (ι.comp (groupRingHom ψ))
      (ι u * ι ((multiMatrix (Braid.artinRelator w)
        (FreeGroup.lift fun s => Multiplicative.ofAdd (a (lab s)))).adjugate q q) /
          (ι (T 1) - 1)) := by
  obtain ⟨_, _⟩ := N.exists_finite_cwComplex_exterior
  obtain ⟨k, M, P, b, g, hgi, hgs, hk, hτ⟩ := exists_exteriorPiece_of_colours hw hL N hπ h ψ a
    hlab q hq₁ fun e g γ c hc i hm => N.forall_meridian_translation hπ h ψ _ hψ e g γ c hc i hm
  obtain ⟨u, hu⟩ := hτ ι hι
  exact ⟨u, P, k, b, g, 1, hgi, hgs, ⟨M, hk⟩,
    hu.symm.trans (by rw [Units.val_one, Int.cast_one, one_mul])⟩

/-- **The torsion of a covering of the exterior of a closed braid.**  Let `q : F → A` be a
covering with commutative group and path connected total space of a space `A` homeomorphic to
the exterior of a closed braid, and let `ψ` be `t` on a translation to which a meridian of each
component lifts.  In a field `K` containing `ℤ[t, t⁻¹]` the torsion of `F` along `ψ` is
`ι u * ι Δ / (ι t - 1)` for a unit `u` and the Burau polynomial `Δ` of the braid. -/
theorem exists_isModelTorsion_exterior_of_isClosedBraidFrom (hw : w ≠ [])
    (hL : Braid.IsClosedBraidFrom w f L) (N : Knot.Tube L.toSphere)
    {A F G : Type} [TopologicalSpace A] [TopologicalSpace F] [PathConnectedSpace F] [CommGroup G]
    [MulAction G F] [ContinuousConstSMul G F] {q : F → A} (hq : IsQuotientCoveringMap q G)
    (h : A ≃ₜ ↥N.exterior) (ψ : G →* Multiplicative ℤ)
    (hψ : ∀ i, ∃ (e : F) (g : G) (γ : Path (h (q e)) (h (q e))) (c : Path e (g • e)),
      (∀ t, h (q (c t)) = γ t) ∧ L.toSphere.IsMeridian i
        (FundamentalGroup.map N.exteriorInclusion (h (q e))
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) ∧
      ψ g = Multiplicative.ofAdd 1)
    {K : Type} [Field K] (ι : ℤ[T;T⁻¹] →+* K) (hι : Function.Injective ι) :
    ∃ u : ℤ[T;T⁻¹]ˣ, RelCWComplex.IsModelTorsion F (ι.comp (groupRingHom ψ))
      (ι u * ι (Burau.alexander (Braid.BraidGroup.mk n (FreeGroup.mk w))) / (ι (T 1) - 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := by
    obtain ⟨⟨i, -⟩, -⟩ := List.exists_mem_of_ne_nil w hw
    exact ⟨n - 1, by have := i.isLt; omega⟩
  choose lab hlab using fun k => (hL.1 k).exists
  obtain ⟨u, hu⟩ := exists_isModelTorsion_exterior_of_colours hw hL N hq h ψ (fun _ => 1) hlab 0
    rfl hψ ι hι
  obtain ⟨v, hv⟩ := (Burau.associated_adjugate_multiMatrix_artinRelator_alexander w).symm
  exact ⟨u * v, by rwa [← hv, map_mul, mul_comm (ι (Burau.alexander _)), ← mul_assoc, ← map_mul,
    ← Units.val_mul] at hu⟩

end Alexander
