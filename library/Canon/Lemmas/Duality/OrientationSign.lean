/-
Comparing two orientations of one manifold.
-/
import Canon.Lemmas.Duality.OrientationExistence
import Canon.Lemmas.Duality.Oriented.ReverseOrientation

/-!
# Two orientations differ by a sign

At every point two orientations of a manifold differ by a sign, which is unique and locally
constant.  So on a connected manifold, and on one whose components are permuted transitively by
maps which keep both orientations, they differ by one sign.

## Main definitions and results

* `AlgebraicTopology.signedOrientation`: an orientation times a sign.
* `AlgebraicTopology.IsOrientation.exists_units_eventually`: the local sign.
* `AlgebraicTopology.exists_eq_signedOrientation`: the global one.
-/

open Filter Set
open scoped Topology

noncomputable section

namespace AlgebraicTopology

variable {M : Type} [TopologicalSpace M] {n : ℕ} {O O' : singularChain M n → M → Prop}

/-- An orientation times a sign. -/
def signedOrientation (u : ℤˣ) (O : singularChain M n → M → Prop) :
    singularChain M n → M → Prop :=
  fun z x => O (u • z) x

/-- An orientation times a sign is an orientation. -/
theorem IsOrientation.signed (hO : IsOrientation O) (hn : n ≠ 0) (u : ℤˣ) :
    IsOrientation (signedOrientation u O) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · have e : signedOrientation 1 O = O :=
      funext fun z => funext fun x => congrArg (fun c => O c x) (one_smul ℤˣ z)
    rwa [e]
  · have e : signedOrientation (-1) O = fun z x => O (-z) x :=
      funext fun z => funext fun x => congrArg (fun c => O c x) (by rw [Units.neg_smul, one_smul])
    rw [e]
    exact hO.reverse hn

/-- A map which carries an orientation to another does so for their multiples by a sign. -/
theorem MapsOrientation.signed {M' : Type} [TopologicalSpace M'] {f : C(M, M')}
    {P : singularChain M' n → M' → Prop} (h : MapsOrientation f O P) (u : ℤˣ) :
    MapsOrientation f (signedOrientation u O) (signedOrientation u P) := fun z x hz => by
  show P (u • singularChainPush n f z) (f x)
  rw [Units.smul_def, ← map_zsmul, ← Units.smul_def]
  exact h _ x hz

/-- **The local sign between two orientations.** -/
theorem IsOrientation.exists_units_eventually [T2Space M] (hO : IsOrientation O)
    (hO' : IsOrientation O') (hn : n ≠ 0) (x : M) :
    ∃ u : ℤˣ, ∀ᶠ y in 𝓝 x, ∀ z, O z y ↔ O' (u • z) y := by
  obtain ⟨e, hx, he⟩ := hO x
  obtain ⟨e', hx', he'⟩ := hO' x
  refine ⟨chartOrientationSign e e' x, ?_⟩
  filter_upwards [eventually_chartOrientationSign_eq hn hx hx', e.open_source.mem_nhds hx,
    e'.open_source.mem_nhds hx'] with y hy hye hye' z
  rw [he y hye, he' y hye', ← hy]
  exact isOrientationCycleAt_iff_chartOrientationSign_smul hn hye hye' z

/-- **The sign is unique.** -/
theorem IsOrientation.units_eq [T2Space M] (hO : IsOrientation O) (hn : n ≠ 0) {u v : ℤˣ} {x : M}
    {z : singularChain M n} (hz : O (u • z) x) (hz' : O (v • z) x) : u = v := by
  obtain ⟨e, hx, he⟩ := hO x
  have h1 := (hO.homologousRel hz hz').sub_zero
  have hc : v • z = ((v * u : ℤˣ) : ℤ) • (u • z) := by
    rw [← Units.smul_def, smul_smul, mul_assoc, Int.units_mul_self, mul_one]
  have h2 := ((he x hx _).1 hz).eq_zero_of_homologousRel_zsmul hn
    (k := ((v * u : ℤˣ) : ℤ) - 1) (by rwa [sub_smul, one_smul, ← hc])
  have h3 : v * u = 1 := Units.ext (by rw [Units.val_one]; omega)
  calc u = (v * v) * u := by rw [Int.units_mul_self, one_mul]
    _ = v := by rw [mul_assoc, h3, mul_one]

/-- **One sign for all points.**  If every point is carried into a connected set by a map which
keeps both orientations, they differ by a sign. -/
theorem exists_eq_signedOrientation [T2Space M] [Nonempty M] (hO : IsOrientation O)
    (hO' : IsOrientation O') (hn : n ≠ 0) {S : Set M} (hS : IsPreconnected S)
    (hmove : ∀ x, ∃ f : C(M, M), f x ∈ S ∧ MapsOrientation f O O ∧ MapsOrientation f O' O') :
    ∃ u : ℤˣ, O = signedOrientation u O' := by
  choose s hs using fun x => IsOrientation.exists_units_eventually hO hO' hn x
  have hex : ∀ x, ∃ z, O z x := fun x => by
    obtain ⟨N, hN, z₀, -, hz₀⟩ := hO.exists_nhds x
    exact ⟨z₀, hz₀ x (mem_of_mem_nhds hN)⟩
  have hloc : IsLocallyConstant s := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [hs x] with y hy
    obtain ⟨z, hz⟩ := hex y
    exact hO'.units_eq hn (((hs y).self_of_nhds z).1 hz) ((hy z).1 hz)
  have hinv : ∀ (f : C(M, M)), MapsOrientation f O O → MapsOrientation f O' O' →
      ∀ x, s (f x) = s x := fun f hf hf' x => by
    obtain ⟨z, hz⟩ := hex x
    exact hO'.units_eq hn (((hs (f x)).self_of_nhds _).1 (hf z x hz))
      ((hf'.signed (s x)) z x (((hs x).self_of_nhds z).1 hz))
  obtain ⟨x₀⟩ := ‹Nonempty M›
  refine ⟨s x₀, funext fun z => funext fun x => propext ?_⟩
  have hx : ∀ y, ∃ w ∈ S, s y = s w := fun y => by
    obtain ⟨f, hfS, hf, hf'⟩ := hmove y
    exact ⟨f y, hfS, (hinv f hf hf' y).symm⟩
  obtain ⟨w₀, hw₀, e₀⟩ := hx x₀
  obtain ⟨w, hw, e⟩ := hx x
  rw [show s x₀ = s x by rw [e₀, e]; exact hloc.apply_eq_of_isPreconnected hS hw₀ hw]
  exact (hs x).self_of_nhds z

end AlgebraicTopology
