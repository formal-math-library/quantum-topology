/-
The value of a function of curves that are all cut out transversally.
-/
import Canon.Lemmas.BareCurves.Value.Basic
import Canon.Lemmas.BareCurves.Value.Weight

/-!
# The value for a regular almost complex structure

If all holomorphic curves of the given classes are clean and cut out transversally, no perturbation
is needed for the value of a function of these curves.

## Main results

* `BareCurves.IsClean.of_isIsomorphic`: being clean does not depend on the parametrisation.
* `BareCurves.IsValue.eq_sum`: the value is the sum over the curves, each with its sign.
-/

open AlgebraicTopology Manifold Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X]

/-- A bare map that is isomorphic to a clean one is clean. -/
theorem IsClean.of_isIsomorphic {L : Set X} {u v : BareMap L} (h : IsClean E u)
    (huv : v.IsIsomorphic u) : IsClean E v := by
  obtain ⟨e, -, he⟩ := huv
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [IsClean, ← he]
  refine ⟨h1.comp e.contMDiff, h2.comp e.injective, fun p => ?_, fun p hp =>
    h4 _ ((BorderedRiemannSurface.apply_mem_interior_iff e p).2 hp)⟩
  have h5 : Function.LeftInverse (surfaceDeriv e.symm (e p)) (surfaceDeriv e p) :=
    DFunLike.congr_fun (surfaceDeriv_symm_comp e p)
  show Function.Injective (curveDeriv (E := E) (u.toFun ∘ e) p)
  rw [curveDeriv_comp]
  exact (h3 (e p)).comp h5.injective

variable [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

/-- The tame almost complex structure `J` as a perturbation of itself. -/
def constFamily (L : Set X) (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) :
    StaticFamily σ J L where
  number := 1
  number_pos := one_pos
  branch _ _ _ _ := J
  comp_self _ _ _ _ := hJ.comp_self
  contMDiff _ _ _ := hJ.contMDiff.comp contMDiff_snd
  exists_support := ⟨∅, isClosed_empty, empty_disjoint _, fun _ _ _ _ _ _ => rfl⟩
  continuity _ _ _ _ _ _ _ _ ε _ := .of_forall fun _ =>
    ⟨1, fun _ _ _ x _ => isWithin_self hσ ε x (J x)⟩

/-- The weight of a holomorphic curve, if nothing is perturbed, is its sign. -/
theorem hasWeight_constFamily (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J)
    {u : BareMap (range i)} (hu : u.IsHolomorphic fun _ => J) {ε : ℤˣ}
    (hε : HasSignFor J i closes u.toFun ε) :
    HasWeight closes (constFamily (range i) hJ hσ) () u (ε : ℤ) := by
  refine ⟨fun _ _ => J, fun _ => ε, isFrozenNear_iff.2 ⟨fun _ _ => hJ, univ, mem_univ _,
    fun _ _ _ => Filter.univ_mem, fun _ _ => ⟨1, fun _ _ _ _ _ => rfl⟩⟩, ⟨⟨0, one_pos⟩, hu⟩,
    fun _ _ => hε, ?_⟩
  show ((ε : ℤ) : ℚ) =
    (∑ᶠ (_ : Fin 1) (_ : u.IsHolomorphic fun _ => J), (ε : ℤ) : ℤ) / (1 : ℕ)
  simp [hu, finsum_unique]

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ}

/-- If all holomorphic curves are clean and cut out transversally, then the value is **the sum over
these curves**, each with its sign. -/
theorem IsValue.eq_sum (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) {m : ℕ}
    {u : Fin m → BareMap (range i)}
    (hu : IsListFor {v : BareMap (range i) | v.IsHolomorphic (fun _ => J) ∧
      n ≤ eulerCharacteristic v.carrier ∧ ∃ A ∈ 𝒜, HasClass (range i) v.toFun A} u)
    (hu' : ∀ k, IsClean E (u k)) {ε : Fin m → ℤˣ}
    (hε : ∀ k, HasSignFor J i closes (u k).toFun (ε k)) {f : BareMap (range i) → V} {x : V}
    (hx : IsValue closes 𝒜 n σ J f x) : x = ∑ k, ((ε k : ℤ) : ℚ) • f (u k) := by
  obtain ⟨δ, -, hx⟩ := hx.exists
  let Λ := constFamily (range i) hJ hσ
  have h1 (δ : ℝ) : Λ.IsSmall δ := fun _ _ _ _ x => isWithin_self hσ δ x (J x)
  have h2 (k) : HasWeight closes Λ () (u k) (ε k) :=
    hasWeight_constFamily hJ hσ (hu.1 k).1 (hε k)
  have h3 : Λ.solutions 𝒜 n () = {v : BareMap (range i) | v.IsHolomorphic (fun _ => J) ∧
      n ≤ eulerCharacteristic v.carrier ∧ ∃ A ∈ 𝒜, HasClass (range i) v.toFun A} :=
    ext fun v => and_congr_left fun _ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨0, one_pos⟩, h⟩⟩
  refine ((hx Λ (h1 δ) fun v hv => ?_).2 m u _ (h3 ▸ hu) h2).symm
  obtain ⟨k, hk, -⟩ := hu.2 v (h3 ▸ hv)
  exact ⟨(hu' k).of_isIsomorphic hk, _, (h2 k).of_isIsomorphic hσ
    (isNearlyHolomorphic_of_isWithin hσ le_rfl (by norm_num) (fun p v w => by simp; positivity)
      (h3 ▸ hv).1 (fun _ => hJ.comp_self _) fun p => h1 0 () v ⟨0, one_pos⟩ p _) hk⟩

end BareCurves
