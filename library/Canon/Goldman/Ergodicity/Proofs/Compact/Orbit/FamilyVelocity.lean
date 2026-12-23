/-
Velocities of smooth families of representations of a surface group and their values on the
generators.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.AdjointSurfaceRep
import Canon.Lemmas.Goldman.LieGroup.Velocity
import Canon.Lemmas.Goldman.Symplectic.HomChart

/-!
# Velocities of families of representations

The velocity of a family of representations of a surface group is a cocycle, so it is determined
by its values on the generators, and these solve the linearised relation.  If they determine the
parameter and there are as many parameters as solutions, every cocycle is exactly one velocity.

## Main results

* `Goldman.CompactErgodicity.rightLogDeriv_eq_of_generators`: a velocity from its values.
* `Goldman.CompactErgodicity.existsUnique_velocity_of_injective`: every cocycle is one velocity.
* `Goldman.CompactErgodicity.rightLogDeriv_lift_freeRelator`: the velocity of the relation.
-/

open Function Module LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff

noncomputable section

namespace Goldman.CompactErgodicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {π : Type*} [Group π] {g : ℕ} (e : π ≃* SurfaceGroup g)
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {τ : P → (π →* G)} {p : P}

/-- Words in a family of tuples that is smooth at a point are smooth there. -/
theorem contMDiffAt_freeLift {ι : Type*} {y : P → ι → G}
    (h : ∀ i, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => y q i) p) (w : FreeGroup ι) :
    ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => FreeGroup.lift (y q) w) p := by
  induction w using FreeGroup.induction_on with
  | C1 => simpa using contMDiffAt_const
  | of i => simpa using h i
  | inv_of i hi => simpa using hi.inv
  | mul a b ha hb =>
    simp only [map_mul]
    exact ha.mul hb

/-- The velocity of a family along a vector is a cocycle of the surface group. -/
theorem rightLogDeriv_symm_mul (hτ : ∀ γ, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => τ q γ) p)
    (v : P) (a b : SurfaceGroup g) :
    rightLogDeriv 𝓘(ℝ, E) (fun q => τ q (e.symm (a * b))) p v =
      rightLogDeriv 𝓘(ℝ, E) (fun q => τ q (e.symm a)) p v + adjointSurfaceRep (τ p) e a
        (rightLogDeriv 𝓘(ℝ, E) (fun q => τ q (e.symm b)) p v) := by
  rw [show (fun q => τ q (e.symm (a * b))) = fun q => τ q (e.symm a * e.symm b) by rw [map_mul]]
  exact DFunLike.congr_fun (rightLogDeriv_map_mul 𝓘(ℝ, E) hτ _ _) v

/-- A velocity that agrees with a cocycle on the generators is that cocycle. -/
theorem rightLogDeriv_eq_of_generators
    (hτ : ∀ γ, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => τ q γ) p) {u : π → E}
    (hu : ∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (τ p a) (u b)) {v : P}
    (h : ∀ s, rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) s) p v =
      u (e.symm (PresentedGroup.of s))) (γ : π) :
    rightLogDeriv 𝓘(ℝ, E) (fun q => τ q γ) p v = u γ := by
  have := congrFun (surfaceCocycle_ext (ρ := adjointSurfaceRep (τ p) e (E := E))
    (u := fun x => rightLogDeriv 𝓘(ℝ, E) (fun q => τ q (e.symm x)) p v)
    (v := fun x => u (e.symm x)) (rightLogDeriv_symm_mul e hτ v)
    (fun a b => by simp [hu, adjointSurfaceRep]) fun i => ⟨h (.inl i), h (.inr i)⟩) (e γ)
  simpa using this

/-- A velocity is determined by its values on the generators. -/
theorem rightLogDeriv_eq_zero_of_generators
    (hτ : ∀ γ, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => τ q γ) p) {v : P}
    (h : ∀ s, rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) s) p v = 0) (γ : π) :
    rightLogDeriv 𝓘(ℝ, E) (fun q => τ q γ) p v = 0 :=
  rightLogDeriv_eq_of_generators e hτ (u := fun _ => 0) (fun _ _ => by simp) h γ

/-- **Every cocycle is exactly one velocity** of a family whose velocities on the generators
determine the parameter, if the parameters are as many as the solutions of the linearised
relation. -/
theorem existsUnique_velocity_of_injective [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]
    (hτ : ∀ γ, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => τ q γ) p)
    (hinj : ∀ v, (∀ s, rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) s) p v = 0) → v = 0)
    (hdim : finrank ℝ P = finrank ℝ (LinearMap.ker (relatorDifferential
      (adjointSurfaceRep (τ p) e (E := E)) (surfaceA g) (surfaceB g))))
    {u : π → E} (hu : ∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (τ p a) (u b)) :
    ∃! v, ∀ γ, rightLogDeriv 𝓘(ℝ, E) (fun q => τ q γ) p v = u γ := by
  let W : P →ₗ[ℝ] (Fin g → E) × (Fin g → E) :=
    (LinearMap.pi fun i => (rightLogDeriv 𝓘(ℝ, E)
        (fun q => genValues e (τ q) (.inl i)) p).toLinearMap).prod
      (LinearMap.pi fun i => (rightLogDeriv 𝓘(ℝ, E)
        (fun q => genValues e (τ q) (.inr i)) p).toLinearMap)
  have hWinj : Injective W := (injective_iff_map_eq_zero _).2 fun v hv => hinj v fun s => by
    rcases s with i | i
    exacts [congrFun (congrArg Prod.fst hv) i, congrFun (congrArg Prod.snd hv) i]
  have hmem : ∀ {u : SurfaceGroup g → E}, (∀ a b, u (a * b) = u a +
        adjointSurfaceRep (τ p) e a (u b)) →
      (fun i => u (surfaceA g i), fun i => u (surfaceB g i)) ∈ LinearMap.ker (relatorDifferential
        (adjointSurfaceRep (τ p) e (E := E)) (surfaceA g) (surfaceB g)) := fun {u} hu => by
    have h := relatorDifferential_apply_cocycle (a := surfaceA g) (b := surfaceB g) hu
    rw [commutatorPrefix_surface, cocycle_one hu] at h
    exact LinearMap.mem_ker.2 h.symm
  have hWmem : ∀ v, W v ∈ LinearMap.ker (relatorDifferential
      (adjointSurfaceRep (τ p) e (E := E)) (surfaceA g) (surfaceB g)) := fun v =>
    hmem (u := fun x => rightLogDeriv 𝓘(ℝ, E) (fun q => τ q (e.symm x)) p v)
      (rightLogDeriv_symm_mul e hτ v)
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1
    (fun a b h => hWinj (congrArg Subtype.val h) : Injective (W.codRestrict _ hWmem))
    ⟨_, hmem (u := fun x => u (e.symm x)) fun a b => by simp [hu, adjointSurfaceRep]⟩
  have hv' : W v = _ := congrArg Subtype.val hv
  refine ⟨v, rightLogDeriv_eq_of_generators e hτ hu fun s => ?_, fun v' hv'' => hWinj ?_⟩
  · rcases s with i | i
    exacts [congrFun (congrArg Prod.fst hv') i, congrFun (congrArg Prod.snd hv') i]
  · rw [hv']
    exact Prod.ext (funext fun i => hv'' _) (funext fun i => hv'' _)

/-- The velocity of the relation along a family of tuples at the values of a representation is
the relator differential of the velocities of the tuples. -/
theorem rightLogDeriv_lift_freeRelator {φ : π →* G} {y : P → Fin g ⊕ Fin g → G}
    (hy : ∀ s, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => y q s) p) (hyp : y p = genValues e φ)
    (v : P) :
    rightLogDeriv 𝓘(ℝ, E) (fun q => FreeGroup.lift (y q) (freeRelator g)) p v =
      relatorDifferential (adjointSurfaceRep φ e (E := E)) (surfaceA g) (surfaceB g)
        (fun i => rightLogDeriv 𝓘(ℝ, E) (fun q => y q (.inl i)) p v,
          fun i => rightLogDeriv 𝓘(ℝ, E) (fun q => y q (.inr i)) p v) := by
  have h := relatorDifferential_apply_cocycle
    (ρ := (chartAdRep 𝓘(ℝ, E)).comp (FreeGroup.lift (genValues e φ)))
    (a := fun i => FreeGroup.of (Sum.inl i)) (b := fun i => FreeGroup.of (Sum.inr i))
    (u := fun w => rightLogDeriv 𝓘(ℝ, E) (fun q => FreeGroup.lift (y q) w) p v) fun a b => by
      rw [← hyp, rightLogDeriv_map_mul 𝓘(ℝ, E) (ρ := fun q => FreeGroup.lift (y q))
        (fun w => contMDiffAt_freeLift hy w) a b]
      simp
  refine h.trans ?_
  simp only [comp_def, FreeGroup.lift_apply_of, relatorDifferential, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hrep : ∀ w, adjointSurfaceRep φ e (E := E) (PresentedGroup.mk {SurfaceGroup.relator g} w) =
      (chartAdRep 𝓘(ℝ, E)).comp (FreeGroup.lift (genValues e φ)) w := fun w => by
    simp [adjointSurfaceRep, chartAdRep, apply_symm_mk]
  have hpre : ∀ j : ℕ, commutatorPrefix (surfaceA g) (surfaceB g) j =
      PresentedGroup.mk {SurfaceGroup.relator g} (commutatorPrefix
        (fun i => FreeGroup.of (Sum.inl i)) (fun i => FreeGroup.of (Sum.inr i)) j) := fun j => by
    rw [map_commutatorPrefix]
    rfl
  simp only [hpre, surfaceA, surfaceB, PresentedGroup.of, ← map_mul, ← map_inv,
    ← map_commutatorElement, hrep]

end Goldman.CompactErgodicity
