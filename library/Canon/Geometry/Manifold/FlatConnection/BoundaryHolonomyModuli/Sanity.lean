/-
Tests for moduli of flat connections with prescribed boundary holonomies.
-/
import Canon.Geometry.Manifold.FlatConnection.BoundaryHolonomyModuli
import Canon.Geometry.Manifold.FlatConnection.Moduli
import Canon.Lemmas.Gauge.FlatHolonomy.ModuliHomeomorph
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.PresentedGroup

/-!
# Tests for prescribed boundary holonomies

Membership does not depend on the representative; without loops every class belongs; each of
several loops is constrained; for a free group and one loop the space is the space of prescribed
holonomy around one puncture, which with the class of `1` is the moduli space of the closed
surface.  On a compact connected manifold the space is that of the flat connections with the
prescribed holonomies up to gauge equivalence.
-/

namespace FlatConnection.BoundaryHolonomySanity

universe w

open CharacterVariety

open scoped Manifold ContDiff in
/-- **Flat connections up to gauge equivalence.**  On a compact connected manifold whose boundary
circles the loops `ℓ` run round, the holonomy is a homeomorphism of the moduli space of the flat
connections on principal bundles with holonomies in the classes `C` round these circles with this
space. -/
theorem exists_homeomorph_boundaryGaugeModuli {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {G : Type w} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [CompactSpace G] {n : ℕ} [NeZero n] {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M] {x : M} {ι : Type*}
    {ℓ : ι → FundamentalGroup.Concat M x} (hℓ : RunsRoundBoundary (𝓡∂ n) ℓ)
    (C : ι → ConjClasses G) :
    letI := Goldman.homConjTopology (FundamentalGroup.Concat M x) G
    ∃ e : boundaryGaugeModuli.{w} (𝓡∂ n) I ℓ C ≃ₜ boundaryHolonomyModuli ℓ C,
      ∀ A φ, A.1.HasHolonomy x φ ↔ (e A).1 = HomConj.mk φ :=
  exists_homeomorph_boundaryHolonomyModuli hℓ C

/-- A class belongs exactly when each of its representatives has the prescribed holonomies. -/
theorem mk_mem_iff {π G : Type*} [Group π] [Group G] {ι : Type*} (ℓ : ι → π)
    (C : ι → ConjClasses G) (φ : π →* G) :
    HomConj.mk φ ∈ boundaryHolonomyModuli ℓ C ↔ ∀ j, ConjClasses.mk (φ (ℓ j)) = C j := by
  refine ⟨?_, fun h => ⟨φ, rfl, h⟩⟩
  rintro ⟨ψ, hψ, h⟩ j
  obtain ⟨γ, rfl⟩ := (Quotient.exact hψ : IsHomConj π G ψ φ)
  rw [← h j, ConjClasses.mk_eq_mk_iff_isConj]
  exact (isConj_iff.2 ⟨γ, rfl⟩).symm

/-- Without boundary every class belongs. -/
theorem eq_univ {π G : Type*} [Group π] [Group G] (ℓ : Fin 0 → π) (C : Fin 0 → ConjClasses G) :
    boundaryHolonomyModuli ℓ C = Set.univ :=
  Set.eq_univ_of_forall fun q => by
    obtain ⟨φ, rfl⟩ := Quotient.mk_surjective q
    exact (mk_mem_iff ℓ C φ).2 fun j => j.elim0

/-- Two loops round one circle with distinct prescribed classes leave nothing. -/
theorem eq_empty {π G : Type*} [Group π] [Group G] (l : π) (C : Fin 2 → ConjClasses G)
    (hC : C 0 ≠ C 1) : boundaryHolonomyModuli (fun _ => l) C = ∅ :=
  Set.eq_empty_of_forall_notMem fun q => by
    obtain ⟨φ, rfl⟩ := Quotient.mk_surjective q
    exact fun h => hC (((mk_mem_iff _ C φ).1 h 0).symm.trans ((mk_mem_iff _ C φ).1 h 1))

/-- On the circle with the class of `c` there is exactly the class of `1 ↦ c`. -/
theorem circle_eq_singleton {G : Type*} [Group G] (c : G) :
    boundaryHolonomyModuli (fun _ : Fin 1 => Multiplicative.ofAdd (1 : ℤ))
        (fun _ => ConjClasses.mk c) = {HomConj.mk (zpowersHom G c)} := by
  ext q
  obtain ⟨φ, rfl⟩ := Quotient.mk_surjective q
  refine (mk_mem_iff _ _ φ).trans ⟨fun h => ?_, fun h j => ?_⟩
  · obtain ⟨γ, hγ⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 (h 0))
    refine Quotient.sound (⟨γ, ?_⟩ : IsHomConj _ G φ (zpowersHom G c))
    refine MonoidHom.ext_mint ?_
    simp [zpowersHom_apply, hγ]
  · obtain ⟨γ, hγ⟩ := (Quotient.exact (Set.mem_singleton_iff.1 h) :
      IsHomConj (Multiplicative ℤ) G φ (zpowersHom G c))
    rw [ConjClasses.mk_eq_mk_iff_isConj]
    refine isConj_iff.2 ⟨γ, ?_⟩
    have h1 := DFunLike.congr_fun hγ (Multiplicative.ofAdd 1)
    simpa [zpowersHom_apply] using h1.symm

/-- A nontrivial class is not the holonomy of the trivial connection. -/
theorem one_notMem :
    HomConj.mk (1 : Multiplicative ℤ →* Equiv.Perm (Fin 3)) ∉
      boundaryHolonomyModuli (fun _ : Fin 1 => Multiplicative.ofAdd (1 : ℤ))
        (fun _ => ConjClasses.mk (finRotate 3)) := fun h => by
  have h1 := ConjClasses.mk_eq_mk_iff_isConj.1 ((mk_mem_iff _ _ _).1 h 0)
  rw [MonoidHom.one_apply, isConj_one_right] at h1
  exact absurd h1 (by decide)

/-- On the surface with one puncture the space is that of prescribed holonomy round it. -/
theorem exists_equiv_prescribed (g : ℕ) (G : Type*) [Group G] (c : ConjClasses G) :
    ∃ e : PrescribedHolonomyModuli g G c ≃
        boundaryHolonomyModuli (fun _ : Fin 1 => FreeGroup.mk (surfaceWord g)) (fun _ => c),
      ∀ ρ : wordVariety (FreeGroup.mk (surfaceWord g)) c,
        (e (Quotient.mk _ ρ)).1 = HomConj.mk (FreeGroup.lift ρ.1) := by
  let f : wordVariety (FreeGroup.mk (surfaceWord g)) c →
      boundaryHolonomyModuli (fun _ : Fin 1 => FreeGroup.mk (surfaceWord g)) (fun _ => c) :=
    fun ρ => ⟨HomConj.mk (FreeGroup.lift ρ.1), (mk_mem_iff _ _ _).2 fun _ => ρ.2⟩
  have hf : ∀ ρ ρ', MulAction.orbitRel (ConjAct G) _ ρ ρ' ↔ f ρ = f ρ' := fun ρ ρ' => by
    constructor
    · rintro ⟨k, rfl⟩
      refine Subtype.ext (Quotient.sound
        ⟨(ConjAct.ofConjAct k)⁻¹, FreeGroup.ext_hom _ _ fun x => ?_⟩)
      simp [ConjAct.smul_def, mul_assoc]
    · intro h
      obtain ⟨γ, hγ⟩ := (Quotient.exact (congrArg Subtype.val h) : IsHomConj _ G _ _)
      refine ⟨ConjAct.toConjAct γ⁻¹, Subtype.ext (funext fun x => ?_)⟩
      have hx := DFunLike.congr_fun hγ (FreeGroup.of x)
      simp only [FreeGroup.lift_apply_of, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply] at hx
      show ConjAct.toConjAct γ⁻¹ • ρ'.1 x = ρ.1 x
      rw [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, hx]
      simp [mul_assoc]
  refine ⟨Equiv.ofBijective (Quotient.lift f fun a b h => (hf a b).1 h) ⟨?_, ?_⟩, fun ρ => rfl⟩
  · intro a b
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Quotient.mk_surjective b
    exact fun h => Quotient.sound ((hf a b).2 h)
  · rintro ⟨q, φ, rfl, hφ⟩
    have hl : FreeGroup.lift (fun x => φ (FreeGroup.of x)) = φ :=
      FreeGroup.ext_hom _ _ fun x => by simp
    refine ⟨Quotient.mk _ ⟨fun x => φ (FreeGroup.of x), ?_⟩, Subtype.ext ?_⟩
    · show ConjClasses.mk (FreeGroup.lift _ _) = c
      rw [hl]
      exact hφ 0
    · show HomConj.mk (FreeGroup.lift _) = HomConj.mk φ
      rw [hl]

/-- With the class of `1` round the one puncture the space is the moduli space of the closed
surface: the conjugacy classes of homomorphisms out of its fundamental group. -/
theorem exists_equiv_closedSurface (g : ℕ) (G : Type*) [Group G] :
    ∃ e : HomConj (PresentedGroup {FreeGroup.mk (surfaceWord g)}) G ≃
        boundaryHolonomyModuli (fun _ : Fin 1 => FreeGroup.mk (surfaceWord g))
          (fun _ => ConjClasses.mk (1 : G)),
      ∀ φ, (e (HomConj.mk φ)).1 =
        HomConj.mk (φ.comp (PresentedGroup.mk {FreeGroup.mk (surfaceWord g)})) := by
  have hmem : ∀ φ : PresentedGroup {FreeGroup.mk (surfaceWord g)} →* G,
      HomConj.mk (φ.comp (PresentedGroup.mk {FreeGroup.mk (surfaceWord g)})) ∈
        boundaryHolonomyModuli (fun _ : Fin 1 => FreeGroup.mk (surfaceWord g))
          (fun _ => ConjClasses.mk (1 : G)) := fun φ => by
    refine (mk_mem_iff _ _ _).2 fun _ => ?_
    rw [MonoidHom.comp_apply, PresentedGroup.one_of_mem (Set.mem_singleton _), map_one]
  have hconj : ∀ φ ψ : PresentedGroup {FreeGroup.mk (surfaceWord g)} →* G,
      IsHomConj _ G φ ψ ↔ IsHomConj _ G (φ.comp (PresentedGroup.mk {FreeGroup.mk (surfaceWord g)}))
        (ψ.comp (PresentedGroup.mk {FreeGroup.mk (surfaceWord g)})) := fun φ ψ => by
    constructor
    · rintro ⟨γ, h⟩
      exact ⟨γ, by rw [h, MonoidHom.comp_assoc]⟩
    · rintro ⟨γ, h⟩
      exact ⟨γ, PresentedGroup.ext fun x => DFunLike.congr_fun h (FreeGroup.of x)⟩
  refine ⟨Equiv.ofBijective (Quotient.lift (fun φ => ⟨HomConj.mk _, hmem φ⟩)
    fun φ ψ h => Subtype.ext (Quotient.sound ((hconj φ ψ).1 h))) ⟨?_, ?_⟩, fun φ => rfl⟩
  · intro a b
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Quotient.mk_surjective b
    exact fun h => Quotient.sound ((hconj a b).2 (Quotient.exact (congrArg Subtype.val h)))
  · rintro ⟨q, φ, rfl, hφ⟩
    have h1 : φ (FreeGroup.mk (surfaceWord g)) = 1 :=
      isConj_one_left.1 (ConjClasses.mk_eq_mk_iff_isConj.1 (hφ 0))
    have hl : FreeGroup.lift (fun x => φ (FreeGroup.of x)) = φ :=
      FreeGroup.ext_hom _ _ fun x => by simp
    refine ⟨Quotient.mk _ (PresentedGroup.toGroup (f := fun x => φ (FreeGroup.of x)) ?_),
      Subtype.ext (congrArg HomConj.mk (FreeGroup.ext_hom _ _ fun x => ?_))⟩
    · rintro r rfl
      rw [hl, h1]
    · exact FreeGroup.lift_apply_of

end FlatConnection.BoundaryHolonomySanity
