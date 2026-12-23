import Canon.Lemmas.Checks.LKIntegrals
import Canon.Lemmas.StandardForms.LawrenceKrammer.Covering

/-!
# The fundamental group of the Lawrence–Krammer cover

Bigelow (p. 2) defines the covering space of the configuration space of pairs as the one whose
fundamental group is the kernel of a homomorphism `φ` onto the free abelian group on `q` and `t`,
and gives the exponents of `φ` by integrals along the two arcs that make up a loop of pairs.
`Braid.LKCover` is defined by two logarithms instead.  Here the homomorphism with the integrals as
its exponents is shown to have the fundamental group of `Braid.LKCover` as its kernel.

## Main results

* `Checks.LawrenceKrammer.windingHom_eq_integrals`: the exponents by the integrals.
* `Checks.LawrenceKrammer.range_proj_eq_ker`: the fundamental group of the cover is the kernel.
-/

open Set unitInterval

namespace Checks.LawrenceKrammer

variable {P : Finset (Metric.ball (0 : ℂ) 1)}

/-- A loop of pairs is the image of a path in the cover that begins at the base point. -/
theorem exists_lift (γ : Path (Braid.PairConfig.base P) (Braid.PairConfig.base P)) :
    ∃ Γ : C(I, Braid.LKCover P), (∀ s, (Braid.LKCover P).proj (Γ s) = γ s) ∧
      Γ 0 = Braid.LKCover.base P := by
  obtain ⟨Γ, hΓ, hΓ0⟩ := (Braid.LKCover.isCoveringMap_proj P).exists_path_lifts
    γ.toContinuousMap (Braid.LKCover.base P) γ.source
  exact ⟨Γ, fun s => congrFun hΓ s, hΓ0⟩

/-- **The exponents of `φ` are the integrals of the source.**  A loop of pairs that consists of two
continuously differentiable arcs `α₁` and `α₂`, which may change places, goes to `q ^ a * t ^ b`
with `a = (2 π i)⁻¹ ∑ⱼ (∫_{α₁} dz / (z - pⱼ) + ∫_{α₂} dz / (z - pⱼ))` and
`b = (π i)⁻¹ ∫_{α₁ - α₂} dz / z`. -/
theorem windingHom_eq_integrals (hP : P.Nonempty) {α₁ α₂ : ℝ → ℂ} (h₁ : ContDiff ℝ 1 α₁)
    (h₂ : ContDiff ℝ 1 α₂) {w : I → Braid.orderedConfig P}
    (hw : ∀ s, ((w s).1.1 : ℂ) = α₁ s ∧ ((w s).1.2 : ℂ) = α₂ s)
    (γ : Path (Braid.PairConfig.base P) (Braid.PairConfig.base P))
    (hγ : ∀ s, γ s = Quotient.mk (Braid.swapSetoid P) (w s)) :
    ∃ a b : ℤ,
      StandardForms.LawrenceKrammer.windingHom P
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = Multiplicative.ofAdd (a, b) ∧
      (a : ℂ) = (2 * Real.pi * Complex.I)⁻¹ * ∑ p ∈ P,
        ((∫ t in (0 : ℝ)..1, deriv α₁ t / (α₁ t - p)) +
          ∫ t in (0 : ℝ)..1, deriv α₂ t / (α₂ t - p)) ∧
      (b : ℂ) = (Real.pi * Complex.I)⁻¹ *
        ∫ t in (0 : ℝ)..1, (deriv α₁ t - deriv α₂ t) / (α₁ t - α₂ t) := by
  obtain ⟨Γ, hΓ, -⟩ := exists_lift γ
  obtain ⟨a, b, ha, hb, hab⟩ := LKIntegrals.exists_deck_eq_integral h₁ h₂ hw Γ
    (fun s => (hΓ s).trans (hγ s)) ((hΓ 1).trans (γ.target.trans (γ.source.symm.trans (hΓ 0).symm)))
  refine ⟨a, b, ?_, ha, hb⟩
  have h := ((StandardForms.LawrenceKrammer.windingHom_spec hP).2 γ Γ hΓ).1
  refine (inv_mul_eq_one.1
    (StandardForms.LawrenceKrammer.eq_one_of_deck_eq (x := Γ 0) ?_)).symm
  rw [map_mul, Homeomorph.mul_apply, ← h, hab, ← Homeomorph.mul_apply, ← map_mul, inv_mul_cancel,
    map_one, Homeomorph.one_apply]

/-- The base point of the cover lies above the base pair. -/
theorem proj_base :
    (⟨Braid.LKCover.proj P, Braid.LKCover.continuous_proj P⟩ :
      C(Braid.LKCover P, Braid.PairConfig P)) (Braid.LKCover.base P) = Braid.PairConfig.base P :=
  rfl

/-- **The fundamental group of the cover is the kernel of `φ`.**  The cover is path connected when
there is a puncture, and the classes of loops of pairs that come from loops of the cover are those
that `φ` kills. -/
theorem range_proj_eq_ker (hP : P.Nonempty) :
    PathConnectedSpace (Braid.LKCover P) ∧
      (FundamentalGroup.mapOfEq _ (@proj_base P)).range =
        (StandardForms.LawrenceKrammer.windingHom P).ker := by
  refine ⟨StandardForms.LawrenceKrammer.pathConnectedSpace_lkCover hP, ?_⟩
  have hspec := (StandardForms.LawrenceKrammer.windingHom_spec hP).2
  ext g
  rw [MonoidHom.mem_ker]
  constructor
  · rintro ⟨Γ, rfl⟩
    obtain ⟨Γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective Γ
    rw [FundamentalGroup.mapOfEq_apply]
    exact (hspec (Γ.map (Braid.LKCover.continuous_proj P)) Γ fun _ => rfl).2.1
      (Γ.target.trans Γ.source.symm)
  · intro hg
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
    obtain ⟨Γ, hΓ, hΓ0⟩ := exists_lift γ
    let Γ' : Path (Braid.LKCover.base P) (Braid.LKCover.base P) :=
      ⟨Γ, hΓ0, ((hspec γ Γ hΓ).2.2 hg).trans hΓ0⟩
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Γ'), ?_⟩
    rw [FundamentalGroup.mapOfEq_apply]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext hΓ))

end Checks.LawrenceKrammer
