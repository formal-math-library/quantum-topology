/-
The augmentation variety of a knot in two variables by Ng's first form of the framed knot DGA.
-/
import Canon.KnotContact.AugmentationCurve
import Canon.Lemmas.KnotContact.MirrorAugmentation
import Canon.Lemmas.Links3.Proofs.KnotContact.Twist
import Canon.FurtherTheorems.FramedKnotDGA.Witnesses.Augmentation
import Canon.FurtherTheorems.FramedKnotDGA.Witnesses.Invariance

/-!
# The augmentation variety and the framed knot DGA

Ng defines the augmentation variety of a knot in two variables by the framed knot DGA in its first
form, `FurtherTheorems.FramedKnotDGA.framedDifferential`.  `KnotContact.augmentationVariety` takes the
later form of the algebra at `U = V = 1` and the opposite sign of `μ`; it is the same set.

* `KnotContact.augmentationVariety_eq_framed`
-/

namespace KnotContact

open FreeAlgebra NgDGA Braid FurtherTheorems.FramedKnotDGA

/-- The framed knot DGA in its two forms has augmentations for the same parameters. -/
private theorem exists_augmentation_iff {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (hw : IsKnotWord n w) {f : ℤ}
    (hf : BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w)) = .ofAdd f) (lam μ : ℂˣ) :
    (∃ ε : FreeAlgebra ℂ (FramedGenerator (Fin n)) →ₐ[ℂ] ℂ,
      (∀ g : FramedGenerator (Fin n), g.degree ≠ 0 → ε (ι ℂ g) = 0) ∧
        ∀ x, ε (framedDifferential n lam μ w x) = 0) ↔
      HasAugmentation (differential n (lam * μ ^ f) (-μ⁻¹) 1 1 w) := by
  have hd (g : FramedGenerator (Fin n)) :
      framedDifferentialGen n lam μ w g ∈ homog ℂ FramedGenerator.degree (g.degree - 1) := by
    obtain ⟨g, rfl⟩ := (smallGeneratorEquiv _).surjective g
    rw [framedDifferentialGen_smallGeneratorEquiv]
    have h := rename_mem_homog (deg' := FramedGenerator.degree) (f := smallGeneratorEquiv (Fin n))
      (fun g => by cases g <;> rfl) (Checks.FramedKnot.framedKnotGen_mem_homog n lam μ w g)
    cases g <;> exact h
  have hd0 (g : FramedGenerator (Fin n)) (hg : g.degree = 0) :
      framedDifferentialGen n lam μ w g = 0 := by
    cases g <;> first | rfl | cases hg
  have hd' (g : Generator (Fin n)) : differentialGen n (lam * μ ^ f) (-μ⁻¹) 1 1 w g ∈
      homog ℂ Generator.degree (g.degree - 1) := by
    simpa only [differential, signedDer_ι] using differential_lowers (lam * μ ^ f) (-μ⁻¹) 1 1 w g
  have hd0' (g : Generator (Fin n)) (hg : g.degree = 0) :
      differentialGen n (lam * μ ^ f) (-μ⁻¹) 1 1 w g = 0 := by
    cases g <;> first | rfl | cases hg
  obtain ⟨φ, -⟩ := (stableEquiv_differentialGen_of_isKnotWord lam μ hw hf).homologyEquiv
    hd hd0 hd' hd0'
  exact ⟨fun ⟨ε, _, h⟩ => exists_augmentation_of_homologyEquiv hd' hd0' φ.symm h,
    fun ⟨ε, _, h⟩ => exists_augmentation_of_homologyEquiv hd hd0 φ h⟩

/-- The points of the augmentation set with invertible coordinates. -/
private theorem mem_augmentationSet_iff_hasAugmentation {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (hw : IsKnotWord n w) (lam μ U V : ℂˣ) : ![(lam : ℂ), μ, U, V] ∈ augmentationSet n w ↔
      HasAugmentation (differential n lam μ U V w) := by
  refine ⟨?_, fun h => ⟨hw, lam, μ, U, V, rfl, h⟩⟩
  rintro ⟨-, lam', μ', U', V', h, h'⟩
  obtain rfl : lam = lam' := Units.ext (congrFun h 0)
  obtain rfl : μ = μ' := Units.ext (congrFun h 1)
  obtain rfl : U = U' := Units.ext (congrFun h 2)
  obtain rfl : V = V' := Units.ext (congrFun h 3)
  exact h'

/-- **The augmentation variety by the framed knot DGA.**  The variety of the knot that `w` closes to
consists of the pairs `(λ, μ)` of non-zero numbers at which the framed knot DGA in its first form
has an augmentation.  There the generators of the braid group are negative crossings, so the braid
of the knot is `w` with every letter inverted; if `f` is the exponent sum of `w`, then `λ μ ^ f` in
place of `λ` gives the framing `0`. -/
theorem augmentationVariety_eq_framed {n : ℕ} {w : List (Fin (n - 1) × Bool)} (hw : IsKnotWord n w)
    {f : ℤ} (hf : BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w)) = .ofAdd f) :
    augmentationVariety n w = {p | ∃ lam μ : ℂˣ, p = ![(lam : ℂ), (μ : ℂ)] ∧
      ∃ ε : FreeAlgebra ℂ (FramedGenerator (Fin n)) →ₐ[ℂ] ℂ,
        (∀ g : FramedGenerator (Fin n), g.degree ≠ 0 → ε (ι ℂ g) = 0) ∧
          ∀ x, ε (framedDifferential n (lam * μ ^ f) μ (w.map fun a => (a.1, !a.2)) x) = 0} := by
  have hm := BraidGroup.mirror_mk_mk w
  have hw' : IsKnotWord n (w.map fun a => (a.1, !a.2)) := ⟨hw.1, by simpa [← hm] using hw.2⟩
  have hf' : BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk
      (w.map fun a => (a.1, !a.2)))) = .ofAdd (-f) := by
    rw [← hm, exponentSum_mirror, hf, ofAdd_neg]
  have key (lam μ : ℂˣ) := calc
    ![(lam : ℂ), (μ : ℂ)] ∈ augmentationVariety n w ↔
        ![(lam : ℂ), ((-μ : ℂˣ) : ℂ), ((1 : ℂˣ) : ℂ), ((1 : ℂˣ) : ℂ)] ∈ augmentationSet n w := by
      simp [augmentationVariety, hw]
    _ ↔ _ := Published3.Links.KnotContact.mem_augmentationSet_iff_isAugmentablePoint hw _ _ _ _
    _ ↔ _ := (isAugmentablePoint_mirror_iff hw.2 _ _).symm
    _ ↔ _ := by
      rw [hm, ← Published3.Links.KnotContact.mem_augmentationSet_iff_isAugmentablePoint hw',
        mem_augmentationSet_iff_hasAugmentation hw']
    _ ↔ HasAugmentation (differential n (lam * μ ^ f * μ ^ (-f)) (-μ⁻¹) 1 1
        (w.map fun a => (a.1, !a.2))) := by
      rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one, inv_neg]
    _ ↔ _ := (exists_augmentation_iff hw' hf' (lam * μ ^ f) μ).symm
  ext p
  constructor
  · intro hp
    obtain ⟨-, lam, μ, U, V, h, -⟩ := hp.2
    have h0 : p 0 = lam := congrFun h 0
    have h1 : -p 1 = μ := congrFun h 1
    have h' : p = ![(lam : ℂ), ((-μ : ℂˣ) : ℂ)] := by
      ext i
      fin_cases i <;> simp [h0, ← h1]
    exact ⟨lam, -μ, h', (key _ _).1 (h' ▸ hp)⟩
  · rintro ⟨lam, μ, rfl, h⟩
    exact (key _ _).2 h

end KnotContact
