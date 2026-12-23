/-
Tests for the framed HOMFLYPT skein of an oriented 3-manifold.
-/
import Canon.Homfly.FramedSkein
import Canon.Lemmas.Homfly.FramedSkein.Linking
import Canon.Lemmas.Homfly.FramedSkein.LinkingFunctional
import Canon.Lemmas.Homfly.FramedSkein.Kink
import Canon.Lemmas.Homfly.FramedSkein.SmoothingDirection
import Canon.Lemmas.Homfly.FramedSkein.Union
import Canon.Lemmas.Homfly.FramedSkein.Spanning.Plane
import Canon.Lemmas.Homfly.SpaceValue.Functional
import Canon.Lemmas.Skein.FramedSkein.LinkingInvariance
import Canon.Lemmas.Skein.FramedSkein.UnlinkLinking
import Canon.Lemmas.Skein.TrivialUnionLinking
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Skein.OrientedBall
import Canon.Lemmas.Skein.StackIsotopy
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Tests for the framed HOMFLYPT skein

* The classes depend on the isotopy class alone: not on the edges of the bands, and constantly
  along a smooth family of links.
* At the sources' parameters the skein of `ℝ³` is free of rank one on the empty link.
* The classes span and the universal property holds: a function of isotopy classes with the
  three relations extends in exactly one way.
* A skein triple is in particular a crossing change, so triples exist in dimension three only.
* With `(a, z, δ) = (1, 0, c)` the function `c ^ (number of components)` extends, and in `ℝ³`
  with `(a, z, δ) = (i, 2i, 1)` so does `i ^ ν`, where `ν` is the total linking number.  These
  satisfy `z δ = a - a⁻¹`, and they show that the classes of links do not vanish.
* The Hopf link, its changed crossing and its smoothing form a triple; in other orders they do
  not.  A twisted unlink is `a` times the unlink, and the flat circle is `δ` times the empty
  link.
* Running along fixes the directions: a band does not run along itself reversed, and the smoothing
  run backwards is not the third link of the triple.
* A kink on a component gives the value of a circle beside it: at `z δ = a - a⁻¹` that case of the
  circle relation follows from the other two, and for other `δ` it annihilates
  `z δ - (a - a⁻¹)` on every non-empty link.
-/



namespace Homfly

open scoped Manifold ContDiff
open Set
open Skein Skein.HopfTriple

open Manifold.Orientation (euclidean)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {R : Type*} [CommRing R] {a z δ : R}

/-- Universal property: a function of isotopy classes with the three relations is the
restriction of exactly one linear map. -/
theorem FramedSkein.existsUnique_lift {P : Type*} [AddCommGroup P] [Module R P]
    (f : OrientedLinkClass I M → P)
    (h₁ : ∀ (n m : ℕ) (bp bm : Fin n → ℝ × ℝ → M) (bz : Fin m → ℝ × ℝ → M)
      (hp : IsBandFamily I bp) (hm : IsBandFamily I bm) (hz : IsBandFamily I bz),
      IsFramedSkeinTriple o bp bm bz →
      f (OrientedLinkClass.mk bp hp) - f (OrientedLinkClass.mk bm hm) =
        z • f (OrientedLinkClass.mk bz hz))
    (h₂ : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (k : Fin n) (c : ℝ × ℝ → M)
      (hb : IsBandFamily I b) (hc : IsBandFamily I (Function.update b k c)),
      IsFramingTwistAt o b k c →
      f (OrientedLinkClass.mk (Function.update b k c) hc) = a • f (OrientedLinkClass.mk b hb))
    (h₃ : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (φ : EuclideanSpace ℝ (Fin 3) → M)
      (hb : IsBandFamily I b) (hb' : IsBandFamily I (Fin.append b (circleBand φ))),
      IsOrientedBall o φ → Disjoint (φ '' standardBall) (bandSet b) →
      f (OrientedLinkClass.mk (Fin.append b (circleBand φ)) hb') =
        δ • f (OrientedLinkClass.mk b hb)) :
    ∃! g : FramedSkein o a z δ →ₗ[R] P, ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M)
      (hb : IsBandFamily I b), g (FramedSkein.mk o a z δ b hb) = f (OrientedLinkClass.mk b hb) :=
  ⟨FramedSkein.lift f h₁ h₂ h₃, fun _ b hb => FramedSkein.lift_mk f h₁ h₂ h₃ b hb,
    fun g hg => FramedSkein.hom_ext fun n b hb =>
      (hg n b hb).trans (FramedSkein.lift_mk f h₁ h₂ h₃ b hb).symm⟩

/-- The first two links of a skein triple differ by the change of a positive crossing. -/
theorem IsFramedSkeinTriple.isCrossingChange {n m : ℕ} {bp bm : Fin n → ℝ × ℝ → M}
    {bz : Fin m → ℝ × ℝ → M} (h : IsFramedSkeinTriple o bp bm bz) : IsCrossingChange o bp bm := by
  obtain ⟨φ, hφ, hp, hm, -, h₁, h₂, h₃, h₄, -⟩ := h
  exact ⟨φ, hφ, hp, hm, h₁, h₂, h₃, h₄⟩

/-- Skein triples exist in dimension three only. -/
theorem IsFramedSkeinTriple.finrank_eq_three {n m : ℕ} {bp bm : Fin n → ℝ × ℝ → M}
    {bz : Fin m → ℝ × ℝ → M} (h : IsFramedSkeinTriple o bp bm bz) :
    Module.finrank ℝ E = 3 := by
  obtain ⟨φ, hφ, -⟩ := h
  obtain ⟨A, -, -⟩ := hφ.2.1 0
  have h3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Module.finrank ℝ E := A.finrank_eq
  rw [← h3, finrank_euclideanSpace_fin]

/-- The number of components of an isotopy class. -/
def componentCount : OrientedLinkClass I M → ℕ :=
  Quotient.lift (fun L : OrientedFramedLink I M => L.1) fun L L' h => by
    induction h with
    | rel L L' h =>
      obtain ⟨-, σ, -⟩ := h
      simpa using Fintype.card_congr σ
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The class of a link does not see which edge of a band is which. -/
theorem FramedSkein.mk_flip {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hb' : IsBandFamily I fun i p => b i (p.1, -p.2)) :
    FramedSkein.mk o a z δ (fun i p => b i (p.1, -p.2)) hb' = FramedSkein.mk o a z δ b hb :=
  FramedSkein.mk_congr o a z δ (Quotient.sound (Relation.EqvGen.rel _ _
    ⟨fun _ i p => b i (p.1, -p.2), Equiv.refl _, fun _ => -1,
      fun i => Skein.contMDiff_const_family (hb'.1 i), fun _ _ => hb', fun _ => by simp,
      rfl, fun i s t => by simp⟩))

/-- Parts of one smooth family of links have one class. -/
theorem FramedSkein.mk_eq_of_family {n : ℕ} {F : ℝ → Fin n → ℝ × ℝ → M}
    (hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => F p.1 i p.2)
    (h : ∀ u ∈ Set.Icc (0 : ℝ) 1, IsBandFamily I (F u)) :
    FramedSkein.mk o a z δ (F 0) (h 0 (by simp)) = FramedSkein.mk o a z δ (F 1) (h 1 (by simp)) :=
  FramedSkein.mk_congr o a z δ (Quotient.sound (Relation.EqvGen.rel _ _
    ⟨F, Equiv.refl _, fun _ => 1, hF, h, fun _ => abs_one, rfl, fun i s t => by simp⟩))

variable (o) in
/-- With `z = 0` and `a = 1` a link can be sent to `c` to the number of its components. -/
theorem FramedSkein.exists_component_functional (c : R) :
    ∃ Ψ : FramedSkein o 1 0 c →ₗ[R] R, ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M)
      (hb : IsBandFamily I b), Ψ (FramedSkein.mk o 1 0 c b hb) = c ^ n :=
  ⟨FramedSkein.lift (fun L => c ^ componentCount L)
    (fun n m bp bm bz hp hm hz _ => by
      show c ^ n - c ^ n = (0 : R) • c ^ m
      simp)
    (fun n b k u hb hu _ => by
      show c ^ n = (1 : R) • c ^ n
      simp)
    (fun n b φ hb hb' _ _ => by
      show c ^ (n + 1) = c • c ^ n
      rw [smul_eq_mul, pow_succ']),
    fun n b hb => FramedSkein.lift_mk (fun L => c ^ componentCount L) _ _ _ b hb⟩

omit [IsManifold I ∞ M] in
/-- A band does not run along itself run backwards. -/
theorem not_runsAlong_reverse {b : Fin 1 → ℝ × ℝ → M} (hb : IsBandFamily I b) :
    ¬ RunsAlong (∅ : Set M) b fun i p => b i (-p.1, p.2) := fun h =>
  false_of_runsAlong_reverse hb (U := ∅)
    (fun i _ _ => ⟨i, 1, id, one_pos, strictMono_id.strictMonoOn _, fun _ _ => rfl⟩) h
    (i := 0) (s := 0) (notMem_empty _) (notMem_empty _)

/-- At the parameters of the sources, `z δ = a - a⁻¹` with `z` a unit, the relations
`L₊ - L₋ = z L₀` and `L' = a L` alone give `L ⊔ O = δ L` for a circle beside a component of a
non-empty link: every function of isotopy classes with these two relations has it. -/
theorem FramedSkein.circle_beside_of_triple_of_twist [T2Space M] (hE : Module.finrank ℝ E = 3)
    {a z : Rˣ} {δ : R} (hδ : (z : R) * δ = (a : R) - ↑a⁻¹) {P : Type*} [AddCommGroup P]
    [Module R P] (f : OrientedLinkClass I M → P)
    (h₁ : ∀ (n m : ℕ) (bp bm : Fin n → ℝ × ℝ → M) (bz : Fin m → ℝ × ℝ → M)
      (hp : IsBandFamily I bp) (hm : IsBandFamily I bm) (hz : IsBandFamily I bz),
      IsFramedSkeinTriple o bp bm bz →
      f (OrientedLinkClass.mk bp hp) - f (OrientedLinkClass.mk bm hm) =
        (z : R) • f (OrientedLinkClass.mk bz hz))
    (h₂ : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (k : Fin n) (c : ℝ × ℝ → M)
      (hb : IsBandFamily I b) (hc : IsBandFamily I (Function.update b k c)),
      IsFramingTwistAt o b k c →
      f (OrientedLinkClass.mk (Function.update b k c) hc) =
        (a : R) • f (OrientedLinkClass.mk b hb))
    {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hn : 0 < n) :
    ∃ (b₁ : Fin n → ℝ × ℝ → M) (φ : EuclideanSpace ℝ (Fin 3) → M) (hb₁ : IsBandFamily I b₁)
      (hb₂ : IsBandFamily I (Fin.append b₁ (circleBand φ))),
      OrientedLinkClass.mk b₁ hb₁ = OrientedLinkClass.mk b hb ∧ IsOrientedBall o φ ∧
      Disjoint (φ '' standardBall) (bandSet b₁) ∧
      f (OrientedLinkClass.mk (Fin.append b₁ (circleBand φ)) hb₂) =
        δ • f (OrientedLinkClass.mk b₁ hb₁) := by
  obtain ⟨b₁, φ, hb₁, hb₂, hcl, hφ, hd, h⟩ :=
    exists_smul_circle_beside_eq (o := o) hE f h₁ h₂ hb ⟨0, hn⟩
  refine ⟨b₁, φ, hb₁, hb₂, hcl, hφ, hd, ?_⟩
  rw [← one_smul R (f (OrientedLinkClass.mk (Fin.append b₁ _) hb₂)), ← Units.inv_mul z,
    ← smul_smul, h, smul_smul, ← hδ, ← mul_assoc, Units.inv_mul, one_mul, hcl]

/-- The sources' value of the circle is forced: in the skein at any `δ`, every non-empty link
satisfies `z δ L = (a - a⁻¹) L`. -/
theorem FramedSkein.smul_smul_mk_eq_of_pos [T2Space M] (hE : Module.finrank ℝ E = 3) {a : Rˣ}
    {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hn : 0 < n) :
    (z * δ) • FramedSkein.mk o (a : R) z δ b hb =
      ((a : R) - ↑a⁻¹) • FramedSkein.mk o (a : R) z δ b hb := by
  obtain ⟨b₁, φ, hb₁, hb₂, hcl, hφ, hd, h⟩ :=
    FramedSkein.exists_smul_mk_circle_eq (o := o) (z := z) (δ := δ) (a := a) hE hb ⟨0, hn⟩
  rw [← smul_smul, ← hcl, ← FramedSkein.mk_circle hb₁ hb₂ hφ hd, h, hcl]

end General

section Euclidean

/-- In `ℝ³` isotopic framed oriented links have the same total linking integral. -/
theorem totalLinkingIntegral_eq_of_equiv {L L' : OrientedFramedLink 𝓘(ℝ, (EuclideanSpace ℝ (Fin
    3))) (EuclideanSpace ℝ (Fin 3))}
    (h : L.Isotopic L') : totalLinkingIntegral L.2.1 = totalLinkingIntegral L'.2.1 :=
  totalLinkingIntegral_eq_of_isotopic h

/-- In `ℝ³`, with `(a, z, δ) = (i, 2i, 1)`, a link can be sent to `i` to the power of its total
linking number. -/
theorem FramedSkein.exists_linking_functional :
    ∃ Ψ : FramedSkein (euclidean 3) Complex.I (2 * Complex.I) 1 →ₗ[ℂ] ℂ,
      ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → (EuclideanSpace ℝ (Fin 3))) (hb : IsBandFamily 𝓘(ℝ,
          (EuclideanSpace ℝ (Fin 3))) b) (k : ℤ),
        totalLinkingIntegral b = 4 * Real.pi * k →
        Ψ (FramedSkein.mk (euclidean 3) Complex.I (2 * Complex.I) 1 b hb) = Complex.I ^ k :=
  FramedSkein.exists_linking_hom

/-- No class of a link of `ℝ³` vanishes. -/
theorem FramedSkein.mk_ne_zero {n : ℕ} {b : Fin n → ℝ × ℝ → (EuclideanSpace ℝ (Fin 3))}
    (hb : IsBandFamily 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) b) :
    FramedSkein.mk (euclidean 3) Complex.I (2 * Complex.I) 1 b hb ≠ 0 := by
  obtain ⟨Ψ, hΨ⟩ := FramedSkein.exists_linking_functional
  obtain ⟨k, hk⟩ := hb.exists_int_totalLinkingIntegral
  intro h
  have h1 := congrArg Ψ h
  rw [hΨ n b hb k hk, map_zero] at h1
  exact zpow_ne_zero k Complex.I_ne_zero h1

variable {R : Type*} [CommRing R] (a z δ : R)

/-- The crossing relation at the Hopf link. -/
theorem FramedSkein.mk_hopf :
    FramedSkein.mk (euclidean 3) a z δ plusBands isBandFamily_plusBands -
        FramedSkein.mk (euclidean 3) a z δ ![minusBands 1, minusBands 0]
          isBandFamily_minusBands_swap =
      z • FramedSkein.mk (euclidean 3) a z δ zeroBands isBandFamily_zeroBands :=
  FramedSkein.mk_triple _ _ _ isFramedSkeinTriple_hopf

/-- The Hopf links in the other order, and the Hopf link standing for its own smoothing, are no
skein triples. -/
theorem not_isFramedSkeinTriple_hopf :
    ¬ IsFramedSkeinTriple (euclidean 3) ![minusBands 1, minusBands 0] plusBands zeroBands ∧
      ¬ IsFramedSkeinTriple (euclidean 3) plusBands ![minusBands 1, minusBands 0] plusBands := by
  constructor
  · intro h
    have h1 := totalLinkingIntegral_eq_add_of_crossing h.isCrossingChange
    have h2 := totalLinkingIntegral_eq_add_of_crossing isFramedSkeinTriple_hopf.isCrossingChange
    linarith [Real.pi_pos]
  · intro h
    obtain ⟨w, hw⟩ := h.exists_int_totalLinkingIntegral_smoothing
    have h1 : (4 * Real.pi) * ((1 : ℤ) : ℝ) = (4 * Real.pi) * ((4 * w : ℤ) : ℝ) := by
      push_cast
      linarith
    have h2 : (1 : ℤ) = 4 * w := by exact_mod_cast mul_left_cancel₀ (by positivity) h1
    omega

open GaussLinking KauffmanSphere KauffmanSphere.Unlink in
/-- The unlink with one band turned once is `a` times the unlink. -/
theorem FramedSkein.mk_update_flatBands (n : ℕ) (i : Fin n) :
    FramedSkein.mk (euclidean 3) a z δ (Function.update (flatBands n) i (turnedBand i))
        (isBandFamily_update_flatBands n i) =
      a • FramedSkein.mk (euclidean 3) a z δ (flatBands n) (isBandFamily_flatBands n) :=
  FramedSkein.mk_twist _ _ ⟨isBandFamily_flatBands n, isBandFamily_update_flatBands n i,
    ⟨id, strictMono_id, fun s => turnedBand_zero n i s⟩,
    ⟨_, n, _, isBandFamily_flatBands n, rfl⟩,
    ⟨_, n, _, isBandFamily_update_flatBands n i, rfl⟩, rfl, rfl,
    isFramingTwist_update_flatBands n i rfl rfl⟩

/-- The flat circle of the plane is `δ` times the empty link. -/
theorem FramedSkein.mk_flat_circle :
    ∃ hb : IsBandFamily 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) (Fin.append Fin.elim0 (circleBand (id :
        (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))))),
      FramedSkein.mk (euclidean 3) a z δ _ hb =
        δ • FramedSkein.mk (euclidean 3) a z δ Fin.elim0 (IsBandFamily.of_fin_zero _) := by
  have e : circleBand (id : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))) = fun _ p =>
      tiltedBand 0 p := by
    funext i p
    simp [circleBand, tiltedBand, flatRing]
  have he : bandSet (Fin.elim0 : Fin 0 → ℝ × ℝ → (EuclideanSpace ℝ (Fin 3))) = ∅ :=
    eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => i.elim0
  have hb : IsBandFamily 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) (Fin.append Fin.elim0 (circleBand (id :
      (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))))) :=
    (IsBandFamily.of_fin_zero _).append (e ▸ isBandFamily_tiltedBand 0) (by simp [he])
  exact ⟨hb, FramedSkein.mk_circle _ hb isOrientedBall_id (by simp [he])⟩

/-- A flat circle split from a non-empty link, here a second flat circle far away, multiplies
its class by `δ`. -/
theorem FramedSkein.mk_two_flat_circles :
    ∃ (hb : IsBandFamily 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3)))
        (circleBand (id : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)))))
      (hb' : IsBandFamily 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3)))
        (Fin.append (circleBand (id : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))))
          (circleBand fun p => EuclideanSpace.single (0 : Fin 3) (8 : ℝ) + p))),
      FramedSkein.mk (euclidean 3) a z δ _ hb' = δ • FramedSkein.mk (euclidean 3) a z δ _ hb := by
  set φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun p => EuclideanSpace.single (0 : Fin 3) (8 : ℝ) + p
  have hφ : IsOrientedBall (euclidean 3) φ :=
    ⟨contMDiff_const.add contMDiff_id, Manifold.Orientation.euclidean_preserves_add_left _,
      (add_right_injective _).injOn⟩
  have e : ∀ ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      circleBand ψ = fun _ p => ψ (tiltedBand 0 p) := fun ψ => by
    funext i p
    simp [circleBand, tiltedBand, flatRing]
  have hb : IsBandFamily 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) (circleBand id) :=
    e id ▸ isBandFamily_tiltedBand 0
  have hd : Disjoint (φ '' standardBall)
      (bandSet (circleBand (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)))) := by
    rw [e, Set.disjoint_left]
    rintro x ⟨p, hp, rfl⟩ ⟨i, s, t, ht, hx⟩
    have h1 := abs_le.1 (hp 0)
    have h2 := abs_le.1 (tiltedBand_mem_standardBall 0 (s := s) ht 0)
    have h3 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) hx
    simp [φ] at h3
    linarith
  have hb' : IsBandFamily 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3)))
      (Fin.append (circleBand (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)))
        (circleBand φ)) := by
    refine hb.append (e φ ▸ SkeinModule.isBandFamily_comp_tiltedBand hφ 0) (hd.symm.mono_right ?_)
    rintro x ⟨i, s, t, ht, rfl⟩
    rw [e]
    exact Set.mem_image_of_mem φ (tiltedBand_mem_standardBall 0 ht)
  exact ⟨hb, hb', FramedSkein.mk_circle hb hb' hφ hd⟩

/-- At the sources' parameters `a = v⁻¹`, `z` a unit and `z δ = v⁻¹ - v` the skein of `ℝ³` is
free of rank one on the empty link, so every link has one value, the framed HOMFLYPT polynomial. -/
theorem FramedSkein.existsUnique_smul_empty (v : Rˣ) (hz : IsUnit z)
    (hδ : z * δ = (↑v⁻¹ : R) - v) (x : FramedSkein (euclidean 3) (↑v⁻¹ : R) z δ) :
    ∃! c : R, x =
      c • FramedSkein.mk (euclidean 3) (↑v⁻¹ : R) z δ Fin.elim0 (IsBandFamily.of_fin_zero _) := by
  set e := FramedSkein.mk (euclidean 3) (↑v⁻¹ : R) z δ Fin.elim0 (IsBandFamily.of_fin_zero _)
  have h1 : spaceValue v hz hδ e = 1 := spaceValue_empty v hz hδ _ _
  have h : LinearMap.id = (LinearMap.toSpanSingleton R _ e).comp (spaceValue v hz hδ) := by
    refine FramedSkein.hom_ext fun n b hb => ?_
    obtain ⟨c, hc⟩ := FramedSkein.exists_mk_eq_smul_empty (z := z) (δ := δ) v⁻¹.isUnit hb
    rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, LinearMap.id_apply, hc, map_smul,
      h1, smul_eq_mul, mul_one]
  refine ⟨spaceValue v hz hδ x, LinearMap.congr_fun h x, fun c hc => ?_⟩
  rw [hc, map_smul, h1, smul_eq_mul, mul_one]

/-- A real skein triple: the Hopf link, its changed crossing and its smoothing. -/
theorem isFramedSkeinTriple_hopfLink :
    IsFramedSkeinTriple (euclidean 3) plusBands ![minusBands 1, minusBands 0] zeroBands :=
  isFramedSkeinTriple_hopf

/-- The smoothing run backwards is not the third link of this triple, in whatever ball. -/
theorem not_isFramedSkeinTriple_reverse :
    ¬ IsFramedSkeinTriple (euclidean 3) plusBands ![minusBands 1, minusBands 0]
      fun i p => zeroBands i (-p.1, p.2) :=
  not_isFramedSkeinTriple_hopf_reverse

/-- The knot on the torus does not run along itself run backwards. -/
theorem not_runsAlong_zeroBands_reverse :
    ¬ RunsAlong (∅ : Set (EuclideanSpace ℝ (Fin 3))) zeroBands
      fun i p => zeroBands i (-p.1, p.2) :=
  not_runsAlong_reverse isBandFamily_zeroBands

/-- The flat circle of the plane is a band family. -/
theorem isBandFamily_circleBand_id :
    IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (circleBand (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))) :=
  (FramedSkein.mk_flat_circle (R := ℤ) 0 0 0).1.of_append_right

/-- The band of the small unknot lies in the plane of the disc: the framing is that of the
disc. -/
theorem circleBand_id_mem_plane (s t : ℝ) :
    circleBand (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) 0 (s, t) 2 = 0 := by
  simp [circleBand, flatRing]

/-- The small unknot runs once around the origin: its core starts on the first axis, is on the
second axis a quarter of the way round and comes back only after the whole period. -/
theorem circleBand_id_quarter :
    circleBand (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) 0 (0, 0) 0 = 3 / 2 ∧
      circleBand (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) 0 (1 / 4, 0) 1 =
        3 / 2 := by
  have h : 2 * Real.pi * (1 / 4) = Real.pi / 2 := by ring
  simp [circleBand, flatRing, h, -one_div]

/-- The band of the small unknot stays inside its ball. -/
theorem circleBand_mem_ball {M : Type*} (φ : EuclideanSpace ℝ (Fin 3) → M) {s t : ℝ}
    (ht : |t| ≤ 1) : circleBand φ 0 (s, t) ∈ φ '' standardBall := by
  have e : circleBand φ 0 (s, t) = φ (tiltedBand 0 (s, t)) := by
    simp [circleBand, tiltedBand, flatRing]
  exact e ▸ mem_image_of_mem φ (tiltedBand_mem_standardBall 0 ht)

end Euclidean

end Homfly
