/-
Markings of the sphere along the surface of a setting whose letters die on the two sides.
-/
import Canon.Gauge.AsymptoticExpansion.Proofs.Semiclassical.Surgery.SphereLevel
import Canon.Other.Proofs.Lemmas.Manifold.BasePointPath
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingGroup
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.StabilisationMarking.Generators
import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Group
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ArcOrbit

/-!
# Sphere markings of settings

Standard generators of the surface of a setting at a positive crossing whose first family is
trivial above and whose second below are a sphere marking: as many generators of a free group as
its rank are free.

## Main definitions and results

* `ConjectureProofs.Semiclassical.IsSphereMarking`: sphere markings.
* `ConjectureProofs.Semiclassical.CrossesPositively`: the crossing of two loops.
* `ConjectureProofs.Semiclassical.exists_isSphereMarking_of_generators`.
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff unitInterval
open Path.Homotopic.Quotient (mk)

namespace ConjectureProofs.Semiclassical

open Canon Canon.CharacterVariety Canon.CharacterVariety.HandlebodyDensity
open Canon.HandlebodyProfile Canon.StandardSurface

/-- A loop that bounds a disc in a set is trivial in its fundamental group. -/
theorem fromPath_eq_one_of_disc {X : Type*} [TopologicalSpace X] {S : Set X} {x : S}
    (ℓ : Path x x) {D : ℂ → X} (hD : ContinuousOn D (closedBall 0 1))
    (hs : ∀ z ∈ closedBall (0 : ℂ) 1, D z ∈ S) {a : ℝ}
    (hℓ : ∀ t : I, (ℓ t : X) = D (Complex.exp (2 * Real.pi * Complex.I * ((t : ℝ) + a : ℝ)))) :
    FundamentalGroup.fromPath (mk ℓ) = 1 := by
  set e : ℝ → ℂ := fun t => Complex.exp (2 * Real.pi * Complex.I * t)
  have he : ∀ t, ‖e t‖ = 1 := norm_exp_turn
  set w : I × I → ℂ := fun q => (1 - (q.1 : ℝ)) • e ((q.2 : ℝ) + a) + (q.1 : ℝ) • e a
  have hw : ∀ q, w q ∈ closedBall (0 : ℂ) 1 := fun q =>
    convex_closedBall (0 : ℂ) 1 (mem_closedBall_zero_iff.2 (he _).le)
      (mem_closedBall_zero_iff.2 (he _).le) (sub_nonneg.2 q.1.2.2) q.1.2.1 (by ring)
  have hper : e (1 + a) = e a := by
    simp only [e]
    push_cast
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  have hx : (x : X) = D (e a) := by simpa using hℓ 0
  suffices ℓ.Homotopic (Path.refl x) from
    congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 this)
  refine ⟨{
    toFun := fun q => ⟨D (w q), hs _ (hw q)⟩
    continuous_toFun := (hD.comp_continuous (by fun_prop) hw).subtype_mk _
    map_zero_left := fun t => Subtype.ext (by simp [w, hℓ t, e])
    map_one_left := fun t => Subtype.ext (by simp [w, hx])
    prop' := fun t y hy => ?_ }⟩
  rcases hy with rfl | rfl
  · refine Subtype.ext ?_
    simp only [ContinuousMap.coe_mk, Path.coe_toContinuousMap, ℓ.source, w, Set.Icc.coe_zero,
      zero_add]
    rw [← add_smul, sub_add_cancel, one_smul, hx]
  · refine Subtype.ext ?_
    simp only [ContinuousMap.coe_mk, Path.coe_toContinuousMap, ℓ.target, w, Set.Icc.coe_one]
    rw [hper, ← add_smul, sub_add_cancel, one_smul, hx]

/-- A loop conjugate to one killed by a map is killed. -/
theorem map_conj_eq_one {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (k : C(X, Y)) {x y : X} (q : Path x y) {l : Path y y}
    (hl : FundamentalGroup.map k y (FundamentalGroup.fromPath (mk l)) = 1) :
    FundamentalGroup.map k x (FundamentalGroup.fromPath (mk ((q.trans l).trans q.symm))) = 1 := by
  have hl' : mk (l.map k.continuous) = Path.Homotopic.Quotient.refl (k y) := hl
  show mk (((q.trans l).trans q.symm).map k.continuous) = Path.Homotopic.Quotient.refl (k x)
  rw [Path.map_trans, Path.map_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans, hl', Path.Homotopic.Quotient.trans_refl, ← Path.map_symm,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm]

section Crossing

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M]
  {o : ManifoldOrientation (𝓡 3) M} {g : ℕ} {U V : Set M}

/-- The loops cross positively at the base point, on the axes of a chart keeping the sides. -/
def CrossesPositively (o : ManifoldOrientation (𝓡 3) M) {y : ↥(U ∩ V)}
    (p q : Path y y) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsOpenEmbedding φ ∧
    IsTopologicallyOrientationPreserving (standardOrientation 3) o φ ∧
    φ ⁻¹' U = {v | v 2 ≤ 0} ∧ φ ⁻¹' V = {v | 0 ≤ v 2} ∧ φ 0 = y ∧
    ∀ᶠ t : I in 𝓝[≠] 0,
      (∃ s > 0, (p t : M) = φ (EuclideanSpace.single 0 s)) ∧
      (∃ s < 0, (p (σ t) : M) = φ (EuclideanSpace.single 0 s)) ∧
      (∃ s > 0, (q t : M) = φ (EuclideanSpace.single 1 s)) ∧
      (∃ s < 0, (q (σ t) : M) = φ (EuclideanSpace.single 1 s))

end Crossing

variable {g : ℕ} (s : LayeredSetting g)

/-- A marking of the sphere split along the setting whose letters `aᵢ` are free below and `bᵢ`
above, the others being trivial there. -/
def IsSphereMarking
    (m : HeegaardMarking orientedSphereThree.orientation g (closure (sphereSide s))
      (sphereSide s)ᶜ) : Prop :=
  ∀ i, m.leftWord (i, 0) = FreeGroup.of i ∧ m.leftWord (i, 1) = 1 ∧
    m.rightWord (i, 0) = 1 ∧ m.rightWord (i, 1) = FreeGroup.of i

/-- Standard generators at a positive crossing whose first family dies above and whose second
below are a sphere marking. -/
theorem exists_isSphereMarking_of_generators
    {x : ↥(closure (sphereSide s) ∩ (sphereSide s)ᶜ)}
    {a b : Fin g → FundamentalGroup ↥(closure (sphereSide s) ∩ (sphereSide s)ᶜ) x}
    (hab : IsStandardSurfaceGenerators a b)
    (hcross : ∀ i : Fin g, (i : ℕ) = 0 → ∃ p q : Path x x,
      FundamentalGroup.fromPath (mk p) = a i ∧ FundamentalGroup.fromPath (mk q) = b i ∧
        InjOn p {t | t ≠ 1} ∧ InjOn q {t | t ≠ 1} ∧ range p ∩ range q = {x} ∧
        CrossesPositively orientedSphereThree.orientation p q)
    (ha : ∀ i, FundamentalGroup.map
      ⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ x (a i) = 1)
    (hb : ∀ i, FundamentalGroup.map
      ⟨Set.inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩ x (b i) = 1) :
    ∃ m : HeegaardMarking orientedSphereThree.orientation g (closure (sphereSide s))
      (sphereSide s)ᶜ,
      IsSphereMarking s m ∧ ∃ q : Path x m.base, ∀ w,
        FreeGroup.lift (Sum.elim m.a m.b) w =
          FundamentalGroup.fundamentalGroupMulEquivOfPath q (FreeGroup.lift (Sum.elim a b) w) := by
  have h : Canon.IsHeegaardSplitting g (closure (sphereSide s)) (sphereSide s)ᶜ :=
    Bridge.isHeegaardSplitting_toOther (isHeegaardSplitting_sphereSide s)
  set L := FreeGroup.lift fun p : Fin g × Fin 2 => ![a p.1, b p.1] p.2
  set iU := FundamentalGroup.map (⟨Set.inclusion inter_subset_left,
    continuous_inclusion inter_subset_left⟩ :
      C(↥(closure (sphereSide s) ∩ (sphereSide s)ᶜ), ↥(closure (sphereSide s)))) x
  set iV := FundamentalGroup.map (⟨Set.inclusion inter_subset_right,
    continuous_inclusion inter_subset_right⟩ :
      C(↥(closure (sphereSide s) ∩ (sphereSide s)ᶜ), ↥((sphereSide s)ᶜ))) x
  have hsU : Surjective (FreeGroup.lift fun i => iU (a i)) := fun z => by
    obtain ⟨u, rfl⟩ := h.map_inclusion_surjective x z
    obtain ⟨w, rfl⟩ := hab.surjective u
    refine ⟨FreeGroup.lift (fun p : Fin g × Fin 2 => ![FreeGroup.of p.1, 1] p.2) w, ?_⟩
    exact DFunLike.congr_fun (FreeGroup.ext_hom
      ((FreeGroup.lift fun i => iU (a i)).comp
        (FreeGroup.lift fun p : Fin g × Fin 2 => ![FreeGroup.of p.1, 1] p.2))
      (iU.comp L) fun ⟨i, j⟩ => by fin_cases j <;> simp [L, iU, hb]) w
  have hiV : Surjective iV := fun z => by
    obtain ⟨w, hw⟩ := h.symm.map_inclusion_surjective ⟨(x : SphereThree), x.2.2, x.2.1⟩ z
    induction w using Path.Homotopic.Quotient.ind with | mk γ =>
    refine ⟨FundamentalGroup.fromPath (mk (γ.map
      (continuous_inclusion (inter_comm (sphereSide s)ᶜ (closure (sphereSide s))).le))), ?_⟩
    rw [← hw]
    rfl
  have hsV : Surjective (FreeGroup.lift fun i => iV (b i)) := fun z => by
    obtain ⟨u, rfl⟩ := hiV z
    obtain ⟨w, rfl⟩ := hab.surjective u
    refine ⟨FreeGroup.lift (fun p : Fin g × Fin 2 => ![1, FreeGroup.of p.1] p.2) w, ?_⟩
    exact DFunLike.congr_fun (FreeGroup.ext_hom
      ((FreeGroup.lift fun i => iV (b i)).comp
        (FreeGroup.lift fun p : Fin g × Fin 2 => ![1, FreeGroup.of p.1] p.2))
      (iV.comp L) fun ⟨i, j⟩ => by fin_cases j <;> simp [L, iV, ha]) w
  obtain ⟨eU⟩ := h.isHandlebody_left.nonempty_mulEquiv_freeGroup
    (Set.inclusion inter_subset_left x)
  obtain ⟨eV⟩ := h.isHandlebody_right.nonempty_mulEquiv_freeGroup
    (Set.inclusion inter_subset_right x)
  have bU := CassonHeegaard.bijective_lift_of_surjective eU.symm hsU
  have bV := CassonHeegaard.bijective_lift_of_surjective eV.symm hsV
  refine ⟨⟨h, x, a, b, hab, fun i hi => ?_, MulEquiv.ofBijective _ bU, MulEquiv.ofBijective _ bV⟩,
    fun i => ⟨?_, ?_, ?_, ?_⟩, Path.refl x, fun w => (equivOfPath_refl _).symm⟩
  · obtain ⟨p, q, hp, hq, hpi, hqi, hpq, φ, hφ, ho, hU, hV, h0, hax⟩ := hcross i hi
    exact ⟨φ, p, q, hφ, ho, hU, hV, h0, hp, hq, hpi, hqi, hpq, hax⟩
  · refine (MulEquiv.symm_apply_eq _).2 ?_
    exact (FreeGroup.lift_apply_of (f := fun i => iU (a i))).symm
  · refine (MulEquiv.symm_apply_eq _).2 ?_
    exact (hb i).trans (map_one _).symm
  · refine (MulEquiv.symm_apply_eq _).2 ?_
    exact (ha i).trans (map_one _).symm
  · refine (MulEquiv.symm_apply_eq _).2 ?_
    exact (FreeGroup.lift_apply_of (f := fun i => iV (b i))).symm

/-- A loop following a simple closed curve is simple, in both directions. -/
theorem injOn_map_loop {X : Type*} [TopologicalSpace X] {g : ℕ} (e : Surface g ≃ₜ X)
    {y : Surface g} {p : Path y y} {δ : SimpleClosedCurve (𝓡 2) (Surface g)}
    (hp : ∀ t : I, p t = δ t) :
    InjOn (p.map e.continuous) {t | t ≠ 1} ∧ InjOn (p.map e.continuous).symm {t | t ≠ 1} := by
  have hunit : ∀ {t u : I}, t ≠ 1 → u ≠ 1 → ∀ m : ℤ, (u : ℝ) = t + m → t = u :=
    fun {t u} ht hu m hm => by
    have ht' : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun e => ht (Subtype.ext e)
    have hu' : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 fun e => hu (Subtype.ext e)
    have h1 : m < 1 := by
      exact_mod_cast show (m : ℝ) < ((1 : ℤ) : ℝ) by push_cast; linarith [t.2.1]
    have h2 : -1 < m := by
      exact_mod_cast show ((-1 : ℤ) : ℝ) < m by push_cast; linarith [u.2.1]
    obtain rfl : m = 0 := by omega
    exact Subtype.ext (by simp [hm])
  refine ⟨fun t ht u hu he => ?_, fun t ht u hu he => ?_⟩
  · obtain ⟨m, hm⟩ := δ.injective_mod t u (by rw [← hp, ← hp]; exact e.injective he)
    exact hunit ht hu m hm
  · obtain ⟨m, hm⟩ := δ.injective_mod (σ t : I) (σ u : I)
      (by rw [← hp, ← hp]; exact e.injective he)
    rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq] at hm
    exact (hunit hu ht m (by linarith)).symm

end ConjectureProofs.Semiclassical

end
