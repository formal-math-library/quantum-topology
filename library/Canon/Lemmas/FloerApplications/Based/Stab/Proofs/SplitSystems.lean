/-
Systems of a split stabilisation that give corresponding orbits one sign.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.TriangleSystems
import Canon.Lemmas.FloerApplications.Based.Stab.DomainSigns
import Canon.Lemmas.FloerApplications.Based.Stab.GlueDomain
import Canon.Lemmas.FloerApplications.Signs.RatioSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.Matching
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient

/-!
# Systems along a split stabilisation

Two systems differ by a sign of the classes, and at the classes of discs off the basepoints this
is a sign of their domains.  As such signs pass both ways through a split stabilisation, one pair
of systems that gives corresponding orbits one sign gives a partner to every system on either
side (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Theorem 10.1).

## Main results

* `FarFloer.Based.IsSplitStabilisation.AgreeAlongSplit`: the systems agree along the split.
* `FarFloer.Based.exists_classSign`: the ratio of two systems.
* `FarFloer.Based.IsSplitStabilisation.exists_system_left`,
  `FarFloer.Based.IsSplitStabilisation.exists_system_right`: the partners.

This file contains lemmas and one auxiliary predicate.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter SymmetricProductSpace HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.Based

variable {D : BasedDiagram} {A : AnalyticData D}

/-- **The ratio of two systems** is a sign of the classes. -/
theorem exists_classSign (o o' : Systems A) :
    ∃ χ : ∀ ⦃x y : D.Generator⦄, WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y → ℤˣ,
      IsClassSign D χ ∧ ∀ (x y : D.Generator)
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x : SymmetricProductSpace D.Surface D.d) y),
        HasSignRatio (x := x) (y := y) o o' φ (χ φ) := by
  have : NeZero D.d := ⟨D.d_pos.ne'⟩
  obtain ⟨χ, hr, hmul, hconst⟩ := Signs.exists_ratio_character D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses
    (fun k => contMDiff_circle_angle (D.lower_isSmoothEmbedding k))
    (fun k => contMDiff_circle_angle (D.upper_isSmoothEmbedding k))
    (fun _ h => isTamedPath_of_isPath h) (fun _ h₀ _ h₁ => exists_joiningPath_of_isPath h₀ h₁)
    A.toNearlySymmetricData.isPath_complexStructurePath (fun _ _ _ => rfl) o o'
  exact ⟨χ, ⟨hmul, hconst⟩, fun x y φ => hr φ⟩

/-- **A sign of domains twists a system.** -/
theorem exists_system_of_domainSign {κ : D.Generator → D.Generator → (D.Surface → ℤ) → ℤˣ}
    (hκ : IsDomainSign D κ) (o : Systems A) :
    ∃ o' : Systems A, ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y) (F : D.Surface → ℤ),
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ F →
        HasSignRatio (x := x) (y := y) o o' φ (κ x y F) := by
  set χ : ∀ ⦃x y : D.Generator⦄, WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y → ℤˣ :=
    fun x y φ => κ x y (exists_isDomain φ).choose
  have hχ : ∀ (x y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y) (F : D.Surface → ℤ),
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ F → χ φ = κ x y F := fun x y φ F hF =>
    hκ.add_const 0 (isDomainBetween_of_isDomain hF)
      (isDomainBetween_of_isDomain (exists_isDomain φ).choose_spec) fun p hp =>
      ((exists_isDomain φ).choose_spec.eqOn hF hp).trans (add_zero _).symm
  obtain ⟨o', ho'⟩ := Signs.exists_orientation_of_character D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses o (κ := χ)
    (fun x y z φ φ' => by
      rw [hχ x z _ _ (isDomain_juxtapose x.2 y.2 z.2 (exists_isDomain φ).choose_spec
        (exists_isDomain φ').choose_spec)]
      exact hκ.mul (isDomainBetween_of_isDomain (exists_isDomain φ).choose_spec)
        (isDomainBetween_of_isDomain (exists_isDomain φ').choose_spec))
    (fun x y φ φ' F F' k hF hF' hk => by
      rw [hχ x y φ F hF, hχ x y φ' F' hF']
      exact hκ.add_const k (isDomainBetween_of_isDomain hF) (isDomainBetween_of_isDomain hF') hk)
  exact ⟨o', fun x y φ F hF => hχ x y φ F hF ▸ ho' φ⟩

namespace IsSplitStabilisation

variable {B B' : BasedDiagram} {f : OpenPartialHomeomorph B.Surface B'.Surface}
  {W : Set B'.Surface} {σ τ : Option (Fin B.d) ≃ Fin B'.d} {c : B'.Surface} {K : Set B.Surface}
  (h : IsSplitStabilisation B B' f W σ τ c K)
  {A : AnalyticData B} {A' : AnalyticData (B'.recount (d_eq σ))}
  {J : EndomorphismPath 𝓘(ℝ, Fin B.d → ℂ) (SymmetricProductSpace B.Surface B.d)}
  {J' : EndomorphismPath 𝓘(ℝ, Fin (B.d + 1) → ℂ) (SymmetricProductSpace B'.Surface (B.d + 1))}

/-- The systems give the orbit of a hat class and the glued orbit one sign. -/
def AgreeAlongSplit (h : IsSplitStabilisation B B' f W σ τ c K)
    (J : EndomorphismPath 𝓘(ℝ, Fin B.d → ℂ) (SymmetricProductSpace B.Surface B.d))
    (J' : EndomorphismPath 𝓘(ℝ, Fin (B.d + 1) → ℂ) (SymmetricProductSpace B'.Surface (B.d + 1)))
    (o : Systems A) (o' : Systems A') : Prop :=
  ∀ (x y : B.Generator)
    (φ : WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
      (x : SymmetricProductSpace B.Surface B.d) y)
    (φ' : WhitneyClass (torus (range ∘ (B'.recount (d_eq σ)).lower))
      (torus (range ∘ (B'.recount (d_eq σ)).upper))
      (h.generatorEquiv x : SymmetricProductSpace B'.Surface (B.d + 1)) (h.generatorEquiv y).1)
    (O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace B.Surface B.d)),
    IsHatClass B x y φ →
    O ∈ unparametrizedModuli 𝓘(ℝ, Fin B.d → ℂ) J (torus (range ∘ B.lower))
      (torus (range ∘ B.upper)) (x : SymmetricProductSpace B.Surface B.d) y φ →
    (∀ u ∈ O, ∀ z, ∀ a ∈ points (u z), a ∈ f.source) →
    glueDisk f c '' O ∈ unparametrizedModuli 𝓘(ℝ, Fin (B.d + 1) → ℂ) J'
      (torus (range ∘ (B'.recount (d_eq σ)).lower)) (torus (range ∘ (B'.recount (d_eq σ)).upper))
      (h.generatorEquiv x : SymmetricProductSpace B'.Surface (B.d + 1)) (h.generatorEquiv y).1 φ' →
    o'.diskSign (x := h.generatorEquiv x) (y := h.generatorEquiv y) J' φ' (glueDisk f c '' O) =
      o.diskSign (x := x) (y := y) J φ O

include h

/-- An orbit and the glued orbit have discs with one continued domain. -/
theorem exists_domains {x y : B.Generator}
    {φ : WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
      (x : SymmetricProductSpace B.Surface B.d) y}
    {φ' : WhitneyClass (torus (range ∘ (B'.recount (d_eq σ)).lower))
      (torus (range ∘ (B'.recount (d_eq σ)).upper))
      (h.generatorEquiv x : SymmetricProductSpace B'.Surface (B.d + 1)) (h.generatorEquiv y).1}
    {O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace B.Surface B.d)}
    (hφ : IsHatClass B x y φ)
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin B.d → ℂ) J (torus (range ∘ B.lower))
      (torus (range ∘ B.upper)) (x : SymmetricProductSpace B.Surface B.d) y φ)
    (hs : ∀ u ∈ O, ∀ z, ∀ a ∈ points (u z), a ∈ f.source)
    (hO' : glueDisk f c '' O ∈ unparametrizedModuli 𝓘(ℝ, Fin (B.d + 1) → ℂ) J'
      (torus (range ∘ (B'.recount (d_eq σ)).lower)) (torus (range ∘ (B'.recount (d_eq σ)).upper))
      (h.generatorEquiv x : SymmetricProductSpace B'.Surface (B.d + 1)) (h.generatorEquiv y).1 φ')
    (m : Fin B.k) :
    ∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace B.Surface B.d))
      (hu : IsWhitneyDisk (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
        (x : SymmetricProductSpace B.Surface B.d) y u) (F : B.Surface → ℤ) (G : B'.Surface → ℤ),
      (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
        (x : SymmetricProductSpace B.Surface B.d) y) = φ ∧
      IsHolomorphicDisk 𝓘(ℝ, Fin B.d → ℂ) J u ∧
      IsDomain (range ∘ B.lower) (range ∘ B.upper) φ F ∧
      IsDomain (range ∘ (B'.recount (d_eq σ)).lower) (range ∘ (B'.recount (d_eq σ)).upper) φ' G ∧
      ∀ q ∈ offCurves (range ∘ (B'.recount (d_eq σ)).lower)
        (range ∘ (B'.recount (d_eq σ)).upper), G q = carryDomain f F (B.w m) q := by
  obtain ⟨u, hu, rfl⟩ := id hO
  obtain ⟨-, huW, rfl, hhol⟩ := id hu
  have huO : u ∈ {v | IsTranslate u v} := IsTranslate.refl u
  obtain ⟨v, hv, hvO⟩ := id hO'
  obtain ⟨r, hr⟩ := GLUB.exists_translate_eq (hvO.le (mem_image_of_mem _ huO))
  obtain ⟨-, hgW, hgφ, -⟩ : glueDisk f c u ∈ moduliSpace 𝓘(ℝ, Fin (B.d + 1) → ℂ) J'
      (torus (range ∘ (B'.recount (d_eq σ)).lower)) (torus (range ∘ (B'.recount (d_eq σ)).upper))
      (h.generatorEquiv x : SymmetricProductSpace B'.Surface (B.d + 1)) (h.generatorEquiv y).1
      φ' := hr ▸ translate_mem_moduliSpace hv r
  subst hgφ
  obtain ⟨F, hF⟩ := exists_isDomain (Quot.mk _ ⟨u, huW⟩ : WhitneyClass
    (torus (range ∘ B.lower)) (torus (range ∘ B.upper)) (x : SymmetricProductSpace B.Surface B.d) y)
  obtain ⟨G, hG⟩ := exists_isDomain (Quot.mk _ ⟨_, hgW⟩ : WhitneyClass
    (torus (range ∘ (B'.recount (d_eq σ)).lower)) (torus (range ∘ (B'.recount (d_eq σ)).upper))
    (h.generatorEquiv x : SymmetricProductSpace B'.Surface (B.d + 1)) (h.generatorEquiv y).1)
  exact ⟨u, huW, F, G, rfl, hhol, hF, hG, fun q hq => h.domain_glueDisk (hs u huO) huW hgW hF hG m
    ((hF _ (B.w_notMem m) 0).1 ((hφ.2 m 0).2 rfl)).symm hq⟩

variable {o₀ : Systems A} {o₀' : Systems A'}
  (h₀ : h.AgreeAlongSplit J J' o₀ o₀')

include h₀

/-- **Every system of the stabilisation has a partner on the old diagram.** -/
theorem exists_system_left (o' : Systems A') : ∃ o : Systems A, h.AgreeAlongSplit J J' o o' := by
  obtain ⟨χ', hχ', hr'⟩ := exists_classSign o₀' o'
  obtain ⟨κ', hκ', hκχ⟩ := exists_isDomainSign_of_two_le (B := B'.recount (d_eq σ))
    (Nat.succ_le_succ B.d_pos) hχ'
  set m : Fin B.k := ⟨0, by rw [h.k_eq]; exact one_pos⟩
  obtain ⟨o, ho⟩ := exists_system_of_domainSign (h.isDomainSign_carry hκ' m) o₀
  refine ⟨o, fun x y φ φ' O hφ hO hs hO' => ?_⟩
  obtain ⟨u, hu, F, G, -, -, hF, hG, hFG⟩ := h.exists_domains hφ hO hs hO' m
  rw [Signs.diskSign_eq_mul_of_hasSignRatio (hr' _ _ φ'),
    Signs.diskSign_eq_mul_of_hasSignRatio (ho x y φ F hF), h₀ x y φ φ' O hφ hO hs hO',
    hκχ φ' G hG]
  exact congrArg (fun e : ℤˣ => (e : ℤ) * o₀.diskSign J φ O)
    (hκ'.add_const 0 (h.isDomainBetween_carry (isDomainBetween_of_isDomain hF) m)
      (isDomainBetween_of_isDomain hG) fun q hq => (hFG q hq).trans (add_zero _).symm)

/-- **Every system of the old diagram has a partner on the stabilisation**, when its signs of
classes are signs of domains off the basepoints. -/
theorem exists_system_right (hone : HasDomainSigns B) (hJ : A.IsPath J) (o : Systems A) :
    ∃ o' : Systems A', h.AgreeAlongSplit J J' o o' := by
  obtain ⟨χ, hχ, hr⟩ := exists_classSign o₀ o
  obtain ⟨κ, hκ, hκχ⟩ := hone χ hχ
  set m : Fin B.k := ⟨0, by rw [h.k_eq]; exact one_pos⟩
  set m' : Fin B'.k := ⟨0, by rw [h.k_eq']; exact one_pos⟩
  obtain ⟨o', ho'⟩ := exists_system_of_domainSign (h.isDomainSign_carry_symm hκ m') o₀'
  refine ⟨o', fun x y φ φ' O hφ hO hs hO' => ?_⟩
  obtain ⟨u, hu, F, G, hφu, hhol, hF, hG, hFG⟩ := h.exists_domains hφ hO hs hO' m
  obtain ⟨J₀, ⟨-, -, hVo, -, hVB, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  have havoid : ∀ z i, B.w i ∉ points (u z) := fun z i => by
    obtain ⟨hwl, hwu⟩ := notMem_of_mem_offCurves (B.w_notMem i :
      B.w i ∈ offCurves (range ∘ B.lower) (range ∘ B.upper))
    refine Stab.notMem_points_of_multiplicity_zero hwl hwu
      ⟨A.nearDiagonal, hVo, fun s hp => ?_, fun t ht s hs v => hJ.2.1 t ht s hs v⟩ hu hhol
      (hφu ▸ (hφ.2 i 0).2 rfl) z
    obtain ⟨r, rfl⟩ := mk_surjective s
    obtain ⟨k, hk⟩ := mem_points_mk.1 hp
    exact hVB ⟨r, ⟨k, by rw [hk]; exact A.w_mem i⟩, rfl⟩
  have hb := h.isDomainBetween_carry_symm (isDomainBetween_of_isDomain hG) m'
  rw [Signs.diskSign_eq_mul_of_hasSignRatio (ho' _ _ φ' G hG),
    Signs.diskSign_eq_mul_of_hasSignRatio (hr x y φ), h₀ x y φ φ' O hφ hO hs hO',
    show χ φ = κ x y F from hφu ▸ hκχ u hu F (hφu ▸ hF) havoid]
  refine congrArg (fun e : ℤˣ => (e : ℤ) * o₀.diskSign J φ O) ?_
  simp only [Equiv.symm_apply_apply]
  refine hκ.add_const 0 (isDomainBetween_of_isDomain hF) hb fun p hp => ?_
  rw [add_zero, ← congrFun (h.carry_symm_carry (isDomainBetween_of_isDomain hF) m m') p]
  have hoff := (B'.iUnion_range_recount (d_eq σ)).2.2
  by_cases hps : p ∈ f.source
  · rw [carryDomain_of_mem (f := f.symm) hps, carryDomain_of_mem (f := f.symm) hps]
    refine hFG _ ?_
    rw [hoff]
    exact (h.apply_mem_offCurves_iff hps).2 hp
  · rw [carryDomain_of_notMem (f := f.symm) hps, carryDomain_of_notMem (f := f.symm) hps]
    refine hFG _ ?_
    rw [hoff]
    exact B'.w_notMem m'

end IsSplitStabilisation

end FarFloer.Based

end
