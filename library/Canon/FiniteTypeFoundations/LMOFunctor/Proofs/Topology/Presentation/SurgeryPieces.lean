/-
The pieces of a surgery on a link inside a region of space.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DehnFilling
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube
import Canon.Other.Proofs.Manifold.Oriented

/-!
# Pieces of a surgery

A surgery on a link in a region of space leaves, of the outside of the region, a space made of the
exterior of the tubes in the region and of solid tori.  Two spaces made of the same pieces, glued
in the same way, are homeomorphic.

## Main definitions and results

* `FiniteTypeFoundations.tubesExterior`
* `FiniteTypeFoundations.exists_surgeryMaps`
* `FiniteTypeFoundations.exists_homeomorph_of_fibres_eq`
* `FiniteTypeFoundations.exists_homeomorph_of_pieces`
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A region without the open tubes `τ`. -/
abbrev tubesExterior {k : ℕ} (W : Set Space) (τ : Fin k → ℝ × ℂ → Space) : Set Space :=
  W \ ⋃ j, τ j '' {p | ‖p.2‖ < 1}

/-- **The maps of the pieces** of a surgery on a link in `O ⊆ C` to a space which sits in the
result of the surgery as what the outside of `C` leaves. -/
theorem exists_surgeryMaps {X : Type*} [TopologicalSpace X] (N : Canon.ClosedOrientedManifold 3)
    {O W : Set Space} (hopen : O ⊆ W) {a : Canon.SphereThree → N.carrier} {j : C(X, N.carrier)}
    (hj : IsEmbedding j) (hrange : range j = (a '' (Canon.toSphereThree '' W)ᶜ)ᶜ)
    {L : Canon.Link} {τ : Fin L.numComponents → ℝ × ℂ → Space}
    {ψ : Canon.SphereThree → N.carrier} {σ : Fin L.numComponents → ℝ × ℂ → N.carrier}
    {D : N.carrier ≃ₜ N.carrier}
    (hL : L.IsSurgeryGluing N.orientation τ ψ σ) (hτ : ∀ i p, τ i p ∈ O)
    (hfix : ∀ p ∉ Canon.toSphereThree '' W, p ∉ L.sphereImage ∧ D (ψ p) = a p) :
    ∃ (h : C(↥(tubesExterior W τ), X))
      (ν : Fin L.numComponents → C(Circle × Metric.closedBall (0 : ℂ) 1, X)),
      (∀ q, j (h q) = D (ψ (Canon.toSphereThree q))) ∧
      Injective h ∧
      Injective (fun p : Fin L.numComponents × (Circle × Metric.closedBall (0 : ℂ) 1) =>
        ν p.1 p.2) ∧
      (range h ∪ ⋃ i, range (ν i)) = univ ∧
      (∀ q i p, h q = ν i p → ‖(p.2 : ℂ)‖ = 1) ∧
      ∀ (q : ↥(tubesExterior W τ)) i (t θ : ℝ), (q : Space) = τ i (t, Circle.exp θ) →
        h q = ν i (Circle.exp θ,
          ⟨Circle.exp (2 * Real.pi * t), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩) := by
  have hext : ∀ q : ↥(tubesExterior W τ), Canon.toSphereThree (q : Space) ∉ L.sphereImage :=
    fun q hq => by
    obtain ⟨x, hx, e⟩ := hq
    rw [Canon.toSphereThree_injective e] at hx
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hx
    exact q.2.2 (mem_iUnion.2 ⟨i, (t, 0), by simp, (hL.tubes.core i t).trans ht⟩)
  have hne : ∀ {r : ℝ} (_ : 0 < r) (b : Circle), (r : ℂ) * b ≠ 0 := fun hr b =>
    mul_ne_zero (by exact_mod_cast hr.ne') (Circle.coe_ne_zero b)
  have hψmem : ∀ q : ↥(tubesExterior W τ), D (ψ (Canon.toSphereThree q)) ∈ range j := fun q => by
    rw [hrange]
    rintro ⟨p, hp, e⟩
    obtain ⟨hpL, hpD⟩ := hfix p hp
    rw [← hpD] at e
    exact hp ⟨q, q.2.1, hL.exterior_injective (hext q) hpL (D.injective e).symm⟩
  have hσmem : ∀ i (p : Circle × closedBall (0 : ℂ) 1),
      D (Canon.Link.onSolidTorus (σ i) (p.1, p.2)) ∈ range j := fun i ⟨x, z⟩ => by
    rw [hrange]
    rintro ⟨p, hp, e⟩
    obtain ⟨hpL, hpD⟩ := hfix p hp
    rw [← hpD] at e
    have e' := D.injective e
    by_cases hz : (z : ℂ) = 0
    · rw [hz] at e'
      exact hL.core_notMem i _ ⟨p, hpL, e'⟩
    · obtain ⟨r, b, hr, hzb⟩ := Canon.Link.IsSurgeryGluing.exists_polar hz
      rw [hzb, hL.onSolidTorus_eq i x b hr] at e'
      exact hp ⟨_, hopen (hτ i _), (hL.exterior_injective hpL
        (hL.tubes.sphereTube_notMem (hne hr x)) e').symm⟩
  choose h₀ hh₀ using hψmem
  choose ν₀ hν₀ using hσmem
  have hh₀c : Continuous h₀ := hj.isInducing.continuous_iff.2 (by
    rw [show (⇑j ∘ h₀) = fun q : ↥(tubesExterior W τ) => D (ψ (Canon.toSphereThree q)) from funext hh₀]
    exact D.continuous.comp (continuous_iff_continuousAt.2 fun q =>
      (hL.exterior_localDiffeomorph _ (hext q)).contMDiffAt.continuousAt.comp
        (f := fun q : ↥(tubesExterior W τ) => Canon.toSphereThree (q : Space))
        (Canon.continuous_toSphereThree.comp continuous_subtype_val).continuousAt))
  have hν₀c : ∀ i, Continuous (ν₀ i) := fun i => hj.isInducing.continuous_iff.2 (by
    rw [show (⇑j ∘ ν₀ i) = fun p : Circle × closedBall (0 : ℂ) 1 =>
      D (Canon.Link.onSolidTorus (σ i) (p.1, p.2)) from funext (hν₀ i)]
    exact D.continuous.comp ((Canon.Link.continuous_onSolidTorus (hL.solid_periodic i)
      (continuous_iff_continuousAt.2 fun p =>
        (hL.solid_localDiffeomorph i p).contMDiffAt.continuousAt)).comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))))
  refine ⟨⟨h₀, hh₀c⟩, fun i => ⟨ν₀ i, hν₀c i⟩, hh₀, fun q q' e => ?_, fun p p' e => ?_,
    eq_univ_of_forall fun x => ?_, fun q i p e => ?_, fun q i t θ hq => hj.injective ?_⟩
  · have e' := congrArg j e
    simp only [ContinuousMap.coe_mk, hh₀] at e'
    exact Subtype.ext (Canon.toSphereThree_injective
      (hL.exterior_injective (hext q) (hext q') (D.injective e')))
  · obtain ⟨i, x, z⟩ := p
    obtain ⟨i', x', z'⟩ := p'
    have e' := congrArg j e
    simp only [ContinuousMap.coe_mk, hν₀] at e'
    obtain ⟨rfl, rfl, hz⟩ := hL.onSolidTorus_injective (D.injective e')
    rw [Subtype.ext hz]
  · have hx : j x ∈ (a '' (Canon.toSphereThree '' W)ᶜ)ᶜ := hrange ▸ mem_range_self x
    rcases hL.cover (D.symm (j x)) with ⟨p, hp, hpx⟩ | ⟨i, t, hit⟩
    · by_cases hpc : p ∈ Canon.toSphereThree '' W
      · obtain ⟨y, hy, rfl⟩ := hpc
        by_cases hyE : y ∈ tubesExterior W τ
        · refine Or.inl ⟨⟨y, hyE⟩, hj.injective ?_⟩
          simp only [ContinuousMap.coe_mk, hh₀, hpx, Homeomorph.apply_symm_apply]
        · obtain ⟨i, hi⟩ := mem_iUnion.1 (not_not.1 fun hn => hyE ⟨hy, hn⟩)
          obtain ⟨⟨u, w⟩, hw, rfl⟩ := hi
          have hw0 : w ≠ 0 := by
            rintro rfl
            exact hp ⟨_, mem_iUnion.2 ⟨i, u, (hL.tubes.core i u).symm⟩, rfl⟩
          obtain ⟨r, b, hr, rfl⟩ := Canon.Link.IsSurgeryGluing.exists_polar hw0
          have hr1 : r < 1 := by
            simpa [Complex.norm_real, abs_of_pos hr, Circle.norm_coe] using hw
          let s := Complex.arg b / (2 * Real.pi)
          have hg := hL.gluing i s u r hr
          rw [Canon.Link.unitPoint_arg b, hpx,
            ← Canon.Link.onSolidTorus_tubeCover (hL.solid_periodic i)] at hg
          refine Or.inr (mem_iUnion.2 ⟨i, ((Canon.Link.tubeCover (s, 0)).1,
            ⟨(r : ℂ) * Canon.unitPoint u, ?_⟩), hj.injective ?_⟩)
          · rw [mem_closedBall_zero_iff, Canon.unitPoint, norm_mul, Complex.norm_real,
              Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le]
            exact hr1.le
          · simp only [ContinuousMap.coe_mk, hν₀]
            rw [show D (Canon.Link.onSolidTorus (σ i) ((Canon.Link.tubeCover (s, 0)).1,
              (r : ℂ) * Canon.unitPoint u)) = D (D.symm (j x)) from congrArg D hg,
              Homeomorph.apply_symm_apply]
      · exact absurd ⟨p, hpc, by rw [← (hfix p hpc).2, hpx, Homeomorph.apply_symm_apply]⟩ hx
    · refine Or.inr (mem_iUnion.2 ⟨i, ((Canon.Link.tubeCover (t, 0)).1, ⟨0, by simp⟩),
        hj.injective ?_⟩)
      simp only [ContinuousMap.coe_mk, hν₀]
      rw [show Canon.Link.onSolidTorus (σ i) ((Canon.Link.tubeCover (t, 0)).1, 0) =
          D.symm (j x) from
        (Canon.Link.onSolidTorus_tubeCover (hL.solid_periodic i) (t, 0)).trans hit,
        Homeomorph.apply_symm_apply]
  · obtain ⟨x, z⟩ := p
    have e' := congrArg j e
    simp only [ContinuousMap.coe_mk, hh₀, hν₀] at e'
    have e'' := D.injective e'
    have hz : (z : ℂ) ≠ 0 := fun hz => by
      rw [hz] at e''
      exact hL.core_notMem i _ ⟨_, hext q, e''⟩
    obtain ⟨r, b, hr, hzb⟩ := Canon.Link.IsSurgeryGluing.exists_polar hz
    rw [hzb, hL.onSolidTorus_eq i x b hr] at e''
    have hq := Canon.toSphereThree_injective
      (hL.exterior_injective (hext q) (hL.tubes.sphereTube_notMem (hne hr x)) e'')
    have hn : ‖(z : ℂ)‖ = r := by
      rw [hzb, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le]
    show ‖(z : ℂ)‖ = 1
    refine le_antisymm (mem_closedBall_zero_iff.1 z.2) (not_lt.1 fun hlt => q.2.2 ?_)
    refine mem_iUnion.2 ⟨i, (Complex.arg b / (2 * Real.pi), (r : ℂ) * x), ?_, hq.symm⟩
    show ‖(r : ℂ) * x‖ < 1
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le]
    linarith
  · simp only [ContinuousMap.coe_mk, hh₀, hν₀]
    refine congrArg D ?_
    have e := hL.onSolidTorus_eq i (Circle.exp θ) (Circle.exp (2 * Real.pi * t)) one_pos
    simp only [Complex.ofReal_one, one_mul] at e
    rw [e, hq]
    exact congrArg (fun y => ψ (Canon.toSphereThree y))
      (Canon.Link.onSolidTorus_tubeCover (hL.tubes.periodic i) (t, (Circle.exp θ : ℂ))).symm

/-- Continuous surjections of a compact space onto Hausdorff spaces with the same fibres differ by
a homeomorphism. -/
theorem exists_homeomorph_of_fibres_eq {Y A B : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace A] [T2Space A] [TopologicalSpace B] [T2Space B] {p : Y → A} {q : Y → B}
    (hp : Continuous p) (hps : Surjective p) (hq : Continuous q) (hqs : Surjective q)
    (h : ∀ y y', p y = p y' ↔ q y = q y') : ∃ e : A ≃ₜ B, ∀ y, e (p y) = q y := by
  have : CompactSpace A := ⟨by rw [← hps.range_eq]; exact isCompact_range hp⟩
  let e : A → B := fun x => q (surjInv hps x)
  have he : ∀ y, e (p y) = q y := fun y => (h _ _).1 (surjInv_eq hps _)
  have hc : Continuous e := by
    rw [(IsQuotientMap.of_surjective_continuous hps hp).continuous_iff]
    exact hq.congr fun y => (he y).symm
  have hb : Bijective e := ⟨fun x x' hx => by
      obtain ⟨y, rfl⟩ := hps x
      obtain ⟨y', rfl⟩ := hps x'
      rw [he, he] at hx
      exact (h y y').2 hx,
    fun z => let ⟨y, hy⟩ := hqs z; ⟨p y, (he y).trans hy⟩⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e hb) hc, he⟩

/-- A point where the exterior meets a solid torus is the point of the tube there. -/
private theorem exists_of_pieces_eq {k : ℕ} {W : Set Space} {τ : Fin k → ℝ × ℂ → Space}
    (hmem : ∀ j t θ, τ j (t, Circle.exp θ) ∈ tubesExterior W τ) {Z : Type*} [TopologicalSpace Z]
    {h : C(↥(tubesExterior W τ), Z)} {ν : Fin k → C(Circle × closedBall (0 : ℂ) 1, Z)}
    (hi : Injective h) (hm : ∀ q j p, h q = ν j p → ‖(p.2 : ℂ)‖ = 1)
    (hg : ∀ (q : ↥(tubesExterior W τ)) j (t θ : ℝ), (q : Space) = τ j (t, Circle.exp θ) →
      h q = ν j (Circle.exp θ,
        ⟨Circle.exp (2 * Real.pi * t), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩))
    {y : ↥(tubesExterior W τ)} {j : Fin k} {z : Circle × closedBall (0 : ℂ) 1} (e : h y = ν j z) :
    ∃ t θ : ℝ, z.1 = Circle.exp θ ∧ (z.2 : ℂ) = Circle.exp (2 * Real.pi * t) ∧
      (y : Space) = τ j (t, Circle.exp θ) := by
  obtain ⟨x, w⟩ := z
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective x
  let u : Circle := ⟨w, mem_sphere_zero_iff_norm.2 (hm y j _ e)⟩
  obtain ⟨s, hs⟩ := Circle.exp_surjective u
  have hs' : (w : ℂ) = Circle.exp (2 * Real.pi * (s / (2 * Real.pi))) := by
    rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ) * Real.pi ≠ 0), hs]
  refine ⟨s / (2 * Real.pi), θ, rfl, hs', ?_⟩
  have hg' := hg ⟨_, hmem j (s / (2 * Real.pi)) θ⟩ j _ θ rfl
  have hw : w = ⟨Circle.exp (2 * Real.pi * (s / (2 * Real.pi))), by
      rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩ := Subtype.ext hs'
  rw [hw] at e
  exact congrArg Subtype.val (hi (e.trans hg'.symm))

/-- Maps of the pieces of a surgery glue them as the tubes say: of the points of one piece only
equal ones meet, the exterior meets a solid torus only in its boundary, by the exchange. -/
theorem exists_homeomorph_of_pieces {k : ℕ} {W : Set Space} (hW : IsCompact W)
    {τ : Fin k → ℝ × ℂ → Space} (hτ : IsOpen (⋃ j, τ j '' {p | ‖p.2‖ < 1}))
    (hmem : ∀ j t θ, τ j (t, Circle.exp θ) ∈ tubesExterior W τ)
    {A B : Type*} [TopologicalSpace A] [T2Space A] [TopologicalSpace B] [T2Space B]
    {hA : C(↥(tubesExterior W τ), A)} {νA : Fin k → C(Circle × closedBall (0 : ℂ) 1, A)}
    {hB : C(↥(tubesExterior W τ), B)} {νB : Fin k → C(Circle × closedBall (0 : ℂ) 1, B)}
    (hAi : Injective hA)
    (hAν : Injective fun p : Fin k × (Circle × closedBall (0 : ℂ) 1) => νA p.1 p.2)
    (hAc : range hA ∪ (⋃ j, range (νA j)) = univ)
    (hAm : ∀ q j p, hA q = νA j p → ‖(p.2 : ℂ)‖ = 1)
    (hAg : ∀ (q : ↥(tubesExterior W τ)) j (t θ : ℝ), (q : Space) = τ j (t, Circle.exp θ) →
      hA q = νA j (Circle.exp θ,
        ⟨Circle.exp (2 * Real.pi * t), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩))
    (hBi : Injective hB)
    (hBν : Injective fun p : Fin k × (Circle × closedBall (0 : ℂ) 1) => νB p.1 p.2)
    (hBc : range hB ∪ (⋃ j, range (νB j)) = univ)
    (hBm : ∀ q j p, hB q = νB j p → ‖(p.2 : ℂ)‖ = 1)
    (hBg : ∀ (q : ↥(tubesExterior W τ)) j (t θ : ℝ), (q : Space) = τ j (t, Circle.exp θ) →
      hB q = νB j (Circle.exp θ,
        ⟨Circle.exp (2 * Real.pi * t), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩)) :
    ∃ e : A ≃ₜ B, (∀ q, e (hA q) = hB q) ∧ ∀ j p, e (νA j p) = νB j p := by
  have : CompactSpace ↥(tubesExterior W τ) :=
    isCompact_iff_compactSpace.1 (hW.inter_right hτ.isClosed_compl)
  let p := Sum.elim hA fun x : Fin k × (Circle × closedBall (0 : ℂ) 1) => νA x.1 x.2
  let q := Sum.elim hB fun x : Fin k × (Circle × closedBall (0 : ℂ) 1) => νB x.1 x.2
  have hfib : ∀ y y', p y = p y' ↔ q y = q y' := by
    rintro (y | ⟨j, z⟩) (y' | ⟨j', z'⟩) <;> simp only [p, q, Sum.elim_inl, Sum.elim_inr]
    · rw [hAi.eq_iff, hBi.eq_iff]
    · constructor <;> intro e
      · obtain ⟨t, θ, h1, h2, h3⟩ := exists_of_pieces_eq hmem hAi hAm hAg e
        rw [hBg y j' t θ h3]
        exact congrArg (νB j') (Prod.ext h1.symm (Subtype.ext h2.symm))
      · obtain ⟨t, θ, h1, h2, h3⟩ := exists_of_pieces_eq hmem hBi hBm hBg e
        rw [hAg y j' t θ h3]
        exact congrArg (νA j') (Prod.ext h1.symm (Subtype.ext h2.symm))
    · constructor <;> intro e
      · obtain ⟨t, θ, h1, h2, h3⟩ := exists_of_pieces_eq hmem hAi hAm hAg e.symm
        rw [hBg y' j t θ h3]
        exact congrArg (νB j) (Prod.ext h1 (Subtype.ext h2))
      · obtain ⟨t, θ, h1, h2, h3⟩ := exists_of_pieces_eq hmem hBi hBm hBg e.symm
        rw [hAg y' j t θ h3]
        exact congrArg (νA j) (Prod.ext h1 (Subtype.ext h2))
    · exact (hAν.eq_iff (a := (j, z)) (b := (j', z'))).trans
        (hBν.eq_iff (a := (j, z)) (b := (j', z'))).symm
  obtain ⟨e, he⟩ := exists_homeomorph_of_fibres_eq (p := p) (q := q)
    (continuous_sum_dom.2 ⟨hA.continuous,
      continuous_prod_of_discrete_left.2 fun j => (νA j).continuous⟩)
    (fun x => by
      rcases hAc.symm.subset (mem_univ x) with ⟨y, hy⟩ | hx
      · exact ⟨.inl y, hy⟩
      · obtain ⟨j, z, hz⟩ := mem_iUnion.1 hx
        exact ⟨.inr (j, z), hz⟩)
    (continuous_sum_dom.2 ⟨hB.continuous,
      continuous_prod_of_discrete_left.2 fun j => (νB j).continuous⟩)
    (fun x => by
      rcases hBc.symm.subset (mem_univ x) with ⟨y, hy⟩ | hx
      · exact ⟨.inl y, hy⟩
      · obtain ⟨j, z, hz⟩ := mem_iUnion.1 hx
        exact ⟨.inr (j, z), hz⟩) hfib
  exact ⟨e, fun y => he (.inl y), fun j z => he (.inr (j, z))⟩

end FiniteTypeFoundations

end
