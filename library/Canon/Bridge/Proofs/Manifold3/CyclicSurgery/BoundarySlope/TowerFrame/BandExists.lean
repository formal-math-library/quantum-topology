/-
A filling along the slope of the circles whose group is cyclic does not take the capped surface
injectively into both capped pieces.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.TowerFrame.Amalgam
import Canon.Lemmas.Port.Combinatorics.SurfaceWord.Standard
import Mathlib.GroupTheory.PresentedGroup

/-!
# The filling along the circles

Killing the circles in the group of the surface of a split gives the group `C` of the capped
surface, in the groups of the pieces those of the capped pieces.  If `C` goes injectively into
both of these, it goes injectively into their amalgam, to which the group of the filling along the
circles maps, with `C` in the image.  So if that group is cyclic, `C` is cyclic; the group of a
product of at least one commutator is not.

## Main results

* `CyclicSurgery.Split.exists_mem_capped_of_isCyclic`: a piece in which the capped surface is not
  injective.
* `CyclicSurgery.not_isCyclic_quotient_of_comap_eq`: groups of capped surfaces.
-/

open Set Topology
open scoped commutatorElement

noncomputable section

namespace CyclicSurgery

/-- A quotient into which the group presented by a product of at least one commutator goes
injectively is not cyclic. -/
theorem not_isCyclic_quotient_of_comap_eq {D : Type*} [Group D] {g : ℕ} (hg : 1 ≤ g)
    (K : Subgroup D) [K.Normal] (θ : FreeGroup (Fin g × Fin 2) →* D)
    (h : K.comap θ = Subgroup.normalClosure {Port.SurfaceWord.orientableWord g}) :
    ¬ IsCyclic (D ⧸ K) := by
  intro hC
  let θ' : PresentedGroup {Port.SurfaceWord.orientableWord g} →* D ⧸ K :=
    QuotientGroup.map _ K θ h.ge
  have hθ' : Function.Injective θ' := (injective_iff_map_eq_one θ').2 fun c hc => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    refine (QuotientGroup.eq_one_iff x).2 (h ▸ Subgroup.mem_comap.2 ?_)
    exact (QuotientGroup.eq_one_iff _).1 hc
  have hP := isCyclic_of_injective θ' hθ'
  let i₀ : Fin g := ⟨0, hg⟩
  let f : Fin g × Fin 2 → Multiplicative (ℤ × ℤ) := fun p =>
    if p.1 = i₀ then (if p.2 = 0 then .ofAdd (1, 0) else .ofAdd (0, 1)) else 1
  have hf : ∀ r ∈ ({Port.SurfaceWord.orientableWord g} : Set (FreeGroup (Fin g × Fin 2))),
      FreeGroup.lift f r = 1 := by
    rintro r rfl
    simp [Port.SurfaceWord.orientableWord, map_list_prod, List.map_ofFn, Function.comp_def,
      commutatorElement_def]
  let φ := PresentedGroup.toGroup hf
  obtain ⟨z, hz⟩ := IsCyclic.exists_generator
    (α := PresentedGroup {Port.SurfaceWord.orientableWord g})
  have key : ∀ p, ∃ k : ℤ, φ z ^ k = f p := fun p => by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hz (PresentedGroup.of p))
    exact ⟨k, by rw [← map_zpow, hk]; simp [φ]⟩
  obtain ⟨k, hk⟩ := key (i₀, 0)
  obtain ⟨l, hl⟩ := key (i₀, 1)
  have h₁ := congrArg (fun x => (Multiplicative.toAdd x).1) hk
  have h₂ := congrArg (fun x => (Multiplicative.toAdd x).2) hk
  have h₃ := congrArg (fun x => (Multiplicative.toAdd x).2) hl
  simp [f] at h₁ h₂ h₃
  rcases h₂ with h | h <;> simp [h] at h₁ h₃

namespace Split

universe u

variable {M : Type u} [TopologicalSpace M] (S : Split M) [PathConnectedSpace S.surface]
  (x₀ : S.surface) {W : Type*} [TopologicalSpace W] {a b : ℤ} {j : M → W}
  {g : Unit → Metric.closedBall (0 : ℂ) 1 × Circle → W}

/-- The first circle of the surface lies in its circle kernel. -/
theorem loop_zero_mem_circleKernel : S.loop x₀ 0 ∈ S.circleKernel x₀ univ := by
  rw [S.circleKernel_univ]
  exact Subgroup.subset_normalClosure ⟨0, Nat.zero_le _, rfl⟩

/-- **A cyclic filling along the circles.** If the capped surface has a group that is not cyclic
and the filling along a curve homotopic to a circle has a cyclic group, a loop of the surface
that the circles do not kill is killed by them in one of the pieces. -/
theorem exists_mem_capped_of_isCyclic (hM : TopManifold.IsTopologicalManifold 3 M)
    (h₁ : IsPathConnected S.pieceOne) (h₂ : IsPathConnected S.pieceTwo)
    (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
    (τ : C(Circle × Circle, M)) (hτ : IsEmbedding τ) (hab : IsCoprime a b)
    (θ : C(Circle, Circle))
    (hcurve : ContinuousMap.Homotopic (⟨fun u => τ (u ^ a, u ^ b), by fun_prop⟩ : C(Circle, M))
      ((S.circle 0).comp θ))
    (hW : Manifold3.IsDehnFilling M (fun _ : Unit => range τ) (fun _ u => τ (u ^ a, u ^ b)) W)
    (hg : Manifold3.IsDehnFillingGluing j g (fun _ : Unit => range τ)
      (fun _ u => τ (u ^ a, u ^ b)))
    (hcyc : IsCyclic (FundamentalGroup W (j x₀)))
    (hC : ¬ IsCyclic (FundamentalGroup S.surface x₀ ⧸ S.circleKernel x₀ univ)) :
    ∃ d ∉ S.circleKernel x₀ univ,
      S.surfaceHomOne x₀ d ∈
          Subgroup.normalClosure (S.surfaceHomOne x₀ '' (S.circleKernel x₀ univ : Set _)) ∨
        S.surfaceHomTwo x₀ d ∈
          Subgroup.normalClosure (S.surfaceHomTwo x₀ '' (S.circleKernel x₀ univ : Set _)) := by
  by_contra hno
  simp only [not_exists, not_and, not_or] at hno
  set K := S.circleKernel x₀ univ with hK
  set Kp := Subgroup.normalClosure (S.surfaceHomOne x₀ '' (K : Set _))
  set Km := Subgroup.normalClosure (S.surfaceHomTwo x₀ '' (K : Set _))
  let hp := QuotientGroup.map K Kp (S.surfaceHomOne x₀)
    fun d hd => Subgroup.subset_normalClosure ⟨d, hd, rfl⟩
  let hm := QuotientGroup.map K Km (S.surfaceHomTwo x₀)
    fun d hd => Subgroup.subset_normalClosure ⟨d, hd, rfl⟩
  have hinjp : Function.Injective hp := (injective_iff_map_eq_one hp).2 fun c hc => by
    obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective c
    refine (QuotientGroup.eq_one_iff (N := K) d).2 (by_contra fun hd => (hno d hd).1 ?_)
    exact (QuotientGroup.eq_one_iff _).1 hc
  have hinjm : Function.Injective hm := (injective_iff_map_eq_one hm).2 fun c hc => by
    obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective c
    refine (QuotientGroup.eq_one_iff (N := K) d).2 (by_contra fun hd => (hno d hd).2 ?_)
    exact (QuotientGroup.eq_one_iff _).1 hc
  obtain ⟨Y, _, f, g', hf, -, hfg⟩ := exists_amalgam.{u, u} hp hm hinjp hinjm
  obtain ⟨ψ, hψp, hψm⟩ := S.exists_hom_manifold x₀ hM h₁ h₂ hflat
    (f.comp (QuotientGroup.mk' Kp)) (g'.comp (QuotientGroup.mk' Km))
    fun d => hfg (QuotientGroup.mk d)
  have hloop : ψ (S.periodHom x₀ (.ofAdd (1, 0))) = 1 := by
    rw [← S.periodHom_fst x₀ inter_subset_left]
    refine (DFunLike.congr_fun hψp (S.surfaceHomOne x₀ (S.loop x₀ 0))).trans ?_
    show f (QuotientGroup.mk _) = 1
    rw [(QuotientGroup.eq_one_iff (N := Kp) _).2
      (Subgroup.subset_normalClosure ⟨_, S.loop_zero_mem_circleKernel x₀, rfl⟩), map_one]
  have : PathConnectedSpace M := pathConnectedSpace_iff_univ.2
    (S.union_eq_univ ▸ h₁.union h₂ ⟨x₀, x₀.2⟩)
  have hkill : Canon.KillsLoopsThrough ψ (S.circle 0) :=
    S.killsLoopsThrough_slope x₀ hloop (S.circle 0) fun u => by simp [circle]
  obtain ⟨Φ, hΦ⟩ := exists_hom_of_killsLoopsThrough τ hτ hab hW hg (x₀ : M) ψ
    ((hkill.comp θ).of_homotopic hcurve)
  have hmem : ∀ c, f (hp c) ∈ Φ.range := fun c => by
    obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective c
    refine ⟨FundamentalGroup.map ⟨j, hg.1.continuous⟩ (x₀ : M)
      (S.pieceHomOne x₀ (S.surfaceHomOne x₀ d)), ?_⟩
    refine (DFunLike.congr_fun hΦ _).trans ?_
    exact DFunLike.congr_fun hψp (S.surfaceHomOne x₀ d)
  have : IsCyclic Φ.range := isCyclic_of_surjective Φ.rangeRestrict Φ.rangeRestrict_surjective
  exact hC (isCyclic_of_injective ((f.comp hp).codRestrict Φ.range hmem)
    fun c c' h => (hf.comp hinjp) (congrArg Subtype.val h))

end Split

end CyclicSurgery

end
