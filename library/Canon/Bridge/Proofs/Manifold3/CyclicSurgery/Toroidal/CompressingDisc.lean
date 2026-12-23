/-
The compressing disc of a torus in a closed manifold with cyclic fundamental group.
-/
import Canon.Lemmas.FundamentalGroup.NullhomotopicMap
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.Jordan.TorusCoordinates
import Canon.Lemmas.Schoenflies.Sides
import Canon.Manifold3.TorusDecomposition.Proofs.CompressedTorus
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The compressing disc of a torus in a manifold with cyclic group

A bicollared torus cuts a space into two closed sides.  If the space is a 3-manifold without
boundary with cyclic fundamental group and the torus is injective on fundamental groups into the
second side, then some thick disc of the first side meets the torus in the thickened rim alone,
and in suitable coordinates of the torus the rim is the first coordinate circle.

## Main definitions

* `Manifold3.CyclicSurgery.IsTorusCut`: the two sides of a bicollared torus.

## Main results

* `Manifold3.CyclicSurgery.IsTorusCut.exists_compressingDisc`
-/

noncomputable section

open Set Topology Function Metric
open scoped Manifold

namespace Manifold3.CyclicSurgery

/-- A bicollared torus with the two closed sides that it bounds: they cover the space, meet in
the torus, and the collar has its nonpositive heights in the first and its nonnegative ones in the
second. -/
structure IsTorusCut {W : Type*} [TopologicalSpace W] (e : (Circle × Circle) × ℝ → W)
    (A B : Set W) : Prop where
  isOpenEmbedding : IsOpenEmbedding e
  isClosed_left : IsClosed A
  isClosed_right : IsClosed B
  union_eq : A ∪ B = univ
  inter_eq : A ∩ B = range fun x => e (x, 0)
  mem_left_iff : ∀ p, e p ∈ A ↔ p.2 ≤ 0
  mem_right_iff : ∀ p, e p ∈ B ↔ 0 ≤ p.2

namespace IsTorusCut

variable {W : Type} [TopologicalSpace W] {e : (Circle × Circle) × ℝ → W} {A B : Set W}

/-- The torus as a map into the first side. -/
def leftTorus (hc : IsTorusCut e A B) : C(Circle × Circle, A) where
  toFun x := ⟨e (x, 0), (hc.mem_left_iff (x, 0)).2 le_rfl⟩
  continuous_toFun :=
    (hc.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _

/-- The torus as a map into the second side. -/
def rightTorus (hc : IsTorusCut e A B) : C(Circle × Circle, B) where
  toFun x := ⟨e (x, 0), (hc.mem_right_iff (x, 0)).2 le_rfl⟩
  continuous_toFun :=
    (hc.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _

/-- Other coordinates on the torus give the same sides. -/
theorem comp_homeomorph (hc : IsTorusCut e A B) (h : Circle × Circle ≃ₜ Circle × Circle) :
    IsTorusCut (fun p => e (h p.1, p.2)) A B where
  isOpenEmbedding := hc.isOpenEmbedding.comp (h.isOpenEmbedding.prodMap IsOpenEmbedding.id)
  isClosed_left := hc.isClosed_left
  isClosed_right := hc.isClosed_right
  union_eq := hc.union_eq
  inter_eq := by
    rw [hc.inter_eq]
    exact (h.surjective.range_comp fun x => e (x, (0 : ℝ))).symm
  mem_left_iff p := hc.mem_left_iff (h p.1, p.2)
  mem_right_iff p := hc.mem_right_iff (h p.1, p.2)

/-- A connected set off the torus lies in one side and off the other. -/
theorem subset_left_or_right (hc : IsTorusCut e A B) {K : Set W} (hK : IsPreconnected K)
    (hoff : ∀ x, e (x, 0) ∉ K) : K ⊆ Bᶜ ∨ K ⊆ Aᶜ := by
  refine hK.subset_or_subset hc.isClosed_right.isOpen_compl hc.isClosed_left.isOpen_compl
    (disjoint_left.2 fun x hxB hxA =>
      (eq_univ_iff_forall.1 hc.union_eq x).elim hxA hxB) fun x hx => ?_
  by_cases hB : x ∈ B
  · refine Or.inr fun hA => ?_
    obtain ⟨y, hy⟩ := hc.inter_eq.subset ⟨hA, hB⟩
    exact hoff y (show e (y, 0) ∈ K by rw [show e (y, 0) = x from hy]; exact hx)
  · exact Or.inl hB

/-- The class of the first coordinate circle of the torus is not trivial, so the circle bounds no
disc in a side into which the torus is injective. -/
theorem false_of_nullhomotopic {Y : Type} [TopologicalSpace Y] (f : C(Circle × Circle, Y))
    (hf : ∀ x, Injective (FundamentalGroup.map f x))
    (h : (f.comp ((ContinuousMap.id Circle).prodMk (ContinuousMap.const Circle 1))).Nullhomotopic) :
    False := by
  let i : C(Circle, Circle × Circle) :=
    (ContinuousMap.id Circle).prodMk (ContinuousMap.const Circle 1)
  let g : FundamentalGroup Circle 1 :=
    (Circle.fundamentalGroupEquiv 1).symm (Multiplicative.ofAdd 1)
  have h1 : FundamentalGroup.map f (i 1) (FundamentalGroup.map i 1 g) = 1 :=
    (FundamentalGroup.map_comp_apply f i 1 g).symm.trans
      (FundamentalGroup.map_eq_one_of_nullhomotopic _ h 1 g)
  have h2 : FundamentalGroup.map i 1 g = 1 := hf _ (h1.trans (map_one _).symm)
  have h3 : FundamentalGroup.map (ContinuousMap.fst.comp i) 1 g = 1 :=
    (FundamentalGroup.map_comp_apply ContinuousMap.fst i 1 g).trans
      ((congrArg (FundamentalGroup.map ContinuousMap.fst (i 1)) h2).trans (map_one _))
  rw [show ContinuousMap.fst.comp i = ContinuousMap.id Circle from rfl] at h3
  replace h3 : g = 1 := (FundamentalGroup.map_id_apply 1 g).symm.trans h3
  replace h3 := congrArg (Circle.fundamentalGroupEquiv 1) h3
  rw [show g = (Circle.fundamentalGroupEquiv 1).symm _ from rfl, MulEquiv.apply_symm_apply] at h3
  exact absurd (h3.trans (map_one (Circle.fundamentalGroupEquiv 1))) (by decide)

/-- The group of the torus embeds in no cyclic group. -/
theorem not_injective_torus {G : Type*} [Group G] [IsCyclic G] (z w : Circle)
    (φ : FundamentalGroup (Circle × Circle) (z, w) →* G) : ¬ Injective φ := fun h => by
  have h1 : IsCyclic (Multiplicative ℤ × Multiplicative ℤ) :=
    isCyclic_of_injective (φ.comp (FundamentalGroup.torusEquiv z w).symm.toMonoidHom)
      (h.comp (FundamentalGroup.torusEquiv z w).symm.injective)
  obtain ⟨⟨a, b⟩, hg⟩ := h1.exists_zpow_surjective
  obtain ⟨m, hm⟩ := hg (Multiplicative.ofAdd 1, 1)
  obtain ⟨n, hn⟩ := hg (1, Multiplicative.ofAdd 1)
  have h11 := congrArg (fun p => Multiplicative.toAdd p.1) hm
  have h12 := congrArg (fun p => Multiplicative.toAdd p.2) hm
  have h22 := congrArg (fun p => Multiplicative.toAdd p.2) hn
  simp at h11 h12 h22
  rcases h12 with h0 | h0 <;> simp [h0] at h11 h22

/-- **The compressing disc.** In coordinates `h` of the torus, the first coordinate circle is the
rim of a thick disc which meets the torus in the thickened rim, has the thickened closed disc in
the first side and the rest off it. -/
theorem exists_compressingDisc [T2Space W] [SecondCountableTopology W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] (hc : IsTorusCut e A B)
    (hB : ∀ x, Injective (FundamentalGroup.map hc.rightTorus x)) (x₀ : Circle × Circle)
    [IsCyclic (FundamentalGroup W (e (x₀, 0)))] :
    ∃ (h : Circle × Circle ≃ₜ Circle × Circle) (d : ℂ × ℝ → W), IsOpenEmbedding d ∧
      (∀ p, d p ∈ A ↔ ‖p.1‖ ≤ 1) ∧ (∀ p, d p ∈ range (fun x => e (x, 0)) ↔ ‖p.1‖ = 1) ∧
      ∀ ζ : Circle, e (h (ζ, 1), 0) = d ((ζ : ℂ), 0) := by
  have he := hc.isOpenEmbedding
  let j : C(Circle × Circle, W) :=
    ⟨fun x => e (x, 0), he.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hj : ¬ Injective (FundamentalGroup.map j x₀) :=
    @not_injective_torus _ _ ‹IsCyclic (FundamentalGroup W (e (x₀, 0)))› x₀.1 x₀.2
      (FundamentalGroup.map j x₀)
  obtain ⟨u, d₀, δ, hu, hd₀, hlev, hδ, hδn⟩ :=
    NormalSurfaces.CompressedTorus.exists_thickDisc_parallel he x₀ hj
  obtain ⟨Φ, hΦ⟩ := NormalSurfaces.CompressedTorus.exists_homeomorph_level he hu
  let d : ℂ × ℝ → W := Φ.symm ∘ d₀
  have hd : IsOpenEmbedding d := Φ.symm.isOpenEmbedding.comp hd₀
  have hlev' : ∀ p, d p ∈ range (fun x => e (x, 0)) ↔ ‖p.1‖ = 1 := fun p => by
    rw [← hlev]
    refine ⟨fun ⟨x, hx⟩ => ⟨x, ?_⟩, fun ⟨x, hx⟩ => ⟨x, ?_⟩⟩
    · exact (hΦ x).symm.trans ((congrArg Φ hx).trans (Φ.apply_symm_apply _))
    · show e (x, 0) = Φ.symm (d₀ p)
      simp only at hx
      rw [← hx, ← hΦ x, Φ.symm_apply_apply]
  have hrim : ∀ ζ : Circle, e (δ ζ, 0) = d ((ζ : ℂ), 0) := fun ζ => by
    show _ = Φ.symm (d₀ _)
    rw [← hδ, ← hΦ, Φ.symm_apply_apply]
  have hδi : Injective δ := fun a b hab => by
    have := congrArg Prod.fst (hd.injective ((hrim a).symm.trans ((congrArg (fun x => e (x, 0))
      hab).trans (hrim b))))
    exact Circle.coe_injective this
  obtain ⟨h, hh⟩ := Jordan.exists_homeomorph_torus_meridian δ.continuous hδi hδn
  -- the inside of the disc is in the first side, as the rim bounds nothing in the second
  have hin : d '' ({z : ℂ | ‖z‖ < 1} ×ˢ univ) ⊆ A := by
    have hpre : IsPreconnected (d '' ({z : ℂ | ‖z‖ < 1} ×ˢ (univ : Set ℝ))) := by
      refine (IsPreconnected.prod ?_ isPreconnected_univ).image _ hd.continuous.continuousOn
      rw [show {z : ℂ | ‖z‖ < 1} = ball 0 1 from Set.ext fun z => by simp]
      exact (convex_ball 0 1).isPreconnected
    rcases hc.subset_left_or_right hpre fun x => by
      rintro ⟨p, ⟨hp, -⟩, hpe⟩
      exact (ne_of_lt hp) ((hlev' p).1 ⟨x, hpe.symm⟩) with hA | hB'
    · exact fun x hx => (eq_univ_iff_forall.1 hc.union_eq x).resolve_right (hA hx)
    exfalso
    have hdisc : ∀ z : closedBall (0 : ℂ) 1, d ((z : ℂ), 0) ∈ B := fun z => by
      rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with hlt | heq
      · exact (eq_univ_iff_forall.1 hc.union_eq _).resolve_left
          (hB' ⟨((z : ℂ), 0), ⟨hlt, mem_univ _⟩, rfl⟩)
      · exact ((hc.inter_eq.symm.subset ((hlev' ((z : ℂ), 0)).2 heq))).2
    let hr := hc.comp_homeomorph h
    refine false_of_nullhomotopic hr.rightTorus (fun x a b hab => ?_) ?_
    · refine (FundamentalGroup.map_homeomorph_bijective h x).1 (hB (h x) ?_)
      let h' : C(Circle × Circle, Circle × Circle) := h
      exact ((FundamentalGroup.map_comp_apply hc.rightTorus h' x a).symm.trans hab :).trans
        (FundamentalGroup.map_comp_apply hc.rightTorus h' x b)
    · let F : C(closedBall (0 : ℂ) 1, B) :=
        ⟨fun z => ⟨d ((z : ℂ), 0), hdisc z⟩,
          (hd.continuous.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _⟩
      let incl : C(Circle, closedBall (0 : ℂ) 1) :=
        ⟨fun ζ => ⟨(ζ : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩, by fun_prop⟩
      have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
        Metric.contractibleSpace_closedBall zero_le_one
      have h0 : ((F.comp (ContinuousMap.id _)).comp incl).Nullhomotopic :=
        (((contractible_iff_id_nullhomotopic _).1 this).comp_right F).comp_left incl
      rwa [show (F.comp (ContinuousMap.id _)).comp incl =
          hr.rightTorus.comp ((ContinuousMap.id Circle).prodMk (ContinuousMap.const Circle 1)) from
        ContinuousMap.ext fun ζ => Subtype.ext
          ((hrim ζ).symm.trans (congrArg (fun x => e (x, (0 : ℝ))) (hh ζ).symm))] at h0
  -- the outside is off it, as the torus is in the closure of the second side
  have hout : ∀ p : ℂ × ℝ, 1 < ‖p.1‖ → d p ∉ A := by
    have hpre : IsPreconnected (d '' ({z : ℂ | 1 < ‖z‖} ×ˢ (univ : Set ℝ))) := by
      refine (IsPreconnected.prod ?_ isPreconnected_univ).image _ hd.continuous.continuousOn
      exact Schoenflies.isPreconnected_norm_gt (by rw [Complex.rank_real_complex]; norm_num) zero_le_one
    rcases hc.subset_left_or_right hpre fun x => by
      rintro ⟨p, ⟨hp, -⟩, hpe⟩
      exact (ne_of_gt hp) ((hlev' p).1 ⟨x, hpe.symm⟩) with hA | hB'
    · exfalso
      -- then the image of the disc is an open subset of the first side at a point of the torus
      obtain ⟨ε, hε, hεd⟩ : ∃ ε > (0 : ℝ), e (h (1, 1), ε) ∈ range d := by
        have hcont : ContinuousAt (fun t : ℝ => e (h (1, 1), t)) 0 :=
          (he.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
        have := (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually
          (hd.isOpen_range.mem_nhds ⟨_, ((hrim 1).symm.trans
            (congrArg (fun x => e (x, (0 : ℝ))) (hh 1).symm))⟩)
        obtain ⟨ε, hεd, hε⟩ := (this.and self_mem_nhdsWithin).exists
        exact ⟨ε, hε, hεd⟩
      obtain ⟨p, hp⟩ := hεd
      refine hε.not_ge ((hc.mem_left_iff (h (1, 1), ε)).1 (hp ▸ ?_))
      rcases lt_trichotomy ‖p.1‖ 1 with hlt | heq | hgt
      · exact hin ⟨p, ⟨hlt, mem_univ _⟩, rfl⟩
      · exact (hc.inter_eq.symm.subset ((hlev' p).2 heq)).1
      · exact (eq_univ_iff_forall.1 hc.union_eq _).resolve_right
          (hA ⟨p, ⟨hgt, mem_univ _⟩, rfl⟩)
    · exact fun p hp => hB' ⟨p, ⟨hp, mem_univ _⟩, rfl⟩
  refine ⟨h, d, hd, fun p => ⟨fun hA => not_lt.1 fun hlt => hout p hlt hA, fun hp => ?_⟩, hlev',
    fun ζ => (congrArg (fun x => e (x, (0 : ℝ))) (hh ζ)).trans (hrim ζ)⟩
  rcases hp.lt_or_eq with hlt | heq
  · exact hin ⟨p, ⟨hlt, mem_univ _⟩, rfl⟩
  · exact (hc.inter_eq.symm.subset ((hlev' p).2 heq)).1

end IsTorusCut

end Manifold3.CyclicSurgery
