/-
Trading knot exteriors for solid tori in the 3-sphere.
-/
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Surface.CurveSystem
import Canon.Lemmas.Topology.CircleDegree
import Canon.FurtherTheorems.GraphKnot.Proofs.TubeExtension

/-!
# Trading knot exteriors for solid tori

Let `C` be a connected domain of the 3-sphere bounded by tori, and suppose that none of the tori
can be compressed outside `C`.  By Alexander's theorem the inner side of each torus is a solid
torus, so that what lies outside `C` are knot exteriors.  One after the other they are traded for
solid tori: the domain embeds again, and the rest of the sphere is then filled by solid tori.

## Main definitions

* `FurtherTheorems.GraphKnot.IsOuterIncompressible e`: no essential curve of the torus bounds a disc
  on the upper side of the bicollar `e`.

## Main results

* `FurtherTheorems.GraphKnot.exists_refilling`
-/

noncomputable section

open Set Topology Metric Function
open Canon
open Manifold3.CompressibleTorus

namespace FurtherTheorems.GraphKnot

/-- The torus of the bicollar `e` cannot be compressed on its upper side: a curve on the torus that
is null-homotopic in the closed upper side is null-homotopic on the torus. -/
def IsOuterIncompressible (e : Torus × ℝ → SphereThree) : Prop :=
  ∀ V : Set SphereThree, IsClosed V → frontier V ⊆ range (fun x => e (x, 0)) →
    (∀ p, e p ∈ V ↔ 0 ≤ p.2) → ∀ (γ : C(Circle, Torus)) (c : C(Circle, V)),
      (∀ z, (c z : SphereThree) = e (γ z, 0)) → c.Nullhomotopic → γ.Nullhomotopic

/-- Two maps of a solid torus into the 3-sphere are homotopic. -/
theorem homotopic_of_homeomorph_solidTorus {X : Type*} [TopologicalSpace X] (h : X ≃ₜ SolidTorus)
    (f g : C(X, SphereThree)) : f.Homotopic g := by
  have : SimplyConnectedSpace SphereThree :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  suffices H : ∀ f : C(X, SphereThree), ∃ y, f.Homotopic (ContinuousMap.const X y) by
    obtain ⟨y, hy⟩ := H f
    obtain ⟨z, hz⟩ := H g
    obtain ⟨p⟩ := PathConnectedSpace.joined y z
    exact hy.trans (ContinuousMap.Homotopic.trans ⟨⟨⟨fun q => p q.1, by fun_prop⟩,
      fun _ => p.source, fun _ => p.target⟩⟩ hz.symm)
  intro f
  let r : C(SolidTorus, Circle) := ⟨Prod.fst, continuous_fst⟩
  let s : C(Circle, SolidTorus) := ⟨fun z => (z, ⟨0, by simp⟩), by fun_prop⟩
  obtain ⟨y, hy⟩ := Surface.CurveSystem.nullhomotopic_of_simplyConnectedSpace
    ((f.comp (h.symm : C(SolidTorus, X))).comp s)
  refine ⟨y, ContinuousMap.Homotopic.trans ?_ (hy.comp (.refl (r.comp (h : C(X, SolidTorus)))))⟩
  refine ⟨⟨⟨fun q => f (h.symm ((h q.2).1, ⟨(1 - (q.1 : ℝ)) • ((h q.2).2 : ℂ), ?_⟩)), ?_⟩,
    fun x => ?_, fun x => ?_⟩⟩
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 q.1.2.2)]
    exact mul_le_one₀ (by linarith [q.1.2.1]) (norm_nonneg _)
      (mem_closedBall_zero_iff.1 (h q.2).2.2)
  · refine f.continuous.comp (h.symm.continuous.comp ((by fun_prop : Continuous fun
      q : unitInterval × X => (h q.2).1).prodMk (Continuous.subtype_mk (by fun_prop) _)))
  · simp
  · simp [r, s]

/-- **Alexander's theorem, on a given side.**  If a torus cannot be compressed on its upper side,
its lower side is a solid torus. -/
theorem exists_inner_tube {e : Torus × ℝ → SphereThree} (he : IsOpenEmbedding e)
    (hinc : IsOuterIncompressible e) :
    ∃ τ : SolidTorus → SphereThree, IsTube τ ∧
      τ '' range SolidTorus.boundaryMap = range (fun x => e (x, 0)) ∧
      ∀ p, e p ∈ range τ ↔ p.2 ≤ 0 := by
  obtain ⟨τ, hτ, hτb⟩ := exists_tube_of_bicollar he
  obtain ⟨-, hcl, hfr, hne, hu⟩ := tube_region hτ
  have : PreconnectedSpace SphereThree :=
    (isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere (by
      rw [← Module.finrank_eq_rank]; exact_mod_cast by simp) 0 1))
  refine ⟨τ, hτ, hτb, (side_or_side he hcl (hfr.trans hτb.subset) hne hu).resolve_right
    fun hs => ?_⟩
  -- otherwise the meridian of the solid torus would be inessential
  let a : Torus → SphereThree := fun x => e (x, 0)
  have ha : IsEmbedding a := he.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have hb : IsEmbedding (τ ∘ SolidTorus.boundaryMap) :=
    (isEmbedding_of_isTube hτ).comp isEmbedding_boundaryMap
  let β : Torus ≃ₜ Torus := (hb.toHomeomorph.trans
    (Homeomorph.setCongr ((range_comp τ _).trans hτb))).trans ha.toHomeomorph.symm
  have hβ : ∀ x, e (β x, 0) = τ (SolidTorus.boundaryMap x) := fun x =>
    congrArg Subtype.val (ha.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr ((range_comp τ _).trans hτb) (hb.toHomeomorph x)))
  let m : C(Circle, Torus) := ⟨fun z => (1, z), by fun_prop⟩
  let d : C(Circle, range τ) := ⟨fun z => ⟨τ (SolidTorus.boundaryMap (1, z)), mem_range_self _⟩,
    ((isEmbedding_of_isTube hτ).continuous.comp (isEmbedding_boundaryMap.continuous.comp
      (by fun_prop))).subtype_mk _⟩
  have hd : d.Nullhomotopic := by
    refine ⟨⟨τ (1, ⟨0, by simp⟩), mem_range_self _⟩, ⟨⟨⟨fun q => ⟨τ (1,
      ⟨(1 - (q.1 : ℝ)) • ((q.2 : Circle) : ℂ), ?_⟩), mem_range_self _⟩, ?_⟩, fun z => ?_,
      fun z => ?_⟩⟩⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg (sub_nonneg.2 q.1.2.2)]
      linarith [q.1.2.1]
    · exact ((isEmbedding_of_isTube hτ).continuous.comp (continuous_const.prodMk
        (Continuous.subtype_mk (by fun_prop) _))).subtype_mk _
    · refine Subtype.ext ?_
      simp [d, SolidTorus.boundaryMap]
    · refine Subtype.ext ?_
      simp
  have hn := hinc _ hcl (hfr.trans hτb.subset) hs ((β : C(Torus, Torus)).comp m) d
    (fun z => (hβ _).symm) hd
  have hm : m.Nullhomotopic := by
    have h := hn.comp_right (β.symm : C(Torus, Torus))
    convert h using 1
    exact ContinuousMap.ext fun z => (β.symm_apply_apply _).symm
  exact one_ne_zero (Circle.degree_id.symm.trans
    (Circle.degree_eq_zero_iff_nullhomotopic.2 (hm.comp_right ContinuousMap.snd)))

/-- **The exchange.**  If a torus cannot be compressed on its upper side, the lower side embeds
again with a solid torus as what is left. -/
theorem exists_exchange {e : Torus × ℝ → SphereThree} (he : IsOpenEmbedding e)
    (hinc : IsOuterIncompressible e) :
    ∃ (U : Set SphereThree) (j : C(↥Uᶜ, SphereThree)) (σ : SolidTorus → SphereThree),
      frontier U ⊆ range (fun x => e (x, 0)) ∧ (∀ x, e (x, 0) ∉ U) ∧
      (∀ p, e p ∈ closure U ↔ 0 ≤ p.2) ∧ Injective j ∧
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Uᶜ, SphereThree)).Homotopic j ∧ IsTube σ ∧
      range j ∩ range σ = j '' (Subtype.val ⁻¹' range fun x => e (x, 0)) ∧
      σ '' range SolidTorus.boundaryMap = j '' (Subtype.val ⁻¹' range fun x => e (x, 0)) := by
  obtain ⟨τ, hτ, hτb, hτs⟩ := exists_inner_tube he hinc
  obtain ⟨-, hcl, hfr, -, -⟩ := tube_region hτ
  -- the solid torus is laid on the standard one
  let S : SolidTorus → SphereThree := fun q => sphereTube (q.1, (q.2 : ℂ))
  have hS : IsTube S := ⟨sphereTube, isOpenEmbedding_sphereTube, fun _ => rfl⟩
  have hSb (t : Torus) : S (SolidTorus.boundaryMap t) = sphereTube (t.1, (t.2 : ℂ)) := rfl
  have hU : (range τ)ᶜᶜ = range τ := compl_compl _
  let h : ↥((range τ)ᶜᶜ) ≃ₜ SolidTorus :=
    (Homeomorph.setCongr hU).trans (isEmbedding_of_isTube hτ).toHomeomorph.symm
  have hh : ∀ q (hq : τ q ∈ (range τ)ᶜᶜ), h ⟨τ q, hq⟩ = q := fun q hq =>
    (isEmbedding_of_isTube hτ).toHomeomorph.symm_apply_apply q
  let j : C(↥((range τ)ᶜᶜ), SphereThree) :=
    ⟨fun y => S (h y), (isEmbedding_of_isTube hS).continuous.comp h.continuous⟩
  have hjb : j '' (Subtype.val ⁻¹' range fun x => e (x, 0)) =
      range fun x : Torus => sphereTube (x.1, (x.2 : ℂ)) := by
    rw [← hτb]
    ext y
    constructor
    · rintro ⟨⟨_, hx⟩, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩
      exact ⟨t, (hSb t).symm.trans (congrArg S (hh _ hx).symm)⟩
    · rintro ⟨t, rfl⟩
      exact ⟨⟨τ (SolidTorus.boundaryMap t), hU.superset (mem_range_self _)⟩,
        mem_image_of_mem τ (mem_range_self t), (congrArg S (hh _ _)).trans (hSb t)⟩
  refine ⟨(range τ)ᶜ, j, sphereSwap ∘ S, ?_, fun x hx => hx ((hτs _).2 le_rfl),
    fun p => ?_, (isEmbedding_of_isTube hS).injective.comp h.injective,
    homotopic_of_homeomorph_solidTorus h _ _,
    ⟨sphereSwap ∘ sphereTube, sphereSwap.isOpenEmbedding.comp isOpenEmbedding_sphereTube,
      fun _ => rfl⟩, ?_, ?_⟩
  · rw [frontier_compl]
    exact hfr.trans hτb.subset
  · rw [closure_compl]
    exact (compl_interior_of_sides he (hfr.trans hτb.subset) hτs).2.2.1 p
  · rw [hjb]
    exact (congrArg (· ∩ _) (h.surjective.range_comp S)).trans range_sphereTube_inter_range
  · rw [hjb, ← range_comp]
    refine (Prod.swap_surjective.range_comp _).symm.trans (congrArg range (funext fun x => ?_))
    exact sphereSwap_sphereTube x.2 x.1

/-- **Refilling.**  A connected domain of the 3-sphere bounded by tori that cannot be compressed
outside it embeds again in the 3-sphere, and the complement of the new copy is filled by disjoint
solid tori. -/
theorem exists_refilling {ι : Type*} [Finite ι] {C : Set SphereThree} (hC : IsClosed C)
    (hCc : IsPreconnected C) (hne : C.Nonempty) {e : ι → Torus × ℝ → SphereThree}
    (he : ∀ i, IsOpenEmbedding (e i)) (hside : ∀ i p, e i p ∈ C ↔ p.2 ≤ 0)
    (hdis : Pairwise fun i k =>
      Disjoint (range fun x => e i (x, 0)) (range fun x => e k (x, 0)))
    (hfr : frontier C ⊆ ⋃ i, range fun x => e i (x, 0))
    (hinc : ∀ i, IsOuterIncompressible (e i)) :
    ∃ (j : C(C, SphereThree)) (σ : ι → SolidTorus → SphereThree), IsEmbedding j ∧
      (∀ i, IsTube (σ i)) ∧ (Pairwise fun i k => Disjoint (range (σ i)) (range (σ k))) ∧
      range j ∪ (⋃ i, range (σ i)) = univ ∧
      (∀ i, range j ∩ range (σ i) = j '' (Subtype.val ⁻¹' range fun x => e i (x, 0))) ∧
      ∀ i, σ i '' range SolidTorus.boundaryMap =
        j '' (Subtype.val ⁻¹' range fun x => e i (x, 0)) := by
  classical
  have := Fintype.ofFinite ι
  have hS : PreconnectedSpace SphereThree :=
    (isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere (by
      rw [← Module.finrank_eq_rank]; exact_mod_cast by simp) 0 1))
  suffices H : ∀ (D : Finset ι) (C : Set SphereThree) (e : ι → Torus × ℝ → SphereThree),
      IsClosed C → IsPreconnected C → C.Nonempty → (∀ i, IsOpenEmbedding (e i)) →
      (∀ i p, e i p ∈ C ↔ p.2 ≤ 0) →
      (Pairwise fun i k => Disjoint (range fun x => e i (x, 0)) (range fun x => e k (x, 0))) →
      frontier C ⊆ (⋃ i, range fun x => e i (x, 0)) →
      (∀ i ∈ D, IsOuterIncompressible (e i)) →
      (∀ i ∉ D, ∃ σ : SolidTorus → SphereThree, IsTube σ ∧
        σ '' range SolidTorus.boundaryMap = range (fun x => e i (x, 0)) ∧
        ∀ p, e i p ∈ range σ ↔ 0 ≤ p.2) →
      ∃ (j : C(C, SphereThree)) (σ : ι → SolidTorus → SphereThree), IsEmbedding j ∧
        (∀ i, IsTube (σ i)) ∧ (Pairwise fun i k => Disjoint (range (σ i)) (range (σ k))) ∧
        range j ∪ (⋃ i, range (σ i)) = univ ∧
        (∀ i, range j ∩ range (σ i) = j '' (Subtype.val ⁻¹' range fun x => e i (x, 0))) ∧
        ∀ i, σ i '' range SolidTorus.boundaryMap =
          j '' (Subtype.val ⁻¹' range fun x => e i (x, 0)) from
    H Finset.univ C e hC hCc hne he hside hdis hfr (fun i _ => hinc i) fun i hi =>
      absurd (Finset.mem_univ i) hi
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro C e hC hCc hne he hside hdis hfr _ ht
    choose σ hσ hσb hσs using fun i => ht i (Finset.notMem_empty i)
    obtain ⟨hd, hun, hint⟩ :=
      exists_filling_of_tubes hC hCc hne he hside hdis hfr σ hσ hσb hσs
    have hlev : ∀ i, (Subtype.val : C → SphereThree) ''
        (Subtype.val ⁻¹' range fun x => e i (x, 0)) = range fun x => e i (x, 0) := fun i => by
      rw [image_preimage_eq_of_subset]
      rw [Subtype.range_coe]
      exact range_subset_iff.2 fun x => (hside i _).2 le_rfl
    exact ⟨⟨Subtype.val, continuous_subtype_val⟩, σ, IsEmbedding.subtypeVal, hσ,
      hd, (congrArg (· ∪ ⋃ i, range (σ i)) Subtype.range_coe).trans hun,
      fun i => (congrArg (· ∩ range (σ i)) Subtype.range_coe).trans
        ((hint i).trans (hlev i).symm),
      fun i => (hσb i).trans (hlev i).symm⟩
  | insert i D hiD IH =>
    intro C e hC hCc hne he hside hdis hfr hinc ht
    obtain ⟨U, j, σ, hUfr, hUlev, hs, hj, hjh, hσ, hint, hσb⟩ :=
      exists_exchange (he i) (hinc i (Finset.mem_insert_self i D))
    obtain ⟨J, e', hJe, -, hJj, he', he'0, he's, he'fr, he't⟩ :=
      exists_step hC hCc he hside hdis hfr (D := (D : Set ι))
        (fun k hk hki => ht k (by simp [hki, Finset.mem_coe.not.1 hk])) hUfr hUlev hs j hj hjh
        hσ hint hσb
    let J' : C(C, range J) := ⟨rangeFactorization J, J.continuous.rangeFactorization⟩
    have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.1 hCc
    have hlevC : ∀ k x, e k (x, 0) ∈ C := fun k x => (hside k _).2 le_rfl
    have hdis' : Pairwise fun k l =>
        Disjoint (range fun x => e' k (x, 0)) (range fun x => e' l (x, 0)) := by
      intro k l hkl
      refine disjoint_left.2 ?_
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      have h : e' l (y, 0) = e' k (x, 0) := hy
      rw [he'0 l y (hlevC l y), he'0 k x (hlevC k x)] at h
      exact disjoint_left.1 (hdis hkl) (mem_range_self x)
        ⟨y, congrArg Subtype.val (hJe.injective h)⟩
    have : CompactSpace C := isCompact_iff_compactSpace.1 hC.isCompact
    have : Nonempty C := hne.to_subtype
    have hinc' : ∀ k ∈ D, IsOuterIncompressible (e' k) := by
      -- the outer side of another torus moves with the map
      intro k hkD V' hV' hV'fr hV's γ c hc hnull
      have hki : k ≠ i := fun h => hiD (h ▸ hkD)
      have hinck := hinc k (Finset.mem_insert_of_mem hkD)
      obtain ⟨τ, hτ, hτb, hτs⟩ := exists_inner_tube (he k) hinck
      obtain ⟨hV, hVfr, hVs, -⟩ :=
        compl_interior_of_sides (he k) ((tube_region hτ).2.2.1.trans hτb.subset) hτs
      obtain ⟨m, hm, hmb⟩ := exists_moved_side hC hCc he hside hdis hki hV hVfr hVs hUfr
        hUlev hs j hj hJj (he' k) (fun x => he'0 k x (hlevC k x)) (he's k) hV' hV'fr hV's
      have : CompactSpace ↥(interior (range τ))ᶜ := isCompact_iff_compactSpace.1 hV.isCompact
      let M : ↥(interior (range τ))ᶜ ≃ₜ V' :=
        m.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective m hm)
      have ha : IsEmbedding fun x : Torus => e k (x, 0) :=
        (he k).isEmbedding.comp (isEmbedding_prodMkLeft 0)
      have hlev' : ∀ x, e' k (x, 0) ∈ V' := fun x => (hV's _).2 le_rfl
      have hpre : ∀ x, (M.symm ⟨_, hlev' x⟩ : SphereThree) ∈ range fun x => e k (x, 0) :=
          fun x => by
        obtain ⟨y, hy, hye⟩ := hmb.superset
          (show (⟨_, hlev' x⟩ : V') ∈ Subtype.val ⁻¹' range fun x => e' k (x, 0) from ⟨x, rfl⟩)
        rw [← hye, show M.symm (m y) = y from M.symm_apply_apply y]
        exact hy
      let β : C(Torus, Torus) := ⟨fun x => ha.toHomeomorph.symm ⟨_, hpre x⟩,
        ha.toHomeomorph.symm.continuous.comp ((continuous_subtype_val.comp (M.symm.continuous.comp
          (((he' k).continuous.comp (by fun_prop)).subtype_mk _))).subtype_mk _)⟩
      have hβ : ∀ x, e k (β x, 0) = M.symm ⟨_, hlev' x⟩ := fun x =>
        congrArg Subtype.val (ha.toHomeomorph.apply_symm_apply ⟨_, hpre x⟩)
      have hβb : Bijective β := by
        refine ⟨fun x y hxy => ?_, fun y => ?_⟩
        · have h := (hβ x).symm.trans ((congrArg (fun t => e k (t, 0)) hxy).trans (hβ y))
          exact congrArg Prod.fst ((he' k).injective
            (congrArg Subtype.val (M.symm.injective (Subtype.ext h))))
        · obtain ⟨x, hx⟩ := hmb.subset (mem_image_of_mem m
            (show (⟨e k (y, 0), (hVs _).2 le_rfl⟩ : ↥(interior (range τ))ᶜ) ∈
              Subtype.val ⁻¹' range fun x => e k (x, 0) from ⟨y, rfl⟩))
          refine ⟨x, ha.injective ((hβ x).trans ?_)⟩
          rw [show (⟨_, hlev' x⟩ : V') = M ⟨e k (y, 0), (hVs _).2 le_rfl⟩ from Subtype.ext hx,
            M.symm_apply_apply]
      let b : Torus ≃ₜ Torus :=
        β.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective β hβb)
      have hn := hinck _ hV hVfr hVs (β.comp γ) ((M.symm : C(V', ↥(interior (range τ))ᶜ)).comp c)
        (fun z => ((hβ _).trans (congrArg (fun y => (M.symm y : SphereThree))
          (Subtype.ext (hc z).symm))).symm) (hnull.comp_right _)
      convert hn.comp_right (b.symm : C(Torus, Torus)) using 1
      exact ContinuousMap.ext fun z => (b.symm_apply_apply (γ z)).symm
    obtain ⟨j₁, τ, hj₁e, hτ, hτd, hun, hint₁, hτb⟩ := IH (range J) e'
      (isCompact_range J.continuous).isClosed (isPreconnected_range J.continuous)
      (range_nonempty _) he' he's hdis' he'fr hinc' fun k hk => he't k (by simpa using hk)
    have himage : ∀ k, (j₁.comp J') '' (Subtype.val ⁻¹' range fun x => e k (x, 0)) =
        j₁ '' (Subtype.val ⁻¹' range fun x => e' k (x, 0)) := by
      intro k
      rw [ContinuousMap.coe_comp, image_comp]
      congr 1
      ext ⟨y, c, rfl⟩
      constructor
      · rintro ⟨⟨_, h⟩, ⟨x, rfl⟩, hd⟩
        exact ⟨x, (he'0 k x h).trans (congrArg Subtype.val hd)⟩
      · rintro ⟨x, hx⟩
        exact ⟨⟨_, hlevC k x⟩, mem_range_self x, Subtype.ext ((he'0 k x _).symm.trans hx)⟩
    have hrange : range (j₁.comp J') = range j₁ := rangeFactorization_surjective.range_comp j₁
    exact ⟨j₁.comp J', τ, hj₁e.comp (hJe.codRestrict _ _), hτ, hτd, by rw [hrange, hun],
      fun k => by rw [hrange, hint₁, himage], fun k => by rw [himage, hτb]⟩

end FurtherTheorems.GraphKnot
