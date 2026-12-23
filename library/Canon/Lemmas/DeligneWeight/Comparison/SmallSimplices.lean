/-
Small simplices for singular cochains with local conditions.
-/
import Canon.Lemmas.DeligneWeight.Comparison.DirectImage
import Canon.Lemmas.DeligneWeight.Comparison.Singular
import Canon.Lemmas.Duality.SmallCochains

/-!
# Small simplices

The singular cochains of a space that vanish locally over a subset are acyclic there.  So the
singular cochains have the same cohomology as the singular cochains up to those that vanish locally,
near the points of every space to which they are pushed forward.  On a metrizable space the latter
are fine over each subset: the values on small simplices can be given separately.

## Main results

* `FurtherNotions.DeligneWeight.LocalComplex.isLocalQuasiIso_singularToLocally`: the comparison.
* `FurtherNotions.DeligneWeight.LocalComplex.isFine_locallySingular`: the fineness.
-/

open AlgebraicTopology Set SingularSimplex Topology

noncomputable section

namespace FurtherNotions.DeligneWeight.LocalComplex

universe u v

variable {U : Type u} [TopologicalSpace U] {G : Type v} [AddCommGroup G] {C : Set U}

/-- **Small simplices over a subset** `C`: a singular cochain that vanishes locally over `C` and
whose coboundary vanishes over `C` is over `C` the coboundary of one that vanishes there locally. -/
theorem exists_isVanishingOn_sub_singularCoboundary {q : ℕ} {φ : singularCochain U G (q + 1)}
    (h : ∀ x ∈ C, ∃ N ∈ 𝓝[C] x, IsVanishingOn φ N)
    (hd : IsVanishingOn (singularCoboundary ℤ U G (q + 1) φ) C) :
    ∃ ψ : singularCochain U G q, (∀ x ∈ C, ∃ N ∈ 𝓝[C] x, IsVanishingOn ψ N) ∧
      IsVanishingOn (φ - singularCoboundary ℤ U G q ψ) C := by
  let 𝒰 : Set (Set C) := {V | IsVanishingOn φ (Subtype.val '' V)}
  have hx (x : C) : ∃ V ∈ 𝒰, V ∈ 𝓝 x := by
    obtain ⟨N, hN, hφ⟩ := h x x.2
    exact ⟨Subtype.val ⁻¹' N, hφ.mono (image_preimage_subset _ _),
      preimage_coe_mem_nhds_subtype.2 hN⟩
  have h𝒰 : ⋃ V ∈ 𝒰, interior V = univ := eq_univ_of_forall fun x => by
    obtain ⟨V, hV, hx⟩ := hx x
    exact mem_biUnion hV (mem_interior_iff_mem_nhds.2 hx)
  obtain ⟨ζ, hζ, hdζ⟩ := (exists_small_cochain_operators (R := ℤ) (A := G) h𝒰).2.2 q
    (singularCochainMap ℤ G (q + 1) (subsetInclusion C) φ)
    (fun σ ⟨V, hV, hσ⟩ => hV _ fun t => ⟨toMap σ t, hσ ⟨t, rfl⟩, rfl⟩) (by
      rw [← singularCochainMap_singularCoboundary]
      exact funext fun τ => (isVanishingOn_iff_comp_singularSimplexMap _).1 hd τ)
  refine ⟨extendByZero C ζ, fun x hxC => ?_, ?_⟩
  · obtain ⟨V, hV, hx⟩ := hx ⟨x, hxC⟩
    refine ⟨Subtype.val '' V, preimage_coe_mem_nhds_subtype (a := (⟨x, hxC⟩ : C)).1 (by
      rwa [preimage_image_eq _ Subtype.val_injective]), fun σ hσ => ?_⟩
    have hσC t : toMap σ t ∈ C := by
      obtain ⟨y, -, hy⟩ := hσ t
      exact hy ▸ y.2
    rw [extendByZero_apply_of_mem _ σ hσC]
    refine hζ _ ⟨V, hV, ?_⟩
    rintro _ ⟨t, rfl⟩
    obtain ⟨y, hy, hyt⟩ := hσ t
    have h1 : toMap (restrictSimplex σ hσC) t = y :=
      Subtype.ext ((toMap_restrictSimplex σ hσC t).trans hyt.symm)
    exact h1 ▸ hy
  · refine (isVanishingOn_iff_comp_singularSimplexMap _).2 fun τ => ?_
    have h1 : singularCochainMap ℤ G q (subsetInclusion C) (extendByZero C ζ) = ζ :=
      funext fun τ => extendByZero_singularSimplexMap ζ τ
    have h2 := singularCochainMap_singularCoboundary ℤ G q (subsetInclusion C) (extendByZero C ζ)
    rw [h1, hdζ] at h2
    exact sub_eq_zero.2 (congrFun h2 τ).symm

/-- Small simplices for families of cochains: a family of one degree that vanishes locally over `C`
and whose coboundary vanishes over `C` is over `C` the coboundary of one that vanishes there
locally. -/
theorem exists_sub_singularD_mem {n : ℤ} {a : ∀ q, singularCochain U G q}
    (ha : a ∈ singularDegree U G n) (h : a ∈ locallyVanishing U G C)
    (hd : singularD U G a ∈ singularVanishing U G C) :
    ∃ e ∈ singularDegree U G (n - 1), e ∈ locallyVanishing U G C ∧
      a - singularD U G e ∈ singularVanishing U G C := by
  classical
  have h0 : IsVanishingOn (a 0) C := fun σ hσ => by
    obtain ⟨N, hN, h⟩ := h 0 _ (hσ (stdSimplex.vertex 0))
    refine h σ fun t => ?_
    rw [Subsingleton.elim t (stdSimplex.vertex 0)]
    exact mem_of_mem_nhdsWithin (hσ _) hN
  by_cases hn : ∃ q : ℕ, (q : ℤ) + 1 = n
  · obtain ⟨q, rfl⟩ := hn
    obtain ⟨ψ, hψ, hφψ⟩ := exists_isVanishingOn_sub_singularCoboundary (h (q + 1)) (hd (q + 2))
    refine ⟨Pi.single q ψ, fun p hp => Pi.single_eq_of_ne (fun h => hp (by omega)) _,
      fun p x hx => ?_, fun p => ?_⟩
    · rcases eq_or_ne p q with rfl | hp
      · rw [Pi.single_eq_same]
        exact hψ x hx
      · rw [Pi.single_eq_of_ne hp]
        exact ⟨univ, Filter.univ_mem, isVanishingOn_zero p _⟩
    · rcases p with _ | p
      · simpa using h0
      · rw [Pi.sub_apply, singularD_succ]
        rcases eq_or_ne p q with rfl | hp
        · rwa [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hp, ha (p + 1) (by push_cast; omega), map_zero, sub_zero]
          exact isVanishingOn_zero _ _
  · refine ⟨0, zero_mem _, zero_mem _, fun p => ?_⟩
    rw [map_zero, sub_zero]
    cases p with
    | zero => exact h0
    | succ p =>
      rw [ha (p + 1) fun h => hn ⟨p, by push_cast at h; exact h⟩]
      exact isVanishingOn_zero _ _

/-- **The singular cochains have the same cohomology near each point as those up to cochains that
vanish locally**, in all spaces to which they are pushed forward. -/
theorem isLocalQuasiIso_singularToLocally {X : Type*} [TopologicalSpace X] (j : U → X)
    (φ : ((singular U G).pushforward j).Hom ((locallySingular U G).pushforward j))
    (hφ : ∀ a, φ.f a = a) : φ.IsLocalQuasiIso 0 := by
  intro x N hN n p hp hdp
  have hd1 : -singularD U G p.1 ∈ (singular U G).P (j ⁻¹' N) (n + 1 + 1) (0 - 1) := hdp.1
  have hd2 : φ.f p.1 + singularD U G p.2 ∈ (locallySingular U G).P (j ⁻¹' N) (n + 1) (0 - 1) :=
    hdp.2
  rw [neg_mem_iff, mem_singular] at hd1
  rw [hφ, mem_locallySingular] at hd2
  obtain ⟨e, he, he', hpe⟩ := exists_sub_singularD_mem hd2.1 (hd2.2 (by decide)) (by
    rw [map_add, singularD_singularD, add_zero]
    exact hd1.2 (by decide))
  rw [add_sub_cancel_right] at he
  refine ⟨N, hN, (p.2 - e, 0), ⟨?_, zero_mem _⟩, ?_, ?_⟩
  · rw [sub_add_cancel]
    exact mem_singular.2 ⟨sub_mem (mem_locallySingular.1 hp.2).1 he, fun h => h.false.elim⟩
  · change p.1 - -singularD U G (p.2 - e) ∈ (singular U G).P _ _ _
    rw [sub_neg_eq_add, map_sub, ← add_sub_assoc]
    exact mem_singular.2 ⟨sub_mem hd2.1 (singularD_mem he), fun _ => hpe⟩
  · change p.2 - (φ.f (p.2 - e) + singularD U G 0) ∈ (locallySingular U G).P _ _ _
    rw [hφ, map_zero, add_zero, sub_sub_cancel]
    exact mem_locallySingular.2 ⟨he, fun _ => he'⟩

open Classical in
/-- **The singular cochains of a metrizable space, up to cochains that vanish locally, are fine over
each nonempty subset.** -/
theorem isFine_locallySingular [TopologicalSpace.MetrizableSpace U] (hC : C.Nonempty) :
    ((locallySingular U G).restrict C).IsFine := by
  intro N hN
  let := TopologicalSpace.metrizableSpaceMetric C
  obtain ⟨τ, M, S, hM, hS, hSN, hMS⟩ := exists_locallyFinite_refinement hN
  let y {q : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of U)).obj (.op (.mk q))) : C :=
    if h : toMap σ (stdSimplex.vertex 0) ∈ C then τ ⟨_, h⟩ else ⟨_, hC.some_mem⟩
  refine ⟨AddMonoidHom.mk' (fun a q σ => a (y σ) q σ) fun _ _ => rfl, fun _ => rfl,
    fun V _ n m a ha => mem_locallySingular.2 ⟨fun q hq => funext fun σ =>
      congrFun ((mem_locallySingular.1 (ha (y σ))).1 q hq) σ, fun hm q => ?_⟩⟩
  rintro _ ⟨v, hv, rfl⟩
  have hV {W : Set C} (hW : W ∈ 𝓝 v) : Subtype.val '' W ∈ 𝓝[Subtype.val '' V] (v : U) :=
    nhdsWithin_mono _ (Subtype.coe_image_subset C V) (preimage_coe_mem_nhds_subtype.1 (by
      rwa [preimage_image_eq _ Subtype.val_injective]))
  have h1 (b) (hb : b ∈ S v) : ∃ N' ∈ 𝓝[Subtype.val '' V] (v : U), IsVanishingOn (a b q) N' := by
    obtain ⟨N', hN', h⟩ := (mem_locallySingular.1 (ha b)).2 hm q v
      ⟨v, ⟨hv, mem_of_mem_nhds (hSN v b hb)⟩, rfl⟩
    rw [image_inter Subtype.val_injective, inter_comm,
      nhdsWithin_inter_of_mem (hV (hSN v b hb))] at hN'
    exact ⟨N', hN', h⟩
  choose! N' hN' h using h1
  refine ⟨Subtype.val '' M v ∩ ⋂ b ∈ S v, N' b, Filter.inter_mem (hV (hM v))
    ((Filter.biInter_mem (hS v)).2 hN'), fun σ hσ => ?_⟩
  obtain ⟨w, hw, hwσ⟩ := (hσ (stdSimplex.vertex 0)).1
  have hy : y σ = τ w := by
    have h2 : toMap σ (stdSimplex.vertex 0) ∈ C := hwσ ▸ w.2
    exact (dif_pos h2).trans (congrArg τ (Subtype.ext hwσ.symm))
  have hb : τ w ∈ S v := hMS v w ⟨w, hw, mem_of_mem_nhds (hM w)⟩
  change a (y σ) q σ = 0
  rw [hy]
  exact h _ hb σ fun t => mem_iInter₂.1 (hσ t).2 _ hb

end FurtherNotions.DeligneWeight.LocalComplex
