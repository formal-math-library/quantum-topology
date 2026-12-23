/-
Compactified hypercoverings are the proper smooth hypercoverings.
-/
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.Hypercovering
import Canon.Lemmas.Checks.NormalCrossingCharts
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Equalizer
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Proper hypercoverings

A map from an open part of a compact space is proper exactly when its extension by infinity to the
one-point compactification is continuous. So compactified hypercoverings are given by the smooth
proper hypercoverings with normal crossings compactifications.

## Main results

* `FurtherNotions.exists_compactifiedHypercovering_iff_isProperMap`
-/

open Module Module.Grassmannian Set Topology

/-- A map from an open part of a compact space is proper exactly when its extension by infinity is
continuous. -/
theorem OnePoint.continuous_iff_isProperMap {K M : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [TopologicalSpace M] [T2Space M] [WeaklyLocallyCompactSpace M] {U : Set K}
    (hU : IsOpen U) {f : U → M} {F : K → OnePoint M} (hf : ∀ y : U, F y = f y)
    (hF : ∀ y ∉ U, F y = OnePoint.infty) : Continuous F ↔ IsProperMap f := by
  have hpre : ∀ C : Set M, Subtype.val '' (f ⁻¹' C) = F ⁻¹' (OnePoint.some '' C) := fun C => by
    ext y
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨f y, hy, (hf y).symm⟩
    · rintro ⟨m, hm, e⟩
      have hy : y ∈ U := by_contra fun hy => OnePoint.coe_ne_infty m (e.trans (hF y hy))
      exact ⟨⟨y, hy⟩, by rwa [mem_preimage, ← OnePoint.coe_injective (e.trans (hf ⟨y, hy⟩))], rfl⟩
  rw [isProperMap_iff_isCompact_preimage]
  constructor
  · refine fun h => ⟨OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.2 ?_, fun {C} hC => ?_⟩
    · exact (h.comp continuous_subtype_val).congr hf
    · rw [Subtype.isCompact_iff, hpre]
      exact ((hC.image OnePoint.continuous_coe).isClosed.preimage h).isCompact
  · have hr : ∀ s : Set (OnePoint M), OnePoint.infty ∉ s →
        OnePoint.some '' (OnePoint.some ⁻¹' s) = s := fun s h =>
      image_preimage_eq_of_subset fun x hx => OnePoint.ne_infty_iff_exists.1 fun h' => h (h' ▸ hx)
    refine fun ⟨hc, hp⟩ => continuous_def.2 fun s hs => ?_
    by_cases h : OnePoint.infty ∈ s
    · have := (hp ((OnePoint.isOpen_iff_of_mem h).1 hs).2).image continuous_subtype_val
      rw [hpre, ← preimage_compl, hr _ (not_not.2 h), preimage_compl] at this
      exact isClosed_compl_iff.1 this.isClosed
    · have := hU.isOpenMap_subtype_val _ (((OnePoint.isOpen_iff_of_notMem h).1 hs).preimage hc)
      rwa [hpre, hr _ h] at this

namespace FurtherNotions

attribute [local instance] Grassmannian.classicalTopology

variable {n a b : ℕ} {S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}

/-- The complement of a normal crossings divisor is open and dense. -/
theorem IsNormalCrossing.isOpen_compl_and_dense (hS : IsNonsingularPair S) {D : Set S}
    (hD : IsNormalCrossing D) : IsOpen Dᶜ ∧ Dense Dᶜ := by
  have hch := (isNormalCrossing_iff_exists_isHolomorphicChart hS).1 hD
  constructor
  · refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨d, e, T, -, hxe, hT⟩ := hch x
    have h : ∀ᶠ y in 𝓝 x, ∀ j ∈ T, e y j ≠ 0 := (Finset.eventually_all T).2 fun j hj =>
      ((continuousAt_apply j _).comp (e.continuousAt hxe)).eventually_ne fun h0 =>
        hx ((hT x hxe).2 ⟨j, hj, h0⟩)
    filter_upwards [h, e.open_source.mem_nhds hxe] with y hy hye hyD
    obtain ⟨j, hj, h0⟩ := (hT y hye).1 hyD
    exact hy j hj h0
  · refine fun x => mem_closure_iff_nhds.2 fun N hN => ?_
    obtain ⟨d, e, T, -, hxe, hT⟩ := hch x
    have hd : Dense (univ.pi fun _ : Fin d => ({0}ᶜ : Set ℂ)) :=
      dense_pi univ fun _ _ => dense_compl_singleton 0
    have hN' : e.symm ⁻¹' N ∈ 𝓝 (e x) :=
      (e.symm.continuousAt (e.map_source hxe)).preimage_mem_nhds (by rwa [e.left_inv hxe])
    obtain ⟨z, ⟨hzN, hz⟩, hz0⟩ := mem_closure_iff_nhds.1 (hd (e x)) _
      (Filter.inter_mem hN' (e.open_target.mem_nhds (e.map_source hxe)))
    refine ⟨e.symm z, hzN, fun hD => ?_⟩
    obtain ⟨j, -, h0⟩ := (hT _ (e.map_target hz)).1 hD
    exact hz0 j trivial (by rwa [e.right_inv hz] at h0)

variable {M : Type} [TopologicalSpace M] {r : ℕ}

/-- **Compactified hypercoverings are the proper smooth hypercoverings.** Let `X_0, …, X_r` be a
semi-simplicial smooth projective variety with subsets `U_p`, and let `F_p` be the extension by
infinity of a map `f_p` from `U_p` to the complex variety `X`. These are a compactified hypercovering
of `X` exactly when the complements of the `U_p` are normal crossings divisors, the `f_p` are proper
morphisms of varieties that commute with the faces, and the `U_p` are a hypercovering of `X`: the
maps from `U_0` to `X`, from `U_1` to the pairs of points of `U_0` over one point of `X`, and from
`U_(p + 2)` to the families of points of `U_(p + 1)` that fit together are onto. -/
theorem exists_compactifiedHypercovering_iff_isProperMap (X : ComplexVariety M)
    (S : SmoothTruncation
      (univ : Set (Grassmannian ℂ (Fin 0 → ℂ) 0 × Grassmannian ℂ (Fin 0 → ℂ) 0)) (r + 1))
    (U : ∀ p, Set (S.obj p).points) (f : ∀ p, U p → M) (F : ∀ p, (S.obj p).points → OnePoint M)
    (hf : ∀ p (y : U p), F p y = f p y) (hF : ∀ p, ∀ y ∉ U p, F p y = OnePoint.infty) :
    (∃ H : CompactifiedHypercovering X r, H.levels = S ∧ H.toBase ≍ F) ↔
      (∀ p, IsNormalCrossing (U p)ᶜ) ∧
      (∀ p, (ComplexVariety.ofPair (S.obj p).isZariskiClosed).IsRegularMap X (F p)) ∧
      (∀ p, IsProperMap (f p)) ∧
      (∀ p hp i (x : U ⟨p + 1, hp⟩), ∃ h : S.face p hp i x ∈ U ⟨p, Nat.lt_of_succ_lt hp⟩,
        f _ ⟨_, h⟩ = f _ x) ∧
      Function.Surjective (f 0) ∧
      (∀ (h : 1 < r + 1) (y : Fin 2 → U 0), f 0 (y 0) = f 0 (y 1) →
        ∃ x : U ⟨1, h⟩, ∀ i, S.face 0 h i x = (y i).1) ∧
      ∀ (p : ℕ) (h : p + 2 < r + 1) (y : Fin (p + 3) → U ⟨p + 1, Nat.lt_of_succ_lt h⟩),
        (∀ i j : Fin (p + 2), i ≤ j → S.face p (Nat.lt_of_succ_lt h) i (y j.succ) =
          S.face p (Nat.lt_of_succ_lt h) j (y i.castSucc)) →
        ∃ x : U ⟨p + 2, h⟩, ∀ i, S.face (p + 1) h i x = y i := by
  have := X.t2Space
  have := X.weaklyLocallyCompactSpace
  have (p : Fin (r + 1)) : CompactSpace (S.obj p).points := (S.obj p).isZariskiClosed.compactSpace
  have (p : Fin (r + 1)) : T2Space (S.obj p).points := t2Space_pairs (S.obj p).points
  have hU : ∀ p, (U p)ᶜ = F p ⁻¹' {OnePoint.infty} := fun p => by
    ext y
    refine ⟨hF p y, fun h hy => ?_⟩
    exact OnePoint.coe_ne_infty _ ((hf p ⟨y, hy⟩).symm.trans h)
  have mem : ∀ {p y}, F p y ≠ OnePoint.infty → y ∈ U p := fun {p y} h =>
    by_contra fun hy => h (hF p y hy)
  constructor
  · rintro ⟨H, rfl, hH⟩
    obtain rfl := eq_of_heq hH
    have hnc : ∀ p, IsNormalCrossing (U p)ᶜ := fun p => (hU p) ▸ H.isNormalCrossing p
    have hface : ∀ p hp i (x : U ⟨p + 1, hp⟩),
        ∃ h : H.levels.face p hp i x ∈ U ⟨p, Nat.lt_of_succ_lt hp⟩, f _ ⟨_, h⟩ = f _ x :=
      fun p hp i x => by
        have e := (H.toBase_face p hp i x).trans (hf _ x)
        have h := mem (e ▸ OnePoint.coe_ne_infty _)
        exact ⟨h, OnePoint.coe_injective ((hf _ ⟨_, h⟩).symm.trans e)⟩
    refine ⟨hnc, H.isRegularMap_toBase, fun p => ?_, hface, fun x => ?_, fun h y hy => ?_,
      fun p h y hy => ?_⟩
    · have := ((hnc p).isOpen_compl_and_dense (H.levels.obj p).isNonsingular).1
      rw [compl_compl] at this
      exact (OnePoint.continuous_iff_isProperMap this (hf p) (hF p)).1 (H.continuous_toBase p)
    · obtain ⟨y, hy⟩ := H.exists_toBase_eq x
      have h := mem (hy ▸ OnePoint.coe_ne_infty _)
      exact ⟨⟨y, h⟩, OnePoint.coe_injective ((hf _ ⟨_, h⟩).symm.trans hy)⟩
    · obtain ⟨x, hx⟩ := H.exists_face_zero_eq h (fun i => (y i).1)
        ((hf 0 _).trans ((congrArg _ hy).trans (hf 0 _).symm)) (hf 0 _ ▸ OnePoint.coe_ne_infty _)
      refine ⟨⟨x, mem ?_⟩, hx⟩
      rw [← H.toBase_face 0 h 0 x, hx]
      exact hf 0 (y 0) ▸ OnePoint.coe_ne_infty _
    · obtain ⟨x, hx⟩ := H.exists_face_succ_eq p h (fun i => (y i).1) hy
        (hf _ _ ▸ OnePoint.coe_ne_infty _)
      refine ⟨⟨x, mem ?_⟩, hx⟩
      rw [← H.toBase_face (p + 1) h 0 x, hx]
      exact hf _ (y 0) ▸ OnePoint.coe_ne_infty _
  · rintro ⟨hnc, hreg, hprop, hface, hsurj, hzero, hsucc⟩
    have hd := fun p => (hnc p).isOpen_compl_and_dense (S.obj p).isNonsingular
    simp only [compl_compl] at hd
    have hc : ∀ p, Continuous (F p) := fun p =>
      (OnePoint.continuous_iff_isProperMap (hd p).1 (hf p) (hF p)).2 (hprop p)
    have hbase : ∀ p hp i x, F ⟨p, Nat.lt_of_succ_lt hp⟩ (S.face p hp i x) = F ⟨p + 1, hp⟩ x :=
      fun p hp i => congrFun <| Continuous.ext_on (hd _).2
        ((hc _).comp (S.continuous_face p hp i)) (hc _) fun x hx => by
          obtain ⟨h, e⟩ := hface p hp i ⟨x, hx⟩
          exact (hf _ ⟨_, h⟩).trans ((congrArg _ e).trans (hf _ ⟨x, hx⟩).symm)
    refine ⟨⟨S, F, hreg, hc, hbase, fun p => hU p ▸ hnc p, fun x => ?_, fun h y hy h0 => ?_,
      fun p h y hy h0 => ?_⟩, rfl, .rfl⟩
    · obtain ⟨y, rfl⟩ := hsurj x
      exact ⟨y, hf 0 y⟩
    · have hm : ∀ i, y i ∈ U 0 := Fin.forall_fin_two.2 ⟨mem h0, mem (hy ▸ h0)⟩
      obtain ⟨x, hx⟩ := hzero h (fun i => ⟨y i, hm i⟩)
        (OnePoint.coe_injective ((hf 0 ⟨_, hm 0⟩).symm.trans (hy.trans (hf 0 ⟨_, hm 1⟩))))
      exact ⟨x, hx⟩
    · have hm : ∀ i, F _ (y i) = F _ (y 0) := Fin.cases rfl fun j => by
        rw [← hbase p (Nat.lt_of_succ_lt h) 0, hy 0 j (Fin.zero_le j), hbase]
        rfl
      obtain ⟨x, hx⟩ := hsucc p h (fun i => ⟨y i, mem (hm i ▸ h0)⟩) hy
      exact ⟨x, hx⟩

end FurtherNotions
