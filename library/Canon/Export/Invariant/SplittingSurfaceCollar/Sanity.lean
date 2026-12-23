/-
Tests for oriented collars of splitting surfaces.
-/
import Canon.Export.Invariant.SplittingSurfaceCollar
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.Manifold3.GenusBound.SurfaceBicollar
import Canon.Lemmas.Manifold3.MappingTorus.NotSmooth
import Canon.Lemmas.Skein.HeightOrientation
import Canon.Lemmas.WRT.SphereSplitting
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold3.MappingTorusQuotient.Sanity
import Canon.WRT.HeegaardSplitting
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Tests for collars of splitting surfaces

* A thickened manifold split at the height zero has the identity as collar; with the sides
  exchanged, or with either orientation reversed, it has not.
* The equator of the 3-sphere has a collar, and so has the surface of every splitting of the
  sphere recorded in `WRT.HeegaardSplitting`.
* The zero level is a bijection onto the surface, which for closed sides that cover the manifold is
  the boundary of either and separates it.
* The surface of every smooth Heegaard splitting of a closed 3-manifold has a collar.
* A fibre of a mapping torus has a collar too, though its sides do not cover the manifold and it
  does not separate.
* A map that is not injective, or that misses part of the surface, is no collar.
-/

noncomputable section

open scoped Manifold ContDiff RealInnerProductSpace
open Set

namespace Export.SplittingSurfaceCollarSanity

section General

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {J : ModelWithCorners ℝ E₀ H₀} {S : Type*}
  [TopologicalSpace S] [ChartedSpace H₀ S] [IsManifold J ∞ S]

/-- A thickened manifold split at height zero: the identity is a collar. -/
theorem isCollar_id (oS : Manifold.Orientation J S) :
    IsSplittingSurfaceCollar oS (oS.prod Manifold3.realLineOrientation)
      {q : S × ℝ | q.2 ≤ 0} {q : S × ℝ | 0 ≤ q.2} id where
  isLocalDiffeomorph := (Diffeomorph.refl (J.prod 𝓘(ℝ)) (S × ℝ) ∞).isLocalDiffeomorph
  injective := Function.injective_id
  preserves q := (oS.prod Manifold3.realLineOrientation).preservesAt_id q
  mem_low_iff _ _ := Iff.rfl
  mem_high_iff _ _ := Iff.rfl
  range_zero := by
    ext ⟨p, t⟩
    simp [le_antisymm_iff, eq_comm]

/-- With the two sides exchanged the identity is no collar: the height increases from low to
high. -/
theorem not_isCollar_exchanged [Nonempty S] (oS : Manifold.Orientation J S) :
    ¬ IsSplittingSurfaceCollar oS (oS.prod Manifold3.realLineOrientation)
      {q : S × ℝ | 0 ≤ q.2} {q : S × ℝ | q.2 ≤ 0} id := fun h => by
  obtain ⟨p⟩ := ‹Nonempty S›
  have := (h.mem_low_iff p 1).1 (show (0 : ℝ) ≤ 1 by norm_num)
  norm_num at this

/-- With the ambient orientation reversed it is no collar. -/
theorem not_isCollar_neg [Nonempty S] (oS : Manifold.Orientation J S) :
    ¬ IsSplittingSurfaceCollar oS (-(oS.prod Manifold3.realLineOrientation))
      {q : S × ℝ | q.2 ≤ 0} {q : S × ℝ | 0 ≤ q.2} id := fun h => by
  obtain ⟨p⟩ := ‹Nonempty S›
  exact ((oS.prod Manifold3.realLineOrientation).preservesAt_id (p, 0)).not_neg
    (h.preserves (p, 0))

/-- A placement fixes the orientation of the surface: the opposite one gives no collar. -/
theorem not_isCollar_neg_surface [Nonempty S] (oS : Manifold.Orientation J S) :
    ¬ IsSplittingSurfaceCollar (-oS) (oS.prod Manifold3.realLineOrientation)
      {q : S × ℝ | q.2 ≤ 0} {q : S × ℝ | 0 ≤ q.2} id := fun h => by
  obtain ⟨p⟩ := ‹Nonempty S›
  refine ((-oS).prod Manifold3.realLineOrientation).preservesAt_id (p, 0) |>.not_neg ?_
  have h' := h.preserves (p, 0)
  rw [Manifold.Orientation.neg_prod] at h' ⊢
  rwa [show - -(oS.prod Manifold3.realLineOrientation) = oS.prod Manifold3.realLineOrientation
    from Manifold.Orientation.ext fun q =>
      neg_neg ((oS.prod Manifold3.realLineOrientation).toFun q)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The placement is a bijection of `S` onto the surface, which the collar meets at height zero
alone. -/
theorem bijOn_zero {oS : Manifold.Orientation J S} {o : Manifold.Orientation I M} {U V : Set M}
    {C : S × ℝ → M} (h : IsSplittingSurfaceCollar oS o U V C) :
    BijOn (fun p => C (p, 0)) univ (U ∩ V) ∧ ∀ p t, C (p, t) ∈ U ∩ V ↔ t = 0 := by
  refine ⟨⟨fun p _ => h.range_zero ▸ ⟨p, rfl⟩, fun p _ q _ e => congrArg Prod.fst (h.injective e),
    fun x hx => ?_⟩, fun p t => ?_⟩
  · obtain ⟨p, rfl⟩ := h.range_zero.symm ▸ hx
    exact ⟨p, trivial, rfl⟩
  · simp [h.mem_low_iff, h.mem_high_iff, le_antisymm_iff]

/-- When the two sides are closed and cover the manifold, the surface is the boundary of each, and
it separates the manifold. -/
theorem frontier_eq_and_not_isPreconnected {oS : Manifold.Orientation J S}
    {o : Manifold.Orientation I M} {U V : Set M} {C : S × ℝ → M}
    (h : IsSplittingSurfaceCollar oS o U V C) (hU : IsClosed U) (hV : IsClosed V)
    (hUV : U ∪ V = univ) : frontier U = U ∩ V ∧ frontier V = U ∩ V ∧
      (Nonempty S → ¬ IsPreconnected (U ∩ V)ᶜ) := by
  have hC : ∀ p, Continuous fun t => C (p, t) := fun p =>
    h.isLocalDiffeomorph.contMDiff.continuous.comp (Continuous.prodMk_right p)
  have key : ∀ {U V : Set M}, IsClosed U → IsClosed V → U ∪ V = univ →
      (∀ x ∈ U ∩ V, x ∈ closure Uᶜ) → frontier U = U ∩ V := fun {U V} hU hV hUV hx => by
    rw [frontier_eq_closure_inter_closure, hU.closure_eq]
    refine Subset.antisymm (fun x hxU => ⟨hxU.1, ?_⟩) fun x hxU => ⟨hxU.1, hx x hxU⟩
    exact hV.closure_subset_iff.2 (fun y hy => (hUV.ge (mem_univ y)).resolve_left hy) hxU.2
  refine ⟨key hU hV hUV fun x hx => ?_,
    (key hV hU (union_comm U V ▸ hUV) fun x hx => ?_).trans (inter_comm V U), fun ⟨p⟩ hc => ?_⟩
  · obtain ⟨p, rfl⟩ := h.range_zero.ge hx
    exact mem_closure_of_tendsto ((hC p).continuousWithinAt (s := Ioi 0))
      (eventually_nhdsWithin_of_forall fun t ht => fun h' => not_le.2 ht ((h.mem_low_iff p t).1 h'))
  · obtain ⟨p, rfl⟩ := h.range_zero.ge (And.symm hx)
    exact mem_closure_of_tendsto ((hC p).continuousWithinAt (s := Iio 0))
      (eventually_nhdsWithin_of_forall fun t ht => fun h' =>
        not_le.2 ht ((h.mem_high_iff p t).1 h'))
  · have h1 : C (p, 1) ∉ U := fun h' => by linarith [(h.mem_low_iff p 1).1 h']
    have h2 : C (p, -1) ∉ V := fun h' => by linarith [(h.mem_high_iff p (-1)).1 h']
    obtain ⟨x, -, hxU, hxV⟩ := hc Uᶜ Vᶜ hU.isOpen_compl hV.isOpen_compl (compl_inter U V).le
      ⟨_, fun h' => h1 h'.1, h1⟩ ⟨_, fun h' => h2 h'.2, h2⟩
    exact (hUV.ge (mem_univ x)).elim hxU hxV

/-- Every smooth Heegaard splitting of a closed oriented 3-manifold has such a collar, of a closed
oriented surface. -/
theorem exists_isCollar_of_isSmoothHeegaardSplitting {M : BordismB.ClosedOrientedManifold 3} {g : ℕ}
    {H₁ H₂ : Set M.carrier} (h : Manifold3.IsSmoothHeegaardSplitting g H₁ H₂) :
    ∃ (L : BordismB.ClosedOrientedManifold 2) (C : L.carrier × ℝ → M.carrier),
      IsSplittingSurfaceCollar L.orientation M.orientation H₁ H₂ C := by
  obtain ⟨L, β, hl, hi, ho, h1, h2, hs⟩ := Manifold3.GenusBound.exists_bicollar_of_splitting h
  refine ⟨L, β ∘ Prod.swap, fun p => ?_, hi.comp Prod.swap_injective, fun p => ?_,
    fun p t => h1 (t, p), fun p t => h2 (t, p), ?_⟩
  · exact IsLocalDiffeomorphAt.comp (𝓡 3) M.carrier
      ((Diffeomorph.prodComm (𝓡 2) 𝓘(ℝ, ℝ) L.carrier ℝ ∞).isLocalDiffeomorph p) (hl p.swap)
  · exact Manifold.Orientation.PreservesAt.comp (ho p.swap)
      (Manifold.Orientation.preserves_prod_swap_of_even L.orientation Manifold3.realLineOrientation
        (by simp) p) ((hl p.swap).mdifferentiableAt (by simp))
      ((Diffeomorph.prodComm (𝓡 2) 𝓘(ℝ, ℝ) L.carrier ℝ ∞).mdifferentiable (by simp) p)
  · refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨p, rfl⟩
      exact ⟨(h1 _).2 le_rfl, (h2 _).2 le_rfl⟩
    · obtain ⟨⟨t, p⟩, rfl, rfl⟩ := hs hx
      exact ⟨p, rfl⟩

end General

section Fibre

variable {E₀ H₀ E H : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [TopologicalSpace H₀] {J : ModelWithCorners ℝ E₀ H₀} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H₀ S] [IsManifold J ∞ S] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- Wider than a splitting: sides that do not cover the manifold are allowed, and then the surface
need not separate. A fibre of a mapping torus has a collar, whose sides are the two halves of a band
around it, and its complement is connected. -/
theorem isCollar_fibre [PreconnectedSpace S] {f : S ≃ₘ^∞⟮J, J⟯ S} {q : S × ℝ → M}
    {oS : Manifold.Orientation J S} {o : Manifold.Orientation I M}
    (h : Manifold3.IsMappingTorusQuotient I f q)
    (ho : (oS.prod Manifold3.realLineOrientation).Preserves o q) :
    IsSplittingSurfaceCollar oS o (q '' {a | a.2 ∈ Ioc (-(1 / 2)) 0})
        (q '' {a | a.2 ∈ Ico 0 (1 / 2)}) (fun a => q (a.1, Real.arctan a.2 / Real.pi)) ∧
      IsPreconnected (q '' {a | a.2 ∈ Ioc (-(1 / 2)) 0} ∩ q '' {a | a.2 ∈ Ico 0 (1 / 2)})ᶜ := by
  have hd : ∀ t, HasDerivAt (fun t : ℝ => Real.arctan t / Real.pi) (1 / (1 + t ^ 2) / Real.pi) t :=
    fun t => (Real.hasDerivAt_arctan t).div_const _
  have hpos : ∀ t : ℝ, 0 < 1 / (1 + t ^ 2) / Real.pi := fun t => by positivity
  have hs : ContDiff ℝ ∞ fun t : ℝ => Real.arctan t / Real.pi := Real.contDiff_arctan.div_const _
  have hl : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => Real.arctan t / Real.pi := fun t =>
    Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (Filter.Eventually.of_forall fun y => hs.contDiffAt) (hd t).hasFDerivAt
      ⟨fun x y hxy => mul_right_cancel₀ (hpos t).ne' hxy, fun y =>
        ⟨y / (1 / (1 + t ^ 2) / Real.pi), div_mul_cancel₀ y (hpos t).ne'⟩⟩
  have hr : ∀ t : ℝ, -(1 / 2) < Real.arctan t / Real.pi ∧ Real.arctan t / Real.pi < 1 / 2 :=
    fun t => by
      have h1 := Real.neg_pi_div_two_lt_arctan t
      have h2 := Real.arctan_lt_pi_div_two t
      constructor
      · rw [lt_div_iff₀ Real.pi_pos]; linarith
      · rw [div_lt_iff₀ Real.pi_pos]; linarith
  have hle : ∀ t : ℝ, Real.arctan t / Real.pi ≤ 0 ↔ t ≤ 0 := fun t => by
    rw [div_le_iff₀ Real.pi_pos, zero_mul, Real.arctan_le_zero]
  have hge : ∀ t : ℝ, 0 ≤ Real.arctan t / Real.pi ↔ 0 ≤ t := fun t => by
    rw [le_div_iff₀ Real.pi_pos, zero_mul, Real.arctan_nonneg]
  have hq : ∀ a b : S × ℝ, |b.2 - a.2| < 1 → q a = q b → a = b := fun a b hab he => by
    obtain ⟨n, rfl⟩ :=
      ((Manifold3.isMappingTorusQuotient_surjective_and_apply_eq_iff h).2 a b).1 he
    have : n = 0 := by
      simp only [add_sub_cancel_left] at hab
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast hab)
    subst this
    simp
  have hz : q '' {a | a.2 ∈ Ioc (-(1 / 2)) 0} ∩ q '' {a | a.2 ∈ Ico 0 (1 / 2)} =
      range fun p => q (p, 0) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨a, ha, rfl⟩, b, hb, hab⟩
      obtain rfl := hq b a (abs_lt.2 ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩) hab
      exact ⟨b.1, congrArg q (Prod.ext rfl (le_antisymm hb.1 ha.2))⟩
    · rintro _ ⟨p, rfl⟩
      exact ⟨⟨(p, 0), by norm_num, rfl⟩, ⟨(p, 0), by norm_num, rfl⟩⟩
  refine ⟨⟨?_, fun a b hab => ?_, ?_, fun p t => ?_, fun p t => ?_, ?_⟩, ?_⟩
  · exact fun a => IsLocalDiffeomorphAt.comp I M
      (((Diffeomorph.refl J S ∞).isLocalDiffeomorph.prodMap hl) a) (h.2 _)
  · have := Prod.mk.inj (hq (a.1, Real.arctan a.2 / Real.pi) (b.1, Real.arctan b.2 / Real.pi)
      (abs_lt.2 ⟨by linarith [hr a.2, hr b.2], by linarith [hr a.2, hr b.2]⟩) hab)
    exact Prod.ext this.1 (Real.arctan_injective ((div_left_inj' Real.pi_ne_zero).1 this.2))
  · exact fun p => Manifold.Orientation.PreservesAt.comp (ho _)
      (Skein.Height.preserves_prodMap_id oS _ (fun t => (hd t).differentiableAt)
        (fun t => by rw [(hd t).deriv]; exact hpos t) p) ((h.2 _).mdifferentiableAt (by simp))
      (mdifferentiableAt_fst.prodMk ((hs.contMDiff.mdifferentiable (by simp) _).comp p
        mdifferentiableAt_snd))
  · refine ⟨fun ⟨a, ha, he⟩ => ?_, fun ht => ⟨_, ⟨(hr t).1, (hle t).2 ht⟩, rfl⟩⟩
    have := hq a (p, Real.arctan t / Real.pi)
      (abs_lt.2 ⟨by linarith [hr t, ha.2], by linarith [hr t, ha.1]⟩) he
    exact (hle t).1 (this ▸ ha.2 : (p, Real.arctan t / Real.pi).2 ≤ 0)
  · refine ⟨fun ⟨a, ha, he⟩ => ?_, fun ht => ⟨_, ⟨(hge t).2 ht, (hr t).2⟩, rfl⟩⟩
    have := hq a (p, Real.arctan t / Real.pi)
      (abs_lt.2 ⟨by linarith [hr t, ha.2], by linarith [hr t, ha.1]⟩) he
    exact (hge t).1 (this ▸ ha.1 : 0 ≤ (p, Real.arctan t / Real.pi).2)
  · rw [hz]
    exact congrArg range (funext fun p => by simp)
  · have he : (range fun p => q (p, 0))ᶜ = q '' (univ ×ˢ Ioo (0 : ℝ) 1) := by
      refine Subset.antisymm (fun x hx => ?_) ?_
      · obtain ⟨a, ha, rfl⟩ :=
          (Manifold3.isMappingTorusQuotient_bijOn_Ico h 0).surjOn (mem_univ x)
        refine ⟨a, ⟨trivial, ha.1.lt_of_ne fun h0 => hx ⟨a.1, ?_⟩, by linarith [ha.2]⟩, rfl⟩
        exact congrArg q (Prod.ext rfl h0)
      · rintro _ ⟨a, ha, rfl⟩ ⟨p, hp⟩
        obtain rfl := hq (p, 0) a (abs_lt.2 ⟨by linarith [ha.2.1], by linarith [ha.2.2]⟩) hp
        exact lt_irrefl _ ha.2.1
    rw [hz, he]
    exact (isPreconnected_univ.prod isPreconnected_Ioo).image _
      h.2.contMDiff.continuous.continuousOn

end Fibre

section Splitting

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- The two-sided collar of a splitting of the sphere is a collar, the closed lower handlebody
being the low side. -/
theorem isCollar_bicollar (s : WRT.HeegaardSplitting oF g) :
    IsSplittingSurfaceCollar oF s.orientation (s.upper : Set _)ᶜ (s.lower : Set _)ᶜ s.bicollar where
  isLocalDiffeomorph := s.isLocalDiffeomorph
  injective := s.injective
  preserves := s.preserves
  mem_low_iff p t := by
    refine ⟨fun h => not_lt.1 fun ht => h (s.mem_upper p t ht), fun ht hu => ?_⟩
    rcases ht.lt_or_eq with hlt | rfl
    · have hl : s.bicollar (p, t) ∈ s.lower := s.mem_lower p t hlt
      have hd : Set.range s.fstEmbedding ∪ Set.range s.sndEmbedding = univ := s.range_union_range
      rw [s.range_fstEmbedding, s.range_sndEmbedding] at hd
      rcases hd.ge (mem_univ (s.bicollar (p, t))) with h' | h'
      exacts [h' hu, h' hl]
    · exact (s.image_zero.le ⟨(p, 0), ⟨trivial, rfl⟩, rfl⟩ : _) (Or.inr hu)
  mem_high_iff p t := by
    refine ⟨fun h => not_lt.1 fun ht => h (s.mem_lower p t ht), fun ht hl => ?_⟩
    rcases ht.lt_or_eq with hlt | rfl
    · have hu : s.bicollar (p, t) ∈ s.upper := s.mem_upper p t hlt
      have hd : Set.range s.fstEmbedding ∪ Set.range s.sndEmbedding = univ := s.range_union_range
      rw [s.range_fstEmbedding, s.range_sndEmbedding] at hd
      rcases hd.ge (mem_univ (s.bicollar (p, t))) with h' | h'
      exacts [h' hu, h' hl]
    · exact (s.image_zero.le ⟨(p, 0), ⟨trivial, rfl⟩, rfl⟩ : _) (Or.inl hl)
  range_zero := by
    rw [← compl_union, union_comm, ← s.image_zero]
    ext x
    simp

end Splitting

section Sphere

/-- The euclidean space of dimension three has the dimension `2 + 1`. -/
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The euclidean space of dimension four has the dimension `3 + 1`. -/
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- A closed example: the equator of the 3-sphere, a sphere, splits it into two hemispheres. -/
theorem exists_isCollar_equator (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsSplittingSurfaceCollar (Manifold.sphereOrientation 2) o
        {x | ⟪(x : EuclideanSpace ℝ (Fin 4)), (v : EuclideanSpace ℝ (Fin 4))⟫ ≤ 0}
        {x | 0 ≤ ⟪(x : EuclideanSpace ℝ (Fin 4)), (v : EuclideanSpace ℝ (Fin 4))⟫} C := by
  obtain ⟨o, ho⟩ := WRT.Hemisphere.exists_preserves_bicollar (Manifold.sphereOrientation 2) v
  have hneg := WRT.Hemisphere.inner_bicollar_neg_iff v
  have hpos := WRT.Hemisphere.inner_bicollar_pos_iff v
  refine ⟨o, WRT.Hemisphere.bicollar v, WRT.Hemisphere.isLocalDiffeomorph_bicollar v,
    WRT.Hemisphere.injective_bicollar v, ho, fun p t => ?_, fun p t => ?_, ?_⟩
  · exact not_lt.symm.trans ((not_congr (hpos (p, t))).trans not_lt)
  · exact not_lt.symm.trans ((not_congr (hneg (p, t))).trans not_lt)
  · ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨not_lt.1 fun h => lt_irrefl (0 : ℝ) ((hpos (p, 0)).1 h),
        not_lt.1 fun h => lt_irrefl (0 : ℝ) ((hneg (p, 0)).1 h)⟩
    · rintro ⟨h₁, h₂⟩
      have hx : x ∈ WRT.Hemisphere.bicollar v '' (univ ×ˢ {0}) := by
        rw [WRT.Hemisphere.image_bicollar_zero v]
        rintro (h | h)
        exacts [(not_le.2 (show _ < (0 : ℝ) from h)) h₂, (not_le.2 (show (0 : ℝ) < _ from h)) h₁]
      obtain ⟨⟨p, t⟩, ⟨-, rfl⟩, hp⟩ := hx
      exact ⟨p, hp⟩

end Sphere

section Plane

/-- The horizontal plane in the thickened plane has the identity as collar, the half-space below
being the low side. -/
theorem isCollar_plane :
    IsSplittingSurfaceCollar (Manifold.Orientation.euclidean 2)
      ((Manifold.Orientation.euclidean 2).prod Manifold3.realLineOrientation)
      {q : EuclideanSpace ℝ (Fin 2) × ℝ | q.2 ≤ 0} {q : EuclideanSpace ℝ (Fin 2) × ℝ | 0 ≤ q.2}
      id :=
  isCollar_id _

/-- It has none with the upper half-space as low side. -/
theorem not_isCollar_plane_exchanged :
    ¬ IsSplittingSurfaceCollar (Manifold.Orientation.euclidean 2)
      ((Manifold.Orientation.euclidean 2).prod Manifold3.realLineOrientation)
      {q : EuclideanSpace ℝ (Fin 2) × ℝ | 0 ≤ q.2} {q : EuclideanSpace ℝ (Fin 2) × ℝ | q.2 ≤ 0}
      id :=
  not_isCollar_exchanged _

/-- Nor with the normal from the high to the low side completing the frame. -/
theorem not_isCollar_plane_neg :
    ¬ IsSplittingSurfaceCollar (Manifold.Orientation.euclidean 2)
      (-((Manifold.Orientation.euclidean 2).prod Manifold3.realLineOrientation))
      {q : EuclideanSpace ℝ (Fin 2) × ℝ | q.2 ≤ 0} {q : EuclideanSpace ℝ (Fin 2) × ℝ | 0 ≤ q.2}
      id :=
  not_isCollar_neg _

/-- The surface alone is no low side: the negative heights of a collar lie in the low side. -/
theorem not_isCollar_plane_surface_low :
    ¬ IsSplittingSurfaceCollar (Manifold.Orientation.euclidean 2)
      ((Manifold.Orientation.euclidean 2).prod Manifold3.realLineOrientation)
      {q : EuclideanSpace ℝ (Fin 2) × ℝ | q.2 = 0} {q : EuclideanSpace ℝ (Fin 2) × ℝ | 0 ≤ q.2}
      id := fun h => by
  have := (h.mem_low_iff 0 (-1)).2 (by norm_num)
  simp at this

/-- A height change that is only once differentiable gives no collar. -/
theorem not_isCollar_rough :
    ¬ IsSplittingSurfaceCollar Manifold3.realLineOrientation
      (Manifold3.realLineOrientation.prod Manifold3.realLineOrientation)
      {q : ℝ × ℝ | q.2 ≤ 0} {q : ℝ × ℝ | 0 ≤ q.2}
      (Prod.map id fun t : ℝ => 2 * t + t * |t|) := fun h => by
  have hs : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun t : ℝ => ((0 : ℝ), t)) :=
    contMDiff_const.prodMk contMDiff_id
  have hk : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => 2 * t + t * |t|) :=
    contMDiff_snd.comp (h.isLocalDiffeomorph.contMDiff.comp hs)
  have hd := ((contDiff_infty_iff_deriv.1 (contMDiff_iff_contDiff.1 hk)).2.differentiable
    (by simp) 0)
  rw [show deriv (fun t : ℝ => 2 * t + t * |t|) = fun t => 2 + 2 * |t| from
    funext fun t => (Manifold3.IntegerModel.hasDerivAt_two_mul_add_mul_abs t).deriv] at hd
  refine not_differentiableAt_abs_zero ?_
  have := (hd.sub_const 2).const_mul (1 / 2 : ℝ)
  exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp)

end Plane

section Integers

open Manifold3 Manifold3.IntegerModel

attribute [local instance] IntegerModel.chartedSpace IntegerModel.isManifold

/-- The projection of `ℤ × ℝ` to the line is a local diffeomorphism with the right sides and
orientation, but it is not injective and so no collar. -/
theorem not_isCollar_snd :
    ¬ IsSplittingSurfaceCollar IntegerModel.orientation realLineOrientation (Iic (0 : ℝ))
      (Ici (0 : ℝ)) (Prod.snd : ℤ × ℝ → ℝ) := fun h => by
  have := h.injective (show ((0 : ℤ), (0 : ℝ)).2 = ((1 : ℤ), (0 : ℝ)).2 from rfl)
  simp at this

/-- A collar over nothing does not cover a surface that is not empty. -/
theorem not_isCollar_empty :
    ¬ IsSplittingSurfaceCollar (realLineOrientation.restrictOpens ⊥) realLineOrientation
      (univ : Set ℝ) univ (fun q : (⊥ : TopologicalSpace.Opens ℝ) × ℝ => q.2) := fun h => by
  obtain ⟨p, -⟩ := h.range_zero.symm.le (show (0 : ℝ) ∈ univ ∩ univ from ⟨trivial, trivial⟩)
  exact p.2

end Integers

end Export.SplittingSurfaceCollarSanity

end
