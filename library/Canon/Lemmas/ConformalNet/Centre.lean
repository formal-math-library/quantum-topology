import Canon.Lemmas.ConformalNet.ElementAlgebra
import Canon.Lemmas.ConformalNet.IntervalMaps
import Canon.Lemmas.VonNeumann.CentralDecomposition
import Mathlib.Topology.Separation.Connected

/-!
# The centres of a conformal net

Every embedding of a conformal net maps centres into centres, by strong additivity and locality.
If one centre is finite-dimensional, the map on centres depends on the two intervals only: an
orientation preserving self-embedding is joined to the identity by a path, along which a central
projection moves continuously in a finite set, and the vacuum sector axiom provides an orientation
reversing embedding that agrees with a preserving one on the centre.

## Main results

* `ConformalNet.Net.IsConformal.commute_map`: centres go to centres.
-/

open Filter Topology Set VonNeumannAlgebra
open scoped InnerProductSpace

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instElementsSemiring instElementsAlgebra

namespace Net

variable {A : Net} {I J K : Interval}

/-- The maps of a net send commuting elements to commuting elements. -/
theorem commute_map_map (A : Net) (f : Interval.Emb I J) {x y : (A.alg I).Elements}
    (h : Commute x y) : Commute (A.map f x) (A.map f y) := by
  show _ = _
  by_cases hf : f.IsPreserving
  · rw [← A.map_mul f hf, ← A.map_mul f hf, h.eq]
  · rw [← A.map_mul_rev f hf, ← A.map_mul_rev f hf, h.eq]

/-- The maps of a net send projections to projections. -/
theorem isStarProjection_map (A : Net) (f : Interval.Emb I J) {p : (A.alg I).Elements}
    (hp : IsStarProjection p) : IsStarProjection (A.map f p) := by
  refine ⟨?_, ?_⟩
  · show _ = _
    by_cases hf : f.IsPreserving
    · rw [← A.map_mul f hf, hp.isIdempotentElem.eq]
    · rw [← A.map_mul_rev f hf, hp.isIdempotentElem.eq]
  · rw [IsSelfAdjoint, ← A.map_star, hp.isSelfAdjoint.star_eq]

/-- The map of an affine bijection undoes that of the opposite one. -/
theorem map_affine_map_affine (A : Net) (x : (A.alg I).Elements) :
    A.map (Interval.affine J I) (A.map (Interval.affine I J) x) = x := by
  rw [← A.map_comp, Interval.affine_comp_affine_self, A.map_id]

/-- A central element goes to a central one along an affine bijection. -/
theorem commute_map_affine (A : Net) {z : (A.alg I).Elements} (hz : ∀ x, Commute z x)
    (y : (A.alg J).Elements) : Commute (A.map (Interval.affine I J) z) y := by
  rw [← map_affine_map_affine A (I := J) (J := I) y]
  exact A.commute_map_map _ (hz _)

namespace IsConformal

variable (hA : A.IsConformal)

include hA in
/-- An element commuting with the algebras of two subintervals that cover the interval is
central. -/
theorem commute_of_cover {f : Interval.Emb I K} {g : Interval.Emb J K}
    (hcov : f.range ∪ g.range = K.carrier) {w : (A.alg K).Elements}
    (hf : ∀ x, Commute w (A.map f x)) (hg : ∀ y, Commute w (A.map g y))
    (u : (A.alg K).Elements) : Commute w u := by
  set C := ofCommutant ({(w : (A.alg K).space →L[ℂ] (A.alg K).space)} :
    Set ((A.alg K).space →L[ℂ] (A.alg K).space))
  have hle : (A.alg K).alg ≤ C := by
    refine (hA.strongAdditivity f g hcov).2 ?_
    rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩) <;> refine mem_ofCommutant.2 ?_ <;> rintro v rfl
    · refine ⟨congrArg Subtype.val (hf x).eq, ?_⟩
      have h := hf (star x)
      rw [A.map_star] at h
      exact congrArg Subtype.val (commute_star_star.1 (by simpa using h) :
        Commute (star w) (A.map f x)).eq
    · refine ⟨congrArg Subtype.val (hg y).eq, ?_⟩
      have h := hg (star y)
      rw [A.map_star] at h
      exact congrArg Subtype.val (commute_star_star.1 (by simpa using h) :
        Commute (star w) (A.map g y)).eq
  exact Subtype.ext (mem_ofCommutant.1 (hle u.2) _ rfl).1

include hA in
/-- A central element goes to a central one along an embedding onto. -/
theorem commute_map_of_range_eq {f : Interval.Emb I J} (hf : f.range = J.carrier)
    {z : (A.alg I).Elements} (hz : ∀ x, Commute z x) (u : (A.alg J).Elements) :
    Commute (A.map f z) u :=
  hA.commute_of_cover (f := f) (g := f) (by rw [hf, union_self])
    (fun x => A.commute_map_map f (hz x)) (fun x => A.commute_map_map f (hz x)) u

include hA in
/-- A central element goes to a central one along an embedding whose image reaches an end. -/
theorem commute_map_of_range_eq_Icc {f : Interval.Emb I J} {c d : ℝ} (hcd : c < d)
    (hc : J.lo ≤ c) (hd : d ≤ J.hi) (hf : f.range = Icc c d) (hend : c = J.lo ∨ d = J.hi)
    {z : (A.alg I).Elements} (hz : ∀ x, Commute z x) (u : (A.alg J).Elements) :
    Commute (A.map f z) u := by
  rcases hend with rfl | rfl
  · rcases hd.eq_or_lt with rfl | hlt
    · exact hA.commute_map_of_range_eq hf hz u
    · set g : Interval.Emb (J.final hlt) J :=
        Interval.Emb.incl (hcd.le : J.lo ≤ d) (le_refl J.hi)
      have hg : g.range = Icc d J.hi := Interval.Emb.range_incl _ _
      refine hA.commute_of_cover (f := f) (g := g) ?_ (fun x => A.commute_map_map f (hz x))
        (fun y => hA.locality f g ?_ z y) u
      · rw [hf, hg, Icc_union_Icc_eq_Icc hcd.le hd]
        rfl
      · rw [hf, hg, interior_Icc, interior_Icc]
        exact Set.disjoint_left.2 fun _ h h' => lt_asymm h.2 h'.1
  · rcases hc.eq_or_lt with rfl | hlt
    · exact hA.commute_map_of_range_eq hf hz u
    · set g : Interval.Emb (J.initial hlt) J :=
        Interval.Emb.incl (le_refl J.lo) (hcd.le : c ≤ J.hi)
      have hg : g.range = Icc J.lo c := Interval.Emb.range_incl _ _
      refine hA.commute_of_cover (f := f) (g := g) ?_ (fun x => A.commute_map_map f (hz x))
        (fun y => hA.locality f g ?_ z y) u
      · rw [hf, hg, union_comm, Icc_union_Icc_eq_Icc hc hcd.le]
        rfl
      · rw [hf, hg, interior_Icc, interior_Icc]
        exact Set.disjoint_left.2 fun _ h h' => lt_asymm h.1 h'.2

include hA in
/-- **Every embedding maps the centre into the centre.** -/
theorem commute_map (f : Interval.Emb I J) {z : (A.alg I).Elements} (hz : ∀ x, Commute z x)
    (u : (A.alg J).Elements) : Commute (A.map f z) u := by
  obtain ⟨c, d, hc, hcd, hd, hf⟩ := f.range_eq_Icc
  let L : Interval := ⟨J.lo, d, hc.trans_lt hcd⟩
  have hfL : f.range ⊆ L.carrier := hf ▸ Icc_subset_Icc_left hc
  rw [← f.incl_comp_corestrict L hfL (le_refl J.lo) hd, A.map_comp]
  exact hA.commute_map_of_range_eq_Icc L.lt (le_refl J.lo) hd (Interval.Emb.range_incl _ _)
    (.inl rfl) (hA.commute_map_of_range_eq_Icc (J := L) hcd hc (le_refl d)
      ((Interval.Emb.range_corestrict f L hfL).trans hf) (.inr rfl) hz) u

/-- A central element of a net lies in the centre algebra. -/
theorem _root_.ConformalNet.Net.mem_centreAlgebra_of_commute {z : (A.alg I).Elements}
    (hz : ∀ x, Commute z x) :
    (z : (A.alg I).space →L[ℂ] (A.alg I).space) ∈ centreAlgebra (A.alg I).alg :=
  (mem_centreAlgebra _).2 ⟨z.2, mem_commutant_iff.2 fun g hg =>
    congrArg Subtype.val (hz ⟨g, hg⟩).eq.symm⟩

/-- An element of the centre algebra is central. -/
theorem _root_.ConformalNet.Net.commute_of_mem_centreAlgebra {z : (A.alg I).Elements}
    (hz : (z : (A.alg I).space →L[ℂ] (A.alg I).space) ∈ centreAlgebra (A.alg I).alg)
    (x : (A.alg I).Elements) : Commute z x :=
  Subtype.ext (mem_commutant_iff.1 ((mem_centreAlgebra _).1 hz).2 _ x.2).symm

attribute [local instance 10000] Algebra.toModule

variable {I₀ : Interval} [FiniteDimensional ℂ (centreAlgebra (A.alg I₀).alg).toStarSubalgebra]

variable (A I₀) in
/-- A finite-dimensional centre is spanned by finitely many minimal projections, and it has
finitely many projections. -/
theorem _root_.ConformalNet.Net.exists_minimal_central_projections :
    ∃ s : Finset (A.alg I₀).Elements,
      (∀ p ∈ s, IsStarProjection p ∧ p ≠ 0 ∧ (∀ x, Commute p x) ∧
        ∀ g : (A.alg I₀).Elements, (∀ x, Commute g x) → IsStarProjection g → p * g = g →
          g = 0 ∨ g = p) ∧
      (∀ p ∈ s, ∀ q ∈ s, p ≠ q → p * q = 0) ∧ ∑ p ∈ s, p = 1 ∧
      (∀ z : (A.alg I₀).Elements, (∀ x, Commute z x) →
        ∃ c : (A.alg I₀).Elements → ℂ, z = ∑ p ∈ s, c p • p) ∧
      {g : (A.alg I₀).Elements | (∀ x, Commute g x) ∧ IsStarProjection g}.Finite := by
  classical
  obtain ⟨s₀, hs₀, ho₀, hone₀, -⟩ := exists_minimal_projections_sum_eq_one
    (centreAlgebra (A.alg I₀).alg) _ (card_orthogonal_le_finrank (centreAlgebra (A.alg I₀).alg))
  have hsM : ∀ p ∈ s₀, p ∈ (A.alg I₀).alg := fun p hp =>
    ((mem_centreAlgebra _).1 (hs₀ p hp).1).1
  let toEl : s₀ → (A.alg I₀).Elements := fun p => ⟨p.1, hsM p.1 p.2⟩
  have hinj : Function.Injective toEl := fun p q h => Subtype.ext (congrArg Subtype.val h :)
  have hproj : ∀ {g : (A.alg I₀).Elements}, IsStarProjection g ↔
      IsStarProjection (g : (A.alg I₀).space →L[ℂ] (A.alg I₀).space) :=
    ⟨fun h => ⟨congrArg Subtype.val h.isIdempotentElem.eq,
      congrArg Subtype.val h.isSelfAdjoint.star_eq⟩,
      fun h => ⟨Subtype.ext h.isIdempotentElem.eq, Subtype.ext h.isSelfAdjoint.star_eq⟩⟩
  set s := Finset.univ.image toEl
  have hmem : ∀ p ∈ s, (p : (A.alg I₀).space →L[ℂ] (A.alg I₀).space) ∈ s₀ := fun p hp => by
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hp
    exact q.2
  have hone : ∑ p ∈ s, p = 1 := by
    refine Subtype.ext ?_
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_image hinj.injOn]
    exact (Finset.sum_coe_sort s₀ fun p => p).trans hone₀
  have hmin : ∀ p ∈ s, ∀ g : (A.alg I₀).Elements, (∀ x, Commute g x) → IsStarProjection g →
      p * g = g → g = 0 ∨ g = p := fun p hp g hg hgp hpg =>
    ((hs₀ _ (hmem p hp)).2.2.2 _ (mem_centreAlgebra_of_commute hg) (hproj.1 hgp)
      (congrArg Subtype.val hpg)).imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)
  have hspan : ∀ z : (A.alg I₀).Elements, (∀ x, Commute z x) →
      ∃ c : (A.alg I₀).Elements → ℂ, z = ∑ p ∈ s, c p • p := by
    intro z hz
    have h : ∀ p : (A.alg I₀).Elements, ∃ c : ℂ, p ∈ s → p * z = c • p := fun p => by
      by_cases hp : p ∈ s
      · obtain ⟨c, hc⟩ := exists_smul_eq_of_minimalProjection _ (hs₀ _ (hmem p hp)).2.1
          (hs₀ _ (hmem p hp)).1 (hs₀ _ (hmem p hp)).2.2.2 (mem_centreAlgebra_of_commute hz)
        refine ⟨c, fun _ => Subtype.ext ?_⟩
        show (p : (A.alg I₀).space →L[ℂ] (A.alg I₀).space) * z = c • _
        rw [← hc, mul_assoc, show (z : (A.alg I₀).space →L[ℂ] (A.alg I₀).space) * p = p * z from
          congrArg Subtype.val (hz p).eq, ← mul_assoc, (hs₀ _ (hmem p hp)).2.1.isIdempotentElem.eq]
      · exact ⟨0, fun h => absurd h hp⟩
    choose c hc using h
    refine ⟨c, ?_⟩
    rw [← Finset.sum_congr rfl hc, ← Finset.sum_mul, hone, one_mul]
  refine ⟨s, fun p hp => ⟨hproj.2 (hs₀ _ (hmem p hp)).2.1,
    fun h => (hs₀ _ (hmem p hp)).2.2.1 (congrArg Subtype.val h),
    commute_of_mem_centreAlgebra (hs₀ _ (hmem p hp)).1, hmin p hp⟩,
    fun p hp q hq hne => Subtype.ext (ho₀ _ (hmem p hp) _ (hmem q hq) fun h => hne (Subtype.ext h)),
    hone, hspan, ?_⟩
  refine Set.Finite.subset (s.powerset.finite_toSet.image fun t => ∑ p ∈ t, p) ?_
  rintro g ⟨hg, hgp⟩
  refine ⟨s.filter fun p => p * g = p, Finset.mem_coe.2
    (Finset.mem_powerset.2 (Finset.filter_subset _ _)), ?_⟩
  show ∑ p ∈ s.filter (fun p => p * g = p), p = g
  conv_rhs => rw [← one_mul g, ← hone, Finset.sum_mul]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpc := commute_of_mem_centreAlgebra (hs₀ _ (hmem p hp)).1
  have hpp : IsStarProjection p := hproj.2 (hs₀ _ (hmem p hp)).2.1
  split_ifs with h
  · exact h.symm
  · refine ((hmin p hp (p * g) (fun x => (hpc x).mul_left (hg x)) (hpp.mul hgp (hpc g))
      (by rw [← mul_assoc, hpp.isIdempotentElem.eq])).resolve_right h).symm

include hA in
/-- An orientation preserving self-embedding fixes the finite-dimensional centre. -/
theorem map_eq_self_of_isPreserving {g : Interval.Emb I₀ I₀} (hg : g.IsPreserving)
    {z : (A.alg I₀).Elements} (hz : ∀ x, Commute z x) : A.map g z = z := by
  classical
  obtain ⟨s, hs, -, -, hspan, hfin⟩ := A.exists_minimal_central_projections I₀
  suffices key : ∀ p ∈ s, A.map g p = p by
    obtain ⟨c, rfl⟩ := hspan z hz
    rw [map_sum]
    exact Finset.sum_congr rfl fun p hp => by rw [map_smul, key p hp]
  intro p hp
  obtain ⟨γ, h0, h1, hγ⟩ := g.exists_homotopy hg
  refine Subtype.ext (ContinuousLinearMap.ext fun η => ext_inner_left ℂ fun ξ => ?_)
  set ψ : Icc (0 : ℝ) 1 → ℂ :=
    fun t => ⟪ξ, ((A.map (γ t) p : (A.alg I₀).Elements) :
      (A.alg I₀).space →L[ℂ] (A.alg I₀).space) η⟫_ℂ
  have hp1 : ‖(p : (A.alg I₀).space →L[ℂ] (A.alg I₀).space)‖ ≤ 1 :=
    IsStarProjection.norm_le _ ⟨congrArg Subtype.val (hs p hp).1.isIdempotentElem.eq,
      congrArg Subtype.val (hs p hp).1.isSelfAdjoint.star_eq⟩
  have hcont : Continuous ψ := by
    refine continuous_iff_seqContinuous.2 fun u t hu => ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hA.continuous _ _ (hγ u t hu) ξ η (ε / 2) (half_pos hε)] with n hn
    rw [dist_eq_norm]
    exact (hn p hp1).trans_lt (half_lt_self hε)
  have hrange : (Set.range ψ).Finite :=
    (hfin.image fun q : (A.alg I₀).Elements =>
      ⟪ξ, (q : (A.alg I₀).space →L[ℂ] (A.alg I₀).space) η⟫_ℂ).subset
      (range_subset_iff.2 fun t => ⟨_, ⟨hA.commute_map (γ t) (hs p hp).2.2.1,
        A.isStarProjection_map (γ t) (hs p hp).1⟩, rfl⟩)
  have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have hsub : (Set.range ψ).Subsingleton := Set.not_nontrivial_iff.1 fun hnt =>
    ((isPreconnected_range hcont).infinite_of_nontrivial hnt) hrange
  have h := hsub (mem_range_self ⟨1, by norm_num⟩) (mem_range_self ⟨0, by norm_num⟩)
  simp only [ψ, h0, h1, A.map_id] at h
  exact h

include hA in
/-- All orientation preserving embeddings agree on a finite-dimensional centre. -/
theorem map_eq_map_affine_of_isPreserving {f : Interval.Emb I J} (hf : f.IsPreserving)
    {z : (A.alg I₀).Elements} (hz : ∀ x, Commute z x) :
    A.map f (A.map (Interval.affine I₀ I) z) = A.map (Interval.affine I₀ J) z := by
  have hg : ((Interval.affine J I₀).comp (f.comp (Interval.affine I₀ I))).IsPreserving :=
    (Interval.isPreserving_affine J I₀).comp (hf.comp (Interval.isPreserving_affine I₀ I))
  have h := congrArg (A.map (Interval.affine I₀ J)) (hA.map_eq_self_of_isPreserving hg hz)
  rwa [A.map_comp, map_affine_map_affine, A.map_comp] at h

include hA in
/-- Some orientation reversing self-embedding fixes the finite-dimensional centre: the vacuum
sector axiom identifies an interval and its mirror image on the centre of the double. -/
theorem exists_not_isPreserving_map_eq :
    ∃ g : Interval.Emb I₀ I₀, ¬ g.IsPreserving ∧
      ∀ z : (A.alg I₀).Elements, (∀ x, Commute z x) → A.map g z = z := by
  set I : Interval := ⟨-1, 1, by norm_num⟩
  have h : I.lo < 0 := by norm_num [I]
  have h' : (0 : ℝ) < I.hi := by norm_num [I]
  set J := I.initial h
  set D := J.doubleLo
  set j : Interval.Emb J I := Interval.Emb.incl (le_refl I.lo) h'.le
  set σ : Interval.Emb J D :=
    Interval.Emb.incl (by simp only [D, J, Interval.doubleLo, Interval.initial]; linarith)
      (le_refl (0 : ℝ))
  set τ : Interval.Emb J D := J.reflectLo
  obtain ⟨S, Φ, -, hΦσ, hΦτ⟩ := hA.vacuumSectorLo I h h'
  have hτ : ¬ τ.IsPreserving := Interval.Emb.not_isPreserving_reflectLo J
  refine ⟨(Interval.affine D I₀).comp (τ.comp (Interval.affine I₀ J)), ?_, fun z hz => ?_⟩
  · rw [Interval.Emb.isPreserving_comp, Interval.Emb.isPreserving_comp]
    simp [Interval.isPreserving_affine, hτ]
  set zJ := A.map (Interval.affine I₀ J) z
  have hzJ : ∀ x, Commute zJ x := A.commute_map_affine hz
  -- the central element of the mirror image comes from the interval itself
  obtain ⟨w, hw, hwz⟩ : ∃ w, (∀ x, Commute w x) ∧ A.map σ w = A.map τ zJ := by
    have hc : ∀ u, Commute (A.map (Interval.affine D I₀) (A.map τ zJ)) u :=
      A.commute_map_affine (hA.commute_map τ hzJ)
    refine ⟨A.map (Interval.affine I₀ J) (A.map (Interval.affine D I₀) (A.map τ zJ)),
      A.commute_map_affine hc, ?_⟩
    rw [hA.map_eq_map_affine_of_isPreserving (f := σ) (Interval.Emb.isPreserving_incl _ _) hc,
      map_affine_map_affine]
  have hright : ∀ x : (A.alg J).Elements, (∀ u, Commute x u) →
      (S.right (A.map j x)).unop = S.rep (A.map j x) := fun x hx =>
    S.right_of_mem_center _ (mem_commutant_iff.2 fun g hg =>
      congrArg Subtype.val (hA.commute_map j hx ⟨g, hg⟩).eq.symm)
  have hwz' : w = zJ := by
    apply A.map_injective j
    apply S.rep_injective
    rw [← hright zJ hzJ]
    exact (hΦσ w).symm.trans ((congrArg Φ hwz).trans (hΦτ zJ))
  rw [hwz'] at hwz
  rw [A.map_comp, A.map_comp]
  show A.map (Interval.affine D I₀) (A.map τ zJ) = z
  rw [← hwz, hA.map_eq_map_affine_of_isPreserving (f := σ) (Interval.Emb.isPreserving_incl _ _) hz,
    map_affine_map_affine]

include hA in
/-- **All embeddings agree on a finite-dimensional centre.** -/
theorem map_map_affine (f : Interval.Emb I J) {z : (A.alg I₀).Elements}
    (hz : ∀ x, Commute z x) :
    A.map f (A.map (Interval.affine I₀ I) z) = A.map (Interval.affine I₀ J) z := by
  by_cases hf : f.IsPreserving
  · exact hA.map_eq_map_affine_of_isPreserving hf hz
  · obtain ⟨g, hg, hgz⟩ := hA.exists_not_isPreserving_map_eq (I₀ := I₀)
    have hcomp : ((Interval.affine J I₀).comp
        (f.comp ((Interval.affine I₀ I).comp g))).IsPreserving := by
      simp only [Interval.Emb.isPreserving_comp]
      simp [Interval.isPreserving_affine, hg, hf]
    have h := congrArg (A.map (Interval.affine I₀ J)) (hA.map_eq_self_of_isPreserving hcomp hz)
    rwa [A.map_comp, map_affine_map_affine, A.map_comp, A.map_comp, hgz z hz] at h

end IsConformal

end Net

end ConformalNet
