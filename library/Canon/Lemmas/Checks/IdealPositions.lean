/-
Which triangulations of a cusp compactification have non-degenerate ideal simplices.
-/
import Canon.Hyperbolic.BlochInvariant
import Canon.Lemmas.Checks.ChernSimonsMetric.FiniteVolume
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.VertexMap
import Canon.Lemmas.Hyperbolic.CompactificationVolume
import Canon.Lemmas.Hyperbolic.IdealLifts
import Canon.Lemmas.Hyperbolic.Reflection.PlanesAtPoint
import Canon.Lemmas.Hyperbolic.SiteCells.ParabolicCentres
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Homotopy.Lifting

/-!
# Admissible data exist

To give ideal simplices to a triangulation of the end compactification of a hyperbolic 3-manifold,
one lifts it to hyperbolic space and moves the vertices that are not at cusps to the sphere at
infinity, in an equivariant fashion, so that the four vertices of every simplex become distinct.
This can be done exactly when the four vertices of every lifted simplex are distinct before they are
moved.

## Main result

* `Checks.AdmissibleData.exists_admissibleData_iff`: a triangulation belongs to admissible data
  exactly when its lifted simplices have four distinct vertices.
-/

open Filter Set Topology Hyperbolic
open FiniteTypeFoundations (IsTorsionFreeKleinian)
open scoped MatrixGroups OnePoint

namespace Checks.AdmissibleData

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- A torsion-free Kleinian group is countable. -/
theorem countable (hΓ : IsTorsionFreeKleinian Γ) : Countable Γ :=
  have : Nonempty UpperHalfSpace := ⟨UpperHalfSpace.mk 0 1 one_pos⟩
  countable_of_finite_closedBall (G := Γ) fun c r =>
    ((hΓ.properlyDiscontinuous c r).preimage Subtype.val_injective.injOn).subset
      fun g hg => ⟨g.2, hg⟩

/-- There are infinitely many points at infinity that only the identity fixes and that lie in
different orbits. -/
theorem exists_free_points (hΓ : IsTorsionFreeKleinian Γ) : ∃ z : ℕ → OnePoint ℂ,
    ∀ m n, ∀ g : SL(2, ℂ), moebius g ∈ Γ → moebiusAtInfinity g (z m) = z n →
      m = n ∧ moebius g = 1 := by
  have := countable hΓ
  choose A hA using fun γ : Γ => hΓ.le_range γ.2
  have key : ∀ g : SL(2, ℂ), ∀ hg : moebius g ∈ Γ, ∀ p,
      moebiusAtInfinity g p = moebiusAtInfinity (A ⟨_, hg⟩) p := fun g hg p =>
    SiteCells.moebiusAtInfinity_eq_of_moebius_eq (hA ⟨_, hg⟩).symm p
  obtain ⟨z, hz, hz'⟩ := exists_seq_of_forall_finset_exists
    (fun p => ∀ g : SL(2, ℂ), moebius g ∈ Γ → moebiusAtInfinity g p = p → moebius g = 1)
    (fun p q => ∀ g : SL(2, ℂ), moebius g ∈ Γ → moebiusAtInfinity g p ≠ q) fun s _ => by
      have h₁ : (⋃ γ ∈ {γ : Γ | moebius (A γ) ≠ 1},
          {p | moebiusAtInfinity (A γ) p = p}).Countable :=
        (Set.to_countable _).biUnion fun γ hγ => (finite_setOf_fixed hγ).countable
      have h₂ : (⋃ x ∈ s, range fun γ : Γ => moebiusAtInfinity (A γ) x).Countable :=
        s.countable_toSet.biUnion fun x _ => countable_range _
      obtain ⟨y, hy⟩ : (((⋃ γ ∈ {γ : Γ | moebius (A γ) ≠ 1},
          {p | moebiusAtInfinity (A γ) p = p}) ∪
            ⋃ x ∈ s, range fun γ : Γ => moebiusAtInfinity (A γ) x)ᶜ).Nonempty := by
        rw [nonempty_compl]
        intro h
        have : Uncountable ℂ := Cardinal.aleph0_lt_mk_iff.1 (by simp [Cardinal.aleph0_lt_continuum])
        have : Uncountable (OnePoint ℂ) := OnePoint.coe_injective.uncountable
        exact not_countable_univ (h ▸ h₁.union h₂)
      refine ⟨y, fun g hg h => ?_, fun x hx g hg h => hy (Or.inr ?_)⟩
      · by_contra hne
        refine hy (Or.inl (mem_biUnion (x := ⟨_, hg⟩) ?_ ?_))
        · rw [mem_ofPred_eq, hA]
          exact hne
        · rw [mem_ofPred_eq, ← key, h]
      · exact mem_biUnion hx ⟨⟨_, hg⟩, by rw [← h, key g hg]⟩
  refine ⟨z, fun m n g hg h => ?_⟩
  obtain hmn | rfl | hmn := lt_trichotomy m n
  · exact (hz' m n hmn g hg h).elim
  · exact ⟨rfl, hz m g hg h⟩
  · refine (hz' n m hmn g⁻¹ ?_ ?_).elim
    · rw [map_inv]
      exact Γ.inv_mem hg
    · rw [← h, moebiusAtInfinity_inv_apply]

/-- The complete hyperbolic structure of the orbit space of a torsion-free Kleinian group. -/
noncomputable def model (hΓ : IsTorsionFreeKleinian Γ) :
    CompleteStructure (MulAction.orbitRel.Quotient Γ UpperHalfSpace) :=
  ⟨Γ, hΓ.free, hΓ.properlyDiscontinuous, Homeomorph.refl _⟩

/-- A map of the tetrahedron without its corners to `H³/Γ` lifts to hyperbolic space. -/
theorem exists_continuousOn_lift (hΓ : IsTorsionFreeKleinian Γ)
    (F : C(stdSimplex ℝ (Fin 4), CuspCompactification Γ))
    (hF : ∀ x, (∀ i, x ≠ stdSimplex.vertex i) →
      ∃ p, F x = CuspCompactification.mk (CuspidalHalfSpace.ofPoint p)) :
    ∃ L : stdSimplex ℝ (Fin 4) → UpperHalfSpace,
      ContinuousOn L {x | ∀ i, x ≠ stdSimplex.vertex i} ∧ ∀ x, (∀ i, x ≠ stdSimplex.vertex i) →
        CuspCompactification.mk (CuspidalHalfSpace.ofPoint (L x)) = F x := by
  classical
  have hS : (model hΓ).IsOriented := hΓ.le_range
  let U : Set (Fin 4 → ℝ) := stdSimplex ℝ (Fin 4) ∩ ⋂ i, {y | y i < 1}
  have hU : Convex ℝ U := (convex_stdSimplex ℝ _).inter <|
    convex_iInter fun i x hx y hy s t hs ht hst =>
      convex_Iio (1 : ℝ) (show x i ∈ Iio 1 from hx) (show y i ∈ Iio 1 from hy) hs ht hst
  have hUx (x : stdSimplex ℝ (Fin 4)) : x.1 ∈ U ↔ ∀ i, x ≠ stdSimplex.vertex i := by
    rw [stdSimplex.ne_vertex_iff]
    exact (and_iff_right x.2).trans mem_iInter
  let x₀ : U := ⟨fun _ => 1 / 4, ⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_four]⟩,
    mem_iInter.2 fun _ => show (1 / 4 : ℝ) < 1 by norm_num⟩
  have : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  have : ContractibleSpace U := hU.contractibleSpace ⟨_, x₀.2⟩
  have hmem (x : U) : ∃ y, (model hΓ).toCompactification y = F ⟨x.1, x.2.1⟩ := by
    obtain ⟨p, hp⟩ := hF ⟨x.1, x.2.1⟩ ((hUx _).1 x.2)
    exact ⟨_, ((model hΓ).toCompactification_proj p).trans hp.symm⟩
  choose f hf using hmem
  obtain ⟨p₀, hp₀⟩ := (model hΓ).proj_surj (f x₀)
  obtain ⟨ψ, ⟨-, hψ⟩, -⟩ := (model hΓ).proj_isCoveringMap.existsUnique_continuousMap_lifts
    ⟨f, ((model hΓ).isOpenEmbedding_toCompactification hS).isInducing.continuous_iff.2
      ((F.continuous.comp (continuous_subtype_val.subtype_mk fun x : U => x.2.1)).congr
        fun x => (hf x).symm)⟩ x₀ p₀ hp₀
  refine ⟨fun x => if hx : x.1 ∈ U then ψ ⟨x.1, hx⟩ else p₀, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (ψ.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
      fun x : {x : stdSimplex ℝ (Fin 4) | ∀ i, x ≠ stdSimplex.vertex i} =>
        (hUx x).2 x.2)).congr fun x => by simp [(hUx x.1).2 x.2]
  · have e := (model hΓ).toCompactification_proj (ψ ⟨x.1, (hUx x).2 hx⟩)
    rw [show (model hΓ).proj (ψ _) = f _ from congrFun hψ ⟨x.1, (hUx x).2 hx⟩, hf] at e
    exact (congrArg (fun y => CuspCompactification.mk (CuspidalHalfSpace.ofPoint y))
      (dif_pos ((hUx x).2 hx))).trans e.symm

/-- **Lifts of tetrahedra.** A map of a tetrahedron to a compact cusp compactification that takes
at most its corners to the added points lifts to hyperbolic space with the parabolic fixed
points. -/
theorem exists_lift (hΓ : IsTorsionFreeKleinian Γ) [CompactSpace (CuspCompactification Γ)]
    (F : C(stdSimplex ℝ (Fin 4), CuspCompactification Γ))
    (hF : ∀ x, (∀ i, x ≠ stdSimplex.vertex i) →
      ∃ p, F x = CuspCompactification.mk (CuspidalHalfSpace.ofPoint p)) :
    ∃ L : C(stdSimplex ℝ (Fin 4), CuspidalHalfSpace Γ),
      ∀ x, CuspCompactification.mk (L x) = F x := by
  classical
  have hS : (model hΓ).IsOriented := hΓ.le_range
  have : CompactSpace (CuspCompactification (model hΓ).Γ) := ‹_›
  obtain ⟨k, m, l, g, a, b, h⟩ := ChernSimonsMetric.exists_isCuspCoordinates hS
    ((model hΓ).volume_lt_top_of_compactSpace_cuspCompactification hS).ne
  obtain ⟨ψ, hψ, hψF⟩ := exists_continuousOn_lift hΓ F hF
  have hz (i : Fin 4) : ∃ z : CuspidalHalfSpace Γ,
      CuspCompactification.mk z = F (stdSimplex.vertex i) ∧
      Tendsto (fun x => CuspidalHalfSpace.ofPoint (ψ x)) (𝓝[≠] stdSimplex.vertex i) (𝓝 z) := by
    obtain ⟨y, hy⟩ := CuspCompactification.surjective_mk (F (stdSimplex.vertex i))
    rw [← hy]
    have ht : Tendsto (fun x => CuspCompactification.mk (CuspidalHalfSpace.ofPoint (Γ := Γ) (ψ x)))
        (𝓝[≠] stdSimplex.vertex i) (𝓝 (CuspCompactification.mk y)) := by
      rw [hy]
      refine (F.continuous.continuousAt.mono_left nhdsWithin_le_nhds).congr' ?_
      exact (stdSimplex.eventually_ne_vertex i).mono fun x hx => (hψF x hx).symm
    exact h.exists_tendsto_ofPoint hS hψ ht
  choose z hzF hz using hz
  let L (x : stdSimplex ℝ (Fin 4)) : CuspidalHalfSpace Γ :=
    if hx : ∃ i, x = stdSimplex.vertex i then z hx.choose else CuspidalHalfSpace.ofPoint (ψ x)
  have hLv (i : Fin 4) : L (stdSimplex.vertex i) = z i := by
    have hx : ∃ j, (stdSimplex.vertex i : stdSimplex ℝ (Fin 4)) = stdSimplex.vertex j := ⟨i, rfl⟩
    rw [show L (stdSimplex.vertex i) = _ from dif_pos hx,
      stdSimplex.vertex_injective hx.choose_spec.symm]
  have hLx (x) (hx : ∀ i, x ≠ stdSimplex.vertex i) : L x = CuspidalHalfSpace.ofPoint (ψ x) :=
    dif_neg (by simpa using hx)
  refine ⟨⟨L, continuous_iff_continuousAt.2 fun x => ?_⟩, fun x => ?_⟩
  · by_cases hx : ∀ i, x ≠ stdSimplex.vertex i
    · have ho := stdSimplex.isOpen_ne_vertex.mem_nhds hx
      exact (CuspidalHalfSpace.isOpenEmbedding_ofPoint.continuous.continuousAt.comp
        (hψ.continuousAt ho)).congr (eventually_of_mem ho fun y hy => (hLx y hy).symm)
    · push Not at hx
      obtain ⟨i, rfl⟩ := hx
      refine continuousAt_iff_punctured_nhds.2 ((hLv i).symm ▸ (hz i).congr' ?_)
      exact (stdSimplex.eventually_ne_vertex i).mono fun y hy => (hLx y hy).symm
  · by_cases hx : ∀ i, x ≠ stdSimplex.vertex i
    · exact (congrArg _ (hLx x hx)).trans (hψF x hx)
    · push Not at hx
      obtain ⟨i, rfl⟩ := hx
      exact (congrArg _ (hLv i)).trans (hzF i)

/-- A corner whose lift goes to a parabolic fixed point has it as its point at infinity. -/
theorem point_eq_of_tendsto {K : OrderedGluing} {f : K.Space → CuspCompactification Γ}
    (D : IdealizationData Γ K f) (t : Fin K.numTet) (i : Fin 4)
    {p : {p : OnePoint ℂ // IsParabolicFixedPoint Γ p}}
    (h : Tendsto (fun x => CuspidalHalfSpace.ofPoint (D.lift t x)) (𝓝[≠] stdSimplex.vertex i)
      (𝓝 (CuspidalHalfSpace.ofCusp p))) : D.point t i = p.1 := by
  have h := CuspidalHalfSpace.tendsto_idealNhds h
  rcases D.tendsto_lift t i with h' | ⟨q, h'⟩
  · exact eq_of_tendsto_idealNhds h' h
  · have hc : Continuous fun p : UpperHalfSpace => (((p.z, p.t) : ℂ × ℝ) : OnePoint (ℂ × ℝ)) :=
      OnePoint.continuous_coe.comp continuous_subtype_val
    have e := tendsto_nhds_unique ((hc.tendsto q).comp h') (tendsto_comap_iff.1 h)
    generalize p.1 = w at e
    induction w using OnePoint.rec with
    | infty => exact (OnePoint.coe_ne_infty _ e).elim
    | coe b => exact (q.t_pos.ne' (congrArg Prod.snd (OnePoint.coe_injective e))).elim

/-- In an idealization of a triangulation of the cusp compactification the corners of a lifted
tetrahedron are distinct. -/
theorem injective_vertex (hΓ : IsTorsionFreeKleinian Γ) {K : OrderedGluing}
    {f : K.Space ≃ₜ CuspCompactification Γ} (D : IdealizationData Γ K f)
    (L : Fin K.numTet → C(stdSimplex ℝ (Fin 4), CuspidalHalfSpace Γ))
    (hL : ∀ t x, CuspCompactification.mk (L t x) = f (K.toSpace t x)) (t : Fin K.numTet) :
    Function.Injective fun i => L t (stdSimplex.vertex i) := by
  have hp (t x) (hx : ∀ i, x ≠ stdSimplex.vertex i) : L t x ∈ range CuspidalHalfSpace.ofPoint := by
    rcases h : L t x with q | q
    · exact ⟨q, rfl⟩
    · exact (CuspCompactification.mk_ofCusp_ne_mk_ofPoint _ _ ((congrArg _ h).symm.trans
        ((hL t x).trans (D.lift_spec t x hx).symm))).elim
  have hg (t) : ∃ (g : SL(2, ℂ)) (hg : moebius g ∈ Γ), ∀ x, (∀ i, x ≠ stdSimplex.vertex i) →
      CuspidalHalfSpace.translate g hg (L t x) = CuspidalHalfSpace.ofPoint (D.lift t x) := by
    obtain ⟨⟨γ, hγ⟩, h⟩ := (model hΓ).exists_smul_eqOn (stdSimplex.isPreconnected_ne_vertex 4)
      (p := fun x => (L t x).toPoint) (q := D.lift t)
      (CuspidalHalfSpace.isOpenEmbedding_ofPoint.isInducing.continuousOn_iff.2
        ((L t).continuous.continuousOn.congr fun x hx =>
          CuspidalHalfSpace.ofPoint_toPoint (hp t x hx))) (D.continuousOn_lift t) fun x hx => by
      obtain ⟨γ, hγ, e⟩ := (CuspCompactification.mk_ofPoint_eq_mk_ofPoint_iff _ _).1
        (((congrArg _ (CuspidalHalfSpace.ofPoint_toPoint (hp t x hx))).trans (hL t x)).trans
          (D.lift_spec t x hx).symm)
      exact ((model hΓ).proj_apply_of_mem hγ _).symm.trans (congrArg (model hΓ).proj e)
    obtain ⟨g, rfl⟩ := hΓ.le_range hγ
    have hg : moebius g ∈ Γ := hγ
    refine ⟨g, hg, fun x hx => ?_⟩
    rw [← CuspidalHalfSpace.ofPoint_toPoint (hp t x hx), CuspidalHalfSpace.translate_ofPoint]
    exact congrArg _ (h x hx)
  choose g hg hgL using hg
  let L' (t) : C(stdSimplex ℝ (Fin 4), CuspidalHalfSpace Γ) :=
    (CuspidalHalfSpace.translate (g t) (hg t)).comp (L t)
  have hlim (i) : Tendsto (fun x => CuspidalHalfSpace.ofPoint (D.lift t x))
      (𝓝[≠] stdSimplex.vertex i) (𝓝 (L' t (stdSimplex.vertex i))) := by
    refine ((L' t).continuous.continuousAt.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [stdSimplex.eventually_ne_vertex i] with x hx using hgL t x hx
  intro i j h
  have hij : L' t (stdSimplex.vertex i) = L' t (stdSimplex.vertex j) :=
    congrArg (CuspidalHalfSpace.translate (g t) (hg t)) h
  have hi := hlim i
  have hj := hlim j
  obtain ⟨k, hk, h₁, h₂⟩ := D.exists_translate_vertex_eq (L := L') hgL
    (f.injective ((hL t _).symm.trans ((congrArg _ h).trans (hL t _))))
  refine D.distinct t ?_
  change CuspidalHalfSpace.translate k hk (L' t (stdSimplex.vertex i)) =
    L' t (stdSimplex.vertex j) at h₁
  rw [← hij] at h₁ hj
  generalize L' t (stdSimplex.vertex i) = q at h₁ hi hj
  rcases q with q | q
  · have h₃ : moebius k = moebius 1 := by
      rw [map_one]
      exact hΓ.free _ hk q (Sum.inl_injective h₁)
    rw [← h₂, SiteCells.moebiusAtInfinity_eq_of_moebius_eq h₃, moebiusAtInfinity_one]
  · exact (point_eq_of_tendsto D t i hi).trans (point_eq_of_tendsto D t j hj).symm

/-- **A triangulation of the cusp compactification can be made ideal exactly when the four vertices
of every lifted simplex are distinct.** -/
theorem exists_admissibleData_iff (hΓ : IsTorsionFreeKleinian Γ) {K : OrderedGluing}
    (f : K.Space ≃ₜ CuspCompactification Γ)
    (hf : ∀ (t : Fin K.numTet) (x : stdSimplex ℝ (Fin 4)), (∀ i, x ≠ stdSimplex.vertex i) →
      ∃ p, f (K.toSpace t x) = CuspCompactification.mk (CuspidalHalfSpace.ofPoint p)) :
    (∃ D : AdmissibleData Γ,
        (⟨D.gluing, D.homeo⟩ : Σ K : OrderedGluing, K.Space ≃ₜ CuspCompactification Γ) = ⟨K, f⟩) ↔
      ∀ (t : Fin K.numTet) (L : C(stdSimplex ℝ (Fin 4), CuspidalHalfSpace Γ)),
        (∀ x, CuspCompactification.mk (L x) = f (K.toSpace t x)) →
          Function.Injective fun i => L (stdSimplex.vertex i) := by
  classical
  have : CompactSpace K.Space := inferInstanceAs (CompactSpace (Quot _))
  have := f.compactSpace
  have hL (t : Fin K.numTet) : ∃ L : C(stdSimplex ℝ (Fin 4), CuspidalHalfSpace Γ),
      ∀ x, CuspCompactification.mk (L x) = f (K.toSpace t x) :=
    exists_lift hΓ ⟨fun x => f (K.toSpace t x), f.continuous.comp
      (continuous_quot_mk.comp (Continuous.prodMk_right t))⟩ (hf t)
  constructor
  · rintro ⟨⟨K', f', D⟩, h⟩
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl := eq_of_heq h
    intro t L ht
    choose L₀ hL₀ using hL
    have key := injective_vertex hΓ D (Function.update L₀ t L) (fun s x => by
      obtain rfl | hs := eq_or_ne s t
      · rw [Function.update_self]
        exact ht x
      · rw [Function.update_of_ne hs]
        exact hL₀ s x) t
    rwa [Function.update_self] at key
  · intro hne
    choose L hL using hL
    obtain ⟨z, hz⟩ := exists_free_points hΓ
    obtain ⟨num, hnum⟩ := Set.countable_iff_exists_injOn.1
      (countable_range fun a : Fin K.numTet × Fin 4 => K.toSpace a.1 (stdSimplex.vertex a.2))
    let r : UpperHalfSpace → UpperHalfSpace := fun x =>
      (Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace) x).out
    have hr : ∀ x, ∃ g : SL(2, ℂ), moebius g ∈ Γ ∧ moebius g (r x) = x := fun x => by
      obtain ⟨γ, hγ⟩ : (MulAction.orbitRel Γ UpperHalfSpace) x (r x) :=
        (MulAction.orbitRel Γ UpperHalfSpace).symm' (Quotient.exact (Quotient.out_eq _))
      obtain ⟨g, hg⟩ := hΓ.le_range γ.2
      exact ⟨g, hg ▸ γ.2, by rw [hg]; exact hγ⟩
    choose g hg hgr using hr
    have hrk : ∀ γ ∈ Γ, ∀ x, r (γ x) = r x := fun γ hγ x => congrArg Quotient.out (Quotient.sound
      (show (MulAction.orbitRel Γ UpperHalfSpace) (γ x) x from ⟨⟨_, hγ⟩, rfl⟩))
    let ψ : K.Space → UpperHalfSpace → OnePoint ℂ := fun v x => moebiusAtInfinity (g x) (z (num v))
    have hψ : ∀ k : SL(2, ℂ), moebius k ∈ Γ → ∀ v x,
        ψ v (moebius k x) = moebiusAtInfinity k (ψ v x) := fun k hk v x => by
      have e : moebius (g (moebius k x)) = moebius (k * g x) := by
        have h1 : moebius ((k * g x)⁻¹ * g (moebius k x)) = 1 := by
          refine hΓ.free _ ?_ (r x) ?_
          · rw [map_mul, map_inv, map_mul]
            exact Γ.mul_mem (Γ.inv_mem (Γ.mul_mem hk (hg x))) (hg _)
          · rw [map_mul, map_inv, IsometryEquiv.mul_apply]
            conv_lhs => rw [show moebius (g (moebius k x)) (r x) = moebius k x from
              hrk _ hk x ▸ hgr _]
            refine (moebius (k * g x)).injective ?_
            rw [IsometryEquiv.apply_inv_self, map_mul, IsometryEquiv.mul_apply, hgr]
        rw [map_mul, map_inv, inv_mul_eq_one] at h1
        exact h1.symm
      show moebiusAtInfinity _ _ = moebiusAtInfinity _ (moebiusAtInfinity _ _)
      rw [SiteCells.moebiusAtInfinity_eq_of_moebius_eq e, moebiusAtInfinity_mul]
    -- a moved vertex is no parabolic fixed point
    have hcusp : ∀ v x p, IsParabolicFixedPoint Γ p → ψ v x ≠ p := by
      rintro v x _ ⟨A, hA, hpar, hfix⟩ rfl
      have h1 : moebius ((g x)⁻¹ * A * g x) = 1 := (hz (num v) (num v) _ (by
        rw [map_mul, map_mul, map_inv]
        exact Γ.mul_mem (Γ.mul_mem (Γ.inv_mem (hg x)) hA) (hg x)) (by
        rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul, show moebiusAtInfinity A _ = _ from hfix,
          moebiusAtInfinity_inv_apply])).2
      have h2 : moebius A = 1 := by
        rw [map_mul, map_mul, map_inv, mul_assoc, inv_mul_eq_one] at h1
        exact mul_eq_right.1 h1.symm
      rcases (moebius_eq_one_iff A).1 h2 with rfl | rfl
      · exact hpar.1 ⟨1, by simp⟩
      · exact hpar.1 ⟨-1, by rw [map_neg, map_one]; rfl⟩
    have hp (t x) (hx : ∀ i, x ≠ stdSimplex.vertex i) :
        L t x ∈ range CuspidalHalfSpace.ofPoint := by
      obtain ⟨p, hp⟩ := hf t x hx
      rcases h : L t x with q | q
      · exact ⟨q, rfl⟩
      · exact (CuspCompactification.mk_ofCusp_ne_mk_ofPoint _ _ ((congrArg _ h).symm.trans
          ((hL t x).trans hp))).elim
    refine ⟨⟨K, f, IdealizationData.ofVertexMap (S := model hΓ) hΓ.le_range L hL hp ψ hψ
      fun t i j hij => hne t (L t) (hL t) ?_⟩, rfl⟩
    have hi := hL t (stdSimplex.vertex i)
    have hj := hL t (stdSimplex.vertex j)
    change CuspidalHalfSpace.idealPoint (Γ := Γ) (ψ _) (L t (stdSimplex.vertex i)) =
      CuspidalHalfSpace.idealPoint (Γ := Γ) (ψ _) (L t (stdSimplex.vertex j)) at hij
    show L t (stdSimplex.vertex i) = L t (stdSimplex.vertex j)
    rcases hx : L t (stdSimplex.vertex i) with x | p <;>
      rcases hy : L t (stdSimplex.vertex j) with y | q <;>
      rw [hx, hy] at hij
    · have hij : moebiusAtInfinity (g x) _ = moebiusAtInfinity (g y) _ := hij
      obtain ⟨h1, h2⟩ := hz _ _ ((g y)⁻¹ * g x) (by
        rw [map_mul, map_inv]
        exact Γ.mul_mem (Γ.inv_mem (hg y)) (hg x)) (by
        rw [moebiusAtInfinity_mul, hij, moebiusAtInfinity_inv_apply])
      have hv := hnum ⟨(t, i), rfl⟩ ⟨(t, j), rfl⟩ h1
      rw [← show K.toSpace t (stdSimplex.vertex i) = K.toSpace t (stdSimplex.vertex j) from hv,
        ← hi, hx, hy] at hj
      obtain ⟨γ, hγ, rfl⟩ := (CuspCompactification.mk_ofPoint_eq_mk_ofPoint_iff y x).1 hj
      rw [map_mul, map_inv, inv_mul_eq_one] at h2
      have : γ y = y := by
        rw [← hgr (γ y), hrk γ hγ, ← h2, hgr]
      rw [this]
    · exact (hcusp _ _ _ q.2 hij).elim
    · exact (hcusp _ _ _ p.2 hij.symm).elim
    · exact congrArg Sum.inr (Subtype.ext hij)

end Checks.AdmissibleData
