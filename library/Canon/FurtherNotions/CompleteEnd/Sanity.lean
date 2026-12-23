/-
Tests for completeness near a torus end and the generalized Dehn surgery coefficient.
-/
import Canon.Hyperbolic.CompactCore.Sanity
import Canon.Hyperbolic.CuspEnd.Sanity
import Canon.Hyperbolic.GeneralizedDehnSurgery.Sanity
import Canon.Hyperbolic.Geodesic.Sanity
import Canon.Lemmas.Checks.HyperbolicPathDistance
import Canon.Lemmas.DehnSurgeryCompleteness.CuspDeformation
import Canon.Lemmas.DehnSurgeryCompleteness.FoldedEnds
import Canon.Lemmas.DehnSurgeryCompleteness.Forms
import Canon.Lemmas.DehnSurgeryCompleteness.IntrinsicCusp
import Canon.Lemmas.DehnSurgeryCompleteness.RaisedCusp
import Canon.Lemmas.Hyperbolic.ClosedHoroballs
import Canon.Lemmas.Hyperbolic.HoroballColumn
import Canon.Lemmas.Hyperbolic.HoroballNest
import Canon.FurtherNotions.CompleteEnd

/-!
# Tests for completeness near an end and the generalized Dehn surgery coefficient

* Torus ends: the cusps of a cusp basis (`ofCuspBasis`), the end of the model of a rank two cusp
  (`ofCuspModel`); the generators may be changed (`changeBasis`). A compact manifold and the model
  of a rank one cusp have no torus end.
* Neighbourhoods of an end: the sets that contain the image of all points above some height
  (`isNeighbourhood_iff`). One of them is a cusp in the sense of hyperbolic structures, the product
  of a torus and a half-line (`exists_isNeighbourhood_isCusp`); the complements of compact sets are
  neighbourhoods, subsets of compact sets are not; different cusps have disjoint neighbourhoods.
* Completeness: a structure is complete, which means that its developing map is a covering map,
  exactly when it is complete near every end (`isComplete_iff_forall_isCompleteNear`), as for the
  six ends of a manifold of finite volume (`exists_torusEnd_picardModel`). A structure can be
  complete near one end and not complete (`exists_isCompleteNear_not_isComplete`).
* Forms of an end: an end has the form of a cusp exactly when some neighbourhood of it is a cusp of
  the structure, the quotient of a horoball by two translations (`hasCuspForm_iff_exists_isCusp`).
  For the complete structure every end has the form of a cusp and not that of a tube. For the model
  deformation of a cusp with parameter `w ≠ 0` it is the other way round
  (`hasTubeForm_cuspDeformation`, `not_hasCuspForm_cuspDeformation`). The collar of a cusp has
  neither form and is not complete near the end. In the definitions, injectivity and the covering
  cannot be dropped (`not_hasCuspForm_foldedCusp`, `not_hasTubeForm_foldedTube`).
* Lifted holonomies: they are the complex lengths of a tube end in the sense of
  `Hyperbolic.DevelopingPair.IsTubeEnd` (`hasLiftedHolonomy_iff`), and they exist exactly at the
  ends in the form of a tube (`hasTubeForm_iff_exists_hasLiftedHolonomy`).
* The coefficient: it is the coefficient `Hyperbolic.DevelopingPair.HasDehnSurgeryCoefficient`
  (`hasSurgeryCoefficient_iff_hasDehnSurgeryCoefficient`). At an end in one of the two forms it
  exists, and it is `∞` exactly when the holonomy of `m` is parabolic
  (`hasSurgeryCoefficient_infty_iff_isParabolic`). It is unique up to
  sign, and `(0, 0)` never occurs. It is `∞` for the complete structure, and `(x, y)` with
  `x w a + y w b = ± 2 π i` for the model deformation (`hasSurgeryCoefficient_cuspDeformation_iff`),
  so every other pair occurs. If it is a pair `(p, q)` of integers, then `m ^ p * l ^ q` has trivial
  holonomy. The collar of a cusp has no coefficient.
-/

namespace ComparisonTheorems.DehnSurgery.TorusEnd

open Filter Hyperbolic Set Topology
open scoped ENNReal MatrixGroups NNReal

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-! ### Torus ends -/

/-- **Examples.** The meridian and the longitude of each cusp of a cusp basis are the generators of
a torus end. -/
def ofCuspBasis {k : ℕ} (c : S.CuspBasis k) (i : Fin k) : TorusEnd S :=
  ⟨c.meridian i, c.longitude i, c.isCuspGenerators i⟩

/-- **Example.** The translations by `a` and `b`, which generate the group of the model of a rank
two cusp, are the generators of a torus end of it. -/
noncomputable def ofCuspModel (a b : ℂ) (h : LinearIndependent ℝ ![a, b]) :
    TorusEnd (cuspModel a b h) :=
  ⟨cuspModelMeridian a b h, cuspModelLongitude a b h,
    CompleteStructure.isCuspGenerators_of_translations (fun p => translation_apply a p)
      (fun p => translation_apply b p) h (mem_closure_cuspModelMeridian_cuspModelLongitude a b h)⟩

/-- **Non-example.** A compact hyperbolic manifold has no torus end. -/
theorem isEmpty_of_compactSpace [CompactSpace X] : IsEmpty (TorusEnd S) :=
  ⟨fun E => CompleteStructure.not_isCuspGenerators_of_compactSpace E.m E.l E.isCuspGenerators⟩

/-- **Non-example.** The orbit space of `H³` by the powers of one translation has no torus end: its
cusp has rank one. -/
theorem isEmpty_rankOneModel : IsEmpty (TorusEnd rankOneModel) :=
  ⟨fun E => CompleteStructure.not_isCuspGenerators_rankOneModel E.m E.l E.isCuspGenerators⟩

/-- **Non-example.** The first generator of a torus end is not a square in the group. -/
theorem m_ne_sq (E : TorusEnd S) (γ : S.Γ) : E.m ≠ γ ^ 2 := fun h =>
  CompleteStructure.not_isCuspGenerators_sq γ E.l (h ▸ E.isCuspGenerators)

/-- The generators of a torus end commute. -/
theorem commute (E : TorusEnd S) : Commute (E.m : S.Γ) (E.l : S.Γ) :=
  E.isCuspGenerators.commute

/-- The generators of a torus end generate a free abelian group of rank two. -/
theorem zpow_mul_zpow_eq_one (E : TorusEnd S) {x y : ℤ}
    (h : (E.m : S.Γ) ^ x * (E.l : S.Γ) ^ y = 1) : x = 0 ∧ y = 0 :=
  E.isCuspGenerators.zpow_mul_zpow_eq_one h

/-! ### Neighbourhoods of an end -/

/-- In a coordinate `g` in which the generators of the group of the end are the translations by `a`
and `b`, the set of the points above a height `T > 0` lies between two horoballs and is mapped onto
itself by the generators. -/
theorem isRegion_image_setOf_lt_t (E : TorusEnd S) {g : SL(2, ℂ)} {a b : ℂ}
    (hm : ∀ p, E.m.1 (g • p) = g • UpperHalfSpace.shift a p)
    (hl : ∀ p, E.l.1 (g • p) = g • UpperHalfSpace.shift b p)
    {T : ℝ} (hT : 0 < T) :
    E.IsRegion ((fun p : Hyperbolic.UpperHalfSpace => g • p) '' {p | T < p.t}) :=
  ⟨image_smul_setOf_t_mem_of_shift hm (Ioi T), image_smul_setOf_t_mem_of_shift hl (Ioi T),
    g * dilationMatrix T hT, g * dilationMatrix T hT, (horoball_mul_dilationMatrix g T hT).subset,
    (horoball_mul_dilationMatrix g T hT).superset⟩

/-- **Neighbourhoods in a coordinate.** In a coordinate `g` in which the generators of the group of
the end are translations, a subset of `X` is a neighbourhood of the end exactly when it contains the
image of all points above some height. -/
theorem isNeighbourhood_iff (E : TorusEnd S) {g : SL(2, ℂ)} {a b : ℂ} (ha : a ≠ 0)
    (hm : ∀ p, E.m.1 (g • p) = g • UpperHalfSpace.shift a p)
    (hl : ∀ p, E.l.1 (g • p) = g • UpperHalfSpace.shift b p)
    (V : Set X) :
    E.IsNeighbourhood V ↔
      ∃ T : ℝ, ∀ p : Hyperbolic.UpperHalfSpace, T < p.t → S.proj (g • p) ∈ V := by
  constructor
  · rintro ⟨N, ⟨hN, -, g₁, g₂, h2, h1⟩, hNV⟩
    obtain ⟨T, -, hT⟩ := exists_forall_lt_t_smul_mem_horoball ha hm h2 h1 hN
    exact ⟨T, fun p hp => hNV ⟨_, h2 (hT p hp), rfl⟩⟩
  · rintro ⟨T, hT⟩
    refine ⟨_, E.isRegion_image_setOf_lt_t hm hl (T := max T 1) (by positivity), ?_⟩
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact hT p ((le_max_left _ _).trans_lt hp)

/-- The whole space is a neighbourhood of the end. -/
theorem isNeighbourhood_univ (E : TorusEnd S) : E.IsNeighbourhood univ := by
  obtain ⟨g, a, b, hab, hm, hl, -⟩ := E.isCuspGenerators
  exact (E.isNeighbourhood_iff (hab.ne_zero 0) hm hl _).2 ⟨0, fun _ _ => mem_univ _⟩

/-- A set that contains a neighbourhood of the end is one. -/
theorem IsNeighbourhood.mono {E : TorusEnd S} {V W : Set X} (hV : E.IsNeighbourhood V)
    (h : V ⊆ W) : E.IsNeighbourhood W :=
  let ⟨N, hN, hNV⟩ := hV
  ⟨N, hN, hNV.trans h⟩

/-- The intersection of two neighbourhoods of the end is one. -/
theorem IsNeighbourhood.inter {E : TorusEnd S} {V W : Set X} (hV : E.IsNeighbourhood V)
    (hW : E.IsNeighbourhood W) : E.IsNeighbourhood (V ∩ W) := by
  obtain ⟨g, a, b, hab, hm, hl, -⟩ := E.isCuspGenerators
  rw [E.isNeighbourhood_iff (hab.ne_zero 0) hm hl] at hV hW ⊢
  obtain ⟨T, hT⟩ := hV
  obtain ⟨T', hT'⟩ := hW
  exact ⟨max T T', fun p hp =>
    ⟨hT p ((le_max_left _ _).trans_lt hp), hT' p ((le_max_right _ _).trans_lt hp)⟩⟩

/-- A neighbourhood of the end is not empty. -/
theorem IsNeighbourhood.nonempty {E : TorusEnd S} {V : Set X} (hV : E.IsNeighbourhood V) :
    V.Nonempty := by
  obtain ⟨N, ⟨-, -, -, g, hg, -⟩, hNV⟩ := hV
  exact (((horoball_nonempty g).mono hg).image S.proj).mono hNV

/-- **An end lies outside every compact set**: the complement of a compact set is a neighbourhood of
the end. -/
theorem isNeighbourhood_compl_of_isCompact (E : TorusEnd S) {K : Set X} (hK : IsCompact K) :
    E.IsNeighbourhood Kᶜ := by
  obtain ⟨g, a, b, hab, hm, hl, -⟩ := E.isCuspGenerators
  obtain ⟨K', hK', hKK'⟩ := S.exists_isCompact_subset_proj_image hK
  obtain ⟨T, -, hT⟩ := S.exists_forall_lt_t_apply_notMem (hab.ne_zero 0) hm hK'
  refine (E.isNeighbourhood_iff (hab.ne_zero 0) hm hl _).2 ⟨T, fun p hp hpK => ?_⟩
  obtain ⟨q, hq, hqp⟩ := hKK' hpK
  obtain ⟨γ, hγ, hγp⟩ := S.proj_eq_iff_exists_mem.1 hqp.symm
  exact hT p hp γ hγ (hγp ▸ hq)

/-- **Non-example.** A subset of a compact set is not a neighbourhood of the end. -/
theorem not_isNeighbourhood_of_subset (E : TorusEnd S) {K V : Set X} (hK : IsCompact K)
    (hV : V ⊆ K) : ¬ E.IsNeighbourhood V := fun h => by
  obtain ⟨x, hx, hxK⟩ := (h.inter (E.isNeighbourhood_compl_of_isCompact hK)).nonempty
  exact hxK (hV hx)

/-- **The end is a cusp of `S`.** Some neighbourhood of the end is, in the complete structure, a
cusp: a closed set with compact frontier, homeomorphic to the product of a torus and a half-line
and isometric to the quotient of the region above a horizontal plane by two translations. -/
theorem exists_isNeighbourhood_isCusp (E : TorusEnd S) :
    ∃ V, E.IsNeighbourhood V ∧ S.developingPair.toHyperbolicStructure.IsCusp V := by
  obtain ⟨g, a, b, hab, hm, hl, hsep⟩ := E.isCuspGenerators
  refine ⟨_, (E.isNeighbourhood_iff (hab.ne_zero 0) hm hl _).2 ⟨2, fun p hp => ?_⟩,
    S.isCusp_of_isCuspHoroball (S.isCuspHoroball_mul_dilationMatrix_of_cusps hab hm hl hsep)⟩
  refine ⟨g • p, ?_, rfl⟩
  rw [closedHoroball_mul_dilationMatrix]
  exact ⟨p, hp.le, rfl⟩

/-- Different cusps of a cusp basis are different ends: they have disjoint neighbourhoods. -/
theorem exists_disjoint_isNeighbourhood {k : ℕ} (c : S.CuspBasis k) {i j : Fin k} (hij : i ≠ j) :
    ∃ V W, (ofCuspBasis c i).IsNeighbourhood V ∧ (ofCuspBasis c j).IsNeighbourhood W ∧
      Disjoint V W := by
  obtain ⟨g, a, b, hab, hm, hl, hsep, -⟩ := c.isCuspBasis
  have hN : ∀ i, (ofCuspBasis c i).IsRegion (horoball (g i)) := fun i =>
    ⟨image_horoball_of_shift (hm i), image_horoball_of_shift (hl i), g i, g i, subset_rfl,
      subset_rfl⟩
  refine ⟨_, _, ⟨_, hN i, subset_rfl⟩, ⟨_, hN j, subset_rfl⟩, disjoint_left.2 ?_⟩
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
  obtain ⟨γ, hγ, h⟩ := S.proj_eq_iff_exists_mem.1 hqp.symm
  exact hij (hsep i j γ hγ ⟨q, ⟨p, hp, h⟩, hq⟩).1

/-! ### Completeness near an end -/

/-- A sequence that is a Cauchy sequence for the path metric of a hyperbolic structure and has a
convergent subsequence converges. -/
theorem tendsto_of_tendsto_comp {P : DevelopingPair S.homeomorph} {u : ℕ → X}
    (hu : ∀ ε > 0, ∃ k, ∀ i ≥ k, ∀ j ≥ k, P.hyperbolicEDist (u i) (u j) < ε) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {x : X} (h : Tendsto (u ∘ φ) atTop (𝓝 x)) : Tendsto u atTop (𝓝 x) := by
  obtain ⟨m, rfl, hm, -⟩ := Checks.HyperbolicPathDistance.exists_metricSpace P
  have hc : CauchySeq u := EMetric.cauchySeq_iff.2 fun ε hε => by simpa only [hm] using hu ε hε
  exact tendsto_nhds_of_cauchySeq_of_subseq hc hφ.tendsto_atTop h

/-- **The neighbourhood may be any one.** A hyperbolic structure is complete near the end exactly
when the Cauchy sequences in some neighbourhood of the end, not necessarily the image of a region
between two horoballs, converge. -/
theorem isCompleteNear_iff_exists_isNeighbourhood (E : TorusEnd S)
    (P : DevelopingPair S.homeomorph) :
    E.IsCompleteNear P ↔ ∃ V, E.IsNeighbourhood V ∧ ∀ u : ℕ → X, (∀ n, u n ∈ V) →
      (∀ ε > 0, ∃ k, ∀ i ≥ k, ∀ j ≥ k, P.hyperbolicEDist (u i) (u j) < ε) →
      ∃ x, Tendsto u atTop (𝓝 x) :=
  ⟨fun ⟨N, hN, h⟩ => ⟨_, ⟨N, hN, Subset.rfl⟩, h⟩,
    fun ⟨_, ⟨N, hN, hNV⟩, h⟩ => ⟨N, hN, fun u hu => h u fun n => hNV (hu n)⟩⟩

/-- For a complete hyperbolic structure every Cauchy sequence of the path metric converges. -/
theorem exists_tendsto_of_isComplete {P : DevelopingPair S.homeomorph} (h : P.IsComplete)
    {u : ℕ → X} (hu : ∀ ε > 0, ∃ k, ∀ i ≥ k, ∀ j ≥ k, P.hyperbolicEDist (u i) (u j) < ε) :
    ∃ x, Tendsto u atTop (𝓝 x) := by
  obtain ⟨x, hx⟩ := (Checks.MetricCompleteness.isComplete_iff_forall_cauchy P).1 h u hu
  obtain ⟨m, rfl, hm, -⟩ := Checks.HyperbolicPathDistance.exists_metricSpace P
  exact ⟨x, tendsto_iff_edist_tendsto_0.2 (by simpa only [hm] using hx)⟩

/-- **Examples.** A complete hyperbolic structure is complete near every torus end. -/
theorem isCompleteNear_of_isComplete (E : TorusEnd S) {P : DevelopingPair S.homeomorph}
    (h : P.IsComplete) : E.IsCompleteNear P :=
  let ⟨N, hN, _⟩ := E.isNeighbourhood_univ
  ⟨N, hN, fun _ _ hu => exists_tendsto_of_isComplete h hu⟩

/-- The horoball of a cusp is covered by a smaller horoball and the translates of a compact set. -/
theorem exists_isCompact_forall_mem_horoball (E : TorusEnd S) {g : SL(2, ℂ)} {a b : ℂ}
    (hab : LinearIndependent ℝ ![a, b])
    (hm : ∀ p, E.m.1 (g • p) =
      g • UpperHalfSpace.shift a p)
    (hl : ∀ p, E.l.1 (g • p) =
      g • UpperHalfSpace.shift b p) (T : ℝ) :
    ∃ K : Set Hyperbolic.UpperHalfSpace, IsCompact K ∧ ∀ q : Hyperbolic.UpperHalfSpace, 1 < q.t →
      T < q.t ∨ ∃ γ ∈ S.Γ, γ (g • q) ∈ K := by
  refine ⟨(fun p : Hyperbolic.UpperHalfSpace => g • p) ''
    {p | ‖p.z‖ ≤ ‖a‖ + ‖b‖ ∧ p.t ∈ Icc 1 T},
    (isCompact_setOf_norm_z_le_and_t_mem_Icc _ one_pos T).image (moebius g).continuous,
    fun q hq => ?_⟩
  rcases lt_or_ge T q.t with h | h
  · exact Or.inl h
  · obtain ⟨x, y, hxy⟩ := exists_int_norm_sub_le hab q.z
    let m' : S.Γ := E.m
    let l' : S.Γ := E.l
    refine Or.inr ⟨(m' ^ (-x) * l' ^ (-y) : S.Γ), (m' ^ (-x) * l' ^ (-y) : S.Γ).2,
      UpperHalfSpace.shift (((-x : ℤ) : ℂ) * a + ((-y : ℤ) : ℂ) * b) q, ⟨?_, ?_⟩, ?_⟩
    · refine le_trans (le_of_eq (congrArg norm ?_)) hxy
      change q.z + _ = _
      push_cast
      ring
    · exact ⟨hq.le, h⟩
    · exact (zpow_mul_zpow_apply_smul hm hl (-x) (-y) q).symm

/-- **Completeness is completeness near every end.** If the ends of `X` are the cusps of a cusp
basis, a hyperbolic structure on `X` is complete, that is, its developing map is a covering map,
exactly when it is complete near each of them. -/
theorem isComplete_iff_forall_isCompleteNear {k : ℕ} (c : S.CuspBasis k)
    (P : DevelopingPair S.homeomorph) :
    P.IsComplete ↔ ∀ i, (ofCuspBasis c i).IsCompleteNear P := by
  refine ⟨fun h i => isCompleteNear_of_isComplete _ h, fun h => ?_⟩
  have := S.t2Space_and_secondCountableTopology.2
  obtain ⟨g, a, b, hab, hm, hl, -, K, hK, hcov⟩ := c.isCuspBasis
  choose V hV hlim using fun i => (isCompleteNear_iff_exists_isNeighbourhood _ P).1 (h i)
  choose T hT using fun i =>
    ((ofCuspBasis c i).isNeighbourhood_iff ((hab i).ne_zero 0) (hm i) (hl i) (V i)).1 (hV i)
  choose K' hK' hcov' using fun i =>
    (ofCuspBasis c i).exists_isCompact_forall_mem_horoball (hab i) (hm i) (hl i) (T i)
  have hcompact : IsCompact (S.proj '' (K ∪ ⋃ i, K' i)) :=
    (hK.union (isCompact_iUnion hK')).image S.proj_continuous
  have hX : ∀ x : X, x ∈ S.proj '' (K ∪ ⋃ i, K' i) ∨ ∃ i, x ∈ V i := by
    intro x
    obtain ⟨p, rfl⟩ := S.proj_surj x
    obtain ⟨γ, hγ, hp⟩ := hcov p
    rcases hp with hp | hp
    · exact Or.inl ⟨γ p, Or.inl hp, S.proj_apply_of_mem hγ p⟩
    · obtain ⟨i, q, hq, hqp⟩ := mem_iUnion.1 hp
      have hqp' : γ p = g i • q := hqp.symm
      rcases hcov' i q hq with h | ⟨δ, hδ, hp'⟩
      · exact Or.inr ⟨i, by rw [← S.proj_apply_of_mem hγ p, hqp']; exact hT i q h⟩
      · exact Or.inl ⟨δ (γ p), Or.inr (mem_iUnion.2 ⟨i, hqp' ▸ hp'⟩),
          (S.proj_apply_of_mem hδ _).trans (S.proj_apply_of_mem hγ p)⟩
  rw [Checks.MetricCompleteness.isComplete_iff_forall_cauchy]
  intro u hu
  suffices h : ∃ x, Tendsto u atTop (𝓝 x) by
    obtain ⟨x, hx⟩ := h
    refine ⟨x, ?_⟩
    obtain ⟨m, rfl, hm, -⟩ := Checks.HyperbolicPathDistance.exists_metricSpace P
    simpa only [hm] using tendsto_iff_edist_tendsto_0.1 hx
  have hfreq : ∃ᶠ n in atTop, u n ∈ S.proj '' (K ∪ ⋃ i, K' i) ∨ ∃ i, u n ∈ V i :=
    Eventually.frequently (Eventually.of_forall fun n => hX (u n))
  rcases frequently_or_distrib.1 hfreq with hf | hf
  · obtain ⟨φ, hφ, hφu⟩ := extraction_of_frequently_atTop hf
    obtain ⟨x, -, ψ, hψ, hx⟩ := hcompact.tendsto_subseq hφu
    exact ⟨x, tendsto_of_tendsto_comp hu (hφ.comp hψ) hx⟩
  · obtain ⟨i, hf⟩ : ∃ i, ∃ᶠ n in atTop, u n ∈ V i := by
      by_contra hcon
      push Not at hcon
      refine hf ((eventually_all.2 hcon).mono ?_)
      rintro n hn ⟨i, hi⟩
      exact hn i hi
    obtain ⟨φ, hφ, hφu⟩ := extraction_of_frequently_atTop hf
    obtain ⟨x, hx⟩ := hlim i (u ∘ φ) hφu fun ε hε => by
      obtain ⟨n₀, hn⟩ := hu ε hε
      exact ⟨n₀, fun m hm n hn' => hn _ (hm.trans hφ.le_apply) _ (hn'.trans hφ.le_apply)⟩
    exact ⟨x, tendsto_of_tendsto_comp hu hφ hx⟩

/-- **Example of the source's kind.** The orbit space of the congruence subgroup of level `2 + i` of
the Picard group, a hyperbolic manifold of finite volume, has six torus ends, and a hyperbolic
structure on it is complete exactly when it is complete near each of them. -/
theorem exists_torusEnd_picardModel :
    picardModel.volume < ⊤ ∧ ∃ E : Fin 6 → TorusEnd picardModel,
      (∀ i j, i ≠ j → ∃ V W, (E i).IsNeighbourhood V ∧ (E j).IsNeighbourhood W ∧ Disjoint V W) ∧
      ∀ P : DevelopingPair picardModel.homeomorph, P.IsComplete ↔ ∀ i, (E i).IsCompleteNear P := by
  obtain ⟨c, -⟩ := exists_cuspBasis_picardModel
  exact ⟨c.volume_lt_top, ofCuspBasis c, fun _ _ => exists_disjoint_isNeighbourhood c,
    isComplete_iff_forall_isCompleteNear c⟩

/-! ### The forms of an end -/

/-- **Example.** For the complete structure `S` itself the end has the form of a cusp. -/
theorem hasCuspForm_developingPair (E : TorusEnd S) : E.HasCuspForm S.developingPair := by
  obtain ⟨g, a, b, -, hm, hl, -⟩ := E.isCuspGenerators
  exact ⟨g, g, g, horoball g, subset_rfl, subset_rfl, image_horoball_of_shift hm,
    image_horoball_of_shift hl, Function.injective_id.injOn, image_id _⟩

/-- A parabolic isometry preserves no geodesic. -/
theorem image_ne_of_shift {h : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    {g : SL(2, ℂ)} {c : ℂ} (hc : c ≠ 0)
    (hh : ∀ p, h (g • p) = g • UpperHalfSpace.shift c p)
    {A : Set Hyperbolic.UpperHalfSpace} (hA : IsGeodesicLine A) : h '' A ≠ A := by
  intro hAA
  obtain ⟨γ, hγ, rfl⟩ := (Geodesic.Sanity.iff_exists_isometry A).1 hA
  have hmem : ∀ q ∈ range γ, h q ∈ range γ := fun q hq => hAA ▸ mem_image_of_mem h hq
  have hd : ∀ x y, Real.cosh (x - y) = Real.cosh (dist (g⁻¹ • γ x) (g⁻¹ • γ y)) := fun x y => by
    rw [← Real.cosh_abs, ← Real.dist_eq, ← hγ.dist_eq]
    exact congrArg Real.cosh ((moebius g⁻¹).dist_eq _ _).symm
  obtain ⟨p, hp⟩ : ∃ p, g • p = γ 0 := ⟨g⁻¹ • γ 0, smul_inv_smul g _⟩
  obtain ⟨s, hs⟩ := hmem (γ 0) ⟨0, rfl⟩
  obtain ⟨t, ht⟩ := hmem (γ s) ⟨s, rfl⟩
  rw [← hp, hh] at hs
  rw [hs, hh] at ht
  have hx : 0 < Complex.normSq c / (2 * p.t * p.t) :=
    div_pos (Complex.normSq_pos.2 hc) (mul_pos (mul_pos two_pos p.t_pos) p.t_pos)
  have h1 := hd s 0
  have h2 := hd t 0
  have h3 := hd t s
  simp only [hs, ht, ← hp, inv_smul_smul, sub_zero, UpperHalfSpace.cosh_dist,
    UpperHalfSpace.shift, UpperHalfSpace.mk_z,
    UpperHalfSpace.mk_t, sub_self, add_sub_cancel_left, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero] at h1 h2 h3
  rw [add_assoc, add_sub_cancel_left, ← two_mul, map_mul, Complex.normSq_ofNat, mul_div_assoc] at h2
  have hts : |t - s| = |s| := le_antisymm (Real.cosh_le_cosh.1 (h3.trans h1.symm).le)
    (Real.cosh_le_cosh.1 (h1.trans h3.symm).le)
  rcases abs_eq_abs.1 hts with h | h
  · rw [show t = 2 * s by linarith, Real.cosh_two_mul, Real.sinh_sq, h1] at h2
    nlinarith
  · rw [show t = 0 by linarith, Real.cosh_zero] at h2
    linarith

/-- **Non-example.** For the complete structure `S` itself the end does not have the form of a
tube: its generators are parabolic and preserve no geodesic. -/
theorem not_hasTubeForm_developingPair (E : TorusEnd S) : ¬ E.HasTubeForm S.developingPair := by
  rintro ⟨-, N, A, r, -, hA, hmA, -⟩
  obtain ⟨g, a, b, hab, hm, -⟩ := E.isCuspGenerators
  exact image_ne_of_shift (hab.ne_zero 0) hm hA hmA

/-! #### The form of a cusp and the cusps of a hyperbolic structure -/

/-- A cusp of a hyperbolic structure is the image of the region above a horizontal plane under a
continuous map `f` which is locally an isometry, which identifies only points that differ by a
translation under which `f` is invariant, and which is proper on this region. -/
theorem exists_continuous_image_eq {H : HyperbolicStructure X} {V : Set X} (h : H.IsCusp V) :
    ∃ (c : ℝ) (f : Hyperbolic.UpperHalfSpace → X), 0 < c ∧ Continuous f ∧
      f '' {p | c ≤ p.t} = V ∧
      (∀ p q : Hyperbolic.UpperHalfSpace, c ≤ p.t → c ≤ q.t → f p = f q →
        ∃ w : ℂ, q = Hyperbolic.UpperHalfSpace.shift w p ∧
          ∀ p', f (Hyperbolic.UpperHalfSpace.shift w p') = f p') ∧
      (∀ p : Hyperbolic.UpperHalfSpace, c < p.t → ∃ φ ∈ H.atlas,
        ∃ g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace,
          ∀ᶠ q in 𝓝 p, f q ∈ φ.source ∧ φ (f q) = g q) ∧
      (∀ s, IsCompact (f '' {p | p.t ∈ Icc c s})) ∧
      ∀ K : Set X, IsCompact K → ∃ s ≥ c, ∀ p : Hyperbolic.UpperHalfSpace, s < p.t → f p ∉ K := by
  obtain ⟨hV, -, e, c, hc, w₁, w₂, hli, hloc⟩ := h
  obtain ⟨q, hq, hq₁, hq₂⟩ := HyperbolicStructure.exists_continuous_coordinates hli
  have hz : Continuous fun p : Hyperbolic.UpperHalfSpace => p.z :=
    continuous_fst.comp continuous_subtype_val
  have ht : Continuous fun p : Hyperbolic.UpperHalfSpace => p.t :=
    continuous_snd.comp continuous_subtype_val
  let Q : Hyperbolic.UpperHalfSpace → ℝ × ℝ × ℝ≥0 := fun p =>
    ((q p.z).1, (q p.z).2, Real.toNNReal (p.t - c))
  have hQ : Continuous Q :=
    (continuous_fst.comp (hq.comp hz)).prodMk ((continuous_snd.comp (hq.comp hz)).prodMk
      (continuous_real_toNNReal.comp (ht.sub continuous_const)))
  let π : ℝ × ℝ × ℝ≥0 → (UnitAddCircle × UnitAddCircle) × ℝ≥0 := fun b => ((b.1, b.2.1), b.2.2)
  have hπ : Continuous π := by
    refine Continuous.prodMk (Continuous.prodMk ?_ ?_) (continuous_snd.comp continuous_snd)
    · exact (AddCircle.continuous_mk' 1).comp continuous_fst
    · exact (AddCircle.continuous_mk' 1).comp (continuous_fst.comp continuous_snd)
  have hqadd : ∀ (z : ℂ) (m n : ℤ), q (z + (m * w₁ + n * w₂)) = ((q z).1 + m, (q z).2 + n) :=
    fun z m n => by
      rw [← hq₂ ((q z).1 + m) ((q z).2 + n)]
      congr 1
      conv_lhs => rw [← hq₁ z]
      push_cast
      ring
  have hsurj : ∀ u, ∃ p : Hyperbolic.UpperHalfSpace, p.t = c + u.2 ∧ π (Q p) = u := by
    rintro ⟨⟨a, b⟩, s⟩
    obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨y₀, rfl⟩ := QuotientAddGroup.mk_surjective b
    refine ⟨Hyperbolic.UpperHalfSpace.mk (x₀ * w₁ + y₀ * w₂) (c + s)
      (add_pos_of_pos_of_nonneg hc s.2), rfl, ?_⟩
    simp only [π, Q, Hyperbolic.UpperHalfSpace.mk_z, Hyperbolic.UpperHalfSpace.mk_t, hq₂,
      add_sub_cancel_left, Real.toNNReal_coe]
  refine ⟨c, fun p => e (π (Q p)), hc, continuous_subtype_val.comp (e.continuous.comp (hπ.comp hQ)),
    ?_, ?_, ?_, ?_, ?_⟩
  · refine Subset.antisymm (image_subset_iff.2 fun p _ => Subtype.coe_prop _) fun x hx => ?_
    obtain ⟨p, hp, hpx⟩ := hsurj (e.symm ⟨x, hx⟩)
    exact ⟨p, (le_add_of_nonneg_right (NNReal.coe_nonneg _)).trans_eq hp.symm, by
      change (e (π (Q p)) : X) = x
      rw [hpx, e.apply_symm_apply]⟩
  · intro p p' hp hp' hpp'
    have h1 : π (Q p) = π (Q p') := e.injective (Subtype.coe_injective hpp')
    obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    obtain ⟨h4, h5⟩ := Prod.mk.inj h2
    obtain ⟨m, hm⟩ : ∃ m : ℤ, (q p'.z).1 = (q p.z).1 + m :=
      CompleteEnd.coe_unitAddCircle_eq_iff.1 h4
    obtain ⟨n, hn⟩ : ∃ n : ℤ, (q p'.z).2 = (q p.z).2 + n :=
      CompleteEnd.coe_unitAddCircle_eq_iff.1 h5
    refine ⟨m * w₁ + n * w₂, Hyperbolic.UpperHalfSpace.ext ?_ ?_, fun x => ?_⟩
    · change p'.z = p.z + _
      rw [← hq₁ p'.z, ← hq₁ p.z, hm, hn]
      push_cast
      ring
    · change p'.t = p.t
      have := (Real.toNNReal_eq_toNNReal_iff (sub_nonneg.2 hp) (sub_nonneg.2 hp')).1 h3
      linarith
    · refine congrArg (fun b => (e b : X)) (Prod.ext
        (Prod.ext (CompleteEnd.coe_unitAddCircle_eq_iff.2 ⟨-m, ?_⟩)
          (CompleteEnd.coe_unitAddCircle_eq_iff.2 ⟨-n, ?_⟩)) rfl)
      · change (q x.z).1 = (q (x.z + _)).1 + _
        rw [hqadd]
        push_cast
        ring
      · change (q x.z).2 = (q (x.z + _)).2 + _
        rw [hqadd]
        push_cast
        ring
  · intro p hp
    obtain ⟨φ, hφ, g, hg⟩ := hloc (q p.z).1 (q p.z).2 (Real.toNNReal (p.t - c))
    refine ⟨φ, hφ, g, ?_⟩
    filter_upwards [hQ.continuousAt.eventually hg, (isOpen_lt continuous_const ht).mem_nhds hp]
      with p' hp' hcp'
    refine ⟨hp'.1, hp'.2.trans (congrArg g (Hyperbolic.UpperHalfSpace.ext (hq₁ p'.z) ?_))⟩
    change c + (Real.toNNReal (p'.t - c) : ℝ) = p'.t
    rw [Real.coe_toNNReal _ (sub_nonneg.2 (le_of_lt hcp'))]
    ring
  · intro s
    rcases lt_or_ge s c with hs | hs
    · rw [Icc_eq_empty (not_le.2 hs)]
      simp
    · have h1 : (fun p => (e (π (Q p)) : X)) '' {p | p.t ∈ Icc c s} =
          (fun u => (e u : X)) '' (univ ×ˢ Icc 0 (Real.toNNReal (s - c))) := by
        ext x
        constructor
        · rintro ⟨p, hp, rfl⟩
          exact ⟨_, ⟨mem_univ _, zero_le, Real.toNNReal_le_toNNReal (by linarith [hp.2])⟩, rfl⟩
        · rintro ⟨u, hu, rfl⟩
          obtain ⟨p, hp, rfl⟩ := hsurj u
          have h2 := (NNReal.coe_le_coe.2 hu.2.2).trans_eq (Real.coe_toNNReal _ (sub_nonneg.2 hs))
          exact ⟨p, ⟨by linarith [NNReal.coe_nonneg (π (Q p)).2], by linarith⟩, rfl⟩
      rw [h1]
      exact (isCompact_univ.prod isCompact_Icc).image (continuous_subtype_val.comp e.continuous)
  · intro K hK
    have h1 : IsCompact ((fun x => (e.symm x).2) '' ((↑) ⁻¹' K : Set V)) :=
      (hV.isClosedEmbedding_subtypeVal.isCompact_preimage hK).image
        (continuous_snd.comp e.symm.continuous)
    obtain ⟨r, hr⟩ := h1.bddAbove
    refine ⟨c + r, le_add_of_nonneg_right r.2, fun p hp hpK => ?_⟩
    have h2 : (e.symm (e (π (Q p)))).2 ≤ r := hr ⟨e (π (Q p)), hpK, rfl⟩
    rw [e.symm_apply_apply] at h2
    have h3 : (Real.toNNReal (p.t - c) : ℝ) ≤ r := NNReal.coe_le_coe.2 h2
    linarith [Real.le_coe_toNNReal (p.t - c)]

/-- A connected set that misses the frontier of a closed set and meets it lies in it. -/
theorem subset_of_disjoint_frontier {A W : Set X} (hA : IsPreconnected A) (hW : IsClosed W)
    (hAW : Disjoint A (frontier W)) (hne : (A ∩ W).Nonempty) : A ⊆ W := by
  have h1 : A ∩ W ⊆ interior W := fun x hx => by
    by_contra h
    exact disjoint_left.1 hAW hx.1 ⟨subset_closure hx.2, h⟩
  rcases hA.subset_or_subset isOpen_interior hW.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) (fun x hx => by
      by_cases h : x ∈ W
      · exact Or.inl (h1 ⟨hx, h⟩)
      · exact Or.inr h) with h | h
  · exact h.trans interior_subset
  · obtain ⟨x, hx, hxW⟩ := hne
    exact absurd hxW (h hx)

/-- A map that agrees near each point with an open map followed by an isometry is this open map
followed by one isometry. -/
theorem exists_forall_apply_eq {D up : Hyperbolic.UpperHalfSpace → Hyperbolic.UpperHalfSpace}
    (hup : IsOpenMap up)
    (h : ∀ p, ∃ j : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace,
      ∀ᶠ q in 𝓝 p, D q = j (up q)) :
    ∃ j : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace, ∀ p, D p = j (up p) := by
  choose j hj using h
  have hconst : IsLocallyConstant j := by
    refine (IsLocallyConstant.iff_eventually_eq j).2 fun p => ?_
    filter_upwards [eventually_eventually_nhds.2 (hj p)] with q hq
    obtain ⟨O, hO, hOo, hqO⟩ := eventually_nhds_iff.1 (hq.and (hj q))
    refine eq_of_forall_mem_apply_eq (hup O hOo) ⟨_, mem_image_of_mem up hqO⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (hO x hx).2.symm.trans (hO x hx).1
  let o := Hyperbolic.UpperHalfSpace.mk 0 1 one_pos
  exact ⟨j o, fun p => by
    rw [← hconst.apply_eq_of_preconnectedSpace p o]
    exact (hj p).self_of_nhds⟩

/-- **A cusp of a structure is developed onto a horoball.** If a neighbourhood of an end of `X` is a
cusp of the hyperbolic structure `P`, then the developing map of `P` sends a neighbourhood of the
end bijectively onto a horoball. In the proof the cusp, the image of the region above a horizontal
plane, is lifted to `H³`, and the developing map is one isometry on the lifted region. -/
theorem isCuspEnd_of_isCusp {P : DevelopingPair S.homeomorph} {m l : S.Γ} {g : SL(2, ℂ)} {a b : ℂ}
    (hab : LinearIndependent ℝ ![a, b])
    (hm : ∀ p, (m : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) (g • p) =
      g • Hyperbolic.UpperHalfSpace.shift a p)
    (hl : ∀ p, (l : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) (g • p) =
      g • Hyperbolic.UpperHalfSpace.shift b p)
    (hsep : ∀ γ ∈ S.Γ, (γ '' horoball g ∩ horoball g).Nonempty →
      γ ∈ Subgroup.closure
        {(m : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace),
          (l : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)})
    {V : Set X} (hgV : S.proj '' horoball g ⊆ V) (hV : P.toHyperbolicStructure.IsCusp V) :
    P.IsCuspEnd m l := by
  obtain ⟨c, f, hc, hf, hfV, hfib, hloc, hcpt, hesc⟩ := exists_continuous_image_eq hV
  -- a smaller neighbourhood of the end is closed with compact frontier
  have hW := S.isCusp_of_isCuspHoroball
    (S.isCuspHoroball_mul_dilationMatrix_of_cusps hab hm hl hsep)
  set W := S.proj '' closedHoroball (g * dilationMatrix 2 two_pos) with hWdef
  have hWg : W ⊆ S.proj '' horoball g :=
    image_mono (closedHoroball_mul_dilationMatrix_subset g one_lt_two)
  -- it contains the points of the cusp above some height
  obtain ⟨s, hs, hsW⟩ := hesc _ hW.isCompact_frontier
  have hA : IsPreconnected (f '' {p | s < p.t}) := by
    have h := isPreconnected_image_smul_setOf_lt_t 1 (hc.le.trans hs)
    simp only [one_smul, image_id'] at h
    exact h.image f hf.continuousOn
  have hAW : f '' {p | s < p.t} ⊆ W := by
    refine subset_of_disjoint_frontier hA hW.isClosed (disjoint_left.2 ?_) ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact hsW p hp
    · by_contra hne
      refine hW.not_isCompact ((hcpt s).of_isClosed_subset hW.isClosed fun x hx => ?_)
      obtain ⟨p, hp, rfl⟩ := hfV.superset (hgV (hWg hx))
      exact ⟨p, ⟨hp, not_lt.1 fun h => hne ⟨f p, ⟨p, h, rfl⟩, hx⟩⟩, rfl⟩
  -- and some neighbourhood of the end lies in this part of the cusp
  obtain ⟨K, hK, hKs⟩ := S.exists_isCompact_subset_proj_image (hcpt s)
  obtain ⟨T, hT1, hT⟩ := S.exists_forall_lt_t_apply_notMem (hab.ne_zero 0) hm hK
  have hTA : ∀ p : Hyperbolic.UpperHalfSpace, T < p.t → S.proj (g • p) ∈ f '' {p | s < p.t} := by
    intro p hp
    obtain ⟨q, hq, hqp⟩ := hfV.superset (hgV ⟨g • p, ⟨p, hT1.trans_lt hp, rfl⟩, rfl⟩)
    refine ⟨q, show s < q.t from not_le.1 fun h => ?_, hqp⟩
    obtain ⟨x, hx, hxq⟩ := hKs ⟨q, ⟨hq, h⟩, rfl⟩
    obtain ⟨γ, hγ, hγp⟩ := S.proj_eq_iff_exists_mem.1 (hqp.symm.trans hxq.symm)
    exact hT p hp γ hγ (hγp ▸ hx)
  -- lift the developed part of the cusp to hyperbolic space
  have hs0 : 0 ≤ s := hc.le.trans hs
  let up : Hyperbolic.UpperHalfSpace → Hyperbolic.UpperHalfSpace := fun p =>
    Hyperbolic.UpperHalfSpace.mk p.z (p.t + s) (add_pos_of_pos_of_nonneg p.t_pos hs0)
  have hupo : IsOpenEmbedding up :=
    IsOpenEmbedding.of_comp up UpperHalfSpace.isOpenEmbedding_coords
      ((funext fun p => Prod.ext (add_zero p.z).symm rfl : Hyperbolic.UpperHalfSpace.coords ∘ up =
        Homeomorph.addRight ((0 : ℂ), s) ∘ Hyperbolic.UpperHalfSpace.coords) ▸
          (Homeomorph.addRight ((0 : ℂ), s)).isOpenEmbedding.comp
            UpperHalfSpace.isOpenEmbedding_coords)
  have hupr : range up = {p | s < p.t} := by
    refine Subset.antisymm (range_subset_iff.2 fun p => lt_add_of_pos_left s p.t_pos) fun p hp => ?_
    exact ⟨Hyperbolic.UpperHalfSpace.mk p.z (p.t - s) (sub_pos.2 hp),
      Hyperbolic.UpperHalfSpace.ext rfl (sub_add_cancel _ _)⟩
  have hcov := S.proj_isQuotientCoveringMap.isCoveringMap
  let x₀ : Hyperbolic.UpperHalfSpace := g • Hyperbolic.UpperHalfSpace.mk 0 (T + 1) (by linarith)
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, f (up p₀) = S.proj x₀ := by
    obtain ⟨q, hq, hqx⟩ := hTA (Hyperbolic.UpperHalfSpace.mk 0 (T + 1) (by linarith)) (lt_add_one T)
    obtain ⟨p, rfl⟩ := hupr.superset hq
    exact ⟨p, hqx⟩
  have := UpperHalfSpace.isOpenEmbedding_coords.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := hcov.existsUnique_continuousMap_lifts
    ⟨fun p => f (up p), hf.comp hupo.continuous⟩ p₀ x₀ hp₀.symm
  have hF' : ∀ p, S.proj (F p) = f (up p) := fun p => congrFun hF p
  -- the lift lies in the horoball of the end
  have himg : ∀ γ ∈ S.Γ, (γ '' horoball g ∩ horoball g).Nonempty → γ '' horoball g = horoball g :=
    fun γ hγ h => image_smul_setOf_t_mem_of_mem_closure hm hl (hsep γ hγ h) (Ioi 1)
  have hFg : ∀ p, F p ∈ horoball g := by
    have hopen : ∀ γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace,
        IsOpen (F ⁻¹' (γ '' horoball g)) := fun γ =>
      (γ.toHomeomorph.isOpenMap _ (isOpen_horoball g)).preimage F.continuous
    have hclopen : IsClopen (F ⁻¹' horoball g) := by
      refine ⟨⟨isOpen_iff_mem_nhds.2 fun p hp => ?_⟩, (isOpen_horoball g).preimage F.continuous⟩
      obtain ⟨q, hq, hqp⟩ := hWg (hAW ⟨up p, hupr.subset ⟨p, rfl⟩, (hF' p).symm⟩)
      obtain ⟨γ, hγ, hγq⟩ := S.proj_eq_iff_exists_mem.1 hqp
      refine mem_of_superset ((hopen γ).mem_nhds ⟨q, hq, hγq⟩) fun p' hp' h => hp ?_
      change F p ∈ horoball g
      rw [← himg γ hγ ⟨F p', hp', h⟩]
      exact ⟨q, hq, hγq⟩
    refine fun p => (hclopen.eq_univ ⟨p₀, ?_⟩).superset (mem_univ p)
    change F p₀ ∈ horoball g
    rw [hF0]
    exact ⟨_, show 1 < T + 1 by linarith, rfl⟩
  -- the developing map is one isometry on it
  obtain ⟨j, hj⟩ := exists_forall_apply_eq (D := fun p => P.dev (F p)) hupo.isOpenMap fun p => by
    obtain ⟨φ, hφ, g₁, h1⟩ := hloc (up p) (hs.trans_lt (lt_add_of_pos_left s p.t_pos))
    have hpφ : S.proj (F p) ∈ φ.source := hF' p ▸ h1.self_of_nhds.1
    obtain ⟨g₂, h2⟩ := P.dev_eventuallyEq φ hφ (F p) hpφ
    refine ⟨g₂ * g₁, ?_⟩
    filter_upwards [F.continuous.continuousAt.eventually h2,
      hupo.continuous.continuousAt.eventually h1] with q hq1 hq2
    exact hq1.trans (congrArg g₂ ((congrArg φ (hF' q)).trans hq2.2))
  -- the elements of the group permute the lifts
  have hγ : ∀ γ ∈ S.Γ, ∀ p q, γ (F p) = F q → γ '' range F = range F := by
    intro γ hγ p q hpq
    have h1 : f (up p) = f (up q) := by
      rw [← hF', ← hF', ← hpq, S.proj_apply_of_mem hγ]
    obtain ⟨w, hw, hfw⟩ := hfib _ _ (hs.trans (le_add_of_nonneg_left p.t_pos.le))
      (hs.trans (le_add_of_nonneg_left q.t_pos.le)) h1
    have hsh : ∀ p', up (Hyperbolic.UpperHalfSpace.shift w p') =
        Hyperbolic.UpperHalfSpace.shift w (up p') := fun _ => rfl
    have hshc : Continuous (Hyperbolic.UpperHalfSpace.shift w) := (translation w).continuous
    have h2 : (fun p' => γ (F p')) = fun p' => F (Hyperbolic.UpperHalfSpace.shift w p') := by
      refine hcov.eq_of_comp_eq (γ.continuous.comp F.continuous) (F.continuous.comp hshc)
        (funext fun p' => ?_) p ?_
      · change S.proj (γ (F p')) = S.proj (F _)
        rw [S.proj_apply_of_mem hγ, hF', hF', hsh, hfw]
      · rw [hpq]
        exact congrArg F (hupo.injective (hw.trans (hsh p).symm))
    rw [← range_comp]
    refine Eq.trans (congrArg range h2) ?_
    exact (translation w).surjective.range_comp F
  have hFo : IsOpenMap F := by
    have h : P.dev ∘ F = j ∘ up := funext hj
    have h1 : IsLocalHomeomorph (P.dev ∘ F) :=
      h ▸ j.toHomeomorph.isLocalHomeomorph.comp hupo.isLocalHomeomorph
    exact (h1.of_comp (Checks.MetricCompleteness.isLocalHomeomorph_dev P) F.continuous).isOpenMap
  -- the points of the horoball above the height `T` are values of the lift
  have hTF : (fun p => g • p) '' {p : Hyperbolic.UpperHalfSpace | T < p.t} ⊆ range F := by
    refine (isPreconnected_image_smul_setOf_lt_t g
      (zero_le_one.trans hT1)).subset_left_of_subset_union hFo.isOpen_range
      (v := ⋃ γ ∈ {γ ∈ S.Γ | Disjoint (γ '' range F) (range F)}, γ '' range F)
      (isOpen_biUnion fun γ _ => γ.toHomeomorph.isOpenMap _ hFo.isOpen_range)
      (disjoint_iUnion₂_right.2 fun γ hγ => hγ.2.symm) ?_ ⟨x₀, ⟨_, lt_add_one T, rfl⟩, p₀, hF0⟩
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hqp⟩ := hTA p hp
    obtain ⟨p', rfl⟩ := hupr.superset hq
    obtain ⟨γ, hγm, hγp⟩ := S.proj_eq_iff_exists_mem.1 ((hF' p').trans hqp)
    by_cases h : Disjoint (γ '' range F) (range F)
    · exact Or.inr (mem_iUnion₂.2 ⟨γ, ⟨hγm, h⟩, ⟨F p', ⟨p', rfl⟩, hγp⟩⟩)
    · obtain ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, y, hy⟩ := not_disjoint_iff.1 h
      exact Or.inl (hγ γ hγm x y hy.symm ▸ ⟨F p', ⟨p', rfl⟩, hγp⟩)
  have hinv : ∀ γ : S.Γ, (γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) ''
      ((fun p => g • p) '' {p : Hyperbolic.UpperHalfSpace | T < p.t}) =
        (fun p => g • p) '' {p : Hyperbolic.UpperHalfSpace | T < p.t} →
      (γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) '' range F = range F := by
    intro γ h
    have hx : x₀ ∈ (fun p => g • p) '' {p : Hyperbolic.UpperHalfSpace | T < p.t} :=
      ⟨_, lt_add_one T, rfl⟩
    obtain ⟨q, hq⟩ := hTF (h.subset (mem_image_of_mem _ hx))
    exact hγ γ γ.2 p₀ q (by rw [hF0, hq])
  obtain ⟨k, hk⟩ := exists_image_horoball j (1 * dilationMatrix s (hc.trans_le hs))
  refine ⟨g, g * dilationMatrix T (one_pos.trans_le hT1), k, range F,
    (horoball_mul_dilationMatrix g T _).subset.trans hTF, range_subset_iff.2 hFg,
    hinv m (image_smul_setOf_t_mem_of_shift hm (Ioi T)),
    hinv l (image_smul_setOf_t_mem_of_shift hl (Ioi T)), ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ h
    rw [hj, hj] at h
    exact congrArg F (hupo.injective (j.injective h))
  · rw [← hk, ← range_comp, horoball_mul_dilationMatrix]
    refine (congrArg range (funext hj)).trans ?_
    simp only [one_smul, image_id', ← hupr]
    exact range_comp j up


/-- **The cusp form means a cusp.** An end has the form of a cusp for a hyperbolic structure exactly
when some neighbourhood of the end is a cusp of this structure: a closed set with compact frontier
that is homeomorphic to the product of a torus and a half-line and isometric to the quotient of the
region above a horizontal plane by two translations. -/
theorem hasCuspForm_iff_exists_isCusp (E : TorusEnd S) (P : DevelopingPair S.homeomorph) :
    E.HasCuspForm P ↔ ∃ V, E.IsNeighbourhood V ∧ P.toHyperbolicStructure.IsCusp V := by
  constructor
  · intro h
    obtain ⟨g₁, g₂, N, h2, h1, hm, hl, hN⟩ :=
      CompleteEnd.exists_isCusp_of_isCuspEnd E.isCuspGenerators h
    exact ⟨_, ⟨N, ⟨hm, hl, g₁, g₂, h2, h1⟩, subset_rfl⟩, hN⟩
  · rintro ⟨V, hEV, hV⟩
    obtain ⟨g, a, b, hab, hm, hl, hsep⟩ := E.isCuspGenerators
    obtain ⟨T, hT⟩ := (E.isNeighbourhood_iff (hab.ne_zero 0) hm hl V).1 hEV
    have hT0 : 0 < max T 1 := one_pos.trans_le (le_max_right T 1)
    have hsub : horoball (g * dilationMatrix (max T 1) hT0) ⊆ horoball g := by
      rw [horoball_mul_dilationMatrix]
      exact image_mono fun p hp => (le_max_right T 1).trans_lt hp
    refine isCuspEnd_of_isCusp (linearIndependent_pair_div hab hT0.ne')
      (apply_mul_dilationMatrix_smul hm _ hT0) (apply_mul_dilationMatrix_smul hl _ hT0)
      (fun γ hγ h => hsep γ hγ (h.mono (inter_subset_inter (image_mono hsub) hsub))) ?_ hV
    rw [horoball_mul_dilationMatrix]
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact hT p ((le_max_left T 1).trans_lt hp)

/-! ### Lifted holonomies -/

/-- An isometry that is the map with complex length `u` in the coordinate `g` preserves the image
under `g` of the vertical geodesic over `0`. -/
theorem image_axis {h : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace} {g : SL(2, ℂ)}
    {u : ℂ} (hu : ∀ p, h (g • p) = g • UpperHalfSpace.axial u p) :
    h '' ((fun p => g • p) '' {p : Hyperbolic.UpperHalfSpace | p.z = 0}) =
      (fun p => g • p) '' {p : Hyperbolic.UpperHalfSpace | p.z = 0} := by
  rw [image_image]
  simp only [hu]
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨_, ?_, rfl⟩
    rw [mem_ofPred_eq, UpperHalfSpace.axial_z, show p.z = 0 from hp, mul_zero]
  · rintro ⟨p, hp, rfl⟩
    refine ⟨UpperHalfSpace.axial (-u) p, ?_, ?_⟩
    · rw [mem_ofPred_eq, UpperHalfSpace.axial_z, show p.z = 0 from hp, mul_zero]
    · change g • _ = g • _
      rw [← UpperHalfSpace.axial_add, add_neg_cancel,
        UpperHalfSpace.axial_zero]

/-- An isometry that multiplies the complex coordinate by `exp u` near the vertical geodesic over
`0`, off this geodesic, is the isometry with this axis and complex length `u`. -/
theorem apply_eq_axial {ψ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace} {u : ℂ}
    {r : ℝ} (hr : 0 < r)
    (h : ∀ q : Hyperbolic.UpperHalfSpace, q.z ≠ 0 → ‖q.z‖ < r * q.t →
      (ψ q).z = Complex.exp u * q.z) (q : Hyperbolic.UpperHalfSpace) :
    ψ q = UpperHalfSpace.axial u q := by
  have hz : Continuous fun p : Hyperbolic.UpperHalfSpace => p.z :=
    continuous_fst.comp UpperHalfSpace.continuous_coords
  have ht : Continuous fun p : Hyperbolic.UpperHalfSpace => p.t :=
    continuous_snd.comp UpperHalfSpace.continuous_coords
  have hmk : ∀ p : Hyperbolic.UpperHalfSpace, Tendsto (fun s : ℝ =>
      Hyperbolic.UpperHalfSpace.mk (s : ℂ) p.t p.t_pos) (𝓝[>] 0)
      (𝓝 (Hyperbolic.UpperHalfSpace.mk 0 p.t p.t_pos)) := fun p => by
    have h1 : Continuous fun s : ℝ => Hyperbolic.UpperHalfSpace.mk (s : ℂ) p.t p.t_pos :=
      Continuous.subtype_mk (by fun_prop) _
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h2
  -- the isometry preserves the vertical geodesic over `0`
  have hax : ψ '' {p | p.z = 0} = {p | p.z = 0} := by
    refine Geodesic.Sanity.eq_of_subset _ _ ?_ (Geodesic.Sanity.verticalLine 0) ?_
    · obtain ⟨γ, hγ, hγ'⟩ := (Geodesic.Sanity.iff_exists_isometry _).1
        (Geodesic.Sanity.verticalLine 0)
      exact (Geodesic.Sanity.iff_exists_isometry _).2
        ⟨ψ ∘ γ, ψ.isometry.comp hγ, by rw [range_comp, hγ']⟩
    rintro _ ⟨p, hp, rfl⟩
    have hp' : p = Hyperbolic.UpperHalfSpace.mk 0 p.t p.t_pos :=
      Hyperbolic.UpperHalfSpace.ext hp rfl
    have h1 := ((hz.comp ψ.continuous).tendsto _).comp (hmk p)
    rw [← hp'] at h1
    refine tendsto_nhds_unique h1 ?_
    have h2 : Tendsto (fun s : ℝ => Complex.exp u * (s : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have h3 : Continuous fun s : ℝ => Complex.exp u * (s : ℂ) := by fun_prop
      simpa using (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    refine h2.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (mul_pos hr p.t_pos)] with s hs
    refine (h (Hyperbolic.UpperHalfSpace.mk (s : ℂ) p.t p.t_pos) ?_ ?_).symm
    · simpa using hs.1.ne'
    · simpa [abs_of_pos hs.1] using hs.2
  have hth : ∀ (s : ℝ) (p : Hyperbolic.UpperHalfSpace), 0 < s →
      (‖(ψ p).z‖ < s * (ψ p).t ↔ ‖p.z‖ < s * p.t) := by
    intro s p hs
    have hs' : 0 < Real.arsinh s := Real.arsinh_pos_iff.2 hs
    have h1 := mem_thickening_setOf_z_eq_zero_iff hs' p
    have h2 := mem_thickening_setOf_z_eq_zero_iff hs' (ψ p)
    rw [Real.sinh_arsinh] at h1 h2
    rw [← h1, ← h2, Metric.mem_thickening_iff_infEDist_lt, Metric.mem_thickening_iff_infEDist_lt]
    conv_lhs => rw [← hax, Metric.infEDist_image ψ.isometry]
  have hq : ∀ p : Hyperbolic.UpperHalfSpace, p.z ≠ 0 → ‖p.z‖ < r * p.t →
      ψ p = affineMatrix u 0 • p := by
    intro p hp hpr
    have hz' := h p hp hpr
    rw [← axial_eq_affineMatrix_smul]
    refine Hyperbolic.UpperHalfSpace.ext ?_ ?_
    · rw [hz', UpperHalfSpace.axial_z]
    · have hp0 := norm_pos_iff.2 hp
      have hψ0 : 0 < ‖(ψ p).z‖ := norm_pos_iff.2 (hz' ▸ mul_ne_zero (Complex.exp_ne_zero u) hp)
      have h1 := (hth (‖p.z‖ / p.t) p (div_pos hp0 p.t_pos)).not.2 (by
        rw [div_mul_cancel₀ _ p.t_pos.ne']; exact lt_irrefl _)
      have h2 := (hth (‖(ψ p).z‖ / (ψ p).t) p (div_pos hψ0 (ψ p).t_pos)).not.1 (by
        rw [div_mul_cancel₀ _ (ψ p).t_pos.ne']; exact lt_irrefl _)
      rw [UpperHalfSpace.axial_t, ← Complex.norm_exp]
      rw [not_lt, hz', norm_mul, div_mul_eq_mul_div, div_le_iff₀ p.t_pos] at h1
      rw [not_lt, hz', norm_mul, div_mul_eq_mul_div, div_le_iff₀ (ψ p).t_pos] at h2
      have h3 : ‖p.z‖ * (‖Complex.exp u‖ * p.t) = ‖p.z‖ * (ψ p).t := by linarith
      exact (mul_left_cancel₀ hp0.ne' h3).symm
  have hU : IsOpen {p : Hyperbolic.UpperHalfSpace | p.z ≠ 0 ∧ ‖p.z‖ < r * p.t} :=
    (isOpen_ne_fun hz continuous_const).inter (isOpen_lt hz.norm (continuous_const.mul ht))
  have hne : {p : Hyperbolic.UpperHalfSpace | p.z ≠ 0 ∧ ‖p.z‖ < r * p.t}.Nonempty :=
    ⟨Hyperbolic.UpperHalfSpace.mk ((r / 2 : ℝ) : ℂ) 1 one_pos, by simpa using hr.ne', by
      simp only [UpperHalfSpace.mk_z, UpperHalfSpace.mk_t, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      exact half_lt_self hr⟩
  have := eq_of_forall_mem_apply_eq (f := ψ) (g := moebius (affineMatrix u 0)) hU hne
    fun p hp => hq p hp.1 hp.2
  rw [this, axial_eq_affineMatrix_smul]
  rfl

/-- **Link with the tube ends of the library.** Two complex numbers are the lifted holonomies of
the generators of the group of the end exactly when the end is a tube end with these complex
lengths in the sense of the library, which asks in addition that the holonomies are translations
along the geodesic composed with rotations about it. -/
theorem hasLiftedHolonomy_iff (E : TorusEnd S) (P : DevelopingPair S.homeomorph) (u v : ℂ) :
    E.HasLiftedHolonomy P u v ↔ P.IsTubeEnd E.m E.l u v := by
  constructor
  · rintro ⟨N, g, r, ζ, ⟨hm, hl, g₁, g₂, h2, h1⟩, ⟨hN, hcov⟩, hζ, hexp, hadd⟩
    refine ⟨g₁, g₂, g, r, N, ζ, h2, h1, hm, hl, hN, hcov, fun p => ?_, hζ, hexp, hadd⟩
    have hr : 0 < Real.sinh r := by
      obtain ⟨q, hq⟩ := (horoball_nonempty g₂).mono h2
      have h3 := (hN.subset (mem_image_of_mem P.dev hq)).1
      rw [mem_thickening_smul_setOf_z_eq_zero_iff] at h3
      exact pos_of_mul_pos_left ((norm_nonneg _).trans_lt h3) (g⁻¹ • P.dev q).t_pos.le
    have key : ∀ (γ : S.universalCovering.Γ) (w : ℂ),
        γ.1 '' N = N →
        (∀ q ∈ N, ζ (γ.1 q) = ζ q + w) →
        ∀ p, P.hol γ (g • p) = g • UpperHalfSpace.axial w p := by
      intro γ w hγ hw p
      have h4 := apply_eq_axial (ψ := moebius g⁻¹ * P.hol γ * moebius g) (u := w) hr
        (fun q hq0 hq => ?_) p
      · rw [← h4]
        exact (smul_inv_smul g _).symm
      have h5 : g • q ∈ P.dev '' N := by
        rw [hN]
        refine ⟨?_, ?_⟩
        · rw [mem_thickening_smul_setOf_z_eq_zero_iff, inv_smul_smul]
          exact hq
        · rintro ⟨q', hq', hqq'⟩
          exact hq0 (MulAction.injective g hqq' ▸ hq')
      obtain ⟨x, hx, hxq⟩ := h5
      have h6 := P.dev_apply γ x
      have h7 : γ.1 x ∈ N :=
        hγ ▸ mem_image_of_mem _ hx
      have h8 := hexp _ h7
      have h9 := hexp _ hx
      rw [hw x hx, Complex.exp_add, ← h9, hxq, inv_smul_smul] at h8
      rw [hxq] at h6
      change (g⁻¹ • P.hol γ (g • q)).z = _
      rw [← h6, mul_comm]
      exact h8
    exact ⟨key _ _ hm (fun q hq => (hadd q hq).1) p, key _ _ hl (fun q hq => (hadd q hq).2) p⟩
  · rintro ⟨g₁, g₂, g, r, N, ζ, h2, h1, hm, hl, hN, hcov, -, hζ, hexp, hadd⟩
    exact ⟨N, g, r, ζ, ⟨hm, hl, g₁, g₂, h2, h1⟩, ⟨hN, hcov⟩, hζ, hexp, hadd⟩

/-- At an end where the structure has lifted holonomies `u` and `v` for the generators, the
holonomies are not both trivial. -/
theorem hol_ne_one_of_isTubeEnd (E : TorusEnd S) {P : DevelopingPair S.homeomorph} {u v : ℂ}
    (h : P.IsTubeEnd E.m E.l u v) : P.hol E.m ≠ 1 ∨ P.hol E.l ≠ 1 := by
  have hli := DevelopingPair.IsTubeEnd.linearIndependent E.isCuspGenerators h
  obtain ⟨-, -, g, -, -, -, -, -, -, -, -, -, hax, -⟩ := h
  have key : ∀ (h : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) (w : ℂ), h = 1 →
      (∀ p, h (g • p) = g • UpperHalfSpace.axial w p) → Complex.exp w = 1 := by
    rintro _ w rfl hw
    have h1 := congrArg UpperHalfSpace.z (MulAction.injective g
      (hw (Hyperbolic.UpperHalfSpace.mk 1 1 one_pos)))
    rw [UpperHalfSpace.axial_z] at h1
    simpa using h1.symm
  by_contra hcon
  push Not at hcon
  exact not_exp_eq_one_and_of_linearIndependent hli
    ⟨key _ _ hcon.1 fun p => (hax p).1, key _ _ hcon.2 fun p => (hax p).2⟩

/-- **Lifted holonomies give a tube.** An end with lifted holonomies has the form of a tube. -/
theorem hasTubeForm_of_hasLiftedHolonomy (E : TorusEnd S) {P : DevelopingPair S.homeomorph}
    {u v : ℂ} (h : E.HasLiftedHolonomy P u v) : E.HasTubeForm P := by
  have h' := (E.hasLiftedHolonomy_iff P u v).1 h
  refine ⟨E.hol_ne_one_of_isTubeEnd h', ?_⟩
  obtain ⟨g₁, g₂, g, r, N, ζ, h2, h1, hm, hl, hN, hcov, hax, -⟩ := h'
  exact ⟨N, _, r, ⟨hm, hl, g₁, g₂, h2, h1⟩,
    Geodesic.Sanity.smul g _ (Geodesic.Sanity.verticalLine 0),
    image_axis fun p => (hax p).1, image_axis fun p => (hax p).2, hN, hcov⟩

/-- **The tube form means lifted holonomies.** An end has the form of a tube exactly when the
generators of its group have lifted holonomies. -/
theorem hasTubeForm_iff_exists_hasLiftedHolonomy (E : TorusEnd S)
    (P : DevelopingPair S.homeomorph) : E.HasTubeForm P ↔ ∃ u v, E.HasLiftedHolonomy P u v := by
  refine ⟨fun h => ?_, fun ⟨u, v, h⟩ => E.hasTubeForm_of_hasLiftedHolonomy h⟩
  obtain ⟨u, v, huv⟩ := h.exists_isTubeEnd
  exact ⟨u, v, (E.hasLiftedHolonomy_iff P u v).2 huv⟩

/-! ### The coefficient -/

/-- Completeness near the end is the notion with which the library defines the generalized Dehn
surgery coefficient. -/
theorem isCompleteNear_iff (E : TorusEnd S) (P : DevelopingPair S.homeomorph) :
    E.IsCompleteNear P ↔ P.IsCompleteNear E.m E.l := by
  constructor
  · rintro ⟨N, ⟨hm, hl, g₁, g₂, h2, h1⟩, h⟩
    exact ⟨g₁, g₂, N, h2, h1, hm, hl, h⟩
  · rintro ⟨g₁, g₂, N, h2, h1, hm, hl, h⟩
    exact ⟨N, ⟨hm, hl, g₁, g₂, h2, h1⟩, h⟩

/-- The coefficient `∞` means that the structure is complete near the end. -/
theorem hasSurgeryCoefficient_infty_iff (E : TorusEnd S) (P : DevelopingPair S.homeomorph) :
    E.HasSurgeryCoefficient P OnePoint.infty ↔ E.IsCompleteNear P := by
  constructor
  · rintro (⟨h, -⟩ | ⟨-, a, b, u, v, h, -⟩)
    · exact h
    · exact absurd h.symm (OnePoint.coe_ne_infty _)
  · exact fun h => Or.inl ⟨h, rfl⟩

/-- **Finite coefficients are those of the library.** A pair of real numbers is the coefficient of
`P` at the end exactly when `P` is not complete near the end and the pair is its generalized Dehn
surgery coefficient in the sense of the library. -/
theorem hasSurgeryCoefficient_coe_iff (E : TorusEnd S) (P : DevelopingPair S.homeomorph) (x y : ℝ) :
    E.HasSurgeryCoefficient P ((x, y) : ℝ × ℝ) ↔
      ¬ E.IsCompleteNear P ∧ P.HasDehnSurgeryCoefficient E.m E.l ((x, y) : ℝ × ℝ) := by
  constructor
  · rintro (⟨-, h⟩ | ⟨hE, a, b, u, v, h, huv, hab⟩)
    · exact absurd h (OnePoint.coe_ne_infty _)
    · rw [hasLiftedHolonomy_iff] at huv
      refine ⟨hE, E.isCuspGenerators, Or.inr ?_⟩
      rcases hab with hab | hab
      · exact ⟨a, b, u, v, h, E.hol_ne_one_of_isTubeEnd huv, huv, hab⟩
      · exact ⟨a, b, -u, -v, h, E.hol_ne_one_of_isTubeEnd huv, huv.neg, by
          linear_combination -hab⟩
  · rintro ⟨hE, -, ⟨h, -⟩ | ⟨a, b, u, v, h, -, huv, hab⟩⟩
    · exact absurd h (OnePoint.coe_ne_infty _)
    · exact Or.inr ⟨hE, a, b, u, v, h, (E.hasLiftedHolonomy_iff P u v).2 huv, Or.inl hab⟩

/-- **The coefficient is unique up to sign**: two coefficients of a structure at one end are equal
or opposite. -/
theorem HasSurgeryCoefficient.eq_or_eq_neg {E : TorusEnd S} {P : DevelopingPair S.homeomorph}
    {d d' : OnePoint (ℝ × ℝ)} (h : E.HasSurgeryCoefficient P d)
    (h' : E.HasSurgeryCoefficient P d') : d' = d ∨ d' = d.map Neg.neg := by
  induction d using OnePoint.rec with
  | infty =>
    rw [hasSurgeryCoefficient_infty_iff] at h
    induction d' using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe q => exact absurd h ((E.hasSurgeryCoefficient_coe_iff P q.1 q.2).1 h').1
  | coe p =>
    obtain ⟨hE, hp⟩ := (E.hasSurgeryCoefficient_coe_iff P p.1 p.2).1 h
    induction d' using OnePoint.rec with
    | infty => exact absurd ((E.hasSurgeryCoefficient_infty_iff P).1 h') hE
    | coe q => exact hp.eq_or_eq_neg ((E.hasSurgeryCoefficient_coe_iff P q.1 q.2).1 h').2

/-- **Reversing the geodesic.** The coefficients `(x, y)` and `(-x, -y)` occur together. -/
theorem HasSurgeryCoefficient.neg {E : TorusEnd S} {P : DevelopingPair S.homeomorph} {x y : ℝ}
    (h : E.HasSurgeryCoefficient P ((x, y) : ℝ × ℝ)) :
    E.HasSurgeryCoefficient P ((-x, -y) : ℝ × ℝ) := by
  rw [hasSurgeryCoefficient_coe_iff] at h ⊢
  exact ⟨h.1, h.2.neg⟩

/-- The coefficient `(0, 0)` never occurs. -/
theorem not_hasSurgeryCoefficient_zero (E : TorusEnd S) (P : DevelopingPair S.homeomorph) :
    ¬ E.HasSurgeryCoefficient P (((0 : ℝ), (0 : ℝ)) : ℝ × ℝ) := by
  rw [hasSurgeryCoefficient_coe_iff]
  exact fun h => DevelopingPair.not_hasDehnSurgeryCoefficient_zero P _ _ h.2

/-- **Value at the complete structure.** The complete structure `S` has the coefficient `∞` at every
end and no other. -/
theorem hasSurgeryCoefficient_developingPair_iff (E : TorusEnd S) (d : OnePoint (ℝ × ℝ)) :
    E.HasSurgeryCoefficient S.developingPair d ↔ d = OnePoint.infty := by
  have hE : E.HasSurgeryCoefficient S.developingPair OnePoint.infty :=
    (E.hasSurgeryCoefficient_infty_iff _).2 (isCompleteNear_of_isComplete E
      (DevelopingPair.isComplete_developingPair S))
  constructor
  · intro h
    rcases hE.eq_or_eq_neg h with h | h
    · exact h
    · exact h
  · rintro rfl
    exact hE

/-- **The filling curve has trivial holonomy.** If the coefficient is a pair `(p, q)` of integers,
the holonomy of `m ^ p * l ^ q` is trivial: this is the curve that bounds a disc in the manifold
obtained by the Dehn filling with slope `(p, q)`. -/
theorem HasSurgeryCoefficient.hol_zpow_mul_zpow {E : TorusEnd S} {P : DevelopingPair S.homeomorph}
    {p q : ℤ} (h : E.HasSurgeryCoefficient P (((p : ℝ), (q : ℝ)) : ℝ × ℝ)) :
    P.hol ((E.m : S.Γ) ^ p * (E.l : S.Γ) ^ q) = 1 :=
  ((E.hasSurgeryCoefficient_coe_iff P p q).1 h).2.hol_zpow_mul_zpow

/-- **Existence.** A structure has a coefficient at an end exactly when it is complete near the end
or the end has the form of a tube. -/
theorem exists_hasSurgeryCoefficient_iff_isCompleteNear_or_hasTubeForm (E : TorusEnd S)
    (P : DevelopingPair S.homeomorph) :
    (∃ d, E.HasSurgeryCoefficient P d) ↔ E.IsCompleteNear P ∨ E.HasTubeForm P := by
  constructor
  · rintro ⟨d, ⟨h, -⟩ | ⟨-, a, b, u, v, -, h, -⟩⟩
    · exact Or.inl h
    · exact Or.inr (E.hasTubeForm_of_hasLiftedHolonomy h)
  · rintro (h | h)
    · exact ⟨_, (E.hasSurgeryCoefficient_infty_iff P).2 h⟩
    · obtain ⟨u, v, huv⟩ := h.exists_isTubeEnd
      obtain ⟨x, y, hxy⟩ := DevelopingPair.exists_hasDehnSurgeryCoefficient_of_isTubeEnd
        E.isCuspGenerators (E.hol_ne_one_of_isTubeEnd huv) huv
      exact ⟨_, (E.hasSurgeryCoefficient_coe_iff P x y).2 ⟨h.not_isCompleteNear, hxy⟩⟩

/-- **The coefficient of the library.** The coefficient defined here is the generalized Dehn surgery
coefficient of the library. -/
theorem hasSurgeryCoefficient_iff_hasDehnSurgeryCoefficient {E : TorusEnd S}
    {P : DevelopingPair S.homeomorph} (d : OnePoint (ℝ × ℝ)) :
    E.HasSurgeryCoefficient P d ↔ P.HasDehnSurgeryCoefficient E.m E.l d := by
  induction d using OnePoint.rec with
  | infty =>
    rw [hasSurgeryCoefficient_infty_iff, DevelopingPair.hasDehnSurgeryCoefficient_infty_iff,
      isCompleteNear_iff]
    exact (and_iff_right E.isCuspGenerators).symm
  | coe p =>
    refine (E.hasSurgeryCoefficient_coe_iff P p.1 p.2).trans ⟨And.right, fun hp => ⟨?_, hp⟩⟩
    obtain ⟨-, ⟨hd, -⟩ | ⟨a, b, u, v, -, -, huv, -⟩⟩ := id hp
    · exact absurd hd (OnePoint.coe_ne_infty _)
    · exact (E.hasTubeForm_of_hasLiftedHolonomy
        ((E.hasLiftedHolonomy_iff P u v).2 huv)).not_isCompleteNear

/-- A matrix that acts on `H³` as a conjugate of another one is parabolic exactly when that one
is. -/
theorem isParabolic_iff_of_smul_smul {A B k : SL(2, ℂ)}
    (h : ∀ p : Hyperbolic.UpperHalfSpace, A • k • p = k • B • p) :
    (A : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ↔ (B : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic := by
  have hB : ((k * B * k⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ↔
      (B : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic := by
    rw [← Matrix.isParabolic_conj_iff (m := (B : Matrix (Fin 2) (Fin 2) ℂ)) (k : GL (Fin 2) ℂ),
      ← Matrix.coe_units_inv]
    rfl
  rw [← hB]
  rcases eq_or_eq_neg_of_forall_smul_eq A (k * B * k⁻¹) fun p => by
    rw [mul_smul, mul_smul, ← h, smul_inv_smul] with e | e
  · rw [e]
  · rw [e, Matrix.isParabolic_neg_iff]

/-- **Parabolic holonomy.** At an end that has the form of a cusp or of a tube, the coefficient is
`∞` exactly when the holonomy of the first generator is parabolic. -/
theorem hasSurgeryCoefficient_infty_iff_isParabolic {E : TorusEnd S}
    {P : DevelopingPair S.homeomorph} (h : E.HasCuspForm P ∨ E.HasTubeForm P) :
    E.HasSurgeryCoefficient P OnePoint.infty ↔
      ∃ A : SL(2, ℂ), (∀ p, P.hol E.m p = A • p) ∧
        (A : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic := by
  rw [hasSurgeryCoefficient_infty_iff]
  rcases h with h | h
  · refine ⟨fun _ => ?_, fun _ => h.isCompleteNear⟩
    obtain ⟨g, a, b, hab, hm, hl, -⟩ := E.isCuspGenerators
    obtain ⟨k, ψ, T, -, -, hkm, hkl, hψ⟩ := CompleteEnd.exists_isCuspSection hab hm hl h 0
    obtain ⟨w, w', hw, hkw, -⟩ := hψ.exists_shift hab hm hl hkm hkl
    have hA (p : Hyperbolic.UpperHalfSpace) :
        (k * affineMatrix 0 w * k⁻¹) • k • p = k • affineMatrix 0 w • p := by
      rw [mul_smul, inv_smul_smul, mul_smul]
    refine ⟨k * affineMatrix 0 w * k⁻¹, fun p => ?_, (isParabolic_iff_of_smul_smul hA).2 ?_⟩
    · obtain ⟨q, rfl⟩ : ∃ q, k • q = p := ⟨_, smul_inv_smul k p⟩
      rw [hkw, hA, ← shift_axial_eq_affineMatrix_smul, UpperHalfSpace.axial_zero]
    · obtain ⟨h00, h01, h10, h11⟩ := affineMatrix_apply 0 w
      rw [Matrix.isParabolic_iff_of_upperTriangular h10, h00, h11, h01]
      simpa using hw.ne_zero 0
  · refine ⟨fun h' => absurd h' h.not_isCompleteNear, fun ⟨A, hA, hpar⟩ => ?_⟩
    obtain ⟨u, v, -, -, g, -, -, -, -, -, -, -, -, -, hu, -⟩ := h.exists_isTubeEnd
    obtain ⟨-, h01, h10, -⟩ := affineMatrix_apply u 0
    rw [isParabolic_iff_of_smul_smul (B := affineMatrix u 0) (k := g) fun p => by
      rw [← hA, (hu p).1, axial_eq_affineMatrix_smul],
      Matrix.isParabolic_iff_of_upperTriangular h10, h01, zero_mul] at hpar
    exact absurd rfl hpar.2

/-! ### Other generators of the group of an end -/

section ChangeBasis

variable (E : TorusEnd S) {p q r s : ℤ} (h : p * s - q * r = 1 ∨ p * s - q * r = -1)

/-- The same end with the generators `m ^ p * l ^ q` and `m ^ r * l ^ s` of its group, where
`p s - q r = ± 1`. -/
noncomputable def changeBasis : TorusEnd S :=
  ⟨(E.m : S.Γ) ^ p * (E.l : S.Γ) ^ q, (E.m : S.Γ) ^ r * (E.l : S.Γ) ^ s,
    E.isCuspGenerators.zpow_mul_zpow h⟩

/-- The neighbourhoods of an end do not depend on the generators. -/
theorem isRegion_changeBasis_iff {N : Set Hyperbolic.UpperHalfSpace} :
    (E.changeBasis h).IsRegion N ↔ E.IsRegion N := by
  let H : Subgroup S.Γ :=
    { carrier := {γ | γ.1 '' N = N}
      mul_mem' := fun {γ γ'} (hγ : γ.1 '' N = N) (hγ' : γ'.1 '' N = N) => by
        change (fun x => γ.1 (γ'.1 x)) '' N = N
        rw [← image_image γ.1, hγ', hγ]
      one_mem' := image_id N
      inv_mem' := fun {γ} (hγ : γ.1 '' N = N) => by
        change (γ.1⁻¹ : Hyperbolic.UpperHalfSpace ≃ᵢ _) '' N = N
        conv_lhs => rw [← hγ, image_image]
        simp }
  have key : (((E.m : S.Γ) ^ p * (E.l : S.Γ) ^ q) ∈ H ∧ ((E.m : S.Γ) ^ r * (E.l : S.Γ) ^ s) ∈ H) ↔
      (E.m : S.Γ) ∈ H ∧ (E.l : S.Γ) ∈ H := by
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨e1, e2⟩ := E.isCuspGenerators.zpow_mul_zpow_zpow p q r s
      have h3 : (E.m : S.Γ) ^ (p * s - q * r) ∈ H :=
        e1 ▸ H.mul_mem (H.zpow_mem h1 s) (H.zpow_mem h2 (-q))
      have h4 : (E.l : S.Γ) ^ (p * s - q * r) ∈ H :=
        e2 ▸ H.mul_mem (H.zpow_mem h1 (-r)) (H.zpow_mem h2 p)
      rcases h with h | h
      · rw [h, zpow_one] at h3 h4
        exact ⟨h3, h4⟩
      · rw [h, zpow_neg, zpow_one, H.inv_mem_iff] at h3 h4
        exact ⟨h3, h4⟩
    · exact fun ⟨h1, h2⟩ => ⟨H.mul_mem (H.zpow_mem h1 p) (H.zpow_mem h2 q),
        H.mul_mem (H.zpow_mem h1 r) (H.zpow_mem h2 s)⟩
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨(key.1 ⟨h1, h2⟩).1, (key.1 ⟨h1, h2⟩).2, h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨(key.2 ⟨h1, h2⟩).1, (key.2 ⟨h1, h2⟩).2, h3⟩⟩

/-- Completeness near an end does not depend on the generators of its group. -/
theorem isCompleteNear_changeBasis_iff (P : DevelopingPair S.homeomorph) :
    (E.changeBasis h).IsCompleteNear P ↔ E.IsCompleteNear P := by
  simp only [IsCompleteNear, isRegion_changeBasis_iff]

variable {E} in
/-- **The coefficient transforms as a pair of coordinates in the homology of the torus**: if the
coefficient with respect to `m` and `l` is `(p x + r y, q x + s y)`, it is `(x, y)` with respect to
`m ^ p * l ^ q` and `m ^ r * l ^ s`. -/
theorem HasSurgeryCoefficient.changeBasis {P : DevelopingPair S.homeomorph} {x y : ℝ}
    (hc : E.HasSurgeryCoefficient P ((p * x + r * y, q * x + s * y) : ℝ × ℝ)) :
    (E.changeBasis h).HasSurgeryCoefficient P ((x, y) : ℝ × ℝ) := by
  rcases hc with ⟨-, hd⟩ | ⟨hE, a, b, u, v, hd, huv, hab⟩
  · exact absurd hd (OnePoint.coe_ne_infty _)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OnePoint.coe_injective hd)
    refine Or.inr ⟨(isCompleteNear_changeBasis_iff E h P).not.2 hE, x, y, p * u + q * v,
      r * u + s * v, rfl, (hasLiftedHolonomy_iff _ _ _ _).2
        (((E.hasLiftedHolonomy_iff P u v).1 huv).zpow_mul_zpow p q r s), ?_⟩
    have e : (x : ℂ) * (p * u + q * v) + y * (r * u + s * v) =
        ((p * x + r * y : ℝ) : ℂ) * u + ((q * x + s * y : ℝ) : ℂ) * v := by
      push_cast
      ring
    rwa [e]

end ChangeBasis

/-! ### The model deformation of a cusp -/

/-- If the group of `X` consists of horizontal translations, then the subsets of `H³` whose images
are the neighbourhoods of a torus end contain all points of large height. -/
theorem IsRegion.exists_setOf_lt_subset {E : TorusEnd S} {N : Set Hyperbolic.UpperHalfSpace}
    (hN : E.IsRegion N)
    (hΓ : ∀ γ ∈ S.Γ, ∃ c : ℂ, ∀ p : Hyperbolic.UpperHalfSpace,
      γ p = Hyperbolic.UpperHalfSpace.mk (p.z + c) p.t p.t_pos) :
    ∃ T : ℝ, {p | T < p.t} ⊆ N := by
  obtain ⟨hm, -, g₁, g₂, h2, h1⟩ := hN
  obtain ⟨c, hc⟩ := hΓ _ E.m.2
  have hc0 : c ≠ 0 := by
    rintro rfl
    refine E.isCuspGenerators.ne_one.1 (Subtype.ext (IsometryEquiv.ext fun p => ?_))
    rw [hc]
    exact Hyperbolic.UpperHalfSpace.ext (add_zero _) rfl
  obtain ⟨T, -, hT⟩ := exists_forall_lt_t_smul_mem_horoball (g₀ := 1) hc0
    (fun p => by rw [one_smul, one_smul]; exact hc p) h2 h1 hm
  exact ⟨T, fun p hp => h2 (by simpa using hT p hp)⟩

/-- **An incomplete end.** The model deformation of a cusp with parameter `w ≠ 0` is not complete
near the end: the points of a vertical line have a Cauchy sequence that leaves every compact set. -/
theorem not_isCompleteNear_cuspDeformation (E : TorusEnd S)
    (hΓ : ∀ γ ∈ S.Γ, ∃ c : ℂ, ∀ p : Hyperbolic.UpperHalfSpace,
      γ p = Hyperbolic.UpperHalfSpace.mk (p.z + c) p.t p.t_pos) {w : ℂ} (hw : w ≠ 0) :
    ¬ E.IsCompleteNear (DevelopingPair.cuspDeformation hΓ w) := by
  rintro ⟨N, hN, h⟩
  obtain ⟨T, hT⟩ := hN.exists_setOf_lt_subset hΓ
  obtain ⟨u, hu, hc, hlim⟩ := ComparisonTheorems.CompleteEnd.exists_cauchy_forall_not_tendsto hΓ hw T
  obtain ⟨x, hx⟩ := h u (fun n => image_mono hT (hu n)) hc
  exact hlim x hx

section Translations

variable (E : TorusEnd S) (hΓ : ∀ γ ∈ S.Γ, ∃ c : ℂ, IsTranslationBy γ c)

/-- If the generators of the group of an end are horizontal translations, the two translation
vectors are linearly independent over the real numbers. -/
theorem linearIndependent_of_isTranslationBy {a b : ℂ} (hm : IsTranslationBy E.m a)
    (hl : IsTranslationBy E.l b) : LinearIndependent ℝ ![a, b] := by
  obtain ⟨g, a', b', hab, hm', hl', -⟩ := E.isCuspGenerators
  have key : ∀ {γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace} {c c' : ℂ},
      IsTranslationBy γ c → (∀ p, γ (g • p) = g • UpperHalfSpace.shift c' p) →
      ∀ p : Hyperbolic.UpperHalfSpace, translation c (g • p) =
        g • Hyperbolic.UpperHalfSpace.mk (p.z + c') p.t p.t_pos := fun hγ hγ' p => by
    rw [translation_apply, ← hγ]
    exact hγ' p
  have h0 := lower_left_eq_zero_of_translation_smul (hab.ne_zero 0) (key hm hm')
  have hdet := g.det_coe
  rw [Matrix.det_fin_two, h0, mul_zero, sub_zero] at hdet
  rw [translation_vector_eq h0 (key hm hm'), translation_vector_eq h0 (key hl hl')]
  exact linearIndependent_mul_left (pow_ne_zero 2 (left_ne_zero_of_mul_eq_one hdet)) hab

include hΓ in
/-- The generators of the group of an end are translations by two linearly independent vectors when
the group consists of horizontal translations. -/
theorem exists_isTranslationBy : ∃ a b : ℂ, LinearIndependent ℝ ![a, b] ∧
    IsTranslationBy E.m a ∧ IsTranslationBy E.l b :=
  let ⟨a, ha⟩ := hΓ _ E.m.2
  let ⟨b, hb⟩ := hΓ _ E.l.2
  ⟨a, b, E.linearIndependent_of_isTranslationBy ha hb, ha, hb⟩

/-- **Example.** In the model deformation of a cusp with parameter `w ≠ 0` the end has the form of a
tube, about the geodesic from `-1 / w` to the point at infinity. -/
theorem hasTubeForm_cuspDeformation {w : ℂ} (hw : w ≠ 0) :
    E.HasTubeForm (DevelopingPair.cuspDeformation hΓ w) :=
  let ⟨_, _, _, ha, hb⟩ := E.exists_isTranslationBy hΓ
  E.hasTubeForm_of_hasLiftedHolonomy
    ((E.hasLiftedHolonomy_iff _ _ _).2 (DevelopingPair.isTubeEnd_cuspDeformation hΓ ha hb hw))

/-- **Non-example.** In the model deformation of a cusp with parameter `w ≠ 0` the end does not have
the form of a cusp. -/
theorem not_hasCuspForm_cuspDeformation {w : ℂ} (hw : w ≠ 0) :
    ¬ E.HasCuspForm (DevelopingPair.cuspDeformation hΓ w) :=
  let ⟨_, _, hab, ha, hb⟩ := E.exists_isTranslationBy hΓ
  DevelopingPair.not_isCuspEnd_cuspDeformation hΓ ha hb hw hab

/-- **Values.** Let the generators of the group of the end be the translations by `a` and `b`. In
the model deformation with parameter `w ≠ 0` the coefficients of the end are the two pairs `(x, y)`
of real numbers with `x w a + y w b = ± 2 π i`. -/
theorem hasSurgeryCoefficient_cuspDeformation_iff {w a b : ℂ} (hw : w ≠ 0)
    (hm : IsTranslationBy E.m a) (hl : IsTranslationBy E.l b) (d : OnePoint (ℝ × ℝ)) :
    E.HasSurgeryCoefficient (DevelopingPair.cuspDeformation hΓ w) d ↔
      ∃ x y : ℝ, d = ((x, y) : ℝ × ℝ) ∧
        (x * (w * a) + y * (w * b) = 2 * Real.pi * Complex.I ∨
          x * (w * a) + y * (w * b) = -(2 * Real.pi * Complex.I)) := by
  have hab := E.linearIndependent_of_isTranslationBy hm hl
  constructor
  · intro h
    induction d using OnePoint.rec with
    | infty =>
      exact absurd ((E.hasSurgeryCoefficient_infty_iff _).1 h)
        (E.not_isCompleteNear_cuspDeformation hΓ hw)
    | coe p =>
      exact ⟨p.1, p.2, rfl, ((E.hasSurgeryCoefficient_coe_iff _ p.1 p.2).1 h).2
        |>.mul_add_mul_of_cuspDeformation hΓ hm hl hw hab⟩
  · rintro ⟨x, y, rfl, h⟩
    exact Or.inr ⟨E.not_isCompleteNear_cuspDeformation hΓ hw, x, y, w * a, w * b, rfl,
      (E.hasLiftedHolonomy_iff _ _ _).2 (DevelopingPair.isTubeEnd_cuspDeformation hΓ hm hl hw), h⟩

include hΓ in
/-- **Every coefficient but `(0, 0)` occurs** at an end of a manifold whose group consists of
horizontal translations. -/
theorem exists_hasSurgeryCoefficient_iff (d : OnePoint (ℝ × ℝ)) :
    (∃ P : DevelopingPair S.homeomorph, E.HasSurgeryCoefficient P d) ↔
      d ≠ (((0 : ℝ), (0 : ℝ)) : ℝ × ℝ) := by
  constructor
  · rintro ⟨P, hP⟩ rfl
    exact E.not_hasSurgeryCoefficient_zero P hP
  · intro hd
    obtain ⟨a, b, hab, ha, hb⟩ := E.exists_isTranslationBy hΓ
    induction d using OnePoint.rec with
    | infty => exact ⟨S.developingPair, (E.hasSurgeryCoefficient_infty_iff _).2
        (isCompleteNear_of_isComplete E (DevelopingPair.isComplete_developingPair S))⟩
    | coe p =>
      have hne : (p.1 : ℂ) * a + p.2 * b ≠ 0 := fun h => hd (by
        obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hab p.1 p.2 (by
          simpa only [Complex.real_smul] using h)
        exact congrArg _ (Prod.ext h1 h2))
      refine ⟨DevelopingPair.cuspDeformation hΓ (2 * Real.pi * Complex.I / (p.1 * a + p.2 * b)),
        (E.hasSurgeryCoefficient_cuspDeformation_iff hΓ
          (div_ne_zero Complex.two_pi_I_ne_zero hne) ha hb _).2 ⟨p.1, p.2, rfl, Or.inl ?_⟩⟩
      field_simp

include hΓ in
/-- **Complete near an end, but not complete.** When the group consists of horizontal translations,
the map `(z, t) ↦ (z, t + 1)` develops the hyperbolic structure of the part of `X` above the height
`1`, carried to the whole of `X`. For this structure the end has the form of a cusp, and the other
end of `X`, at the height `1`, is not complete. -/
theorem exists_hasCuspForm_not_isComplete :
    ∃ P : DevelopingPair S.homeomorph, E.HasCuspForm P ∧ ¬ P.IsComplete :=
  CompleteEnd.exists_isCuspEnd_not_isComplete hΓ E.m E.l

include hΓ in
/-- A structure can be complete near one end and not complete. -/
theorem exists_isCompleteNear_not_isComplete :
    ∃ P : DevelopingPair S.homeomorph, E.IsCompleteNear P ∧ ¬ P.IsComplete :=
  let ⟨P, h, hP⟩ := E.exists_hasCuspForm_not_isComplete hΓ
  ⟨P, h.isCompleteNear, hP⟩

/-! ### The collar of a cusp

The collar of a cusp is the part of the cusp below some height, a product of a torus and an interval
of finite length. It is an end that does not have one of the two forms and has no coefficient. -/

/-- The holonomy of the collar of a cusp consists of the translations of the cusp. -/
theorem isTranslationBy_hol_cuspCollar (σ : ℝ) {γ : S.Γ} {c : ℂ} (hc : IsTranslationBy γ c) :
    IsTranslationBy ((DevelopingPair.cuspCollar hΓ 0 σ).hol γ) c := fun p => by
  rw [DevelopingPair.cuspCollar_hol, DevelopingPair.cuspDeformation_zero]
  exact hc p

/-- **An end that is neither complete nor a tube: the collar of a cusp.** The collar is not complete
near the end: the points of a vertical line contain a Cauchy sequence that leaves every compact
set. -/
theorem not_isCompleteNear_cuspCollar {σ : ℝ} (hσ : σ ≠ 0) :
    ¬ E.IsCompleteNear (DevelopingPair.cuspCollar hΓ 0 σ) := by
  rintro ⟨N, hN, h⟩
  obtain ⟨T, hT⟩ := hN.exists_setOf_lt_subset hΓ
  obtain ⟨u, hu, hc, hlim⟩ :=
    ComparisonTheorems.CompleteEnd.exists_cauchy_forall_not_tendsto_cuspCollar hΓ hσ T
  obtain ⟨x, hx⟩ := h u (fun n => image_mono hT (hu n)) hc
  exact hlim x hx

/-- **Non-example.** The end of the collar of a cusp does not have the form of a cusp: the developed
image lies below some height, and no horoball below this height is invariant under the holonomy. -/
theorem not_hasCuspForm_cuspCollar {σ : ℝ} (hσ : σ ≠ 0) :
    ¬ E.HasCuspForm (DevelopingPair.cuspCollar hΓ 0 σ) := by
  rintro ⟨-, -, k, N, -, -, hmN, -, -, hdev⟩
  obtain ⟨a, b, hab, hm, -⟩ := E.exists_isTranslationBy hΓ
  have hk : (DevelopingPair.cuspCollar hΓ 0 σ).hol E.m '' horoball k = horoball k := by
    rw [← hdev, image_image]
    conv_rhs => rw [← hmN, image_image]
    exact image_congr fun p _ => ((DevelopingPair.cuspCollar hΓ 0 σ).dev_apply E.m p).symm
  obtain ⟨T, -, hT⟩ := exists_forall_lt_t_smul_mem_horoball (g₀ := 1) (hab.ne_zero 0)
    (fun p => by rw [one_smul, one_smul]; exact isTranslationBy_hol_cuspCollar hΓ σ hm p)
    subset_rfl subset_rfl hk
  have hσ' := abs_pos.2 hσ
  have hpos : 0 < max T (1 / |σ|) + 1 := by positivity
  obtain ⟨p, -, hp⟩ := hdev.superset (hT (Hyperbolic.UpperHalfSpace.mk 0 _ hpos)
    ((le_max_left _ _).trans_lt (lt_add_one _)))
  change cuspDev 0 (Hyperbolic.UpperHalfSpace.squeeze σ p) = (1 : SL(2, ℂ)) • _ at hp
  rw [cuspDev_zero, one_smul] at hp
  have h := Hyperbolic.UpperHalfSpace.abs_mul_squeeze_t_lt σ p
  rw [hp, Hyperbolic.UpperHalfSpace.mk_t] at h
  nlinarith [mul_le_mul_of_nonneg_left (le_max_right T (1 / |σ|)) hσ'.le,
    mul_one_div_cancel hσ'.ne']

/-- **Non-example.** The end of the collar of a cusp does not have the form of a tube: its holonomy
preserves no geodesic. -/
theorem not_hasTubeForm_cuspCollar (σ : ℝ) :
    ¬ E.HasTubeForm (DevelopingPair.cuspCollar hΓ 0 σ) := by
  rintro ⟨-, N, A, r, -, hA, hmA, -⟩
  obtain ⟨a, b, hab, hm, -⟩ := E.exists_isTranslationBy hΓ
  exact image_ne_of_shift (g := 1) (hab.ne_zero 0)
    (fun p => by rw [one_smul, one_smul]; exact isTranslationBy_hol_cuspCollar hΓ σ hm p) hA hmA

/-- **Non-example.** The end of the collar of a cusp has no coefficient, finite or infinite. -/
theorem not_hasSurgeryCoefficient_cuspCollar {σ : ℝ} (hσ : σ ≠ 0) (d : OnePoint (ℝ × ℝ)) :
    ¬ E.HasSurgeryCoefficient (DevelopingPair.cuspCollar hΓ 0 σ) d := by
  rintro (⟨h, -⟩ | ⟨-, a, b, u, v, -, h, -⟩)
  · exact E.not_isCompleteNear_cuspCollar hΓ hσ h
  · exact E.not_hasTubeForm_cuspCollar hΓ σ (E.hasTubeForm_of_hasLiftedHolonomy h)

end Translations

/-! ### Folded ends

Two hyperbolic structures on the square cusp whose developing maps send a neighbourhood of the end
onto a horoball and onto a deleted neighbourhood of a geodesic, but not injectively and not as a
covering. -/

section FoldedEnds

open Published2.DehnSurgery CompleteEnd

/-- **Property.** If an end has the form of a cusp, then the holonomy is injective on the group of
the end. -/
theorem HasCuspForm.eq_zero_of_hol_eq_one {E : TorusEnd S} {P : DevelopingPair S.homeomorph}
    (h : E.HasCuspForm P) {x y : ℤ} (hxy : P.hol ((E.m : S.Γ) ^ x * (E.l : S.Γ) ^ y) = 1) :
    x = 0 ∧ y = 0 := by
  obtain ⟨-, g, -, N, hg, -, hm, hl, hinj, -⟩ := h
  let K : Subgroup S.Γ :=
    { carrier := {γ | (γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) '' N = N}
      one_mem' := image_id N
      mul_mem' := fun {γ γ'} (h : _ = _) (h' : _ = _) => by
        rw [mem_ofPred_eq]
        conv_rhs => rw [← h, ← h', image_image]
        rfl
      inv_mem' := fun {γ} (h : _ = _) => by
        rw [mem_ofPred_eq]
        conv_lhs => rw [← h, image_image]
        exact (image_congr fun p _ => IsometryEquiv.symm_apply_apply
          (γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) p).trans (image_id N) }
  obtain ⟨p, hp⟩ := (horoball_nonempty g).mono hg
  have hK : (E.m : S.Γ) ^ x * (E.l : S.Γ) ^ y ∈ K := K.mul_mem (K.zpow_mem hm x) (K.zpow_mem hl y)
  have hγp := (show _ = _ from hK).subset (mem_image_of_mem _ hp)
  refine E.zpow_mul_zpow_eq_one (Subtype.ext (S.free _ (Subtype.property _) p (hinj hγp hp ?_)))
  refine (P.dev_apply _ p).trans ?_
  rw [hxy]
  rfl

/-- **Non-example: injectivity matters.** The developing map of the folded cusp maps the points of
the square cusp above the height one onto a horoball, but the end does not have the form of a cusp:
the first generator has trivial holonomy. -/
theorem not_hasCuspForm_foldedCusp :
    ¬ (⟨meridian, longitude, Published2.DehnSurgery.isCuspGenerators⟩ :
      TorusEnd squareCusp).HasCuspForm foldedCusp :=
  fun h => one_ne_zero (h.eq_zero_of_hol_eq_one (x := 1) (y := 0) (by
    rw [zpow_one, zpow_zero, mul_one]
    exact foldedCusp_hol_meridian)).1

/-- **Non-example: the covering matters.** The developing map of the folded tube maps the points of
the square cusp above the height one onto a deleted neighbourhood of a geodesic that the holonomies
of the generators preserve, but the end does not have the form of a tube: the developing map is not
a covering map near the end. -/
theorem not_hasTubeForm_foldedTube :
    ¬ (⟨meridian, longitude, Published2.DehnSurgery.isCuspGenerators⟩ :
      TorusEnd squareCusp).HasTubeForm foldedTube := by
  rintro ⟨-, N, A, r, hN, -, -, -, -, h⟩
  obtain ⟨T, hT⟩ := hN.exists_setOf_lt_subset Published2.DehnSurgery.exists_apply_eq
  exact not_isCoveringMapOn_foldedTube hT h

end FoldedEnds

end ComparisonTheorems.DehnSurgery.TorusEnd
