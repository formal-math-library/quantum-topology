import Canon.Topology.PointedTop
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The wedge of countably many copies of a based space

The functor which sends a based space `K` to the wedge of countably many copies of `K` acts
continuously on the spaces of based maps, for the compact-open topologies, and it carries continuous
families over locally compact spaces to continuous families.  Its evaluation map is not jointly
continuous for the product topology, already on the circle.

## Main statements

* `ComplementaryLemmas.copies`: the wedge of copies of `K` indexed by the natural numbers.
* `ComplementaryLemmas.copiesFunctor`: the functor.
* `ComplementaryLemmas.continuous_copiesMap_family`: it carries continuous families over a locally compact
  space to continuous families.
* `ComplementaryLemmas.continuous_copiesMap`: it acts continuously on spaces of maps.
* `ComplementaryLemmas.not_continuous_copies_eval`: its evaluation is not jointly continuous on the circle.
-/

universe u

open CategoryTheory Topology OnePoint PointedTop

noncomputable section

namespace ComplementaryLemmas

/-- The wedge of copies of a based space `K`, one for each natural number: the quotient of `K × ℕ`
by the copies of the base point. -/
def copies (K : PointedTop.{u}) : PointedTop.{u} :=
  ⟨Quot fun p q : K × ℕ => p.1 = K.base ∧ q.1 = K.base, Quot.mk _ (K.base, 0)⟩

/-- The point `x` of the copy of `K` with number `n`. -/
def inCopy {K : PointedTop.{u}} (n : ℕ) (x : K) : copies K := Quot.mk _ (x, n)

variable {K L : PointedTop.{u}}

/-- Two points of the wedge agree if they are the same point of the same copy, or both the base
point. -/
theorem inCopy_eq_iff {n m : ℕ} {x y : K} :
    inCopy n x = inCopy m y ↔ (x = y ∧ n = m) ∨ (x = K.base ∧ y = K.base) := by
  constructor
  · intro h
    have key : ∀ p q : K × ℕ, Relation.EqvGen
        (fun p q : K × ℕ => p.1 = K.base ∧ q.1 = K.base) p q →
        p = q ∨ (p.1 = K.base ∧ q.1 = K.base) := by
      intro p q hpq
      induction hpq with
      | rel p q h => exact Or.inr h
      | refl p => exact Or.inl rfl
      | symm p q _ ih => exact ih.imp Eq.symm And.symm
      | trans p q r _ _ ih₁ ih₂ =>
        rcases ih₁ with rfl | ⟨hp, hq⟩
        · exact ih₂
        · rcases ih₂ with rfl | ⟨-, hr⟩
          · exact Or.inr ⟨hp, hq⟩
          · exact Or.inr ⟨hp, hr⟩
    exact (key _ _ (Quot.eqvGen_exact h)).imp (fun e => Prod.mk.inj e) id
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Quot.sound ⟨rfl, rfl⟩

/-- The base point of each copy is the base point of the wedge. -/
theorem inCopy_base (n : ℕ) : inCopy n K.base = (copies K).base := Quot.sound ⟨rfl, rfl⟩

/-- The inclusion of a copy is continuous. -/
theorem continuous_inCopy (n : ℕ) : Continuous (inCopy n : K → copies K) :=
  continuous_quot_mk.comp (continuous_id.prodMk continuous_const)

/-- A set in the wedge is open if its trace on each copy is. -/
theorem isOpen_copies_iff {U : Set (copies K)} : IsOpen U ↔ ∀ n, IsOpen (inCopy n ⁻¹' U) := by
  refine ⟨fun h n => h.preimage (continuous_inCopy n), fun h => ?_⟩
  refine isQuotientMap_quot_mk.isOpen_preimage.1 ?_
  have e : (Quot.mk _ ⁻¹' U : Set (K × ℕ)) = ⋃ n, (inCopy n ⁻¹' U) ×ˢ {n} := by
    ext ⟨x, n⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff,
      exists_eq_right']
    rfl
  rw [e]
  exact isOpen_iUnion fun n => (h n).prod (isOpen_discrete _)

/-- A set in the wedge is closed if its trace on each copy is. -/
theorem isClosed_copies_iff {S : Set (copies K)} :
    IsClosed S ↔ ∀ n, IsClosed (inCopy n ⁻¹' S) := by
  simp only [← isOpen_compl_iff, isOpen_copies_iff, Set.preimage_compl]

/-- The wedge of countably many copies of a compactly generated space is compactly generated. -/
theorem uCompactlyGeneratedSpace_copies [UCompactlyGeneratedSpace.{u} K] :
    UCompactlyGeneratedSpace.{u} (copies K) :=
  uCompactlyGeneratedSpace_of_isOpen fun _ hU => isOpen_copies_iff.2 fun n =>
    UCompactlyGeneratedSpace.isOpen fun S s => hU S ⟨_, (continuous_inCopy n).comp s.continuous⟩

/-- The map of wedges of a based map: it acts in each copy. -/
def copiesMap (f : K ⟶ L) : copies K ⟶ copies L :=
  ⟨⟨Quot.map (Prod.map f.1 id) fun _ _ h =>
      ⟨(congrArg f.1 h.1).trans f.2, (congrArg f.1 h.2).trans f.2⟩,
    continuous_quot_lift _ (continuous_quot_mk.comp (f.1.continuous.prodMap continuous_id))⟩,
    Quot.sound ⟨f.2, rfl⟩⟩

/-- The map of wedges sends the point `x` of a copy to the point `f x` of the same copy. -/
theorem copiesMap_inCopy (f : K ⟶ L) (n : ℕ) (x : K) :
    (copiesMap f).1 (inCopy n x) = inCopy n (f.1 x) := rfl

/-- The retraction of the wedge to one copy, which sends the other copies to the base point. -/
def toCopy (n : ℕ) : copies K → K :=
  Quot.lift (fun p : K × ℕ => if p.2 = n then p.1 else K.base) fun p q h => by
    rw [h.1, h.2, ite_self, ite_self]

/-- The retraction to a copy is the identity on it. -/
theorem toCopy_inCopy (n : ℕ) (x : K) : toCopy n (inCopy n x) = x := if_pos rfl

/-- The retraction to a copy is continuous. -/
theorem continuous_toCopy (n : ℕ) : Continuous (toCopy n : copies K → K) := by
  refine continuous_quot_lift _ (continuous_iff_continuousAt.2 fun ⟨x, m⟩ => ?_)
  have h : (fun p : K × ℕ => if p.2 = n then p.1 else K.base) =ᶠ[𝓝 (x, m)]
      fun p => if m = n then p.1 else K.base := by
    filter_upwards [(isOpen_discrete {m}).preimage continuous_snd |>.mem_nhds rfl] with p hp
    rw [show p.2 = m from hp]
  refine ContinuousAt.congr ?_ h.symm
  split_ifs
  · exact continuousAt_fst
  · exact continuousAt_const

/-- The trace of a compact set on a copy is compact. -/
theorem isCompact_preimage_inCopy [T1Space K] {C : Set (copies K)} (hC : IsCompact C) (n : ℕ) :
    IsCompact (inCopy n ⁻¹' C : Set K) := by
  have hr : IsClosed (Set.range (inCopy n : K → copies K)) := by
    refine isClosed_copies_iff.2 fun m => ?_
    rcases eq_or_ne m n with rfl | hm
    · rw [Set.preimage_range]
      exact isClosed_univ
    · convert isClosed_singleton (x := K.base) using 1
      ext x
      simp only [Set.mem_preimage, Set.mem_range, Set.mem_singleton_iff, inCopy_eq_iff]
      constructor
      · rintro ⟨y, ⟨-, h⟩ | ⟨-, h⟩⟩
        · exact absurd h.symm hm
        · exact h
      · rintro rfl
        exact ⟨K.base, Or.inr ⟨rfl, rfl⟩⟩
  have e : (inCopy n ⁻¹' C : Set K) = toCopy n '' (C ∩ Set.range (inCopy n)) := by
    ext x
    constructor
    · intro hx
      exact ⟨inCopy n x, ⟨hx, x, rfl⟩, toCopy_inCopy n x⟩
    · rintro ⟨_, ⟨hy, y, rfl⟩, rfl⟩
      rw [toCopy_inCopy]
      exact hy
  rw [e]
  exact (hC.inter_right hr).image (continuous_toCopy n)

/-- A compact set of the wedge lies in finitely many copies. -/
theorem finite_copies_of_isCompact [T1Space K] {C : Set (copies K)} (hC : IsCompact C) :
    {n | ∃ x : K, x ≠ K.base ∧ inCopy n x ∈ C}.Finite := by
  set N := {n | ∃ x : K, x ≠ K.base ∧ inCopy n x ∈ C} with hN
  have : Nonempty K := ⟨K.base⟩
  choose! x hx hxC using fun n (hn : n ∈ N) => hn
  have hcl : ∀ M ⊆ N, IsClosed ((fun n => inCopy n (x n)) '' M : Set (copies K)) := by
    refine fun M hM => isClosed_copies_iff.2 fun m => ?_
    refine Set.Subsingleton.isClosed fun y hy z hz => ?_
    have key : ∀ y : K, inCopy m y ∈ (fun n => inCopy n (x n)) '' M → y = x m := by
      rintro y ⟨n, hn, e⟩
      rcases inCopy_eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨h, -⟩
      · rfl
      · exact absurd h (hx n (hM hn))
    exact (key y hy).trans (key z hz).symm
  have hS : IsCompact ((fun n => inCopy n (x n)) '' N : Set (copies K)) := by
    refine hC.of_isClosed_subset (hcl N subset_rfl) ?_
    rintro _ ⟨n, hn, rfl⟩
    exact hxC n hn
  have hD : DiscreteTopology ((fun n => inCopy n (x n)) '' N : Set (copies K)) := by
    refine discreteTopology_iff_isOpen_singleton.2 fun s => ?_
    rw [← isClosed_compl_iff]
    have e : ({s}ᶜ : Set ((fun n => inCopy n (x n)) '' N : Set (copies K))) =
        Subtype.val ⁻¹' ((fun n => inCopy n (x n)) '' {n ∈ N | inCopy n (x n) ≠ s.1}) := by
      ext t
      obtain ⟨n, hn, e⟩ := t.2
      constructor
      · intro ht
        exact ⟨n, ⟨hn, fun h => ht (Subtype.ext (e.symm.trans h))⟩, e⟩
      · rintro ⟨m, ⟨hm, h⟩, e'⟩ hts
        exact h (e'.trans (congrArg Subtype.val hts))
    rw [e]
    exact (hcl _ fun n hn => hn.1).preimage continuous_subtype_val
  refine Set.Finite.of_finite_image (hS.finite ⟨hD⟩) fun n hn m hm e => ?_
  rcases inCopy_eq_iff.1 e with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · exact absurd h (hx n hn)

/-- The functor which sends a based space to the wedge of countably many copies of it. -/
def copiesFunctor : PointedTop.{u} ⥤ PointedTop.{u} where
  obj := copies
  map := copiesMap
  map_id _ := Subtype.ext (ContinuousMap.ext fun p => Quot.inductionOn p fun _ => rfl)
  map_comp _ _ := Subtype.ext (ContinuousMap.ext fun p => Quot.inductionOn p fun _ => rfl)

/-- The functor carries continuous families of based maps over a locally compact space to continuous
families. -/
theorem continuous_copiesMap_family {T : Type*} [TopologicalSpace T] [LocallyCompactSpace T]
    {f : T → (K ⟶ L)} (hf : Continuous fun p : T × K => (f p.1).1 p.2) :
    Continuous fun p : T × copies K => (copiesMap (f p.1)).1 p.2 := by
  refine isQuotientMap_quot_mk.continuous_lift_prod_right (continuous_quot_mk.comp
    (f := fun p : T × (K × ℕ) => ((f p.1).1 p.2.1, p.2.2)) ?_)
  exact (hf.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
    (continuous_snd.comp continuous_snd)

/-- The functor which sends a based space to the wedge of countably many copies of it acts
continuously on the spaces of based maps, with the compact-open topologies. -/
theorem continuous_copiesMap [T1Space K] :
    Continuous fun f : {f : C(K, L) // f K.base = L.base} => (copiesMap f).1 := by
  refine ContinuousMap.continuous_compactOpen.2 fun C hC U hU => ?_
  have hF := finite_copies_of_isCompact hC
  set F := {n | ∃ x : K, x ≠ K.base ∧ inCopy n x ∈ C}
  have hopen : IsOpen (⋂ n ∈ F, {f : {f : C(K, L) // f K.base = L.base} |
      Set.MapsTo f.1 (inCopy n ⁻¹' C) (inCopy n ⁻¹' U)}) :=
    hF.isOpen_biInter fun n _ => (ContinuousMap.isOpen_setOfPred_mapsTo
      (isCompact_preimage_inCopy hC n) (hU.preimage (continuous_inCopy n))).preimage
        continuous_subtype_val
  by_cases hb : (copies K).base ∈ C → (copies L).base ∈ U
  · convert hopen using 1
    ext f
    simp only [Set.mem_iInter]
    constructor
    · intro h n _ x hx
      exact h hx
    · rintro h ⟨x, n⟩ hx
      by_cases hn : n ∈ F
      · exact h n hn hx
      · have hx0 : x = K.base := by
          by_contra h0
          exact hn ⟨x, h0, hx⟩
        subst hx0
        have e : (copies K).base ∈ C := by
          rw [← inCopy_base n]
          exact hx
        have e' : (copiesMap f).1 (inCopy n K.base) = (copies L).base := by
          rw [inCopy_base]
          exact (copiesMap f).2
        exact (congrArg (· ∈ U) e').mpr (hb e)
  · convert isOpen_empty using 1
    refine Set.eq_empty_of_forall_notMem fun f hf => hb fun h => ?_
    rw [← (copiesMap f).2]
    exact hf h

section Sphere

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- The sphere: the one-point compactification of a finite-dimensional real vector space, based at
infinity. -/
abbrev sphereOf : PointedTop.{u} := ⟨OnePoint E, ∞⟩

variable {E}

/-- The space of based self-maps of the sphere, with the compact-open topology. -/
abbrev SelfMaps (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] : Type u :=
  {f : C(sphereOf E, sphereOf E) // f ∞ = ∞}

/-- The constant self-map of the sphere. -/
def constSelfMap (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] :
    SelfMaps E :=
  ⟨ContinuousMap.const _ ∞, rfl⟩

/-- The based self-map `y ↦ (r + ‖y - x‖) e` of the sphere. -/
def farMap (e : E) (he : ‖e‖ = 1) (r : ℝ) (x : E) : SelfMaps E :=
  ⟨⟨OnePoint.map fun y => (r + ‖y - x‖) • e, by
    refine OnePoint.continuous_map (by fun_prop) ?_
    simp only [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    refine tendsto_norm_atTop_iff_cobounded.1 ?_
    have h : Filter.Tendsto (fun y : E => r + ‖y - x‖) (Bornology.cobounded E) Filter.atTop := by
      refine Filter.tendsto_atTop_add_const_left _ _ ?_
      refine Filter.tendsto_atTop_mono (fun y => norm_sub_norm_le y x) ?_
      exact Filter.tendsto_atTop_add_const_right _ _ tendsto_norm_cobounded_atTop
    refine Filter.tendsto_atTop_mono (fun y => ?_) h
    rw [norm_smul, he, mul_one]
    exact le_abs_self _⟩, rfl⟩

/-- A neighbourhood of the constant map in the space of based self-maps of the sphere contains all
maps with values far from the origin. -/
theorem exists_far_subset {N : Set (SelfMaps E)} (hN : N ∈ 𝓝 (constSelfMap E)) :
    ∃ R : ℝ, ∀ f : SelfMaps E,
      (∀ x : OnePoint E, ∀ y : E, f.1 x = (y : OnePoint E) → R ≤ ‖y‖) → f ∈ N := by
  let l : Filter (SelfMaps E) :=
    (𝓝 (∞ : OnePoint E)).lift' fun U => {f | ∀ x : OnePoint E, f.1 x ∈ U}
  have hmono : Monotone fun U : Set (OnePoint E) =>
      {f : SelfMaps E | ∀ x : OnePoint E, f.1 x ∈ U} :=
    fun U V h f hf x => h (hf x)
  have hl : l ≤ 𝓝 (constSelfMap E) := by
    have h0 : Filter.Tendsto (fun f : SelfMaps E => f.1) l (𝓝 (constSelfMap E).1) := ?_
    · exact (Filter.tendsto_iff_comap.1 h0).trans (nhds_subtype_eq_comap (x := _)).ge
    refine ContinuousMap.tendsto_nhds_compactOpen.2 fun C _ U hU hC => ?_
    rcases C.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
    · exact Filter.Eventually.of_forall fun f => Set.mapsTo_empty _ _
    · have h := (Filter.mem_lift'_sets hmono).2 ⟨U, hU.mem_nhds (hC hc), subset_rfl⟩
      exact Filter.mem_of_superset h fun f hf x _ => hf x
  obtain ⟨U, hU, hUN⟩ := (Filter.mem_lift'_sets hmono).1 (hl hN)
  have h1 : ((↑) : E → OnePoint E) ⁻¹' U ∈ Bornology.cobounded E := by
    rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact,
      ← OnePoint.comap_coe_nhds_infty]
    exact Filter.preimage_mem_comap hU
  obtain ⟨R, -, hR⟩ := (Filter.hasBasis_cobounded_norm (E := E)).mem_iff.1 h1
  refine ⟨R, fun f hf => hUN fun x => ?_⟩
  induction h : f.1 x using OnePoint.rec with
  | infty => exact mem_of_mem_nhds hU
  | coe y => exact hR (hf x y h)

variable (E) in
/-- The evaluation map of the functor `K ↦ ⋁ K` (countably many copies) is not jointly continuous,
for the product topology, on the based self-maps of the sphere. -/
theorem not_continuous_copies_eval [Nontrivial E] :
    ¬ Continuous fun p : SelfMaps E × copies (sphereOf E) => (copiesMap p.1).1 p.2 := by
  intro hc
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  let U : Set (copies (sphereOf E)) :=
    {z | ∀ (n : ℕ) (y : E), z = inCopy n (y : OnePoint E) → (n : ℝ) + 1 < ‖y‖}
  have hU : IsOpen U := by
    refine isOpen_copies_iff.2 fun n => ?_
    have e : (inCopy (K := sphereOf E) n ⁻¹' U : Set (OnePoint E)) =
        ((↑) '' {y : E | ‖y‖ ≤ (n : ℝ) + 1})ᶜ := by
      ext x
      constructor
      · rintro hx ⟨y, hy, rfl⟩
        exact absurd (hx n y rfl) (not_lt.2 hy)
      · intro hx m y h
        rcases inCopy_eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨-, h⟩
        · exact not_le.1 fun hy => hx ⟨y, hy, rfl⟩
        · exact absurd h (OnePoint.coe_ne_infty y)
    rw [e, isOpen_compl_iff]
    have hb : IsCompact {y : E | ‖y‖ ≤ (n : ℝ) + 1} := by
      convert isCompact_closedBall (0 : E) ((n : ℝ) + 1) using 1
      ext y
      rw [mem_closedBall_zero_iff]
      rfl
    exact (hb.image OnePoint.continuous_coe).isClosed
  have hb : (constSelfMap E, (copies (sphereOf E)).base) ∈
      (fun p : SelfMaps E × copies (sphereOf E) => (copiesMap p.1).1 p.2) ⁻¹' U := by
    intro n y h
    rcases inCopy_eq_iff.1 (h.symm.trans (copiesMap _).2 |>.trans (inCopy_base 0).symm) with
      ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h (OnePoint.coe_ne_infty y)
    · exact absurd h (OnePoint.coe_ne_infty y)
  obtain ⟨N, V, hN, hV, hcN, hbV, hNV⟩ := isOpen_prod_iff.1 (hU.preimage hc) _ _ hb
  obtain ⟨R, hR⟩ := exists_far_subset (hN.mem_nhds hcN)
  obtain ⟨n, hn⟩ := exists_nat_ge R
  have hVn : (inCopy (K := sphereOf E) n ⁻¹' V : Set (OnePoint E)) ∈ 𝓝 (∞ : OnePoint E) :=
    (hV.preimage (continuous_inCopy n)).mem_nhds ((congrArg (· ∈ V) (inCopy_base n)).mpr hbV)
  have hx : ∃ x : E, inCopy (K := sphereOf E) n (x : OnePoint E) ∈ V := by
    have : NoncompactSpace E := NormedSpace.noncompactSpace ℝ E
    have := (OnePoint.denseRange_coe (X := E)).exists_mem_open
      (hV.preimage (continuous_inCopy n)) ⟨∞, mem_of_mem_nhds hVn⟩
    exact this
  obtain ⟨x, hx⟩ := hx
  have hmem : farMap e he ((n : ℝ) + 1) x ∈ N := by
    refine hR _ fun z y hzy => ?_
    induction z using OnePoint.rec with
    | infty => exact absurd hzy (OnePoint.infty_ne_coe y)
    | coe z =>
      have hy : ((n : ℝ) + 1 + ‖z - x‖) • e = y := OnePoint.coe_injective hzy
      rw [← hy, norm_smul, he, mul_one]
      refine le_trans ?_ (le_abs_self _)
      have := norm_nonneg (z - x)
      linarith
  have hlt := hNV (Set.mk_mem_prod hmem hx) n (((n : ℝ) + 1 + ‖x - x‖) • e) rfl
  rw [norm_smul, he, mul_one, sub_self, norm_zero, add_zero, Real.norm_of_nonneg (by positivity)]
    at hlt
  exact lt_irrefl _ hlt

end Sphere

end ComplementaryLemmas
