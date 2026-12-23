/-
Tests for the principal bundle of an ideal triangulation.
-/
import Canon.FiniteGauge.BundleMap
import Canon.Lemmas.FurtherTheory.PtolemyRepresentation.PuncturedTorus
import Canon.Lemmas.FurtherTheorems.PennerBundle.Classes
import Canon.Lemmas.FurtherTheorems.PennerBundle.EdgeAction
import Canon.FurtherTheorems.PennerBundle
import Canon.Teichmuller.IdealArc.Sanity
import Canon.Topology.PrincipalBundle.Sanity

/-!
# Tests for the principal bundle of an ideal triangulation

* An ideal arc connects the punctures at its two ends, which its class determines.
* The action multiplies the number of an arc by the values at its ends; on lambda lengths it changes
  the horocycles, and its orbits on the numbers of an ideal triangulation form a principal bundle.
* A morphism of principal bundles covers one continuous map of the bases.
* The maps of the mapping classes exist, are unique and compose; lambda lengths intertwine them.  The
  Dehn twist of the torus is computed.
* A homeomorphism induces one permutation of the punctures.
-/

namespace FurtherTheorems.PennerBundle.Sanity

open Topology Filter Teichmuller Surface.PointPush
open Teichmuller.DecoratedSanity Teichmuller.IdealArcSanity

universe u

variable {S Sbar : Type u} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-! ### The punctures that an arc connects -/

/-- **An example**: the negative real axis connects the punctures `0` and `∞`. -/
theorem connects_negativeAxis :
    Connects incl (IsotopyClass.mk negativeAxis) zeroPuncture inftyPuncture :=
  ⟨axisArc, isEmbedding_axisArc, by rw [range_axisArc], tendsto_axisArc.1, tendsto_axisArc.2⟩

/-- An arc may be read in either direction. -/
theorem connects_symm {c : IsotopyClass S} {q₀ q₁ : Puncture ι} (h : Connects ι c q₀ q₁) :
    Connects ι c q₁ q₀ := by
  obtain ⟨a, ha, rfl, h₀, h₁⟩ := h
  refine ⟨⟨fun t => a (-t), by fun_prop⟩, ha.comp (Homeomorph.neg ℝ).isEmbedding, ?_,
    h₁.comp tendsto_neg_atBot_atTop, h₀.comp tendsto_neg_atTop_atBot⟩
  exact congrArg _ ((Homeomorph.neg ℝ).surjective.range_comp a)

/-- **The ends of an arc** of a punctured surface belong to its class. -/
theorem connects_unique (hS : Surface.IsPuncturedSurface ι g n) {c : IsotopyClass S}
    {q₀ q₁ p₀ p₁ : Puncture ι} (h : Connects ι c q₀ q₁) (h' : Connects ι c p₀ p₁) :
    p₀ = q₀ ∧ p₁ = q₁ ∨ p₀ = q₁ ∧ p₁ = q₀ := by
  obtain ⟨a, ha, rfl, h₀, h₁⟩ := h
  obtain ⟨b, hb, hab, k₀, k₁⟩ := h'
  exact eq_or_swap_of_mk_eq hS ha hb hab.symm h₀ h₁ k₀ k₁

/-- **Failures**: the negative real axis does not connect `0` and `1`, nor `0` with itself. -/
theorem not_connects_negativeAxis :
    ¬ Connects incl (IsotopyClass.mk negativeAxis) zeroPuncture onePuncture ∧
      ¬ Connects incl (IsotopyClass.mk negativeAxis) zeroPuncture zeroPuncture := by
  have h01 : onePuncture ≠ zeroPuncture := fun h => by
    simpa using OnePoint.coe_injective (congrArg Subtype.val h)
  have h1 : onePuncture ≠ inftyPuncture := fun h =>
    OnePoint.coe_ne_infty _ (congrArg Subtype.val h)
  constructor
  · intro h
    rcases connects_unique isPuncturedSurface_incl connects_negativeAxis h with ⟨-, h⟩ | ⟨h, -⟩
    · exact h1 h
    · exact inftyPuncture_ne h.symm
  · intro h
    rcases connects_unique isPuncturedSurface_incl connects_negativeAxis h with ⟨-, h⟩ | ⟨h, -⟩
    · exact inftyPuncture_ne h.symm
    · exact inftyPuncture_ne h.symm

/-- The ends of an ideal arc are the punctures that it connects. -/
theorem exists_connects {A : Set S} (hA : IsIdealArc ι A) :
    ∃ q₀ q₁ : Puncture ι, Connects ι (IsotopyClass.mk A) q₀ q₁ := by
  obtain ⟨a, ha, rfl, ⟨q₀, hq₀, h₀⟩, ⟨q₁, hq₁, h₁⟩, -⟩ := hA
  exact ⟨⟨q₀, hq₀⟩, ⟨q₁, hq₁⟩, a, ha, rfl, h₀, h₁⟩

/-- **A loop**: both ends of the circle about `1` through `0` run to the puncture `0`. -/
theorem connects_bigLoop :
    Connects incl (IsotopyClass.mk bigLoop) zeroPuncture zeroPuncture := by
  obtain ⟨a, ha, har, ⟨q₀, hq₀, h₀⟩, ⟨q₁, hq₁, h₁⟩, -⟩ :=
    (isIdealArc_bigLoop : IsIdealArc incl bigLoop)
  have key : ∀ {q : OnePoint ℂ} {l : Filter ℝ} [l.NeBot], q ∉ Set.range incl →
      Tendsto (fun t => incl (a t)) l (𝓝 q) → q = zeroPuncture.1 := fun {q l} _ hq h => by
    have hc : IsClosed ((↑) '' Metric.sphere (1 : ℂ) 1 : Set (OnePoint ℂ)) :=
      ((isCompact_sphere _ _).image OnePoint.continuous_coe).isClosed
    obtain ⟨z, hz, rfl⟩ := hc.mem_of_tendsto h (.of_forall fun t => by
      have ht : a t ∈ bigLoop := har.subset (Set.mem_range_self t)
      exact ⟨(a t : ℂ), mem_sphere_iff_norm.2 ht, rfl⟩)
    by_contra hne
    refine hq ⟨⟨z, mem_twicePuncturedPlane.2 ⟨fun h => hne (by rw [h]; rfl), ?_⟩⟩, rfl⟩
    rintro rfl
    simp at hz
  obtain rfl := key hq₀ h₀
  obtain rfl := key hq₁ h₁
  exact ⟨a, ha, congrArg _ har, h₀, h₁⟩

/-- The empty class connects no punctures. -/
theorem not_connects_empty (q₀ q₁ : Puncture ι) : ¬ Connects ι (IsotopyClass.mk ∅) q₀ q₁ :=
  fun ⟨a, _, ha, _⟩ => mk_ne_mk_empty (Set.range_nonempty a) ha


/-! ### The action on the numbers of the arcs -/

/-- **The formula**: `f` multiplies the number of an arc by its values at the two ends. -/
theorem fibreAction_smul (hS : Surface.IsPuncturedSurface ι g n) {τ : Set (IsotopyClass S)}
    (f : Puncture ι → {r : ℝ // 0 < r}) (x : τ → {r : ℝ // 0 < r}) {c : τ} {q₀ q₁ : Puncture ι}
    (h : Connects ι c q₀ q₁) :
    letI := fibreAction ι τ
    (f • x) c = f q₀ * f q₁ * x c := by
  refine congrArg (· * x c) ?_
  have h' : ∃ q : Puncture ι × Puncture ι, Connects ι c q.1 q.2 := ⟨(q₀, q₁), h⟩
  rw [endValue, dif_pos h']
  rcases connects_unique hS h h'.choose_spec with ⟨e, e'⟩ | ⟨e, e'⟩
  · rw [e, e']
  · rw [e, e', mul_comm]

/-- **Numbers**: the values `2` at `0` and `3` at `∞` turn the number `5` of the negative real axis
into `30`. -/
theorem fibreAction_negativeAxis (f : Puncture incl → {r : ℝ // 0 < r})
    (hf₀ : f zeroPuncture = ⟨2, by norm_num⟩) (hf : f inftyPuncture = ⟨3, by norm_num⟩) :
    letI := fibreAction incl {IsotopyClass.mk negativeAxis}
    f • (fun _ => ⟨5, by norm_num⟩ : ({IsotopyClass.mk negativeAxis} : Set _) → {r : ℝ // 0 < r}) =
      fun _ => ⟨30, by norm_num⟩ := by
  funext ⟨c, hc⟩
  obtain rfl : c = _ := hc
  refine (fibreAction_smul isPuncturedSurface_incl f _ connects_negativeAxis).trans ?_
  rw [hf₀, hf]
  exact Subtype.ext (by norm_num)

/-- **A loop** at the puncture `0` has its number multiplied by the square of the value at `0`. -/
theorem fibreAction_bigLoop (f : Puncture incl → {r : ℝ // 0 < r})
    (x : ({IsotopyClass.mk bigLoop} : Set _) → {r : ℝ // 0 < r}) :
    letI := fibreAction incl {IsotopyClass.mk bigLoop}
    (f • x) ⟨_, rfl⟩ = f zeroPuncture ^ 2 * x ⟨_, rfl⟩ :=
  (fibreAction_smul isPuncturedSurface_incl f x (c := ⟨_, rfl⟩) connects_bigLoop).trans
    (by rw [pow_two])

/-- **Lambda lengths**: when the horocycle at every puncture `q` is divided by `f q ^ 2`, the lambda
lengths of the edges of an ideal triangulation change by the action of `f`. -/
theorem fibreAction_lambdaLength (hS : Surface.IsPuncturedSurface ι g n) {F : Type}
    {τ : Set (IsotopyClass S)} [Finite τ] (T : Surface.IdealTriangulation S F τ)
    (hT : ∀ c : τ, IsotopyClass.mk (T.edgeSet c) = c) (f : Puncture ι → {r : ℝ // 0 < r})
    {x y : DecoratedSpace ι} (hxy : y.forget = x.forget)
    (hf : ∀ q, y.horocycleLength q = x.horocycleLength q / f q ^ 2)
    {X Y : τ → {r : ℝ // 0 < r}} (hX : ∀ c, (X c : ℝ) = x.lambdaLength (T.edgeSet c))
    (hY : ∀ c, (Y c : ℝ) = y.lambdaLength (T.edgeSet c)) :
    letI := fibreAction ι τ
    f • X = Y := by
  obtain rfl : y = rescale f x := DecoratedSpace.ext hxy (funext hf)
  funext c
  obtain ⟨a, ha, har, ⟨q₀, hq₀, h₀⟩, q₁, hq₁, h₁⟩ := T.exists_embedding_edgeSet hS c
  refine (fibreAction_smul hS f X (q₀ := ⟨q₀, hq₀⟩) (q₁ := ⟨q₁, hq₁⟩)
    ⟨a, ha, by rw [har, hT], h₀, h₁⟩).trans (Subtype.ext ?_)
  have hδ := ((exists_homeomorph_lambdaLength hS T).2.1 x c).1
  rw [hY, Positive.val_mul, hX, ← har]
  exact (lambdaLength_rescale hS f ha (q₀ := ⟨q₀, hq₀⟩) (q₁ := ⟨q₁, hq₁⟩) h₀ h₁
    (har.symm ▸ hδ)).symm

/-- **The principal bundle**: the orbits on the numbers of an ideal triangulation are the fibres of
a principal bundle. -/
theorem isPrincipalBundle_fibreAction (hS : Surface.IsPuncturedSurface ι g n) {F : Type}
    {τ : Set (IsotopyClass S)} (T : Surface.IdealTriangulation S F τ)
    (hT : ∀ c : τ, IsotopyClass.mk (T.edgeSet c) = c) :
    letI := fibreAction ι τ
    IsPrincipalBundle (Puncture ι → {r : ℝ // 0 < r}) (Quotient.mk
      (MulAction.orbitRel (Puncture ι → {r : ℝ // 0 < r}) (τ → {r : ℝ // 0 < r}))) := by
  let := fibreAction ι τ
  obtain ⟨pt, hpt, hside⟩ := exists_cornerPuncture hS T
  refine isPrincipalBundle_edgeAction (side := T.side) T.side_surjective hpt fun f x i k => ?_
  obtain ⟨a, ha, har, h₀, h₁⟩ := hside i k
  exact fibreAction_smul hS f x ⟨a, ha, by rw [har, hT], h₀, h₁⟩

/-- **A failure**: on the numbers of a single arc the action is not free. -/
theorem not_free_fibreAction :
    letI := fibreAction incl {IsotopyClass.mk negativeAxis}
    ∃ f : Puncture incl → {r : ℝ // 0 < r}, f ≠ 1 ∧
      ∀ x : ({IsotopyClass.mk negativeAxis} : Set _) → {r : ℝ // 0 < r}, f • x = x := by
  classical
  have h1 : zeroPuncture ≠ onePuncture := fun h => by
    simpa using OnePoint.coe_injective (congrArg Subtype.val h)
  have h2 : inftyPuncture ≠ onePuncture := fun h => OnePoint.infty_ne_coe _ (congrArg Subtype.val h)
  refine ⟨Function.update 1 onePuncture ⟨2, two_pos⟩, fun h => ?_, fun x => ?_⟩
  · have := congrArg Subtype.val (congrFun h onePuncture)
    simp at this
  · funext ⟨c, hc⟩
    obtain rfl : c = _ := hc
    refine (fibreAction_smul isPuncturedSurface_incl _ x connects_negativeAxis).trans ?_
    simp [h1, h2]


/-! ### Morphisms of principal bundles -/

section Morphisms

variable {G : Type*} [Group G] [TopologicalSpace G] {P X P' X' P'' X'' : Type*}
  [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace P'] [TopologicalSpace X']
  [TopologicalSpace P''] [TopologicalSpace X''] [MulAction G P] [MulAction G P'] [MulAction G P'']
  {π : P → X} {π' : P' → X'} {π'' : P'' → X''}

/-- The identity of a principal bundle is a morphism, and so is the composite of two morphisms. -/
theorem isPrincipalBundleMorphism_id (h : IsPrincipalBundle G π) :
    IsPrincipalBundleMorphism G π π id ∧ ∀ {f : P → P'} {f' : P' → P''},
      IsPrincipalBundleMorphism G π π' f → IsPrincipalBundleMorphism G π' π'' f' →
        IsPrincipalBundleMorphism G π π'' (f' ∘ f) :=
  ⟨⟨h, h, continuous_id, fun _ _ => rfl⟩, fun h h' =>
    ⟨h.1, h'.2.1, h'.2.2.1.comp h.2.2.1, fun g p => by
      simp only [Function.comp_apply, h.2.2.2, h'.2.2.2]⟩⟩

/-- **The map of the bases**: a morphism covers exactly one map of the bases, which is continuous,
and it is a bijection from every fibre onto the fibre over the image point. -/
theorem existsUnique_base {f : P → P'} (h : IsPrincipalBundleMorphism G π π' f) :
    ∃ b : X → X', Continuous b ∧ (∀ p, π' (f p) = b (π p)) ∧
      (∀ b' : X → X', (∀ p, π' (f p) = b' (π p)) → b' = b) ∧
      ∀ x, Set.BijOn f (π ⁻¹' {x}) (π' ⁻¹' {b x}) := by
  obtain ⟨hπ, hπ', hf, hsmul⟩ := h
  have hb : ∀ p, π' (f p) = π' (f (Function.surjInv hπ.surjective (π p))) := fun p => by
    obtain ⟨g, hg⟩ := hπ.exists_smul_eq (Function.surjInv_eq hπ.surjective (π p))
    rw [← hπ'.map_smul g (f (Function.surjInv hπ.surjective (π p))), ← hsmul, hg]
  refine ⟨fun x => π' (f (Function.surjInv hπ.surjective x)), ?_, hb, fun b' hb' => ?_,
    fun x => ⟨fun p hp => ?_, fun p hp q hq hpq => ?_, fun p hp => ?_⟩⟩
  · exact hπ.isOpenQuotientMap.isQuotientMap.continuous_iff.2
      ((hπ'.isOpenQuotientMap.continuous.comp hf).congr hb)
  · funext x
    obtain ⟨p, rfl⟩ := hπ.surjective x
    rw [← hb', hb]
  · obtain rfl : π p = x := hp
    exact hb p
  · obtain ⟨g, rfl⟩ := hπ.exists_smul_eq ((show π p = x from hp).trans (show π q = x from hq).symm)
    rw [hπ'.eq_one_of_smul_eq ((hsmul g p).symm.trans hpq.symm), one_smul]
  · obtain ⟨g, hg⟩ := hπ'.exists_smul_eq (show π' (f (Function.surjInv hπ.surjective x)) = π' p
      from (show π' p = _ from hp).symm)
    refine ⟨g • Function.surjInv hπ.surjective x, ?_, (hsmul _ _).trans hg⟩
    exact (hπ.map_smul _ _).trans (Function.surjInv_eq hπ.surjective x)

/-- **An example and a failure**: translations are morphisms of the universal covering of the circle,
and the map `x ↦ 2 x` is none, although it covers a map of the circle. -/
theorem isPrincipalBundleMorphism_addCircle :
    (∀ c : ℝ, IsPrincipalBundleMorphism (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))
      ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle) fun x => x + c) ∧
    ¬ IsPrincipalBundleMorphism (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))
      ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle) fun x => 2 * x := by
  refine ⟨fun c => ⟨PrincipalBundleSanity.addCircle_coe, PrincipalBundleSanity.addCircle_coe,
    by fun_prop, fun g p => add_assoc _ _ _⟩, fun h => ?_⟩
  have := h.2.2.2 (.ofAdd ⟨1, AddSubgroup.mem_zmultiples 1⟩) 0
  change 2 * ((1 : ℝ) + 0) = 1 + 2 * 0 at this
  norm_num at this

/-- **The library's maps of bundles**: for a discrete structure group the morphisms are the maps of
principal bundles of `FiniteGauge.PrincipalBundleB`. -/
theorem isPrincipalBundleMorphism_iff {Γ : Type} [Group Γ] [TopologicalSpace Γᵐᵒᵖ]
    [DiscreteTopology Γᵐᵒᵖ] {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    (P : FiniteGauge.PrincipalBundleB Γ X) (P' : FiniteGauge.PrincipalBundleB Γ X')
    (f : P.TotalSpace → P'.TotalSpace) :
    IsPrincipalBundleMorphism Γᵐᵒᵖ P.proj P'.proj f ↔
      ∃ φ : FiniteGauge.PrincipalBundleB.ContinuousBundleMap P P', φ.toFun = f :=
  ⟨fun h => ⟨⟨f, h.2.2.1, h.2.2.2⟩, rfl⟩, fun ⟨φ, hφ⟩ => hφ ▸
    ⟨P.isQuotientCoveringMap.isPrincipalBundle, P'.isQuotientCoveringMap.isPrincipalBundle,
      φ.continuous_toFun, φ.map_smul'⟩⟩

end Morphisms

/-! ### The maps of the mapping classes -/

/-- The lambda lengths of a triangulation labelled by the classes of its edges are coordinates. -/
theorem exists_coordinates (hS : Surface.IsPuncturedSurface ι g n) {F : Type}
    {τ : Set (IsotopyClass S)} [Finite τ] (T : Surface.IdealTriangulation S F τ)
    (hT : ∀ c : τ, IsotopyClass.mk (T.edgeSet c) = c) :
    ∃ e : DecoratedSpace ι ≃ (τ → {r : ℝ // 0 < r}), (∀ x, e x = DecoratedSpace.lambdaCoord τ x) ∧
      ∀ x c, (e x c : ℝ) = x.lambdaLength (T.edgeSet c) := by
  refine ⟨Equiv.ofBijective _ (DecoratedSpace.lambdaCoord_bijective hS (hasLambdaCoordinates hS)
    (isIdealTriangulation_of_edgeSet T hT)), fun _ => rfl, fun x c => ?_⟩
  have h : IsotopyClass.mk (T.edgeSet c) ∈ τ := (hT c).symm ▸ c.2
  change (DecoratedSpace.lambdaCoord τ x c : ℝ) = _
  rw [← show (⟨_, h⟩ : τ) = c from Subtype.ext (hT c), DecoratedSpace.coe_lambdaCoord hS τ x h]
  simp only [hT]
  rfl

/-- **The Ptolemy map exists and is unique**: a flip from `σ` to `τ` has exactly one map, a bijection,
and it sends the lambda lengths of a decorated hyperbolic metric on `σ` to those on `τ`. -/
theorem existsUnique_isPtolemyMap (hS : Surface.IsPuncturedSurface ι g n)
    {σ τ : Set (IsotopyClass S)} (hσ : IsotopyClass.IsIdealTriangulation σ)
    (hτ : IsotopyClass.IsIdealTriangulation τ)
    (h : ∃ x y, IsotopyClass.IsPtolemyMove ⟨σ, x⟩ ⟨τ, y⟩) :
    ∃ P : (σ → {r : ℝ // 0 < r}) → τ → {r : ℝ // 0 < r}, IsPtolemyMap P ∧
      (∀ P', IsPtolemyMap P' → P' = P) ∧ Function.Bijective P ∧
      ∀ x : DecoratedSpace ι, P (DecoratedSpace.lambdaCoord σ x) = DecoratedSpace.lambdaCoord τ x := by
  obtain ⟨P, han, hP⟩ := exists_changeMap hS hσ hτ
  have hbij := (DecoratedSpace.lambdaCoord_bijective hS (hasLambdaCoordinates hS) hσ).2
  have hPP : IsPtolemyMap P := fun x y => by
    obtain ⟨x, rfl⟩ := hbij x
    rw [hP]
    exact isPtolemyMove_iff hS h x y
  obtain ⟨-, -, e, he, he', -⟩ := han
  exact ⟨P, hPP, fun P' hP' => funext fun x => (hPP x _).1 ((hP' x _).2 rfl),
    ⟨he.injective, Function.RightInverse.surjective he'⟩, hP⟩

open FurtherTheory.PtolemyRepresentation in
/-- **Numbers**: on the once-punctured torus the flip of the diagonal sends the numbers `1`, `2`, `5`
of the meridian, the longitude and the diagonal to `1`, `2`, `(1² + 2²) / 5 = 1`. -/
theorem isPtolemyMap_torus
    {P : (Set.range torusArc → {r : ℝ // 0 < r}) → Set.range torusArc' → {r : ℝ // 0 < r}}
    (hP : IsPtolemyMap P) :
    P (listWeights torusArc ![⟨1, one_pos⟩, ⟨2, two_pos⟩, ⟨5, by norm_num⟩]).2 =
      (listWeights torusArc' ![⟨1, one_pos⟩, ⟨2, two_pos⟩, ⟨1, one_pos⟩]).2 :=
  ((hP _ _).1 (isPtolemyMove_torus ![⟨1, one_pos⟩, ⟨2, two_pos⟩, ⟨5, by norm_num⟩]
    ![⟨1, one_pos⟩, ⟨2, two_pos⟩, ⟨1, one_pos⟩] rfl rfl (by
      change (1 : ℝ) = (1 ^ 2 + 2 ^ 2) / 5
      norm_num))).symm

/-- **A failure**: the identity is not the map of a flip. -/
theorem not_isPtolemyMap_id (τ : Set (IsotopyClass S)) :
    ¬ IsPtolemyMap (id : (τ → {r : ℝ // 0 < r}) → _) := fun h => by
  obtain ⟨F, E, T, T', f₁, f₂, k₁, k₂, x, y, -, -, hσ, hτ, hx, hy, -, hxy⟩ :=
    (h (fun _ => ⟨1, one_pos⟩) _).2 rfl
  have hx1 : ∀ e, x e = 1 := fun e => (hx e).symm.trans (dif_pos (hσ ▸ ⟨e, rfl⟩))
  have hy1 : ∀ e, y e = 1 := fun e => (hy e).symm.trans (dif_pos (hτ ▸ ⟨e, rfl⟩))
  simp only [hx1, hy1] at hxy
  norm_num at hxy

open FurtherTheory.PtolemyRepresentation in
/-- **The maps of the mapping classes on lambda lengths**: at an ideal triangulation exactly one map
is that of `m`.  It sends the lambda lengths of a decorated hyperbolic metric to those of the image
of the metric under the map at `⋆`. -/
theorem existsUnique_isMappingClassMap (hS : Surface.IsPuncturedSurface ι g n) {F : Type}
    {τ : Set (IsotopyClass S)} [Finite τ] (T : Surface.IdealTriangulation S F τ)
    (hT : ∀ c : τ, IsotopyClass.mk (T.edgeSet c) = c) (m : S ≃ₜ S) :
    ∃ ρ : (τ → {r : ℝ // 0 < r}) → τ → {r : ℝ // 0 < r}, IsMappingClassMap ι m (some τ) ρ ∧
      (∀ ρ', IsMappingClassMap ι m (some τ) ρ' → ρ' = ρ) ∧
      ∀ r : DecoratedSpace ι → DecoratedSpace ι, IsMappingClassMap ι m none r →
        ∀ (x : DecoratedSpace ι) (X Y : τ → {r : ℝ // 0 < r}),
        (∀ c, (X c : ℝ) = x.lambdaLength (T.edgeSet c)) →
        (∀ c, (Y c : ℝ) = (r x).lambdaLength (T.edgeSet c)) → ρ X = Y := by
  have hτ := isIdealTriangulation_of_edgeSet T hT
  obtain ⟨e, he, hcoord⟩ := exists_coordinates hS T hT
  have key : ∀ (x : DecoratedSpace ι) y,
      IsotopyClass.IsPtolemyComposite (mapWeights m ⟨τ, e x⟩) ⟨τ, y⟩ ↔
        y = e (DecoratedSpace.map m x) := fun x y => by
    have h := DecoratedSpace.reflTransGen_isPtolemyMove_iff hS (hasPtolemyRelation hS)
      (isIdealTriangulation_mapWeights (a := DecoratedSpace.lambdaPoint τ x) hτ m) hτ
      (DecoratedSpace.map m x) y
    rw [he, he]
    rwa [← mapWeights_lambdaPoint hS] at h
  have hρ : IsMappingClassMap ι m (some τ) fun X => e (DecoratedSpace.map m (e.symm X)) := fun X Y => by
    have h := key (e.symm X) Y
    rwa [e.apply_symm_apply] at h
  refine ⟨_, hρ, fun ρ' hρ' => funext fun X => (hρ X _).1 ((hρ' X _).2 rfl), ?_⟩
  rintro _ rfl x X Y hX hY
  obtain rfl : X = e x := funext fun c => Subtype.ext ((hX c).trans (hcoord x c).symm)
  change e (DecoratedSpace.map m (e.symm (e x))) = Y
  rw [e.symm_apply_apply]
  exact funext fun c => Subtype.ext ((hcoord _ c).trans (hY c).symm)

/-- **The action of the mapping classes** at an ideal triangulation: the identity has the identity as
its map, and the map of a composite is the composite of the maps. -/
theorem isMappingClassMap_trans (hS : Surface.IsPuncturedSurface ι g n) {F : Type}
    {τ : Set (IsotopyClass S)} [Finite τ] (T : Surface.IdealTriangulation S F τ)
    (hT : ∀ c : τ, IsotopyClass.mk (T.edgeSet c) = c) :
    IsMappingClassMap ι (Homeomorph.refl S) (some τ) id ∧
      ∀ (m m' : S ≃ₜ S) (ρ ρ' : (τ → {r : ℝ // 0 < r}) → τ → {r : ℝ // 0 < r}),
        IsMappingClassMap ι m (some τ) ρ → IsMappingClassMap ι m' (some τ) ρ' →
          IsMappingClassMap ι (m.trans m') (some τ) (ρ' ∘ ρ) := by
  obtain ⟨Φ, -, hΦ⟩ := exists_coordinates hS T hT
  have key : ∀ {m : S ≃ₜ S} {ρ : (τ → {r : ℝ // 0 < r}) → τ → {r : ℝ // 0 < r}},
      IsMappingClassMap ι m (some τ) ρ → ∀ x : DecoratedSpace ι,
        ρ (Φ x) = Φ (DecoratedSpace.map m x) := fun {m ρ} hρ x => by
    obtain ⟨ρ₀, -, h, hlam⟩ := existsUnique_isMappingClassMap hS T hT m
    rw [h ρ hρ]
    exact hlam _ rfl x _ _ (hΦ x) (hΦ _)
  constructor
  · obtain ⟨ρ, hρ, -⟩ := existsUnique_isMappingClassMap hS T hT (Homeomorph.refl S)
    convert hρ using 1
    funext X
    obtain ⟨x, rfl⟩ := Φ.surjective X
    rw [key hρ, DecoratedSpace.map_refl hS, id]
  · intro m m' ρ ρ' h h'
    obtain ⟨ρ'', hρ, -⟩ := existsUnique_isMappingClassMap hS T hT (m.trans m')
    convert hρ using 1
    funext X
    obtain ⟨x, rfl⟩ := Φ.surjective X
    rw [key hρ, Function.comp_apply, key h, key h', DecoratedSpace.map_trans hS]

/-- **The action of the mapping classes** at `⋆`: the identity has the identity as its map, and the
map of a composite is the composite of the maps.  The horocycle at a puncture `q` is carried to the
puncture `π q`, where it keeps its length. -/
theorem isMappingClassMap_star (hS : Surface.IsPuncturedSurface ι g n) :
    IsMappingClassMap ι (Homeomorph.refl S) none id ∧
      (∀ (m m' : S ≃ₜ S) (r r' : DecoratedSpace ι → DecoratedSpace ι),
        IsMappingClassMap ι m none r → IsMappingClassMap ι m' none r' →
          IsMappingClassMap ι (m.trans m') none (r' ∘ r)) ∧
      ∀ (m : S ≃ₜ S) (π : Equiv.Perm (Puncture ι)) (r : DecoratedSpace ι → DecoratedSpace ι),
        IsPuncturePermutation ι m π → IsMappingClassMap ι m none r → ∀ x q,
          (r x).horocycleLength (π q) = x.horocycleLength q := by
  refine ⟨funext fun x => (DecoratedSpace.map_refl hS x).symm, ?_, ?_⟩
  · rintro m m' _ _ rfl rfl
    exact funext fun x => (DecoratedSpace.map_trans hS m m' x).symm
  · rintro m π _ hπ rfl x q
    rw [← DecoratedSpace.punctureMap_eq hS (hπ q)]
    exact congrArg x.horocycleLength (DecoratedSpace.punctureMap_symm_apply hS m q)

open FurtherTheory.PtolemyRepresentation in
/-- **Numbers**: the Dehn twist of the once-punctured torus along the meridian sends the numbers
`1`, `1`, `2` of the meridian, the longitude and the diagonal to `1`, `2`, `5`. -/
theorem isMappingClassMap_torusTwist
    {ρ : (Set.range torusArc → {r : ℝ // 0 < r}) → Set.range torusArc → {r : ℝ // 0 < r}}
    (hρ : IsMappingClassMap (Subtype.val : Surface.puncturedTorus → Circle × Circle) torusTwist
      (some (Set.range torusArc)) ρ) :
    ρ (listWeights torusArc ![⟨1, one_pos⟩, ⟨1, one_pos⟩, ⟨2, two_pos⟩]).2 =
      (listWeights torusArc ![⟨1, one_pos⟩, ⟨2, two_pos⟩, ⟨5, by norm_num⟩]).2 := by
  refine ((hρ _ _).1 ?_).symm
  exact (isPtolemyComposite_torusTwist_iff ![⟨1, one_pos⟩, ⟨1, one_pos⟩, ⟨2, two_pos⟩]
    ![⟨1, one_pos⟩, ⟨2, two_pos⟩, ⟨5, by norm_num⟩]).2 ⟨rfl, rfl, by
      change (5 : ℝ) = (1 ^ 2 + 2 ^ 2) / 1
      norm_num⟩

/-- **Horocycles**: the map of `w ↦ 1 / (1 - w)` moves the horocycle at the puncture `0` to `1`. -/
theorem isMappingClassMap_cycle {r : DecoratedSpace incl → DecoratedSpace incl}
    (h : IsMappingClassMap incl cycle none r) (x : DecoratedSpace incl) :
    (r x).horocycleLength onePuncture = x.horocycleLength zeroPuncture := by
  obtain rfl := h
  exact map_cycle x

open FurtherTheory.PtolemyRepresentation in
/-- **A failure**: the identity is not the map of the Dehn twist. -/
theorem not_isMappingClassMap_torusTwist :
    ¬ IsMappingClassMap (Subtype.val : Surface.puncturedTorus → Circle × Circle) torusTwist
      (some (Set.range torusArc)) id := fun h => by
  have h1 : listWeights torusArc ![⟨1, one_pos⟩, ⟨1, one_pos⟩, ⟨2, two_pos⟩] =
      listWeights torusArc ![⟨1, one_pos⟩, ⟨2, two_pos⟩, ⟨5, by norm_num⟩] :=
    congrArg (fun w : Set.range torusArc → {r : ℝ // 0 < r} =>
      (⟨Set.range torusArc, w⟩ :
        Σ τ : Set (IsotopyClass Surface.puncturedTorus), τ → {r : ℝ // 0 < r}))
      (isMappingClassMap_torusTwist h)
  have := congrArg Subtype.val (congrFun (listWeights_injective injective_torusArc h1) 1)
  norm_num at this


/-! ### The permutation of the punctures -/

/-- **The permutation exists and is unique**: it is the action of the homeomorphism on the punctures
by which it acts on decorated metrics. -/
theorem isPuncturePermutation_iff (hS : Surface.IsPuncturedSurface ι g n) (m : S ≃ₜ S) :
    (∃ π, IsPuncturePermutation ι m π) ∧ ∀ π, IsPuncturePermutation ι m π ↔
      ∀ q, π q = DecoratedSpace.punctureMap ι m q :=
  ⟨⟨⟨_, _, DecoratedSpace.punctureMap_symm_apply hS m,
      DecoratedSpace.punctureMap_symm_apply hS m.symm⟩, DecoratedSpace.tendsto_punctureMap hS m⟩,
    fun _ => ⟨fun h q => (DecoratedSpace.punctureMap_eq hS (h q)).symm, fun h q =>
      (h q).symm ▸ DecoratedSpace.tendsto_punctureMap hS m q⟩⟩

/-- **An example**: the homeomorphism `w ↦ 1 / (1 - w)` carries the puncture `0` to `1`. -/
theorem isPuncturePermutation_cycle {π : Equiv.Perm (Puncture incl)}
    (hπ : IsPuncturePermutation incl cycle π) : π zeroPuncture = onePuncture := by
  rw [(isPuncturePermutation_iff isPuncturedSurface_incl cycle).2 π |>.1 hπ]
  refine DecoratedSpace.punctureMap_eq isPuncturedSurface_incl
    ((OnePoint.continuous_coe.tendsto (1 : ℂ)).comp ?_)
  have h1 : Tendsto (fun s : twicePuncturedPlane => (s : ℂ)) (comap incl (𝓝 zeroPuncture.1))
      (𝓝 0) := by
    rw [show zeroPuncture.1 = ((0 : ℂ) : OnePoint ℂ) from rfl,
      OnePoint.isOpenEmbedding_coe.isInducing.nhds_eq_comap (0 : ℂ)]
    exact tendsto_comap_iff.2 tendsto_comap
  have h2 : Tendsto (fun s : twicePuncturedPlane => (1 - (s : ℂ))⁻¹)
      (comap incl (𝓝 zeroPuncture.1)) (𝓝 (1 - 0)⁻¹) :=
    (tendsto_const_nhds.sub h1).inv₀ (by norm_num)
  rwa [sub_zero, inv_one] at h2

/-- **A failure**: the identity of the punctures is not induced by `w ↦ 1 / (1 - w)`. -/
theorem not_isPuncturePermutation_cycle :
    ¬ IsPuncturePermutation incl cycle (Equiv.refl _) := fun h => by
  have := congrArg Subtype.val (isPuncturePermutation_cycle h)
  simpa using OnePoint.coe_injective this

/-- Homeomorphisms isotopic to the identity fix the punctures. -/
theorem isPuncturePermutation_refl (hS : Surface.IsPuncturedSurface ι g n) {m : S ≃ₜ S}
    (hm : m.IsotopicB (Homeomorph.refl S)) : IsPuncturePermutation ι m (Equiv.refl _) :=
  ((isPuncturePermutation_iff hS m).2 _).2 fun q => (DecoratedSpace.punctureMap_eq_self hS hm q).symm

/-- The permutation of the punctures moves the ends of the arcs. -/
theorem connects_map {m : S ≃ₜ S} {π : Equiv.Perm (Puncture ι)} (hπ : IsPuncturePermutation ι m π)
    {c : IsotopyClass S} {q₀ q₁ : Puncture ι} (h : Connects ι c q₀ q₁) :
    Connects ι (IsotopyClass.map m c) (π q₀) (π q₁) := by
  obtain ⟨a, ha, rfl, h₀, h₁⟩ := h
  exact ⟨⟨m ∘ a, m.continuous.comp a.continuous⟩, m.isEmbedding.comp ha,
    congrArg IsotopyClass.mk (Set.range_comp m a), (hπ q₀).comp (tendsto_comap_iff.2 h₀),
    (hπ q₁).comp (tendsto_comap_iff.2 h₁)⟩

end FurtherTheorems.PennerBundle.Sanity
