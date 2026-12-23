/-
Stratified manifolds as open parts of a complex.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.SameComplex
import Canon.Lemmas.OrientedStratified.Collar
import Canon.Lemmas.OrientedStratified.TopOriented
import Canon.Lemmas.FieldTheoryResults.RTDefect.UnderlyingIso

/-!
# Open parts of a complex

A stratified manifold is an open part of a labelled complex with signs if it is identified with an
open set of the realisation such that the charts of its strata are oriented charts of the complex.
Two manifolds that are identified with the same open part are homeomorphic with strata and
orientations.

## Main definitions and results

* `DefectTQFT.StratifiedComplex.orientedAtlas`: the atlas of all oriented charts.
* `DefectTQFT.StratifiedComplex.IsOpenPart`
* `DefectTQFT.StratifiedComplex.IsOpenPart.isIsoAt`,
  `DefectTQFT.StratifiedComplex.IsOpenPart.isTopIsoAt`: two manifolds with the same open part.
-/

open Set Filter Topology SignedModel OrientedStratified
open scoped Manifold

noncomputable section

universe u v w

namespace DefectTQFT.StratifiedComplex

variable {n c d k : ℕ} {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c}

section Charts

variable {C : Set (Fin k → ℝ)} {Z Z' : Type*} [TopologicalSpace Z] [TopologicalSpace Z']
  {f : Z → P.Space} {f' : Z' → P.Space} {e : OpenPartialHomeomorph Z (SignedModel C)}

/-- Oriented charts read through a homeomorphism of open sets. -/
theorem IsOriented.trans_left {e : OpenPartialHomeomorph Z' (SignedModel C)}
    (he : P.IsOriented f' e) {ψ : OpenPartialHomeomorph Z Z'}
    (hψ : ∀ z ∈ ψ.source, f' (ψ z) = f z) : P.IsOriented f (ψ ≫ₕ e) := by
  intro s hs hT z hz hzs hi
  obtain ⟨g, hg, hgy⟩ := he hs hT (ψ z) hz.2 (by rw [hψ z hz.1, hzs]) hi
  refine ⟨g, hg, ?_⟩
  filter_upwards [(ψ.continuousAt hz.1).eventually hgy, ψ.open_source.mem_nhds hz.1] with y hy hyψ
  rw [← hψ y hyψ, hy]
  rfl

/-- Coordinates with a sign may be read in any other chart if the change keeps the orientation. -/
theorem exists_hasLocalDegree_of_change {C' : Set (Fin k → ℝ)}
    {e' : OpenPartialHomeomorph Z (SignedModel C')} {z : Z} (hz : z ∈ e.source)
    {τ : SignedModel C → SignedModel C'} (hτ : IsDegreeChangeAt 1 τ (e z))
    (he : ∀ᶠ y in 𝓝 z, e' y = τ (e y)) (hi : ((e z).2 : Fin k → ℝ) ∈ interior C) {σ : ℤˣ}
    {q : Z → Fin k → ℝ} (h : ((e' z).2 : Fin k → ℝ) ∈ interior C' →
      ∃ g, HasLocalDegree (σ * (e' z).1) g (e' z).2 ∧ ∀ᶠ y in 𝓝 z, q y = g (e' y).2) :
    ∃ g, HasLocalDegree (σ * (e z).1) g (e z).2 ∧ ∀ᶠ y in 𝓝 z, q y = g (e y).2 := by
  obtain ⟨hk, hd⟩ := hτ
  obtain ⟨G, hG, hGd⟩ := hd hi
  have hGx : G (e z).2 = (e' z).2 := by rw [← hG.apply_eq, he.self_of_nhds]
  obtain ⟨g, hg, hq⟩ := h (he.self_of_nhds ▸ hk.1 hi)
  refine ⟨g ∘ G, ?_, ?_⟩
  · have h1 := hGd.comp (hGx ▸ hg)
    rwa [← he.self_of_nhds, one_mul, mul_comm σ, ← mul_assoc, mul_assoc (e z).1,
      Int.units_mul_self, mul_one, mul_comm] at h1
  · filter_upwards [hq, (e.continuousAt hz).eventually hG, he] with y h1 h2 h3
    rw [h1, h3, h2.2, Function.comp_apply]

/-- Coordinates with a sign may be read in any compatible chart. -/
theorem exists_hasLocalDegree_of_compatible {e' : OpenPartialHomeomorph Z (SignedModel C)} {z : Z}
    (hz : z ∈ e.source) (hz' : z ∈ e'.source) (hc : e.symm ≫ₕ e' ∈ degreeGroupoid C)
    (hi : ((e z).2 : Fin k → ℝ) ∈ interior C) {σ : ℤˣ} {q : Z → Fin k → ℝ}
    (h : ((e' z).2 : Fin k → ℝ) ∈ interior C →
      ∃ g, HasLocalDegree (σ * (e' z).1) g (e' z).2 ∧ ∀ᶠ y in 𝓝 z, q y = g (e' y).2) :
    ∃ g, HasLocalDegree (σ * (e z).1) g (e z).2 ∧ ∀ᶠ y in 𝓝 z, q y = g (e y).2 :=
  exists_hasLocalDegree_of_change hz (hc.1 _ ⟨e.map_source hz, by
    show e.symm (e z) ∈ e'.source
    rwa [e.left_inv hz]⟩) ((e.open_source.eventually_mem hz).mono fun _ hy =>
      congrArg e' (e.left_inv hy).symm) hi h

/-- A chart whose changes to oriented charts keep the orientation is oriented. -/
theorem IsOriented.of_compatible (h : ∀ z ∈ e.source,
    ∃ e' : OpenPartialHomeomorph Z (SignedModel C), z ∈ e'.source ∧ P.IsOriented f e' ∧
      e.symm ≫ₕ e' ∈ degreeGroupoid C) : P.IsOriented f e :=
  fun {_} hs hT z hz hzs hi =>
    let ⟨_, hz', he', hc⟩ := h z hz
    exists_hasLocalDegree_of_compatible hz hz' hc hi (he' hs hT z hz' hzs)

/-- Isomorphisms of manifolds carry oriented charts along. -/
theorem isOriented_of_isIsoAt {G : StructureGroupoid (SignedModel C)} (hG : G ≤ degreeGroupoid C)
    {a : MaximalAtlas G Z} (he : e ∈ a.charts) (h : ∀ z ∈ e.source, ∃ (W : Type w)
      (_ : TopologicalSpace W) (b : MaximalAtlas G W) (g : W → P.Space) (φ : Z → W),
        (∀ e' ∈ b.charts, P.IsOriented g e') ∧ a.IsIsoAt b φ z ∧ g ∘ φ =ᶠ[𝓝 z] f) :
    P.IsOriented f e := by
  intro s hs hT z hz hzs hi
  obtain ⟨W, _, b, g, φ, hb, hφ, hf⟩ := h z hz
  have hφc := hφ.continuousAt
  obtain ⟨c, hc, c', hc', hzc, hm, heq⟩ := hφ
  refine exists_hasLocalDegree_of_compatible hz hzc (hG (a.compatible e he c hc)) hi fun hi' => ?_
  have hcz : c' (φ z) = c z := heq hzc
  obtain ⟨q, hq, hqy⟩ := hb c' hc' hs hT (φ z) (hm hzc)
    ((congrArg (fun x : P.Space => P.support x.1) hf.self_of_nhds).trans hzs) (hcz ▸ hi')
  refine ⟨q, hcz ▸ hq, ?_⟩
  filter_upwards [hφc.eventually hqy, c.open_source.mem_nhds hzc, hf] with y hy hyc hyf
  rw [← hyf, Function.comp_apply, hy, show c' (φ y) = c y from heq hyc]

/-- The atlas of all oriented charts of a part of the strata. -/
def orientedAtlas {i : ℕ} (hi : i = k + c) (hf : P.IsPart i f)
    (h : ∀ z, ∃ e : OpenPartialHomeomorph Z (SignedModel (fullSpace k)),
      z ∈ e.source ∧ P.IsOriented f e) : MaximalAtlas (degreeGroupoid (fullSpace k)) Z :=
  .generate {e | P.IsOriented f e} (fun z => (h z).imp fun _ he => ⟨he.2, he.1⟩)
    fun _ he _ he' => he.symm_trans_mem (hi ▸ hf) he' fun _ _ => by simp [KeepsInterior, fullSpace]

theorem mem_orientedAtlas {i : ℕ} (hi : i = k + c) (hf : P.IsPart i f)
    (h : ∀ z, ∃ e : OpenPartialHomeomorph Z (SignedModel (fullSpace k)),
      z ∈ e.source ∧ P.IsOriented f e) {e : OpenPartialHomeomorph Z (SignedModel (fullSpace k))} :
    e ∈ (orientedAtlas hi hf h).charts ↔ P.IsOriented f e := by
  refine ⟨fun he => .of_compatible fun z _ => ?_, fun he => MaximalAtlas.subset_generate _ _ he⟩
  obtain ⟨e', hz, he'⟩ := h z
  exact ⟨e', hz, he', he e' he'⟩

/-- A homeomorphism onto an open set that is the identity of the complex is an isomorphism of
manifolds with oriented charts. -/
theorem isIsoAt_of_isOriented (hf : P.IsPart (k + c) f) {a : MaximalAtlas (degreeGroupoid C) Z}
    {b : MaximalAtlas (degreeGroupoid C) Z'}
    (ha : ∀ z, ∃ e ∈ a.charts, z ∈ e.source ∧ P.IsOriented f e)
    (hb : ∀ z, ∃ e ∈ b.charts, z ∈ e.source ∧ P.IsOriented f' e) {φ : Z → Z'}
    (hφ : IsOpenEmbedding φ) (hff : ∀ z, f' (φ z) = f z)
    (hi : ∀ z, z ∈ interiorPoints a ↔ φ z ∈ interiorPoints b) (z : Z) : a.IsIsoAt b φ z := by
  have : Nonempty Z := ⟨z⟩
  let ψ := hφ.toOpenPartialHomeomorph φ
  obtain ⟨e', he', hz', ho'⟩ := hb (φ z)
  have ho : P.IsOriented f (ψ ≫ₕ e') := ho'.trans_left fun z _ => hff z
  refine ⟨ψ ≫ₕ e', a.mem_of_cover (A := {e | e ∈ a.charts ∧ P.IsOriented f e}) (fun e he => he.1)
    (fun z => (ha z).imp fun e he => ⟨⟨he.1, he.2.2⟩, he.2.1⟩) fun e he =>
      ho.symm_trans_mem hf he.2 fun p hp => ?_, e', he', ⟨trivial, hz'⟩, fun y hy => hy.2,
    fun _ _ => rfl⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ (ψ ≫ₕ e').source, (ψ ≫ₕ e') y = p :=
    ⟨_, (ψ ≫ₕ e').map_target hp.1, (ψ ≫ₕ e').right_inv hp.1⟩
  have hye : y ∈ e.source := ((ψ ≫ₕ e').left_inv hy) ▸
    (show (ψ ≫ₕ e').symm ((ψ ≫ₕ e') y) ∈ e.source from hp.2)
  have h1 := mem_interiorPoints_iff keepsInterior_degreeGroupoid he.1 hye
  have h2 := mem_interiorPoints_iff keepsInterior_degreeGroupoid he' hy.2
  refine h2.symm.trans ((hi y).symm.trans (h1.trans (iff_of_eq ?_)))
  exact congrArg (fun w => ((e w).2 : Fin k → ℝ) ∈ interior C) ((ψ ≫ₕ e').left_inv hy).symm

variable (P) in
/-- The realisation of the underlying complex. -/
def underlyingSpace : P.Space ≃ₜ P.underlying.Space :=
  Homeomorph.setCongr (FieldTheoryResults.RTDefect.points_underlying P).symm

theorem isTop_underlying_iff (hk : k + c = n) {s : Finset ℕ} (hs : s.card = k + 1) :
    P.underlying.IsTop s ↔ P.IsTop s := by
  refine ⟨fun h => (FieldTheoryResults.RTDefect.isTop_of_underlying h).1, fun ⟨x, hx, hc⟩ => ?_⟩
  exact ⟨_, Option.map_eq_some_iff.2 ⟨x, hx, rfl⟩, by simp; omega⟩

/-- In the greatest dimension the oriented charts are those of the underlying complex. -/
theorem isOriented_underlying_iff (hk : k + c = n) :
    P.underlying.IsOriented (P.underlyingSpace ∘ f) e ↔ P.IsOriented f e := by
  refine forall_congr' fun s => forall_congr' fun hs => ?_
  rw [isTop_underlying_iff hk hs]
  refine forall_congr' fun hT => ?_
  rw [(FieldTheoryResults.RTDefect.isTop_of_underlying ((isTop_underlying_iff hk hs).2 hT)).2]
  refine forall_congr' fun z => forall_congr' fun _ => ?_
  rw [FieldTheoryResults.RTDefect.support_underlying]
  rfl

/-- An open part of a complex is one of the greatest stratum of the underlying complex. -/
theorem isPart_underlying (hf : IsOpenEmbedding f) :
    P.underlying.IsPart n (P.underlyingSpace ∘ f) := by
  have h (x : P.underlying.Space) : x ∈ P.underlying.indexSet n := by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (mem_faces.1 x.2.2.2.1)
    obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact ⟨_, hy, Fin.val_last n⟩
  have ho : IsOpen (P.underlying.indexSet n) := Set.eq_univ_of_forall h ▸ isOpen_univ
  exact ⟨fun z => h _, .of_comp _ ho.isOpenEmbedding_subtypeVal
    (P.underlyingSpace.isOpenEmbedding.comp hf)⟩

/-- The same for the orientation of the manifold. -/
theorem isIsoAt_of_isOriented_of_add_eq (hk : k + c = n) (hf : IsOpenEmbedding f)
    {a : MaximalAtlas (degreeGroupoid C) Z} {b : MaximalAtlas (degreeGroupoid C) Z'}
    (ha : ∀ z, ∃ e ∈ a.charts, z ∈ e.source ∧ P.IsOriented f e)
    (hb : ∀ z, ∃ e ∈ b.charts, z ∈ e.source ∧ P.IsOriented f' e) {φ : Z → Z'}
    (hφ : IsOpenEmbedding φ) (hff : ∀ z, f' (φ z) = f z)
    (hi : ∀ z, z ∈ interiorPoints a ↔ φ z ∈ interiorPoints b) (z : Z) : a.IsIsoAt b φ z := by
  refine isIsoAt_of_isOriented (P := P.underlying) (hk ▸ isPart_underlying hf)
    (fun z => (ha z).imp fun e he => ⟨he.1, he.2.1, (isOriented_underlying_iff hk).2 he.2.2⟩)
    (fun z => (hb z).imp fun e he => ⟨he.1, he.2.1, (isOriented_underlying_iff hk).2 he.2.2⟩) hφ
    (fun z => ?_) hi z
  exact congrArg P.underlyingSpace (hff z)

end Charts

section OpenPart

variable {C : ∀ j, Set (Fin j → ℝ)} {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  {S : Stratification C d X} {S' : Stratification C d Y} {l : X → Σ i, L i} {l' : Y → Σ i, L i}
  {f : X → P.Space} {f' : Y → P.Space}

/-- The map `f` identifies the manifold with strata `S` and labels `l` with an open part of the
complex `P`: it keeps the labels and the orientations of the manifold and of its strata. -/
structure IsOpenPart (P : StratifiedComplex L c) (S : Stratification C d X) (l : X → Σ i, L i)
    (f : X → P.Space) : Prop where
  isOpenEmbedding : IsOpenEmbedding f
  labelAt_eq : ∀ x, P.labelAt (f x) = some (l x)
  mem_stratum : ∀ x, ∃ j, j + c = ((l x).1 : ℕ) ∧ x ∈ S.stratum j
  isOriented : ∀ {e}, e ∈ S.orientation.charts → P.IsOriented f e
  isOriented_stratum : ∀ {j e}, e ∈ (S.strataAtlas j).charts →
    P.IsOriented (fun y : S.stratum j => f y) e

namespace IsOpenPart

theorem mem_stratum_iff (h : P.IsOpenPart S l f) {j : ℕ} {x : X} :
    x ∈ S.stratum j ↔ f x ∈ P.indexSet (j + c) := by
  obtain ⟨i, hi, hx⟩ := h.mem_stratum x
  refine ⟨fun hj => ⟨_, h.labelAt_eq x, by rw [← hi, S.stratum_unique hx hj]⟩,
    fun ⟨y, hy, hyj⟩ => ?_⟩
  obtain rfl := Option.some_inj.1 (hy.symm.trans (h.labelAt_eq x))
  rwa [show j = i by omega]

/-- The strata are parts of the complex. -/
theorem isPart (h : P.IsOpenPart S l f) (j : ℕ) : P.IsPart (j + c) fun y : S.stratum j => f y := by
  exact ⟨fun y => h.mem_stratum_iff.1 y.2, (h.isOpenEmbedding.restrictPreimage
    (P.indexSet (j + c))).comp (Homeomorph.setCongr (Set.ext fun x =>
      h.mem_stratum_iff (j := j) (x := x))).isOpenEmbedding⟩

/-- A manifold mapped isomorphically onto an open part of an open part is one. -/
theorem comp (h : P.IsOpenPart S' l' f') {φ : X → Y} (hφ : Function.Injective φ)
    (hiso : ∀ x, S.IsOrientedIsoAt S' φ x) : P.IsOpenPart S (l' ∘ φ) (f' ∘ φ) where
  isOpenEmbedding := h.isOpenEmbedding.comp
    (Stratification.isOpenEmbedding_of_isOrientedIsoAt hφ hiso)
  labelAt_eq x := h.labelAt_eq (φ x)
  mem_stratum x := (h.mem_stratum (φ x)).imp fun j hj =>
    ⟨hj.1, (Stratification.mem_stratum_iff (hiso x).2.1.self_of_nhds j).1 hj.2⟩
  isOriented he := isOriented_of_isIsoAt le_rfl he fun x _ =>
    ⟨Y, _, _, f', φ, fun _ => h.isOriented, (hiso x).1, .rfl⟩
  isOriented_stratum {j e} he := isOriented_of_isIsoAt smoothGroupoid_le_degreeGroupoid he
    fun x _ => by
      obtain ⟨ψ, hψ, hψi⟩ := (hiso x).2.2 j x.2
      exact ⟨_, _, _, _, ψ, fun _ => h.isOriented_stratum, hψi, hψ.mono fun y hy => congrArg f' hy⟩

/-- Two manifolds with the same open part have the same orientation. -/
theorem isIsoAt (hd : d + c = n) (h : P.IsOpenPart S l f) (h' : P.IsOpenPart S' l' f') {φ : X → Y}
    (hφ : ∀ x, f' (φ x) = f x) (hi : ∀ x, x ∈ S.interior ↔ φ x ∈ S'.interior) (x : X) :
    S.orientation.IsIsoAt S'.orientation φ x :=
  isIsoAt_of_isOriented_of_add_eq hd h.isOpenEmbedding
    (fun x => (S.orientation.exists_mem_source x).imp fun _ he => ⟨he.1, he.2, h.isOriented he.1⟩)
    (fun x => (S'.orientation.exists_mem_source x).imp fun _ he => ⟨he.1, he.2, h'.isOriented he.1⟩)
    (.of_comp _ h'.isOpenEmbedding (by simpa [Function.comp_def, hφ] using h.isOpenEmbedding)) hφ
    hi x

/-- Two manifolds with the same open part are homeomorphic with strata and orientations. -/
theorem isTopIsoAt (h : P.IsOpenPart S l f) (h' : P.IsOpenPart S' l' f') {φ : X → Y}
    (hφ : ∀ x, f' (φ x) = f x) (hS : ∀ x, S.NeatAt x) (hS' : ∀ y, S'.NeatAt y)
    (hi : ∀ x, x ∈ S.interior ↔ φ x ∈ S'.interior) (x : X) : S.IsTopIsoAt S' φ x := by
  have key (j : ℕ) (y : X) : φ y ∈ S'.stratum j ↔ y ∈ S.stratum j := by
    rw [h.mem_stratum_iff, h'.mem_stratum_iff, hφ]
  refine ⟨Eventually.of_forall fun y j => ?_, fun j hx => ?_⟩
  · have h1 {Z : Type v} [TopologicalSpace Z] (T : Stratification C d Z) (z : Z) :
        z ∈ T.skeleton j ↔ ∃ i ≤ j, z ∈ T.stratum i := by
      refine ⟨fun hz => ?_, fun ⟨i, hi, hz⟩ => T.monotone hi hz.1⟩
      obtain ⟨i, hi⟩ := T.exists_mem_stratum z
      exact ⟨i, not_lt.1 fun hij => hi.2 j hij hz, hi⟩
    rw [h1, h1]
    exact exists_congr fun i => and_congr_right fun _ => key i y
  · let ψ (y : S.stratum j) : S'.stratum j := ⟨φ y, (key j y).2 y.2⟩
    refine ⟨ψ, Eventually.of_forall fun _ => rfl, isIsoAt_of_isOriented (h.isPart j)
      (fun y => ((S.strataAtlas j).exists_mem_source y).imp fun _ he =>
        ⟨MaximalAtlas.subset_topological _ he.1, he.2, h.isOriented_stratum he.1⟩)
      (fun y => ((S'.strataAtlas j).exists_mem_source y).imp fun _ he =>
        ⟨MaximalAtlas.subset_topological _ he.1, he.2, h'.isOriented_stratum he.1⟩)
      (.of_comp _ (h'.isPart j).isOpenEmbedding ?_) (fun y => hφ y) (fun y => ?_) _⟩
    · simpa only [Function.comp_def, ψ, hφ] using (h.isPart j).isOpenEmbedding
    · rw [MaximalAtlas.mem_interiorPoints_topological, MaximalAtlas.mem_interiorPoints_topological,
        hS y j y.2, hS' (φ y) j (ψ y).2, hi]

/-- An open part that is everything is a triangulation. -/
theorem isLabelledTriangulation {h : P.Space ≃ₜ X} (H : P.IsOpenPart S l h.symm)
    (hS : ∀ x, S.NeatAt x) (hi : ∀ x, P.IsTop (P.support (h.symm x).1) → x ∈ S.interior) :
    P.IsLabelledTriangulation S l h where
  labelAt_eq x := by rw [← H.labelAt_eq, h.symm_apply_apply]
  hasTopCoordinates {j s} hs hT x hx := by
    obtain ⟨y, hy, hc⟩ := id hT
    have hxj : h x ∈ S.stratum j := by
      rw [H.mem_stratum_iff, h.symm_apply_apply]
      exact ⟨y, by rw [labelAt, hx, hy], by omega⟩
    have hxs : P.support (h.symm (h x)).1 = s := by rw [h.symm_apply_apply, hx]
    obtain ⟨e, he, hxe⟩ := (S.strataAtlas j).exists_mem_source ⟨h x, hxj⟩
    exact ⟨hxj, e, he, hxe, H.isOriented_stratum he hs hT _ hxe hxs ((mem_interiorPoints_iff
      keepsInterior_smoothGroupoid he hxe).1 ((hS _ j hxj).2 (hi _ (hxs.symm ▸ hT))))⟩

end IsOpenPart

end OpenPart

section TopOriented

variable {C : ∀ j, Set (Fin j → ℝ)} {X : Type} [TopologicalSpace X] {S : Stratification C d X}
  {l : X → Σ i, L i} {f : X → P.Space}

/-- If the strata of the greatest dimension have the orientation of the manifold, then its charts
are oriented charts of the complex as soon as those of the strata are. -/
theorem isOriented_of_isTopOriented (hd : d + c = n) (hS : S.IsTopOriented) (hf : Continuous f)
    (hfS : ∀ x, f x ∈ P.indexSet (d + c) → x ∈ S.stratum d)
    (hst : ∀ e ∈ (S.strataAtlas d).charts, P.IsOriented (fun y : S.stratum d => f y) e)
    {e : OpenPartialHomeomorph X (SignedModel (C d))} (he : e ∈ S.orientation.charts) :
    P.IsOriented f e := by
  intro s hs hT z hz hzs hi
  have hN : ∀ᶠ y in 𝓝 z, y ∈ S.stratum d := by
    filter_upwards [hf.continuousAt.eventually (eventually_support_subset (f z))] with y hy
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (mem_faces.1 (f y).2.2.2.1)
    have h1 := P.card_le hw
    have h2 := Finset.card_le_card hy
    have h3 := w.1.is_le
    rw [hzs, hs] at h2
    exact hfS y ⟨w, hw, by omega⟩
  have hzd := hN.self_of_nhds
  obtain ⟨e', he', hz', δ, hδ, hzδ, heq⟩ := hS.topOrientedAt z hzd
  refine exists_hasLocalDegree_of_compatible hz hzδ (S.orientation.compatible e he δ hδ) hi
    fun hi' => ?_
  obtain ⟨g, hg, hgy⟩ := hst e' he' hs hT ⟨z, hzd⟩ hz' hzs (heq.self_of_nhds ▸ hi')
  refine ⟨g, by rw [heq.self_of_nhds]; exact hg, ?_⟩
  rw [← map_nhds_subtype_coe_eq_nhds hzd hN, eventually_map]
  filter_upwards [heq, hgy] with y h1 h2
  rw [h1, h2]

/-- A triangulation of a manifold whose greatest strata have its orientation. -/
theorem IsLabelledTriangulation.isOpenPart {h : P.Space ≃ₜ X} (H : P.IsLabelledTriangulation S l h)
    (hd : d + c = n) (hS : S.IsTopOriented)
    (hl : ∀ x, ∃ j, j + c = ((l x).1 : ℕ) ∧ x ∈ S.stratum j) : P.IsOpenPart S l h.symm where
  isOpenEmbedding := h.symm.isOpenEmbedding
  labelAt_eq x := by rw [H.labelAt_eq, h.apply_symm_apply]
  mem_stratum := hl
  isOriented he := isOriented_of_isTopOriented hd hS h.symm.continuous (fun x ⟨y, hy, hyd⟩ => by
    obtain ⟨j, hj, hx⟩ := hl x
    rw [H.labelAt_eq, h.apply_symm_apply] at hy
    obtain rfl := Option.some_inj.1 hy
    exact (show j = d by omega) ▸ hx) (fun _ => H.isOriented) he
  isOriented_stratum := H.isOriented

end TopOriented

end DefectTQFT.StratifiedComplex
