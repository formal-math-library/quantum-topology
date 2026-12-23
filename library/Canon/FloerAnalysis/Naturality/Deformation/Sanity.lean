/-
Tests of deformations of analytic data.
-/
import Canon.FloerAnalysis.Naturality.Deformation
import Canon.FloerAnalysis.Naturality.Continuation.Sanity
import Canon.FloerAnalysis.Naturality.DiagramImage.Sanity
import Canon.FloerAnalysis.Naturality.LevelMap.Sanity
import Canon.FloerAnalysis.Naturality.StripTransversality.Sanity
import Canon.FloerAnalysis.Naturality.Vertex.Sanity
import Canon.HeegaardFloer.Holomorphic.GenericPath.Sanity
import Canon.Lemmas.FurtherTheory.VectorBundleCharts
import Canon.Lemmas.FloerTheory.MovingStructure.Deformation
import Canon.Lemmas.FloerTheory.MovingStructure.InducedMap
import Canon.Lemmas.FloerTheory.MovingStructure.Jump
import Canon.Lemmas.FloerTheory.MovingStructure.Torus
import Canon.Lemmas.FloerTheory.MovingStructure.TorusDiagram
import Canon.Lemmas.FloerAnalysis.BasepointMove
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Lemmas.SymmetricProduct.Basic
import Mathlib.Tactic

/-!
# Tests for deformations of analytic data and their maps

* With one diagram and the identity throughout, the deformations are the families of nearly
  symmetric structures between two paths; a genus one example.
* The ends are nearly symmetric for their own data; the diagrams are one embedded diagram; the
  trivialisation at the far end is that of the surfaces on both tori and keeps the basepoint's
  divisor; two diagrams with different basepoints are not joined.
* The complex structure cannot jump; on the standard diagram of genus one a deformation moves it,
  and no deformation jumps to the moved one.
* The count reads the far generator back through the trivialisation; with the identity it is the
  count of continuation maps.
* On the standard diagram of genus one of the three-sphere the family that stays at the complex
  structure is a generic deformation, and its map is the identity; the deformation that moves the
  complex structure has a bijective map; paths that are not nearly symmetric, or have spheres
  through generators, are joined to nothing.
* On the diagram of genus zero of the three-sphere the generic deformations exist and their map
  is the identity and nothing else; they may change the marked points.
-/

namespace FloerAnalysis.DeformationSanity

open scoped Manifold ContDiff Polynomial
open HeegaardFloer BasedThreeManifold

variable {X : BasedThreeManifold}

/-- The families of one diagram in one set given back. -/
theorem isDeformationFamily_const_iff (D : AnalyticDiagram X.orientation) (J J' : D.StructurePath)
    (T : ℝ) (U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct))
    (K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct) :
    IsDeformationFamily D J D J' T (fun _ => D) (fun _ => U) (fun _ => id) id K ↔
      IsStripFamily (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.marked D.nearDiagonal D.metric
        U J J' T K := by
  constructor
  · rintro ⟨hK, h0, h1, h, -, -, -, hN⟩
    refine ⟨hK, fun s hs t => ⟨?_, fun ht => (h0 t ht).2 s hs, fun ht => ?_⟩⟩
    · obtain ⟨N, hU, hN, he⟩ := hN t s hs
      have : K s t = N := funext fun x => ContinuousLinearMap.ext fun v => by
        have := he x v
        erw [mfderiv_id] at this
        exact this
      rw [this]
      exact ⟨hN, hU⟩
    · funext x
      refine ContinuousLinearMap.ext fun v => ?_
      have := (h1 t ht).2 s hs x v
      erw [mfderiv_id] at this
      exact this
  · rintro ⟨hK, hS⟩
    have hi : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ D.inclusion := D.isDiagram.complexStructure.contMDiff
    refine ⟨hK, fun t ht => ⟨rfl, fun s hs => (hS s hs t).2.1 ht⟩,
      fun t ht => ⟨rfl, fun s hs x v => ?_⟩, fun _ => id,
      fun _ => ⟨Homeomorph.refl _, rfl, DiagramImageSanity.isImageDiagram_id D⟩,
      ⟨fun _ => id, fun t => ⟨contMDiff_id, Function.bijective_id, fun x => ?_,
          fun x => (DiagramImageSanity.carries_id_iff _ _).2 rfl, fun _ _ => rfl, fun _ => Iff.rfl⟩,
        continuous_snd, contMDiffOn_snd⟩, ?_,
      fun t s hs => ⟨K s t, (hS s hs t).1.2, (hS s hs t).1.1, fun x v => ?_⟩⟩
    · erw [mfderiv_id]
      rw [(hS s hs t).2.2 ht]
      rfl
    · erw [mfderiv_id]
      exact Function.bijective_id
    · refine ((hi.continuous_tangentMap (by simp)).comp
        (ComplexStructurePath.contMDiff_tangent_smul_I (E := ℂ) (X := D.Surface)).continuous).comp
          continuous_snd |>.congr fun q => ?_
      show _ = (⟨_, _⟩ : TangentBundle (𝓡 3) X.carrier)
      erw [mfderiv_id]
      rfl
    · erw [mfderiv_id]
      rfl

/-- A family that does not move is a deformation in every set that contains its path. -/
theorem isDeformationFamily_refl (D : AnalyticDiagram X.orientation) (J : D.StructurePath)
    {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
    (hJ : J ∈ nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric U) (T : ℝ) :
    IsDeformationFamily D J D J T (fun _ => D) (fun _ => U) (fun _ => id) id fun s _ => J s :=
  (isDeformationFamily_const_iff D J J T U _).2
    ((NaturalityContinuationSanity.isStripFamily_const_iff
      D.exists_isNearlySymmetric.choose_spec.1).2 hJ)

/-- The generic families of one diagram in one neighbourhood given back: regular families of
paths in a neighbourhood of the complex structure without spheres through the generators. -/
theorem isGenericDeformation_const_of_stripFamily (D : AnalyticDiagram X.orientation)
    (J J' : D.StructurePath) (T : ℝ)
    {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
    (K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)
    (hU : GenericPaths.IsNeighbourhoodFor D U)
    (hK : IsStripFamily (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.marked D.nearDiagonal D.metric
      U J J' T K)
    (hr : IsRegularStripFamily (Set.range ∘ D.lower) (Set.range ∘ D.upper) K) :
    IsGenericDeformation D J D J' T (fun _ => D) (fun _ => id) id K :=
  ⟨⟨fun _ => U, fun _ => hU, (isDeformationFamily_const_iff D J J' T U K).2 hK⟩, hr⟩

/-- Conversely such a deformation is a regular family of paths, each time in a neighbourhood. -/
theorem stripFamily_of_isGenericDeformation_const {D : AnalyticDiagram X.orientation}
    {J J' : D.StructurePath} {T : ℝ}
    {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct}
    (h : IsGenericDeformation D J D J' T (fun _ => D) (fun _ => id) id K) :
    IsRegularStripFamily (Set.range ∘ D.lower) (Set.range ∘ D.upper) K ∧
      ∀ t, ∀ r ∈ Set.Icc (0 : ℝ) 1, ∃ W, GenericPaths.IsNeighbourhoodFor D W ∧ K r t ∈ W := by
  obtain ⟨⟨U, hU, -, -, -, i, -, -, -, hN⟩, hr⟩ := h
  refine ⟨hr, fun t r hr' => ⟨U t, hU t, ?_⟩⟩
  obtain ⟨N, hNU, -, he⟩ := hN t r hr'
  have : K r t = N := funext fun x => ContinuousLinearMap.ext fun v => by
    have := he x v
    erw [mfderiv_id] at this
    exact this
  rwa [this]

/-- Example: the standard diagram of genus one of the three-sphere, with its complex structure. -/
theorem exists_isDeformationFamily_clifford
    (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ (D : AnalyticDiagram (sphere3 w).orientation) (J : D.StructurePath),
      D.genus = 1 ∧ IsDeformationFamily (X := sphere3 w) D J D J 1 (fun _ => D)
        (fun _ => Set.univ) (fun _ => id) id
        fun s _ => J s := by
  obtain ⟨ι, -, -, -, hι, -⟩ := exists_isComplexHeegaardDiagram_clifford
  refine ⟨AnalyticDiagramSanity.cliffordDiagram hι, complexStructurePath _, rfl,
    isDeformationFamily_refl (X := sphere3 w) _ _ ⟨?_, fun _ _ => Set.mem_univ _⟩ 1⟩
  exact GenericPathSanity.isNearlySymmetricPathFor_complexStructurePath
    (AnalyticDiagramSanity.cliffordDiagram hι).exists_isNearlySymmetric

variable {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} {D D' : AnalyticDiagram X.orientation}
  {J : D.StructurePath} {J' : D'.StructurePath} {T : ℝ} {E : ℝ → AnalyticDiagram X.orientation}
  {F : ∀ t, D.SymProduct → (E t).SymProduct} {F' : D.SymProduct → D'.SymProduct}
  {U : ∀ t, Set (EndomorphismField 𝓘(ℝ, Fin ((E t).genus + 1 - 1) → ℂ) (E t).SymProduct)}
  {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct}

/-- The far end is nearly symmetric for the data of the second diagram. -/
theorem isNearlySymmetric_right (h : IsDeformationFamily D J D' J' T E U F F' K) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    IsNearlySymmetric (Set.range ∘ D'.lower) (Set.range ∘ D'.upper) D'.marked D'.nearDiagonal
      D'.metric (J' r) := by
  obtain ⟨-, -, h1, i, -, ⟨G, hG, -⟩, -, hN⟩ := h
  obtain ⟨he, hK⟩ := h1 (T + 1) (lt_add_one T)
  let Q := fun p : (C : AnalyticDiagram X.orientation) × (D.SymProduct → C.SymProduct) =>
    Function.Bijective p.2 ∧ (∀ x, Function.Bijective
        (mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (p.1.genus + 1 - 1) → ℂ) p.2 x)) ∧
      ∃ N : EndomorphismField 𝓘(ℝ, Fin (p.1.genus + 1 - 1) → ℂ) p.1.SymProduct,
        IsNearlySymmetric (Set.range ∘ p.1.lower) (Set.range ∘ p.1.upper) p.1.marked
            p.1.nearDiagonal p.1.metric N ∧
          ∀ x v, mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (p.1.genus + 1 - 1) → ℂ)
              p.2 x (K r (T + 1) x v) =
            N (p.2 x) (mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (p.1.genus + 1 - 1) → ℂ)
              p.2 x v)
  have hQ : Q ⟨E (T + 1), F (T + 1)⟩ := ⟨(hG _).2.1, (hG _).2.2.1, (hN _ r hr).imp fun _ h => h.2⟩
  rw [he] at hQ
  obtain ⟨hb, hd, N, hN', hNe⟩ := hQ
  have : J' r = N := funext fun y => by
    obtain ⟨x, rfl⟩ := hb.2 y
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := (hd x).2 w
    exact (hK r hr x v).symm.trans (hNe x v)
  rwa [this]

/-- The near end is nearly symmetric for the data of the first diagram. -/
theorem isNearlySymmetric_left (h : IsDeformationFamily D J D' J' T E U F F' K) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    IsNearlySymmetric (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.marked D.nearDiagonal
      D.metric (J r) := by
  obtain ⟨-, h0, -, i, -, -, -, hN⟩ := h
  obtain ⟨he, hK⟩ := h0 (-T - 1) (sub_one_lt _)
  let Q := fun p : (C : AnalyticDiagram X.orientation) × (D.SymProduct → C.SymProduct) =>
      ∃ N : EndomorphismField 𝓘(ℝ, Fin (p.1.genus + 1 - 1) → ℂ) p.1.SymProduct,
        IsNearlySymmetric (Set.range ∘ p.1.lower) (Set.range ∘ p.1.upper) p.1.marked
            p.1.nearDiagonal p.1.metric N ∧
          ∀ x v, mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (p.1.genus + 1 - 1) → ℂ)
              p.2 x (K r (-T - 1) x v) =
            N (p.2 x) (mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (p.1.genus + 1 - 1) → ℂ)
              p.2 x v)
  have hQ : Q ⟨E (-T - 1), F (-T - 1)⟩ := (hN _ r hr).imp fun _ h => h.2
  rw [he] at hQ
  obtain ⟨N, hN', hNe⟩ := hQ
  have : J r = N := funext fun x => ContinuousLinearMap.ext fun v => by
    have := hNe x v
    erw [mfderiv_id] at this
    rw [hK r hr] at this
    exact this
  rwa [this]

theorem mem_pointDivisor_iff {S : Type*} [TopologicalSpace S] {n : ℕ} {z : S}
    {x : SymmetricProductSpace S n} :
    x ∈ pointDivisor n z ↔ z ∈ SymmetricProductSpace.points x := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact SymmetricProductSpace.mem_points_mk.2 hp
  · obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    exact fun h => ⟨p, SymmetricProductSpace.mem_points_mk.1 h, rfl⟩

/-- The tuples with a repeated point are those in which some point has multiplicity two or more. -/
theorem mem_repeatedTuples_iff {S : Type*} [TopologicalSpace S] {n : ℕ}
    {x : SymmetricProductSpace S n} :
    x ∈ repeatedTuples S n ↔ ¬ (SymmetricProductSpace.points x).Nodup := by
  have h (p : Fin n → S) : (SymmetricProductSpace.points (SymmetricProductSpace.mk p)).Nodup ↔
      Function.Injective p := by
    rw [SymmetricProductSpace.points_mk, Multiset.coe_nodup, List.nodup_ofFn]
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  exact ⟨fun ⟨q, hq, he⟩ => he ▸ fun hn => hq ((h q).1 hn), fun hn => ⟨p, fun hp => hn ((h p).2 hp), rfl⟩⟩

/-- Along one diagram, compared by the identity, a trivialisation fixes both tori pointwise. -/
theorem trivialisation_fixes_tori {F : ℝ → D.SymProduct → D.SymProduct}
    (h : IsTrivialisation D (fun _ => D) (fun _ => id) F) (t : ℝ) {x : D.SymProduct}
    (hx : x ∈ torus (Set.range ∘ D.lower) ∪ torus (Set.range ∘ D.upper)) : F t x = x := by
  obtain ⟨G, hG, -⟩ := h
  obtain ⟨-, -, -, hc, hf, -⟩ := hG t
  exact ((DiagramImageSanity.carries_id_iff _ _).1 (hc x)).trans (hf x hx)

/-- Along one diagram, compared by the identity, a trivialisation keeps the divisor of the
basepoint. -/
theorem trivialisation_keeps_divisor {F : ℝ → D.SymProduct → D.SymProduct}
    (h : IsTrivialisation D (fun _ => D) (fun _ => id) F) (t : ℝ) (x : D.SymProduct) :
    F t x ∈ pointDivisor _ D.basepoint ↔ x ∈ pointDivisor _ D.basepoint := by
  obtain ⟨G, hG, -⟩ := h
  obtain ⟨-, -, -, hc, -, hd⟩ := hG t
  rw [(DiagramImageSanity.carries_id_iff _ _).1 (hc x)]
  exact hd x

/-- Along one diagram, compared by the identity, a trivialisation is an isotopy: each point
moves along a continuous path. -/
theorem trivialisation_path_continuous {F : ℝ → D.SymProduct → D.SymProduct}
    (h : IsTrivialisation D (fun _ => D) (fun _ => id) F) (x : D.SymProduct) :
    Continuous fun t => F t x := by
  obtain ⟨G, hG, hc, -⟩ := h
  have he : ∀ t, F t x = G t x := fun t =>
    (DiagramImageSanity.carries_id_iff _ _).1 ((hG t).2.2.2.1 x)
  simp only [he]
  exact hc.comp (continuous_id.prodMk continuous_const)

/-- Along one diagram, compared by the identity, a trivialisation moves a tuple along a smooth path
while its points stay apart. -/
theorem trivialisation_path_smooth {F : ℝ → D.SymProduct → D.SymProduct}
    (h : IsTrivialisation D (fun _ => D) (fun _ => id) F) {x : D.SymProduct}
    (hx : x ∉ repeatedTuples _ _) (hF : ∀ t, F t x ∉ repeatedTuples _ _) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) ∞ fun t => F t x := by
  obtain ⟨G, hG, -, hs⟩ := h
  obtain rfl : F = G := funext fun t => funext fun x =>
    (DiagramImageSanity.carries_id_iff _ _).1 ((hG t).2.2.2.1 x)
  exact contMDiffOn_univ.1 (hs.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
    fun t _ => ⟨hx, hF t⟩)

/-- A deformation comes with a trivialisation, and along one diagram a trivialisation is an
isotopy that fixes both tori pointwise and keeps the divisor of the basepoint. -/
theorem isDeformationFamily_isotopy :
    (∀ {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation} {J : D.StructurePath}
      {D' : AnalyticDiagram X.orientation} {J' : D'.StructurePath} {T : ℝ}
      {E : ℝ → AnalyticDiagram X.orientation}
      {U : ∀ t, Set (EndomorphismField 𝓘(ℝ, Fin ((E t).genus + 1 - 1) → ℂ) (E t).SymProduct)}
      {F : ∀ t, D.SymProduct → (E t).SymProduct} {F' : D.SymProduct → D'.SymProduct}
      {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct},
      IsDeformationFamily D J D' J' T E U F F' K →
        ∃ h : ∀ t, D.Surface → (E t).Surface, IsTrivialisation D E h F) ∧
    ∀ {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation}
      {F : ℝ → D.SymProduct → D.SymProduct},
      IsTrivialisation D (fun _ => D) (fun _ => id) F →
        (∀ (t : ℝ) {x : D.SymProduct},
          x ∈ torus (Set.range ∘ D.lower) ∪ torus (Set.range ∘ D.upper) → F t x = x) ∧
        (∀ (t : ℝ) (x : D.SymProduct),
          F t x ∈ pointDivisor _ D.basepoint ↔ x ∈ pointDivisor _ D.basepoint) ∧
        ∀ x : D.SymProduct, Continuous fun t => F t x := by
  refine ⟨?_, fun h => ⟨fun t _ hx => trivialisation_fixes_tori h t hx,
    trivialisation_keeps_divisor h, trivialisation_path_continuous h⟩⟩
  intro X D J D' J' T E U F F' K hK
  obtain ⟨-, -, -, i, -, hi, -⟩ := hK
  exact ⟨i, hi⟩

/-- At the far end the trivialisation is that of the embedded surfaces on both tori and carries
the divisor of the one basepoint onto that of the other. -/
theorem trivialisation_right (h : IsDeformationFamily D J D' J' T E U F F' K) :
    ∃ e : D.Surface ≃ₜ D'.Surface, IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D D' e ∧
      (∀ x ∈ torus (Set.range ∘ D.lower) ∪ torus (Set.range ∘ D.upper), Carries e x (F' x)) ∧
      ∀ x, F' x ∈ pointDivisor _ D'.basepoint ↔ x ∈ pointDivisor _ D.basepoint := by
  obtain ⟨-, -, h1, i, hi, ⟨G, hG, -⟩, -⟩ := h
  obtain ⟨he, -⟩ := h1 (T + 1) (lt_add_one T)
  let Q := fun p : (C : AnalyticDiagram X.orientation) × (D.SymProduct → C.SymProduct) =>
    ∃ e : D.Surface ≃ₜ p.1.Surface, IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D p.1 e ∧
      (∀ x ∈ torus (Set.range ∘ D.lower) ∪ torus (Set.range ∘ D.upper), Carries e x (p.2 x)) ∧
      ∀ x, p.2 x ∈ pointDivisor _ p.1.basepoint ↔ x ∈ pointDivisor _ D.basepoint
  have hQ : Q ⟨E (T + 1), F (T + 1)⟩ := by
    obtain ⟨e, hee, hie⟩ := hi (T + 1)
    obtain ⟨-, -, -, hc, hf, hd⟩ := hG (T + 1)
    refine ⟨e, hie, fun x hx => ?_, fun x => ?_⟩
    · have := hc x
      rw [hf x hx, ← hee] at this
      exact this
    · rw [← hd x, mem_pointDivisor_iff, mem_pointDivisor_iff]
      show (E (T + 1)).basepoint ∈ SymmetricProductSpace.points (F (T + 1) x) ↔ _
      obtain ⟨p, σ, hp, hp'⟩ := hc x
      rw [← hp, ← hp', SymmetricProductSpace.mem_points_mk, SymmetricProductSpace.mem_points_mk,
        ← hie.2.2.2.2.2.2, ← hee]
      exact ⟨fun ⟨k, hk⟩ => ⟨σ k, e.injective hk⟩,
        fun ⟨k, hk⟩ => ⟨σ.symm k, by simp [hk]⟩⟩
  rw [he] at hQ
  exact hQ

/-- A deformation keeps the embedded diagram. -/
theorem exists_isImageDiagram_of_joined (h : IsJoinedByDeformation D J D' J') :
    ∃ e : D.Surface ≃ₜ D'.Surface, IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D D' e := by
  obtain ⟨T, E, F, F', K, ⟨U, -, hf⟩, -⟩ := h
  obtain ⟨e, he, -⟩ := trivialisation_right hf
  exact ⟨e, he⟩

/-- The basepoint stays where it is in the manifold. -/
theorem inclusion_basepoint_of_joined (h : IsJoinedByDeformation D J D' J') :
    D.inclusion D.basepoint = D'.inclusion D'.basepoint := by
  obtain ⟨e, he⟩ := exists_isImageDiagram_of_joined h
  exact DiagramImageSanity.map_inclusion_basepoint he

/-- Non-example: two diagrams of the three-sphere with different basepoints are not joined. -/
theorem exists_not_joined_sphere (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ D D' : AnalyticDiagram (sphere3 w).orientation, D.genus = 1 ∧ ∀ J J',
      ¬ IsJoinedByDeformation (X := sphere3 w) D J D' J' := by
  obtain ⟨D, D', h, hg, -, -, -, hc, -, -, hne⟩ := exists_diagrams_ne_basepoint
  refine ⟨D, D', hg, fun J J' hj => hne (D'.isDiagram.complexStructure.isEmbedding.injective ?_)⟩
  exact (congrFun hc D.basepoint).trans (inclusion_basepoint_of_joined (X := sphere3 w) hj)

/-- A map of a change of data joins its two ends. -/
theorem joined_of_map {f : Flavour} {m : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
    D'.homology J' f (D'.spinGenerators s)} (h : IsDeformationMap f s D J D' J' m) :
    IsJoinedByDeformation D J D' J' := by
  obtain ⟨T, E, F, F', K, hK, -⟩ := h
  exact ⟨T, E, F, F', K, hK⟩

/-- Non-example: between two diagrams with different basepoints there is no map of a change of
data. -/
theorem exists_not_isDeformationMap_sphere (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ D D' : AnalyticDiagram (sphere3 w).orientation, D.genus = 1 ∧ ∀ f s J J' m,
      ¬ IsDeformationMap (X := sphere3 w) f s D J D' J' m := by
  obtain ⟨D, D', hg, h⟩ := exists_not_joined_sphere w
  exact ⟨D, D', hg, fun f s J J' m hm => h J J' (joined_of_map (X := sphere3 w) hm)⟩

/-- The complex structure of a deformation cannot jump: if the diagrams are the first one at all
negative times, then at time zero the identity of the embedded surfaces carries multiplication by
`i` on the first surface to that on the surface of time zero. -/
theorem complexStructure_no_jump (h : IsDeformationFamily D J D' J' T E U F F' K)
    (hneg : ∀ t < 0, E t = D) (e : D.Surface ≃ₜ (E 0).Surface)
    (he : (E 0).inclusion ∘ e = D.inclusion) (p : D.Surface) (v : ℂ) :
    (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (E 0).inclusion (e p)
      (Complex.I • (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e p v))) =
      mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D.inclusion p (Complex.I • v) := by
  obtain ⟨-, -, -, i, hi, -, hcont, -⟩ := h
  have hh : ∀ t, (E t).inclusion ∘ i t = D.inclusion := fun t => by
    obtain ⟨e', he', -, -, -, hc, -⟩ := hi t
    rw [← he']
    exact hc
  have hie : i 0 = ⇑e := funext fun q => (E 0).isDiagram.complexStructure.isEmbedding.injective
    ((congrFun (hh 0) q).trans (congrFun he q).symm)
  let γ : ℝ → TangentBundle (𝓡 3) X.carrier := fun t => ⟨D.inclusion p,
    mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (E t).inclusion (i t p)
      (Complex.I • (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (i t) p v))⟩
  have hγ : Continuous γ := (hcont.comp (continuous_id.prodMk (continuous_const
    (y := (⟨p, v⟩ : TangentBundle 𝓘(ℝ, ℂ) D.Surface)))) : _)
  have hleft : ∀ t < 0, γ t =
      ⟨D.inclusion p, mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D.inclusion p (Complex.I • v)⟩ := fun t ht => by
    suffices ∀ (C : AnalyticDiagram X.orientation) (g : D.Surface → C.Surface), C = D →
        C.inclusion ∘ g = D.inclusion →
        (⟨D.inclusion p, mfderiv 𝓘(ℝ, ℂ) (𝓡 3) C.inclusion (g p)
          (Complex.I • (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g p v))⟩ :
            TangentBundle (𝓡 3) X.carrier) =
          ⟨D.inclusion p, mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D.inclusion p (Complex.I • v)⟩ from
      this (E t) (i t) (hneg t ht) (hh t)
    rintro C g rfl hg
    obtain rfl : g = id := funext fun q =>
      C.isDiagram.complexStructure.isEmbedding.injective (congrFun hg q)
    rw [mfderiv_id]
    rfl
  have : T2Space (TangentBundle (𝓡 3) X.carrier) :=
    FurtherTheory.VectorBundleCharts.t2Space_totalSpace (EuclideanSpace ℝ (Fin 3))
      (TangentSpace (𝓡 3) : X.carrier → Type _)
  have hlim := tendsto_nhds_unique
    (tendsto_const_nhds.congr' (f₂ := γ)
      (eventually_nhdsWithin_of_forall (s := Set.Iio 0) fun t ht => (hleft t ht).symm))
    ((hγ.tendsto 0).mono_left nhdsWithin_le_nhds)
  have hlim' := (Bundle.TotalSpace.mk_inj.1 hlim).symm
  rw [hie] at hlim'
  exact hlim'

/-- The count reads the far generator back through an injective trivialisation. -/
theorem deformationCount_eq (hF : Function.Injective F') (x : D.Generator) (y : D'.Generator)
    {x' : D.SymProduct} (hx : F' x' = y.1) (n : ℤ) :
    deformationCount F' K x y n = continuationCount (Set.range ∘ D.lower) (Set.range ∘ D.upper)
      D.basepoint K x.1 x' n := by
  have : F' ⁻¹' {y.1} = {x'} := Set.ext fun z => ⟨fun hz => hF (hz.trans hx.symm), fun hz => by
    rw [Set.mem_singleton_iff.1 hz]
    exact hx⟩
  rw [deformationCount, this, finsum_mem_singleton]

/-- The map of a change of data is induced through an injective matching of the generators, and
through one the count is that of the continuation strips. -/
theorem isDeformationMap_count :
    (∀ {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
      {D : AnalyticDiagram X.orientation} {J : D.StructurePath}
      {D' : AnalyticDiagram X.orientation} {J' : D'.StructurePath}
      {m : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
        D'.homology J' f (D'.spinGenerators s)}, IsDeformationMap f s D J D' J' m →
      ∃ F' K, Function.Injective F' ∧ InducesOnHomology (deformationChainMap f s F' K) m) ∧
    ∀ {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation}
      {F' : D.SymProduct → D'.SymProduct}
      {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct},
      Function.Injective F' → ∀ (x : D.Generator) (y : D'.Generator) {x' : D.SymProduct},
        F' x' = y.1 → ∀ n : ℤ,
      deformationCount F' K x y n = continuationCount (Set.range ∘ D.lower) (Set.range ∘ D.upper)
        D.basepoint K x.1 x' n := by
  refine ⟨?_, fun hF x y _ hx n => deformationCount_eq hF x y hx n⟩
  intro X f s D J D' J' m hm
  obtain ⟨T, E, F, F', K, ⟨⟨U, -, hK⟩, -⟩, hm⟩ := hm
  refine ⟨F', K, ?_, hm⟩
  obtain ⟨-, -, h1, i, -, ⟨G, hG, -⟩, -⟩ := hK
  obtain ⟨he, -⟩ := h1 (T + 1) (lt_add_one T)
  let Q := fun p : (C : AnalyticDiagram X.orientation) × (D.SymProduct → C.SymProduct) =>
    Function.Injective p.2
  have hQ : Q ⟨E (T + 1), F (T + 1)⟩ := (hG (T + 1)).2.1.injective
  rw [he] at hQ
  exact hQ

/-- For one diagram a generic family of nearly symmetric structures gives a deformation map with
the coefficients of the continuation map. -/
theorem isDeformationMap_of_isStripFamily {f : Flavour} {J₁ J₂ : D.StructurePath}
    {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
    (hK : IsStripFamily (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.marked D.nearDiagonal
      D.metric U J₁ J₂ T K)
    (hU : GenericPaths.IsNeighbourhoodFor D U)
    (hr : IsRegularStripFamily (Set.range ∘ D.lower) (Set.range ∘ D.upper) K)
    (m : D.homology J₁ f (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
      D.homology J₂ f (D.spinGenerators s))
    (hm : InducesOnHomology (levelMap (fun x y : D.spinGenerators s => continuationCount
      (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint K x.1.1 y.1.1) f.levels) m) :
    IsDeformationMap f s D J₁ D J₂ m := by
  refine ⟨T, _, _, _, K,
    ⟨⟨fun _ => U, fun _ => hU, (isDeformationFamily_const_iff D J₁ J₂ T U K).2 hK⟩, hr⟩, ?_⟩
  have : (fun x y : D.spinGenerators s => deformationCount id K x.1 y.1) =
      fun x y => continuationCount (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint K
        x.1.1 y.1.1 :=
    funext fun x => funext fun y => funext fun n =>
      deformationCount_eq Function.injective_id x.1 y.1 rfl n
  exact (congrArg (fun c => InducesOnHomology (levelMap c f.levels) m) this).mpr hm

/-! ### The standard diagram of genus one -/

section Clifford

open AnalyticDiagramSanity TorusSphereMaps Metric FloerTheory

variable {ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The crossing of the two circles through the angle `π`. -/
noncomputable abbrev crossingPi : SymmetricProductSpace AngleTorus 1 :=
  TorusCrossing.point (Complex.mk Real.pi Real.pi)

/-- A disc between the two circles through the angle `π` that is holomorphic for the family that
stays at the complex structure is the constant one. -/
theorem eq_const_of_mem_continuationModuli {x y : SymmetricProductSpace AngleTorus 1}
    {φ : WhitneyClass (torus (TorusModel.meridian (Circle.exp Real.pi)))
      (torus (TorusModel.longitude (Circle.exp Real.pi))) x y}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hu : u ∈ continuationModuli 𝓘(ℝ, Fin 1 → ℂ)
      (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s)
      (torus (TorusModel.meridian (Circle.exp Real.pi)))
      (torus (TorusModel.longitude (Circle.exp Real.pi))) x y φ) :
    u = ContinuousMap.const _ crossingPi := by
  obtain ⟨-, hW, -, hhol⟩ := (Set.ext_iff.1 (ContinuationSanity.continuationModuli_const
    (complexStructurePath (SymmetricProductSpace AngleTorus 1)) φ) u).1 hu
  exact TorusDiscs.eq_const Real.pi Real.pi hW hhol

/-- The point `crossingPi` is the one point of both tori. -/
theorem eq_crossingPi {x : SymmetricProductSpace AngleTorus 1}
    (hx : x ∈ torus (TorusModel.meridian (Circle.exp Real.pi)) ∩
      torus (TorusModel.longitude (Circle.exp Real.pi))) : x = crossingPi := by
  rw [TorusModel.torus_inter_torus] at hx
  exact hx

theorem crossingPi_mem : crossingPi ∈ torus (TorusModel.meridian (Circle.exp Real.pi)) ∩
    torus (TorusModel.longitude (Circle.exp Real.pi)) := by
  rw [TorusModel.torus_inter_torus]
  rfl

/-- The family that stays at the complex structure is regular between the two circles. -/
theorem isRegularStripFamily_crossingPi :
    IsRegularStripFamily (TorusModel.meridian (Circle.exp Real.pi))
      (TorusModel.longitude (Circle.exp Real.pi))
      (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s) := by
  refine ⟨fun x hx y hy φ u hu => ?_, fun x _ y _ φ _ => Set.Subsingleton.finite fun u hu u' hu' =>
    (eq_const_of_mem_continuationModuli hu).trans (eq_const_of_mem_continuationModuli hu').symm⟩
  obtain rfl := eq_crossingPi hx
  obtain rfl := eq_crossingPi hy
  obtain rfl := eq_const_of_mem_continuationModuli hu
  obtain ⟨-, hW, rfl, -⟩ := hu
  obtain ⟨r, hr, hmap, hlin, hsurj⟩ :=
    TorusCrossing.exists_stripRep_point (Complex.mk Real.pi Real.pi) hW
  refine ⟨r, hr, fun p _ => ?_, hlin, hsurj⟩
  rw [hmap]
  unfold diskExtension
  split <;> rfl

/-- The one strip of that family is the constant one, of multiplicity zero at `(1, -i)`. -/
theorem continuationCount_crossingPi (n : ℤ) :
    continuationCount (TorusModel.meridian (Circle.exp Real.pi))
      (TorusModel.longitude (Circle.exp Real.pi)) (AngleTorus.mk 1 (Circle.exp (-(Real.pi / 2))))
      (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s)
      crossingPi crossingPi n = if n = 0 then 1 else 0 := by
  set a := TorusModel.meridian (Circle.exp Real.pi)
  set b := TorusModel.longitude (Circle.exp Real.pi)
  set z := AngleTorus.mk 1 (Circle.exp (-(Real.pi / 2)))
  have hza : ∀ k, z ∉ a k := fun k h => by
    have h' : ((Circle.exp (-(Real.pi / 2)) : Circle) : ℂ).im =
        ((Circle.exp Real.pi : Circle) : ℂ).im :=
      congrArg (fun u : Circle => (u : ℂ).im) h
    simp [Circle.coe_exp] at h'
  have h1 : (1 : Circle) ≠ Circle.exp Real.pi := fun h => by
    have := congrArg (fun u : Circle => (u : ℂ).re) h
    simp [Circle.coe_exp] at this
    norm_num at this
  have hzb : ∀ k, z ∉ b k := fun k h => h1 h
  set c : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1) :=
    ContinuousMap.const _ crossingPi with hcdef
  have hW : IsWhitneyDisk (torus a) (torus b) crossingPi crossingPi c :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => crossingPi_mem.1,
      fun _ _ _ => crossingPi_mem.2⟩
  have h0 : HasClassMultiplicity SymmetricProductSpace.mk a b z (Quot.mk _ ⟨c, hW⟩) 0 := by
    refine ⟨c, hW, rfl, ∅, 0, fun ζ hζ => ⟨?_, fun h => absurd h (by simp)⟩,
      fun ζ h => absurd h (by simp), by simp⟩
    rintro ⟨p, hp, k, hk⟩
    have hcz : diskExtension c ζ = crossingPi := by simp [c, diskExtension, dif_pos hζ]
    rw [hcz] at hp
    rw [TorusModel.mk_injective hp] at hk
    exact absurd (congrArg Prod.fst hk).symm h1
  have hmult : ∀ m, HasClassMultiplicity SymmetricProductSpace.mk a b z
      (Quot.mk _ ⟨c, hW⟩) m ↔ m = 0 := fun m =>
    ⟨fun h => DiagramClasses.hasClassMultiplicity_unique (a := a) (b := b) hza hzb h h0,
      fun h => h ▸ h0⟩
  have hev : ∀ ζ ∈ ball (0 : ℂ) 1, diskExtension c ζ = crossingPi := fun ζ hζ => by
    simp [c, diskExtension, dif_pos (ball_subset_closedBall hζ)]
  have hmem : c ∈ continuationModuli 𝓘(ℝ, Fin 1 → ℂ)
      (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s)
      (torus a) (torus b) crossingPi crossingPi (Quot.mk _ ⟨c, hW⟩) := by
    refine ⟨(ContinuationSanity.isAlmostComplexFamily_const_iff _).2
      ComplexStructurePath.isAlmostComplexPath_smul_I, hW, rfl, contMDiffOn_const.congr hev,
      fun ζ hζ => ?_⟩
    rw [(Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hζ) hev).mfderiv_eq, mfderiv_const]
    exact (map_zero _).symm
  have key : ∀ φ u, u ∈ continuationModuli 𝓘(ℝ, Fin 1 → ℂ)
      (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s)
      (torus a) (torus b) crossingPi crossingPi φ → u = c ∧ φ = Quot.mk _ ⟨c, hW⟩ := by
    intro φ u hu
    obtain rfl := eq_const_of_mem_continuationModuli hu
    obtain ⟨-, hW', hφ, -⟩ := hu
    exact ⟨rfl, hφ.symm⟩
  unfold continuationCount
  split_ifs with hn
  · subst hn
    have hset : ∀ u, (∃ φ : WhitneyClass (torus a) (torus b) crossingPi crossingPi,
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ ↔ μ = 0) ∧
        (∀ m, HasClassMultiplicity SymmetricProductSpace.mk a b z φ m ↔ m = 0) ∧
        u ∈ continuationModuli 𝓘(ℝ, Fin 1 → ℂ)
          (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s)
          (torus a) (torus b) crossingPi crossingPi φ) ↔ u = c := fun u =>
      ⟨fun ⟨φ, _, _, hu⟩ => (key φ u hu).1, fun h =>
        ⟨_, TorusModel.isMaslovIndex_iff crossingPi_mem crossingPi_mem _, hmult, h ▸ hmem⟩⟩
    simp [hset]
  · refine (congrArg (fun U : Set _ => (U.ncard : ZMod 2))
      (Set.eq_empty_of_forall_notMem ?_)).trans (by simp)
    rintro u ⟨φ, -, hm, hu⟩
    exact hn ((hm 0).1 ((key φ u hu).2 ▸ h0)).symm

/-- Example of genus one: on the standard diagram of the sphere the family that stays at the
complex structure is a generic deformation of it into itself. -/
theorem isGenericDeformation_clifford (w : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hι : IsCliffordEmbedding ι) :
    IsGenericDeformation (X := sphere3 w) (cliffordDiagram hι) (complexStructurePath _)
      (cliffordDiagram hι) (complexStructurePath _) 0 (fun _ => cliffordDiagram hι)
      (fun _ => id) id fun r _ => complexStructurePath _ r := by
  obtain ⟨hp, ⟨U, hU, hJU⟩, -⟩ := VertexSanity.complexStructurePath_mem_genericPaths_clifford hι
  refine ⟨⟨fun _ => U, fun _ => hU, isDeformationFamily_refl (X := sphere3 w) _ _ ⟨hp, hJU⟩ 0⟩, ?_⟩
  show IsRegularStripFamily (Set.range ∘ lowerCircle) (Set.range ∘ upperCircle)
    (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s)
  rw [range_lowerCircle, range_upperCircle]
  exact isRegularStripFamily_crossingPi

/-- Example of genus one: the standard diagram with its complex structure is joined to itself. -/
theorem isJoinedByDeformation_clifford (w : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hι : IsCliffordEmbedding ι) :
    IsJoinedByDeformation (X := sphere3 w) (cliffordDiagram hι) (complexStructurePath _)
      (cliffordDiagram hι) (complexStructurePath _) :=
  ⟨_, _, _, _, _, isGenericDeformation_clifford w hι⟩

/-- Example of genus one: on the standard diagram a generic deformation moves the complex
structure, the identity of the embedded surfaces being no longer holomorphic at its far end. -/
theorem exists_isJoinedByDeformation_moving (w : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hι : IsCliffordEmbedding ι) :
    ∃ (D' : AnalyticDiagram (sphere3 w).orientation) (J' : D'.StructurePath)
      (e : (cliffordDiagram hι).Surface ≃ₜ D'.Surface),
      IsImageDiagram (X := sphere3 w) (X' := sphere3 w)
        (Diffeomorph.refl (𝓡 3) (sphere3 w).carrier ∞) (cliffordDiagram hι) D' e ∧
      ¬ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e ∧
      IsJoinedByDeformation (X := sphere3 w) (cliffordDiagram hι) (complexStructurePath _) D' J' := by
  refine FloerTheory.MovingStructure.exists_joined_moving_structure (X := sphere3 w)
    (cliffordDiagram hι).isDiagram (cliffordDiagram hι).sphere_eq_const
    (cliffordDiagram hι).exists_isNearlySymmetric (cliffordDiagram hι).meetsEveryRegion
    (cliffordDiagram hι).basepoint_mem_marked (cliffordDiagram hι).disjoint_closure
    (fun _ _ => rfl) (fun _ _ => rfl) ?_ ?_ (VertexSanity.isNeighbourhoodFor_clifford hι) ?_
  · simp [cliffordDiagram, AngleTorus.mk]
  · rintro x ⟨p, hp, rfl⟩
    rw [FloerTheory.TorusTwist.pointDiffeo_mk]
    exact hp.1
  · show IsRegularStripFamily (Set.range ∘ lowerCircle) (Set.range ∘ upperCircle)
      (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s)
    rw [range_lowerCircle, range_upperCircle]
    exact isRegularStripFamily_crossingPi

/-- So on the three-sphere some deformation moves the complex structure. -/
theorem exists_isJoinedByDeformation_not_holomorphic
    (w : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ (D D' : AnalyticDiagram (sphere3 w).orientation) (J : D.StructurePath) (J' : D'.StructurePath)
      (e : D.Surface ≃ₜ D'.Surface),
      IsImageDiagram (X := sphere3 w) (X' := sphere3 w)
        (Diffeomorph.refl (𝓡 3) (sphere3 w).carrier ∞) D D' e ∧
      ¬ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e ∧ IsJoinedByDeformation (X := sphere3 w) D J D' J' := by
  obtain ⟨ι, -, -, -, hι, -⟩ := exists_isComplexHeegaardDiagram_clifford
  obtain ⟨D', J', e, h⟩ := exists_isJoinedByDeformation_moving w hι
  exact ⟨_, D', _, J', e, h⟩

/-- On the standard diagram the discs between the crossing and itself have no index one, so the
differential is zero whatever the path. -/
theorem levelCount_crossingPi (z : AngleTorus)
    (J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x)
    (a b : Fin 1 → Set AngleTorus) (ha : a = TorusModel.meridian (Circle.exp Real.pi))
    (hb : b = TorusModel.longitude (Circle.exp Real.pi)) {x y : SymmetricProductSpace AngleTorus 1}
    (hx : x ∈ torus a ∩ torus b) (hy : y ∈ torus a ∩ torus b) (n : ℤ) :
    levelCount SymmetricProductSpace.mk a b z J x y n = 0 := by
  subst ha hb
  obtain rfl := eq_crossingPi hx
  obtain rfl := eq_crossingPi hy
  unfold levelCount
  split_ifs
  · rfl
  · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h =>
      one_ne_zero ((TorusModel.isMaslovIndex_iff crossingPi_mem crossingPi_mem φ 1).1 h.1)

/-- The twists fix the circles and the basepoint of the standard diagram. -/
theorem isTwist_clifford (hι : IsCliffordEmbedding ι) (a : ℝ) :
    MovingStructure.IsTwist (cliffordDiagram hι) (TorusTwist.twistDiffeo a) :=
  ⟨TorusTwist.isSurfaceComplexStructure_twist (cliffordDiagram hι).isDiagram.complexStructure a,
    fun _ => funext fun _ => TorusTwist.twist_eq_self_of_snd a rfl,
    fun _ => funext fun _ => TorusTwist.twist_eq_self_of_fst a rfl,
    TorusTwist.twist_eq_self_of_nonneg a (by simp [cliffordDiagram, AngleTorus.mk])⟩

/-- Example: along a smooth step from the standard diagram to a twist of it the family that stays
at the complex structure is a generic deformation. -/
theorem isGenericDeformation_moving (w : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hι : IsCliffordEmbedding ι) :
    IsGenericDeformation (X := sphere3 w) (cliffordDiagram hι) (complexStructurePath _)
      (MovingStructure.twistedDiagram (cliffordDiagram hι) (TorusTwist.twistDiffeo 1)
        (isTwist_clifford hι 1))
      (fun _ => MovingStructure.movedStructure (X := sphere3 w) (D := cliffordDiagram hι)
        TorusTwist.symTwist 1) 1
      (fun t => MovingStructure.twistedDiagram (cliffordDiagram hι)
        (TorusTwist.twistDiffeo (Real.smoothTransition t)) (isTwist_clifford hι _))
      (fun t => TorusTwist.symTwist (Real.smoothTransition t)) (TorusTwist.symTwist 1)
      fun r _ => complexStructurePath (cliffordDiagram hι).SymProduct r := by
  let D : AnalyticDiagram (sphere3 w).orientation := cliffordDiagram hι
  obtain ⟨J₀, hdata, -⟩ := D.exists_isNearlySymmetric
  have hN : ∀ a, IsNearlySymmetric (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.marked
      D.nearDiagonal D.metric (MovingStructure.movedStructure (D := D) TorusTwist.symTwist a) :=
    fun a => ⟨hdata, TorusTwist.isNearlySymmetricPathFor_moved a (by
      rintro x ⟨p, hp, rfl⟩
      rw [TorusTwist.pointDiffeo_mk]
      exact hp.1) hdata.2.2.2.2.2.2⟩
  exact MovingStructure.isGenericDeformation_twisted (X := sphere3 w) (D := D)
    (ψ := TorusTwist.twistDiffeo) (Φ := TorusTwist.symTwist) (isTwist_clifford hι)
    TorusTwist.twist_zero TorusTwist.symTwist_zero TorusTwist.continuous_twistTangent
    (TorusTwist.continuous_twistTangent.comp
      ((continuous_neg.comp continuous_fst).prodMk continuous_snd))
    TorusTwist.carries_symTwist (VertexSanity.isNeighbourhoodFor_clifford hι)
    (fun a => ⟨hN a, hN a⟩) (by
      show IsRegularStripFamily (Set.range ∘ lowerCircle) (Set.range ∘ upperCircle)
        (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s)
      rw [range_lowerCircle, range_upperCircle]
      exact isRegularStripFamily_crossingPi)

/-- On the standard diagram a deformation reaches the moved complex structure and none jumps to
it: if the diagrams are the standard one at negative times and the moved one at time zero, no
family is a deformation with them. -/
theorem exists_joined_not_jump (w : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ (D D' : AnalyticDiagram (sphere3 w).orientation) (J : D.StructurePath) (J' : D'.StructurePath),
      IsJoinedByDeformation (X := sphere3 w) D J D' J' ∧
      ∀ E : ℝ → AnalyticDiagram (sphere3 w).orientation, (∀ t < 0, E t = D) → E 0 = D' →
        ∀ (J₁ : D.StructurePath) (D'' : AnalyticDiagram (sphere3 w).orientation)
          (J'' : D''.StructurePath) (T : ℝ) U F F' K,
          ¬ IsDeformationFamily (X := sphere3 w) D J₁ D'' J'' T E U F F' K := by
  obtain ⟨ι, -, -, -, hι, -⟩ := exists_isComplexHeegaardDiagram_clifford
  refine ⟨_, _, _, _, ⟨_, _, _, _, _, isGenericDeformation_moving w hι⟩, ?_⟩
  intro E hneg hzero J₁ D'' J'' T U F F' K
  obtain ⟨p, v, hne⟩ := MovingStructure.exists_twistDeriv_smul_ne (one_ne_zero (α := ℝ))
  exact MovingStructure.not_isDeformationFamily_jump (X := sphere3 w) (TorusTwist.twistDiffeo 1)
    (isTwist_clifford hι 1) ⟨p, v, hne⟩ hneg hzero J₁ D'' J'' T U F F' K

/-- Value: along the deformation of the standard diagram that moves the complex structure there
is a map of a change of data, and it is bijective; the path at the far end is not the complex
structure of its diagram. -/
theorem exists_isDeformationMap_moving (w : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) (sphere3 w).carrier) :
    ∃ (D D' : AnalyticDiagram (sphere3 w).orientation) (J : D.StructurePath) (J' : D'.StructurePath)
      (e : D.Surface ≃ₜ D'.Surface)
      (m : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
        D'.homology J' f (D'.spinGenerators s)),
      IsImageDiagram (X := sphere3 w) (X' := sphere3 w)
        (Diffeomorph.refl (𝓡 3) (sphere3 w).carrier ∞) D D' e ∧
      ¬ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e ∧ J' 0 ≠ complexStructure D'.SymProduct ∧
      IsDeformationMap (X := sphere3 w) f s D J D' J' m ∧ Function.Bijective m := by
  obtain ⟨ι, -, -, -, hι, -⟩ := exists_isComplexHeegaardDiagram_clifford
  let D : AnalyticDiagram (sphere3 w).orientation := cliffordDiagram hι
  have hψ : ∀ a, MovingStructure.IsTwist D (TorusTwist.twistDiffeo a) := isTwist_clifford hι
  have hcarries := TorusTwist.carries_symTwist
  have hK := isGenericDeformation_moving w hι
  set D' := MovingStructure.twistedDiagram D (TorusTwist.twistDiffeo 1) (hψ 1)
  have hgen : D'.spinGenerators s = D.spinGenerators s :=
    MovingStructure.spinGenerators_twisted (X := sphere3 w) D _ (hψ 1) s
  obtain ⟨hu⟩ := nonempty_unique_generator hι
  have hone : ∀ x y : D.Generator, x = y := fun x y => (hu.uniq x).trans (hu.uniq y).symm
  have hzero : ∀ (K : D.StructurePath) (x y : D.Generator) (n : ℤ), levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower)
        (Set.range ∘ D.upper) D.basepoint K x.1 y.1 n = 0 := fun K x y n =>
    levelCount_crossingPi _ K _ _ range_lowerCircle range_upperCircle x.2 y.2 n
  have hc : (fun (x : D.spinGenerators s) (y : D'.spinGenerators s) =>
      deformationCount (X := sphere3 w) (D := D) (D' := D') (TorusTwist.symTwist 1)
        (fun r _ => complexStructurePath _ r) x.1 y.1) =
      pointCoefficient fun x y => y = Equiv.setCongr hgen.symm x := by
    funext x y n
    have hxy : y = Equiv.setCongr hgen.symm x := Subtype.ext (hone _ _)
    have hx' : (TorusTwist.symTwist 1) y.1.1 = y.1.1 := by
      have hy : (y.1.1 : SymmetricProductSpace AngleTorus 1) ∈
          torus (TorusModel.meridian (Circle.exp Real.pi)) ∩
            torus (TorusModel.longitude (Circle.exp Real.pi)) := by
        rw [← range_lowerCircle, ← range_upperCircle]
        exact y.1.2
      rw [eq_crossingPi hy]
      obtain ⟨p, σ, hp, hp'⟩ := hcarries 1 crossingPi
      rw [← hp', ← hp, Subsingleton.elim σ (Equiv.refl _)]
      refine congrArg SymmetricProductSpace.mk (funext fun k => ?_)
      have : p = fun _ => AngleTorus.mk (Circle.exp Real.pi) (Circle.exp Real.pi) :=
        TorusModel.mk_injective (hp.trans (eq_crossingPi crossingPi_mem))
      show TorusTwist.twist (-1) (p k) = p k
      rw [this]
      exact TorusTwist.twist_eq_self_of_snd _ rfl
    rw [deformationCount_eq (X := sphere3 w) (TorusTwist.symTwist 1).injective x.1 y.1
      (x' := y.1.1) hx', pointCoefficient]
    simp only [hxy, and_true]
    suffices ∀ (a b : Fin 1 → Set AngleTorus) (p q : SymmetricProductSpace AngleTorus 1),
        a = TorusModel.meridian (Circle.exp Real.pi) →
        b = TorusModel.longitude (Circle.exp Real.pi) → p ∈ torus a ∩ torus b →
        q ∈ torus a ∩ torus b →
        continuationCount a b (AngleTorus.mk 1 (Circle.exp (-(Real.pi / 2))))
          (fun r _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) r) p q n =
          if n = 0 then 1 else 0 from
      (this _ _ _ _ range_lowerCircle range_upperCircle x.1.2 x.1.2).trans (by congr)
    rintro _ _ p q rfl rfl hp hq
    rw [eq_crossingPi hp, eq_crossingPi hq]
    exact continuationCount_crossingPi n
  obtain ⟨m, hm, hb⟩ := MovingStructure.exists_bijective_inducesOnHomology
    (Equiv.setCongr hgen.symm) f.levels
    (cG := fun x y : D.spinGenerators s => levelCount SymmetricProductSpace.mk
      (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint (complexStructurePath _) x.1.1 y.1.1)
    (cG' := fun x y : D'.spinGenerators s => levelCount SymmetricProductSpace.mk
      (Set.range ∘ D'.lower) (Set.range ∘ D'.upper) D'.basepoint
      (fun _ => MovingStructure.movedStructure (D := D) TorusTwist.symTwist 1) x.1.1 y.1.1)
    (fun x y => hzero _ x.1 y.1) (fun x y => hzero _ x.1 y.1) hc
  refine ⟨D, D', complexStructurePath _, fun _ => MovingStructure.movedStructure (D := D)
      TorusTwist.symTwist 1, (TorusTwist.twistDiffeo 1).symm.toHomeomorph, m,
    MovingStructure.isImageDiagram_twisted (X := sphere3 w) (hψ 1) _
      (fun p => (TorusTwist.twistDiffeo 1).apply_symm_apply p),
    TorusTwist.not_mdifferentiable_twist (neg_ne_zero.2 one_ne_zero), fun h => ?_,
    ⟨_, _, _, _, _, hK, hm⟩, hb⟩
  obtain ⟨p, v, hne⟩ := MovingStructure.exists_twistDeriv_smul_ne
    (neg_ne_zero.2 (one_ne_zero (α := ℝ)))
  refine hne ?_
  obtain ⟨x, rfl⟩ : ∃ x, TorusTwist.pointDiffeo x = p :=
    ⟨_, TorusTwist.pointDiffeo.apply_symm_apply p⟩
  obtain ⟨ξ, rfl⟩ : ∃ ξ, TorusTwist.dPoint x ξ = v := by
    obtain ⟨q, rfl⟩ := TorusShear.realMk.toEquiv.surjective x
    exact ⟨_, TorusTwist.mfderiv_pointDiffeo_dMk q fun _ => v⟩
  have hi := NearlySymmetricTransport.intertwines_transport (TorusTwist.symTwist 1)
    (complexStructurePath (SymmetricProductSpace AngleTorus 1)) 0 x ξ
  have hh : NearlySymmetricTransport.transport (TorusTwist.symTwist 1)
      (complexStructurePath (SymmetricProductSpace AngleTorus 1)) 0 =
        complexStructure (SymmetricProductSpace AngleTorus 1) := h
  rw [hh] at hi
  have h1 := congrArg (TorusTwist.dPoint (TorusTwist.symTwist 1 x)) hi
  exact ((congrArg (TorusTwist.twistDeriv (-1) _) (TorusTwist.mfderiv_pointDiffeo_smul x ξ).symm).trans
    ((TorusTwist.mfderiv_symTwist 1 x _).symm.trans (h1.trans
      ((TorusTwist.mfderiv_pointDiffeo_smul _ _).trans
        (congrArg _ (TorusTwist.mfderiv_symTwist 1 x ξ))))))

/-- Value of genus one: the constant strip at the crossing counts once, so that family gives the
identity. -/
theorem isDeformationMap_clifford (w : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hι : IsCliffordEmbedding ι) (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) (sphere3 w).carrier) :
    IsDeformationMap (X := sphere3 w) f s (cliffordDiagram hι) (complexStructurePath _)
      (cliffordDiagram hι) (complexStructurePath _) LinearMap.id := by
  refine ⟨_, _, _, _, _, isGenericDeformation_clifford w hι, ?_⟩
  obtain ⟨hu⟩ := nonempty_unique_generator hι
  have hsub : Subsingleton ((cliffordDiagram hι).spinGenerators s) :=
    ⟨fun p q => Subtype.ext ((hu.uniq p.1).trans (hu.uniq q.1).symm)⟩
  have hval : ∀ (x y : (cliffordDiagram hι).spinGenerators s) (n : ℤ),
      deformationCount (X := sphere3 w) id (fun r _ => complexStructurePath _ r) x.1 y.1 n =
        if n = 0 then 1 else 0 := fun x y n => by
    rw [deformationCount_eq (X := sphere3 w) Function.injective_id x.1 y.1 (x' := y.1.1) rfl]
    suffices ∀ (a b : Fin 1 → Set AngleTorus) (p q : SymmetricProductSpace AngleTorus 1),
        a = TorusModel.meridian (Circle.exp Real.pi) →
        b = TorusModel.longitude (Circle.exp Real.pi) → p ∈ torus a ∩ torus b →
        q ∈ torus a ∩ torus b →
        continuationCount a b (AngleTorus.mk 1 (Circle.exp (-(Real.pi / 2))))
          (fun r _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) r) p q n =
          if n = 0 then 1 else 0 from
      this _ _ _ _ range_lowerCircle range_upperCircle x.1.2 y.1.2
    rintro _ _ p q rfl rfl hp hq
    rw [eq_crossingPi hp, eq_crossingPi hq]
    exact continuationCount_crossingPi n
  exact (congrArg (fun g => InducesOnHomology g LinearMap.id)
    (NaturalityContinuationSanity.levelMap_eq_id _ hval _)).mpr
    LevelMapSanity.inducesOnHomology_id

end Clifford

/-! ### The diagram of genus zero -/

/-- The three-sphere based at the basepoint of its diagram of genus zero. -/
noncomputable abbrev sphere0 : BasedThreeManifold :=
  sphere3 (SphereDiagram.analyticDiagram.inclusion SphereDiagram.analyticDiagram.basepoint)

theorem subsingleton_sphere : Subsingleton SphereDiagram.analyticDiagram.SymProduct :=
  SphereDiagram.subsingleton_symmetricProduct (OnePoint ℂ)

/-- Example: on the diagram of genus zero the constant family is a generic deformation. -/
theorem isGenericDeformation_sphere (J : SphereDiagram.analyticDiagram.StructurePath) :
    IsGenericDeformation (X := sphere0) SphereDiagram.analyticDiagram J
      SphereDiagram.analyticDiagram J 0 (fun _ => SphereDiagram.analyticDiagram) (fun _ => id) id
      fun r _ => J r := by
  have : Subsingleton SphereDiagram.analyticDiagram.SymProduct := subsingleton_sphere
  have hJ := PointOrientation.isNearlySymmetricPathFor_zeroDim
    (d := SphereDiagram.analyticDiagram.genus + 1 - 1) rfl SymmetricProductSpace.mk
    SphereDiagram.analyticDiagram.nearDiagonal SphereDiagram.analyticDiagram.metric J
  have hgen : J ∈ GenericPaths SphereDiagram.analyticDiagram := by
    rw [VertexSanity.genericPaths_sphereDiagram]
    exact hJ
  obtain ⟨-, ⟨U, hU, hJU⟩, -⟩ := hgen
  exact ⟨⟨fun _ => U, fun _ => hU, isDeformationFamily_refl (X := sphere0) _ J ⟨hJ, hJU⟩ 0⟩,
    NaturalityContinuationSanity.isRegularStripFamily_point
      (S := SphereDiagram.analyticDiagram.Surface) _ _ _⟩

/-- Example: on the diagram of genus zero every path is joined to itself. -/
theorem isJoinedByDeformation_sphere (J : SphereDiagram.analyticDiagram.StructurePath) :
    IsJoinedByDeformation (X := sphere0) SphereDiagram.analyticDiagram J
      SphereDiagram.analyticDiagram J :=
  ⟨_, _, _, _, _, isGenericDeformation_sphere J⟩

/-- The diagram of genus zero with the one marked point `0` or, for `b`, with the marked points
`0` and `∞`. -/
noncomputable def markedDiagram (b : Bool) : AnalyticDiagram sphere0.orientation :=
  { SphereDiagram.analyticDiagram with
    marked := if b then {((0 : ℂ) : OnePoint ℂ), OnePoint.infty} else {((0 : ℂ) : OnePoint ℂ)}
    exists_isNearlySymmetric := by
      obtain ⟨⟨-, -, ho, hd, -, hc, hg⟩, hJ⟩ :=
        SphereDiagram.isNearlySymmetric_id (Set.range ∘ SphereDiagram.analyticDiagram.lower)
          (Set.range ∘ SphereDiagram.analyticDiagram.upper)
      refine ⟨_, ⟨?_, ?_, ho, ?_, ?_, hc, hg⟩, hJ⟩
      · split
        · exact (Set.finite_singleton _).insert _
        · exact Set.finite_singleton _
      · exact Set.disjoint_iUnion_right.2 fun k => Fin.elim0 (k : Fin 0)
      · rintro _ ⟨q, hq, rfl⟩
        exact (hq fun k => k.elim0).elim
      · rintro _ ⟨q, ⟨k, -⟩, rfl⟩
        exact k.elim0
    meetsEveryRegion := fun x hx => by
      obtain ⟨z, hz, hc⟩ := SphereDiagram.analyticDiagram.meetsEveryRegion x hx
      refine ⟨z, ?_, hc⟩
      obtain rfl := hz
      split
      · exact Set.mem_insert _ _
      · rfl
    basepoint_mem_marked := by
      show ((0 : ℂ) : OnePoint ℂ) ∈ _
      split
      · exact Set.mem_insert _ _
      · rfl }

/-- Example: the data at the two ends of a deformation may differ: on the sphere marking one more
point is a deformation. -/
theorem exists_isJoinedByDeformation_ne :
    ∃ (X : BasedThreeManifold) (D D' : AnalyticDiagram X.orientation) (J : D.StructurePath)
      (J' : D'.StructurePath), IsJoinedByDeformation D J D' J' ∧ D' ≠ D := by
  have : Subsingleton SphereDiagram.analyticDiagram.SymProduct := subsingleton_sphere
  have hd : ∀ v w : Fin 0 → ℂ, v = w := fun v w => Subsingleton.elim _ _
  choose U hU using fun b : Bool => show ∃ U, GenericPaths.IsNeighbourhoodFor (markedDiagram b) U
    from let ⟨_, _, ⟨U, hU, _⟩, _⟩ := GenericPaths.nonempty_of_genus_eq_zero (markedDiagram b) rfl
      ⟨U, hU⟩
  have hi : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (markedDiagram false).inclusion :=
    (markedDiagram false).isDiagram.complexStructure.contMDiff
  have : Subsingleton (TangentBundle 𝓘(ℝ, Fin ((markedDiagram false).genus + 1 - 1) → ℂ)
      (markedDiagram false).SymProduct) := by
    refine ⟨fun v w => ?_⟩
    obtain ⟨p, v⟩ := v
    obtain ⟨p', w⟩ := w
    obtain rfl : p = p' := subsingleton_sphere.elim _ _
    exact congrArg _ (hd v w)
  have hC : ∀ x : (markedDiagram false).SymProduct,
      Carries (id : (markedDiagram false).Surface → (markedDiagram false).Surface) x x :=
    fun x => by
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    exact ⟨p, Equiv.refl _, rfl, rfl⟩
  let c : ∀ b, (markedDiagram b).StructurePath := fun b => complexStructurePath _
  refine ⟨sphere0, markedDiagram false, markedDiagram true, c false, c true,
    ⟨0, fun t => markedDiagram (decide (0 ≤ t)), fun _ => id, id,
      fun r _ => c false r, ⟨fun t => U (decide (0 ≤ t)), fun _ => hU _, ?_⟩,
      NaturalityContinuationSanity.isRegularStripFamily_point
        (S := SphereDiagram.analyticDiagram.Surface) _ _ _⟩, fun h => ?_⟩
  · refine ⟨⟨fun _ _ _ _ _ => hd _ _, contMDiffOn_of_subsingleton⟩,
      fun t ht => ⟨?_, fun _ _ => rfl⟩, fun t ht => ⟨?_, fun _ _ x v => hd _ _⟩, fun _ => id,
      fun t => ⟨Homeomorph.refl _, rfl, rfl, Set.image_id _, Set.image_id _, rfl,
        by simp only [Diffeomorph.coe_refl, Set.image_id]; rfl,
        by simp only [Diffeomorph.coe_refl, Set.image_id]; rfl, rfl⟩,
      ⟨fun _ => id, fun t => ⟨contMDiff_id, Function.bijective_id,
        fun x => ⟨fun v w _ => hd v w, fun v => ⟨v, hd _ _⟩⟩, hC,
        fun _ _ => rfl, fun _ => Iff.rfl⟩, continuous_snd, contMDiffOn_snd⟩, ?_,
      fun t r _ => ⟨complexStructure _, (hU _).2.1,
        AnalyticDiagramSanity.isNearlySymmetric_complexStructure _, fun x v => hd _ _⟩⟩
    · exact congrArg (fun b => (⟨markedDiagram b, id⟩ :
        (C : AnalyticDiagram sphere0.orientation) ×
          ((markedDiagram false).SymProduct → C.SymProduct)))
        (decide_eq_false (by linarith [neg_zero (G := ℝ)] : ¬ (0 : ℝ) ≤ t))
    · exact congrArg (fun b => (⟨markedDiagram b, id⟩ :
        (C : AnalyticDiagram sphere0.orientation) ×
          ((markedDiagram false).SymProduct → C.SymProduct)))
        (decide_eq_true (le_of_lt ht : (0 : ℝ) ≤ t))
    · refine ((hi.continuous_tangentMap (by simp)).comp
        (ComplexStructurePath.contMDiff_tangent_smul_I (E := ℂ)
          (X := (markedDiagram false).Surface)).continuous).comp
          continuous_snd |>.congr fun p => ?_
      show _ = (⟨_, _⟩ : TangentBundle (𝓡 3) sphere0.carrier)
      erw [mfderiv_id]
      rfl
  · injection h with _ _ _ _ _ _ _ _ _ _ hm
    simp only [Bool.false_eq_true, if_false, if_true] at hm
    have h : (OnePoint.infty : OnePoint ℂ) ∈ ({((0 : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ)) :=
      hm ▸ Set.mem_insert_of_mem _ rfl
    exact OnePoint.infty_ne_coe _ h

/-- The near end of a generic deformation lies in a neighbourhood of the complex structure
without spheres through the generators. -/
theorem exists_neighbourhood_left (h : IsGenericDeformation D J D' J' T E F F' K) :
    ∃ W, GenericPaths.IsNeighbourhoodFor D W ∧ ∀ r ∈ Set.Icc (0 : ℝ) 1, J r ∈ W := by
  obtain ⟨⟨U, hU, -, h0, -, i, -, -, -, hN⟩, -⟩ := h
  obtain ⟨he, hK⟩ := h0 (-T - 1) (sub_one_lt _)
  let Q := fun p : (C : AnalyticDiagram X.orientation) × (D.SymProduct → C.SymProduct) =>
    ∃ W, GenericPaths.IsNeighbourhoodFor p.1 W ∧
      ∀ r ∈ Set.Icc (0 : ℝ) 1, ∃ N ∈ W, CarriesField p.2 (K r (-T - 1)) N
  have hQ : Q ⟨E (-T - 1), F (-T - 1)⟩ :=
    ⟨_, hU _, fun r hr => (hN _ r hr).imp fun _ hh => ⟨hh.1, hh.2.2⟩⟩
  rw [he] at hQ
  obtain ⟨W, hW, hQ⟩ := hQ
  refine ⟨W, hW, fun r hr => ?_⟩
  obtain ⟨N, hN', hNe⟩ := hQ r hr
  have : J r = N := funext fun x => ContinuousLinearMap.ext fun v => by
    have := hNe x v
    erw [mfderiv_id] at this
    rw [hK r hr] at this
    exact this
  rwa [this]

/-- No sphere of the positive class that is holomorphic for a structure at the near end of a
generic deformation passes through a generator. -/
theorem not_isUnitSphere_left (h : IsGenericDeformation D J D' J' T E F F' K) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) {u v : C(ℂ, D.SymProduct)}
    (huv : GenericPaths.IsUnitSphere SymmetricProductSpace.mk D.basepoint (J r) u v) :
    u 0 ∉ torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper) := by
  obtain ⟨W, hW, hJ⟩ := exists_neighbourhood_left h
  exact hW.2.2.2 _ (hJ r hr) u v huv

/-- A path with a holomorphic sphere of the positive class through a generator is joined to
nothing. -/
theorem not_joined_of_isUnitSphere {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {u v : C(ℂ, D.SymProduct)}
    (huv : GenericPaths.IsUnitSphere SymmetricProductSpace.mk D.basepoint (J r) u v)
    (hu : u 0 ∈ torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)) :
    ¬ IsJoinedByDeformation D J D' J' :=
  fun ⟨_, _, _, _, _, h⟩ => not_isUnitSphere_left h hr huv hu

/-- Joined paths are nearly symmetric for their data, so no other path is joined to anything. -/
theorem isNearlySymmetric_of_joined (h : IsJoinedByDeformation D J D' J') {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    IsNearlySymmetric (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.marked D.nearDiagonal D.metric
        (J r) ∧
      IsNearlySymmetric (Set.range ∘ D'.lower) (Set.range ∘ D'.upper) D'.marked D'.nearDiagonal
        D'.metric (J' r) := by
  obtain ⟨T, E, F, F', K, ⟨U, -, hf⟩, -⟩ := h
  exact ⟨isNearlySymmetric_left hf hr, isNearlySymmetric_right hf hr⟩

/-- The zero path is nearly symmetric for no data of positive genus. -/
theorem not_isNearlySymmetric_zero (D : AnalyticDiagram X.orientation) (hg : 0 < D.genus) :
    ¬ IsNearlySymmetric (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.marked D.nearDiagonal
      D.metric ((fun _ => 0) : EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct) := by
  intro h
  have h1 : (0 : Fin (D.genus + 1 - 1) → ℂ) = -fun _ => 1 :=
    h.2.1.1 0 ⟨le_rfl, zero_le_one⟩ (SymmetricProductSpace.mk fun _ => D.basepoint) fun _ => 1
  have h2 := congrFun h1 ⟨0, by omega⟩
  norm_num at h2

/-- Non-example on one diagram: the standard diagram of genus one with its complex structure is
joined to itself, but not to or from the zero path. -/
theorem exists_not_joined_same_diagram (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ (D : AnalyticDiagram (sphere3 w).orientation) (J J' : D.StructurePath), D.genus = 1 ∧
      IsJoinedByDeformation (X := sphere3 w) D J D J ∧
      ¬ IsJoinedByDeformation (X := sphere3 w) D J D J' ∧
      ¬ IsJoinedByDeformation (X := sphere3 w) D J' D J := by
  obtain ⟨ι, -, -, -, hι, -⟩ := exists_isComplexHeegaardDiagram_clifford
  let D : AnalyticDiagram (sphere3 w).orientation := AnalyticDiagramSanity.cliffordDiagram hι
  refine ⟨D, complexStructurePath _, fun _ _ => 0, rfl, isJoinedByDeformation_clifford w hι,
    fun h => ?_, fun h => ?_⟩
  · exact not_isNearlySymmetric_zero (X := sphere3 w) D Nat.one_pos
      (isNearlySymmetric_of_joined (X := sphere3 w) h (r := 0) ⟨le_rfl, zero_le_one⟩).2
  · exact not_isNearlySymmetric_zero (X := sphere3 w) D Nat.one_pos
      (isNearlySymmetric_of_joined (X := sphere3 w) h (r := 0) ⟨le_rfl, zero_le_one⟩).1

/-- No set without the complex structure is a neighbourhood. -/
theorem not_isNeighbourhoodFor_of_notMem
    {W : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
    (h : complexStructure D.SymProduct ∉ W) : ¬ GenericPaths.IsNeighbourhoodFor D W :=
  fun hW => h hW.2.1

section RiemannSphere

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  Canon.Models.RiemannSphereOnePoint.sphere_isManifold
  Canon.Models.RiemannSphereOnePoint.sphere_riemannSurface FirstPower.chartedSpace

/-- Non-example: the spheres that neighbourhoods exclude exist.  On the Riemann sphere with `∞`
marked and curves through `0` the coordinates `ζ`, `1/ζ` are one, so no set is a neighbourhood of
the complex structure. -/
theorem not_isNeighbourhood_riemannSphere {a b : Fin 1 → Set (OnePoint ℂ)}
    (ha : ((0 : ℂ) : OnePoint ℂ) ∈ a 0) (hb : ((0 : ℂ) : OnePoint ℂ) ∈ b 0)
    (𝒥 W : Set (EndomorphismField 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → OnePoint ℂ))) :
    ¬ GenericPaths.IsNeighbourhood (fun p : Fin 1 → OnePoint ℂ => p) a b
      (OnePoint.infty : OnePoint ℂ) 𝒥 W :=
  fun h => VertexSanity.not_isSphereFree_sphere ha hb h.2.1 h.2.2.2

end RiemannSphere

/-- Values: on the sphere the map of a change of data is the identity and no other. -/
theorem isDeformationMap_sphere_iff (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) sphere0.carrier)
    (J : SphereDiagram.analyticDiagram.StructurePath)
    (m : SphereDiagram.analyticDiagram.homology J f (SphereDiagram.analyticDiagram.spinGenerators s)
      →ₗ[(ZMod 2)[X]]
      SphereDiagram.analyticDiagram.homology J f
        (SphereDiagram.analyticDiagram.spinGenerators s)) :
    IsDeformationMap (X := sphere0) f s SphereDiagram.analyticDiagram J
      SphereDiagram.analyticDiagram J m ↔ m = LinearMap.id := by
  have hsub := subsingleton_sphere
  have hgen : Subsingleton (SphereDiagram.analyticDiagram.spinGenerators s) :=
    ⟨fun p q => Subtype.ext (Subtype.ext (hsub.elim _ _))⟩
  have hval : ∀ F' K, levelMap (fun (x y : SphereDiagram.analyticDiagram.spinGenerators s) =>
      deformationCount (X := sphere0) F' K x.1 y.1) f.levels = LinearMap.id := fun F' K =>
    NaturalityContinuationSanity.levelMap_eq_id _ (fun x y n => by
      rw [deformationCount_eq (X := sphere0) (fun _ _ _ => hsub.elim _ _) x.1 y.1
        (x' := y.1.1) (hsub.elim _ _)]
      exact NaturalityContinuationSanity.continuationCount_point
        (S := SphereDiagram.analyticDiagram.Surface) _ _ _ K x.1.1 y.1.1 n) _
  constructor
  · rintro ⟨T, E, F, F', K, -, hm⟩
    exact LevelMapSanity.inducesOnHomology_unique
      ((congrArg (fun g => InducesOnHomology g m) (hval F' K)).mp hm)
      LevelMapSanity.inducesOnHomology_id
  · rintro rfl
    refine ⟨0, _, _, _, _, isGenericDeformation_sphere J, ?_⟩
    exact (congrArg (fun g => InducesOnHomology g LinearMap.id) (hval _ _)).mpr
      LevelMapSanity.inducesOnHomology_id

/-- Non-example: zero is not the map of a change of data on `HF⁻` of the sphere. -/
theorem not_isDeformationMap_zero (J : SphereDiagram.analyticDiagram.StructurePath) :
    ¬ IsDeformationMap (X := sphere0) .minus (Manifold.VectorFieldClass.mk _
      Manifold3.isRelativeVectorField_quatFrame_single) SphereDiagram.analyticDiagram J
      SphereDiagram.analyticDiagram J 0 := by
  intro h
  obtain ⟨e⟩ := InvarianceSanity.homology_spinGenerators_sphereDiagram J
  exact one_ne_zero (α := (ZMod 2)[X]) (e.symm.injective
    (((LinearMap.congr_fun ((isDeformationMap_sphere_iff _ _ J 0).1 h) (e.symm 1)).symm).trans
      (map_zero e.symm).symm))

end FloerAnalysis.DeformationSanity
