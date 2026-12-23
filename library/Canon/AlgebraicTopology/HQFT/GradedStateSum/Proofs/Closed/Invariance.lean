/-
The state sum of degrees is the same on any two triangulations of a closed 3-manifold.
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Closed.CommonCycle
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Closed.LinkedValue
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Closed.Smoothing
import Canon.Lemmas.HQFT.StateSum.Closed.CarriedDegree
import Canon.Manifold.ModelChangeEuclidean

/-!
# Invariance of the state sum of a closed 3-manifold

Two triangulations of a closed oriented 3-manifold have, up to renaming, a common subdivision
linked to both; along it the degrees of paths at the vertices differ by a gauge.  So if on one of
them the sum is the same for every gauge of its degrees, then the other has the same sum.

* `HQFT.StateSum.isOrientationChain_neg_topChain`: the chain of the positive orderings of the
  opposite signs.
* `HQFT.StateSum.Reps.degreeSum_eq_of_gauge`: the invariance.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex Function
open Canon.Stellar
open StateSum (gaugeDeg IsFlatOn)
open scoped Manifold ContDiff

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

/-- The positive orderings of the opposite signs have minus the fundamental chain as chain. -/
theorem isOrientationChain_neg_topChain {M : Type u} [TopologicalSpace M] {T : TriangulationB M}
    (oT : T.Orientation 3) :
    IsOrientationChain T.complex.toPreAbstractSimplicialComplex
      (T.signedOrderings fun s => -oT.sign s) (-topChain oT) := by
  classical
  intro v
  by_cases hv : Function.Injective v ∧ Finset.univ.image v ∈ T.complex.faces
  · obtain ⟨t, π, rfl⟩ := Canon.Stellar.exists_vertex_comp_eq hv.1 hv.2
    have hmem : t.vertex ∘ π ∈ T.signedOrderings (fun s => -oT.sign s) ↔
        Equiv.Perm.sign π = -oT.sign t := by
      refine ⟨?_, fun h => ⟨t, π, rfl, h⟩⟩
      rintro ⟨t', π', h, hs⟩
      obtain ⟨rfl, rfl⟩ := Canon.Stellar.vertex_comp_inj h
      exact hs
    rw [Finsupp.neg_apply, topChain_vertex_comp]
    simp only [hmem, and_iff_left hv.2, if_pos hv.1]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hπ | hπ <;>
      rcases Int.units_eq_one_or (oT.sign t) with ht | ht <;> simp [hπ, ht]
  · rw [if_neg hv, Finsupp.neg_apply, neg_eq_zero]
    have hc := isCycle_topChain (by decide : (3 : ℕ) ≠ 0) oT
    by_contra h
    have hmem := Finsupp.mem_support_iff.2 h
    exact hv ⟨hc.injective_of_mem_support hmem,
      (hc.image_mem v hmem).resolve_left (Finset.univ_nonempty.image v).ne_empty⟩

/-- The opposite of a cycle is a cycle. -/
theorem isCycle_neg {U : Type*} [DecidableEq U] {m : ℕ} {A : Set (Finset U)}
    {c : (Fin (m + 1) → U) →₀ ℤ} (hc : IsCycle A c) : IsCycle A (-c) where
  mapDomain_swap i j hij :=
    (map_neg (Finsupp.mapDomain.addMonoidHom _) c).trans (congrArg (-·) (hc.mapDomain_swap i j hij))
  mapDomain_tail :=
    (map_neg (Finsupp.mapDomain.addMonoidHom _) c).trans (neg_eq_zero.2 hc.mapDomain_tail)
  image_mem s hs := hc.image_mem s (Finsupp.support_neg c ▸ hs)

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ) {X : Type v'} [TopologicalSpace X] {x : X}
  (φ : FundamentalGroup.Concat X x ≃* G)

/-- The degrees of paths at the vertices multiply on every face. -/
theorem isFlatOn_edgeDegree {M : Type u} [TopologicalSpace M] (T : TriangulationB M)
    (g : C(M, X)) (path : ∀ v, Path (g (T.vertex v)) x) {s : Finset (Fin T.numVertices)}
    (hs : s ∈ T.complex.faces) :
    IsFlatOn (edgeDegree φ T g path) (s : Set (Fin T.numVertices)) :=
  fun a ha b hb c hc => edgeDegree_trans φ T g path (T.down_closed _ hs _
    (by simpa [Finset.insert_subset_iff] using ⟨ha, hb, hc⟩) (Finset.insert_nonempty _ _))

/-- **Invariance.**  If the sum of the degrees on one triangulation of a closed oriented
3-manifold is `z` for every gauge, the sum of the degrees on every other is `z`. -/
theorem Reps.degreeSum_eq_of_gauge (hγ : γ.IsGFusion k)
    (hD : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [BoundarylessManifold (𝓡∂ 3) M] (o : Manifold.Orientation (𝓡∂ 3) M)
    {T₀ T₁ : TriangulationB M} (oT₀ : T₀.Orientation 3) (oT₁ : T₁.Orientation 3)
    (hK₀ : T₀.complex.toPreAbstractSimplicialComplex.IsSingularManifold)
    (hK₁ : T₁.complex.toPreAbstractSimplicialComplex.IsSingularManifold)
    (hf₀ : Manifold.IsFundamentalCycle o oT₀.singularChain)
    (hf₁ : Manifold.IsFundamentalCycle o oT₁.singularChain) (g : C(M, X))
    (path₀ : ∀ v, Path (g (T₀.vertex v)) x) (path₁ : ∀ v, Path (g (T₁.vertex v)) x) {z : k}
    (hgauge : ∀ l : Fin T₀.numVertices → G,
      R.degreeSum T₀.complex.toPreAbstractSimplicialComplex
        (T₀.signedOrderings fun s => -oT₀.sign s)
        (gaugeDeg l (edgeDegree φ T₀ g path₀)) = z) :
    R.degreeSum T₁.complex.toPreAbstractSimplicialComplex
      (T₁.signedOrderings fun s => -oT₁.sign s) (edgeDegree φ T₁ g path₁) = z := by
  classical
  have : T2Space M := T₀.toHomeomorph.t2Space
  have : CompactSpace M := by
    have : CompactSpace T₀.complex.stdRealization :=
      isCompact_iff_compactSpace.1 (AbstractSimplicialComplex.isCompact_realization _)
    exact T₀.toHomeomorph.compactSpace
  obtain ⟨j₀⟩ : Nonempty R.Label := by
    by_contra h
    have : IsEmpty (Fin (R.n 1)) := ⟨fun i => h ⟨⟨1, i⟩⟩⟩
    exact hD (by rw [R.categoryDim_eq_sum, Finset.univ_eq_empty, Finset.sum_empty])
  have hcard : ∀ (T : TriangulationB M),
      T.complex.toPreAbstractSimplicialComplex.IsSingularManifold →
        ∀ M ∈ baseFaces T.complex, M.card ≤ 4 := fun T hK M hM =>
    hM.elim (fun h => by simp [h]) (hK.2.1 M)
  let S : TriangulationB M → TriangulationB (Manifold.OverEuclidean 3 M) := id
  obtain ⟨h, cM, hcM, hH⟩ : ∃ (h : Canon.PLHomeomorph T₁.complex T₀.complex)
      (c : C(T₁.complex.stdRealization, T₀.complex.stdRealization)),
      (∀ y, (c y : Fin T₀.numVertices → ℝ) = h.toFun y) ∧
        (T₁.toHomeomorph : C(T₁.complex.stdRealization, M)).Homotopic
          ((T₀.toHomeomorph : C(T₀.complex.stdRealization, M)).comp c) :=
    TriangulationB.exists_plHomeomorph_homotopic (S T₁) (S T₀)
  obtain ⟨A, e, p, c, hA₁, he, hA₀, hp, hlin, hcA, hpush⟩ :=
    TriangulationB.exists_positioned_common_cycle hf₀ hf₁ (hcard T₁ hK₁) h cM hcM hH
  obtain ⟨hpush₁, hpush₀⟩ := hpush low low low_mem low_mem
  set d₀ := edgeDegree φ T₀ g path₀
  set d₁ := edgeDegree φ T₁ g path₁
  obtain ⟨enc₀, henc₀, hb₀⟩ := exists_encoding T₀.numVertices
  obtain ⟨enc₁, henc₁, hb₁⟩ := exists_encoding T₁.numVertices
  have hiff₀ := R.hasClosedValue_iff_of_linked hγ hD (hcard T₀ hK₀) (K := T₀.complex)
    (fun s hs => isFlatOn_edgeDegree φ T₀ g path₀ hs) (fun a b => edgeDegree_swap φ T₀ g path₀ a b)
    henc₀ (z := z) (c := -topChain oT₀) hA₀
  have hiff₁ := R.hasClosedValue_iff_of_linked hγ hD (hcard T₁ hK₁) (K := T₁.complex)
    (fun s hs => isFlatOn_edgeDegree φ T₁ g path₁ hs) (fun a b => edgeDegree_swap φ T₁ g path₁ a b)
    henc₁ (z := z) (c := -topChain oT₁) hA₁
  have hlow : ∀ {n : ℕ} (c : (Fin 4 → Fin n) →₀ ℤ), push low (push baseLabel c) = c := fun c => by
    rw [push_push, show low ∘ baseLabel = id from funext low_baseLabel, push_id]
  -- the first triangulation has the value
  have h₀ : HasOrientedProperty low (-topChain oT₀) (R.HasClosedValue enc₀ d₀ z)
      (labelledFaces T₀.complex) := by
    have hP := oT₀.negSigns.isOrientation_positiveOrderings hK₀
    refine ⟨(fun v => baseLabel ∘ v) '' (T₀.signedOrderings fun s => -oT₀.sign s),
      push baseLabel (-topChain oT₀), ?_, ?_, ?_, hlow _, fun l => ?_⟩
    · rw [generated_labelledFaces]
      exact hK₀.map_of_injOn baseLabel_injective.injOn
    · rw [generated_labelledFaces]
      exact hP.map_of_injOn baseLabel_injective.injOn
    · rw [generated_labelledFaces]
      exact (isOrientationChain_neg_topChain oT₀).map baseLabel_injective.injOn hP
    have henc : enc₀ ∘ baseLabel = Fin.val := funext hb₀
    rw [generated_labelledFaces, map_map, henc, show (enc₀ ∘ ·) ''
      ((fun v => baseLabel ∘ v) '' (T₀.signedOrderings fun s => -oT₀.sign s)) =
        (Fin.val ∘ ·) '' (T₀.signedOrderings fun s => -oT₀.sign s) by
      simp only [Set.image_image, ← Function.comp_assoc, henc],
      R.degreeSum_map_val j₀]
    refine Eq.trans (R.degreeSum_congr _ fun a b _ _ => ?_) (hgauge (l ∘ baseLabel))
    rw [← hb₀ a, ← hb₀ b, pullDegree_apply henc₀]
    simp only [gaugeDeg, Function.comp_apply, low_baseLabel]
  -- carried to the common subdivision
  obtain ⟨Q₀, c₀, hK₀', hQ₀, hc₀, hz₀, hval₀⟩ := hiff₀.1 h₀
  have hA : IsComplex A :=
    (isComplex_iff_of_linked hA₁).1 (isComplex_image (isComplex_baseFaces _) _)
  have hev : Set.InjOn e (generated A).vertices := he.mono vertices_generated_subset
  rw [generated_image hA] at hK₀' hQ₀ hc₀ hval₀
  have hKA := IsSingularManifold.of_map hev hK₀'
  obtain ⟨Q, hQ, rfl⟩ := hQ₀.exists_image_eq hev
  obtain ⟨cQ, hcQ, hcyc⟩ := exists_isOrientationChain hKA hQ
  rw [insert_faces_generated hA] at hcyc
  obtain rfl := hc₀.unique (hcQ.map hev hQ)
  have hneg : cQ = -c := (bijOn_push_image (m := 3) he).injOn hcyc (isCycle_neg hcA)
    ((hA₀.bijOn_push (hcard T₀ hK₀) low_mem).injOn (hcyc.push e fun s hs => ⟨s, hs, rfl⟩)
      ((isCycle_neg hcA).push e fun s hs => ⟨s, hs, rfl⟩)
      (by rw [hz₀, push_neg, push_neg, hpush₀]))
  -- the degrees of the two sides differ by a gauge
  have hcar₁ := hA₁.carried_of_base
  have hcar₀ := hA₀.carried_of_base
  have hface₁ : ∀ s ∈ A, s.Nonempty → s.biUnion carrier ∈ T₁.complex.faces := fun s hs hne =>
    (hcar₁ s hs).resolve_left (hne.biUnion fun y _ => carrier_nonempty y).ne_empty
  have hface₀ : ∀ s ∈ A, s.Nonempty → (s.image e).biUnion carrier ∈ T₀.complex.faces :=
    fun s hs hne => (hcar₀ _ (Set.mem_image_of_mem _ hs)).resolve_left
      ((hne.image e).biUnion fun y _ => carrier_nonempty y).ne_empty
  have hsingle : ∀ {y}, y ∈ verts A → {y} ∈ A := fun ⟨s, hs, hys⟩ =>
    hA.mono hs (Finset.singleton_subset_iff.2 hys)
  have hpf : ∀ y : verts A, carrier y.1 ∈ T₁.complex.faces ∧
      carrier (e y.1) ∈ T₀.complex.faces := fun y =>
    ⟨by simpa using hface₁ _ (hsingle y.2) (Finset.singleton_nonempty _),
      by simpa using hface₀ _ (hsingle y.2) (Finset.singleton_nonempty _)⟩
  let P : verts A → T₁.complex.stdRealization := fun y => ⟨p y.1,
    AbstractSimplicialComplex.closedFace_subset_realization _ (hpf y).1 (hp _ y.2).1⟩
  have hcP : ∀ y, (cM (P y) : Fin T₀.numVertices → ℝ) = h.toFun (p y.1) := fun y => hcM _
  obtain ⟨m, hm⟩ := exists_gauge_edgeDegree_of_carried φ (T := T₀) (T' := T₁) (c := cM) hH g path₁
    path₀ (fun y : verts A => low y.1) (fun y => low (e y.1)) P fun y =>
      ⟨_, (hpf y).1, _, (hpf y).2, low_mem _, low_mem _, (hp _ y.2).1,
        by rw [hcP]; exact (hp _ y.2).2⟩
  have hdeg : ∀ (y w : Canon.Stellar.Label (Fin T₁.numVertices)) (hy : y ∈ verts A)
      (hw : w ∈ verts A), {y, w} ∈ A →
        d₀ (low (e y)) (low (e w)) = m ⟨w, hw⟩ * d₁ (low y) (low w) * (m ⟨y, hy⟩)⁻¹ := by
    intro y w hy hw hyw
    have hne : ({y, w} : Finset _).Nonempty := Finset.insert_nonempty _ _
    have hsub₁ : ∀ v ∈ ({y, w} : Finset _), carrier v ⊆ ({y, w} : Finset _).biUnion carrier :=
      fun v hv => Finset.subset_biUnion_of_mem carrier hv
    have hsub₀ : ∀ v ∈ ({y, w} : Finset _),
        carrier (e v) ⊆ (({y, w} : Finset _).image e).biUnion carrier :=
      fun v hv => Finset.subset_biUnion_of_mem carrier (Finset.mem_image_of_mem e hv)
    have hy' : y ∈ ({y, w} : Finset (Canon.Stellar.Label (Fin T₁.numVertices))) := by simp
    have hw' : w ∈ ({y, w} : Finset (Canon.Stellar.Label (Fin T₁.numVertices))) := by simp
    refine hm ⟨y, hy⟩ ⟨w, hw⟩ ⟨_, hface₁ _ hyw hne, _, hface₀ _ hyw hne,
      ⟨hsub₁ y hy' (low_mem y), hsub₁ w hw' (low_mem w)⟩,
      ⟨hsub₀ y hy' (low_mem _), hsub₀ w hw' (low_mem _)⟩,
      ⟨AbstractSimplicialComplex.closedFace_mono (hsub₁ y hy') (hp y hy).1,
        AbstractSimplicialComplex.closedFace_mono (hsub₁ w hw') (hp w hw).1⟩, ?_⟩
    rintro r ⟨a, b, ha, hb, hab, hr⟩
    let q : Canon.Stellar.Label (Fin T₁.numVertices) → ℝ := fun v =>
      (if v = y then a else 0) + if v = w then b else 0
    have hq : ∀ {Y : Type} [AddCommMonoid Y] [Module ℝ Y]
        (f : Canon.Stellar.Label (Fin T₁.numVertices) → Y),
        ∑ v ∈ {y, w}, q v • f v = a • f y + b • f w := fun f => by
      simp only [q, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq',
        hy', hw', if_true]
    have hlr := hlin _ hyw q
      (fun v _ => add_nonneg (by split_ifs <;> simp [ha]) (by split_ifs <;> simp [hb]))
      (by simpa [hab] using hq fun _ => (1 : ℝ))
    rw [hq, hq] at hlr
    rw [hcM, ← hr]
    show h.toFun (a • p y + b • p w) ∈ _
    rw [hlr]
    exact AbstractSimplicialComplex.convex_closedFace _
      (AbstractSimplicialComplex.closedFace_mono (hsub₀ y hy') (hp y hy).2)
      (AbstractSimplicialComplex.closedFace_mono (hsub₀ w hw') (hp w hw).2) ha hb hab
  have hvA : ∀ {y}, y ∈ (generated A).vertices → y ∈ verts A := fun hy =>
    vertices_generated_subset hy
  have hA' : HasOrientedProperty low (-topChain oT₁) (R.HasClosedValue enc₁ d₁ z) A := by
    refine ⟨Q, cQ, hKA, hQ, hcQ, by rw [hneg, push_neg, hpush₁], fun l => ?_⟩
    obtain ⟨l₀, hl₀⟩ : ∃ l₀ : Canon.Stellar.Label (Fin T₀.numVertices) → G,
        ∀ y (hy : y ∈ verts A), l₀ (e y) = l y * (m ⟨y, hy⟩)⁻¹ :=
      ⟨fun v => if hv : ∃ y : verts A, e y.1 = v then l hv.choose.1 * (m hv.choose)⁻¹ else 1,
        fun y hy => by
          have hv : ∃ y' : verts A, e y'.1 = e y := ⟨⟨y, hy⟩, rfl⟩
          have heq : hv.choose = ⟨y, hy⟩ :=
            Subtype.ext (he hv.choose.2 hy hv.choose_spec)
          refine (dif_pos hv).trans ?_
          rw [heq]⟩
    let f : ℕ → ℕ := Function.extend enc₁ (enc₀ ∘ e) id
    have hf : ∀ y, f (enc₁ y) = enc₀ (e y) := henc₁.extend_apply _ _
    have hcomp : f ∘ enc₁ = enc₀ ∘ e := funext hf
    have hinj : Set.InjOn f ((generated A).map enc₁).vertices := by
      rw [vertices_map]
      rintro _ ⟨y, hy, rfl⟩ _ ⟨w, hw, rfl⟩ hyw
      rw [hf, hf] at hyw
      rw [hev hy hw (henc₀ hyw)]
    rw [← R.degreeSum_map hD (hKA.map_of_injOn henc₁.injOn) (hQ.map_of_injOn henc₁.injOn) hinj
      (H' := pullDegree enc₀ (gaugeDeg l₀ fun u v => d₀ (low u) (low v)))]
    · have hval := hval₀ l₀
      rw [map_map, ← hcomp, ← map_map,
        show (enc₀ ∘ ·) '' ((fun r => e ∘ r) '' Q) = (f ∘ ·) '' ((enc₁ ∘ ·) '' Q) by
          simp only [Set.image_image, ← Function.comp_assoc, hcomp]] at hval
      exact hval
    all_goals
      intro a b hab
      obtain ⟨t, ht, htab⟩ := mem_faces_map.1 hab
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (show a ∈ t.image enc₁ by rw [htab]; simp)
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (show b ∈ t.image enc₁ by rw [htab]; simp)
    · have hyV := hvA (subset_vertices_of_mem ht hy)
      have hwV := hvA (subset_vertices_of_mem ht hw)
      have hyw : {y, w} ∈ A := hA.mono ((mem_generated hA).1 ht).2
        (Finset.insert_subset hy (Finset.singleton_subset_iff.2 hw))
      simp only [hf, pullDegree_apply henc₀, pullDegree_apply henc₁, gaugeDeg, hl₀ y hyV,
        hl₀ w hwV, hdeg y w hyV hwV hyw]
      group
    · simp only [pullDegree_apply henc₁, gaugeDeg, d₁, edgeDegree_swap φ T₁ g path₁ (low y),
        mul_inv_rev, inv_inv, mul_assoc]
  -- carried to the second triangulation
  obtain ⟨Q₁, c₁, hKL, hQ₁, hc₁, hz₁, hval₁⟩ := hiff₁.2 hA'
  rw [generated_labelledFaces] at hKL hQ₁ hc₁ hval₁
  obtain ⟨P₁, hP₁, rfl⟩ := hQ₁.exists_image_eq baseLabel_injective.injOn
  obtain ⟨cP, hcP₁, -⟩ := exists_isOrientationChain hK₁ hP₁
  obtain rfl := hc₁.unique (hcP₁.map baseLabel_injective.injOn hP₁)
  rw [hlow] at hz₁
  subst hz₁
  obtain rfl := hcP₁.eq_orientation (isOrientationChain_neg_topChain oT₁) hP₁
    (oT₁.negSigns.isOrientation_positiveOrderings hK₁)
  have henc : enc₁ ∘ baseLabel = Fin.val := funext hb₁
  have hval := hval₁ 1
  rw [map_map, henc, show (enc₁ ∘ ·) ''
    ((fun v => baseLabel ∘ v) '' (T₁.signedOrderings fun s => -oT₁.sign s)) =
      (Fin.val ∘ ·) '' (T₁.signedOrderings fun s => -oT₁.sign s) by
    simp only [Set.image_image, ← Function.comp_assoc, henc],
    R.degreeSum_map_val j₀] at hval
  refine Eq.trans (R.degreeSum_congr _ fun a b _ _ => ?_) hval
  rw [← hb₁ a, ← hb₁ b, pullDegree_apply henc₁]
  simp [gaugeDeg, low_baseLabel, d₁]

end HQFT.StateSum

end
