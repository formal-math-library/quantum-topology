/-
Singular bundle data with an instanton added at a point.
-/
import Canon.Lemmas.ComplementaryLemmas.InstantonCategory.InverseMap
import Canon.Lemmas.ComplementaryLemmas.MarkedBundle.GlueAt
import Canon.Lemmas.ComplementaryLemmas.MarkedBundle.UnitQuaternion

/-!
# Adding an instanton

Singular bundle data are cut open at a point off the singular set and glued anew by the rotations
of the unit quaternions.

## Main result

* `ComplementaryLemmas.exists_addInstanton`: the new data are isomorphic to the given ones off the point,
  by an isomorphism that does not extend over it.
-/

open Set Topology Metric MulOpposite InstantonFloer SingularInstanton Published2.Rotation

namespace ComplementaryLemmas

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E] {K : Set X} {p : E → K}

/-- A point off the doubled subset depends continuously on its image, as a point of the doubled
space. -/
theorem continuous_ofCompl : Continuous fun x : (Kᶜ : Set X) => ofCompl p x x.2 := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨U, V, hU, -, -, rfl⟩
  exact hU.preimage continuous_subtype_val

omit [TopologicalSpace X] [TopologicalSpace E] in
/-- There is only one point over a point off the doubled subset. -/
theorem eq_ofCompl {b : NonHausdorffDouble K p} {x : X} (h : b.proj = x) (hx : x ∉ K) :
    b = ofCompl p x hx := by
  obtain ⟨y | e, hb⟩ := b
  · obtain rfl : y = x := h
    rfl
  · exact (hx (h ▸ (p e).2)).elim

/-- **An instanton added at a point off the singular set.**  Let `φ` be a chart about a point off
the singular set.  There are singular bundle data that are isomorphic to the given ones off this
point, by an isomorphism that does not extend over it. -/
theorem exists_addInstanton [T2Space X] (hK : IsClosed K) (hp : IsDoubleCover p)
    (P : SO3Bundle (NonHausdorffDouble K p)) {φ : EuclideanSpace ℝ (Fin 4) → X}
    (hφ : IsOpenEmbedding φ) (h0 : φ 0 ∉ K) {Q : Set P.E}
    (hQ : IsOpen (P.proj '' Q)) (hQs : ∀ x ∈ Q, ∀ k : SO3, op k • x ∈ Q ↔ k ∈ lineStabilizer)
    (hQt : ∀ x ∈ Q, ∃ U ∈ 𝓝 (P.proj x), ∃ τ : U × SO3 → P.E, IsOpenEmbedding τ ∧
      (∀ w g, P.proj (τ (w, g)) = w) ∧ (∀ w g k, τ (w, g * k) = op k • τ (w, g)) ∧
      (∀ y, P.proj y ∈ U → y ∈ range τ) ∧ ∀ w g, τ (w, g) ∈ Q ↔ g ∈ lineStabilizer) :
    ∃ (P' : SO3Bundle (NonHausdorffDouble K p)) (Q' : Set P'.E) (Φ : P.E → P'.E),
      IsOpen (P'.proj '' Q') ∧ (∀ x ∈ Q', ∀ k : SO3, op k • x ∈ Q' ↔ k ∈ lineStabilizer) ∧
      (∀ x ∈ Q', ∃ U ∈ 𝓝 (P'.proj x), ∃ τ : U × SO3 → P'.E, IsOpenEmbedding τ ∧
        (∀ w g, P'.proj (τ (w, g)) = w) ∧ (∀ w g k, τ (w, g * k) = op k • τ (w, g)) ∧
        (∀ y, P'.proj y ∈ U → y ∈ range τ) ∧ ∀ w g, τ (w, g) ∈ Q' ↔ g ∈ lineStabilizer) ∧
      (∀ (D : Type) [TopologicalSpace D] (x : X), HasStandardForm D P Q x →
        HasStandardForm D P' Q' x) ∧
      IsBundleDataMap P Q P' Q' {φ 0}ᶜ id Φ ∧
      ∀ Ψ : P.E → P'.E, Continuous Ψ → ∃ q, (P.proj q).proj ≠ φ 0 ∧ Ψ q ≠ Φ q := by
  have : IsTopologicalGroup SO3 := Matrix.isTopologicalGroup_specialOrthogonalGroup 3
  have hproj : Continuous (NonHausdorffDouble.proj : NonHausdorffDouble K p → X) :=
    NonHausdorffDouble.continuous_proj hp.isCoveringMap.continuous
      (DoubledSpace.surjective_of_isDoubleCover hp)
  have hL : IsClosed {b : NonHausdorffDouble K p | b.proj = φ 0} :=
    isClosed_singleton.preimage hproj
  obtain ⟨e, he, -⟩ := P.exists_trivialization (ofCompl p (φ 0) h0)
  -- a smaller chart over which the bundle is trivial
  have hS : IsOpen (Subtype.val '' ((fun x : (Kᶜ : Set X) => ofCompl p x x.2) ⁻¹' e.baseSet)) :=
    hK.isOpen_compl.isOpenMap_subtype_val _ (e.open_baseSet.preimage continuous_ofCompl)
  obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.1 (hS.preimage hφ.continuous) 0
    ⟨⟨φ 0, h0⟩, he, rfl⟩
  let B := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 4)) r
  have hB : ∀ y, B y ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) r := fun y => by
    rw [← OpenPartialHomeomorph.univBall_target _ hr]
    exact B.map_source (by rw [OpenPartialHomeomorph.univBall_source]; exact mem_univ y)
  let ψ : EuclideanSpace ℝ (Fin 4) → X := fun y => φ (B y)
  have hψ : IsOpenEmbedding ψ :=
    hφ.comp (B.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _))
  have hψ0 : ψ 0 = φ 0 := congrArg φ (OpenPartialHomeomorph.univBall_apply_zero _ _)
  have hψK : ∀ y, ψ y ∉ K := fun y => by
    obtain ⟨x, -, hx⟩ := hrS (hB y)
    exact (show ψ y = x from hx.symm) ▸ x.2
  let β : EuclideanSpace ℝ (Fin 4) → NonHausdorffDouble K p := fun y => ofCompl p (ψ y) (hψK y)
  have hβ : Continuous β := continuous_ofCompl.comp (hψ.continuous.subtype_mk hψK)
  have hβe : ∀ y, β y ∈ e.baseSet := fun y => by
    obtain ⟨⟨x, hxK⟩, hx, hxy⟩ := hrS (hB y)
    obtain rfl : x = φ (B y) := hxy
    exact hx
  have hβr : ∀ b : NonHausdorffDouble K p, b.proj ∈ range ψ → ∃ y, β y = b := by
    rintro b ⟨y, hy⟩
    exact ⟨y, (eq_ofCompl hy.symm (hψK y)).symm⟩
  -- the bundle glued anew
  let t : NonHausdorffDouble K p → P.E := fun b => e.toOpenPartialHomeomorph.symm (b, 1)
  let V : Set (NonHausdorffDouble K p) := {b | b.proj ∈ range ψ}
  have hVe : V ⊆ e.baseSet := fun b hb => by
    obtain ⟨y, rfl⟩ := hβr b hb
    exact hβe y
  let u : EuclideanSpace ℝ (Fin 4) → SO3 := fun y => ofUnitQuaternion (AddedInstanton.direction y)
  let c : X → EuclideanSpace ℝ (Fin 4) := (hψ.toOpenPartialHomeomorph ψ).symm
  have hc : ContinuousOn c (range ψ) := by
    rw [← image_univ]
    exact (hψ.toOpenPartialHomeomorph ψ).continuousOn_symm
  have hcψ : ∀ y, c (ψ y) = y := fun y => (hψ.toOpenPartialHomeomorph ψ).left_inv (mem_univ y)
  have hu : ContinuousOn u {0}ᶜ := AddedInstanton.continuous_ofUnitQuaternion.comp_continuousOn
    AddedInstanton.continuousOn_direction
  have ht : ContinuousOn t V := (e.toOpenPartialHomeomorph.continuousOn_symm.comp
    (continuous_id.prodMk continuous_const).continuousOn fun b hb => e.mem_target.2 hb).mono hVe
  have htp : ∀ b ∈ V, P.proj (t b) = b := fun b hb => e.proj_symm_apply' (hVe hb)
  obtain ⟨P', Φ, h1, h2, h3, h4, h5⟩ := P.exists_reglue (V := V) hL (hψ.isOpen_range.preimage hproj)
    (fun b hb => ⟨0, hψ0.trans hb.symm⟩) ht htp (v := fun b => u (c b.proj)) <| by
      refine hu.comp (hc.comp hproj.continuousOn fun b hb => hb.1) ?_
      rintro b ⟨⟨y, hy⟩, hb⟩ h
      have h : c b.proj = 0 := h
      rw [← hy, hcψ] at h
      exact hb (hy.symm.trans ((congrArg ψ h).trans hψ0))
  obtain ⟨h6, h7, h8⟩ := reduction_glueAt hL h1 h2 h3 h4 hQ hQs hQt rfl
  refine ⟨P', _, Φ.symm, h6, h7, h8, fun D _ x h => h.glueAt h0 hL h1 h2 h3 h4,
    (isBundleDataMap_glueAt h1 h2 h3 h4 rfl).2, fun Ψ hΨ => ?_⟩
  by_contra! h
  have hβψ : ∀ y, (β y).proj = ψ y := fun _ => rfl
  have hβV : ∀ y, β y ∈ V := fun y => mem_range_self y
  have htβ : Continuous fun y => t (β y) := ht.comp_continuous hβ hβV
  have hΦ : ∀ y ≠ 0, Ψ (t (β y)) = Φ.symm (t (β y)) := fun y hy => h _ fun h => hy <| by
    rw [htp _ (hβV y), hβψ, ← hψ0] at h
    exact hψ.injective h
  have h9 : ∀ q, P'.proj (Φ.symm q) = P.proj q := fun q => by rw [← h1, Φ.apply_symm_apply]
  have h10 : ∀ y, P'.proj (Ψ (t (β y))) = β y := fun y => by
    refine eq_ofCompl ?_ (hψK y)
    have h11 : Continuous fun y => (P'.proj (Ψ (t (β y)))).proj :=
      hproj.comp (P'.continuous_proj.comp (hΨ.comp htβ))
    refine congrFun (h11.ext_on (dense_compl_singleton 0) hψ.continuous fun y hy => ?_) y
    simp only [hΦ y hy, h9, htp _ (hβV y), hβψ]
  have hut : Continuous fun y => Φ.symm (op (u y) • t (β y)) :=
    (h5.comp_continuous hβ hβV).congr fun y =>
      congrArg (fun z => Φ.symm (op (u z) • t (β y))) (hcψ y)
  obtain ⟨d, hd, hd'⟩ := P'.exists_continuousOn_smul_eq (S := univ) (hΨ.comp htβ).continuousOn
    hut.continuousOn fun y _ => by
      rw [h9, P.proj_smul, htp _ (hβV y)]
      exact h10 y
  obtain ⟨y, hy, hne⟩ :=
    AddedInstanton.exists_ne_ofUnitQuaternion_direction (continuousOn_univ.1 hd)
  refine hne (P'.smul_left_injective (Ψ (t (β y))) ((hd' y (mem_univ y)).trans ?_))
  refine Φ.symm_apply_eq.2 (.symm ((h2 _ _).trans ?_))
  rw [hΦ y hy, Φ.apply_symm_apply]

end ComplementaryLemmas
