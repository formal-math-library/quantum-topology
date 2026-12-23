import Canon.Bordism.Higher.Structured
import Canon.Lemmas.Bordism.Higher.TangentField
import Canon.Lemmas.Bordism.Higher.TangentPreimage
import Canon.Lemmas.Bordism.Higher.Zoom
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Metrizable.Basic

/-!
# Structures on the family that zooms in on a slice

The vertical tangent spaces of the family that zooms in on a slice are identified with those of the
family itself by a shear, which needs a field of vertical tangent vectors with entry `1` in the last
direction.  The fields with this property exist by a partition of unity.

## Main definitions and results

* `HigherBord.PBordSimplex.exists_vertical`: the field of vertical tangent vectors.
* `HigherBord.StrSimplex.zoom`: the structured family that zooms in on a slice.
* `HigherBord.StrSimplex.mem_graphInf_zoom`: its graph.
-/

open scoped ContDiff
open Bundle Topology

noncomputable section

namespace HigherBord

variable {r n d l : ℕ} {k : Fin d → ℕ} {i : Fin d}

/-- The vertical tangent vector of a family of bordisms. -/
theorem mem_verticalSpace_iff {M : Set (Total r d l)} {x : Total r d l}
    {v : (Fin r → ℝ) × (Fin d → ℝ)} :
    v ∈ verticalSpace M x ↔ (v.1, v.2, 0) ∈ tangentSpace (Total.toAmbient '' M) x.toAmbient :=
  Iff.rfl

/-- The last interval of a family with a single interval in the direction `i`. -/
theorem PBordSimplex.mem_interval (σ : PBordSimplex r n d k l) (hk : k i = 0) {x : Total r d l}
    (hx : x ∈ σ.M) : (σ.I i).a 0 x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (σ.I i).b 0 x.2.2 := by
  have hb := σ.subset_box x hx i
  rw [show Fin.last (k i) = 0 from Fin.ext (by simp [hk])] at hb
  exact ⟨hb.1.le, hb.2.le⟩

/-- A family of bordisms with a single interval in the last direction `i` has a continuous field of
vertical tangent vectors with entry `1` in that direction. -/
theorem PBordSimplex.exists_vertical (σ : PBordSimplex r n d k l) (hk : k i = 0) :
    ∃ ξ : C(σ.M, (Fin r → ℝ) × (Fin d → ℝ)), ∀ x : σ.M,
      ξ x ∈ verticalSpace σ.M x ∧ (ξ x).2 i = 1 := by
  have hemb : IsEmbedding fun x : σ.M => x.1.toAmbient :=
    (IsEmbedding.id.prodMap (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)).comp
      IsEmbedding.subtypeVal
  have := hemb.metrizableSpace
  let _ := TopologicalSpace.metrizableSpaceMetric σ.M
  refine exists_continuous_forall_mem_convex_of_local
    (t := fun x : σ.M => {v | v ∈ verticalSpace σ.M x ∧ v.2 i = 1}) (fun x => ?_) fun x => ?_
  · refine (verticalSpace σ.M x).convex.inter ?_
    exact (convex_singleton (1 : ℝ)).linear_preimage
      ((LinearMap.proj i).comp (LinearMap.snd ℝ (Fin r → ℝ) (Fin d → ℝ)))
  · have h := σ.mem_interval hk x.2
    have hP := σ.cut_submersive i 0 x.1 x.2 h.1 h.2
    let P : Ambient r d l →L[ℝ] ({j : Fin d // i ≤ j} → ℝ) × (Fin (l + 1) → ℝ) :=
      LinearMap.toContinuousLinearMap (cutProj r d l i)
    let w : ({j : Fin d // i ≤ j} → ℝ) × (Fin (l + 1) → ℝ) := (Pi.single ⟨i, le_rfl⟩ 1, 0)
    have hT : ∀ y ∈ Total.toAmbient '' σ.M, ∀ e, IsTangent (Total.toAmbient '' σ.M) y e →
        P e ∈ Submodule.prod (⊤ : Submodule ℝ ({j : Fin d // i ≤ j} → ℝ)) (simplexDirection l) := by
      rintro _ ⟨y, hy, rfl⟩ e he
      obtain ⟨-, m, G, -, hG, hGT, -⟩ := σ.submersion y hy
      exact ⟨trivial, hGT e (he m G hG)⟩
    obtain ⟨L, U, hU, hxU, hL, hLU⟩ := IsSubmersiveOnAt.exists_tangent_lift (P := P) (S := ℝ)
      (W := fun _ => ContinuousLinearMap.toSpanSingleton ℝ w) hP hT
      (Filter.Eventually.of_forall fun _ => contDiffAt_const)
      fun _ v => Submodule.smul_mem _ _ ⟨trivial, Submodule.zero_mem _⟩
    have hc : ContinuousOn (fun y : σ.M => L y.1.toAmbient 1)
        ((fun y : σ.M => y.1.toAmbient) ⁻¹' U) :=
      ((hL.continuousOn.clm_apply continuousOn_const).comp hemb.continuous.continuousOn
        fun _ hy => hy)
    refine ⟨(fun y : σ.M => y.1.toAmbient) ⁻¹' U, (hU.preimage hemb.continuous).mem_nhds hxU,
      fun y => ((L y.1.toAmbient 1).1, (L y.1.toAmbient 1).2.1),
      hc.fst.prodMk hc.snd.fst, fun y hy => ?_⟩
    obtain ⟨h1, h2⟩ := hLU _ hy ⟨y, y.2, rfl⟩ 1
    have h3 : P (L y.1.toAmbient 1) = w := h2.trans (one_smul ℝ w)
    have h4 : (L y.1.toAmbient 1).2.2 = 0 := congrArg Prod.snd h3
    obtain ⟨-, m, G, -, hG, -⟩ := σ.submersion y y.2
    refine ⟨?_, (congrFun (congrArg Prod.fst h3) ⟨i, le_rfl⟩).trans (Pi.single_eq_same ..)⟩
    rw [mem_verticalSpace_iff, tangentSpace_eq_ker hG ⟨y, y.2, rfl⟩, ← h4]
    exact h1 m G hG

section Zoom

variable {t : (Fin (l + 1) → ℝ) → ℝ} {c : ℝ} (σ : PBordSimplex r n d k l) (hi : ∀ j, j ≤ i)
  (hk : k i = 0) (ht : ContDiff ℝ ∞ t) (ht01 : ∀ s, t s ∈ Set.Icc (0 : ℝ) 1)
  (hc : ∀ s, c ∈ Set.Ioo ((σ.I i).a 0 s) ((σ.I i).b (Fin.last _) s))

/-- The vertical tangent vectors of the family that zooms in on a slice. -/
theorem PBordSimplex.mem_verticalSpace_zoom {x : Total r d l}
    (hx : x ∈ (σ.zoom hi hk ht ht01 hc).M) {v : (Fin r → ℝ) × (Fin d → ℝ)} :
    v ∈ verticalSpace (σ.zoom hi hk ht ht01 hc).M x ↔
      v - (t x.2.2.1 * v.2 i) • ((0, Pi.single i 1) : (Fin r → ℝ) × (Fin d → ℝ)) ∈
        verticalSpace σ.M (x.zoom t c i) := by
  obtain ⟨ξ, hξ⟩ := σ.exists_vertical hk
  obtain ⟨hξ0, hξ1⟩ := hξ ⟨_, hx.1⟩
  obtain ⟨-, m, F, -, hF, -⟩ := σ.submersion _ hx.1
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box r σ.I
  rw [Total.toAmbient_zoom] at hF
  have hmem : Ambient.zoom t c i x.toAmbient ∈ Total.toAmbient '' σ.M :=
    ⟨_, hx.1, Total.toAmbient_zoom ..⟩
  have htr : LinearMap.range (fderiv ℝ (Ambient.zoom t c i) x.toAmbient :
      Ambient r d l →ₗ[ℝ] Ambient r d l) ⊔
        tangentSpace (Total.toAmbient '' σ.M) (Ambient.zoom t c i x.toAmbient) = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    rw [mem_verticalSpace_iff, Total.toAmbient_zoom] at hξ0
    obtain ⟨e, v, hv, rfl⟩ := Ambient.exists_eq_fderiv_zoom_add ht c hξ0 hξ1 rfl x.toAmbient y
    exact Submodule.add_mem_sup ⟨e, rfl⟩ hv
  rw [mem_verticalSpace_iff, mem_verticalSpace_iff, PBordSimplex.zoom, Total.image_inter_box _ _ hW,
    tangentSpace_inter_of_isOpen hWo ((hW x).2 hx.2), ← Ambient.zoom_preimage_image,
    tangentSpace_preimage_of_transverse (Ambient.contDiff_zoom c i ht) hmem hF htr,
    Submodule.mem_comap, Total.toAmbient_zoom]
  have key : fderiv ℝ (Ambient.zoom t c i) x.toAmbient (v.1, v.2, 0) =
      ((v - (t x.2.2.1 * v.2 i) • ((0, Pi.single i 1) : (Fin r → ℝ) × (Fin d → ℝ))).1,
        (v - (t x.2.2.1 * v.2 i) • ((0, Pi.single i 1) : (Fin r → ℝ) × (Fin d → ℝ))).2, 0) := by
    rw [Ambient.fderiv_zoom c i ht, map_zero, zero_mul, zero_sub]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [Ambient.boxVector]
    · simp [Ambient.boxVector, Total.toAmbient, sub_eq_add_neg]
    · simp [Ambient.boxVector]
  exact iff_of_eq (congrArg (· ∈ tangentSpace (Total.toAmbient '' σ.M) _) key)

variable {ξ : σ.M → (Fin r → ℝ) × (Fin d → ℝ)}
  (hξ : ∀ x : σ.M, ξ x ∈ verticalSpace σ.M x ∧ (ξ x).2 i = 1)

include hξ in
/-- The shear does not change the entry in the direction `i`. -/
private theorem snd_add_smul_sub (x : σ.M) (v : (Fin r → ℝ) × (Fin d → ℝ)) (a : ℝ) :
    (v + a • (ξ x - (0, Pi.single i 1))).2 i = v.2 i := by
  simp [(hξ x).2]

/-- A shear along the direction `i` identifies the vertical tangent spaces of the family that zooms
in on a slice with those of the family. -/
def PBordSimplex.zoomEquiv (x : (σ.zoom hi hk ht ht01 hc).M) :
    verticalSpace (σ.zoom hi hk ht ht01 hc).M x ≃ₗ[ℝ] verticalSpace σ.M (x.1.zoom t c i) where
  toFun v := ⟨v.1 + (t x.1.2.2.1 * v.1.2 i) • (ξ ⟨_, x.2.1⟩ - (0, Pi.single i 1)), by
    have h := Submodule.add_mem _ ((σ.mem_verticalSpace_zoom hi hk ht ht01 hc x.2).1 v.2)
      (Submodule.smul_mem _ (t x.1.2.2.1 * v.1.2 i) (hξ ⟨_, x.2.1⟩).1)
    convert h using 1
    module⟩
  map_add' v w := Subtype.ext (by
    simp only [Submodule.coe_add, Prod.snd_add, Pi.add_apply]
    module)
  map_smul' a v := Subtype.ext (by
    simp only [Submodule.coe_smul, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    module)
  invFun v := ⟨v.1 + (-(t x.1.2.2.1 * v.1.2 i)) • (ξ ⟨_, x.2.1⟩ - (0, Pi.single i 1)), by
    rw [σ.mem_verticalSpace_zoom hi hk ht ht01 hc x.2, snd_add_smul_sub σ hξ]
    have h := Submodule.sub_mem _ v.2
      (Submodule.smul_mem _ (t x.1.2.2.1 * v.1.2 i) (hξ ⟨_, x.2.1⟩).1)
    convert h using 1
    module⟩
  left_inv v := Subtype.ext (by
    simp only [snd_add_smul_sub σ hξ]
    module)
  right_inv v := Subtype.ext (by
    simp only [snd_add_smul_sub σ hξ]
    module)

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- **Zooming in** on the slice of a family of structured bordisms, for a continuous field `ξ` of
vertical tangent vectors with entry `1` in the last direction `i`: a vector at a point of the new
family goes to its image under the shear that takes the direction `i` by the proportion `t s` to the
field, and then to the bundle. -/
def StrSimplex.zoom (σ : StrSimplex F E r n d k l) (hi : ∀ j, j ≤ i) (hk : k i = 0)
    (ht : ContDiff ℝ ∞ t) (ht01 : ∀ s, t s ∈ Set.Icc (0 : ℝ) 1)
    (hc : ∀ s, c ∈ Set.Ioo ((σ.I i).a 0 s) ((σ.I i).b (Fin.last _) s))
    {ξ : σ.M → (Fin r → ℝ) × (Fin d → ℝ)} (hξc : Continuous ξ)
    (hξ : ∀ x : σ.M, ξ x ∈ verticalSpace σ.M x ∧ (ξ x).2 i = 1) : StrSimplex F E r n d k l :=
  StrSimplex.ofContinuous (σ.toPBordSimplex.zoom hi hk ht ht01 hc)
    (fun x => σ.base ⟨x.1.zoom t c i, x.2.1⟩)
    (σ.continuous_base.comp
      (((Total.continuous_zoom c i ht.continuous).comp continuous_subtype_val).subtype_mk _))
    (fun x => (σ.toPBordSimplex.zoomEquiv hi hk ht ht01 hc hξ x).trans (σ.triv ⟨_, x.2.1⟩)) (by
      let φ : verticalBundle (σ.toPBordSimplex.zoom hi hk ht ht01 hc).M → verticalBundle σ.M :=
        fun p => ⟨(p.1.1.zoom t c i, _), p.2.1.1,
          (σ.toPBordSimplex.zoomEquiv hi hk ht ht01 hc hξ ⟨p.1.1, p.2.1⟩ ⟨p.1.2, p.2.2⟩).2⟩
      have h1 : Continuous fun p : verticalBundle (σ.toPBordSimplex.zoom hi hk ht ht01 hc).M =>
          p.1.1.zoom t c i :=
        (Total.continuous_zoom c i ht.continuous).comp (continuous_fst.comp continuous_subtype_val)
      have h2 : Continuous fun p : verticalBundle (σ.toPBordSimplex.zoom hi hk ht ht01 hc).M =>
          ξ ⟨p.1.1.zoom t c i, p.2.1.1⟩ := hξc.comp (h1.subtype_mk _)
      have h3 : Continuous fun p : verticalBundle (σ.toPBordSimplex.zoom hi hk ht ht01 hc).M =>
          t p.1.1.2.2.1 * p.1.2.2 i := by
        have := ht.continuous
        fun_prop
      have hφ : Continuous φ := Continuous.subtype_mk (h1.prodMk
        ((continuous_snd.comp continuous_subtype_val).add
          (h3.smul (h2.sub continuous_const)))) _
      exact σ.continuous_triv.comp hφ)

/-- The graph of the family that zooms in on a slice. -/
theorem StrSimplex.mem_graphInf_zoom (σ : StrSimplex F E r n d k l) (hi : ∀ j, j ≤ i) (hk : k i = 0)
    (ht : ContDiff ℝ ∞ t) (ht01 : ∀ s, t s ∈ Set.Icc (0 : ℝ) 1)
    (hc : ∀ s, c ∈ Set.Ioo ((σ.I i).a 0 s) ((σ.I i).b (Fin.last _) s))
    {ξ : σ.M → (Fin r → ℝ) × (Fin d → ℝ)} (hξc : Continuous ξ)
    (hξ : ∀ x : σ.M, ξ x ∈ verticalSpace σ.M x ∧ (ξ x).2 i = 1) {z : GraphInf F E d l} :
    z ∈ (σ.zoom hi hk ht ht01 hc hξc hξ).graphInf ↔
      ∃ (x : Total r d l) (v : (Fin r → ℝ) × (Fin d → ℝ)) (hx : x.zoom t c i ∈ σ.M)
        (hv : v + (t x.2.2.1 * v.2 i) • (ξ ⟨_, hx⟩ - (0, Pi.single i 1)) ∈
          verticalSpace σ.M (x.zoom t c i)), x.2 ∈ boxFamily σ.I ∧
        z = ((x.toInf, (extendZero r v.1, v.2)), σ.total ⟨(x.zoom t c i, _), hx, hv⟩) := by
  constructor
  · rintro ⟨⟨⟨x, v⟩, hx, hv⟩, rfl⟩
    exact ⟨x, v, hx.1, (σ.toPBordSimplex.zoomEquiv hi hk ht ht01 hc hξ ⟨x, hx⟩ ⟨v, hv⟩).2, hx.2,
      rfl⟩
  · rintro ⟨x, v, hx, hv, hbox, rfl⟩
    let w := (σ.toPBordSimplex.zoomEquiv hi hk ht ht01 hc hξ ⟨x, hx, hbox⟩).symm ⟨_, hv⟩
    have hw : w.1 = v := by
      change _ + (-(t x.2.2.1 * (_ : (Fin r → ℝ) × (Fin d → ℝ)).2 i)) • _ = _
      simp only [snd_add_smul_sub σ.toPBordSimplex hξ]
      module
    exact ⟨⟨(x, v), ⟨hx, hbox⟩, hw ▸ w.2⟩, rfl⟩

end Zoom

end HigherBord
