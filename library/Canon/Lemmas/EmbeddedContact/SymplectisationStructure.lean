/-
The almost complex structures on the product of the line and a contact three-manifold.
-/
import Canon.Geometry.Manifold.VectorBundle.TangentStructure
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Official
import Canon.Manifold.Orientation.Prod

/-!
# The compatible almost complex structures on `ℝ × M`

Embedded contact homology uses the almost complex structures on `ℝ × M` that are invariant under
translation, take `∂/∂s` to the Reeb vector of the contact form `α` and preserve the planes `ker α`,
where they are positive for `dα`.  These are the same as the fields of endomorphisms of the tangent
spaces of `M` that satisfy `EmbeddedContact.IsCompatibleStructure`.

## Main results

* `EmbeddedContact.contMDiff_iff_contDiffOn_chartStructure`: smooth fields of endomorphisms on
  `ℝ × M` that are invariant under translation.
* `EmbeddedContact.exists_equiv_almostComplexStructure`: the bijection.
-/

universe u

open Bundle Set Manifold3 FarFloer.Taubes
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A field of endomorphisms on `ℝ × M` that is invariant under translation, read in the frame of a
chart. -/
theorem trivializationAt_hom_apply (X : M → ℝ × Space →L[ℝ] ℝ × Space) (x₀ : M) {p : ℝ × M}
    (hp : p.2 ∈ (extChartAt (𝓡 3) x₀).source) :
    (trivializationAt (ℝ × Space →L[ℝ] ℝ × Space)
      (fun p : ℝ × M => TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p →L[ℝ]
        TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) (0, x₀) ⟨p, X p.2⟩).2 =
      chartStructure X x₀ (extChartAt (𝓡 3) x₀ p.2) := by
  have hp' : p ∈ (chartAt (ModelProd ℝ Space) ((0 : ℝ), x₀)).source := by
    rw [prodChartedSpace_chartAt]
    exact ⟨by rw [chartAt_self_eq]; trivial, by rwa [extChartAt_source] at hp⟩
  refine (inTangentCoordinates_eq (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (I' := 𝓘(ℝ, ℝ).prod (𝓡 3))
    (N := ℝ × M) (fun q : ℝ × M => q) (fun q => q) (fun q => X q.2) (x₀ := (0, x₀)) (x := p)
    hp' hp').trans ?_
  have h (x₁ x₂ : M) (h₁ : p.2 ∈ (extChartAt (𝓡 3) x₁).source)
      (h₂ : p.2 ∈ (extChartAt (𝓡 3) x₂).source) (s₁ s₂ : ℝ) :
      tangentCoordChange (𝓘(ℝ, ℝ).prod (𝓡 3)) (s₁, x₁) (s₂, x₂) p = lineChange x₁ x₂ p.2 := by
    have h₀ : p.1 ∈ (extChartAt 𝓘(ℝ, ℝ) s₁).source ∩ (extChartAt 𝓘(ℝ, ℝ) s₂).source := by
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_source, inter_univ, mem_univ]
    have h₃ : tangentCoordChange 𝓘(ℝ, ℝ) s₁ s₂ p.1 = ContinuousLinearMap.id ℝ ℝ :=
      tangentBundleCore_coordChange_model_space s₁ s₂ p.1
    refine (tangentCoordChange_prod (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) (p := (s₁, x₁)) (q := (s₂, x₂))
      (z := p) h₀ ⟨h₁, h₂⟩).trans ?_
    exact congrArg (fun f : ℝ →L[ℝ] ℝ => f.prodMap (tangentCoordChange (𝓡 3) x₁ x₂ p.2)) h₃
  rw [chartStructure, (extChartAt (𝓡 3) x₀).left_inv hp]
  exact congrArg₂ (fun f g : ℝ × Space →L[ℝ] ℝ × Space => f.comp ((X p.2).comp g))
    (h p.2 x₀ (mem_extChartAt_source _) hp p.1 0) (h x₀ p.2 hp (mem_extChartAt_source _) 0 p.1)

/-- A field of endomorphisms on `ℝ × M` that is invariant under translation is smooth exactly when
it is smooth in the charts of `M`. -/
theorem contMDiff_iff_contDiffOn_chartStructure (X : M → ℝ × Space →L[ℝ] ℝ × Space) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3))
      ((𝓘(ℝ, ℝ).prod (𝓡 3)).prod 𝓘(ℝ, ℝ × Space →L[ℝ] ℝ × Space)) ∞
      (fun p : ℝ × M => TotalSpace.mk' (ℝ × Space →L[ℝ] ℝ × Space)
        (E := fun p : ℝ × M => TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p →L[ℝ]
          TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) p (X p.2)) ↔
      ∀ x₀ : M, ContDiffOn ℝ ∞ (chartStructure X x₀) (extChartAt (𝓡 3) x₀).target := by
  have hb (x₀ : M) : (trivializationAt (ℝ × Space →L[ℝ] ℝ × Space)
      (fun p : ℝ × M => TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p →L[ℝ]
        TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) (0, x₀)).baseSet =
      {p | p.2 ∈ (extChartAt (𝓡 3) x₀).source} := by
    ext p
    rw [hom_trivializationAt_baseSet, inter_self, TangentBundle.trivializationAt_baseSet,
      prodChartedSpace_chartAt, chartAt_self_eq, extChartAt_source]
    simp
  have h (x₀ : M) := Trivialization.contMDiffOn_section_baseSet_iff
    (E := fun p : ℝ × M => TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p →L[ℝ]
      TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p)
    (IB := 𝓘(ℝ, ℝ).prod (𝓡 3)) (n := ∞) (s := fun p => X p.2)
    (trivializationAt (ℝ × Space →L[ℝ] ℝ × Space)
      (fun p : ℝ × M => TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p →L[ℝ]
        TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) (0, x₀))
  simp only [hb] at h
  constructor
  · intro hX x₀
    have h1 := ((h x₀).1 hX.contMDiffOn).comp ((contMDiffOn_const (c := (0 : ℝ))).prodMk
      (contMDiffOn_extChartAt_symm (n := ∞) x₀)) fun z hz => (extChartAt (𝓡 3) x₀).map_target hz
    refine (contMDiffOn_iff_contDiffOn.1 h1).congr fun z hz => ?_
    refine ((trivializationAt_hom_apply X x₀ (p := (0, (extChartAt (𝓡 3) x₀).symm z))
      ((extChartAt (𝓡 3) x₀).map_target hz)).trans ?_).symm
    exact congrArg (chartStructure X x₀) ((extChartAt (𝓡 3) x₀).right_inv hz)
  · intro hX p
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × Space →L[ℝ] ℝ × Space) ∞
        (fun q : ℝ × M => chartStructure X p.2 (extChartAt (𝓡 3) p.2 q.2))
        {q | q.2 ∈ (extChartAt (𝓡 3) p.2).source} :=
      (hX p.2).contMDiffOn.comp ((contMDiffOn_extChartAt (n := ∞)).comp contMDiffOn_snd
        fun q hq => by rwa [← extChartAt_source (𝓡 3)]) fun q hq =>
          (extChartAt (𝓡 3) p.2).map_source hq
    exact ((h p.2).2 (h1.congr fun q hq => trivializationAt_hom_apply X p.2 hq)).contMDiffAt
      (((isOpen_extChartAt_source p.2).preimage continuous_snd).mem_nhds
        (mem_extChartAt_source p.2))

variable {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {o : Manifold.Orientation (𝓡 3) M}

/-- A complex structure on `ℝ × E` that takes `(1, 0)` to `(0, R)` and the kernel of a form `l` with
`l R = 1` to `0 × E`. -/
theorem apply_eq_of_apply_apply (Y : ℝ × Space →L[ℝ] ℝ × Space) (hY : ∀ w, Y (Y w) = -w) {R : Space}
    (hR : Y (1, 0) = (0, R)) (l : Space →L[ℝ] ℝ) (hl : l R = 1)
    (h : ∀ v, l v = 0 → (Y (0, v)).1 = 0) (a : ℝ) (v : Space) :
    Y (a, v) = (-l v, a • R + (Y (0, v)).2) := by
  have h1 : Y (0, R) = (-1, 0) := by rw [← hR, hY]; simp
  have h2 : (Y (0, v)).1 = -l v := by
    have h3 := h (v - l v • R) (by simp [hl])
    have h4 : ((0 : ℝ), v - l v • R) = (0, v) - l v • ((0 : ℝ), R) := by simp
    rw [h4, map_sub, map_smul, h1] at h3
    simp at h3
    linarith
  have h3 : ((a, v) : ℝ × Space) = a • ((1 : ℝ), (0 : Space)) + (0, v) := by simp
  rw [h3, map_add, map_smul, hR]
  refine Prod.ext ?_ ?_
  · simp [h2]
  · simp

/-- The structure on `ℝ × M` of the field `J`. -/
theorem complexStructure_apply (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x)
    (x : M) (a : ℝ) (v : Space) : complexStructure α J x (a, v) =
      (-α x fun _ => v, a • reebVector α x + (show Space →L[ℝ] Space from J x) v) :=
  Prod.ext (congrArg Neg.neg (contactCovector_apply x v)) rfl

/-- An almost complex structure on `ℝ × M`, invariant under translation, that takes `∂/∂s` to the
Reeb vector and is positive on the planes `ker α` is given by a compatible field. -/
theorem isCompatibleStructure_of_isInvariantStructure (hα : IsContactForm o α)
    {Y : M → ℝ × Space →L[ℝ] ℝ × Space} (hY : IsInvariantStructure Y)
    (h₁ : ∀ x (R : Space), IsReebVector α x R → Y x (1, 0) = (0, R))
    (h₂ : ∀ x (v : Space), α x (fun _ => v) = 0 → ∃ w : Space, Y x (0, v) = (0, w) ∧
      α x (fun _ => w) = 0 ∧ (v ≠ 0 → 0 < Manifold.extDeriv (𝓡 3) α x ![v, w])) :
    IsCompatibleStructure α fun x => (ContinuousLinearMap.snd ℝ ℝ Space).comp
      ((Y x).comp (ContinuousLinearMap.inr ℝ ℝ Space)) := by
  have h0 (x : M) (R : Space) (hR : IsReebVector α x R) : Y x (0, R) = (-1, 0) := by
    rw [← h₁ x R hR, hY.apply_apply]
    simp
  refine ⟨fun x₀ => ?_, fun x R hR => congrArg Prod.snd (h0 x R hR), fun x (v : Space) => ?_,
    fun x (v : Space) hv => ?_⟩
  · exact (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ Space)).clm_comp
      ((hY.contDiffOn x₀).clm_comp (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ Space)))
  · have hR := isReebVector_reebVector hα x
    have h4 : ((0 : ℝ), v) = (0, v - contactCovector α x v • reebVector α x) +
        contactCovector α x v • ((0 : ℝ), reebVector α x) := by simp
    obtain ⟨w, hw, hw', -⟩ := h₂ x (v - contactCovector α x v • reebVector α x) (by
      rw [← contactCovector_apply, map_sub, map_smul, contactCovector_apply x (reebVector α x),
        hR.1]
      simp)
    have h5 : (Y x (0, v)).2 = w := by
      rw [h4, map_add, map_smul, hw, h0 x _ hR]
      simp
    exact (congrArg (fun u : Space => α x fun _ => u) h5).trans hw'
  · obtain ⟨w, hw, -, hp⟩ := h₂ x v hv
    have h5 : (Y x (0, v)).2 = w := congrArg Prod.snd hw
    have h6 : (Y x (0, w)).2 = -v := by
      rw [← hw, hY.apply_apply]
      rfl
    refine ⟨(congrArg (fun u : Space => (Y x (0, u)).2) h5).trans h6, fun h => ?_⟩
    have h7 := hp h
    rw [← h5] at h7
    exact h7

/-- Almost complex structures on `ℝ × M` with the same endomorphisms are equal. -/
theorem almostComplexStructure_ext
    {X Y : Manifold.AlmostComplexStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × M) ∞}
    (h : ∀ p, X.J p = Y.J p) : X = Y := by
  cases X
  cases Y
  congr
  exact funext h

/-- **Compatible almost complex structures on `ℝ × M`.** For a contact form `α` the fields `J` with
`IsCompatibleStructure α J` correspond to the almost complex structures on `ℝ × M` that are
invariant under translation, take `∂/∂s` to the Reeb vector `R` and preserve the planes `ker α`,
where `dα(v, J v)` is positive: the structure of `J` takes `(a, v)` to `(-α(v), a R + J v)`. -/
theorem exists_equiv_almostComplexStructure (hα : IsContactForm o α) :
    ∃ e : {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x //
          IsCompatibleStructure α J} ≃
        {X : Manifold.AlmostComplexStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × M) ∞ //
          (∀ (s t : ℝ) (x : M) (w : ℝ × Space), X.J (s, x) w = X.J (t, x) w) ∧
          (∀ (s : ℝ) (x : M) (R : TangentSpace (𝓡 3) x), IsReebVector α x R →
            X.J (s, x) (1, 0) = (0, R)) ∧
          ∀ (s : ℝ) (x : M) (v : TangentSpace (𝓡 3) x), α x (fun _ => v) = 0 →
            ∃ w : TangentSpace (𝓡 3) x, X.J (s, x) (0, v) = (0, w) ∧ α x (fun _ => w) = 0 ∧
              (v ≠ 0 → 0 < Manifold.extDeriv (𝓡 3) α x ![v, w])},
      ∀ J (s : ℝ) (x : M) (R : TangentSpace (𝓡 3) x) (a : ℝ) (v : TangentSpace (𝓡 3) x),
        IsReebVector α x R → (e J).1.J (s, x) (a, v) = (-α x fun _ => v, a • R + J.1 x v) := by
  have hu {x : M} {R : Space} (hR : IsReebVector α x R) : reebVector α x = R :=
    (Reeb.existsUnique_isReebVector hα x).unique (isReebVector_reebVector hα x) hR
  refine ⟨{
    toFun := fun J => ⟨{
      J := fun p => complexStructure α J.1 p.2
      J_J := fun p => (isTamedStructure_complexStructure hα J.2).apply_apply p.2
      contMDiff := (contMDiff_iff_contDiffOn_chartStructure _).2
        (isTamedStructure_complexStructure hα J.2).contDiffOn }, fun _ _ _ _ => rfl,
      fun _ x R hR => ?_, fun _ x v hv => ⟨J.1 x v, ?_, J.2.2.2.1 x v, (J.2.2.2.2 x v hv).2⟩⟩
    invFun := fun X => ⟨_, isCompatibleStructure_of_isInvariantStructure hα
      (Y := fun x => X.1.J (0, x)) ⟨(contMDiff_iff_contDiffOn_chartStructure _).1 ?_,
        fun x => X.1.J_J (0, x)⟩ (X.2.2.1 0) (X.2.2.2 0)⟩
    left_inv := fun J => ?_
    right_inv := fun X => ?_ }, fun J s x R a v hR => ?_⟩
  · refine (complexStructure_apply J.1 x 1 0).trans (Prod.ext ?_ ?_)
    · exact (congrArg Neg.neg ((contactCovector_apply x 0).symm.trans (map_zero _))).trans neg_zero
    · exact (congrArg₂ (fun a b : Space => a + b) ((one_smul ℝ _).trans (hu hR))
        (map_zero (show Space →L[ℝ] Space from J.1 x))).trans (add_zero _)
  · refine (complexStructure_apply J.1 x 0 v).trans (Prod.ext ?_ ?_)
    · exact (congrArg Neg.neg hv).trans neg_zero
    · exact (congrArg (· + _) (zero_smul ℝ _)).trans (zero_add _)
  · refine X.1.contMDiff.congr fun p => ?_
    exact congrArg (TotalSpace.mk' (ℝ × Space →L[ℝ] ℝ × Space) p)
      (ContinuousLinearMap.ext fun w => X.2.1 0 p.1 p.2 w)
  · refine Subtype.ext (funext fun x => ContinuousLinearMap.ext fun v => ?_)
    refine (congrArg Prod.snd (complexStructure_apply J.1 x 0 v)).trans ?_
    exact (congrArg (· + _) (zero_smul ℝ _)).trans (zero_add _)
  · refine Subtype.ext (almostComplexStructure_ext fun p => ContinuousLinearMap.ext fun w => ?_)
    let Y : M → ℝ × Space →L[ℝ] ℝ × Space := fun x => X.1.J (0, x)
    have hR := isReebVector_reebVector hα p.2
    have h3 := apply_eq_of_apply_apply (Y p.2) (X.1.J_J (0, p.2)) (X.2.2.1 0 p.2 _ hR)
      (contactCovector α p.2) ((contactCovector_apply _ _).trans hR.1) (fun v hv => by
        obtain ⟨u, hu, -⟩ := X.2.2.2 0 p.2 v ((contactCovector_apply _ _).symm.trans hv)
        exact congrArg Prod.fst hu) w.1 w.2
    refine (complexStructure_apply (fun x => (ContinuousLinearMap.snd ℝ ℝ Space).comp
      ((Y x).comp (ContinuousLinearMap.inr ℝ ℝ Space))) p.2 w.1 w.2).trans
        (Eq.trans ?_ (h3.symm.trans (X.2.1 0 p.1 p.2 w)))
    exact Prod.ext (congrArg Neg.neg (contactCovector_apply _ _).symm) rfl
  · exact (complexStructure_apply J.1 x a v).trans (by rw [hu hR]; rfl)

end EmbeddedContact
