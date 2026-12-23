/-
A homeomorphism supported in the interior of a ball component lifts to the component.
-/
import Canon.Lemmas.FieldTheoryResults.BlobAction.Supported.Labels

/-!
# Lifting a supported homeomorphism

If a homeomorphism of `M` is the identity off a closed set that lies in the image of the interior
of a ball component of the first manifold of a gluing decomposition, it comes from a homeomorphism
of that manifold which fixes the boundary and the other components.

## Main results

* `FieldTheoryResults.BlobAction.isOpenEmbedding_interiorMap`: interiors of components embed openly.
* `FieldTheoryResults.BlobAction.isSupportedAt_of_subset_image`: the lift.
-/

open Set Topology BlobComplex ChainFactorization

noncomputable section

namespace FieldTheoryResults.BlobAction

variable {n : ℕ} {M M₀ P R : Manifold (n + 1)}

/-- The interior of a component of the first manifold of a decomposition, mapped to `M`. -/
def interiorMap (h : GluingSequence M₀ M) (e : P.sum R ≃ₜ M₀)
    (p : ↥(P.boundarySetᶜ : Set P)) : M :=
  h.proj (e (Sum.inl p.1))

/-- An interior point of a component is an interior point of the first manifold. -/
theorem component_notMem_boundary (e : P.sum R ≃ₜ M₀) {p : P} (hp : p ∉ P.boundarySet) :
    e (Sum.inl p) ∉ M₀.boundarySet := fun h => hp
  ((TopManifold.mem_boundary_iff_of_isOpenEmbedding
    (e.isOpenEmbedding.comp IsOpenEmbedding.inl) p).1 h)

/-- The interior of a component embeds openly in the glued manifold. -/
theorem isOpenEmbedding_interiorMap (h : GluingSequence M₀ M) (e : P.sum R ≃ₜ M₀) :
    IsOpenEmbedding (interiorMap h e) := by
  have hin : Function.Injective (interiorMap h e) := fun p q hpq =>
    Subtype.ext (Sum.inl_injective (β := R) (e.injective
      (h.eq_of_proj_eq (component_notMem_boundary e p.2) hpq)))
  refine .of_continuous_injective_isOpenMap
    (h.proj.continuous.comp (e.continuous.comp (continuous_inl.comp continuous_subtype_val))) hin
    fun V hV => ?_
  have hq : IsQuotientMap h.proj :=
    h.proj.continuous.isClosedMap.isQuotientMap h.proj.continuous h.proj_surjective
  rw [← hq.isOpen_preimage]
  have heq : h.proj ⁻¹' (interiorMap h e '' V) = (fun p : P => e (Sum.inl p)) '' (Subtype.val '' V) := by
    ext x
    constructor
    · rintro ⟨q, hq, hqx⟩
      exact ⟨q.1, ⟨q, hq, rfl⟩, h.eq_of_proj_eq (component_notMem_boundary e q.2) hqx⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨q, hq, rfl⟩
  rw [heq]
  exact (e.isOpenEmbedding.comp IsOpenEmbedding.inl).isOpenMap _
    (P.isClosed_boundarySet.isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap V hV)

/-- A point moved by a map that is the identity off `Q` stays in every set containing `Q`, if the
map is injective. -/
theorem apply_mem_of_fixed_off {X : Type*} (g : X → X) (hg : Function.Injective g) {Q A : Set X}
    (hfix : ∀ x ∉ Q, g x = x) (hQA : Q ⊆ A) {x : X} (hx : x ∈ A) : g x ∈ A :=
  Classical.byContradiction fun hxA => hxA (by rwa [hg (hfix _ fun h => hxA (hQA h))])

/-- The map of the component under a supported map of `M`: its lift on the interior, the identity
on the boundary. -/
def componentLift (h : GluingSequence M₀ M) (e : P.sum R ≃ₜ M₀) (g : M → M) (p : P) : P := by
  classical
  exact if hp : p ∈ P.boundarySet then p else
    if hq : g (interiorMap h e ⟨p, hp⟩) ∈ range (interiorMap h e) then
      ((isOpenEmbedding_interiorMap h e).isEmbedding.toHomeomorph.symm ⟨_, hq⟩).1 else p

/-- The lift covers the map. -/
theorem componentLift_spec (h : GluingSequence M₀ M) (e : P.sum R ≃ₜ M₀) (g : M ≃ₜ M) {Q : Set M}
    (hfix : ∀ x ∉ Q, g x = x) (hQ : Q ⊆ range (interiorMap h e)) {p : P}
    (hp : p ∉ P.boundarySet) :
    componentLift h e g p ∉ P.boundarySet ∧
      h.proj (e (Sum.inl (componentLift h e g p))) = g (h.proj (e (Sum.inl p))) := by
  classical
  have hq : g (interiorMap h e ⟨p, hp⟩) ∈ range (interiorMap h e) :=
    apply_mem_of_fixed_off g g.injective hfix hQ (mem_range_self _)
  set u := (isOpenEmbedding_interiorMap h e).isEmbedding.toHomeomorph.symm ⟨_, hq⟩ with hu
  have hcl : componentLift h e g p = u.1 := by
    rw [componentLift, dif_neg hp, dif_pos hq]
  rw [hcl]
  exact ⟨u.2, congrArg Subtype.val
    ((isOpenEmbedding_interiorMap h e).isEmbedding.toHomeomorph.apply_symm_apply ⟨_, hq⟩)⟩

/-- The lift is continuous. -/
theorem continuous_componentLift (h : GluingSequence M₀ M) (e : P.sum R ≃ₜ M₀) (g : M ≃ₜ M)
    {Q : Set M} (hQc : IsClosed Q) (hfix : ∀ x ∉ Q, g x = x)
    (hQ : Q ⊆ range (interiorMap h e)) : Continuous (componentLift h e g) := by
  have hj := isOpenEmbedding_interiorMap h e
  have hint : ContinuousOn (componentLift h e g) P.boundarySetᶜ := by
    rw [continuousOn_iff_continuous_domRestrict]
    suffices hc : Continuous (fun p : ↥(P.boundarySetᶜ : Set P) =>
        (⟨componentLift h e g p.1, (componentLift_spec h e g hfix hQ p.2).1⟩ :
          ↥(P.boundarySetᶜ : Set P))) from continuous_subtype_val.comp hc
    refine hj.isEmbedding.continuous_iff.2 ?_
    rw [show interiorMap h e ∘ (fun p : ↥(P.boundarySetᶜ : Set P) =>
        (⟨componentLift h e g p.1, (componentLift_spec h e g hfix hQ p.2).1⟩ :
          ↥(P.boundarySetᶜ : Set P))) = g ∘ interiorMap h e from
      funext fun p => (componentLift_spec h e g hfix hQ p.2).2]
    exact g.continuous.comp hj.continuous
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p ∈ P.boundarySet
  · have hO : IsOpen {q : P | h.proj (e (Sum.inl q)) ∉ Q} :=
      (hQc.preimage (h.proj.continuous.comp (e.continuous.comp continuous_inl))).isOpen_compl
    have hpQ : h.proj (e (Sum.inl p)) ∉ Q := fun hc => by
      obtain ⟨q, hq⟩ := hQ hc
      exact q.2 (Sum.inl_injective (β := R) (e.injective
        (h.eq_of_proj_eq (component_notMem_boundary e q.2) hq)) ▸ hp)
    refine continuousAt_id.congr ?_
    filter_upwards [hO.mem_nhds hpQ] with q hq
    by_cases hqb : q ∈ P.boundarySet
    · exact (show componentLift h e g q = q from dif_pos hqb).symm
    · obtain ⟨hb, hc⟩ := componentLift_spec h e g hfix hQ hqb
      rw [hfix _ hq] at hc
      exact Sum.inl_injective (β := R) (e.injective
        (h.eq_of_proj_eq (component_notMem_boundary e hqb) hc.symm))
  · exact hint.continuousAt (P.isClosed_boundarySet.isOpen_compl.mem_nhds hp)

/-- The lifts of maps inverse to each other are inverse to each other. -/
theorem componentLift_componentLift (h : GluingSequence M₀ M) (e : P.sum R ≃ₜ M₀) (g g' : M ≃ₜ M)
    {Q : Set M} (hfix : ∀ x ∉ Q, g x = x) (hfix' : ∀ x ∉ Q, g' x = x)
    (hQ : Q ⊆ range (interiorMap h e)) (hinv : ∀ x, g' (g x) = x) (p : P) :
    componentLift h e g' (componentLift h e g p) = p := by
  by_cases hp : p ∈ P.boundarySet
  · have hg : componentLift h e g p = p := dif_pos hp
    rw [hg]
    exact dif_pos hp
  · obtain ⟨hb, hc⟩ := componentLift_spec h e g hfix hQ hp
    obtain ⟨hb', hc'⟩ := componentLift_spec h e g' hfix' hQ hb
    rw [hc, hinv] at hc'
    exact Sum.inl_injective (β := R) (e.injective
      (h.eq_of_proj_eq (component_notMem_boundary e hb') hc'))

/-- **The lift**: a homeomorphism that is the identity off a closed set inside the image of the
interior of a ball component comes from the first manifold. -/
theorem isSupportedAt_of_subset_image (h : GluingSequence M₀ M) (hP : P.IsBall)
    (e : P.sum R ≃ₜ M₀) (f : homeoRelBoundary M) {Q : Set M} (hQc : IsClosed Q)
    (hfix : ∀ x ∉ Q, f x = x) (hQ : Q ⊆ range (interiorMap h e)) :
    IsSupportedAt f (parametrisations fun p => h.proj (e (Sum.inl p))) h := by
  have hfix' : ∀ x ∉ Q, f.1.symm x = x := fun x hx =>
    (congrArg f.1.symm (hfix x hx)).symm.trans (f.1.symm_apply_apply x)
  let a : P ≃ₜ P :=
    { toFun := componentLift h e f.1
      invFun := componentLift h e f.1.symm
      left_inv := componentLift_componentLift h e f.1 f.1.symm hfix hfix' hQ f.1.symm_apply_apply
      right_inv := componentLift_componentLift h e f.1.symm f.1 hfix' hfix hQ f.1.apply_symm_apply
      continuous_toFun := continuous_componentLift h e f.1 hQc hfix hQ
      continuous_invFun := continuous_componentLift h e f.1.symm hQc hfix' hQ }
  let G : M₀ ≃ₜ M₀ := e.symm.trans
    ((a.sumCongr (Homeomorph.refl R) : P.sum R ≃ₜ P.sum R).trans e)
  have hGl : ∀ p, G (e (Sum.inl p)) = e (Sum.inl (componentLift h e f.1 p)) := fun p =>
    congrArg (fun v => e ((a.sumCongr (Homeomorph.refl R) : P.sum R ≃ₜ P.sum R) v))
      (e.symm_apply_apply _)
  have hGr : ∀ r, G (e (Sum.inr r)) = e (Sum.inr r) := fun r =>
    congrArg (fun v => e ((a.sumCongr (Homeomorph.refl R) : P.sum R ≃ₜ P.sum R) v))
      (e.symm_apply_apply _)
  refine ⟨P, R, e, ⟨G, fun x hx => ?_⟩, hP, rfl, fun x => ?_, hGr⟩
  · obtain ⟨p | r, rfl⟩ := e.surjective x
    · rw [hGl, show componentLift h e f.1 p = p from dif_pos
        ((TopManifold.mem_boundary_iff_of_isOpenEmbedding
          (e.isOpenEmbedding.comp IsOpenEmbedding.inl) p).1 hx)]
    · exact hGr r
  · show h.proj (G x) = f.1 (h.proj x)
    have hoff : ∀ y, (∀ q : ↥(P.boundarySetᶜ : Set P), y ≠ e (Sum.inl q.1)) →
        f.1 (h.proj y) = h.proj y := fun y hy => hfix _ fun hc => by
      obtain ⟨q, hq⟩ := hQ hc
      exact hy q (h.eq_of_proj_eq (component_notMem_boundary e q.2) hq).symm
    obtain ⟨p | r, rfl⟩ := e.surjective x
    · rw [hGl]
      by_cases hp : p ∈ P.boundarySet
      · rw [show componentLift h e f.1 p = p from dif_pos hp, hoff _ fun q hq => q.2
          (Sum.inl_injective (β := R) (e.injective hq) ▸ hp)]
      · exact (componentLift_spec h e f.1 hfix hQ hp).2
    · rw [hGr, hoff _ fun q hq => Sum.inr_ne_inl (e.injective hq)]

end FieldTheoryResults.BlobAction

end
