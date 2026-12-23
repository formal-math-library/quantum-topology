/-
A disjoint union of two decorated cobordisms is unique up to diffeomorphism.
-/
import Canon.CGP.CobordismGluing
import Canon.Lemmas.AlgebraicTopology.RelativeMap
import Canon.Lemmas.AlgebraicTopology.RelativeSeam
import Canon.Lemmas.CGP.BordismGluingCongr
import Canon.Lemmas.CGP.CylinderPullLagrangian
import Canon.Lemmas.CGP.GluingDiffeomorphic

/-!
# Disjoint unions of decorated cobordisms are unique up to diffeomorphism

Two disjoint unions of the same two decorated cobordisms differ by the diffeomorphism which
carries the two pieces to the two pieces.  It carries the figure of the one graph onto that of
the other, parametrisations of coupons included, and the class pulls back to the class, as a
class of a disjoint union of two spaces is determined by its restrictions to the two.  Gluings
are invariant under such an identification of the second piece.

## Main results

* `CGP.DecoratedCobordism.IsDisjointUnion.exists_isBordismEquiv`: two disjoint unions of the
  same decorated cobordisms are identified by a diffeomorphism of bordisms.
* `CGP.DecoratedCobordism.IsDisjointUnion.isDiffeomorphic`: they are diffeomorphic.
* `CGP.DecoratedCobordism.IsGluing.congr_right`: a gluing with a decorated cobordism is a gluing
  with every decorated cobordism which is identified with it exactly.
* `CGP.DecoratedCobordism.IsGluing.congr_isDisjointUnion`: a gluing with one disjoint union of
  two decorated cobordisms is a gluing with every other one.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 Set Manifold

noncomputable section

namespace AlgebraicTopology.relativeCohomology

universe u v w

variable {R : Type w} [CommRing R] {X W₁ W₂ : Type u} [TopologicalSpace X] [TopologicalSpace W₁]
  [TopologicalSpace W₂] {A : Type v} [AddCommGroup A] [Module R A]

/-- A class of a space which is the disjoint union of the images of two open embeddings is zero
when it pulls back to zero along both. -/
theorem eq_zero_of_map_eq_zero_of_disjoint {S : Set X} {S₁ : Set W₁} {S₂ : Set W₂}
    {ι₁ : C(W₁, X)} {ι₂ : C(W₂, X)} (h₁ : Topology.IsOpenEmbedding ι₁)
    (h₂ : Topology.IsOpenEmbedding ι₂) (hm₁ : MapsTo ι₁ S₁ S) (hm₂ : MapsTo ι₂ S₂ S)
    (hcov : range ι₁ ∪ range ι₂ = univ) (hne : ∀ w₁ w₂, ι₁ w₁ ≠ ι₂ w₂)
    (hS : S ⊆ ι₁ '' S₁ ∪ ι₂ '' S₂) (c : relativeCohomology R X A S 1)
    (hc₁ : map R A 1 ι₁ hm₁ c = 0) (hc₂ : map R A 1 ι₂ hm₂ c = 0) : c = 0 := by
  refine eq_zero_of_map_eq_zero_of_seam (Y := PEmpty.{u + 1}) h₁.isEmbedding h₂.isEmbedding
    hm₁ hm₂ hcov hS ⟨PEmpty.elim, continuous_of_discreteTopology⟩
    ⟨PEmpty.elim, continuous_of_discreteTopology⟩ (fun y => y.elim)
    (fun w₁ w₂ h => absurd h (hne w₁ w₂)) (fun y => y.elim) (fun x => ?_) c hc₁ hc₂
  rcases (hcov ▸ mem_univ x : x ∈ range ι₁ ∪ range ι₂) with hx | hx
  · exact ⟨range ι₁, h₁.isOpen_range.mem_nhds hx, fun p q γ hγ => Or.inl hγ⟩
  · exact ⟨range ι₂, h₂.isOpen_range.mem_nhds hx, fun p q γ hγ => Or.inr (Or.inl hγ)⟩

end AlgebraicTopology.relativeCohomology

namespace CGP.DecoratedCobordism

variable {r : ℕ} [NeZero r] {E S S' S₁ S₁' S₂ S₂' : DecoratedSurface r}

/-- The class of a disjoint union of two decorated cobordisms is determined by its restrictions
to the complements of the two graphs. -/
theorem eq_zero_of_map_inl_inr {M₁ : DecoratedCobordism S₁ S₁'} {M₂ : DecoratedCobordism S₂ S₂'}
    {X : DecoratedCobordism (S₁.sum S₂) (S₁'.sum S₂')}
    {ψ : (M₁.toBordismB.sum M₂.toBordismB).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
      X.toBordismB.carrier}
    (hψ : IsBordismEquiv (M₁.toBordismB.sum M₂.toBordismB) X.toBordismB ψ)
    (hf₁ : X.graph.figure.1 = (M₁.graph.figure.map (ψ ∘ Sum.inl)).1 ∪
      (M₂.graph.figure.map (ψ ∘ Sum.inr)).1)
    (hf₂ : X.graph.figure.2 = (M₁.graph.figure.map (ψ ∘ Sum.inl)).2 ∪
      (M₂.graph.figure.map (ψ ∘ Sum.inr)).2)
    {ι₁ : C(↥(M₁.graph.support)ᶜ, ↥(X.graph.support)ᶜ)}
    {ι₂ : C(↥(M₂.graph.support)ᶜ, ↥(X.graph.support)ᶜ)}
    (hv₁ : ∀ x, (ι₁ x : X.toBordismB.carrier) = ψ (Sum.inl x.1))
    (hv₂ : ∀ x, (ι₂ x : X.toBordismB.carrier) = ψ (Sum.inr x.1))
    (hm₁ : MapsTo ι₁ M₁.graph.basePoints X.graph.basePoints)
    (hm₂ : MapsTo ι₂ M₂.graph.basePoints X.graph.basePoints)
    (e : relativeCohomology ℤ ↥(X.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      X.graph.basePoints 1)
    (he₁ : relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι₁ hm₁ e = 0)
    (he₂ : relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι₂ hm₂ e = 0) : e = 0 := by
  -- the points of the graphs of the pieces are points of the graph of the union
  have hin : ∀ x : M₁.toBordismB.carrier, x ∈ M₁.graph.support →
      ψ (Sum.inl x) ∈ X.graph.support := by
    rintro x ((hx | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩)
    · refine Or.inl (Or.inl ?_)
      rw [X.graph.iUnion_chart_image_support_eq, hf₁, hf₂]
      rw [M₁.graph.iUnion_chart_image_support_eq] at hx
      rcases hx with ⟨z, hz, rfl⟩ | hx
      · exact Or.inl ⟨_, Or.inl ⟨z, hz, rfl⟩, rfl⟩
      · obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 hx
        exact Or.inr (mem_iUnion₂.2 ⟨_, Or.inl ⟨w, hw, rfl⟩, q, rfl⟩)
    · exact Or.inl (Or.inr ⟨Sum.inl y, (S₁.inl_mem_pt_sumMarks S₂ y).2 hy,
        (hψ.apply_inEnd (Sum.inl y)).symm⟩)
    · exact Or.inr ⟨Sum.inl y, (S₁'.inl_mem_pt_sumMarks S₂' y).2 hy,
        (hψ.apply_outEnd (Sum.inl y)).symm⟩
  have hin' : ∀ x : M₂.toBordismB.carrier, x ∈ M₂.graph.support →
      ψ (Sum.inr x) ∈ X.graph.support := by
    rintro x ((hx | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩)
    · refine Or.inl (Or.inl ?_)
      rw [X.graph.iUnion_chart_image_support_eq, hf₁, hf₂]
      rw [M₂.graph.iUnion_chart_image_support_eq] at hx
      rcases hx with ⟨z, hz, rfl⟩ | hx
      · exact Or.inl ⟨_, Or.inr ⟨z, hz, rfl⟩, rfl⟩
      · obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 hx
        exact Or.inr (mem_iUnion₂.2 ⟨_, Or.inr ⟨w, hw, rfl⟩, q, rfl⟩)
    · exact Or.inl (Or.inr ⟨Sum.inr y, (S₁.inr_mem_pt_sumMarks S₂ y).2 hy,
        (hψ.apply_inEnd (Sum.inr y)).symm⟩)
    · exact Or.inr ⟨Sum.inr y, (S₁'.inr_mem_pt_sumMarks S₂' y).2 hy,
        (hψ.apply_outEnd (Sum.inr y)).symm⟩
  have hr₁ : range ι₁ = Subtype.val ⁻¹' (ψ '' range Sum.inl) := by
    refine Subset.antisymm (range_subset_iff.2 fun w => ⟨_, ⟨w.1, rfl⟩, (hv₁ w).symm⟩) ?_
    rintro u ⟨_, ⟨w, rfl⟩, hw⟩
    exact ⟨⟨w, fun h => u.2 (hw ▸ hin w h)⟩, Subtype.ext ((hv₁ _).trans hw)⟩
  have hr₂ : range ι₂ = Subtype.val ⁻¹' (ψ '' range Sum.inr) := by
    refine Subset.antisymm (range_subset_iff.2 fun w => ⟨_, ⟨w.1, rfl⟩, (hv₂ w).symm⟩) ?_
    rintro u ⟨_, ⟨w, rfl⟩, hw⟩
    exact ⟨⟨w, fun h => u.2 (hw ▸ hin' w h)⟩, Subtype.ext ((hv₂ _).trans hw)⟩
  refine relativeCohomology.eq_zero_of_map_eq_zero_of_disjoint ⟨?_, ?_⟩ ⟨?_, ?_⟩ hm₁ hm₂ ?_
    (fun w₁ w₂ h => ?_) ?_ e he₁ he₂
  · refine Topology.IsEmbedding.of_comp ι₁.continuous continuous_subtype_val ?_
    rw [show Subtype.val ∘ ι₁ = (ψ ∘ Sum.inl) ∘ Subtype.val from funext hv₁]
    exact (ψ.toHomeomorph.isEmbedding.comp Topology.IsEmbedding.inl).comp
      Topology.IsEmbedding.subtypeVal
  · rw [hr₁]
    exact (ψ.toHomeomorph.isOpenMap _ isOpen_range_inl).preimage continuous_subtype_val
  · refine Topology.IsEmbedding.of_comp ι₂.continuous continuous_subtype_val ?_
    rw [show Subtype.val ∘ ι₂ = (ψ ∘ Sum.inr) ∘ Subtype.val from funext hv₂]
    exact (ψ.toHomeomorph.isEmbedding.comp Topology.IsEmbedding.inr).comp
      Topology.IsEmbedding.subtypeVal
  · rw [hr₂]
    exact (ψ.toHomeomorph.isOpenMap _ isOpen_range_inr).preimage continuous_subtype_val
  · rw [hr₁, hr₂]
    refine eq_univ_of_forall fun u => ?_
    obtain ⟨x | x, hx⟩ := ψ.surjective u.1
    · exact Or.inl ⟨_, ⟨x, rfl⟩, hx⟩
    · exact Or.inr ⟨_, ⟨x, rfl⟩, hx⟩
  · have h' := congrArg Subtype.val h
    rw [hv₁, hv₂] at h'
    exact Sum.inl_ne_inr (ψ.injective h')
  · rintro u (⟨y | y, hy, hyu⟩ | ⟨y | y, hy, hyu⟩)
    · have hw : ψ (Sum.inl (M₁.toBordismB.inEnd y)) = u.1 :=
        (hψ.apply_inEnd (Sum.inl y)).trans hyu
      exact Or.inl ⟨⟨M₁.toBordismB.inEnd y, fun h => u.2 (hw ▸ hin _ h)⟩,
        Or.inl ⟨y, (S₁.inl_mem_range_sumBase S₂ y).1 hy, rfl⟩, Subtype.ext ((hv₁ _).trans hw)⟩
    · have hw : ψ (Sum.inr (M₂.toBordismB.inEnd y)) = u.1 :=
        (hψ.apply_inEnd (Sum.inr y)).trans hyu
      exact Or.inr ⟨⟨M₂.toBordismB.inEnd y, fun h => u.2 (hw ▸ hin' _ h)⟩,
        Or.inl ⟨y, (S₁.inr_mem_range_sumBase S₂ y).1 hy, rfl⟩, Subtype.ext ((hv₂ _).trans hw)⟩
    · have hw : ψ (Sum.inl (M₁.toBordismB.outEnd y)) = u.1 :=
        (hψ.apply_outEnd (Sum.inl y)).trans hyu
      exact Or.inl ⟨⟨M₁.toBordismB.outEnd y, fun h => u.2 (hw ▸ hin _ h)⟩,
        Or.inr ⟨y, (S₁'.inl_mem_range_sumBase S₂' y).1 hy, rfl⟩, Subtype.ext ((hv₁ _).trans hw)⟩
    · have hw : ψ (Sum.inr (M₂.toBordismB.outEnd y)) = u.1 :=
        (hψ.apply_outEnd (Sum.inr y)).trans hyu
      exact Or.inr ⟨⟨M₂.toBordismB.outEnd y, fun h => u.2 (hw ▸ hin' _ h)⟩,
        Or.inr ⟨y, (S₁'.inr_mem_range_sumBase S₂' y).1 hy, rfl⟩, Subtype.ext ((hv₂ _).trans hw)⟩

/-- **Uniqueness of disjoint unions.**  Two disjoint unions of the same decorated cobordisms are
identified by a diffeomorphism of bordisms which carries the figure of the first graph onto that
of the second, the parametrisations of the coupons included, and pulls the class back to the
class; the weights are equal. -/
theorem IsDisjointUnion.exists_isBordismEquiv {M₁ : DecoratedCobordism S₁ S₁'}
    {M₂ : DecoratedCobordism S₂ S₂'} {X X' : DecoratedCobordism (S₁.sum S₂) (S₁'.sum S₂')}
    (h : M₁.IsDisjointUnion M₂ X) (h' : M₁.IsDisjointUnion M₂ X') :
    ∃ θ : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X'.toBordismB.carrier,
      IsBordismEquiv X.toBordismB X'.toBordismB θ ∧ X.graph.figure.map θ = X'.graph.figure ∧
      relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 θ
        X.cohomologyClass X'.cohomologyClass ∧ X.weight = X'.weight := by
  obtain ⟨ψ, hψ, hf₁, hf₂, ⟨ι₁, hι₁, hv₁, hc₁⟩, ⟨ι₂, hι₂, hv₂, hc₂⟩, hw⟩ := h
  obtain ⟨ψ', hψ', hf₁', hf₂', ⟨ι₁', hι₁', hv₁', hc₁'⟩, ⟨ι₂', hι₂', hv₂', hc₂'⟩, hw'⟩ := h'
  set θ := ψ.symm.trans ψ' with hθdef
  have hθ : IsBordismEquiv X.toBordismB X'.toBordismB θ := hψ.symm.trans hψ'
  have hθl : (θ ∘ (ψ ∘ Sum.inl) : M₁.toBordismB.carrier → _) = ψ' ∘ Sum.inl :=
    funext fun x => congrArg ψ' (ψ.symm_apply_apply _)
  have hθr : (θ ∘ (ψ ∘ Sum.inr) : M₂.toBordismB.carrier → _) = ψ' ∘ Sum.inr :=
    funext fun x => congrArg ψ' (ψ.symm_apply_apply _)
  have hfig : X.graph.figure.map θ = X'.graph.figure := by
    have e₁ : (M₁.graph.figure.map (ψ ∘ Sum.inl)).map θ =
        M₁.graph.figure.map (ψ' ∘ Sum.inl) :=
      (ManifoldFigure.map_map (ψ ∘ Sum.inl) θ _
        (fun z _ => (Manifold.mdifferentiableAt_comp_inl ψ _).2 (ψ.mdifferentiable (by simp) _))
        (fun z _ => θ.mdifferentiable (by simp) _)).trans
        (congrArg (fun j => M₁.graph.figure.map j) hθl)
    have e₂ : (M₂.graph.figure.map (ψ ∘ Sum.inr)).map θ =
        M₂.graph.figure.map (ψ' ∘ Sum.inr) :=
      (ManifoldFigure.map_map (ψ ∘ Sum.inr) θ _
        (fun z _ => (Manifold.mdifferentiableAt_comp_inr ψ _).2 (ψ.mdifferentiable (by simp) _))
        (fun z _ => θ.mdifferentiable (by simp) _)).trans
        (congrArg (fun j => M₂.graph.figure.map j) hθr)
    refine Prod.ext ?_ ?_
    · rw [hf₁', ← e₁, ← e₂]
      show _ '' X.graph.figure.1 = _
      rw [hf₁, image_union]
      rfl
    · rw [hf₂', ← e₁, ← e₂]
      show _ '' X.graph.figure.2 = _
      rw [hf₂, image_union]
      rfl
  have hs := image_support_of_isSame hθ (ManifoldFigure.IsSame.of_eq hfig)
  have hK : ∀ w : ↥(X.graph.support)ᶜ, θ w ∈ (X'.graph.support)ᶜ := fun w hw' => by
    rw [← hs] at hw'
    obtain ⟨a, ha, hae⟩ := hw'
    exact w.2 (θ.injective hae ▸ ha)
  let Q : C(↥(X.graph.support)ᶜ, ↥(X'.graph.support)ᶜ) :=
    ⟨fun w => ⟨θ w, hK w⟩, (θ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hQ : MapsTo Q X.graph.basePoints X'.graph.basePoints := by
    rintro w (⟨y, hy, hyw⟩ | ⟨y, hy, hyw⟩)
    · exact Or.inl ⟨y, hy, (hθ.apply_inEnd y).symm.trans (congrArg θ hyw)⟩
    · exact Or.inr ⟨y, hy, (hθ.apply_outEnd y).symm.trans (congrArg θ hyw)⟩
  refine ⟨θ, hθ, hfig, ⟨Q, hQ, fun _ => rfl, ?_⟩, hw.trans hw'.symm⟩
  refine sub_eq_zero.1 (eq_zero_of_map_inl_inr hψ hf₁ hf₂ hv₁ hv₂ hι₁ hι₂ _ ?_ ?_)
  · have e : Q.comp ι₁ = ι₁' := ContinuousMap.ext fun x => Subtype.ext <| by
      show θ (ι₁ x : X.toBordismB.carrier) = ι₁' x
      rw [hv₁, hv₁']
      exact congrFun hθl x.1
    rw [map_sub, sub_eq_zero, hc₁, relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 Q ι₁ hQ hι₁ _ (hQ.comp hι₁),
      relativeCohomology.map_congr ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 _ hι₁' e, hc₁']
  · have e : Q.comp ι₂ = ι₂' := ContinuousMap.ext fun x => Subtype.ext <| by
      show θ (ι₂ x : X.toBordismB.carrier) = ι₂' x
      rw [hv₂, hv₂']
      exact congrFun hθr x.1
    rw [map_sub, sub_eq_zero, hc₂, relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 Q ι₂ hQ hι₂ _ (hQ.comp hι₂),
      relativeCohomology.map_congr ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 _ hι₂' e, hc₂']

/-- **Uniqueness of disjoint unions.**  Two disjoint unions of the same decorated cobordisms are
diffeomorphic. -/
theorem IsDisjointUnion.isDiffeomorphic {M₁ : DecoratedCobordism S₁ S₁'}
    {M₂ : DecoratedCobordism S₂ S₂'} {X X' : DecoratedCobordism (S₁.sum S₂) (S₁'.sum S₂')}
    (h : M₁.IsDisjointUnion M₂ X) (h' : M₁.IsDisjointUnion M₂ X') : X.IsDiffeomorphic X' := by
  obtain ⟨θ, hθ, hfig, hc, hw⟩ := h.exists_isBordismEquiv h'
  exact ⟨θ, hθ, ManifoldFigure.IsSame.of_eq hfig, hc, hw⟩

/-- A gluing of `W` and `C` is a gluing of `W` and every decorated cobordism which a
diffeomorphism of bordisms identifies with `C`, the parametrisations of the coupons included. -/
theorem IsGluing.congr_right {W : DecoratedCobordism E S} {C C' : DecoratedCobordism S S'}
    {Y : DecoratedCobordism E S'} (h : W.IsGluing C Y)
    {θ : C'.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ C.toBordismB.carrier}
    (hθ : IsBordismEquiv C'.toBordismB C.toBordismB θ)
    (hfig : C'.graph.figure.map θ = C.graph.figure)
    (hc : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 θ
      C'.cohomologyClass C.cohomologyClass)
    (hw : C'.weight = C.weight) : W.IsGluing C' Y := by
  obtain ⟨j₁, j₂, hg, hsupp, hfig₁, hfig₂,
    ⟨c, hW, ⟨ι₂, hι₂, hv₂, hc₂⟩, hY⟩, β, hβ, hwY⟩ := h
  obtain ⟨Q, hQ, hQv, hQc⟩ := hc
  have hmap : C'.graph.figure.map (j₂ ∘ θ) = C.graph.figure.map j₂ := by
    rw [← hfig, ManifoldFigure.map_map _ _ _ (fun z _ => θ.mdifferentiable (by simp) _)
      fun z hz => ?_]
    refine (hg.isLocalDiffeomorphAt_right _ ?_).mdifferentiableAt (by simp)
    have hmem : (⟨θ z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) θ z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) θ z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : C.toBordismB.carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
          TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r) ∈ C.graph.figure.1 :=
      hfig ▸ ⟨z, hz, rfl⟩
    exact (C.graph.fst_mem_of_mem_figure hmem).2.1
  refine ⟨j₁, j₂ ∘ θ, hg.congr_right hθ, ?_, ?_, ?_,
    ⟨c, hW, ⟨ι₂.comp Q, hι₂.comp hQ, fun x => (hv₂ _).trans (congrArg j₂ (hQv x)), ?_⟩, hY⟩,
    β, hβ, ?_⟩
  · rw [image_comp, image_support_of_isSame hθ (ManifoldFigure.IsSame.of_eq hfig)]
    exact hsupp
  · rw [hmap]
    exact hfig₁
  · rw [hmap]
    exact hfig₂
  · rw [← relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι₂ Q hι₂ hQ _ (hι₂.comp hQ), hc₂, hQc]
  · rw [hθ.pullLagrangian_eq, hw]
    exact hwY

/-- A gluing with one disjoint union of two decorated cobordisms is a gluing with every other
one. -/
theorem IsGluing.congr_isDisjointUnion {M₁ : DecoratedCobordism S₁ S₁'}
    {M₂ : DecoratedCobordism S₂ S₂'} {X X' : DecoratedCobordism (S₁.sum S₂) (S₁'.sum S₂')}
    {W : DecoratedCobordism E (S₁.sum S₂)} {Y : DecoratedCobordism E (S₁'.sum S₂')}
    (h : W.IsGluing X Y) (hX : M₁.IsDisjointUnion M₂ X) (hX' : M₁.IsDisjointUnion M₂ X') :
    W.IsGluing X' Y := by
  obtain ⟨θ, hθ, hfig, hc, hw⟩ := hX'.exists_isBordismEquiv hX
  exact h.congr_right hθ hfig hc hw

end CGP.DecoratedCobordism
