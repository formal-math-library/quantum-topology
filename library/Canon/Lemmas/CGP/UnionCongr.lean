/-
Disjoint unions of diffeomorphic decorated cobordisms.
-/
import Canon.CGP.Cylinder
import Canon.Lemmas.CGP.UnionUnique
import Canon.Bordism.Monoidal

/-!
# Disjoint unions of identified decorated cobordisms

A disjoint union of two decorated cobordisms is a disjoint union of any two decorated cobordisms
which diffeomorphisms of bordisms identify with the pieces, the parametrisations of the coupons
included.  Up to the parametrisations of the coupons, the unions of diffeomorphic pieces are
diffeomorphic.

## Main results

* `CGP.DecoratedCobordism.IsDisjointUnion.congr`: replacing both pieces.
* `CGP.DecoratedCobordism.IsDisjointUnion.isDiffeomorphic_of_isDiffeomorphic`: the unions of
  diffeomorphic pieces are diffeomorphic.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 Set Manifold

noncomputable section

namespace CGP.DecoratedCobordism

variable {r : ℕ} [NeZero r] {S₁ S₁' S₂ S₂' : DecoratedSurface r}
  {M₁ M₁' : DecoratedCobordism S₁ S₁'} {M₂ M₂' : DecoratedCobordism S₂ S₂'}
  {X X' : DecoratedCobordism (S₁.sum S₂) (S₁'.sum S₂')}

/-- Diffeomorphisms of bordisms have a sum, which is a diffeomorphism of bordisms. -/
theorem isBordismEquiv_sumCongr
    {θ₁ : M₁'.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M₁.toBordismB.carrier}
    (hθ₁ : IsBordismEquiv M₁'.toBordismB M₁.toBordismB θ₁)
    {θ₂ : M₂'.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M₂.toBordismB.carrier}
    (hθ₂ : IsBordismEquiv M₂'.toBordismB M₂.toBordismB θ₂) :
    IsBordismEquiv (M₁'.toBordismB.sum M₂'.toBordismB) (M₁.toBordismB.sum M₂.toBordismB)
      (Diffeomorph.sumCongr θ₁ θ₂) := by
  obtain ⟨hp₁, ⟨ε₁, hε₁, hin₁⟩, ⟨δ₁, hδ₁, hout₁⟩⟩ := hθ₁
  obtain ⟨hp₂, ⟨ε₂, hε₂, hin₂⟩, ⟨δ₂, hδ₂, hout₂⟩⟩ := hθ₂
  refine ⟨Manifold.Orientation.Preserves.sumMap hp₁ hp₂, ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩,
    ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩⟩
  · rintro ⟨t, x | x⟩ hp
    · exact congrArg Sum.inl (hin₁ (t, x) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact congrArg Sum.inr (hin₂ (t, x) (lt_of_lt_of_le hp (min_le_right _ _)))
  · rintro ⟨t, x | x⟩ hp
    · exact congrArg Sum.inl (hout₁ (t, x) (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact congrArg Sum.inr (hout₂ (t, x) (lt_of_lt_of_le hp (min_le_right _ _)))

/-- A disjoint union of `M₁` and `M₂` is a disjoint union of every two decorated cobordisms which
diffeomorphisms of bordisms identify with `M₁` and `M₂`, the parametrisations of the coupons
included. -/
theorem IsDisjointUnion.congr (h : M₁.IsDisjointUnion M₂ X)
    {θ₁ : M₁'.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M₁.toBordismB.carrier}
    (hθ₁ : IsBordismEquiv M₁'.toBordismB M₁.toBordismB θ₁)
    (hf₁ : M₁'.graph.figure.map θ₁ = M₁.graph.figure)
    (hc₁ : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 θ₁
      M₁'.cohomologyClass M₁.cohomologyClass)
    (hw₁ : M₁'.weight = M₁.weight)
    {θ₂ : M₂'.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M₂.toBordismB.carrier}
    (hθ₂ : IsBordismEquiv M₂'.toBordismB M₂.toBordismB θ₂)
    (hf₂ : M₂'.graph.figure.map θ₂ = M₂.graph.figure)
    (hc₂ : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 θ₂
      M₂'.cohomologyClass M₂.cohomologyClass)
    (hw₂ : M₂'.weight = M₂.weight) : M₁'.IsDisjointUnion M₂' X := by
  obtain ⟨ψ, hψ, hX₁, hX₂, ⟨ι₁, hι₁, hv₁, hk₁⟩, ⟨ι₂, hι₂, hv₂, hk₂⟩, hw⟩ := h
  let θ := Diffeomorph.sumCongr θ₁ θ₂
  have hθ := isBordismEquiv_sumCongr hθ₁ hθ₂
  have e₁ : M₁'.graph.figure.map ((θ.trans ψ) ∘ Sum.inl) =
      M₁.graph.figure.map (ψ ∘ Sum.inl) := by
    rw [← hf₁]
    exact (ManifoldFigure.map_map θ₁ (ψ ∘ Sum.inl) _
      (fun z _ => θ₁.mdifferentiable (by simp) _)
      fun z _ => (Manifold.mdifferentiableAt_comp_inl ψ _).2 (ψ.mdifferentiable (by simp) _)).symm
  have e₂ : M₂'.graph.figure.map ((θ.trans ψ) ∘ Sum.inr) =
      M₂.graph.figure.map (ψ ∘ Sum.inr) := by
    rw [← hf₂]
    exact (ManifoldFigure.map_map θ₂ (ψ ∘ Sum.inr) _
      (fun z _ => θ₂.mdifferentiable (by simp) _)
      fun z _ => (Manifold.mdifferentiableAt_comp_inr ψ _).2 (ψ.mdifferentiable (by simp) _)).symm
  obtain ⟨Q₁, hQ₁, hQv₁, hq₁⟩ := hc₁
  obtain ⟨Q₂, hQ₂, hQv₂, hq₂⟩ := hc₂
  refine ⟨θ.trans ψ, hθ.trans hψ, hX₁.trans (congrArg₂ (fun a b => a.1 ∪ b.1) e₁ e₂).symm,
    hX₂.trans (congrArg₂ (fun a b => a.2 ∪ b.2) e₁ e₂).symm,
    ⟨ι₁.comp Q₁, hι₁.comp hQ₁, fun x => (hv₁ _).trans (congrArg (ψ ∘ Sum.inl) (hQv₁ x)), ?_⟩,
    ⟨ι₂.comp Q₂, hι₂.comp hQ₂, fun x => (hv₂ _).trans (congrArg (ψ ∘ Sum.inr) (hQv₂ x)), ?_⟩,
    by rw [hw₁, hw₂]; exact hw⟩
  · rw [← relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι₁ Q₁ hι₁ hQ₁ _
      (hι₁.comp hQ₁), hk₁, hq₁]
  · rw [← relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι₂ Q₂ hι₂ hQ₂ _
      (hι₂.comp hQ₂), hk₂, hq₂]

/-- A diffeomorphism of decorated cobordisms without coupons carries the one figure onto the
other. -/
theorem map_figure_eq_of_isSame {S S' : DecoratedSurface r} {M M' : DecoratedCobordism S S'}
    {ψ : M.toBordismB.carrier → M'.toBordismB.carrier}
    (h : (M.graph.figure.map ψ).IsSame M'.graph.figure) (h₂ : M.graph.figure.2 = ∅) :
    M.graph.figure.map ψ = M'.graph.figure := by
  refine Prod.ext h.1 ?_
  have e : (M.graph.figure.map ψ).2 = ∅ := by
    show _ '' M.graph.figure.2 = ∅
    rw [h₂, image_empty]
  rw [e, eq_comm, eq_empty_iff_forall_notMem]
  intro w hw
  obtain ⟨w', hw', -⟩ := h.2.2 w hw
  exact notMem_empty _ (e ▸ hw')

/-- A mapping cylinder has no coupons. -/
theorem IsMappingCylinder.figure_snd {S S' : DecoratedSurface r} {M : DecoratedCobordism S S'}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} (h : M.IsMappingCylinder f) :
    M.graph.figure.2 = ∅ := by
  obtain ⟨ψ, -, hfig, -, -⟩ := h
  rw [hfig]
  rfl

omit [NeZero r] in
/-- Figures with the same points and squares up to the parametrisations of the coupons as the
parts of a union are, together, the same as the union. -/
theorem _root_.CGP.ManifoldFigure.IsSame.union {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] {T A B T' A' B' : ManifoldFigure r Y}
    (hA : A.IsSame A') (hB : B.IsSame B') (h₁ : T.1 = A.1 ∪ B.1) (h₂ : T.2 = A.2 ∪ B.2)
    (h₁' : T'.1 = A'.1 ∪ B'.1) (h₂' : T'.2 = A'.2 ∪ B'.2) : T.IsSame T' := by
  refine ⟨h₁.trans ((congrArg₂ (· ∪ ·) hA.1 hB.1).trans h₁'.symm), fun w hw => ?_,
    fun w' hw' => ?_⟩
  · rcases (h₂ ▸ hw : w ∈ A.2 ∪ B.2) with hw | hw
    · obtain ⟨w', hw', hs⟩ := hA.2.1 w hw
      exact ⟨w', h₂' ▸ Or.inl hw', hs⟩
    · obtain ⟨w', hw', hs⟩ := hB.2.1 w hw
      exact ⟨w', h₂' ▸ Or.inr hw', hs⟩
  · rcases (h₂' ▸ hw' : w' ∈ A'.2 ∪ B'.2) with hw' | hw'
    · obtain ⟨w, hw, hs⟩ := hA.2.2 w' hw'
      exact ⟨w, h₂ ▸ Or.inl hw, hs⟩
    · obtain ⟨w, hw, hs⟩ := hB.2.2 w' hw'
      exact ⟨w, h₂ ▸ Or.inr hw, hs⟩

/-- Disjoint unions of diffeomorphic decorated cobordisms are diffeomorphic. -/
theorem IsDisjointUnion.isDiffeomorphic_of_isDiffeomorphic (h : M₁.IsDisjointUnion M₂ X)
    (h' : M₁'.IsDisjointUnion M₂' X') (hd₁ : M₁.IsDiffeomorphic M₁')
    (hd₂ : M₂.IsDiffeomorphic M₂') : X.IsDiffeomorphic X' := by
  obtain ⟨ψ, hψ, hf₁, hf₂, ⟨ι₁, hι₁, hv₁, hc₁⟩, ⟨ι₂, hι₂, hv₂, hc₂⟩, hw⟩ := h
  obtain ⟨ψ', hψ', hf₁', hf₂', ⟨ι₁', hι₁', hv₁', hc₁'⟩, ⟨ι₂', hι₂', hv₂', hc₂'⟩, hw'⟩ := h'
  obtain ⟨φ₁, hφ₁, hs₁, ⟨P₁, hP₁, hPv₁, hPc₁⟩, hu₁⟩ := hd₁
  obtain ⟨φ₂, hφ₂, hs₂, ⟨P₂, hP₂, hPv₂, hPc₂⟩, hu₂⟩ := hd₂
  set θ := ψ.symm.trans ((Diffeomorph.sumCongr φ₁ φ₂).trans ψ') with hθdef
  have hθ : IsBordismEquiv X.toBordismB X'.toBordismB θ :=
    hψ.symm.trans ((isBordismEquiv_sumCongr hφ₁ hφ₂).trans hψ')
  have hθl : (θ ∘ (ψ ∘ Sum.inl) : M₁.toBordismB.carrier → _) = (ψ' ∘ Sum.inl) ∘ φ₁ :=
    funext fun x => congrArg (ψ' ∘ Diffeomorph.sumCongr φ₁ φ₂) (ψ.symm_apply_apply _)
  have hθr : (θ ∘ (ψ ∘ Sum.inr) : M₂.toBordismB.carrier → _) = (ψ' ∘ Sum.inr) ∘ φ₂ :=
    funext fun x => congrArg (ψ' ∘ Diffeomorph.sumCongr φ₁ φ₂) (ψ.symm_apply_apply _)
  have hd : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) θ := θ.mdifferentiable (by simp)
  have e₁ : (M₁.graph.figure.map (ψ ∘ Sum.inl)).map θ =
      (M₁.graph.figure.map φ₁).map (ψ' ∘ Sum.inl) := by
    rw [ManifoldFigure.map_map (ψ ∘ Sum.inl) θ _
        (fun z _ => (Manifold.mdifferentiableAt_comp_inl ψ _).2 (ψ.mdifferentiable (by simp) _))
        (fun z _ => hd _), hθl, ManifoldFigure.map_map φ₁ (ψ' ∘ Sum.inl) _
        (fun z _ => φ₁.mdifferentiable (by simp) _)
        (fun z _ => (Manifold.mdifferentiableAt_comp_inl ψ' _).2 (ψ'.mdifferentiable (by simp) _))]
  have e₂ : (M₂.graph.figure.map (ψ ∘ Sum.inr)).map θ =
      (M₂.graph.figure.map φ₂).map (ψ' ∘ Sum.inr) := by
    rw [ManifoldFigure.map_map (ψ ∘ Sum.inr) θ _
        (fun z _ => (Manifold.mdifferentiableAt_comp_inr ψ _).2 (ψ.mdifferentiable (by simp) _))
        (fun z _ => hd _), hθr, ManifoldFigure.map_map φ₂ (ψ' ∘ Sum.inr) _
        (fun z _ => φ₂.mdifferentiable (by simp) _)
        (fun z _ => (Manifold.mdifferentiableAt_comp_inr ψ' _).2 (ψ'.mdifferentiable (by simp) _))]
  have hfig : (X.graph.figure.map θ).IsSame X'.graph.figure :=
    (e₁ ▸ hs₁.map (ψ' ∘ Sum.inl)).union (e₂ ▸ hs₂.map (ψ' ∘ Sum.inr))
      (show _ '' X.graph.figure.1 = _ from (congrArg (image _) hf₁).trans (image_union _ _ _))
      (show _ '' X.graph.figure.2 = _ from (congrArg (image _) hf₂).trans (image_union _ _ _))
      hf₁' hf₂'
  have hs := image_support_of_isSame hθ hfig
  have hK : ∀ w : ↥(X.graph.support)ᶜ, θ w ∈ (X'.graph.support)ᶜ := fun w hw'' => by
    rw [← hs] at hw''
    obtain ⟨a, ha, hae⟩ := hw''
    exact w.2 (θ.injective hae ▸ ha)
  let Q : C(↥(X.graph.support)ᶜ, ↥(X'.graph.support)ᶜ) :=
    ⟨fun w => ⟨θ w, hK w⟩, (θ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hQ : MapsTo Q X.graph.basePoints X'.graph.basePoints := by
    rintro w (⟨y, hy, hyw⟩ | ⟨y, hy, hyw⟩)
    · exact Or.inl ⟨y, hy, (hθ.apply_inEnd y).symm.trans (congrArg θ hyw)⟩
    · exact Or.inr ⟨y, hy, (hθ.apply_outEnd y).symm.trans (congrArg θ hyw)⟩
  refine ⟨θ, hθ, hfig, ⟨Q, hQ, fun _ => rfl, ?_⟩, by rw [hw, hw', hu₁, hu₂]⟩
  refine sub_eq_zero.1 (eq_zero_of_map_inl_inr hψ hf₁ hf₂ hv₁ hv₂ hι₁ hι₂ _ ?_ ?_)
  · have e : Q.comp ι₁ = ι₁'.comp P₁ := ContinuousMap.ext fun x => Subtype.ext <| by
      show θ (ι₁ x : X.toBordismB.carrier) = ι₁' (P₁ x)
      rw [hv₁, hv₁', hPv₁]
      exact congrFun hθl x.1
    rw [map_sub, sub_eq_zero, hc₁,
      relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 Q ι₁ hQ hι₁ _
        (hQ.comp hι₁),
      relativeCohomology.map_congr ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (g := ι₁'.comp P₁) 1 _
        (hι₁'.comp hP₁) e,
      ← relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι₁' P₁ hι₁' hP₁ _
        (hι₁'.comp hP₁), hc₁', hPc₁]
  · have e : Q.comp ι₂ = ι₂'.comp P₂ := ContinuousMap.ext fun x => Subtype.ext <| by
      show θ (ι₂ x : X.toBordismB.carrier) = ι₂' (P₂ x)
      rw [hv₂, hv₂', hPv₂]
      exact congrFun hθr x.1
    rw [map_sub, sub_eq_zero, hc₂,
      relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 Q ι₂ hQ hι₂ _
        (hQ.comp hι₂),
      relativeCohomology.map_congr ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (g := ι₂'.comp P₂) 1 _
        (hι₂'.comp hP₂) e,
      ← relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι₂' P₂ hι₂' hP₂ _
        (hι₂'.comp hP₂), hc₂', hPc₂]

end CGP.DecoratedCobordism
