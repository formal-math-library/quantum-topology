/-
Disjoint unions of decorated cobordisms are associative up to diffeomorphism.
-/
import Canon.Lemmas.Bordism.Oriented.SumCores
import Canon.Lemmas.CGP.RelabelEmpty
import Canon.Lemmas.CGP.UnionCongr

/-!
# The disjoint union of fillings is associative

Let `X` be a disjoint union `(W₁ ⊔ W₂) ⊔ W₃` and `Y` a disjoint union `W₁ ⊔ (W₂ ⊔ W₃)` of three
decorated cobordisms from surfaces without points.  Read at its outgoing end through a
diffeomorphism which is the associativity map and at its incoming end through any relabelling,
`Y` is diffeomorphic to `X`: the diffeomorphism matches the three pieces, and a
class of a disjoint union is determined by its restrictions to the pieces.

## Main results

* `CGP.DecoratedCobordism.IsDisjointUnion.isDiffeomorphic_assoc`
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 Set Manifold

noncomputable section

namespace CGP.DecoratedCobordism

variable {r : ℕ} [NeZero r] {S T U E₁ E₂ E₃ : DecoratedSurface r} [IsEmpty E₁.surface.carrier]
  [IsEmpty E₂.surface.carrier] [IsEmpty E₃.surface.carrier]

set_option maxHeartbeats 800000 in
/-- A disjoint union `(W₁ ⊔ W₂) ⊔ W₃` is diffeomorphic to a disjoint union `W₁ ⊔ (W₂ ⊔ W₃)` read
at its outgoing end through a diffeomorphism `f` which is the associativity map, and at its
incoming end, which has no points, through any relabelling `e`. -/
theorem IsDisjointUnion.isDiffeomorphic_assoc
    {W₁ : DecoratedCobordism E₁ S} {W₂ : DecoratedCobordism E₂ T} {W₃ : DecoratedCobordism E₃ U}
    {A : DecoratedCobordism (E₁.sum E₂) (S.sum T)}
    {X : DecoratedCobordism ((E₁.sum E₂).sum E₃) ((S.sum T).sum U)}
    {B : DecoratedCobordism (E₂.sum E₃) (T.sum U)}
    {Y : DecoratedCobordism (E₁.sum (E₂.sum E₃)) (S.sum (T.sum U))}
    (hA : W₁.IsDisjointUnion W₂ A) (hX : A.IsDisjointUnion W₃ X)
    (hB : W₂.IsDisjointUnion W₃ B) (hY : W₁.IsDisjointUnion B Y)
    (f : ((S.sum T).sum U).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (S.sum (T.sum U)).surface.carrier)
    (hfa : ∀ s, f s = Equiv.sumAssoc _ _ _ s)
    (hf : ((S.sum T).sum U).surface.orientation.Preserves (S.sum (T.sum U)).surface.orientation f)
    (hfm : MarkedPoint.map f '' ((S.sum T).sum U).marks = (S.sum (T.sum U)).marks)
    (hfb : ∀ i, f (((S.sum T).sum U).base i) ∈ range (S.sum (T.sum U)).base)
    (hfc : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      ((S.sum T).sum U).cohomologyClass (S.sum (T.sum U)).cohomologyClass)
    (e : ((E₁.sum E₂).sum E₃).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (E₁.sum (E₂.sum E₃)).surface.carrier)
    (he : ((E₁.sum E₂).sum E₃).surface.orientation.Preserves
      (E₁.sum (E₂.sum E₃)).surface.orientation e)
    (hem : MarkedPoint.map e '' ((E₁.sum E₂).sum E₃).marks = (E₁.sum (E₂.sum E₃)).marks)
    (heb : ∀ i, e (((E₁.sum E₂).sum E₃).base i) ∈ range (E₁.sum (E₂.sum E₃)).base)
    (hec : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 e
      ((E₁.sum E₂).sum E₃).cohomologyClass (E₁.sum (E₂.sum E₃)).cohomologyClass) :
    X.IsDiffeomorphic ((Y.relabelOut f hf hfm hfb hfc).relabelIn e he hem heb hec) := by
  let Y₀ := Y.relabelOut f hf hfm hfb hfc
  let Y' := Y₀.relabelIn e he hem heb hec
  have h₁ := Y.isPullbackOn_id_relabelOut f hf hfm hfb hfc
  have h₂ := Y₀.isPullbackOn_id_relabelIn e he hem heb hec
  have hid := h₁.trans h₂
  obtain ⟨ψA, hψA, hfA₁, hfA₂, ⟨ι₁, hι₁, hv₁, hc₁⟩, ⟨ι₂, hι₂, hv₂, hc₂⟩, hwA⟩ := hA
  obtain ⟨ψX, hψX, hfX₁, hfX₂, ⟨κA, hκA, hvA, hcA⟩, ⟨κ₃, hκ₃, hv₃, hc₃⟩, hwX⟩ := hX
  obtain ⟨ψB, hψB, hfB₁, hfB₂, hcB₂, hcB₃, hwB⟩ := hB
  obtain ⟨ψY, hψY, hfY₁, hfY₂, hcY₁, hcY₂, hwY⟩ := hY
  have P₁ : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      (ψY ∘ Sum.inl) W₁.cohomologyClass Y'.cohomologyClass := hcY₁.trans hid
  have P₂ : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      ((ψY ∘ Sum.inr) ∘ (ψB ∘ Sum.inl)) W₂.cohomologyClass Y'.cohomologyClass :=
    (hcB₂.trans hcY₂).trans hid
  have P₃ : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      ((ψY ∘ Sum.inr) ∘ (ψB ∘ Sum.inr)) W₃.cohomologyClass Y'.cohomologyClass :=
    (hcB₃.trans hcY₂).trans hid
  obtain ⟨Q₁, hQ₁, hQv₁, hq₁⟩ := P₁
  obtain ⟨Q₂, hQ₂, hQv₂, hq₂⟩ := P₂
  obtain ⟨Q₃, hQ₃, hQv₃, hq₃⟩ := P₃
  -- the diffeomorphism matching the three pieces
  let θ₀ := (Diffeomorph.sumCongr ψA.symm
    (Diffeomorph.refl (𝓡∂ (2 + 1)) W₃.toBordismB.carrier ∞)).trans
      ((sumAssocBordism W₁.toBordismB W₂.toBordismB W₃.toBordismB).trans
        (Diffeomorph.sumCongr (Diffeomorph.refl (𝓡∂ (2 + 1)) W₁.toBordismB.carrier ∞) ψB))
  let θ : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ Y'.toBordismB.carrier :=
    ψX.symm.trans (θ₀.trans ψY)
  have el₁ : ∀ x, θ (ψX (Sum.inl (ψA (Sum.inl x)))) = ψY (Sum.inl x) := fun x =>
    (congrArg (fun z => ψY (θ₀ z)) (ψX.symm_apply_apply _)).trans
      (congrArg (fun z => ψY (Sum.map id ψB (Equiv.sumAssoc _ _ _ (Sum.inl z))))
        (ψA.symm_apply_apply _))
  have el₂ : ∀ x, θ (ψX (Sum.inl (ψA (Sum.inr x)))) = ψY (Sum.inr (ψB (Sum.inl x))) := fun x =>
    (congrArg (fun z => ψY (θ₀ z)) (ψX.symm_apply_apply _)).trans
      (congrArg (fun z => ψY (Sum.map id ψB (Equiv.sumAssoc _ _ _ (Sum.inl z))))
        (ψA.symm_apply_apply _))
  have el₃ : ∀ x, θ (ψX (Sum.inr x)) = ψY (Sum.inr (ψB (Sum.inr x))) := fun x =>
    congrArg (fun z => ψY (θ₀ z)) (ψX.symm_apply_apply _)
  have hθ : IsBordismEquiv X.toBordismB Y'.toBordismB θ := by
    obtain ⟨δA, hδA, hoA⟩ := hψA.2.2
    obtain ⟨δX, hδX, hoX⟩ := hψX.2.2
    obtain ⟨δB, hδB, hoB⟩ := hψB.2.2
    obtain ⟨δY, hδY, hoY⟩ := hψY.2.2
    have ho : (A.toBordismB.sum W₃.toBordismB).orientation.Preserves
        (W₁.toBordismB.sum B.toBordismB).orientation θ₀ := by
      have h₁ : (A.toBordismB.sum W₃.toBordismB).orientation.Preserves
          ((W₁.toBordismB.sum W₂.toBordismB).sum W₃.toBordismB).orientation
          (Diffeomorph.sumCongr ψA.symm
            (Diffeomorph.refl (𝓡∂ (2 + 1)) W₃.toBordismB.carrier ∞)) :=
        Manifold.Orientation.Preserves.sumMap hψA.1.diffeomorph_symm
          (fun x => W₃.toBordismB.orientation.preservesAt_id x)
      have h₃ : (W₁.toBordismB.sum (W₂.toBordismB.sum W₃.toBordismB)).orientation.Preserves
          (W₁.toBordismB.sum B.toBordismB).orientation
          (Diffeomorph.sumCongr (Diffeomorph.refl (𝓡∂ (2 + 1)) W₁.toBordismB.carrier ∞) ψB) :=
        Manifold.Orientation.Preserves.sumMap
          (fun x => W₁.toBordismB.orientation.preservesAt_id x) hψB.1
      exact h₁.diffeomorph_trans ((preserves_sumAssocBordism _ _ _).diffeomorph_trans h₃)
    refine ⟨(hψX.1.diffeomorph_symm).diffeomorph_trans (ho.diffeomorph_trans hψY.1),
      ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩,
      ⟨min (min δA δX) (min δB δY), lt_min (lt_min hδA hδX) (lt_min hδB hδY), ?_⟩⟩
    rintro ⟨t, (s | s) | s⟩ hp <;> simp only [lt_min_iff] at hp <;>
      refine Eq.trans ?_ (congrArg (fun z => Y.toBordismB.outCollar (t, z)) (hfa _)).symm
    · refine ((congrArg θ (hoX (t, Sum.inl (Sum.inl s)) hp.1.2).symm).trans ?_).trans
        (hoY (t, Sum.inl s) hp.2.2)
      exact (congrArg (fun z => θ (ψX (Sum.inl z))) (hoA (t, Sum.inl s) hp.1.1).symm).trans (el₁ _)
    · refine ((congrArg θ (hoX (t, Sum.inl (Sum.inr s)) hp.1.2).symm).trans ?_).trans
        (hoY (t, Sum.inr (Sum.inl s)) hp.2.2)
      exact ((congrArg (fun z => θ (ψX (Sum.inl z))) (hoA (t, Sum.inr s) hp.1.1).symm).trans
        (el₂ _)).trans (congrArg (fun z => ψY (Sum.inr z)) (hoB (t, Sum.inl s) hp.2.1))
    · refine ((congrArg θ (hoX (t, Sum.inr s) hp.1.2).symm).trans ?_).trans
        (hoY (t, Sum.inr (Sum.inr s)) hp.2.2)
      exact (el₃ _).trans (congrArg (fun z => ψY (Sum.inr z)) (hoB (t, Sum.inr s) hp.2.1))
  -- the figures
  have dθ : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) θ := θ.mdifferentiable (by simp)
  have dAl : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (ψA ∘ Sum.inl) := fun z =>
    (Manifold.mdifferentiableAt_comp_inl ψA _).2 (ψA.mdifferentiable (by simp) _)
  have dAr : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (ψA ∘ Sum.inr) := fun z =>
    (Manifold.mdifferentiableAt_comp_inr ψA _).2 (ψA.mdifferentiable (by simp) _)
  have dXl : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (ψX ∘ Sum.inl) := fun z =>
    (Manifold.mdifferentiableAt_comp_inl ψX _).2 (ψX.mdifferentiable (by simp) _)
  have dXr : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (ψX ∘ Sum.inr) := fun z =>
    (Manifold.mdifferentiableAt_comp_inr ψX _).2 (ψX.mdifferentiable (by simp) _)
  have dBl : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (ψB ∘ Sum.inl) := fun z =>
    (Manifold.mdifferentiableAt_comp_inl ψB _).2 (ψB.mdifferentiable (by simp) _)
  have dBr : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (ψB ∘ Sum.inr) := fun z =>
    (Manifold.mdifferentiableAt_comp_inr ψB _).2 (ψB.mdifferentiable (by simp) _)
  have dYr : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (ψY ∘ Sum.inr) := fun z =>
    (Manifold.mdifferentiableAt_comp_inr ψY _).2 (ψY.mdifferentiable (by simp) _)
  have e₁ : ((W₁.graph.figure.map (ψA ∘ Sum.inl)).map (ψX ∘ Sum.inl)).map θ =
      W₁.graph.figure.map (ψY ∘ Sum.inl) := by
    rw [ManifoldFigure.map_map _ _ _ (fun z _ => dAl _) (fun z _ => dXl _),
      ManifoldFigure.map_map _ _ _ (fun z _ => (dXl.comp dAl) _) (fun z _ => dθ _)]
    exact congrArg (fun j => W₁.graph.figure.map j) (funext el₁)
  have e₂ : ((W₂.graph.figure.map (ψA ∘ Sum.inr)).map (ψX ∘ Sum.inl)).map θ =
      (W₂.graph.figure.map (ψB ∘ Sum.inl)).map (ψY ∘ Sum.inr) := by
    rw [ManifoldFigure.map_map _ _ _ (fun z _ => dAr _) (fun z _ => dXl _),
      ManifoldFigure.map_map _ _ _ (fun z _ => (dXl.comp dAr) _) (fun z _ => dθ _),
      ManifoldFigure.map_map _ _ _ (fun z _ => dBl _) (fun z _ => dYr _)]
    exact congrArg (fun j => W₂.graph.figure.map j) (funext el₂)
  have e₃ : (W₃.graph.figure.map (ψX ∘ Sum.inr)).map θ =
      (W₃.graph.figure.map (ψB ∘ Sum.inr)).map (ψY ∘ Sum.inr) := by
    rw [ManifoldFigure.map_map _ _ _ (fun z _ => dXr _) (fun z _ => dθ _),
      ManifoldFigure.map_map _ _ _ (fun z _ => dBr _) (fun z _ => dYr _)]
    exact congrArg (fun j => W₃.graph.figure.map j) (funext el₃)
  have hfig : X.graph.figure.map θ = Y'.graph.figure := by
    refine Prod.ext ?_ ?_
    · have sX : (X.graph.figure.map θ).1 =
          ((A.graph.figure.map (ψX ∘ Sum.inl)).map θ).1 ∪
            ((W₃.graph.figure.map (ψX ∘ Sum.inr)).map θ).1 :=
        (congrArg (image _) hfX₁).trans (image_union _ _ _)
      have sA₀ : (A.graph.figure.map (ψX ∘ Sum.inl)).1 =
          ((W₁.graph.figure.map (ψA ∘ Sum.inl)).map (ψX ∘ Sum.inl)).1 ∪
            ((W₂.graph.figure.map (ψA ∘ Sum.inr)).map (ψX ∘ Sum.inl)).1 :=
        (congrArg (image _) hfA₁).trans (image_union _ _ _)
      have sA : ((A.graph.figure.map (ψX ∘ Sum.inl)).map θ).1 =
          (((W₁.graph.figure.map (ψA ∘ Sum.inl)).map (ψX ∘ Sum.inl)).map θ).1 ∪
            (((W₂.graph.figure.map (ψA ∘ Sum.inr)).map (ψX ∘ Sum.inl)).map θ).1 :=
        (congrArg (image _) sA₀).trans (image_union _ _ _)
      have sB : (B.graph.figure.map (ψY ∘ Sum.inr)).1 =
          ((W₂.graph.figure.map (ψB ∘ Sum.inl)).map (ψY ∘ Sum.inr)).1 ∪
            ((W₃.graph.figure.map (ψB ∘ Sum.inr)).map (ψY ∘ Sum.inr)).1 :=
        (congrArg (image _) hfB₁).trans (image_union _ _ _)
      rw [sX, sA, e₁, e₂, e₃, union_assoc]
      exact (congrArg₂ (· ∪ ·) rfl sB.symm).trans hfY₁.symm
    · have sX : (X.graph.figure.map θ).2 =
          ((A.graph.figure.map (ψX ∘ Sum.inl)).map θ).2 ∪
            ((W₃.graph.figure.map (ψX ∘ Sum.inr)).map θ).2 :=
        (congrArg (image _) hfX₂).trans (image_union _ _ _)
      have sA₀ : (A.graph.figure.map (ψX ∘ Sum.inl)).2 =
          ((W₁.graph.figure.map (ψA ∘ Sum.inl)).map (ψX ∘ Sum.inl)).2 ∪
            ((W₂.graph.figure.map (ψA ∘ Sum.inr)).map (ψX ∘ Sum.inl)).2 :=
        (congrArg (image _) hfA₂).trans (image_union _ _ _)
      have sA : ((A.graph.figure.map (ψX ∘ Sum.inl)).map θ).2 =
          (((W₁.graph.figure.map (ψA ∘ Sum.inl)).map (ψX ∘ Sum.inl)).map θ).2 ∪
            (((W₂.graph.figure.map (ψA ∘ Sum.inr)).map (ψX ∘ Sum.inl)).map θ).2 :=
        (congrArg (image _) sA₀).trans (image_union _ _ _)
      have sB : (B.graph.figure.map (ψY ∘ Sum.inr)).2 =
          ((W₂.graph.figure.map (ψB ∘ Sum.inl)).map (ψY ∘ Sum.inr)).2 ∪
            ((W₃.graph.figure.map (ψB ∘ Sum.inr)).map (ψY ∘ Sum.inr)).2 :=
        (congrArg (image _) hfB₂).trans (image_union _ _ _)
      rw [sX, sA, e₁, e₂, e₃, union_assoc]
      exact (congrArg₂ (· ∪ ·) rfl sB.symm).trans hfY₂.symm
  -- the classes
  have hs := image_support_of_isSame hθ (ManifoldFigure.IsSame.of_eq hfig)
  have hK : ∀ w : ↥(X.graph.support)ᶜ, θ w ∈ (Y'.graph.support)ᶜ := fun w hw' => by
    rw [← hs] at hw'
    obtain ⟨a, ha, hae⟩ := hw'
    exact w.2 (θ.injective hae ▸ ha)
  let Q : C(↥(X.graph.support)ᶜ, ↥(Y'.graph.support)ᶜ) :=
    ⟨fun w => ⟨θ w, hK w⟩, (θ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hQ : MapsTo Q X.graph.basePoints Y'.graph.basePoints := by
    rintro w (⟨y, hy, hyw⟩ | ⟨y, hy, hyw⟩)
    · exact Or.inl ⟨y, hy, (hθ.apply_inEnd y).symm.trans (congrArg θ hyw)⟩
    · exact Or.inr ⟨y, hy, (hθ.apply_outEnd y).symm.trans (congrArg θ hyw)⟩
  refine ⟨θ, hθ, ManifoldFigure.IsSame.of_eq hfig, ⟨Q, hQ, fun _ => rfl, ?_⟩,
    show X.weight = Y.weight by rw [hwX, hwA, hwY, hwB, add_assoc]⟩
  refine sub_eq_zero.1 (eq_zero_of_map_inl_inr hψX hfX₁ hfX₂ hvA hv₃ hκA hκ₃ _
    (eq_zero_of_map_inl_inr hψA hfA₁ hfA₂ hv₁ hv₂ hι₁ hι₂ _ ?_ ?_) ?_)
  · have e : (Q.comp κA).comp ι₁ = Q₁ := ContinuousMap.ext fun x => Subtype.ext <| by
      show θ (κA (ι₁ x) : X.toBordismB.carrier) = (Q₁ x).1
      rw [hvA, hv₁, hQv₁]
      exact el₁ x.1
    rw [map_sub, map_sub, sub_eq_zero, hcA, hc₁,
      relativeCohomology.map_map ℤ _ 1 Q κA hQ hκA _ (hQ.comp hκA),
      relativeCohomology.map_map ℤ _ 1 (Q.comp κA) ι₁ (hQ.comp hκA) hι₁ _
        ((hQ.comp hκA).comp hι₁)]
    exact (LinearMap.congr_fun (relativeCohomology.map_congr ℤ _ 1 _ hQ₁ e) _).trans hq₁
  · have e : (Q.comp κA).comp ι₂ = Q₂ := ContinuousMap.ext fun x => Subtype.ext <| by
      show θ (κA (ι₂ x) : X.toBordismB.carrier) = (Q₂ x).1
      rw [hvA, hv₂, hQv₂]
      exact el₂ x.1
    rw [map_sub, map_sub, sub_eq_zero, hcA, hc₂,
      relativeCohomology.map_map ℤ _ 1 Q κA hQ hκA _ (hQ.comp hκA),
      relativeCohomology.map_map ℤ _ 1 (Q.comp κA) ι₂ (hQ.comp hκA) hι₂ _
        ((hQ.comp hκA).comp hι₂)]
    exact (LinearMap.congr_fun (relativeCohomology.map_congr ℤ _ 1 _ hQ₂ e) _).trans hq₂
  · have e : Q.comp κ₃ = Q₃ := ContinuousMap.ext fun x => Subtype.ext <| by
      show θ (κ₃ x : X.toBordismB.carrier) = (Q₃ x).1
      rw [hv₃, hQv₃]
      exact el₃ x.1
    rw [map_sub, sub_eq_zero, hc₃,
      relativeCohomology.map_map ℤ _ 1 Q κ₃ hQ hκ₃ _ (hQ.comp hκ₃)]
    exact (LinearMap.congr_fun (relativeCohomology.map_congr ℤ _ 1 _ hQ₃ e) _).trans hq₃

end CGP.DecoratedCobordism

end
