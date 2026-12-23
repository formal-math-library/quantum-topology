import Canon.Lemmas.Bordism.HalationCoorientation

/-!
# Local diffeomorphisms of halations

A local diffeomorphism between the ambient manifolds of two halations that extends one of the
embedded manifolds acts on the normal spaces. Such maps that respect the coorientations compose and
can be inverted locally.

## Main definitions

* `CarriesNormal`: a linear map of ambient tangent spaces respects the coorientations.
* `IsHaloMapAt`: a partial map is a local diffeomorphism of halations near a point.
-/

open CategoryTheory Set Topology Manifold Module TopologicalSpace SmoothManifoldCat
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas

section Embeddings

variable {X X' Y Y' : SmoothManifoldCat}

/-- Isomorphisms of the tangent spaces that commute with the derivatives of two embeddings induce an
isomorphism of the normal spaces. -/
theorem exists_normalEquiv (e : X.InteriorEmbedding Y) (e' : X'.InteriorEmbedding Y') (x : X.M)
    (x' : X'.M) (C : X.E ≃L[ℝ] X'.E) (D : Y.E ≃L[ℝ] Y'.E)
    (h : (mfderiv X'.I Y'.I e'.toFun x' : X'.E →L[ℝ] Y'.E).comp (C : X.E →L[ℝ] X'.E) =
      (D : Y.E →L[ℝ] Y'.E).comp (mfderiv X.I Y.I e.toFun x)) :
    ∃ Q : e.normalSpace x ≃ₗ[ℝ] e'.normalSpace x', ∀ v : TangentSpace Y.I (e.toFun x),
      Q (Submodule.Quotient.mk v) =
        Submodule.Quotient.mk (D v : TangentSpace Y'.I (e'.toFun x')) := by
  refine ⟨Submodule.Quotient.equiv _ _
    (D.toLinearEquiv : TangentSpace Y.I (e.toFun x) ≃ₗ[ℝ] TangentSpace Y'.I (e'.toFun x')) ?_,
    fun v => rfl⟩
  ext w
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨C u, DFunLike.congr_fun h u⟩
  · rintro ⟨u, rfl⟩
    refine ⟨_, ⟨C.symm u, rfl⟩, (DFunLike.congr_fun h (C.symm u)).symm.trans ?_⟩
    exact congrArg (mfderiv X'.I Y'.I e'.toFun x' : X'.E →L[ℝ] Y'.E) (C.apply_symm_apply u)

/-- A local diffeomorphism of neighbourhoods over a local diffeomorphism of the embedded manifolds
induces an isomorphism of the normal spaces. -/
theorem exists_normalEquiv_of_piece {e : X.InteriorEmbedding Y} {e' : X'.InteriorEmbedding Y'}
    {U : e.NbhdIndex} (κ : Y.ofOpens U.1 ⟶ Y') (j : X ⟶ X') {x : X.M}
    (hj : IsLocalDiffeomorphAt X.I X'.I ∞ j.1 x)
    (hκ : IsLocalDiffeomorphAt Y.I Y'.I ∞ (κ.1 : U.1 → Y'.M) ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩)
    (hκj : ∀ x, κ.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ = e'.toFun (j.1 x)) :
    ∃ Q : e.normalSpace x ≃ₗ[ℝ] e'.normalSpace (j.1 x), ∀ v : TangentSpace Y.I (e.toFun x),
      Q (Submodule.Quotient.mk v) = Submodule.Quotient.mk
        ((mfderiv Y.I Y'.I κ.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ : Y.E →L[ℝ] Y'.E) v :
          TangentSpace Y'.I (e'.toFun (j.1 x))) := by
  let C : X.E ≃L[ℝ] X'.E := hj.mfderivToContinuousLinearEquiv (by simp)
  let D : Y.E ≃L[ℝ] Y'.E := hκ.mfderivToContinuousLinearEquiv (by simp)
  refine exists_normalEquiv e e' x (j.1 x) C D ?_
  have h₁ := mfderiv_comp (I := X.I) (I' := X'.I) (I'' := Y'.I) x
    (InteriorEmbedding.mdifferentiableAt_hom e'.toHom (j.1 x))
    (InteriorEmbedding.mdifferentiableAt_hom j x)
  have h₂ := mfderiv_comp (I := X.I) (I' := Y.I) (I'' := Y'.I) x
    (InteriorEmbedding.mdifferentiableAt_hom κ ((e.corestrict U).1 x))
    (InteriorEmbedding.mdifferentiableAt_hom (e.corestrict U) x)
  have h₃ : κ.1 ∘ (e.corestrict U).1 = e'.toHom.1 ∘ j.1 := funext hκj
  have h₄ := InteriorEmbedding.mfderiv_subtype_val_comp (e.corestrict U) x
  rw [h₃, ← h₄, h₁] at h₂
  exact h₂

/-- A continuous frame along an embedded manifold is carried over to an open and closed piece of
another one, and is continued by zero. -/
theorem exists_frame_of_piece {e : X.InteriorEmbedding Y} (c : e.Coorientation)
    {e' : X'.InteriorEmbedding Y'} {U : e.NbhdIndex} (κ : Y.ofOpens U.1 ⟶ Y') {j : X.M → X'.M}
    (hj : IsOpenEmbedding j) (hj' : IsClosed (range j))
    (hκ : ∀ x, κ.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ = e'.toFun (j x)) (hc : e.codim = e'.codim)
    (Q : ∀ x, e.normalSpace x ≃ₗ[ℝ] e'.normalSpace (j x))
    (hQ : ∀ x (v : TangentSpace Y.I (e.toFun x)), Q x (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk ((mfderiv Y.I Y'.I κ.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ :
        Y.E →L[ℝ] Y'.E) v : TangentSpace Y'.I (e'.toFun (j x))))
    {o : ∀ x, Orientation ℝ (e'.normalSpace x) (Fin e'.codim)}
    (ho : ∀ x, o (j x) = Orientation.reindex ℝ _ (finCongr hc)
      (Orientation.map _ (Q x) (c.orientation x))) (x₀ : X.M) :
    ∃ V ∈ 𝓝 (j x₀), ∃ v : Fin e'.codim → X'.M → TangentBundle Y'.I Y'.M,
      (∀ i, Continuous (v i)) ∧ (∀ i x, (v i x).proj = e'.toFun x) ∧ ∀ x ∈ V,
        ∃ b : Basis (Fin e'.codim) ℝ (e'.normalSpace x),
          (∀ i, b i = Submodule.Quotient.mk (v i x).2) ∧ b.orientation = o x := by
  obtain ⟨V, hV, v, hv, hproj, hb⟩ := c.exists_frame x₀
  let s : Fin e'.codim → X.M → Y'.E := fun i x =>
    (mfderiv Y.I Y'.I κ.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ : Y.E →L[ℝ] Y'.E)
      (v (Fin.cast hc.symm i) x).2
  let t : Fin e'.codim → X'.M → Y'.E := fun i => Function.extend j (s i) 0
  have ht : ∀ i x, t i (j x) = s i x := fun i => hj.injective.extend_apply (s i) 0
  refine ⟨j '' V, hj.isOpenMap.image_mem_nhds hV, fun i x => ⟨e'.toFun x, t i x⟩, fun i => ?_,
    fun _ _ => rfl, ?_⟩
  · refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : p ∈ range j
    · obtain ⟨x, rfl⟩ := hp
      refine hj.continuousAt_iff.1 (Continuous.continuousAt ?_)
      let := (Y.ofOpens U.1).chartedSpace
      have := (Y.ofOpens U.1).isManifold
      let w : X.M → Y.E := fun x => (v (Fin.cast hc.symm i) x).2
      have hw : Continuous fun x => (⟨e.toFun x, w x⟩ : TangentBundle Y.I Y.M) :=
        (hv (Fin.cast hc.symm i)).congr fun x =>
          congrArg (fun p => (⟨p, w x⟩ : TangentBundle Y.I Y.M)) (hproj _ x)
      have hcont : Continuous fun x =>
          (⟨⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩, w x⟩ : TangentBundle Y.I U.1) :=
        InteriorEmbedding.continuous_tangentBundle_opens U.1
          (e.isSmoothEmbedding.contMDiff.continuous.subtype_mk _) hw
      refine ((κ.2.continuous_tangentMap (by simp)).comp hcont).congr fun x => ?_
      exact (congrArg (fun p => (⟨p, s i x⟩ : TangentBundle Y'.I Y'.M)) (hκ x)).trans
        (congrArg (fun u => (⟨e'.toFun (j x), u⟩ : TangentBundle Y'.I Y'.M)) (ht i x).symm)
    · have h₀ : Continuous fun p => (⟨e'.toFun p, 0⟩ : TangentBundle Y'.I Y'.M) :=
        (Bundle.Trivialization.continuous_zeroSection ℝ (F := Y'.E)
          (E := TangentSpace Y'.I (M := Y'.M))).comp
          e'.isSmoothEmbedding.isEmbedding.continuous
      refine h₀.continuousAt.congr ?_
      filter_upwards [hj'.isOpen_compl.mem_nhds hp] with q hq
      exact congrArg (fun u => (⟨e'.toFun q, u⟩ : TangentBundle Y'.I Y'.M))
        (Function.extend_apply' (s i) (0 : X'.M → Y'.E) q hq).symm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨b, hbv, hbo⟩ := hb x hx
    refine ⟨(b.map (Q x)).reindex (finCongr hc), fun i => ?_, ?_⟩
    · rw [Basis.reindex_apply, Basis.map_apply, hbv]
      exact (hQ x _).trans
        (congrArg Submodule.Quotient.mk (ht i x).symm)
    · rw [Basis.orientation_reindex, Basis.orientation_map, hbo, ho]

end Embeddings

variable {X X' X'' : SmoothManifoldCat} {k : ℕ} {h : X.CoorientedHalation k}
  {h' : X'.CoorientedHalation k} {h'' : X''.CoorientedHalation k} {x : X.M} {x' : X'.M}
  {x'' : X''.M}

/-- Transport of an orientation along two isomorphisms is transport along the composite. -/
theorem reindex_map_trans {N₁ N₂ N₃ ι₁ ι₂ ι₃ : Type*} [AddCommGroup N₁] [Module ℝ N₁]
    [AddCommGroup N₂] [Module ℝ N₂] [AddCommGroup N₃] [Module ℝ N₃] (e₁ : ι₁ ≃ ι₂) (e₂ : ι₂ ≃ ι₃)
    (Q₁ : N₁ ≃ₗ[ℝ] N₂) (Q₂ : N₂ ≃ₗ[ℝ] N₃) (o : Orientation ℝ N₁ ι₁) :
    Orientation.reindex ℝ N₃ (e₁.trans e₂) (Orientation.map ι₁ (Q₁.trans Q₂) o) =
      Orientation.reindex ℝ N₃ e₂ (Orientation.map ι₂ Q₂
        (Orientation.reindex ℝ N₂ e₁ (Orientation.map ι₁ Q₁ o))) := by
  induction o using Module.Ray.ind with | h g hg => rfl

/-- Derivatives at equal points are equal. -/
theorem mfderiv_congr_base {Y Y' : SmoothManifoldCat} (g : Y.M → Y'.M) {p q : Y.M} (hpq : p = q) :
    (mfderiv Y.I Y'.I g p : Y.E →L[ℝ] Y'.E) = mfderiv Y.I Y'.I g q := by
  subst hpq
  rfl

/-- The linear map `D` of the ambient tangent spaces induces an isomorphism of the normal spaces of
two halations at `x` and `x'` which respects their coorientations. -/
def CarriesNormal (h : X.CoorientedHalation k) (h' : X'.CoorientedHalation k) (x : X.M) (x' : X'.M)
    (D : h.Y.E →L[ℝ] h'.Y.E) : Prop :=
  ∃ (hc : h.emb.codim = h'.emb.codim) (Q : h.emb.normalSpace x ≃ₗ[ℝ] h'.emb.normalSpace x'),
    (∀ v : TangentSpace h.Y.I (h.emb.toFun x), Q (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (D v : TangentSpace h'.Y.I (h'.emb.toFun x'))) ∧
    Orientation.reindex ℝ _ (finCongr hc) (Orientation.map _ Q (h.coorientation.orientation x)) =
      h'.coorientation.orientation x'

/-- The identity respects coorientations. -/
theorem CarriesNormal.refl (h : X.CoorientedHalation k) (x : X.M) :
    CarriesNormal h h x x (.id ℝ h.Y.E) :=
  ⟨rfl, .refl ℝ _, fun _ => rfl, by simp⟩

/-- Composites of linear maps that respect coorientations respect them. -/
theorem CarriesNormal.trans {D : h.Y.E →L[ℝ] h'.Y.E} {D' : h'.Y.E →L[ℝ] h''.Y.E}
    (hD : CarriesNormal h h' x x' D) (hD' : CarriesNormal h' h'' x' x'' D') :
    CarriesNormal h h'' x x'' (D'.comp D) := by
  obtain ⟨hc, Q, hQ, ho⟩ := hD
  obtain ⟨hc', Q', hQ', ho'⟩ := hD'
  refine ⟨hc.trans hc', Q.trans Q', fun v => ?_, ?_⟩
  · rw [LinearEquiv.trans_apply, hQ]
    exact hQ' _
  · rw [← ho', ← ho]
    exact reindex_map_trans (finCongr hc) (finCongr hc') Q Q' _

/-- An inverse of a linear map that respects coorientations respects them. -/
theorem CarriesNormal.symm {D : h.Y.E →L[ℝ] h'.Y.E} {D' : h'.Y.E →L[ℝ] h.Y.E}
    (hD : CarriesNormal h h' x x' D) (hDD : D.comp D' = .id ℝ h'.Y.E) :
    CarriesNormal h' h x' x D' := by
  obtain ⟨hc, Q, hQ, ho⟩ := hD
  refine ⟨hc.symm, Q.symm, fun v => Q.symm_apply_eq.2 ?_, ?_⟩
  · exact ((hQ _).trans (congrArg Submodule.Quotient.mk (DFunLike.congr_fun hDD v))).symm
  · rw [← ho]
    refine (reindex_map_trans (finCongr hc) (finCongr hc).symm Q Q.symm _).symm.trans ?_
    rw [LinearEquiv.self_trans_symm, Equiv.self_trans_symm, Orientation.map_refl,
      Orientation.reindex_refl]
    rfl

/-- Near the image of `x`, the partial map `F` is a local diffeomorphism of halations which sends
that point to the image of `x'` and respects the coorientations. -/
def IsHaloMapAt (h : X.CoorientedHalation k) (h' : X'.CoorientedHalation k)
    (F : Option h.Y.M → Option h'.Y.M) (x : X.M) (x' : X'.M) : Prop :=
  ∃ g : h.Y.M → h'.Y.M, IsLocalDiffeomorphAt h.Y.I h'.Y.I ∞ g (h.emb.toFun x) ∧
    g (h.emb.toFun x) = h'.emb.toFun x' ∧
    (∀ᶠ y in 𝓝 (h.emb.toFun x), F (some y) = some (g y)) ∧
    CarriesNormal h h' x x' (mfderiv h.Y.I h'.Y.I g (h.emb.toFun x))

namespace IsHaloMapAt

variable {F F' : Option h.Y.M → Option h'.Y.M} {G : Option h'.Y.M → Option h''.Y.M}

/-- The identity is a local diffeomorphism of halations. -/
theorem refl (h : X.CoorientedHalation k) (x : X.M) : IsHaloMapAt h h id x x :=
  ⟨id, (Diffeomorph.refl h.Y.I h.Y.M ∞).isLocalDiffeomorph _, rfl, .of_forall fun _ => rfl,
    mfderiv_id (I := h.Y.I) (M := h.Y.M) ▸ CarriesNormal.refl h x⟩

/-- Being a local diffeomorphism of halations depends on the germ alone. -/
theorem congr (hF : IsHaloMapAt h h' F x x')
    (hFF' : ∀ᶠ y in 𝓝 (h.emb.toFun x), F (some y) = F' (some y)) : IsHaloMapAt h h' F' x x' := by
  obtain ⟨g, hg, hx, hFg, hn⟩ := hF
  exact ⟨g, hg, hx, (hFF'.and hFg).mono fun y hy => hy.1.symm.trans hy.2, hn⟩

/-- A local diffeomorphism of halations extends the map of the embedded manifolds. -/
theorem apply_emb (hF : IsHaloMapAt h h' F x x') :
    F (some (h.emb.toFun x)) = some (h'.emb.toFun x') := by
  obtain ⟨g, -, hx, hFg, -⟩ := hF
  exact hFg.self_of_nhds.trans (congrArg some hx)

/-- What holds near the image of `x'` holds at the values of `F` near the image of `x`. -/
theorem eventually (hF : IsHaloMapAt h h' F x x') {P : h'.Y.M → Prop}
    (hP : ∀ᶠ z in 𝓝 (h'.emb.toFun x'), P z) :
    ∀ᶠ y in 𝓝 (h.emb.toFun x), ∃ z, F (some y) = some z ∧ P z := by
  obtain ⟨g, hg, hx, hFg, -⟩ := hF
  filter_upwards [hFg, hg.contMDiffAt.continuousAt.eventually (hx ▸ hP)] with y hy hP
  exact ⟨_, hy, hP⟩

/-- Local diffeomorphisms of halations compose. -/
theorem comp (hF : IsHaloMapAt h h' F x x') (hG : IsHaloMapAt h' h'' G x' x'') :
    IsHaloMapAt h h'' (G ∘ F) x x'' := by
  obtain ⟨g, hg, hx, hFg, hn⟩ := hF
  obtain ⟨g', hg', hx', hGg, hn'⟩ := hG
  refine ⟨g' ∘ g, hg.comp h''.Y.I h''.Y.M (hx ▸ hg'), (congrArg g' hx).trans hx', ?_, ?_⟩
  · filter_upwards [hFg, hg.contMDiffAt.continuousAt.eventually (hx ▸ hGg)] with y hy hy'
    rw [Function.comp_apply, hy, hy', Function.comp_apply]
  · rw [mfderiv_comp_of_eq (hg'.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp)) hx]
    exact hn.trans (mfderiv_congr_base g' hx ▸ hn')

/-- A partial map that undoes `F` near the image of `x` is a local diffeomorphism of halations
too. -/
theorem symm (hF : IsHaloMapAt h h' F x x') {G : Option h'.Y.M → Option h.Y.M}
    (hG : ∀ᶠ y in 𝓝 (h.emb.toFun x), G (F (some y)) = some y) : IsHaloMapAt h' h G x' x := by
  obtain ⟨g, hg, hx, hFg, hn⟩ := hF
  have hgx : hg.localInverse (h'.emb.toFun x') = h.emb.toFun x :=
    hx ▸ hg.localInverse_left_inv hg.localInverse_mem_target
  have hgg : ∀ᶠ z in 𝓝 (h'.emb.toFun x'), g (hg.localInverse z) = z :=
    hx ▸ hg.localInverse_eventuallyEq_right
  have hi : IsLocalDiffeomorphAt h'.Y.I h.Y.I ∞ hg.localInverse (h'.emb.toFun x') :=
    hx ▸ hg.localInverse_isLocalDiffeomorphAt
  refine ⟨hg.localInverse, hi, hgx, ?_, hn.symm ?_⟩
  · filter_upwards [hgg, hi.contMDiffAt.continuousAt.eventually (hgx ▸ (hFg.and hG))] with z hz hz'
    rw [← hz'.2, hz'.1, hz]
  · rw [← mfderiv_congr_base g hgx]
    refine (mfderiv_comp _ (by rw [hgx]; exact hg.mdifferentiableAt (by simp))
      (hi.mdifferentiableAt (by simp))).symm.trans ?_
    exact (Filter.EventuallyEq.mfderiv_eq hgg).trans mfderiv_id

end IsHaloMapAt

end AdditionalLemmas
