import Canon.Lemmas.Bordism.HalationGerm
import Canon.Lemmas.Manifold.Orientation.Opens
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Coorientations are carried along isomorphisms of halations

A smooth map `g` between neighbourhoods of `X` in `Y` and in `Y'` that restricts on `X` to the
second embedding, and whose derivative at the points of `X` is invertible, induces linear
isomorphisms of the normal spaces. Every coorientation of the first embedding is carried by `g`
to exactly one coorientation of the second: the orientations of the normal spaces are transported
by these isomorphisms, and a continuous frame of vector fields along `X` is transported by the
derivative of `g`.
-/

open CategoryTheory Limits Opposite Manifold Module TopologicalSpace
open scoped ContDiff Topology

noncomputable section

namespace SmoothManifoldCat.InteriorEmbedding

variable {X Y Y' : SmoothManifoldCat}

/-- A field of tangent vectors of `Y` along a continuous map into an open subset `U` that is
continuous into the tangent bundle of `Y` is continuous into the tangent bundle of `U`. -/
theorem continuous_tangentBundle_opens {T : Type*} [TopologicalSpace T] (U : Opens Y.M)
    {p : T → U} {w : T → Y.E} (hp : Continuous p)
    (hw : Continuous fun t => (⟨(p t : Y.M), w t⟩ : TangentBundle Y.I Y.M)) :
    Continuous fun t => (⟨p t, w t⟩ : TangentBundle Y.I U) := by
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  refine (FiberBundle.continuousAt_totalSpace Y.E _).2 ⟨hp.continuousAt, ?_⟩
  have h := ((FiberBundle.continuousAt_totalSpace Y.E _).1 (hw.continuousAt (x := t₀))).2
  refine h.congr (Filter.Eventually.of_forall fun t => ?_)
  exact (DFunLike.congr_fun (Manifold.tangentCoordChange_opens U (p t) (p t₀)) (w t)).symm

variable {e : X.InteriorEmbedding Y} {e' : X.InteriorEmbedding Y'}

/-- The isomorphism between the normal spaces at `x` of two embeddings of `X` induced by an
invertible linear map of the ambient tangent spaces that takes the derivative of the first
embedding to that of the second. -/
def normalEquiv (x : X.M) (D : Y.E →L[ℝ] Y'.E) (D' : Y'.E →L[ℝ] Y.E)
    (h₁ : D'.comp D = ContinuousLinearMap.id ℝ Y.E)
    (h₂ : D.comp D' = ContinuousLinearMap.id ℝ Y'.E)
    (hD : D.comp (mfderiv X.I Y.I e.toFun x : X.E →L[ℝ] Y.E) = mfderiv X.I Y'.I e'.toFun x) :
    e.normalSpace x ≃ₗ[ℝ] e'.normalSpace x :=
  Submodule.Quotient.equiv _ _
    (LinearEquiv.ofLinearMap (D : Y.E →ₗ[ℝ] Y'.E) (D' : Y'.E →ₗ[ℝ] Y.E)
      (LinearMap.ext fun v => DFunLike.congr_fun h₂ v)
      (LinearMap.ext fun v => DFunLike.congr_fun h₁ v) :
      TangentSpace Y.I (e.toFun x) ≃ₗ[ℝ] TangentSpace Y'.I (e'.toFun x))
    (by
      rw [← LinearMap.range_comp]
      exact congrArg (fun A : X.E →L[ℝ] Y'.E => LinearMap.range (A : X.E →ₗ[ℝ] Y'.E)) hD)

theorem normalEquiv_mk (x : X.M) (D : Y.E →L[ℝ] Y'.E) (D' : Y'.E →L[ℝ] Y.E)
    (h₁ : D'.comp D = ContinuousLinearMap.id ℝ Y.E)
    (h₂ : D.comp D' = ContinuousLinearMap.id ℝ Y'.E)
    (hD : D.comp (mfderiv X.I Y.I e.toFun x : X.E →L[ℝ] Y.E) = mfderiv X.I Y'.I e'.toFun x)
    (v : TangentSpace Y.I (e.toFun x)) :
    normalEquiv x D D' h₁ h₂ hD (Submodule.Quotient.mk v) = Submodule.Quotient.mk (D v) := by
  rw [normalEquiv, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply]
  rfl

/-- A smooth map between neighbourhoods of `X` that restricts on `X` to the second embedding and
has an invertible derivative at the points of `X` carries every coorientation of the first
embedding to a coorientation of the second. -/
theorem exists_carriesCoorientation {U : e.NbhdIndex} {g : Y.ofOpens U.1 ⟶ Y'}
    (hg : ∀ x, g.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ = e'.toFun x)
    {U' : e'.NbhdIndex} {g' : Y'.ofOpens U'.1 ⟶ Y}
    (h₁ : ∀ x, (mfderiv Y'.I Y.I g'.1 ⟨e'.toFun x, U'.2.1 ⟨x, rfl⟩⟩ : Y'.E →L[ℝ] Y.E).comp
      (mfderiv Y.I Y'.I g.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ : Y.E →L[ℝ] Y'.E) =
      ContinuousLinearMap.id ℝ Y.E)
    (h₂ : ∀ x, (mfderiv Y.I Y'.I g.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ : Y.E →L[ℝ] Y'.E).comp
      (mfderiv Y'.I Y.I g'.1 ⟨e'.toFun x, U'.2.1 ⟨x, rfl⟩⟩ : Y'.E →L[ℝ] Y.E) =
      ContinuousLinearMap.id ℝ Y'.E)
    (c : e.Coorientation) : ∃ c' : e'.Coorientation, e.CarriesCoorientation e' U g c c' := by
  rcases isEmpty_or_nonempty X.M with hX | ⟨⟨x₁⟩⟩
  · exact ⟨⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩, fun x => isEmptyElim x⟩
  have hcodim : e.codim = e'.codim := codim_eq_of_comp_eq_id e e' _ _ (h₁ x₁) (h₂ x₁)
  have hD := fun x => mfderiv_comp_mfderiv_emb g hg x
  let Q : ∀ x, e.normalSpace x ≃ₗ[ℝ] e'.normalSpace x := fun x =>
    normalEquiv x _ _ (h₁ x) (h₂ x) (hD x)
  let o' : ∀ x, Orientation ℝ (e'.normalSpace x) (Fin e'.codim) := fun x =>
    Orientation.reindex ℝ _ (finCongr hcodim)
      (Orientation.map (Fin e.codim) (Q x) (c.orientation x))
  have key : ∀ x (b : Basis (Fin e.codim) ℝ (e.normalSpace x)),
      ((b.map (Q x)).reindex (finCongr hcodim)).orientation = o' x ↔
        b.orientation = c.orientation x := fun x b => by
    rw [Basis.orientation_reindex, Basis.orientation_map]
    exact (Equiv.apply_eq_iff_eq _).trans (Equiv.apply_eq_iff_eq _)
  refine ⟨⟨o', fun x₀ => ?_⟩, ?_⟩
  · obtain ⟨V, hV, v, hv, hproj, hb⟩ := c.exists_frame x₀
    refine ⟨V, hV, fun j x => ⟨e'.toFun x,
      (mfderiv Y.I Y'.I g.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ : Y.E →L[ℝ] Y'.E)
        (v (Fin.cast hcodim.symm j) x).2⟩, fun j => ?_, fun _ _ => rfl, fun x hx => ?_⟩
    · let := (Y.ofOpens U.1).chartedSpace
      have := (Y.ofOpens U.1).isManifold
      let w : X.M → Y.E := fun x => (v (Fin.cast hcodim.symm j) x).2
      have hw : Continuous fun x => (⟨e.toFun x, w x⟩ : TangentBundle Y.I Y.M) :=
        (hv (Fin.cast hcodim.symm j)).congr fun x =>
          congrArg (fun p => (⟨p, w x⟩ : TangentBundle Y.I Y.M)) (hproj _ x)
      have hcont : Continuous fun x =>
          (⟨⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩, w x⟩ : TangentBundle Y.I U.1) :=
        continuous_tangentBundle_opens U.1
          (e.isSmoothEmbedding.contMDiff.continuous.subtype_mk _) hw
      refine ((g.2.continuous_tangentMap (by simp)).comp hcont).congr fun x => ?_
      exact congrArg (fun p => (⟨p, (mfderiv Y.I Y'.I g.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ :
        Y.E →L[ℝ] Y'.E) (w x)⟩ : TangentBundle Y'.I Y'.M)) (hg x)
    · obtain ⟨b, hbv, hbo⟩ := hb x hx
      refine ⟨(b.map (Q x)).reindex (finCongr hcodim), fun j => ?_, (key x b).2 hbo⟩
      rw [Basis.reindex_apply, Basis.map_apply, hbv]
      exact normalEquiv_mk x _ _ (h₁ x) (h₂ x) (hD x) _
  · intro x b b' hbb'
    have hb' : b' = (b.map (Q x)).reindex (finCongr hcodim) := Basis.eq_of_apply_eq fun j => by
      obtain ⟨w, hw, hw'⟩ := hbb' (Fin.cast hcodim.symm j) j rfl
      rw [Basis.reindex_apply, Basis.map_apply, hw']
      exact ((congrArg (Q x) hw).trans (normalEquiv_mk x _ _ (h₁ x) (h₂ x) (hD x) w)).symm
    rw [hb']
    exact (key x b).symm

/-- A smooth map between neighbourhoods of `X` that restricts on `X` to the second embedding and
has an invertible derivative at the points of `X` carries a coorientation of the first embedding
to at most one coorientation of the second. -/
theorem CarriesCoorientation.unique {U : e.NbhdIndex} {g : Y.ofOpens U.1 ⟶ Y'}
    (hg : ∀ x, g.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ = e'.toFun x)
    {U' : e'.NbhdIndex} {g' : Y'.ofOpens U'.1 ⟶ Y}
    (h₁ : ∀ x, (mfderiv Y'.I Y.I g'.1 ⟨e'.toFun x, U'.2.1 ⟨x, rfl⟩⟩ : Y'.E →L[ℝ] Y.E).comp
      (mfderiv Y.I Y'.I g.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ : Y.E →L[ℝ] Y'.E) =
      ContinuousLinearMap.id ℝ Y.E)
    (h₂ : ∀ x, (mfderiv Y.I Y'.I g.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ : Y.E →L[ℝ] Y'.E).comp
      (mfderiv Y'.I Y.I g'.1 ⟨e'.toFun x, U'.2.1 ⟨x, rfl⟩⟩ : Y'.E →L[ℝ] Y.E) =
      ContinuousLinearMap.id ℝ Y'.E)
    {c : e.Coorientation} {c' c'' : e'.Coorientation}
    (hc : e.CarriesCoorientation e' U g c c') (hc' : e.CarriesCoorientation e' U g c c'') :
    c' = c'' := by
  ext x
  obtain ⟨V, hV, v, -, -, hb⟩ := c.exists_frame x
  obtain ⟨b, -, hbo⟩ := hb x (mem_of_mem_nhds hV)
  obtain ⟨b', hb'⟩ := exists_basis_normalSpace x _ _ (h₁ x) (h₂ x)
    (mfderiv_comp_mfderiv_emb g hg x) b
  have hrel : ∀ (i : Fin e.codim) (j : Fin e'.codim), i.val = j.val →
      ∃ w : TangentSpace Y.I (e.toFun x), b i = Submodule.Quotient.mk w ∧
        b' j = Submodule.Quotient.mk
          (mfderiv Y.I Y'.I g.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ w) := fun i j hij => by
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (b i)
    exact ⟨w, hw.symm, hb' i j hij w hw.symm⟩
  exact ((hc x b b' hrel).1 hbo).symm.trans ((hc' x b b' hrel).1 hbo)

/-- Whether a coorientation is carried to another along a map of pro-manifolds of neighbourhoods
does not depend on the smooth map chosen to induce that map. -/
theorem IsInducedBy.carriesCoorientation_iff {ψ : e.nbhd ⟶ e'.nbhd} {U V : e.NbhdIndex}
    {g : Y.ofOpens U.1 ⟶ Y'} {g₂ : Y.ofOpens V.1 ⟶ Y'} (h : e.IsInducedBy e' ψ U g)
    (h₂ : e.IsInducedBy e' ψ V g₂) (c : e.Coorientation) (c' : e'.Coorientation) :
    e.CarriesCoorientation e' U g c c' ↔ e.CarriesCoorientation e' V g₂ c c' := by
  obtain ⟨W, hU, hV, heq⟩ := h.exists_eqOn h₂
  have hd : ∀ x, (mfderiv Y.I Y'.I g.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ : Y.E →L[ℝ] Y'.E) =
      mfderiv Y.I Y'.I g₂.1 ⟨e.toFun x, V.2.1 ⟨x, rfl⟩⟩ := fun x =>
    mfderiv_eq_of_eqOn hU hV g g₂ heq (e.toFun x) (W.2.1 ⟨x, rfl⟩)
  exact ⟨fun hc => hc.congr hd, fun hc => hc.congr fun x => (hd x).symm⟩

/-- A coorientation belongs to the halation and not to the embedding that presents it: an
isomorphism over `X` of the halations of two embeddings determines a one to one correspondence
between the coorientations of the first embedding and those of the second, under which `c`
corresponds to `c'` exactly when any smooth map inducing the isomorphism carries `c` to `c'`. -/
theorem exists_equiv_carriesCoorientation (χ : Under.mk e.toNbhd ≅ Under.mk e'.toNbhd) :
    ∃ φ : e.Coorientation ≃ e'.Coorientation, ∀ (U : e.NbhdIndex) (g : Y.ofOpens U.1 ⟶ Y'),
      e.IsInducedBy e' χ.hom.right U g →
        ∀ c c', e.CarriesCoorientation e' U g c c' ↔ φ c = c' := by
  obtain ⟨U₀, g₀, h⟩ := exists_isInducedBy (e := e) (e' := e') χ.hom.right
  obtain ⟨hg, U', g', h', h₁, h₂⟩ := exists_inverse_of_iso χ h
  have hg' : ∀ x, g'.1 ⟨e'.toFun x, U'.2.1 ⟨x, rfl⟩⟩ = e.toFun x :=
    fun x => h'.apply_emb (Under.w χ.inv) x
  choose F hF using fun c : e.Coorientation => exists_carriesCoorientation hg h₁ h₂ c
  choose G hG using fun c' : e'.Coorientation => exists_carriesCoorientation hg' h₂ h₁ c'
  have huniq : ∀ {c c'}, e.CarriesCoorientation e' U₀ g₀ c c' → F c = c' := fun hc =>
    CarriesCoorientation.unique hg h₁ h₂ (hF _) hc
  have huniq' : ∀ {c' c}, e'.CarriesCoorientation e U' g' c' c → G c' = c := fun hc =>
    CarriesCoorientation.unique hg' h₂ h₁ (hG _) hc
  refine ⟨⟨F, G, fun c => huniq' ((hF c).symm h₂), fun c' => huniq ((hG c').symm h₁)⟩,
    fun U g hUg c c' => (hUg.carriesCoorientation_iff h c c').trans
      ⟨fun hc => huniq hc, ?_⟩⟩
  rintro rfl
  exact hF c

end SmoothManifoldCat.InteriorEmbedding

end
