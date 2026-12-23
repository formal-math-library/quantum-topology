import Canon.Geometry.Manifold.Bordism.FramedHalo
import Canon.Geometry.Manifold.Bordism.Haloed.Witnesses.ScaledSquare

open Set Topology Manifold CategoryTheory Module TopologicalSpace
open scoped ContDiff

noncomputable section

namespace FramedHaloedBordism

namespace EmptyBordism

open SmoothManifoldCat TopologicalSpace

/-- A map out of an empty manifold is a smooth closed embedding. -/
theorem isSmoothClosedEmbedding_of_isEmpty {X Y : SmoothManifoldCat} [IsEmpty X.M]
    (f : X.M → Y.M) : Bordism.IsSmoothClosedEmbedding X.I Y.I f :=
  ⟨fun x => isEmptyElim x, ⟨(isSmoothEmbedding_of_isEmpty f).isEmbedding,
    by rw [range_eq_empty f]; exact isClosed_empty⟩, fun x => isEmptyElim x⟩

end EmptyBordism

section Framed

open SmoothManifoldCat SmoothManifoldCat.CoorientedHalation PointInterval EmptyBordism

/-- A continuous family of vectors at points of an open subset of a vector space is a continuous
family in its tangent bundle. -/
theorem continuous_vecFamily_opens {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Opens E) {Z : Type} [TopologicalSpace Z] (p : Z → U) (g : Z → E) (hp : Continuous p)
    (hg : Continuous g) : Continuous fun z => (⟨p z, g z⟩ : TangentBundle 𝓘(ℝ, E) U) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [FiberBundle.continuousAt_totalSpace]
  exact ⟨hp.continuousAt, hg.continuousAt.congr (Filter.Eventually.of_forall fun z =>
    (trivializationAt_opens_snd U (p z₀) (p z) (g z)).symm)⟩

end Framed

end FramedHaloedBordism

namespace FramedHaloedBordism.Plane

/-- The plane `ℝ²` as a smooth manifold. -/
abbrev planeCat : SmoothManifoldCat := ⟨ℝ × ℝ, ℝ × ℝ, 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟩

/-- The line `ℝ` as a smooth manifold. -/
abbrev lineCat : SmoothManifoldCat := ⟨ℝ, ℝ, 𝓘(ℝ, ℝ), ℝ⟩

/-- The tangent-bundle trivialisation of `ℝ²` reads a vector as itself. -/
theorem trivializationAt_snd (x₀ x v : ℝ × ℝ) :
    (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) x₀
      (⟨x, (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))).2 = v := by
  rw [TangentBundle.trivializationAt_apply]
  simp only [OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl, PartialHomeomorph.toFun_eq_coe,
    OpenPartialHomeomorph.coe_toPartialHomeomorph, PartialHomeomorph.coe_toPartialEquiv_symm,
    OpenPartialHomeomorph.coe_toPartialHomeomorph_symm, modelWithCornersSelf_coe, range_id,
    fderivWithin_univ, chartAt_self_eq, OpenPartialHomeomorph.refl_symm]
  show fderiv ℝ (id ∘ id) x v = v
  rw [Function.comp_id, fderiv_id]
  rfl

/-- The constant frame of `ℝ²` given by a basis. -/
def frameOf (b : Basis (Fin 2) ℝ (ℝ × ℝ)) : planeCat.TwoFraming where
  vec i _ := b i
  isLocalFrameOn :=
    { linearIndependent := fun _ => b.linearIndependent
      generating := fun _ => b.span_eq.ge
      contMDiffOn := fun i => ContMDiff.contMDiffOn fun x₀ =>
        (Bundle.contMDiffAt_section (E := TangentSpace 𝓘(ℝ, ℝ × ℝ))
          (s := fun _ : ℝ × ℝ => (b i : ℝ × ℝ)) x₀).2
          (contMDiffAt_const.congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun x => trivializationAt_snd x₀ x (b i))) }

/-- The swapped standard basis `(e₂, e₁)`. -/
def swapBasis : Basis (Fin 2) ℝ (ℝ × ℝ) := (Basis.finTwoProd ℝ).reindex (Equiv.swap 0 1)

/-- Two linearly independent vectors of `ℝ²` have nonzero determinant. -/
theorem det_ne_zero_of_linearIndependent {u w : ℝ × ℝ} (h : LinearIndependent ℝ ![u, w]) :
    u.1 * w.2 - u.2 * w.1 ≠ 0 := by
  intro hd
  rw [LinearIndependent.pair_iff] at h
  have h1 := h w.2 (-u.2) (Prod.ext (by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]
    linear_combination hd) (by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero]
    ring))
  have h2 := h w.1 (-u.1) (Prod.ext (by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]
    ring) (by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero]
    linear_combination -hd))
  have hu1 : u.1 = 0 := by linarith [h2.2]
  have hu2 : u.2 = 0 := by linarith [h1.2]
  have h3 := h 1 0 (Prod.ext (by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero, hu1]
    ring) (by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero, hu2]
    ring))
  exact one_ne_zero h3.1

/-- The inclusion of open subsets of a vector space has the identity differential. -/
theorem mfderiv_opens_inclusion {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V : Opens E} (h : U ≤ V) (x : U) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Opens.inclusion h) x v = v := by
  have hU := PointInterval.hasMFDerivAt_opens_comp (U := U) x (hasFDerivAt_id (x : E))
  have hV := PointInterval.hasMFDerivAt_opens_comp (U := V) (Opens.inclusion h x)
    (hasFDerivAt_id (x : E))
  have hc := hV.comp x
    ((contMDiff_inclusion (I := 𝓘(ℝ, E)) (n := 1) h).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have := hU.mfderiv.symm.trans hc.mfderiv
  exact (congrArg (fun L : E →L[ℝ] E => L v) this).symm

/-- Representatives of one framing class of a halation in a vector space agree at the
points of `X`. -/
theorem vec_eq_of_mk_eq {X : SmoothManifoldCat} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {e : SmoothManifoldCat.InteriorEmbedding X (PointInterval.vecCat E)}
    {U U' : e.NbhdIndex} {v : ((PointInterval.vecCat E).ofOpens U.1).TwoFraming}
    {v' : ((PointInterval.vecCat E).ofOpens U'.1).TwoFraming}
    (h : Quot.mk e.nbhd.TwoFramingRel ⟨U, v⟩ = Quot.mk _ ⟨U', v'⟩) (x : X.M) (i : Fin 2) :
    (v.vec i ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ : E) = v'.vec i ⟨e.toFun x, U'.2.1 ⟨x, rfl⟩⟩ := by
  let F : (Σ j : e.NbhdIndex, ((PointInterval.vecCat E).ofOpens j.1).TwoFraming) →
      X.M → Fin 2 → E := fun p x i => p.2.vec i ⟨e.toFun x, p.1.2.1 ⟨x, rfl⟩⟩
  have hF : ∀ p q, e.nbhd.TwoFramingRel p q → F p = F q := by
    rintro ⟨j, a⟩ ⟨j', a'⟩ ⟨k, f, g, u, hf, hg⟩
    funext x i
    have h1 : (u.vec i ⟨e.toFun x, k.2.1 ⟨x, rfl⟩⟩ : E) = a.vec i ⟨e.toFun x, j.2.1 ⟨x, rfl⟩⟩ :=
      (mfderiv_opens_inclusion (leOfHom f) _ _).symm.trans (hf _ i)
    have h2 : (u.vec i ⟨e.toFun x, k.2.1 ⟨x, rfl⟩⟩ : E) = a'.vec i ⟨e.toFun x, j'.2.1 ⟨x, rfl⟩⟩ :=
      (mfderiv_opens_inclusion (leOfHom g) _ _).symm.trans (hg _ i)
    exact h1.symm.trans h2
  exact congrFun (congrFun (congrArg (Quot.lift F hF) h) x) i

end FramedHaloedBordism.Plane

open FramedHaloedBordism.Plane

/-- The standard framing `(e₁, e₂)` of the plane `ℝ²` (Pstrągowski, Definition 5.2).
Catalogue: qt-def-framing-on-a-pro-surface-and-isotopy. -/
def SmoothManifoldCat.TwoFraming.planeStd : planeCat.TwoFraming := frameOf (Basis.finTwoProd ℝ)

/-- The plane `ℝ²` as a constant pro-surface (the pro-surface of a single surface, Pstrągowski
p. 55-56).
Catalogue: qt-def-pro-surface. -/
def ProSurface.plane : ProSurface where
  toProManifold := ProManifold.of planeCat
  finrank_eq := fun _ => by
    show finrank ℝ (ℝ × ℝ) = 2
    rw [Module.finrank_prod, Module.finrank_self]
  boundaryless := fun _ => show BoundarylessManifold 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) from inferInstance
  isSmoothEmbedding := fun _ =>
    show IsSmoothEmbedding 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (@id (ℝ × ℝ)) from IsSmoothEmbedding.id

/-- The inclusion of open subsets of a manifold is a smooth embedding. -/
theorem isSmoothEmbedding_opens_inclusion {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {U V : Opens M} (h : U ≤ V) :
    IsSmoothEmbedding I I ∞ (Opens.inclusion h) := by
  refine ⟨⟨PUnit, inferInstance, inferInstance, fun y => ?_⟩, Topology.IsEmbedding.inclusion h⟩
  apply IsImmersionAtOfComplement.mk_of_continuousAt (by fun_prop) (.prodUnique ℝ E _)
    (chartAt H y) (chartAt H (Opens.inclusion h y)) (mem_chart_source H y)
    (mem_chart_source H _) (IsManifold.chart_mem_maximalAtlas y)
    (IsManifold.chart_mem_maximalAtlas _)
  intro x hx
  rw [OpenPartialHomeomorph.extend_target, mem_inter_iff, mem_preimage, Opens.chartAt_eq] at hx
  have h₁ : ((((chartAt H (y : M)).subtypeRestr ⟨y⟩).symm (I.symm x) : U) : M) =
      (chartAt H (y : M)).symm (I.symm x) :=
    (chartAt H (y : M)).subtypeRestr_symm_apply ⟨y⟩ hx.1
  have h₂ := (chartAt H (y : M)).subtypeRestr_target_subset ⟨y⟩ hx.1
  simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.extend_coe_symm, ContinuousLinearEquiv.prodUnique_apply]
  simp only [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe, Set.domRestrict_apply]
  change I ((chartAt H (y : M)) ((((chartAt H (y : M)).subtypeRestr ⟨y⟩).symm (I.symm x) : U) : M))
    = x
  rw [h₁, (chartAt H (y : M)).right_inv h₂, I.right_inv hx.2]

/-- The neighbourhood pro-surface of the interval `[0, 1] ⊆ ℝ ⊆ ℝ²`: the open neighbourhoods of
the interval in `ℝ²`, ordered by inclusion, with the inclusions of open subsets as transition maps
(the pro-surface of the halation `intervalTopEmb`; Pstrągowski p. 55-56).
Catalogue: qt-def-pro-surface. -/
def ProSurface.intervalNbhd : ProSurface where
  toProManifold := FramedHaloedBordism.PointInterval.intervalTopEmb.nbhd
  finrank_eq := fun _ => by
    show finrank ℝ (ℝ × ℝ) = 2
    rw [Module.finrank_prod, Module.finrank_self]
  boundaryless := fun U => show BoundarylessManifold 𝓘(ℝ, ℝ × ℝ) U.1 from inferInstance
  isSmoothEmbedding := fun {U V} f =>
    show IsSmoothEmbedding 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (Opens.inclusion (leOfHom f : U.1 ≤ V.1)) from
      isSmoothEmbedding_opens_inclusion (leOfHom f)

/-- The plane, as a constant pro-manifold, is a pro-surface.
Catalogue: qt-def-pro-surface. -/
theorem ProSurface.exists_of_plane :
    ∃ P : ProSurface, P.toProManifold = ProManifold.of planeCat :=
  ⟨ProSurface.plane, rfl⟩

/-- No stage of a pro-surface is the line: stages are two-dimensional.
Catalogue: qt-def-pro-surface. -/
theorem ProSurface.obj_ne_line (P : ProSurface) (i : P.Index) : P.diagram.obj i ≠ lineCat := by
  intro h
  have := P.finrank_eq i
  rw [h] at this
  change finrank ℝ ℝ = 2 at this
  rw [Module.finrank_self] at this
  exact absurd this (by norm_num)

/-- Each vector field of a framing is a continuous section of `TX`.
Catalogue: qt-def-framing-on-a-pro-surface-and-isotopy. -/
theorem SmoothManifoldCat.TwoFraming.continuous_vec {X : SmoothManifoldCat} (v : X.TwoFraming)
    (i : Fin 2) : Continuous fun x => (⟨x, v.vec i x⟩ : TangentBundle X.I X.M) :=
  (contMDiffOn_univ.1 (v.isLocalFrameOn.contMDiffOn i)).continuous

/-- At every point a framing is a basis of the tangent space.
Catalogue: qt-def-framing-on-a-pro-surface-and-isotopy. -/
theorem SmoothManifoldCat.TwoFraming.exists_basis {X : SmoothManifoldCat} (v : X.TwoFraming)
    (x : X.M) : ∃ b : Basis (Fin 2) ℝ (TangentSpace X.I x), ∀ i, b i = v.vec i x :=
  ⟨v.isLocalFrameOn.toBasisAt (mem_univ x), v.isLocalFrameOn.toBasisAt_coe (mem_univ x)⟩

/-- A nonempty manifold carrying a framing has dimension two.
Catalogue: qt-def-framing-on-a-pro-surface-and-isotopy. -/
theorem SmoothManifoldCat.TwoFraming.finrank_eq {X : SmoothManifoldCat} [Nonempty X.M]
    (v : X.TwoFraming) : finrank ℝ X.E = 2 := by
  obtain ⟨b, -⟩ := v.exists_basis (Classical.arbitrary X.M)
  exact (Module.finrank_eq_card_basis b).trans (Fintype.card_fin 2)

/-- The identity preserves every framing.
Catalogue: qt-def-pullback-of-a-framing-a-map-preserving-a-framing. -/
theorem SmoothManifoldCat.TwoFraming.isPullback_id {X : SmoothManifoldCat} (v : X.TwoFraming) :
    v.IsPullback id v := fun x i => by
  rw [mfderiv_id]
  rfl

/-- `id*v = u` forces `u = v`. -/
theorem SmoothManifoldCat.TwoFraming.eq_of_isPullback_id {X : SmoothManifoldCat}
    {u v : X.TwoFraming} (h : v.IsPullback id u) : v = u := by
  ext i x : 3
  have := h x i
  rw [mfderiv_id] at this
  exact this.symm

/-- The framings of a manifold `X`, regarded as the constant pro-manifold, are the framings of
`X`: two of them define the same class only if they are equal.
Catalogue: qt-def-framing-on-a-pro-surface-and-isotopy. -/
theorem ProManifold.TwoFraming.mk_of_eq_iff (X : SmoothManifoldCat) (v w : X.TwoFraming) :
    Quot.mk (ProManifold.of X).TwoFramingRel ⟨⟨⟨⟩⟩, v⟩ = Quot.mk _ ⟨⟨⟨⟩⟩, w⟩ ↔ v = w := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have hr : ∀ p q, (ProManifold.of X).TwoFramingRel p q →
      (p.2 : X.TwoFraming) = (q.2 : X.TwoFraming) := by
    rintro p q ⟨k, f, g, u, hf, hg⟩
    exact (SmoothManifoldCat.TwoFraming.eq_of_isPullback_id hf).trans
      (SmoothManifoldCat.TwoFraming.eq_of_isPullback_id hg).symm
  exact congrArg (Quot.lift (fun p => (p.2 : X.TwoFraming)) hr) h

/-- Every framing of a pro-manifold is isotopic to itself.
Catalogue: qt-def-framing-on-a-pro-surface-and-isotopy. -/
theorem ProManifold.TwoFraming.Isotopy.nonempty_refl {X : ProManifold} (a : X.TwoFraming) :
    Nonempty (a.Isotopy a) := by
  obtain ⟨⟨i, v⟩, rfl⟩ := Quot.exists_rep a
  exact ⟨⟨i, fun _ => v, fun j => (v.continuous_vec j).comp continuous_snd, rfl, rfl⟩⟩

/-- The standard frame `(e₁, e₂)` and the swapped frame `(e₂, e₁)` of `ℝ²` are not isotopic
(isotopy preserves the orientation of the frame).
Catalogue: qt-def-framing-on-a-pro-surface-and-isotopy. -/
theorem ProManifold.TwoFraming.isEmpty_isotopy_swap :
    IsEmpty (ProManifold.TwoFraming.Isotopy (X := ProManifold.of planeCat)
      (Quot.mk _ ⟨⟨⟨⟩⟩, frameOf (Basis.finTwoProd ℝ)⟩) (Quot.mk _ ⟨⟨⟨⟩⟩, frameOf swapBasis⟩)) := by
  refine ⟨fun H => ?_⟩
  obtain ⟨⟨⟨⟩⟩, F, hF, h0, h1⟩ := H
  have e0 : F 0 = frameOf (Basis.finTwoProd ℝ) := (mk_of_eq_iff planeCat _ _).1 h0
  have e1 : F 1 = frameOf swapBasis := (mk_of_eq_iff planeCat _ _).1 h1
  let x0 : ((ProManifold.of planeCat).diagram.obj ⟨⟨⟩⟩).M := (0 : ℝ × ℝ)
  let vv : unitInterval → Fin 2 → ℝ × ℝ := fun t j => (F t).vec j x0
  have hv : ∀ j, Continuous fun t => vv t j := fun j =>
    continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).continuous.comp
      ((hF j).comp (continuous_id.prodMk continuous_const)))
  let d : unitInterval → ℝ := fun t => (vv t 0).1 * (vv t 1).2 - (vv t 0).2 * (vv t 1).1
  have hd : Continuous d := ((continuous_fst.comp (hv 0)).mul (continuous_snd.comp (hv 1))).sub
    ((continuous_snd.comp (hv 0)).mul (continuous_fst.comp (hv 1)))
  have hne : ∀ t, d t ≠ 0 := fun t => by
    obtain ⟨b, hb⟩ := (F t).exists_basis x0
    have heq : ![vv t 0, vv t 1] = fun i => b i := by
      ext i : 1
      fin_cases i <;> exact (hb _).symm
    have hli : LinearIndependent ℝ ![vv t 0, vv t 1] := by
      rw [heq]
      exact b.linearIndependent
    exact det_ne_zero_of_linearIndependent hli
  have hd0 : d 0 = 1 := by
    have h : ∀ j, vv 0 j = Basis.finTwoProd ℝ j := fun j => by simp only [vv, e0]; rfl
    simp only [d, h, Basis.finTwoProd_zero, Basis.finTwoProd_one]
    norm_num
  have hd1 : d 1 = -1 := by
    have h : ∀ j, vv 1 j = swapBasis j := fun j => by simp only [vv, e1]; rfl
    simp only [d, h, swapBasis, Basis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_left,
      Equiv.swap_apply_right, Basis.finTwoProd_zero, Basis.finTwoProd_one]
    norm_num
  obtain ⟨t, ht⟩ := intermediate_value_univ 1 0 hd
    (show (0 : ℝ) ∈ Icc (d 1) (d 0) from ⟨by linarith, by linarith⟩)
  exact hne t ht

/-- The dilation `x ↦ 2x` of `ℝ²` does not preserve the standard frame (framings are preserved
exactly, not up to a positive scalar).
Catalogue: qt-def-pullback-of-a-framing-a-map-preserving-a-framing. -/
theorem SmoothManifoldCat.TwoFraming.not_isPullback_two_smul :
    ¬ (frameOf (Basis.finTwoProd ℝ)).IsPullback
      ⇑((2 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) (frameOf (Basis.finTwoProd ℝ)) := by
  intro h
  have := h 0 0
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at this
  simp only [frameOf, Basis.finTwoProd_zero] at this
  have h1 := congrArg Prod.fst this
  change (2 : ℝ) * 1 = 1 at h1
  norm_num at h1

namespace SmoothManifoldCat.CoorientedHalation

variable {X Y : SmoothManifoldCat} {k k' : ℕ}

/-- Every halation is isomorphic to itself as a pro-surface.
Catalogue: qt-def-isomorphic-halations-as-pro-surfaces. -/
theorem ProSurfaceIso.nonempty_refl (h : X.CoorientedHalation k) : Nonempty (ProSurfaceIso h h) :=
  ⟨⟨Germ.refl h, Germ.refl h, ⟨univ, Filter.univ_mem, fun _ _ _ _ _ => rfl⟩,
    ⟨univ, Filter.univ_mem, fun _ _ _ _ _ => rfl⟩⟩⟩

/-- Isomorphism of halations as pro-surfaces is symmetric.
Catalogue: qt-def-isomorphic-halations-as-pro-surfaces. -/
theorem ProSurfaceIso.nonempty_symm {h h' : X.CoorientedHalation k} (e : ProSurfaceIso h h') :
    Nonempty (ProSurfaceIso h' h) :=
  ⟨⟨e.invGerm, e.toGerm, e.comp_inv, e.inv_comp⟩⟩

/-- A germ preserving framings on a neighbourhood of `X` carries them at every point of `X`.
Catalogue: qt-def-pullback-of-a-framing-a-map-preserving-a-framing. -/
theorem Germ.PreservesTwoFraming.framingEqOn_range {h : X.CoorientedHalation k}
    {h' : Y.CoorientedHalation k'} {f : X.M → h'.Y.M} {ψ : h.Germ h'.Y f}
    {v : h'.emb.nbhd.TwoFraming} {w : h.emb.nbhd.TwoFraming} (hp : ψ.PreservesTwoFraming v w) :
    ψ.FramingEqOn v w (range h.emb.toFun) := by
  obtain ⟨O, hO, U, w₀, U', v₀, hw, hv, H⟩ := hp
  exact ⟨U, w₀, U', v₀, hw, hv, fun y hy => H y (subset_of_mem_nhdsSet hO hy)⟩

/-- All framings of a halation of the empty manifold coincide. -/
theorem twoFraming_eq_of_isEmpty [IsEmpty X.M] (h : X.CoorientedHalation k)
    (a b : h.emb.nbhd.TwoFraming) : a = b := by
  obtain ⟨⟨U, v⟩, rfl⟩ := Quot.exists_rep a
  obtain ⟨⟨U', v'⟩, rfl⟩ := Quot.exists_rep b
  let K : h.emb.NbhdIndex := ⟨⊥, by rw [range_eq_empty]; exact empty_subset _,
    by simp only [Opens.coe_bot, empty_subset]⟩
  have hK : (K.1 : Set h.Y.M) = ∅ := Opens.coe_bot
  have hE : IsEmpty (h.Y.ofOpens K.1).M := ⟨fun y => by
    have hy : y.1 ∈ (K.1 : Set h.Y.M) := y.2
    rw [hK] at hy
    exact hy.elim⟩
  let u : (h.Y.ofOpens K.1).TwoFraming :=
    ⟨fun _ y => isEmptyElim y, FramedHaloedBordism.isLocalFrameOn_of_isEmpty _ _⟩
  exact Quot.sound ⟨K,
    homOfLE (X := h.emb.NbhdIndex) (show K ≤ U from (bot_le : (⊥ : Opens h.Y.M) ≤ U.1)),
    homOfLE (X := h.emb.NbhdIndex) (show K ≤ U' from (bot_le : (⊥ : Opens h.Y.M) ≤ U'.1)), u,
    fun y => (hE.false y).elim, fun y => (hE.false y).elim⟩

end SmoothManifoldCat.CoorientedHalation

/-- Over the empty manifold a framed halo is determined by its halo (framings are germs at `X`).
Catalogue: qt-def-framed-halo. -/
theorem SmoothManifoldCat.FramedHalo.ext_of_isEmpty {X : SmoothManifoldCat} [IsEmpty X.M]
    (F G : X.FramedHalo) (h : F.halo = G.halo) : F = G := by
  obtain ⟨t, a⟩ := F
  obtain ⟨t', b⟩ := G
  cases h
  congr 1
  exact SmoothManifoldCat.CoorientedHalation.twoFraming_eq_of_isEmpty _ _ _

open FramedHaloedBordism.PointInterval FramedHaloedBordism.EmptyBordism in
/-- The interval `[0, 1] ⊆ ℝ ⊆ ℝ²` carries a framed halo: its 2-halo with the standard frame.
Catalogue: qt-def-framed-halo. -/
theorem SmoothManifoldCat.FramedHalo.nonempty_interval : Nonempty intervalCat.FramedHalo :=
  ⟨⟨FramedHaloedBordism.intervalTwoHalo, FramedHaloedBordism.stdFraming intervalTopEmb⟩⟩

/-- A manifold of dimension `> 2` has no framed halo (a 2-halo exists only in dimension `≤ 2`).
Catalogue: qt-def-framed-halo. -/
theorem SmoothManifoldCat.FramedHalo.isEmpty_of_two_lt {X : SmoothManifoldCat}
    (hX : 2 < finrank ℝ X.E) : IsEmpty X.FramedHalo :=
  ⟨fun ⟨halo, _⟩ => by cases halo <;> omega⟩

namespace FramedHaloedBordism

open HaloedObject SmoothManifoldCat SmoothManifoldCat.CoorientedHalation PointInterval
  EmptyBordism

/-- The standard framed point `pt₊` has a framed 1-bordism to itself (the framed interval).
Catalogue: qt-def-framed-cobordism-1-dimensional. -/
theorem nonempty_framedPoint_framedPoint :
    Nonempty (FramedHaloedBordism framedPoint framedPoint) :=
  ⟨framedInterval⟩

/-- Framings are carried exactly onto the ends: the standard interval framed by `(e₁, e₂)` is
not a framed 1-bordism from `pt₊` onto the point framed by `(-e₁, e₂)`.
Catalogue: qt-def-framed-cobordism-1-dimensional. -/
theorem not_exists_std_to_negFramedPoint :
    ¬ ∃ W : FramedHaloedBordism framedPoint negFramedPoint, ∃ h : W.toHaloedBordism = interval,
      (h ▸ W.framing : interval.halo.top.emb.nbhd.TwoFraming) = stdFraming intervalTopEmb := by
  rintro ⟨⟨H, fr, fi, fo⟩, hH, hf⟩
  dsimp only at hH hf
  subst hH
  dsimp only at hf
  subst hf
  obtain ⟨O, hO, U, w₀, U', v₀, hw, hv, hEq⟩ := fo
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
  have hy : pointTopEmb.toFun 0 ∈ O := subset_of_mem_nhdsSet hO ⟨(0 :
      (EuclideanSpace ℝ (Fin 0))), rfl⟩
  have hψ : (endHom 1 h1).top.toEmb.toFun ⟨pointTopEmb.toFun 0, trivial⟩ =
      ((1 : ℝ), (0 : ℝ)) := by
    change ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ)
        (EuclideanSpace ℝ (Fin 0)) (pointTopEmb.toFun 0, 0) +
      ((1 : ℝ), (0 : ℝ)) = ((1 : ℝ), (0 : ℝ))
    simp only [pointTopEmb, ContinuousLinearEquiv.uniqueProd_apply,
      ContinuousLinearEquiv.prodUnique_apply, add_zero, zero_add]
  have h₃ : (endHom 1 h1).top.toEmb.toFun ⟨pointTopEmb.toFun 0, trivial⟩ ∈ U'.1 := by
    rw [hψ]
    exact U'.2.1 ⟨⟨1, h1⟩, rfl⟩
  have key := hEq _ hy trivial (U.2.1 ⟨(0 : (EuclideanSpace ℝ (Fin 0))), rfl⟩) h₃ 0
  have hm := mfderiv_opens_affine ⊤ (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ)
      (EuclideanSpace ℝ (Fin 0)))
    ((1 : ℝ), (0 : ℝ)) ⟨pointTopEmb.toFun 0, trivial⟩ (w₀.vec 0 ⟨_, U.2.1 ⟨(0 :
        (EuclideanSpace ℝ (Fin 0))), rfl⟩⟩)
  have key' := hm.symm.trans key
  have hcongr : ∀ (p q : ℝ × ℝ) (hp : p ∈ U'.1) (hq : q ∈ U'.1), p = q →
      (v₀.vec 0 ⟨p, hp⟩ : ℝ × ℝ) = v₀.vec 0 ⟨q, hq⟩ := by
    rintro p q hp hq rfl
    rfl
  have hw' := vec_eq_of_mk_eq hw (show negFramedPoint.X.M from (0 : (EuclideanSpace ℝ (Fin 0)))) 0
  have hv' := vec_eq_of_mk_eq hv (⟨1, h1⟩ : Icc (0 : ℝ) 1) 0
  have h2 := (hw'.symm.trans key').trans ((hcongr _ _ _ _ hψ).trans hv')
  have h3 := congrArg Prod.fst h2
  change (negBasis 0).1 = (Basis.finTwoProd ℝ 0).1 at h3
  simp only [negBasis, Basis.isUnitSMul_apply, Basis.finTwoProd_zero, Prod.smul_mk,
    smul_eq_mul, Matrix.cons_val_zero, mul_one, mul_zero] at h3
  norm_num at h3

variable {A B : FramedHaloedObject} {w v : FramedHaloedBordism A B}
variable {α β : w.toHaloedBordism.TwoBordism v.toHaloedBordism (HaloDiffeo.refl _)
  (HaloDiffeo.refl _)}

/-- Every framing on a 2-bordism is isotopic to itself, relative to the boundary.
Catalogue: qt-def-framing-on-a-2-bordism. -/
theorem TwoFraming.Isotopy.nonempty_refl (F : TwoFraming w v α) : Nonempty (F.Isotopy F) := by
  obtain ⟨⟨i, u⟩, hu⟩ := Quot.exists_rep F.framing
  exact ⟨⟨⟨i, fun _ => u, fun j => (u.continuous_vec j).comp continuous_snd, hu, hu⟩,
    fun _ => ⟨F, hu.symm⟩⟩⟩

/-- Isomorphic-isotopic framed 2-bordisms have isomorphic underlying 2-bordisms.
Catalogue: qt-def-isomorphic-isotopic-framed-2-bordisms. -/
theorem TwoFraming.IsoIsotopic.isomorphic {F : TwoFraming w v α} {G : TwoFraming w v β}
    (h : F.IsoIsotopic G) : α.Isomorphic β := by
  obtain ⟨φ, χ, -, hχ, h5, h6, h7, h8, -⟩ := h
  exact ⟨φ, χ, hχ, h5, h6, h7, h8⟩

/-- Isotopy of framings on a 2-bordism is symmetric: the time reversal `t ↦ 1 - t` of an isotopy
`F ⇝ G` is an isotopy `G ⇝ F`, relative to the boundary at every time.
Catalogue: qt-def-framing-on-a-2-bordism. -/
theorem TwoFraming.Isotopy.symm {F G : TwoFraming w v α} (H : F.Isotopy G) :
    Nonempty (G.Isotopy F) :=
  ⟨⟨⟨H.stage, fun t => H.toFun (unitInterval.symm t), fun i => (H.continuous_toFun i).comp
      (unitInterval.continuous_symm.prodMap continuous_id),
    by rw [unitInterval.symm_zero]; exact H.mk_one,
    by rw [unitInterval.symm_one]; exact H.mk_zero⟩,
    fun t => H.rel_boundary (unitInterval.symm t)⟩⟩

/-- The inclusion of an open subset of a manifold has the identity as differential (the
differential of `Germ.refl`; the `hd` step of `HaloedObject.HaloDiffeo.refl`). -/
theorem hasMFDerivAt_subtypeVal_opens (Y : SmoothManifoldCat) (U : Opens Y.M) (y : U) :
    HasMFDerivAt Y.I Y.I (Subtype.val : U → Y.M) y (ContinuousLinearMap.id ℝ Y.E) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  refine (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := Y.I) y] with z hz
    rw [extChartAt_target] at hz
    obtain ⟨hz₁, hz₂⟩ := hz
    have h₁ : Y.I.symm z ∈ ((chartAt Y.H (y : Y.M)).subtypeRestr ⟨y⟩).target := by
      simpa only [Opens.chartAt_eq, mem_preimage] using hz₁
    have := (chartAt Y.H (y : Y.M)).subtypeRestr_symm_apply ⟨y⟩ h₁
    simp only [Function.comp_apply] at this
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply, Opens.chartAt_eq, id_eq]
    rw [this, (chartAt Y.H (y : Y.M)).right_inv
      ((chartAt Y.H (y : Y.M)).subtypeRestr_target_subset ⟨y⟩ h₁), Y.I.right_inv hz₂]
  · have h₀ := (chartAt Y.H (y : Y.M)).map_subtype_source (hs := ⟨y⟩)
      (mem_chart_source Y.H (y : Y.M))
    have := (chartAt Y.H (y : Y.M)).subtypeRestr_symm_apply ⟨y⟩ h₀
    simp only [Function.comp_apply] at this
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply, Opens.chartAt_eq, id_eq,
      Y.I.left_inv]
    rw [OpenPartialHomeomorph.subtypeRestr_coe, Set.domRestrict_apply, this,
      (chartAt Y.H (y : Y.M)).left_inv (mem_chart_source Y.H _)]

/-- Isomorphism-isotopy of framed 2-bordisms is reflexive: the identity diffeomorphism with the
identity germ, the framing itself and the constant isotopy (Pstrągowski p. 60, "clearly an
equivalence relation").
Catalogue: qt-def-isomorphic-isotopic-framed-2-bordisms. -/
theorem TwoFraming.IsoIsotopic.refl (F : TwoFraming w v α) : F.IsoIsotopic F := by
  obtain ⟨H⟩ := TwoFraming.Isotopy.nonempty_refl F
  obtain ⟨⟨U, u⟩, hu⟩ := Quot.exists_rep F.framing
  have hd : ∀ y, mfderiv α.halo.Y.I α.halo.Y.I (Germ.refl α.halo).toEmb.toFun y =
      ContinuousLinearMap.id ℝ α.halo.Y.E := fun y =>
    (hasMFDerivAt_subtypeVal_opens α.halo.Y _ y).mfderiv
  refine ⟨Diffeomorph.refl _ _ _, Germ.refl α.halo, F, fun x => ?_, rfl, rfl, rfl, rfl,
    ⟨univ, Filter.univ_mem, U, u, U, u, hu, hu, fun y _ h₁ _ _ i => ?_⟩, ⟨H⟩⟩
  · obtain ⟨_, hU, _, -, -, hb⟩ := α.halo.coorientation.exists_frame x
    obtain ⟨b, -, hbo⟩ := hb x (mem_of_mem_nhds hU)
    refine ⟨b, b, hbo, hbo, fun i j hij => ?_⟩
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (b i)
    refine ⟨v, hv.symm, ?_⟩
    rw [hd, ← Fin.ext hij]
    exact hv.symm
  · rw [hd]
    rfl

/-- A smooth embedding has injective differential at every point (from the chart normal
form `u ↦ (u, 0)` of an immersion; Mathlib lists this as future work). -/
theorem injective_mfderiv_of_isSmoothEmbedding {E E' H G M N : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H]
    [TopologicalSpace G] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' G}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace N]
    [ChartedSpace G N] [IsManifold J ∞ N] {f : M → N} (hf : IsSmoothEmbedding I J ∞ f) (x : M) :
    Function.Injective (mfderiv I J f x) := by
  have hfc := hf.contMDiff
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by
    simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true]
  obtain ⟨⟨F, _, _, hF⟩, -⟩ := hf
  have h := hF x
  set φ := h.domChart
  set ψ := h.codChart
  let L : E →L[ℝ] E' := (h.equiv : E × F →L[ℝ] E').comp (ContinuousLinearMap.inl ℝ E F)
  have hL : Function.Injective L := fun u v huv =>
    (Prod.ext_iff.1 (h.equiv.injective huv)).1
  have hφ : ContMDiffAt I I ∞ φ x :=
    contMDiffAt_of_mem_maximalAtlas h.domChart_mem_maximalAtlas h.mem_domChart_source
  have hψ : MDifferentiableAt J 𝓘(ℝ, E') (ψ.extend J) (f x) :=
    (ψ.contMDiffAt_extend h.codChart_mem_maximalAtlas h.mem_codChart_source).mdifferentiableAt
      hn
  have hfd : MDifferentiableAt I J f x := (hfc x).mdifferentiableAt hn
  have hφd : MDifferentiableAt I I φ x := hφ.mdifferentiableAt hn
  have heq : (ψ.extend J) ∘ f =ᶠ[𝓝 x] L ∘ (φ.extend I) := by
    filter_upwards [φ.open_source.mem_nhds h.mem_domChart_source] with y hy
    have hy' : φ.extend I y ∈ (φ.extend I).target := (φ.extend I).map_source
      (by simpa only [OpenPartialHomeomorph.extend_source] using hy)
    have := h.writtenInCharts hy'
    simp only [Function.comp_apply] at this ⊢
    rw [(φ.extend I).left_inv (by simpa only [OpenPartialHomeomorph.extend_source] using hy)]
      at this
    rw [this]
    rfl
  have hφe : HasMFDerivAt I 𝓘(ℝ, E) (φ.extend I) x
      ((ContinuousLinearMap.id ℝ E).comp (mfderiv I I φ x)) := by
    rw [φ.extend_coe]
    exact I.hasMFDerivAt.comp x hφd.hasMFDerivAt
  have h1 : mfderiv I 𝓘(ℝ, E') ((ψ.extend J) ∘ f) x =
      (mfderiv J 𝓘(ℝ, E') (ψ.extend J) (f x)).comp (mfderiv I J f x) :=
    mfderiv_comp x hψ hfd
  have h2 : mfderiv I 𝓘(ℝ, E') (L ∘ (φ.extend I)) x = L.comp (mfderiv I I φ x) :=
    (L.hasMFDerivAt.comp x hφe).mfderiv
  have hφi : Function.Injective (mfderiv I I φ x) :=
    OpenPartialHomeomorph.MDifferentiable.mfderiv_injective
      ⟨fun y hy => (contMDiffAt_of_mem_maximalAtlas h.domChart_mem_maximalAtlas hy
        |>.mdifferentiableAt hn).mdifferentiableWithinAt,
       fun y hy => (contMDiffAt_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas hy
        |>.mdifferentiableAt hn).mdifferentiableWithinAt⟩ h.mem_domChart_source
  have e1 : ∀ w, L (mfderiv I I φ x w) =
      mfderiv J 𝓘(ℝ, E') (ψ.extend J) (f x) (mfderiv I J f x w) := fun w =>
    (congrArg (fun T => T w) (h1.symm.trans (heq.mfderiv_eq.trans h2))).symm
  intro u v huv
  exact hφi (hL ((e1 u).trans ((congrArg _ huv).trans (e1 v).symm)))

/-- Representatives of one framing class of a halation agree at the points of `X` (the
inclusions of open subsets have the identity differential). -/
theorem vec_eq_of_mk_eq_halation {X : SmoothManifoldCat} {k : ℕ} {h : X.CoorientedHalation k}
    {U U' : h.emb.NbhdIndex} {u : (h.Y.ofOpens U.1).TwoFraming}
    {u' : (h.Y.ofOpens U'.1).TwoFraming}
    (he : Quot.mk h.emb.nbhd.TwoFramingRel ⟨U, u⟩ = Quot.mk _ ⟨U', u'⟩) {y : h.Y.M}
    (hy : y ∈ range h.emb.toFun) (i : Fin 2) :
    (u.vec i ⟨y, U.2.1 hy⟩ : h.Y.E) = u'.vec i ⟨y, U'.2.1 hy⟩ := by
  have hincl : ∀ {V V' : Opens h.Y.M} (hV : V ≤ V') (z : V) (a : h.Y.E),
      mfderiv h.Y.I h.Y.I (Opens.inclusion hV) z a = a := fun {V V'} hV z a => by
    have hc := (hasMFDerivAt_subtypeVal_opens h.Y V' (Opens.inclusion hV z)).comp z
      ((contMDiff_inclusion (I := h.Y.I) (n := 1) hV).mdifferentiableAt one_ne_zero).hasMFDerivAt
    exact (congrArg (fun L : h.Y.E →L[ℝ] h.Y.E => L a)
      ((hasMFDerivAt_subtypeVal_opens h.Y V z).mfderiv.symm.trans hc.mfderiv)).symm
  let F : (Σ j : h.emb.NbhdIndex, (h.Y.ofOpens j.1).TwoFraming) → Fin 2 → h.Y.E :=
    fun p i => p.2.vec i ⟨y, p.1.2.1 hy⟩
  have hF : ∀ p q, h.emb.nbhd.TwoFramingRel p q → F p = F q := by
    rintro ⟨j, a⟩ ⟨j', a'⟩ ⟨m, f, g, w, hf, hg⟩
    funext i
    have e1 := (hincl (leOfHom f) ⟨y, m.2.1 hy⟩ _).symm.trans (hf ⟨y, m.2.1 hy⟩ i)
    have e2 := (hincl (leOfHom g) ⟨y, m.2.1 hy⟩ _).symm.trans (hg ⟨y, m.2.1 hy⟩ i)
    exact e1.symm.trans e2
  exact congrFun (congrArg (Quot.lift F hF) he) i

/-- The constant framing on `A × I` is determined by the framing of `α`: two framings on `α` with
the same halo framing have the same `constA` (`d(germA)` is injective).
Catalogue: qt-con-constant-framing-on-a-i. -/
theorem TwoFraming.constA_determined {F G : TwoFraming w v α} (h : F.framing = G.framing) :
    F.constA = G.constA := by
  obtain ⟨U, u, hu, hA, -⟩ := F.eq_const
  obtain ⟨U', u', hu', hA', -⟩ := G.eq_const
  funext a j
  have hy : α.germA.toEmb.toFun ⟨_, α.germA.mem_nbhd a 0⟩ ∈ range α.halo.emb.toFun :=
    ⟨α.fA (a, 0), (α.germA.apply_zero a 0).symm⟩
  exact injective_mfderiv_of_isSmoothEmbedding α.germA.toEmb.isSmoothEmbedding _
    ((hA a 0 (U.2.1 hy) j).trans ((vec_eq_of_mk_eq_halation (hu.trans (h.trans hu'.symm)) hy
      j).trans (hA' a 0 (U'.2.1 hy) j).symm))

/-- The constant framing on `B × I` is determined by the framing of `α`: two framings on `α` with
the same halo framing have the same `constB` (`d(germB)` is injective).
Catalogue: qt-def-framing-on-a-2-bordism. -/
theorem TwoFraming.constB_determined {F G : TwoFraming w v α} (h : F.framing = G.framing) :
    F.constB = G.constB := by
  obtain ⟨U, u, hu, -, hB⟩ := F.eq_const
  obtain ⟨U', u', hu', -, hB'⟩ := G.eq_const
  funext b j
  have hy : α.germB.toEmb.toFun ⟨_, α.germB.mem_nbhd b 0⟩ ∈ range α.halo.emb.toFun :=
    ⟨α.fB (b, 0), (α.germB.apply_zero b 0).symm⟩
  exact injective_mfderiv_of_isSmoothEmbedding α.germB.toEmb.isSmoothEmbedding _
    ((hB b 0 (U.2.1 hy) j).trans ((vec_eq_of_mk_eq_halation (hu.trans (h.trans hu'.symm)) hy
      j).trans (hB' b 0 (U'.2.1 hy) j).symm))

/-- The constant framing is a frame: at every point of `A` the vectors `constA a` are linearly
independent (`d(germA)` carries them to a basis of the tangent space of the halation).
Catalogue: qt-con-constant-framing-on-a-i. -/
theorem TwoFraming.linearIndependent_constA (F : TwoFraming w v α) (a : A.X.M) :
    LinearIndependent ℝ (F.constA a) := by
  obtain ⟨U, u, -, hA, -⟩ := F.eq_const
  have hy : α.germA.toEmb.toFun ⟨_, α.germA.mem_nbhd a 0⟩ ∈ range α.halo.emb.toFun :=
    ⟨α.fA (a, 0), (α.germA.apply_zero a 0).symm⟩
  obtain ⟨b, hb⟩ := u.exists_basis ⟨_, U.2.1 hy⟩
  let L : A.X.E × (ℝ × ℝ) →ₗ[ℝ] α.halo.Y.E :=
    (mfderiv (A.X.I.prod 𝓘(ℝ, ℝ × ℝ)) α.halo.Y.I α.germA.toEmb.toFun
      ⟨_, α.germA.mem_nbhd a 0⟩).toLinearMap
  have hL : ⇑L ∘ F.constA a = fun j => (b j : α.halo.Y.E) :=
    funext fun j => (hA a 0 (U.2.1 hy) j).trans (hb j).symm
  exact LinearIndependent.of_comp L (hL ▸ b.linearIndependent)

/-- The cylinder `pt × I ≅ [0, 1]`, `(a, t) ↦ t`. -/
def cylinderDiffeo : Diffeomorph (𝓘(ℝ,
    (EuclideanSpace ℝ (Fin 0))).prod (𝓡∂ 1)) (𝓡∂ 1) ((EuclideanSpace ℝ (Fin 0)) × unitInterval)
    (Icc (0 : ℝ) 1) ∞ where
  toFun := Prod.snd
  invFun t := (0, t)
  left_inv p := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl
  contMDiff_toFun := contMDiff_snd
  contMDiff_invFun := contMDiff_const.prodMk contMDiff_id

/-- The swap `(s, t) ↦ (t, s)` of `ℝ²`. -/
def swapL : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- The framed interval is `U(pt₊)`: the cylinder `pt × I` with the horizontally constant
framing `(e₁, e₂)`, the pushforward of `(∂ₜ, ∂ₛ)` under `(a, s, t) ↦ (t, s)`.
Catalogue: qt-con-identity-bordism-functor-u-for-framed-2-bordisms. -/
theorem isUnitCylinder_framedInterval : framedInterval.IsUnitCylinder := by
  have hd : ∀ p : (EuclideanSpace ℝ (Fin 0)) × (ℝ × ℝ), HasMFDerivAt (𝓘(ℝ,
      (EuclideanSpace ℝ (Fin 0))).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ)
      (fun p :
          (EuclideanSpace ℝ (Fin 0)) × (ℝ × ℝ) => (p.2.2, p.2.1)) p (swapL.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 0)) _)) :=
    fun p => swapL.hasMFDerivAt.comp p (hasMFDerivAt_snd p)
  refine ⟨cylinderDiffeo, fun _ => rfl, fun _ => rfl, univ, fun p :
      (EuclideanSpace ℝ (Fin 0)) × (ℝ × ℝ) => (p.2.2, p.2.1),
    fun _ j => ((0 :
        (EuclideanSpace ℝ (Fin 0))), ![((0 : ℝ), (1 : ℝ)), (1, 0)] j), topNbhd intervalTopEmb, planeFrame ⊤,
    isOpen_univ, ((swapL.contMDiff.comp contMDiff_snd).contMDiffOn :
      ContMDiffOn (𝓘(ℝ, (EuclideanSpace ℝ (Fin 0))).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun p : (EuclideanSpace ℝ (Fin 0)) × (ℝ × ℝ) => (p.2.2, p.2.1)) univ), rfl,
    fun a t => ⟨trivial, rfl, trivial, fun j => (congrArg
      (fun L : (EuclideanSpace ℝ (Fin 0)) × (ℝ × ℝ) →L[ℝ] ℝ × ℝ => L ((0 :
          (EuclideanSpace ℝ (Fin 0))), ![((0 : ℝ), (1 : ℝ)), (1, 0)] j))
      (hd (a, ((0 : ℝ), (t : ℝ)))).mfderiv).trans (by
        fin_cases j
        · change swapL ((0 : ℝ), (1 : ℝ)) = Basis.finTwoProd ℝ 0
          rw [Basis.finTwoProd_zero]
          rfl
        · change swapL ((1 : ℝ), (0 : ℝ)) = Basis.finTwoProd ℝ 1
          rw [Basis.finTwoProd_one]
          rfl)⟩⟩

/-- The twisted interval `q₊` is not a unit cylinder: along the cylinder `ψ (a, 0, t)` stays in
`ℝ × {0}`, so the second component of `dψ (c a j)` is `(c a j)ₛ · n(t)`; where the frame is
`(e₁, e₂)` this forces `(c a 0)ₛ = 0`, where it has turned by `π/2` it forces `(c a 0)ₛ ≠ 0`.
Catalogue: qt-con-identity-bordism-functor-u-for-framed-2-bordisms. -/
theorem not_isUnitCylinder_qPos : ¬ qPos.IsUnitCylinder := by
  rintro ⟨Φ, h0, h1, O, ψ, c, U, v₀, hO, hψ, hfr, hall⟩
  let a : framedPoint.X.M := (0 : (EuclideanSpace ℝ (Fin 0)))
  let f : unitInterval → ℝ := fun t => (Φ (a, t)).1
  have hf : Continuous f :=
    continuous_subtype_val.comp (Φ.continuous.comp (continuous_const.prodMk continuous_id))
  have hf0 : f 0 = 0 := congrArg Subtype.val (h0 a)
  have hf1 : f 1 = 1 := congrArg Subtype.val (h1 a)
  have hfr' : Quot.mk intervalTopEmb.nbhd.TwoFramingRel ⟨U, v₀⟩ =
      Quot.mk _ ⟨topNbhd intervalTopEmb, twistFrame (Basis.finTwoProd ℝ) 1⟩ := hfr
  let Dt : ℝ → (EuclideanSpace ℝ (Fin 0)) × (ℝ × ℝ) →L[ℝ] ℝ × ℝ := fun t =>
    mfderiv (framedPoint.X.I.prod 𝓘(ℝ, ℝ × ℝ)) qPos.halo.top.Y.I ψ (a, ((0 : ℝ), t))
  have hframe : ∀ (t : unitInterval) j,
      Dt t (c a j) = rotL (turn 1 (f t)) (Basis.finTwoProd ℝ j) := by
    intro t j
    obtain ⟨-, hψt, hU, hv⟩ := hall a t
    have hcongr : ∀ (p q : ℝ × ℝ) (hp : p ∈ U.1) (hq : q ∈ U.1), p = q →
        (v₀.vec j ⟨p, hp⟩ : ℝ × ℝ) = v₀.vec j ⟨q, hq⟩ := by
      rintro p q hp hq rfl
      rfl
    exact (hv j).trans ((hcongr _ _ _ _ hψt).trans (vec_eq_of_mk_eq hfr' (Φ (a, t)) j))
  have hnorm : ∀ t₀ ∈ Ioo (0 : ℝ) 1,
      (Dt t₀ ((0 : (EuclideanSpace ℝ (Fin 0))), ((0 : ℝ), (1 : ℝ)))).2 = 0 := by
    intro t₀ ht₀
    let γ : ℝ → framedPoint.X.M × (ℝ × ℝ) := fun t => (a, ((0 : ℝ), t))
    have hγ : HasMFDerivAt 𝓘(ℝ, ℝ) (framedPoint.X.I.prod 𝓘(ℝ, ℝ × ℝ)) γ t₀
        ((0 : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 0))).prod (ContinuousLinearMap.inr ℝ ℝ ℝ)) :=
      (hasMFDerivAt_const a t₀).prodMk (ContinuousLinearMap.inr ℝ ℝ ℝ).hasMFDerivAt
    have hmem : γ t₀ ∈ O := (hall a ⟨t₀, ht₀.1.le, ht₀.2.le⟩).1
    have hψd : MDifferentiableAt (framedPoint.X.I.prod 𝓘(ℝ, ℝ × ℝ)) qPos.halo.top.Y.I ψ
        (γ t₀) :=
      (hψ.contMDiffAt (hO.mem_nhds hmem)).mdifferentiableAt
        (by simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true])
    let ψ' : framedPoint.X.M × (ℝ × ℝ) → ℝ × ℝ := ψ
    let D : (EuclideanSpace ℝ (Fin 0)) × (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
      mfderiv (framedPoint.X.I.prod 𝓘(ℝ, ℝ × ℝ)) qPos.halo.top.Y.I ψ (γ t₀)
    have hM : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (ψ' ∘ γ) t₀
        (D.comp ((0 : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 0))).prod (ContinuousLinearMap.inr ℝ ℝ ℝ))) :=
      hψd.hasMFDerivAt.comp t₀ hγ
    have hF := hasMFDerivAt_iff_hasFDerivAt.1 hM
    have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp t₀ hF
    have h0 : HasFDerivAt (Prod.snd ∘ ψ' ∘ γ) (0 : ℝ →L[ℝ] ℝ) t₀ := by
      refine (hasFDerivAt_const (0 : ℝ) t₀).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ht₀] with t ht
      exact congrArg Prod.snd (hall a ⟨t, ht.1.le, ht.2.le⟩).2.1
    exact congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) (h2.unique h0)
  have hdec : ∀ t₀ ∈ Ioo (0 : ℝ) 1, ∀ j, (Dt t₀ (c a j)).2 =
      (c a j).2.1 * (Dt t₀ ((0 : (EuclideanSpace ℝ (Fin 0))), ((1 : ℝ), (0 : ℝ)))).2 := by
    intro t₀ ht₀ j
    have hc : c a j = (c a j).2.1 • ((0 : (EuclideanSpace ℝ (Fin 0))), ((1 : ℝ), (0 : ℝ))) +
        (c a j).2.2 • ((0 : (EuclideanSpace ℝ (Fin 0))), ((0 : ℝ), (1 : ℝ))) :=
      Prod.ext (Subsingleton.elim (α := (EuclideanSpace ℝ (Fin 0))) _ _) (by
        simp only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk,
          add_zero, zero_add, Prod.mk.eta])
    rw [hc, map_add, map_smul, map_smul, Prod.snd_add, Prod.smul_snd, Prod.smul_snd,
      hnorm t₀ ht₀, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
    congr 2
    simp only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero,
      zero_add]
  have hin : ∀ t : unitInterval, f t ≠ 0 → f t ≠ 1 → (t : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    fun t h₀ h₁ => ⟨lt_of_le_of_ne t.2.1 fun h => h₀ (hf0 ▸ congrArg f (Subtype.ext h.symm)),
      lt_of_le_of_ne t.2.2 fun h => h₁ (hf1 ▸ congrArg f (Subtype.ext h))⟩
  obtain ⟨t₁, ht₁⟩ := intermediate_value_univ 0 1 hf
    (show (1 / 6 : ℝ) ∈ Icc (f 0) (f 1) by rw [hf0, hf1]; norm_num)
  have ht₁' := hin t₁ (by rw [ht₁]; norm_num) (by rw [ht₁]; norm_num)
  have hturn₁ : turn 1 (f t₁) = 0 := by
    rw [ht₁, turn, Real.smoothTransition.zero_of_nonpos (by norm_num), mul_zero]
  have e0 := (hdec _ ht₁' 0).symm.trans (congrArg Prod.snd (hframe t₁ 0))
  have e1 := (hdec _ ht₁' 1).symm.trans (congrArg Prod.snd (hframe t₁ 1))
  rw [hturn₁, rotL_apply, Real.cos_zero, Real.sin_zero] at e0 e1
  simp only [Basis.finTwoProd_zero, Basis.finTwoProd_one] at e0 e1
  have hc0 : (c a 0).2.1 = 0 := by
    rcases mul_eq_zero.1 (e0.trans (by ring)) with h | h
    · exact h
    · rw [h, mul_zero] at e1
      norm_num at e1
  have hc : Continuous fun x : ℝ => Real.smoothTransition (3 * x - 1) :=
    Real.smoothTransition.continuous.comp (by fun_prop)
  have h13 : Real.smoothTransition (3 * (1 / 3) - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by norm_num)
  have h23 : Real.smoothTransition (3 * (2 / 3) - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)
    hc.continuousOn (show (1 / 4 : ℝ) ∈ Icc _ _ by rw [h13, h23]; norm_num)
  obtain ⟨t₂, ht₂⟩ := intermediate_value_univ 0 1 hf (show x ∈ Icc (f 0) (f 1) by
    rw [hf0, hf1]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have ht₂' := hin t₂ (by rw [ht₂]; linarith [hx.1]) (by rw [ht₂]; linarith [hx.2])
  have hturn₂ : turn 1 (f t₂) = Real.pi / 2 := by
    rw [ht₂]
    simp only [turn, hfx]
    ring
  have e2 := (hdec _ ht₂' 0).symm.trans (congrArg Prod.snd (hframe t₂ 0))
  rw [hturn₂, rotL_apply, Real.cos_pi_div_two, Real.sin_pi_div_two, hc0, zero_mul,
    Basis.finTwoProd_zero] at e2
  norm_num at e2

/-- `pt₊ ⊗ pt₋` has exactly two points.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
theorem encard_posNeg : (univ : Set posNeg.X.M).encard = 2 := by
  have h : (univ : Set ((EuclideanSpace ℝ (Fin 0)) ⊕
      (EuclideanSpace ℝ (Fin 0)))) = {Sum.inl 0, Sum.inr 0} := by
    refine (eq_univ_of_forall fun x => ?_).symm
    rcases x with x | x
    · exact Or.inl (congrArg Sum.inl (Subsingleton.elim x 0))
    · exact Or.inr (congrArg Sum.inr (Subsingleton.elim x 0))
  change (univ : Set ((EuclideanSpace ℝ (Fin 0)) ⊕ (EuclideanSpace ℝ (Fin 0)))).encard = 2
  rw [h, encard_pair Sum.inl_ne_inr]

/-- `x ↦ τ x` on `ℝ`, `τ = ±1`. -/
def flipL (τ : ℝ) (hτ : τ * τ = 1) : ℝ ≃L[ℝ] ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => τ * x
      invFun := fun x => τ * x
      map_add' := fun x y => mul_add τ x y
      map_smul' := fun c x => by simp only [smul_eq_mul, RingHom.id_apply]; ring
      left_inv := fun x => by simp only [← mul_assoc, hτ, one_mul]
      right_inv := fun x => by simp only [← mul_assoc, hτ, one_mul] }

/-- `flipL τ` multiplies by `τ` (plumbing, not about framings). -/
theorem flipL_apply (τ : ℝ) (hτ : τ * τ = 1) (x : ℝ) : flipL τ hτ x = τ * x := rfl

/-- The map of halos of the point onto a side `ι` of `pt ⊔ pt` at position `p`: `x ↦ τ x + p` on
`ℝ` and `(x, y) ↦ (τ x + p, y)` on `ℝ²` (a translation for `τ = 1`, a reflection for `τ = -1`;
helper). -/
def sideHom {σ : ℝ} (hσ : σ * σ = 1) (ι : (EuclideanSpace ℝ (Fin 0)) →
    (EuclideanSpace ℝ (Fin 0)) ⊕ (EuclideanSpace ℝ (Fin 0))) {τ : ℝ} (hτ : τ * τ = 1) (p : ℝ)
    (hp : ∀ z, two (0 : ℝ) 1 (ι z) = p) : pointHalo.Hom (twoHalo σ hσ) ι where
  low := ⟨topNbhd pointLowEmb,
    affineGerm ((ContinuousLinearEquiv.prodUnique ℝ ℝ
        (EuclideanSpace ℝ (Fin 0))).trans (flipL τ hτ)) p, fun z => by
      simp only [affineGerm, pointHalo, pointLowEmb, twoHalo, twoLowEmb, Function.comp_apply,
        ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodUnique_apply,
        ContinuousLinearEquiv.uniqueProd_apply, flipL_apply, add_zero, mul_zero, zero_add, hp]⟩
  top := ⟨topNbhd pointTopEmb,
    affineGerm ((ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 0))).trans
      ((flipL τ hτ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))) (p, 0), fun z => by
      simp only [affineGerm, pointHalo, pointTopEmb, twoHalo, twoTopEmb, Function.comp_apply,
        two_top_eq, hp, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodUnique_apply,
        ContinuousLinearEquiv.uniqueProd_apply, ContinuousLinearEquiv.prodCongr_apply,
        ContinuousLinearEquiv.refl_apply, add_zero]
      ext
      · change τ * (0 : ℝ) + p = p
        rw [mul_zero, zero_add]
      · change (0 : ℝ) + 0 = 0
        rw [add_zero]⟩
  incl_comm _ _ _ _ _ := by
    simp only [twoHalo, pointHalo, affineGerm, ContinuousLinearEquiv.refl_apply,
      ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodUnique_apply,
      ContinuousLinearEquiv.prodCongr_apply, add_zero, flipL_apply]
    ext
    · rfl
    · change (0 : ℝ) + 0 = 0
      rw [add_zero]

/-- `sideHom` carries the coorientations `e₁`, `(e₁, e₂)` of the point to those of `pt ⊔ pt` when
`τ` is the sign of the side.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
theorem sideHom_preservesCoorientation {σ : ℝ} (hσ : σ * σ = 1) (ι :
    (EuclideanSpace ℝ (Fin 0)) → (EuclideanSpace ℝ (Fin 0)) ⊕ (EuclideanSpace ℝ (Fin 0))) {τ : ℝ}
    (hτ : τ * τ = 1) (p : ℝ) (hp : ∀ z, two (0 : ℝ) 1 (ι z) = p)
    (hs : ∀ z, two σ (-σ) (ι z) = τ) : (sideHom hσ ι hτ p hp).PreservesCoorientation := by
  constructor
  · intro x
    let eL : (ℝ ×
        (EuclideanSpace ℝ (Fin 0))) ≃L[ℝ] ℝ := (ContinuousLinearEquiv.prodUnique ℝ ℝ (EuclideanSpace ℝ (Fin 0))).trans (flipL τ hτ)
    have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun q : (⊤ : Opens ℝ) => eL ((q : ℝ), (0 :
        (EuclideanSpace ℝ (Fin 0)))) + p)
        ⟨pointLowEmb.toFun x, trivial⟩ (1 : ℝ) = eL ((1 : ℝ), 0) :=
      mfderiv_opens_affine ⊤ eL p ⟨pointLowEmb.toFun x, trivial⟩ (1 : ℝ)
    have he : eL ((1 : ℝ), 0) = two σ (-σ) (ι x) := by
      simp only [eL, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodUnique_apply,
        flipL_apply, mul_one, hs]
    refine ⟨frameBasis pointLowEmb _ ![(1 : ℝ)] _ x,
      frameBasisFun twoLowEmb _ (fun x => ![two σ (-σ) x]) _ (ι x), rfl, rfl,
      fun i j _ => ⟨(1 : ℝ), ?_, ?_⟩⟩
    · exact (frameBasis_apply pointLowEmb _ _ _ x i).trans
        (congrArg _ (Matrix.cons_val_fin_one (1 : ℝ) ![] _))
    · refine (frameBasisFun_apply twoLowEmb _ _ _ (ι x) j).trans
        (congrArg Submodule.Quotient.mk ?_)
      rw [Matrix.cons_val_fin_one]
      exact he.symm.trans hd.symm
  · intro x
    let eT : ((ℝ × ℝ) ×
        (EuclideanSpace ℝ (Fin 0))) ≃L[ℝ] ℝ × ℝ := (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 0))).trans
      ((flipL τ hτ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))
    have hd : ∀ v : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
        (fun q : (⊤ : Opens (ℝ × ℝ)) => eT ((q : ℝ × ℝ), (0 : (EuclideanSpace ℝ (Fin 0)))) + (p, 0))
        ⟨pointTopEmb.toFun x, trivial⟩ v = eT (v, 0) := fun v =>
      mfderiv_opens_affine ⊤ eT (p, 0) ⟨pointTopEmb.toFun x, trivial⟩ v
    refine ⟨frameBasis pointTopEmb _ ![((1 : ℝ), (0 : ℝ)), (0, 1)] _ x,
      frameBasisFun twoTopEmb _ (fun x => ![(two σ (-σ) x, (0 : ℝ)), (0, 1)]) _ (ι x), rfl, rfl,
      fun i j hij => ⟨_, frameBasis_apply _ _ _ _ x i, ?_⟩⟩
    refine (frameBasisFun_apply twoTopEmb _ _ _ (ι x) j).trans
      (congrArg Submodule.Quotient.mk (Eq.trans ?_ (hd _).symm))
    have hc₁ : twoTopEmb.codim = 2 := by simp only [InteriorEmbedding.codim,
      InteriorEmbedding.dim, finrank_prod, finrank_self, Nat.reduceAdd, finrank_euclideanSpace,
      Fintype.card_eq_zero, tsub_zero]
    have hc₂ : pointTopEmb.codim = 2 := hc₁
    have hk : finCongr hc₁ j = finCongr hc₂ i := Fin.ext hij.symm
    have key : ∀ k : Fin 2, ![(two σ (-σ) (ι x), (0 : ℝ)), (0, 1)] k =
        eT (![((1 : ℝ), (0 : ℝ)), (0, 1)] k, 0) := by
      intro k
      fin_cases k <;> simp only [Nat.succ_eq_add_one, Nat.reduceAdd, hs, Fin.zero_eta,
        Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodUnique_apply,
        ContinuousLinearEquiv.prodCongr_apply, flipL_apply, mul_one, mul_zero,
        ContinuousLinearEquiv.refl_apply, eT]
    rw [hk]
    exact key _

/-- `pt ⊔ pt` is the disjoint union of two points: the first enters by `x ↦ σ x`, the second by
`x ↦ 1 - σ x`.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
theorem isDisjointUnion_twoPt {σ : ℝ} (hσ : σ * σ = 1) :
    point.IsDisjointUnion point (twoPt σ hσ) :=
  ⟨Sum.inl, Sum.inr,
    (IsSmoothEmbedding.sumInl : IsSmoothEmbedding 𝓘(ℝ,
        (EuclideanSpace ℝ (Fin 0))) 𝓘(ℝ, (EuclideanSpace ℝ (Fin 0))) ∞ (@Sum.inl (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0)))),
    (IsSmoothEmbedding.sumInr : IsSmoothEmbedding 𝓘(ℝ,
        (EuclideanSpace ℝ (Fin 0))) 𝓘(ℝ, (EuclideanSpace ℝ (Fin 0))) ∞ (@Sum.inr (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0)))),
    isCompl_range_inl_range_inr,
    ⟨sideHom hσ Sum.inl hσ 0 (fun _ => rfl),
      sideHom_preservesCoorientation hσ Sum.inl hσ 0 (fun _ => rfl) (fun _ => rfl)⟩,
    ⟨sideHom hσ Sum.inr ((neg_mul_neg σ σ).trans hσ) 1 (fun _ => rfl),
      sideHom_preservesCoorientation hσ Sum.inr ((neg_mul_neg σ σ).trans hσ) 1 (fun _ => rfl)
        (fun _ => rfl)⟩⟩

/-- `sideHom` carries the constant frame `b` of the point to the standard frame of
`pt ⊔ pt` when `(τ x, y)` sends `b` to `(e₁, e₂)`. -/
theorem sideHom_preservesTwoFraming {σ : ℝ} (hσ : σ * σ = 1) (ι :
    (EuclideanSpace ℝ (Fin 0)) → (EuclideanSpace ℝ (Fin 0)) ⊕ (EuclideanSpace ℝ (Fin 0))) {τ : ℝ}
    (hτ : τ * τ = 1) (p : ℝ) (hp : ∀ z, two (0 : ℝ) 1 (ι z) = p) (b : Basis (Fin 2) ℝ (ℝ × ℝ))
    (hb : ∀ i, ((τ * (b i).1, (b i).2) : ℝ × ℝ) = Basis.finTwoProd ℝ i) :
    (sideHom hσ ι hτ p hp).top.PreservesTwoFraming (stdFraming twoTopEmb)
      (framedPointOf b).framing :=
  ⟨univ, Filter.univ_mem, topNbhd _, planeFrameOf b ⊤, topNbhd _, planeFrame ⊤, rfl, rfl,
    fun y _ h₁ _ _ i => (mfderiv_opens_affine ⊤ ((ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ)
      (EuclideanSpace ℝ (Fin 0))).trans ((flipL τ hτ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))) (p, 0) ⟨y, h₁⟩
      (b i)).trans (hb i)⟩

/-- `pt₊ ⊗ pt₋` is the disjoint union of `pt₊` and `pt₋`, both inclusions preserving framings:
`pt₊` enters by the translation `x ↦ x`, `pt₋` by the reflection `x ↦ 1 - x`.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
theorem isDisjointUnion_posNeg :
    point.IsDisjointUnion point posNeg.toHaloedObject ∧
      (sideHom (one_mul 1) Sum.inl (one_mul 1) 0 fun _ => rfl).top.PreservesTwoFraming
        posNeg.framing framedPoint.framing ∧
      (sideHom (one_mul 1) Sum.inr ((neg_mul_neg 1 1).trans (one_mul 1)) 1
        fun _ => rfl).top.PreservesTwoFraming posNeg.framing negFramedPoint.framing :=
  ⟨isDisjointUnion_twoPt _,
    sideHom_preservesTwoFraming _ _ _ _ _ (Basis.finTwoProd ℝ) fun i => by
      fin_cases i <;> simp only [Basis.finTwoProd_zero, Basis.finTwoProd_one, one_mul, Fin.zero_eta,
        Fin.mk_one, Fin.isValue],
    sideHom_preservesTwoFraming _ _ _ _ _ negBasis fun i => by
      fin_cases i <;> norm_num [negBasis, Basis.isUnitSMul_apply]⟩

/-- `pt₋ ⊗ pt₊` is the disjoint union of `pt₋` and `pt₊`, both inclusions preserving framings:
`pt₋` enters by the reflection `x ↦ -x`, `pt₊` by the translation `x ↦ x + 1`.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
theorem isDisjointUnion_negPos :
    point.IsDisjointUnion point negPos.toHaloedObject ∧
      (sideHom (by norm_num : (-1 : ℝ) * -1 = 1) Sum.inl (by norm_num : (-1 : ℝ) * -1 = 1) 0
        fun _ => rfl).top.PreservesTwoFraming negPos.framing negFramedPoint.framing ∧
      (sideHom (by norm_num : (-1 : ℝ) * -1 = 1) Sum.inr
        ((neg_mul_neg _ _).trans (by norm_num : (-1 : ℝ) * -1 = 1)) 1
        fun _ => rfl).top.PreservesTwoFraming negPos.framing framedPoint.framing :=
  ⟨isDisjointUnion_twoPt _,
    sideHom_preservesTwoFraming _ _ _ _ _ negBasis fun i => by
      fin_cases i <;> norm_num [negBasis, Basis.isUnitSMul_apply],
    sideHom_preservesTwoFraming _ _ _ _ _ (Basis.finTwoProd ℝ) fun i => by
      fin_cases i <;> norm_num⟩

/-- `q₊` and `q₊⁻¹` carry different framings: at a point of `[1/3, 2/3]` where the frame of `q₊`
has turned by `π/2`, that of `q₊⁻¹` has turned by `-π/2`.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
theorem qPos_framing_ne_qPosInv : qPos.framing ≠ qPosInv.framing := by
  intro h
  have hc : Continuous fun x : ℝ => Real.smoothTransition (3 * x - 1) :=
    Real.smoothTransition.continuous.comp (by fun_prop)
  have h13 : Real.smoothTransition (3 * (1 / 3) - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by norm_num)
  have h23 : Real.smoothTransition (3 * (2 / 3) - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3) hc.continuousOn
    (show (1 / 4 : ℝ) ∈ Icc _ _ by rw [h13, h23]; norm_num)
  have h' : Quot.mk intervalTopEmb.nbhd.TwoFramingRel
      ⟨topNbhd intervalTopEmb, twistFrame (Basis.finTwoProd ℝ) 1⟩ =
      Quot.mk _ ⟨topNbhd intervalTopEmb, twistFrame (Basis.finTwoProd ℝ) (-1)⟩ := h
  have := congrArg Prod.snd (vec_eq_of_mk_eq h'
    (⟨x, ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩ : Icc (0 : ℝ) 1) 0)
  change (rotL (turn 1 x) (Basis.finTwoProd ℝ 0)).2 = (rotL (turn (-1) x) (Basis.finTwoProd ℝ 0)).2
    at this
  have t1 : turn 1 x = Real.pi / 2 := by simp only [turn, hfx]; ring
  have t2 : turn (-1) x = -(Real.pi / 2) := by simp only [turn, hfx]; ring
  rw [t1, t2, rotL_apply, rotL_apply, Basis.finTwoProd_zero, Real.sin_neg, Real.cos_neg,
    Real.sin_pi_div_two, Real.cos_pi_div_two] at this
  norm_num at this

/-- Example: the standard positively framed point `pt₊`, the point `0 ∈ ℝ ⊆ ℝ²` with its halo
and the standard frame `(e₁, e₂)` of `ℝ²` (Pstrągowski, Definition 5.8, p. 58 and Fig. 16). -/
def posFramedPoint : FramedHaloedObject := framedPoint

/-- Example: the framed interval `[0, 1] ⊆ ℝ ⊆ ℝ²` framed by `(e₁, e₂)`, the framed 1-bordism
`U(pt₊) : pt₊ → pt₊` (Pstrągowski, Definition 5.8 and Fig. 10; `isUnitCylinder_framedInterval`).
-/
def unitFramedInterval : FramedHaloedBordism framedPoint framedPoint := framedInterval

end FramedHaloedBordism

namespace ComplementaryLemmas.IsoIsotopic

open HaloedObject SmoothManifoldCat SmoothManifoldCat.CoorientedHalation FramedHaloedBordism
  FramedHaloedBordism.PointInterval ComplementaryLemmas.ScaledSquare

section FirstOrder

variable {A B : FramedHaloedObject} {w v : FramedHaloedBordism A B}
variable {α β : w.toHaloedBordism.TwoBordism v.toHaloedBordism (HaloDiffeo.refl _)
  (HaloDiffeo.refl _)}

/-- The germ of an isomorphism that carries one framing on a 2-bordism to another matches the
identifications of the source to first order.
Catalogue: qt-def-isomorphic-isotopic-framed-2-bordisms. -/
theorem mfderiv_germV_eq {F : TwoFraming w v α} {G : TwoFraming w v β}
    {φ : α.S.M → β.S.M} {χ : α.halo.Germ β.halo.Y (β.halo.emb.toFun ∘ φ)}
    (h : χ.PreservesTwoFraming G.framing F.framing) (hφ : φ ∘ α.gV = β.gV) (x : w.W.M)
    (u : w.halo.top.Y.E) :
    (mfderiv α.halo.Y.I β.halo.Y.I χ.toEmb.toFun
      ⟨α.halo.emb.toFun (α.gV x), χ.nbhd.2.1 ⟨α.gV x, rfl⟩⟩
      (mfderiv w.halo.top.Y.I α.halo.Y.I α.germV.toEmb.toFun
        ⟨w.halo.top.emb.toFun x, α.germV.nbhd.2.1 ⟨x, rfl⟩⟩ u) : β.halo.Y.E) =
      mfderiv w.halo.top.Y.I β.halo.Y.I β.germV.toEmb.toFun
        ⟨w.halo.top.emb.toFun x, β.germV.nbhd.2.1 ⟨x, rfl⟩⟩ u := by
  obtain ⟨U, w₀, U', v₀, hw, hv, hF⟩ := F.eq_src
  obtain ⟨W, w₁, W', v₁, hw', hv', hG⟩ := G.eq_src
  obtain ⟨O, hO, Z, a, Z', b, ha, hb, hχ⟩ := h
  have hx : w.halo.top.emb.toFun x ∈ range w.halo.top.emb.toFun := ⟨x, rfl⟩
  have hP : α.halo.emb.toFun (α.gV x) ∈ range α.halo.emb.toFun := ⟨_, rfl⟩
  have hQ : β.halo.emb.toFun (β.gV x) ∈ range β.halo.emb.toFun := ⟨_, rfl⟩
  have hχP : χ.toEmb.toFun ⟨α.halo.emb.toFun (α.gV x), χ.nbhd.2.1 hP⟩ =
      β.halo.emb.toFun (β.gV x) := (χ.apply_emb _).trans (congrArg _ (congrFun hφ x))
  have same : ∀ {Y : SmoothManifoldCat} {V : Opens Y.M} (f : (Y.ofOpens V).TwoFraming) {p q : Y.M}
      (hp : p ∈ V) (hq : q ∈ V) (i : Fin 2), p = q → (f.vec i ⟨p, hp⟩ : Y.E) = f.vec i ⟨q, hq⟩ := by
    rintro Y V f p q hp hq i rfl
    rfl
  have e₁ : ∀ i, (mfderiv w.halo.top.Y.I α.halo.Y.I α.germV.toEmb.toFun
      ⟨w.halo.top.emb.toFun x, α.germV.nbhd.2.1 hx⟩ (w₀.vec i ⟨_, U.2.1 hx⟩) : α.halo.Y.E) =
      a.vec i ⟨α.halo.emb.toFun (α.gV x), Z.2.1 hP⟩ := fun i =>
    (hF _ hx _ _ (α.germV.apply_emb x ▸ U'.2.1 hP) i).trans
      ((same v₀ _ (U'.2.1 hP) i (α.germV.apply_emb x)).trans
        (vec_eq_of_mk_eq_halation (hv.trans ha.symm) hP i))
  have e₂ : ∀ i, (mfderiv w.halo.top.Y.I β.halo.Y.I β.germV.toEmb.toFun
      ⟨w.halo.top.emb.toFun x, β.germV.nbhd.2.1 hx⟩ (w₀.vec i ⟨_, U.2.1 hx⟩) : β.halo.Y.E) =
      b.vec i ⟨β.halo.emb.toFun (β.gV x), Z'.2.1 hQ⟩ := fun i => by
    have h₀ : (w₀.vec i ⟨_, U.2.1 hx⟩ : w.halo.top.Y.E) = w₁.vec i ⟨_, W.2.1 hx⟩ :=
      vec_eq_of_mk_eq_halation (hw.trans hw'.symm) hx i
    exact (congrArg (fun u : w.halo.top.Y.E => (mfderiv w.halo.top.Y.I β.halo.Y.I
      β.germV.toEmb.toFun ⟨w.halo.top.emb.toFun x, β.germV.nbhd.2.1 hx⟩ u : β.halo.Y.E)) h₀).trans
      ((hG _ hx _ _ (β.germV.apply_emb x ▸ W'.2.1 hQ) i).trans
        ((same v₁ _ (W'.2.1 hQ) i (β.germV.apply_emb x)).trans
          (vec_eq_of_mk_eq_halation (hv'.trans hb.symm) hQ i)))
  have e₃ : ∀ i, (mfderiv α.halo.Y.I β.halo.Y.I χ.toEmb.toFun
      ⟨α.halo.emb.toFun (α.gV x), χ.nbhd.2.1 hP⟩ (a.vec i ⟨_, Z.2.1 hP⟩) : β.halo.Y.E) =
      b.vec i ⟨β.halo.emb.toFun (β.gV x), Z'.2.1 hQ⟩ := fun i =>
    (hχ _ (subset_of_mem_nhdsSet hO hP) _ _ (hχP ▸ Z'.2.1 hQ) i).trans (same b _ _ i hχP)
  obtain ⟨c, hc⟩ := w₀.exists_basis ⟨_, U.2.1 hx⟩
  let L₁ : w.halo.top.Y.E →L[ℝ] α.halo.Y.E := mfderiv w.halo.top.Y.I α.halo.Y.I
    α.germV.toEmb.toFun ⟨w.halo.top.emb.toFun x, α.germV.nbhd.2.1 hx⟩
  let L₂ : α.halo.Y.E →L[ℝ] β.halo.Y.E := mfderiv α.halo.Y.I β.halo.Y.I χ.toEmb.toFun
    ⟨α.halo.emb.toFun (α.gV x), χ.nbhd.2.1 hP⟩
  let L₃ : w.halo.top.Y.E →L[ℝ] β.halo.Y.E := mfderiv w.halo.top.Y.I β.halo.Y.I
    β.germV.toEmb.toFun ⟨w.halo.top.emb.toFun x, β.germV.nbhd.2.1 hx⟩
  have key : (L₂.comp L₁).toLinearMap = L₃.toLinearMap :=
    Basis.ext (show Basis (Fin 2) ℝ w.halo.top.Y.E from c) fun i => by
      have hi : (c i : w.halo.top.Y.E) = w₀.vec i ⟨_, U.2.1 hx⟩ := hc i
      exact (congrArg (L₂.comp L₁) hi).trans (((congrArg L₂ (e₁ i)).trans (e₃ i)).trans
        ((e₂ i).symm.trans (congrArg L₃ hi.symm)))
  exact DFunLike.congr_fun key u

end FirstOrder

/-- The standard framing `(e₁, e₂)` of the square, as a framing on the 2-bordism `square r hr` from
the standard framed interval to itself.
Catalogue: qt-def-isomorphic-isotopic-framed-2-bordisms. -/
def squareFraming (r : ℝˣ) (hr : 0 < (r : ℝ)) :
    TwoFraming framedInterval framedInterval (square r hr) where
  framing := stdFraming HaloedBordism.IdSquare.squareEmb
  eq_src := ⟨topNbhd _, planeFrame ⊤, topNbhd _, planeFrame ⊤, rfl, rfl, fun y _ h₁ _ _ _ =>
    mfderiv_opens_affine ⊤ (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ)
      (EuclideanSpace ℝ (Fin 0))) (0, 0) ⟨y, h₁⟩ _⟩
  eq_tgt := ⟨topNbhd _, planeFrame ⊤, topNbhd _, planeFrame ⊤, rfl, rfl, fun y _ h₁ _ _ _ =>
    mfderiv_opens_affine ⊤ (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ)
      (EuclideanSpace ℝ (Fin 0))) (0, 1) ⟨y, h₁⟩ _⟩
  constA _ := ![(0, ((r⁻¹ : ℝˣ), 0)), (0, (0, 1))]
  constB _ := ![(0, (1, 0)), (0, (0, 1))]
  eq_const := ⟨topNbhd _, planeFrame ⊤, rfl, fun a t _ j => (mfderiv_side r ⊤ _ _).trans (by
      fin_cases j <;> exact Prod.ext (by simp [planeFrame, planeFrameOf])
        (by simp [planeFrame, planeFrameOf])),
    fun b t _ j => (mfderiv_snd_add ⊤ (1, 0) _ _).trans (by
      fin_cases j
      · exact (Basis.finTwoProd_zero ℝ).symm
      · exact (Basis.finTwoProd_one ℝ).symm)⟩

/-- A change of scale in the halation of one side of the square does not change the framed
2-bordism.
Catalogue: qt-def-isomorphic-isotopic-framed-2-bordisms. -/
theorem isoIsotopic_squareFraming (r s : ℝˣ) (hr : 0 < (r : ℝ)) (hs : 0 < (s : ℝ)) :
    (squareFraming r hr).IsoIsotopic (squareFraming s hs) := by
  let h := (square r hr).halo
  have hd : ∀ y, mfderiv h.Y.I h.Y.I (Germ.refl h).toEmb.toFun y =
      ContinuousLinearMap.id ℝ h.Y.E := fun y => (hasMFDerivAt_subtypeVal_opens h.Y _ y).mfderiv
  refine ⟨Diffeomorph.refl _ _ _, Germ.refl h, squareFraming s hs, fun x => ?_, rfl, rfl, rfl, rfl,
    ⟨univ, Filter.univ_mem, topNbhd _, planeFrame ⊤, topNbhd _, planeFrame ⊤, rfl, rfl,
      fun y _ h₁ _ _ i => ?_⟩, TwoFraming.Isotopy.nonempty_refl _⟩
  · obtain ⟨_, hU, _, -, -, hb⟩ := h.coorientation.exists_frame x
    obtain ⟨b, -, hbo⟩ := hb x (mem_of_mem_nhds hU)
    refine ⟨b, b, hbo, hbo, fun i j hij => ?_⟩
    obtain rfl := Fin.ext hij
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (b i)
    exact ⟨v, hv.symm, hv.symm.trans (congrArg Submodule.Quotient.mk
      (DFunLike.congr_fun (hd ⟨h.emb.toFun x, (Germ.refl h).nbhd.2.1 ⟨x, rfl⟩⟩) v).symm)⟩
  · exact DFunLike.congr_fun (hd ⟨y, h₁⟩) _

/-- Isomorphic-isotopic framed 2-bordisms may identify the halation of the source object with that of
its copy in the side in different ways: there are two for which no germ `θ` is the identification
at the corner of both.
Catalogue: qt-def-isomorphic-isotopic-framed-2-bordisms. -/
theorem exists_isoIsotopic_of_corner_ne :
    ∃ (A B : FramedHaloedObject) (w v : FramedHaloedBordism A B)
      (α β : w.toHaloedBordism.TwoBordism v.toHaloedBordism (HaloDiffeo.refl _) (HaloDiffeo.refl _))
      (F : TwoFraming w v α) (G : TwoFraming w v β), F.IsoIsotopic G ∧
      ¬ ∃ θ : A.halo.top.Germ ⟨_, _, A.X.I.prod 𝓘(ℝ, ℝ × ℝ), A.X.M × (ℝ × ℝ)⟩
          (fun a => (a, ((0 : ℝ), (0 : ℝ)))),
        GermChainEq (range A.halo.top.emb.toFun) θ.toEmb.toFun α.germA.toEmb.toFun
          (Subtype.val : (⊤ : Opens A.halo.top.Y.M) → A.halo.top.Y.M) w.idIn.top.toEmb.toFun
          α.germV.toEmb.toFun ∧
        GermChainEq (range A.halo.top.emb.toFun) θ.toEmb.toFun β.germA.toEmb.toFun
          (Subtype.val : (⊤ : Opens A.halo.top.Y.M) → A.halo.top.Y.M) w.idIn.top.toEmb.toFun
          β.germV.toEmb.toFun := by
  refine ⟨_, _, _, _, _, _, _, _, isoIsotopic_squareFraming 1 (Units.mk0 2 two_ne_zero) (by simp)
    (by simp), ?_⟩
  rintro ⟨θ, ⟨O, hO, hα⟩, O', hO', hβ⟩
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ range framedPoint.halo.top.emb.toFun :=
    ⟨(0 : EuclideanSpace ℝ (Fin 0)), add_zero (0 : ℝ × ℝ)⟩
  have hn : O ∩ O' ∩ {y | y ∈ θ.nbhd.1} ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
    Filter.inter_mem (Filter.inter_mem (mem_nhdsSet_iff_forall.1 hO _ h0)
      (mem_nhdsSet_iff_forall.1 hO' _ h0)) (θ.nbhd.1.isOpen.mem_nhds (θ.nbhd.2.1 h0))
  have hc : Continuous fun x : ℝ => (x, (0 : ℝ)) := by fun_prop
  obtain ⟨x, ⟨⟨hxO, hxO'⟩, hxθ⟩, hx⟩ := ((Filter.eventually_of_mem (nhdsWithin_le_nhds
    (hc.continuousAt.preimage_mem_nhds hn)) fun _ h => h).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have e₁ := congrArg Prod.fst (hα (x, 0) hxO hxθ trivial trivial trivial trivial)
  have e₂ := congrArg Prod.fst (hβ (x, 0) hxO' hxθ trivial trivial trivial trivial)
  have e₁' : (θ.toEmb.toFun ⟨(x, 0), hxθ⟩).2.1 * ((1 : ℝˣ) : ℝ) = x + 0 + 0 := e₁
  have e₂' : (θ.toEmb.toFun ⟨(x, 0), hxθ⟩).2.1 * 2 = x + 0 + 0 := e₂
  rw [Units.val_one, mul_one] at e₁'
  rw [e₁'] at e₂'
  have hx' : 0 < x := hx
  linarith

end ComplementaryLemmas.IsoIsotopic
