import Canon.Geometry.Manifold.Bordism.Haloed
import Canon.Geometry.Manifold.Bordism.FramedOne
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Set Topology Manifold CategoryTheory Module TopologicalSpace
open scoped ContDiff

noncomputable section

/-- A *pro-surface*: a pro-manifold of boundaryless surfaces and smooth embeddings.
See more: Pstrągowski, Dualizable objects in bicategories, p. 55-56, prose.
Catalogue: qt-def-pro-surface. -/
structure ProSurface extends ProManifold where
  finrank_eq : ∀ i, finrank ℝ (diagram.obj i).E = 2
  boundaryless : ∀ i, BoundarylessManifold (diagram.obj i).I (diagram.obj i).M
  isSmoothEmbedding : ∀ {i j : Index} (f : i ⟶ j),
    IsSmoothEmbedding (diagram.obj i).I (diagram.obj j).I ∞ (diagram.map f).1

namespace SmoothManifoldCat
variable {X Y : SmoothManifoldCat}

/-- A *framing* of a surface `X`: a smooth global frame `(v₁, v₂)` of `TX`, a trivialisation
of the tangent bundle varying smoothly with the point (a `C^∞` local frame on all of `X`).
See more: Pstrągowski, Dualizable objects in bicategories, Definition 5.2.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 5.1 and Proposition 5.4.
Catalogue: qt-def-framing-on-a-pro-surface-and-isotopy. -/
@[ext] structure TwoFraming (X : SmoothManifoldCat) where
  /-- The frame vectors. -/ vec : Fin 2 → (x : X.M) → TangentSpace X.I x
  isLocalFrameOn : IsLocalFrameOn X.I X.E ∞ vec univ

/-- `f` *preserves the framings*, `f*v = w`: `df` carries the frame `w` to `v`.
See more: Pstrągowski, Dualizable objects in bicategories, p. 56, prose.
Catalogue: qt-def-pullback-of-a-framing-a-map-preserving-a-framing. -/
def TwoFraming.IsPullback (f : X.M → Y.M) (v : Y.TwoFraming) (w : X.TwoFraming) : Prop :=
  ∀ x i, mfderiv X.I Y.I f x (w.vec i x) = v.vec i (f x)

/-- The top (two-dimensional) halation `X̂₂` of a 2-halo.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 5.3.
Catalogue: qt-def-framed-halo. -/
def TwoHalo.top : X.TwoHalo → X.CoorientedHalation 2
  | .ofLt _ _ h₂ _ _ _ => h₂
  | .ofEq _ h₂ => h₂
end SmoothManifoldCat

namespace ProManifold
variable (X : ProManifold)

/-- Framings `vᵢ` on `Xᵢ`, `vⱼ` on `Xⱼ` agree: their restrictions to some `Xₖ` coincide.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 5.2.
Catalogue: qt-def-framing-on-a-pro-surface-and-isotopy. -/
def TwoFramingRel (p q : Σ i, (X.diagram.obj i).TwoFraming) : Prop :=
  ∃ (k : X.Index) (f : k ⟶ p.1) (g : k ⟶ q.1) (u : (X.diagram.obj k).TwoFraming),
    p.2.IsPullback (X.diagram.map f).1 u ∧ q.2.IsPullback (X.diagram.map g).1 u

/-- A *framing* of a pro-surface `X`: an element of `colim Fr(Xᵢ)`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 5.2.
Catalogue: qt-def-framing-on-a-pro-surface-and-isotopy. -/
def TwoFraming : Type := Quot X.TwoFramingRel

variable {X} in
/-- An *isotopy* `a ⇝ b` of framings: a path in `colim Fr(Xᵢ)`, through one stage.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 5.2.
Catalogue: qt-def-framing-on-a-pro-surface-and-isotopy. -/
structure TwoFraming.Isotopy (a b : X.TwoFraming) where
  /-- The stage. -/ stage : X.Index
  /-- The path. -/ toFun : unitInterval → (X.diagram.obj stage).TwoFraming
  continuous_toFun : ∀ i, Continuous fun p : unitInterval × (X.diagram.obj stage).M =>
    (⟨p.2, (toFun p.1).vec i p.2⟩ : TangentBundle (X.diagram.obj stage).I _)
  mk_zero : Quot.mk X.TwoFramingRel ⟨stage, toFun 0⟩ = a
  mk_one : Quot.mk X.TwoFramingRel ⟨stage, toFun 1⟩ = b
end ProManifold

namespace SmoothManifoldCat.CoorientedHalation
variable {X Y : SmoothManifoldCat} {k k' : ℕ}

/-- An *isomorphism of halations as pro-surfaces*: mutually inverse embedding germs under `X`.
See more: Pstrągowski, Dualizable objects in bicategories, p. 56, prose.
Catalogue: qt-def-isomorphic-halations-as-pro-surfaces. -/
structure ProSurfaceIso (h h' : X.CoorientedHalation k) where
  /-- `X̂ → X̂'`. -/ toGerm : h.Germ h'.Y h'.emb.toFun
  /-- `X̂' → X̂`. -/ invGerm : h'.Germ h.Y h.emb.toFun
  inv_comp : GermCompEq (range h.emb.toFun) toGerm.toEmb.toFun invGerm.toEmb.toFun
    (Germ.refl h).toEmb.toFun
  comp_inv : GermCompEq (range h'.emb.toFun) invGerm.toEmb.toFun toGerm.toEmb.toFun
    (Germ.refl h').toEmb.toFun

variable {h : X.CoorientedHalation k} {h' : Y.CoorientedHalation k'} {f : X.M → h'.Y.M}

/-- The germ `ψ` carries the framing `v` to `w` on `O`: `dψ (w₀ y) = v₀ (ψ y)` for representatives.
See more: Pstrągowski, Dualizable objects in bicategories, p. 56, prose.
Catalogue: qt-def-pullback-of-a-framing-a-map-preserving-a-framing. -/
def Germ.FramingEqOn (ψ : h.Germ h'.Y f) (v : h'.emb.nbhd.TwoFraming)
    (w : h.emb.nbhd.TwoFraming) (O : Set h.Y.M) : Prop :=
  ∃ (U : h.emb.NbhdIndex) (w₀ : (h.Y.ofOpens U.1).TwoFraming) (U' : h'.emb.NbhdIndex)
    (v₀ : (h'.Y.ofOpens U'.1).TwoFraming), Quot.mk _ ⟨U, w₀⟩ = w ∧ Quot.mk _ ⟨U', v₀⟩ = v ∧
    ∀ y ∈ O, ∀ (h₁ : y ∈ ψ.nbhd.1) (h₂ : y ∈ U.1) (h₃ : ψ.toEmb.toFun ⟨y, h₁⟩ ∈ U'.1) i,
      mfderiv h.Y.I h'.Y.I ψ.toEmb.toFun ⟨y, h₁⟩ (w₀.vec i ⟨y, h₂⟩) = v₀.vec i ⟨_, h₃⟩

/-- The germ `ψ` *preserves the framings*, `ψ*v = w`: on some neighbourhood of `X`.
See more: Pstrągowski, Dualizable objects in bicategories, p. 56, prose.
Catalogue: qt-def-pullback-of-a-framing-a-map-preserving-a-framing. -/
def Germ.PreservesTwoFraming (ψ : h.Germ h'.Y f) (v : h'.emb.nbhd.TwoFraming)
    (w : h.emb.nbhd.TwoFraming) : Prop :=
  ∃ O ∈ 𝓝ˢ (range h.emb.toFun), ψ.FramingEqOn v w O
end SmoothManifoldCat.CoorientedHalation

/-- A *framed halo* over `X`: a 2-halo with a framing of its top halation `X̂₂`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 5.3.
Catalogue: qt-def-framed-halo. -/
structure SmoothManifoldCat.FramedHalo (X : SmoothManifoldCat) where
  /-- The halo. -/ halo : X.TwoHalo
  /-- The framing of `X̂₂`. -/ framing : halo.top.emb.nbhd.TwoFraming

/-- A framed haloed `0`-manifold: a framing of its top halation `Â₂`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 5.8.
Catalogue: qt-def-framed-cobordism-1-dimensional. -/
structure FramedHaloedObject extends HaloedObject 0 where
  /-- The framing of `Â₂`. -/ framing : halo.top.emb.nbhd.TwoFraming

/-- A *framed 1-bordism*: a haloed 1-bordism, `Ŵ₂` framed, preserved near the ends by `f_in`,
`f_out`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 5.8.
Catalogue: qt-def-framed-cobordism-1-dimensional. -/
structure FramedHaloedBordism (A B : FramedHaloedObject) extends
    HaloedBordism A.toHaloedObject B.toHaloedObject where
  /-- The framing of `Ŵ₂`. -/ framing : halo.top.emb.nbhd.TwoFraming
  framing_in : idIn.top.PreservesTwoFraming framing A.framing
  framing_out : idOut.top.PreservesTwoFraming framing B.framing

namespace FramedHaloedBordism
open HaloedObject SmoothManifoldCat

variable {A B : FramedHaloedObject} (w v : FramedHaloedBordism A B)

/-- A *framing on `α : w ⇒ v`*: a halo framing equal to those of `w`, `v` on `w`, `v` and to the
*constant framings* `constA`, `constB` (independent of `t`) on `A × {0} × I`, `B × {0} × I`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 5.9.
See more: Pstrągowski, Dualizable objects in bicategories, p. 59-60, prose.
Catalogue: qt-def-framing-on-a-2-bordism, qt-con-constant-framing-on-a-i. -/
structure TwoFraming (α : w.toHaloedBordism.TwoBordism v.toHaloedBordism
    (HaloDiffeo.refl _) (HaloDiffeo.refl _)) where
  /-- The framing of `α̂`. -/ framing : α.halo.emb.nbhd.TwoFraming
  eq_src : α.germV.FramingEqOn framing w.framing (range w.halo.top.emb.toFun)
  eq_tgt : α.germW.FramingEqOn framing v.framing (range v.halo.top.emb.toFun)
  /-- The constant framing on `A × I`. -/ constA : A.X.M → Fin 2 → A.X.E × (ℝ × ℝ)
  /-- The constant framing on `B × I`. -/ constB : B.X.M → Fin 2 → B.X.E × (ℝ × ℝ)
  eq_const : ∃ (U : α.halo.emb.NbhdIndex) (v₀ : (α.halo.Y.ofOpens U.1).TwoFraming),
    Quot.mk _ ⟨U, v₀⟩ = framing ∧
    (∀ a (t : unitInterval) (hU : α.germA.toEmb.toFun ⟨_, α.germA.mem_nbhd a t⟩ ∈ U.1) j,
      mfderiv (A.X.I.prod 𝓘(ℝ, ℝ × ℝ)) α.halo.Y.I α.germA.toEmb.toFun
        ⟨_, α.germA.mem_nbhd a t⟩ (constA a j) = v₀.vec j ⟨_, hU⟩) ∧
    ∀ b (t : unitInterval) (hU : α.germB.toEmb.toFun ⟨_, α.germB.mem_nbhd b t⟩ ∈ U.1) j,
      mfderiv (B.X.I.prod 𝓘(ℝ, ℝ × ℝ)) α.halo.Y.I α.germB.toEmb.toFun
        ⟨_, α.germB.mem_nbhd b t⟩ (constB b j) = v₀.vec j ⟨_, hU⟩

variable {w v} {α β : w.toHaloedBordism.TwoBordism v.toHaloedBordism (HaloDiffeo.refl _)
  (HaloDiffeo.refl _)}

/-- An *isotopy of framings on `α`*: of halo framings, a framing on `α` at every time.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 5.9.
Catalogue: qt-def-framing-on-a-2-bordism. -/
structure TwoFraming.Isotopy (F G : TwoFraming w v α) extends F.framing.Isotopy G.framing where
  rel_boundary : ∀ t, ∃ H : TwoFraming w v α, H.framing = Quot.mk _ ⟨stage, toFun t⟩

/-- *Isomorphic-isotopic*: an isomorphism `(φ, χ)` of 2-bordisms carries `F` to a framing on `β`
that is isotopic to `G`, relative to the boundary.
The isomorphism is that of `HaloedBordism.TwoBordism.Isomorphic`: the diffeomorphism `φ` commutes
with the four boundary parametrisations, and `χ` is a germ of halations over it. The source also
wants the identifications of the boundary to be respected on the halations. That is not asked here,
because these germs carry no information on the 2-bordism; along the source and the target `χ`
still matches them to first order, since it carries one framing on a 2-bordism to another.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 5.10.
Catalogue: qt-def-isomorphic-isotopic-framed-2-bordisms. -/
def TwoFraming.IsoIsotopic (F : TwoFraming w v α) (G : TwoFraming w v β) : Prop :=
  ∃ (φ : Diffeomorph α.S.I β.S.I α.S.M β.S.M ∞)
    (χ : α.halo.Germ β.halo.Y (β.halo.emb.toFun ∘ φ)) (G' : TwoFraming w v β),
    χ.PreservesCoorientation ∧
    φ ∘ α.gV = β.gV ∧ φ ∘ α.gW = β.gW ∧ φ ∘ α.fA = β.fA ∧ φ ∘ α.fB = β.fB ∧
    χ.PreservesTwoFraming G'.framing F.framing ∧ Nonempty (G'.Isotopy G)

/-- `W = U(A)`, the object part of the identity functor `U : (Bord₂^fr)(0) → (Bord₂^fr)(1)`:
`W` is the cylinder `A × I` (`HaloedBordism.IsIdCylinder`, through `Φ`) and the framing of `Ŵ₂`
is *horizontally constant*: along a smooth map `ψ` from a neighbourhood `O ⊆ A.X.M × ℝ²` into
`Ŵ₂`, it is the pushforward of vectors independent of `t ∈ I`.
See more: Pstrągowski, Dualizable objects in bicategories, p. 61.
Catalogue: qt-con-identity-bordism-functor-u-for-framed-2-bordisms. -/
def IsUnitCylinder {A : FramedHaloedObject} (W : FramedHaloedBordism A A) : Prop :=
  ∃ Φ : Diffeomorph (A.X.I.prod (𝓡∂ 1)) W.W.I (A.X.M × unitInterval) W.W.M ∞,
    (∀ a, Φ (a, 0) = W.inclIn a) ∧ (∀ a, Φ (a, 1) = W.inclOut a) ∧
    ∃ (O : Set (A.X.M × (ℝ × ℝ))) (ψ : A.X.M × (ℝ × ℝ) → W.halo.top.Y.M)
      (c : A.X.M → Fin 2 → A.X.E × (ℝ × ℝ)) (U : W.halo.top.emb.NbhdIndex)
      (v₀ : (W.halo.top.Y.ofOpens U.1).TwoFraming),
      IsOpen O ∧ ContMDiffOn (A.X.I.prod 𝓘(ℝ, ℝ × ℝ)) W.halo.top.Y.I ∞ ψ O ∧
      Quot.mk _ ⟨U, v₀⟩ = W.framing ∧ ∀ a (t : unitInterval), (a, ((0 : ℝ), (t : ℝ))) ∈ O ∧
        ψ (a, (0, t)) = W.halo.top.emb.toFun (Φ (a, t)) ∧ ∃ hU : ψ (a, (0, t)) ∈ U.1, ∀ j,
          mfderiv (A.X.I.prod 𝓘(ℝ, ℝ × ℝ)) W.halo.top.Y.I ψ (a, (0, t)) (c a j) =
            v₀.vec j ⟨_, hU⟩
end FramedHaloedBordism

namespace FramedHaloedBordism

namespace PointInterval

open SmoothManifoldCat TopologicalSpace

variable {E E' F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The restriction of a map with derivative `g'` to an open subset has derivative `g'`. -/
theorem hasMFDerivAt_opens_comp {U : Opens E} {g : E → E'} {g' : E →L[ℝ] E'} (x : U)
    (hg : HasFDerivAt g g' (x : E)) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E') (fun p : U => g p) x g' := by
  refine ⟨hg.continuousAt.comp continuous_subtype_val.continuousAt, ?_⟩
  have hx : (x : E) ∈ ((chartAt E (x : E)).subtypeRestr ⟨x⟩).target := by
    simpa only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_eq] using
      (chartAt E (x : E)).map_subtype_source (hs := ⟨x⟩) (mem_chart_source E (x : E))
  have h₁ : (extChartAt 𝓘(ℝ, E) x) x = (x : E) := by
    simp only [extChartAt, OpenPartialHomeomorph.extend, Opens.chartAt_eq, chartAt_self_eq,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, PartialHomeomorph.toFun_eq_coe,
      OpenPartialHomeomorph.coe_toPartialHomeomorph, OpenPartialHomeomorph.subtypeRestr_coe,
      OpenPartialHomeomorph.refl_apply, domRestrict_apply, id_eq]
  rw [h₁, modelWithCornersSelf_coe, range_id]
  refine HasFDerivAt.hasFDerivWithinAt ?_
  refine hg.congr_of_eventuallyEq ?_
  have ho : IsOpen ((chartAt E (x : E)).subtypeRestr ⟨x⟩).target :=
    ((chartAt E (x : E)).subtypeRestr ⟨x⟩).open_target
  filter_upwards [ho.mem_nhds hx] with y hy
  have := (chartAt E (x : E)).subtypeRestr_symm_apply ⟨x⟩ hy
  simp only [writtenInExtChartAt, extChartAt, Opens.chartAt_eq, chartAt_self_eq] at this ⊢
  simp only [Function.comp_apply, OpenPartialHomeomorph.refl_symm,
    OpenPartialHomeomorph.refl_apply, id_eq] at this
  exact congrArg g this

/-- A translation of a vector space is a chart of its maximal atlas. -/
theorem translate_mem_maximalAtlas (c : E') :
    (Homeomorph.addRight c).toOpenPartialHomeomorph ∈
      IsManifold.maximalAtlas 𝓘(ℝ, E') ∞ E' := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · have : ContDiff ℝ ∞ (fun y : E' => y + c) := by fun_prop
    simpa only [Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.coe_addRight,
      Homeomorph.toOpenPartialHomeomorph_source, contMDiffOn_iff_contDiffOn,
      contDiffOn_univ] using this
  · have : ContDiff ℝ ∞ (fun y : E' => y + -c) := by fun_prop
    simpa only [Homeomorph.addRight, Homeomorph.toOpenPartialHomeomorph_symm_apply,
      Homeomorph.homeomorph_mk_coe_symm, Equiv.addRight_symm, Equiv.coe_addRight,
      Homeomorph.toOpenPartialHomeomorph_target, contMDiffOn_iff_contDiffOn, contDiffOn_univ]
      using this

/-- An affine map `x ↦ e (x, 0) + c` on an open subset is a smooth embedding. -/
theorem isSmoothEmbedding_opens_affine (U : Opens E) (e : (E × F) ≃L[ℝ] E') (c : E') :
    IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ (fun p : U => e ((p : E), (0 : F)) + c) := by
  refine ⟨⟨F, inferInstance, inferInstance, fun x => ?_⟩, ?_⟩
  · apply IsImmersionAtOfComplement.mk_of_continuousAt (by fun_prop) e (chartAt E x)
      (Homeomorph.addRight (-c)).toOpenPartialHomeomorph (mem_chart_source E x)
      (by simp only [Homeomorph.toOpenPartialHomeomorph_source, mem_univ])
      (IsManifold.chart_mem_maximalAtlas x) (translate_mem_maximalAtlas (-c))
    intro y hy
    have hy' : y ∈ ((chartAt E (x : E)).subtypeRestr ⟨x⟩).target := by
      simp only [OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe_symm,
        preimage_id_eq, modelWithCornersSelf_coe, range_id, inter_univ, id_eq] at hy
      rwa [Opens.chartAt_eq] at hy
    have := (chartAt E (x : E)).subtypeRestr_symm_apply ⟨x⟩ hy'
    simp only [Function.comp_apply, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, id_eq, chartAt_self_eq] at this
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend, PartialEquiv.coe_trans_symm,
      PartialEquiv.coe_trans]
    change e ((((chartAt E x).symm y : U) : E), 0) + c + -c = e (y, 0)
    rw [Opens.chartAt_eq, chartAt_self_eq, this, add_neg_cancel_right]
  · exact (Homeomorph.addRight c).isEmbedding.comp (e.toHomeomorph.isEmbedding.comp
      ((isEmbedding_prodMkLeft (0 : F)).comp Topology.IsEmbedding.subtypeVal))

/-- An affine map `x ↦ e (x, 0) + c` is a smooth embedding. -/
theorem isSmoothEmbedding_affine (e : (E × F) ≃L[ℝ] E') (c : E') :
    IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ (fun p : E => e (p, (0 : F)) + c) := by
  refine ⟨⟨F, inferInstance, inferInstance, fun x => ?_⟩, ?_⟩
  · apply IsImmersionAtOfComplement.mk_of_continuousAt (by fun_prop) e (chartAt E x)
      (Homeomorph.addRight (-c)).toOpenPartialHomeomorph (mem_chart_source E x)
      (by simp only [Homeomorph.toOpenPartialHomeomorph_source, mem_univ])
      (IsManifold.chart_mem_maximalAtlas x) (translate_mem_maximalAtlas (-c))
    intro y _
    simp only [OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl, PartialHomeomorph.toFun_eq_coe,
      OpenPartialHomeomorph.coe_toPartialHomeomorph, Homeomorph.toOpenPartialHomeomorph_apply,
      Homeomorph.coe_addRight, chartAt_self_eq, OpenPartialHomeomorph.refl_partialEquiv,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe, CompTriple.comp_eq, Function.comp_apply,
      add_neg_cancel_right]
  · exact (Homeomorph.addRight c).isEmbedding.comp (e.toHomeomorph.isEmbedding.comp
      (isEmbedding_prodMkLeft (0 : F)))

/-- `z ↦ (z, 0)` embeds `[0, 1]` in `ℝ²`. -/
theorem isSmoothEmbedding_Icc_prod :
    IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun z : Icc (0 : ℝ) 1 => ((z : ℝ), (0 : ℝ))) := by
  refine ⟨⟨Unit × ℝ, inferInstance, inferInstance, fun z => ?_⟩, ?_⟩
  · have h := (isImmersionOfComplement_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)) z
    let e : (EuclideanSpace ℝ (Fin 1) × (Unit × ℝ)) ≃L[ℝ] ℝ × ℝ :=
      ((ContinuousLinearEquiv.prodAssoc ℝ _ _ _).symm.trans
        (h.equiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)))
    refine IsImmersionAtOfComplement.mk_of_charts e h.domChart
      (h.codChart.prod (OpenPartialHomeomorph.refl ℝ)) h.mem_domChart_source
      ⟨h.mem_codChart_source, trivial⟩ h.domChart_mem_maximalAtlas ?_ ?_ ?_
    · have hψ := h.codChart_mem_maximalAtlas
      have h₁ := contMDiffOn_of_mem_maximalAtlas hψ
      have h₂ := contMDiffOn_symm_of_mem_maximalAtlas hψ
      rw [contMDiffOn_iff_contDiffOn] at h₁ h₂
      apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
      · rw [contMDiffOn_iff_contDiffOn]
        exact h₁.prodMap contDiffOn_id
      · rw [contMDiffOn_iff_contDiffOn]
        exact h₂.prodMap contDiffOn_id
    · intro w hw
      exact ⟨h.source_subset_preimage_source hw, trivial⟩
    · intro y hy
      have := h.writtenInCharts hy
      simp only [Function.comp_apply] at this
      simp only [Function.comp_apply, e, ContinuousLinearEquiv.trans_apply,
        ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply]
      have h' : h.codChart (((h.domChart.extend (𝓡∂ 1)).symm y : Icc (0 : ℝ) 1) : ℝ) =
          h.equiv (y, 0) := by
        simpa only [OpenPartialHomeomorph.extend, PartialEquiv.coe_trans_symm,
          PartialHomeomorph.coe_toPartialEquiv_symm,
          OpenPartialHomeomorph.coe_toPartialHomeomorph_symm,
          ModelWithCorners.toPartialEquiv_coe_symm, Function.comp_apply, PUnit.zero_eq,
          modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl,
          PartialHomeomorph.toFun_eq_coe, OpenPartialHomeomorph.coe_toPartialHomeomorph]
          using this
      simp only [OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, Function.id_comp,
        OpenPartialHomeomorph.prod_apply, OpenPartialHomeomorph.refl_apply, id_eq, h']
      rfl
  · exact (isEmbedding_prodMkLeft (0 : ℝ)).comp Topology.IsEmbedding.subtypeVal

/-- The `mfderiv` of an affine map `x ↦ e (x, 0) + c` on an open subset. -/
theorem mfderiv_opens_affine (U : Opens E) (e : (E × F) ≃L[ℝ] E') (c : E') (x : U) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (fun p : U => e ((p : E), (0 : F)) + c) x v = e (v, 0) := by
  have hg : HasFDerivAt (fun y : E => e (y, (0 : F)) + c)
      ((e : E × F →L[ℝ] E').comp (ContinuousLinearMap.inl ℝ E F)) (x : E) :=
    ((e : E × F →L[ℝ] E').hasFDerivAt.comp _
      (hasFDerivAt_prodMk_left (x : E) (0 : F))).add_const c
  rw [(hasMFDerivAt_opens_comp x hg).mfderiv]
  rfl

/-- The velocity at `0` of the line `t ↦ t • u + c` is `u`. -/
theorem mfderiv_line (u c : E') :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E') (fun t : ℝ => t • u + c) 0 (1 : ℝ) = u := by
  have h : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E') (fun t : ℝ => t • u + c) 0
      ((ContinuousLinearMap.id ℝ ℝ).smulRight u) :=
    (((hasFDerivAt_id (0 : ℝ)).smul_const u).add_const c).hasMFDerivAt
  rw [h.mfderiv]
  exact one_smul ℝ u

/-- A constant vector along a continuous map into a vector space is a continuous section. -/
theorem continuous_constVector {X : Type} [TopologicalSpace X] {f : X → E'} (hf : Continuous f)
    (v : E') : Continuous (fun x => (⟨f x, v⟩ : TangentBundle 𝓘(ℝ, E') E')) :=
  (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E')).symm.continuous.comp
    (hf.prodMk continuous_const)

/-- The inclusion `[0, 1] ⊆ ℝ` sends `a • 1` to `a`. -/
theorem mfderiv_subtypeVal_Icc_smul_one (z : Icc (0 : ℝ) 1) (a : ℝ) :
    (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) Subtype.val z (a • (1 : TangentSpace (𝓡∂ 1) z)) : ℝ) =
      a := by
  rw [map_smul, mfderiv_subtypeVal_Icc_one]
  exact mul_one a

/-- A real vector space as a smooth manifold.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 5.8 and Figure 10.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
abbrev vecCat (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    SmoothManifoldCat where
  E := E
  H := E
  I := 𝓘(ℝ, E)
  M := E

variable {X : SmoothManifoldCat} [FiniteDimensional ℝ E']

/-- The constant frame `w` is a basis of every normal space of `e`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 5.8 and Figure 10.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def IsNormalFrame (e : InteriorEmbedding X (vecCat E')) {k : ℕ} (w : Fin k → E') : Prop :=
  ∀ x, LinearIndependent ℝ (fun i => (Submodule.Quotient.mk (w i) : e.normalSpace x)) ∧
    ⊤ ≤ Submodule.span ℝ (range fun i => (Submodule.Quotient.mk (w i) : e.normalSpace x))

/-- The constant frame `w` read in the normal spaces of `e`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 5.8 and Figure 10.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def frameBasis (e : InteriorEmbedding X (vecCat E')) {k : ℕ} (hk : e.codim = k)
    (w : Fin k → E') (hw : IsNormalFrame e w) (x : X.M) :
    Module.Basis (Fin e.codim) ℝ (e.normalSpace x) :=
  (Module.Basis.mk (hw x).1 (hw x).2).reindex (finCongr hk.symm)

/-- The vectors of `frameBasis` are the classes of the frame. -/
theorem frameBasis_apply (e : InteriorEmbedding X (vecCat E')) {k : ℕ} (hk : e.codim = k)
    (w : Fin k → E') (hw : IsNormalFrame e w) (x : X.M) (i : Fin e.codim) :
    frameBasis e hk w hw x i = Submodule.Quotient.mk (w (finCongr hk i)) := by
  simp only [frameBasis, Basis.coe_reindex, Basis.coe_mk, finCongr_symm, Function.comp_apply,
    finCongr_apply]
  rfl

/-- The vectors of `frameBasis` at coordinates of equal value. -/
theorem frameBasis_apply_of_val_eq (e : InteriorEmbedding X (vecCat E')) {k : ℕ}
    (hk : e.codim = k) (w : Fin k → E') (hw : IsNormalFrame e w) (x : X.M) (i : Fin e.codim)
    (j : Fin k) (hij : i.val = j.val) :
    frameBasis e hk w hw x i = Submodule.Quotient.mk (w j) := by
  rw [frameBasis_apply]
  obtain rfl : finCongr hk i = j := Fin.ext hij
  rfl

/-- A frame complementary to the image of `de` is a normal frame. -/
theorem isNormalFrame_of (e : InteriorEmbedding X (vecCat E')) {k : ℕ} (w : Fin k → E')
    (hli : ∀ x (c : Fin k → ℝ) (u : TangentSpace X.I x),
      @id E' (mfderiv X.I 𝓘(ℝ, E') e.toFun x u) = ∑ i, c i • w i → c = 0)
    (hsp : ∀ x (v : E'), ∃ (c : Fin k → ℝ) (u : TangentSpace X.I x),
      v = @id E' (mfderiv X.I 𝓘(ℝ, E') e.toFun x u) + ∑ i, c i • w i) :
    IsNormalFrame e w := by
  intro x
  let w' : Fin k → TangentSpace 𝓘(ℝ, E') (e.toFun x) := w
  let p := LinearMap.range (mfderiv X.I 𝓘(ℝ, E') e.toFun x).toLinearMap
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : p.mkQ (∑ i, g i • w' i) = 0 := by
      rw [map_sum]
      simpa only [map_smul, Submodule.mkQ_apply] using hg
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨u, hu⟩ := h0
    exact congrFun (hli x g u hu)
  · rintro q -
    induction q using Submodule.Quotient.induction_on with | _ v => ?_
    obtain ⟨c, u, hv⟩ := hsp x v
    have hq : (Submodule.Quotient.mk v : e.normalSpace x) = p.mkQ (∑ i, c i • w' i) := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.eq]
      refine ⟨u, ?_⟩
      rw [hv]
      exact (add_sub_cancel_right (G := E') _ _).symm
    rw [hq, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul, Submodule.mkQ_apply]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

omit [FiniteDimensional ℝ E'] in
/-- Every differential out of a zero-dimensional manifold vanishes. -/
theorem mfderiv_apply_of_subsingleton (Z : SmoothManifoldCat) [Subsingleton Z.E] (f : Z.M → E')
    (x : Z.M) (u : TangentSpace Z.I x) : @id E' (mfderiv Z.I 𝓘(ℝ, E') f x u) = 0 := by
  have : Subsingleton (TangentSpace Z.I x) := ‹Subsingleton Z.E›
  rw [Subsingleton.elim u 0, map_zero]
  rfl

/-- The coorientation of `e` given by a constant frame `w`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 5.8 and Figure 10.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def frameCoorientation (e : InteriorEmbedding X (vecCat E')) {k : ℕ} (hk : e.codim = k)
    (w : Fin k → E') (hw : IsNormalFrame e w) : e.Coorientation where
  orientation x := (frameBasis e hk w hw x).orientation
  exists_frame _ := ⟨univ, Filter.univ_mem, fun i x => ⟨e.toFun x, w (finCongr hk i)⟩,
    fun _ => continuous_constVector e.isSmoothEmbedding.contMDiff.continuous _,
    fun _ _ => rfl, fun x _ => ⟨_, frameBasis_apply e hk w hw x, rfl⟩⟩

local notation "E₀" => EuclideanSpace ℝ (Fin 0)

/-- `[0, 1]` as a manifold with boundary.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 5.8 and Figure 10.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
abbrev intervalCat : SmoothManifoldCat where
  E := EuclideanSpace ℝ (Fin 1)
  H := EuclideanHalfSpace 1
  I := 𝓡∂ 1
  M := Icc (0 : ℝ) 1

/-- The whole of an interior embedding's boundaryless target, as a neighbourhood.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 5.8 and Figure 10.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def topNbhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (i : InteriorEmbedding X (vecCat E)) : i.NbhdIndex :=
  ⟨⊤, subset_univ _,
    by simp only [Opens.coe_top, ModelWithCorners.interior_eq_univ, Std.le_refl]⟩

/-- The affine germ `x ↦ e (x, 0) + c` on the whole of `E`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 5.8 and Figure 10.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def affineGerm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : (E × F) ≃L[ℝ] E') (c : E') :
    InteriorEmbedding ((vecCat E).ofOpens ⊤) (vecCat E') :=
  ⟨fun p => e ((p : E), (0 : F)) + c, isSmoothEmbedding_opens_affine ⊤ e c,
    by simp only [ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- The point `0 ∈ ℝ`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 5.8 and Figure 10.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def pointLowEmb : InteriorEmbedding (vecCat E₀) (vecCat ℝ) :=
  ⟨fun p => ContinuousLinearEquiv.uniqueProd ℝ ℝ E₀ (p, (0 : ℝ)) + 0,
    isSmoothEmbedding_affine _ _, by simp only [ContinuousLinearEquiv.uniqueProd_apply,
      add_zero, range_const, ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- The point `0 ∈ ℝ²`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 5.8 and Figure 10.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def pointTopEmb : InteriorEmbedding (vecCat E₀) (vecCat (ℝ × ℝ)) :=
  ⟨fun p => ContinuousLinearEquiv.uniqueProd ℝ (ℝ × ℝ) E₀ (p, (0 : ℝ × ℝ)) + 0,
    isSmoothEmbedding_affine _ _, by simp only [ContinuousLinearEquiv.uniqueProd_apply,
      add_zero, range_const, ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- `[0, 1] ⊆ ℝ`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 5.8 and Figure 10.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def intervalLowEmb : InteriorEmbedding intervalCat (vecCat ℝ) :=
  ⟨fun z => (z : ℝ), isSmoothEmbedding_subtypeVal_Icc, by simp only [Subtype.range_coe_subtype,
    mem_Icc, ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- `[0, 1] ⊆ ℝ × {0} ⊆ ℝ²`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 5.8 and Figure 10.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def intervalTopEmb : InteriorEmbedding intervalCat (vecCat (ℝ × ℝ)) :=
  ⟨fun z => ((z : ℝ), (0 : ℝ)), isSmoothEmbedding_Icc_prod,
    by simp only [ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- The halo `0 ∈ ℝ ⊆ ℝ²` of the point, cooriented by `e₁` and `(e₁, e₂)`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 5.8 and Figure 10.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def pointHalo : (vecCat E₀).HaloPair 0 where
  low := ⟨vecCat ℝ, pointLowEmb, by simp only [InteriorEmbedding.dim, finrank_self, zero_add],
    frameCoorientation pointLowEmb (by simp only [InteriorEmbedding.codim, InteriorEmbedding.dim,
      finrank_self, finrank_euclideanSpace, Fintype.card_eq_zero, tsub_zero]) ![(1 : ℝ)] (by
      refine isNormalFrame_of _ _ (fun x c u hu => ?_) (fun x v => ⟨![v], 0, ?_⟩)
      · rw [mfderiv_apply_of_subsingleton (vecCat E₀)] at hu
        ext i
        fin_cases i
        simpa only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue, Pi.zero_apply,
          Finset.univ_unique, Fin.default_eq_zero, Matrix.cons_val_fin_one, smul_eq_mul, mul_one,
          Finset.sum_singleton] using hu.symm
      · rw [mfderiv_apply_of_subsingleton (vecCat E₀)]
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Finset.univ_unique, Fin.default_eq_zero,
          Fin.isValue, Matrix.cons_val_fin_one, smul_eq_mul, mul_one, Finset.sum_const,
          Finset.card_singleton, one_smul, zero_add])⟩
  top := ⟨vecCat (ℝ × ℝ), pointTopEmb, by simp only [InteriorEmbedding.dim, finrank_prod,
      finrank_self, Nat.reduceAdd, zero_add],
    frameCoorientation pointTopEmb (by simp only [InteriorEmbedding.codim, InteriorEmbedding.dim,
      finrank_prod, finrank_self, Nat.reduceAdd, finrank_euclideanSpace, Fintype.card_eq_zero,
      tsub_zero]) ![((1 : ℝ), (0 : ℝ)), (0, 1)] (by
      refine isNormalFrame_of _ _ (fun x c u hu => ?_) (fun x v => ⟨![v.1, v.2], 0, ?_⟩)
      · rw [mfderiv_apply_of_subsingleton (vecCat E₀)] at hu
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.smul_mk,
          smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add] at hu
        ext i
        fin_cases i
        · exact (congrArg Prod.fst hu).symm
        · exact (congrArg Prod.snd hu).symm
      · rw [mfderiv_apply_of_subsingleton (vecCat E₀)]
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.sum_univ_two, Fin.isValue,
          Matrix.cons_val_zero, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta])⟩
  incl := ⟨topNbhd pointLowEmb, affineGerm (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) 0,
    fun _ => by simp only [Nat.reduceAdd, pointTopEmb, ContinuousLinearEquiv.uniqueProd_apply,
      Nat.succ_eq_add_one, pointLowEmb, affineGerm, ContinuousLinearEquiv.refl_apply, add_zero,
      Prod.mk_eq_zero, and_self]⟩

/-- The point as a haloed `0`-manifold.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 5.8 and Figure 10.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def point : HaloedObject 0 where
  X := vecCat E₀
  finrank_eq := by simp only [finrank_euclideanSpace, Fintype.card_eq_zero]
  compactSpace := inferInstance
  boundaryless := inferInstance
  halo := pointHalo

/-- The halo `[0, 1] ⊆ ℝ ⊆ ℝ²` of the interval, cooriented by `e₂` in `ℝ²`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 5.8 and Figure 10.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def intervalHalo : intervalCat.HaloPair 0 where
  low := ⟨vecCat ℝ, intervalLowEmb, by simp only [InteriorEmbedding.dim, finrank_self, zero_add],
    frameCoorientation intervalLowEmb (by simp only [InteriorEmbedding.codim,
      InteriorEmbedding.dim, finrank_self, finrank_euclideanSpace, Fintype.card_unique,
      tsub_self]) (Fin.elim0 : Fin 0 → ℝ) (by
      refine isNormalFrame_of _ _ (fun x c u hu => Subsingleton.elim _ _)
        (fun z v => ⟨Fin.elim0, v • (1 : TangentSpace (𝓡∂ 1) z), ?_⟩)
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      exact (mfderiv_subtypeVal_Icc_smul_one z v).symm)⟩
  top := ⟨vecCat (ℝ × ℝ), intervalTopEmb, by simp only [InteriorEmbedding.dim, finrank_prod,
      finrank_self, Nat.reduceAdd, zero_add],
    frameCoorientation intervalTopEmb (by simp only [InteriorEmbedding.codim,
      InteriorEmbedding.dim, finrank_prod, finrank_self, Nat.reduceAdd, finrank_euclideanSpace,
      Fintype.card_unique, Nat.add_one_sub_one]) ![((0 : ℝ), (1 : ℝ))] (by
      have hd : ∀ z : Icc (0 : ℝ) 1, HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ × ℝ) intervalTopEmb.toFun z
          ((ContinuousLinearMap.inl ℝ ℝ ℝ).comp (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) Subtype.val z)) :=
        fun z => (ContinuousLinearMap.inl ℝ ℝ ℝ).hasMFDerivAt.comp z
          ((contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiableAt (by simp only [ne_eq,
            WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true])).hasMFDerivAt
      refine isNormalFrame_of _ _ (fun z c u hu => ?_)
        (fun z v => ⟨![v.2], v.1 • (1 : TangentSpace (𝓡∂ 1) z), ?_⟩)
      · rw [(hd z).mfderiv] at hu
        simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Prod.smul_mk, smul_eq_mul, mul_zero,
          mul_one] at hu
        ext i
        fin_cases i
        exact (congrArg Prod.snd hu).symm
      · rw [(hd z).mfderiv]
        have h := mfderiv_subtypeVal_Icc_smul_one z v.1
        rw [Fin.sum_univ_one]
        ext
        · change v.1 = @id ℝ (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) Subtype.val z (v.1 • 1)) + v.2 * 0
          have h' : @id ℝ (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) Subtype.val z (v.1 • 1)) = v.1 := h
          rw [h', mul_zero, add_zero]
        · change v.2 = 0 + v.2 * 1
          ring)⟩
  incl := ⟨topNbhd intervalLowEmb, affineGerm (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) 0,
    fun _ => by simp only [Nat.reduceAdd, intervalTopEmb, intervalLowEmb, affineGerm,
      ContinuousLinearEquiv.refl_apply, add_zero]⟩

/-- The map of halos of the point onto the end `c` of the interval: translation by `c`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 5.8 and Figure 10.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def endHom (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    pointHalo.Hom intervalHalo (fun _ => (⟨c, hc⟩ : Icc (0 : ℝ) 1)) where
  low := ⟨topNbhd pointLowEmb, affineGerm (ContinuousLinearEquiv.prodUnique ℝ ℝ E₀) c,
    fun _ => by simp only [Nat.reduceAdd, intervalHalo, intervalLowEmb, affineGerm,
      ContinuousLinearEquiv.refl_apply, pointHalo, pointLowEmb,
      ContinuousLinearEquiv.uniqueProd_apply, Nat.succ_eq_add_one,
      ContinuousLinearEquiv.prodUnique_apply, add_zero, zero_add, Function.comp_apply]⟩
  top := ⟨topNbhd pointTopEmb,
    affineGerm (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) E₀) (c, 0),
    fun _ => by simp only [Nat.reduceAdd, intervalHalo, intervalTopEmb, affineGerm,
      ContinuousLinearEquiv.refl_apply, pointHalo, pointTopEmb,
      ContinuousLinearEquiv.uniqueProd_apply, Nat.succ_eq_add_one,
      ContinuousLinearEquiv.prodUnique_apply, add_zero, zero_add, Function.comp_apply]⟩
  incl_comm _ _ _ _ _ := by
    simp only [Nat.reduceAdd, intervalHalo, affineGerm, ContinuousLinearEquiv.refl_apply,
      pointHalo, Nat.succ_eq_add_one, ContinuousLinearEquiv.prodUnique_apply, add_zero]
    exact Prod.ext rfl (add_zero _)

/-- The interval `[0, 1] ⊆ ℝ ⊆ ℝ²` as a haloed 1-bordism from the point to itself: in-end `0`,
out-end `1`, `f_in` and `f_out` the translations by `0` and `e₁`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 5.8 and Figure 10.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def interval : HaloedBordism point point :=
  have hlow : ∀ (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (s : ℝ),
      (∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, s * t + c ∈ Icc (0 : ℝ) 1) →
      (endHom c hc).low.IsNormalTo (range intervalHalo.low.emb.toFun) s := by
    rintro c hc s ⟨ε, hε, hs⟩ x
    refine ⟨frameBasis pointLowEmb _ ![(1 : ℝ)] _ x, rfl, fun i => ?_⟩
    refine ⟨(1 : ℝ), (frameBasis_apply pointLowEmb _ _ _ x i).trans
      (congrArg _ (Matrix.cons_val_fin_one _ _ _)), fun t => t • (1 : ℝ) + c,
      by simp only [zero_smul, zero_add]; rfl, ?_, ?_, ε, hε,
      fun t ht => ⟨⟨_, hs t ht⟩, by simp only [smul_eq_mul, mul_one]; rfl⟩⟩
    · exact contMDiff_iff_contDiff.mpr (by fun_prop)
    · exact (mfderiv_line (1 : ℝ) c).trans (mfderiv_opens_affine ⊤
        (ContinuousLinearEquiv.prodUnique ℝ ℝ E₀) c ⟨pointLowEmb.toFun x, trivial⟩ (1 : ℝ)).symm
  have htop : ∀ (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (s : ℝ),
      (∃ ε > (0 : ℝ), ∀ t ∈ Ioo 0 ε, s * t + c ∈ Icc (0 : ℝ) 1) →
      (endHom c hc).IsTopNormalTo s := by
    rintro c hc s ⟨ε, hε, hs⟩ x
    refine ⟨frameBasis pointTopEmb _ ![((1 : ℝ), (0 : ℝ)), (0, 1)] _ x, rfl, fun i => ?_⟩
    have hk : pointTopEmb.codim = 2 := by simp only [InteriorEmbedding.codim,
      InteriorEmbedding.dim, finrank_prod, finrank_self, Nat.reduceAdd, finrank_euclideanSpace,
      Fintype.card_eq_zero, tsub_zero]
    obtain ⟨j, hij⟩ : ∃ j : Fin 2, i.val = j.val := ⟨finCongr hk i, rfl⟩
    refine ⟨_, frameBasis_apply_of_val_eq _ _ _ _ x i j hij, fun hi => ?_, fun hi => ?_⟩
    · obtain rfl : j = 0 := Fin.ext (hij ▸ hi)
      refine ⟨fun t => t • ((1 : ℝ), (0 : ℝ)) + (c, 0), by simp only [Nat.reduceAdd,
          intervalHalo, intervalTopEmb, zero_smul, zero_add],
        contMDiff_iff_contDiff.mpr (by fun_prop), ?_, ε, hε,
        fun t _ => ⟨⟨t + c, trivial⟩, by simp only [Nat.reduceAdd, intervalHalo, affineGerm,
          ContinuousLinearEquiv.refl_apply, add_zero, Prod.smul_mk, smul_eq_mul, mul_one,
          mul_zero, Prod.mk_add_mk]⟩,
        fun t ht => ⟨⟨_, hs t ht⟩, by simp only [Nat.reduceAdd, intervalHalo, intervalTopEmb,
          Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero]⟩⟩
      exact (mfderiv_line _ _).trans (mfderiv_opens_affine ⊤
        (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) E₀) (c, 0) ⟨pointTopEmb.toFun x, trivial⟩
        ((1 : ℝ), (0 : ℝ))).symm
    · obtain rfl : j = 1 := Fin.ext (hij ▸ hi)
      refine ⟨frameBasis intervalTopEmb _ ![((0 : ℝ), (1 : ℝ))] _ _, rfl, fun j' => ?_⟩
      refine (frameBasis_apply intervalTopEmb _ _ _ _ j').trans
        (congrArg _ (Eq.trans ?_ (mfderiv_opens_affine ⊤
          (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) E₀) (c, 0) ⟨pointTopEmb.toFun x, trivial⟩
          ((0 : ℝ), (1 : ℝ))).symm))
      simp only [Matrix.cons_val_fin_one, ContinuousLinearEquiv.prodUnique_apply]
  { W := intervalCat
    finrank_eq := by simp only [finrank_euclideanSpace, Fintype.card_unique, zero_add]
    compactSpace := inferInstance
    halo := intervalHalo
    inclIn := fun _ => ⟨0, by simp only [mem_Icc, Std.le_refl, zero_le_one, and_self]⟩
    inclOut := fun _ => ⟨1, by simp only [mem_Icc, zero_le_one, Std.le_refl, and_self]⟩
    injective := ⟨fun _ _ _ => Subsingleton.elim (α := E₀) _ _,
      fun _ _ _ => Subsingleton.elim (α := E₀) _ _⟩
    disjoint_range := by
      rw [Set.disjoint_iff]
      rintro _ ⟨⟨_, rfl⟩, ⟨_, h⟩⟩
      exact zero_ne_one (congrArg Subtype.val h).symm
    range_union := by
      have : Nonempty point.X.M := ⟨(0 : E₀)⟩
      rw [range_const, range_const, boundary_Icc, insert_eq]
      rfl
    idIn := endHom 0 (by simp only [mem_Icc, Std.le_refl, zero_le_one, and_self])
    idIn_normal := hlow 0 _ 1 ⟨1, one_pos, fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    idIn_top_normal := htop 0 _ 1
      ⟨1, one_pos, fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    idOut := endHom 1 (by simp only [mem_Icc, zero_le_one, Std.le_refl, and_self])
    idOut_normal := hlow 1 _ (-1)
      ⟨1, one_pos, fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
    idOut_top_normal := htop 1 _ (-1)
      ⟨1, one_pos, fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩ }

end PointInterval

namespace EmptyBordism

open SmoothManifoldCat TopologicalSpace

/-- A map out of an empty manifold is a smooth embedding. -/
theorem isSmoothEmbedding_of_isEmpty {X Y : SmoothManifoldCat} [IsEmpty X.M] (f : X.M → Y.M) :
    IsSmoothEmbedding X.I Y.I ∞ f :=
  ⟨⟨PUnit, inferInstance, inferInstance, fun x => isEmptyElim x⟩,
    (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      ⟨fun s _ => by rw [Set.eq_empty_of_isEmpty (f ⁻¹' s)]; exact isOpen_empty⟩
      (fun x => isEmptyElim x)
      (fun s _ => by rw [Set.eq_empty_of_isEmpty s, image_empty]; exact isClosed_empty)
      ).isEmbedding⟩

/-- The empty manifold modelled on `ℝᵈ`.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
abbrev emptyCat (d : ℕ) : SmoothManifoldCat where
  E := EuclideanSpace ℝ (Fin d)
  H := EuclideanSpace ℝ (Fin d)
  I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
  M := Empty
  chartedSpace := ChartedSpace.empty _ _

/-- The empty embedding.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def emptyEmb (X Y : SmoothManifoldCat) [IsEmpty X.M] : InteriorEmbedding X Y :=
  ⟨isEmptyElim, isSmoothEmbedding_of_isEmpty _, fun _ ⟨x, _⟩ => isEmptyElim x⟩

/-- The empty cooriented halation of dimension `k`, in `ℝᵏ`.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def emptyHalation (X : SmoothManifoldCat) [IsEmpty X.M] (k : ℕ) : X.CoorientedHalation k :=
  ⟨PointInterval.vecCat (EuclideanSpace ℝ (Fin k)), emptyEmb _ _, finrank_euclideanSpace_fin,
    ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩⟩

/-- The germ of a halation of an empty manifold on the empty neighbourhood.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def emptyGerm {X : SmoothManifoldCat} [IsEmpty X.M] {k : ℕ} (h : X.CoorientedHalation k)
    (Y : SmoothManifoldCat) (f : X.M → Y.M) : h.Germ Y f where
  nbhd := ⟨⊥, fun _ ⟨x, _⟩ => isEmptyElim x, fun _ hy => hy.elim⟩
  toEmb := ⟨fun (y : (⊥ : Opens h.Y.M)) => y.2.elim, @isSmoothEmbedding_of_isEmpty _ _
    ⟨fun (y : (⊥ : Opens h.Y.M)) => y.2.elim⟩ _, fun _ ⟨y, _⟩ => y.2.elim⟩
  apply_emb x := isEmptyElim x

/-- The empty halo.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def emptyHaloPair (X : SmoothManifoldCat) [IsEmpty X.M] (n : ℕ) : X.HaloPair n :=
  ⟨emptyHalation X (n + 1), emptyHalation X (n + 2), emptyGerm _ _ _⟩

/-- The map of empty halos.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def emptyHaloHom {X Y : SmoothManifoldCat} [IsEmpty X.M] {n : ℕ} (hY : Y.HaloPair n)
    (φ : X.M → Y.M) : (emptyHaloPair X n).Hom hY φ :=
  ⟨emptyGerm _ _ _, emptyGerm _ _ _, fun _ h₁ => h₁.elim⟩

/-- The empty haloed `0`-manifold.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def emptyObj : HaloedObject 0 where
  X := emptyCat 0
  finrank_eq := finrank_euclideanSpace_fin
  compactSpace := inferInstanceAs (CompactSpace Empty)
  boundaryless := inferInstance
  halo := emptyHaloPair (emptyCat 0) 0

/-- The empty haloed `0`-manifold has no points. -/
instance : IsEmpty emptyObj.X.M := inferInstanceAs (IsEmpty Empty)

/-- The empty haloed 1-bordism from the empty haloed `0`-manifold to itself.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def emptyBord : HaloedBordism emptyObj emptyObj where
  W := emptyCat 1
  finrank_eq := finrank_euclideanSpace_fin
  compactSpace := inferInstanceAs (CompactSpace Empty)
  halo := emptyHaloPair (emptyCat 1) 0
  inclIn := isEmptyElim
  inclOut := isEmptyElim
  injective := ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  disjoint_range := Set.disjoint_left.2 fun _ ⟨x, _⟩ => isEmptyElim x
  range_union := by ext x; exact isEmptyElim x
  idIn := emptyHaloHom _ _
  idIn_normal x := isEmptyElim x
  idIn_top_normal x := isEmptyElim x
  idOut := emptyHaloHom _ _
  idOut_normal x := isEmptyElim x
  idOut_top_normal x := isEmptyElim x

/-- The empty haloed 1-bordism has no points. -/
instance : IsEmpty emptyBord.W.M := inferInstanceAs (IsEmpty Empty)

end EmptyBordism

section Framed

open SmoothManifoldCat SmoothManifoldCat.CoorientedHalation PointInterval EmptyBordism

local notation "E₀" => EuclideanSpace ℝ (Fin 0)

/-- The tangent-bundle trivialisation of an open subset of a vector space reads a vector as
itself (the charts of an open subset are restrictions of the identity). -/
theorem trivializationAt_opens_snd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Opens E) (x₀ x : U) (v : E) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
      (⟨x, (v : TangentSpace 𝓘(ℝ, E) x)⟩ : TangentBundle 𝓘(ℝ, E) U)).2 = v := by
  rw [TangentBundle.trivializationAt_apply]
  dsimp only
  have hx : (x : E) ∈ ((chartAt E (x : E)).subtypeRestr ⟨x⟩).target := by
    simpa only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_eq] using
      (chartAt E (x : E)).map_subtype_source (hs := ⟨x⟩) (mem_chart_source E (x : E))
  have ho : IsOpen ((chartAt E (x : E)).subtypeRestr ⟨x⟩).target :=
    ((chartAt E (x : E)).subtypeRestr ⟨x⟩).open_target
  have hxe : (chartAt E x).extend 𝓘(ℝ, E) x = (x : E) := by
    simp only [OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, Function.id_comp,
      Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe, chartAt_self_eq,
      OpenPartialHomeomorph.refl_apply, Set.domRestrict_apply, id_eq]
  have key : ((chartAt E x₀).extend 𝓘(ℝ, E) ∘ ((chartAt E x).extend 𝓘(ℝ, E)).symm)
      =ᶠ[𝓝 (x : E)] id := by
    rw [Opens.chartAt_eq] at *
    filter_upwards [ho.mem_nhds hx] with y hy
    have := (chartAt E (x : E)).subtypeRestr_symm_apply ⟨x⟩ hy
    simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, id_eq] at this
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id, id_eq]
    rw [OpenPartialHomeomorph.subtypeRestr_coe, Set.domRestrict_apply, chartAt_self_eq,
      OpenPartialHomeomorph.refl_apply, Opens.chartAt_eq]
    exact this
  rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ, hxe, key.fderiv_eq, fderiv_id]
  rfl

/-- A smooth vector field on an open subset of a vector space is a smooth section of its tangent
bundle. -/
theorem contMDiff_vecField_opens {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Opens E) (g : U → E) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ g) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun x : U => (⟨x, g x⟩ : TangentBundle 𝓘(ℝ, E) U)) := fun x₀ =>
  (Bundle.contMDiffAt_section (E := TangentSpace 𝓘(ℝ, E))
    (s := fun x : U => (g x : TangentSpace 𝓘(ℝ, E) x)) x₀).2
    ((hg x₀).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => trivializationAt_opens_snd U x₀ x (g x)))

/-- A smooth map of a vector space, restricted to an open subset, is smooth. -/
theorem contMDiff_opens_of_contDiff {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (U : Opens E) (g : E → E')
    (hg : ContDiff ℝ ∞ g) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ (fun x : U => g x) :=
  (contMDiff_iff_contDiff.2 hg).comp (contMDiff_subtype_val (I := 𝓘(ℝ, E)))

/-- A frame of `ℝ²` varying smoothly over an open subset is a smooth local frame there. -/
theorem isLocalFrameOn_opens (U : Opens (ℝ × ℝ)) (f : U → Basis (Fin 2) ℝ (ℝ × ℝ))
    (hf : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun x => f x i) :
    IsLocalFrameOn (V := TangentSpace ((vecCat (ℝ × ℝ)).ofOpens U).I)
      ((vecCat (ℝ × ℝ)).ofOpens U).I ((vecCat (ℝ × ℝ)).ofOpens U).E ∞ (fun i x => f x i) univ where
  linearIndependent {x} _ := (f x).linearIndependent
  generating {x} _ := (f x).span_eq.ge
  contMDiffOn i := (contMDiff_vecField_opens U _ (hf i)).contMDiffOn

/-- On an empty manifold every family of vector fields is a smooth local frame, Mathlib's
`IsLocalFrameOn`. -/
theorem isLocalFrameOn_of_isEmpty {X : SmoothManifoldCat} [IsEmpty X.M] {ι : Type}
    {n : WithTop ℕ∞} (vec : ι → (x : X.M) → TangentSpace X.I x) (u : Set X.M) :
    IsLocalFrameOn X.I X.E n vec u :=
  ⟨fun {x} => isEmptyElim x, fun {x} => isEmptyElim x, fun _ x => isEmptyElim x⟩

/-- The constant frame `b` on an open subset of `ℝ²`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 5.2.
Catalogue: qt-def-framing-on-a-pro-surface-and-isotopy. -/
def planeFrameOf (b : Basis (Fin 2) ℝ (ℝ × ℝ)) (U : Opens (ℝ × ℝ)) :
    ((vecCat (ℝ × ℝ)).ofOpens U).TwoFraming where
  vec i _ := b i
  isLocalFrameOn := isLocalFrameOn_opens U (fun _ => b) fun _ => contMDiff_const

/-- The standard frame `(e₁, e₂)` on an open subset of `ℝ²`.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 5.2.
Catalogue: qt-def-framing-on-a-pro-surface-and-isotopy. -/
def planeFrame (U : Opens (ℝ × ℝ)) : ((vecCat (ℝ × ℝ)).ofOpens U).TwoFraming :=
  planeFrameOf (Basis.finTwoProd ℝ) U

/-- The standard framing of the halation of an embedding into `ℝ²`: the class of `(e₁, e₂)` on
the whole plane.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 5.2.
Catalogue: qt-def-framing-on-a-pro-surface-and-isotopy. -/
def stdFraming {X : SmoothManifoldCat} (e : InteriorEmbedding X (vecCat (ℝ × ℝ))) :
    e.nbhd.TwoFraming :=
  Quot.mk _ ⟨topNbhd e, planeFrame ⊤⟩

/-- The 2-halo `[0, 1] ⊆ ℝ ⊆ ℝ²` of the interval.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 5.3.
Catalogue: qt-def-framed-halo. -/
def intervalTwoHalo : intervalCat.TwoHalo :=
  .ofLt (by simp only [finrank_euclideanSpace, Fintype.card_unique, Nat.one_lt_ofNat])
    intervalHalo.low intervalHalo.top intervalHalo.incl.nbhd intervalHalo.incl.toEmb
    intervalHalo.incl.apply_emb

/-- The standard positively framed point `pt₊`: the point `0 ∈ ℝ ⊆ ℝ²` with its halo and the
standard frame `(e₁, e₂)` of `ℝ²`.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58, prose and Figure 16.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def framedPoint : FramedHaloedObject :=
  ⟨point, stdFraming pointTopEmb⟩

/-- The framed interval `[0, 1] ⊆ ℝ ⊆ ℝ²`, a framed 1-bordism `pt₊ → pt₊` (the identity 1-cell
`U(pt₊)` of the standard framed point): `Ŵ₂ = ℝ²` framed by `(e₁, e₂)`, preserved by the
translations `f_in`, `f_out` (Pstrągowski, Definition 5.8 and Fig. 10).
See more: Pstrągowski, Dualizable objects in bicategories, Definition 5.8 and Figure 10.
Catalogue: qt-def-framed-cobordism-1-dimensional. -/
def framedInterval : FramedHaloedBordism framedPoint framedPoint where
  toHaloedBordism := interval
  framing := stdFraming intervalTopEmb
  framing_in := ⟨univ, Filter.univ_mem, topNbhd _, planeFrame ⊤, topNbhd _, planeFrame ⊤, rfl, rfl,
    fun y _ h₁ _ _ _ => mfderiv_opens_affine ⊤ (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) E₀)
      (0, 0) ⟨y, h₁⟩ _⟩
  framing_out := ⟨univ, Filter.univ_mem, topNbhd _, planeFrame ⊤, topNbhd _, planeFrame ⊤, rfl,
    rfl, fun y _ h₁ _ _ _ => mfderiv_opens_affine ⊤
      (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) E₀) (1, 0) ⟨y, h₁⟩ _⟩

/-- The empty neighbourhood of an empty manifold.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def emptyIndex {X Y : SmoothManifoldCat} [IsEmpty X.M] (e : InteriorEmbedding X Y) :
    e.NbhdIndex :=
  ⟨⊥, fun _ ⟨x, _⟩ => isEmptyElim x, fun _ hy => hy.elim⟩

/-- The (empty) framing of the empty neighbourhood.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def emptyStageFraming {X Y : SmoothManifoldCat} [IsEmpty X.M] (e : InteriorEmbedding X Y) :
    (Y.ofOpens (emptyIndex e).1).TwoFraming where
  vec _ y := y.2.elim
  isLocalFrameOn := @isLocalFrameOn_of_isEmpty (Y.ofOpens (emptyIndex e).1) ⟨fun y => y.2.elim⟩
    _ _ _ _

/-- The framing of the halation of an empty manifold, on the empty neighbourhood.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def emptyNbhdFraming {X Y : SmoothManifoldCat} [IsEmpty X.M] (e : InteriorEmbedding X Y) :
    e.nbhd.TwoFraming :=
  Quot.mk _ ⟨emptyIndex e, emptyStageFraming e⟩

/-- The empty framed haloed `0`-manifold `∅`, the target of `e` and the source of `c`.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def emptyFramedObj : FramedHaloedObject :=
  ⟨emptyObj, emptyNbhdFraming _⟩

/-- The empty framed haloed `0`-manifold has no points. -/
instance : IsEmpty emptyFramedObj.X.M := inferInstanceAs (IsEmpty Empty)

end Framed

section Generators

open SmoothManifoldCat SmoothManifoldCat.CoorientedHalation PointInterval EmptyBordism

local notation "E₀" => EuclideanSpace ℝ (Fin 0)

/-- The two-point manifold `pt ⊔ pt`.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
abbrev twoCat : SmoothManifoldCat where
  E := E₀
  H := E₀
  I := 𝓘(ℝ, E₀)
  M := E₀ ⊕ E₀

/-- The map `pt ⊔ pt → α` with values `a`, `b`.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def two {α : Type} (a b : α) : E₀ ⊕ E₀ → α := Sum.elim (fun _ => a) (fun _ => b)

/-- The two ends `0, 1` of the interval.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def twoEnds : E₀ ⊕ E₀ → Icc (0 : ℝ) 1 :=
  two ⟨0, by simp only [mem_Icc, Std.le_refl, zero_le_one, and_self]⟩
    ⟨1, by simp only [mem_Icc, zero_le_one, Std.le_refl, and_self]⟩

variable {X : SmoothManifoldCat} {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E']

/-- The frame `w x`, varying with `x`, is a basis of every normal space of `e`.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def IsNormalFrameFun (e : InteriorEmbedding X (vecCat E')) {k : ℕ} (w : X.M → Fin k → E') :
    Prop :=
  ∀ x, LinearIndependent ℝ (fun i => (Submodule.Quotient.mk (w x i) : e.normalSpace x)) ∧
    ⊤ ≤ Submodule.span ℝ (range fun i => (Submodule.Quotient.mk (w x i) : e.normalSpace x))

/-- The frame `w x` read in the normal space of `e` at `x`.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def frameBasisFun (e : InteriorEmbedding X (vecCat E')) {k : ℕ} (hk : e.codim = k)
    (w : X.M → Fin k → E') (hw : IsNormalFrameFun e w) (x : X.M) :
    Module.Basis (Fin e.codim) ℝ (e.normalSpace x) :=
  (Module.Basis.mk (hw x).1 (hw x).2).reindex (finCongr hk.symm)

/-- The rotation of `ℝ²` by the angle `θ`.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def rotL (θ : ℝ) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (Real.cos θ * p.1 - Real.sin θ * p.2, Real.sin θ * p.1 + Real.cos θ * p.2)
  invFun p := (Real.cos θ * p.1 + Real.sin θ * p.2, -(Real.sin θ * p.1) + Real.cos θ * p.2)
  map_add' p q := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' c p := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring
  left_inv p := Prod.ext (by dsimp only; linear_combination p.1 * Real.sin_sq_add_cos_sq θ)
    (by dsimp only; linear_combination p.2 * Real.sin_sq_add_cos_sq θ)
  right_inv p := Prod.ext (by dsimp only; linear_combination p.1 * Real.sin_sq_add_cos_sq θ)
    (by dsimp only; linear_combination p.2 * Real.sin_sq_add_cos_sq θ)

/-- The angle `2π k φ(x)`, `φ` the smooth transition from `0` on `x ≤ 1/3` to `1` on `x ≥ 2/3`.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def turn (k x : ℝ) : ℝ := 2 * Real.pi * k * Real.smoothTransition (3 * x - 1)

/-- Every map out of `pt ⊔ pt` is continuous. -/
theorem continuous_of_two {α : Type} [TopologicalSpace α] (f : E₀ ⊕ E₀ → α) : Continuous f :=
  continuous_sum_dom.2 ⟨continuous_of_const fun _ _ => congrArg f
      (congrArg Sum.inl (Subsingleton.elim _ _)),
    continuous_of_const fun _ _ => congrArg f (congrArg Sum.inr (Subsingleton.elim _ _))⟩

/-- `two a b` is injective when `a ≠ b`. -/
theorem two_injective {α : Type} {a b : α} (hab : a ≠ b) : Function.Injective (two a b) := by
  rintro (x | x) (y | y) h
  · exact congrArg _ (Subsingleton.elim _ _)
  · exact (hab h).elim
  · exact (hab h.symm).elim
  · exact congrArg _ (Subsingleton.elim _ _)

/-- A chart of `pt ⊔ pt` stays on one side. -/
theorem two_eq_of_mem_chart_source {α : Type} (a b : α) (x z : E₀ ⊕ E₀)
    (hz : z ∈ (chartAt E₀ x).source) : two a b z = two a b x := by
  rcases x with x | x
  · rw [ChartedSpace.sum_chartAt_inl] at hz
    simp only [OpenPartialHomeomorph.lift_openEmbedding_source, mem_image] at hz
    obtain ⟨w, -, rfl⟩ := hz
    rfl
  · rw [ChartedSpace.sum_chartAt_inr] at hz
    simp only [OpenPartialHomeomorph.lift_openEmbedding_source, mem_image] at hz
    obtain ⟨w, -, rfl⟩ := hz
    rfl

/-- Two distinct points of a vector space: a smooth embedding of `pt ⊔ pt`. -/
theorem isSmoothEmbedding_two {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {a b : E'}
    (hab : a ≠ b) : IsSmoothEmbedding 𝓘(ℝ, E₀) 𝓘(ℝ, E') ∞ (two a b) := by
  refine ⟨⟨E', inferInstance, inferInstance, fun x => ?_⟩, ?_⟩
  · apply IsImmersionAtOfComplement.mk_of_continuousAt (continuous_of_two _).continuousAt
      (ContinuousLinearEquiv.uniqueProd ℝ E' E₀) (chartAt E₀ x)
      (Homeomorph.addRight (-two a b x)).toOpenPartialHomeomorph (mem_chart_source E₀ x)
      (by simp only [Homeomorph.toOpenPartialHomeomorph_source, mem_univ])
      (IsManifold.chart_mem_maximalAtlas x) (translate_mem_maximalAtlas _)
    intro y hy
    have hy' : (chartAt E₀ x).symm y ∈ (chartAt E₀ x).source :=
      (chartAt E₀ x).map_target (by simpa only [OpenPartialHomeomorph.extend_target,
        modelWithCornersSelf_coe_symm, preimage_id_eq, modelWithCornersSelf_coe, range_id,
        inter_univ, id_eq] using hy)
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id,
      Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.coe_addRight,
      two_eq_of_mem_chart_source a b x _ hy', add_neg_cancel,
      ContinuousLinearEquiv.uniqueProd_apply]
  · exact ((continuous_of_two _).isClosedEmbedding (two_injective hab)).isEmbedding

/-- The vectors of `frameBasisFun` are the classes of the frame. -/
theorem frameBasisFun_apply (e : InteriorEmbedding X (vecCat E')) {k : ℕ} (hk : e.codim = k)
    (w : X.M → Fin k → E') (hw : IsNormalFrameFun e w) (x : X.M) (i : Fin e.codim) :
    frameBasisFun e hk w hw x i = Submodule.Quotient.mk (w x (finCongr hk i)) := by
  simp only [frameBasisFun, Basis.coe_reindex, Basis.coe_mk, finCongr_symm, Function.comp_apply,
    finCongr_apply]
  rfl

/-- The vectors of `frameBasisFun` at coordinates of equal value (plumbing, not about halos). -/
theorem frameBasisFun_apply_of_val_eq (e : InteriorEmbedding X (vecCat E')) {k : ℕ}
    (hk : e.codim = k) (w : X.M → Fin k → E') (hw : IsNormalFrameFun e w) (x : X.M)
    (i : Fin e.codim) (j : Fin k) (hij : i.val = j.val) :
    frameBasisFun e hk w hw x i = Submodule.Quotient.mk (w x j) := by
  rw [frameBasisFun_apply]
  obtain rfl : finCongr hk i = j := Fin.ext hij
  rfl

/-- A frame complementary to the image of `de` is a normal frame. -/
theorem isNormalFrameFun_of (e : InteriorEmbedding X (vecCat E')) {k : ℕ}
    (w : X.M → Fin k → E')
    (hli : ∀ x (c : Fin k → ℝ) (u : TangentSpace X.I x),
      @id E' (mfderiv X.I 𝓘(ℝ, E') e.toFun x u) = ∑ i, c i • w x i → c = 0)
    (hsp : ∀ x (v : E'), ∃ (c : Fin k → ℝ) (u : TangentSpace X.I x),
      v = @id E' (mfderiv X.I 𝓘(ℝ, E') e.toFun x u) + ∑ i, c i • w x i) :
    IsNormalFrameFun e w := by
  intro x
  let w' : Fin k → TangentSpace 𝓘(ℝ, E') (e.toFun x) := w x
  let p := LinearMap.range (mfderiv X.I 𝓘(ℝ, E') e.toFun x).toLinearMap
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : p.mkQ (∑ i, g i • w' i) = 0 := by
      rw [map_sum]
      simpa only [map_smul, Submodule.mkQ_apply] using hg
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨u, hu⟩ := h0
    exact congrFun (hli x g u hu)
  · rintro q -
    induction q using Submodule.Quotient.induction_on with | _ v => ?_
    obtain ⟨c, u, hv⟩ := hsp x v
    have hq : (Submodule.Quotient.mk v : e.normalSpace x) = p.mkQ (∑ i, c i • w' i) := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.eq]
      refine ⟨u, ?_⟩
      rw [hv]
      exact (add_sub_cancel_right (G := E') _ _).symm
    rw [hq, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul, Submodule.mkQ_apply]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- `two σ (-σ)` squares to `1` when `σ` does. -/
theorem two_sgn_mul_self {σ : ℝ} (hσ : σ * σ = 1) (x : E₀ ⊕ E₀) :
    two σ (-σ) x * two σ (-σ) x = 1 := by
  rcases x with x | x
  · exact hσ
  · exact (neg_mul_neg σ σ).trans hσ

/-- `two` into `ℝ × {0}`. -/
theorem two_top_eq (y : E₀ ⊕ E₀) :
    two ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) y = (two (0 : ℝ) 1 y, (0 : ℝ)) := by
  rcases y with y | y <;> rfl

/-- The two ends are distinct. -/
theorem twoEnds_injective : Function.Injective twoEnds :=
  two_injective fun h => zero_ne_one (congrArg Subtype.val h)

/-- The two ends are the boundary of the interval. -/
theorem range_twoEnds : range twoEnds = (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := by
  rw [boundary_Icc]
  ext z
  constructor
  · rintro ⟨x | x, rfl⟩
    exacts [Or.inl rfl, Or.inr rfl]
  · rintro (rfl | rfl)
    exacts [⟨Sum.inl 0, rfl⟩, ⟨Sum.inr 0, rfl⟩]

/-- The curve `t ↦ (s t) (±σ) + end` stays in the interval for `t ∈ (0, 1)` when `s σ = 1`. -/
theorem twoEnds_mem {σ s : ℝ} (hs : s * σ = 1) (x : E₀ ⊕ E₀) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (s * t) • two σ (-σ) x + (twoEnds x : ℝ) ∈ Icc (0 : ℝ) 1 := by
  have e : s * t * σ = t := by rw [mul_right_comm, hs, one_mul]
  rcases x with x | x
  · change s * t * σ + 0 ∈ Icc (0 : ℝ) 1
    rw [e, add_zero]
    exact ⟨ht.1.le, ht.2.le⟩
  · change s * t * -σ + 1 ∈ Icc (0 : ℝ) 1
    rw [mul_neg, e]
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- The rotation `rotL θ` in coordinates. -/
theorem rotL_apply (θ : ℝ) (p : ℝ × ℝ) : rotL θ p =
    (Real.cos θ * p.1 - Real.sin θ * p.2, Real.sin θ * p.1 + Real.cos θ * p.2) := rfl

/-- Near the ends the rotation by `turn k` (`k = ±1`) is the identity. -/
theorem rotL_turn_eq {k : ℝ} (hk : k * k = 1) {x : ℝ} (hx : x < 1 / 3 ∨ 2 / 3 < x)
    (v : ℝ × ℝ) : rotL (turn k x) v = v := by
  have h : Real.cos (turn k x) = 1 ∧ Real.sin (turn k x) = 0 := by
    rcases hx with hx | hx
    · have : turn k x = 0 := by
        simp only [turn]
        rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
      simp only [this, Real.cos_zero, Real.sin_zero, and_self]
    · have : Real.smoothTransition (3 * x - 1) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      rcases mul_self_eq_one_iff.1 hk with rfl | rfl <;>
        simp only [turn, mul_one, mul_neg, this, Real.cos_neg, Real.sin_neg, neg_zero,
          Real.cos_two_pi, Real.sin_two_pi, and_self]
  rw [rotL_apply, h.1, h.2]
  ext <;> simp only [one_mul, zero_mul, sub_zero, zero_add]

/-- The coorientation of `e` given by a continuous frame `w`.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def frameCoorientationFun (e : InteriorEmbedding X (vecCat E')) {k : ℕ} (hk : e.codim = k)
    (w : X.M → Fin k → E') (hc : ∀ i, Continuous fun x => w x i) (hw : IsNormalFrameFun e w) :
    e.Coorientation where
  orientation x := (frameBasisFun e hk w hw x).orientation
  exists_frame _ := ⟨univ, Filter.univ_mem, fun i x => ⟨e.toFun x, w x (finCongr hk i)⟩,
    fun _ => (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E')).symm.continuous.comp
      (e.isSmoothEmbedding.contMDiff.continuous.prodMk (hc _)),
    fun _ _ => rfl, fun x _ => ⟨_, frameBasisFun_apply e hk w hw x, rfl⟩⟩

/-- The points `0, 1 ∈ ℝ`.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def twoLowEmb : InteriorEmbedding twoCat (vecCat ℝ) :=
  ⟨two 0 1, isSmoothEmbedding_two zero_ne_one,
    by simp only [ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- The points `0, e₁ ∈ ℝ²`.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def twoTopEmb : InteriorEmbedding twoCat (vecCat (ℝ × ℝ)) :=
  ⟨two ((0 : ℝ), (0 : ℝ)) (1, 0), isSmoothEmbedding_two (by simp only [ne_eq, Prod.mk.injEq,
      zero_ne_one, and_true, not_false_eq_true]),
    by simp only [ModelWithCorners.interior_eq_univ, subset_univ]⟩

/-- The halo `{0, 1} ⊆ ℝ ⊆ ℝ²` of `pt ⊔ pt`, cooriented by `σ e₁` at `0`, `-σ e₁` at `1` in `ℝ`
and by `(±σ e₁, e₂)` in `ℝ²`.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def twoHalo (σ : ℝ) (hσ : σ * σ = 1) : twoCat.HaloPair 0 where
  low := ⟨vecCat ℝ, twoLowEmb, by simp only [InteriorEmbedding.dim, finrank_self, zero_add],
    frameCoorientationFun twoLowEmb (by simp only [InteriorEmbedding.codim,
      InteriorEmbedding.dim, finrank_self, finrank_euclideanSpace, Fintype.card_eq_zero,
      tsub_zero]) (fun x => ![two σ (-σ) x]) (fun _ => continuous_of_two _) (by
      refine isNormalFrameFun_of _ _ (fun x c u hu => ?_) (fun x v => ⟨![v * two σ (-σ) x], 0, ?_⟩)
      · rw [mfderiv_apply_of_subsingleton twoCat] at hu
        simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Matrix.cons_val_fin_one,
          smul_eq_mul, Finset.sum_singleton] at hu
        ext i
        fin_cases i
        calc c 0 = c 0 * two σ (-σ) x * two σ (-σ) x := by
              rw [mul_assoc, two_sgn_mul_self hσ x, mul_one]
          _ = 0 := by rw [← hu, zero_mul]
      · rw [mfderiv_apply_of_subsingleton twoCat]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Matrix.cons_val_fin_one,
          smul_eq_mul, Finset.sum_singleton, zero_add]
        rw [mul_assoc, two_sgn_mul_self hσ x, mul_one])⟩
  top := ⟨vecCat (ℝ × ℝ), twoTopEmb, by simp only [InteriorEmbedding.dim, finrank_prod,
      finrank_self, Nat.reduceAdd, zero_add],
    frameCoorientationFun twoTopEmb (by simp only [InteriorEmbedding.codim,
      InteriorEmbedding.dim, finrank_prod, finrank_self, Nat.reduceAdd, finrank_euclideanSpace,
      Fintype.card_eq_zero, tsub_zero]) (fun x => ![(two σ (-σ) x, (0 : ℝ)), (0, 1)])
      (fun _ => continuous_of_two _) (by
      refine isNormalFrameFun_of _ _ (fun x c u hu => ?_)
        (fun x v => ⟨![v.1 * two σ (-σ) x, v.2], 0, ?_⟩)
      · rw [mfderiv_apply_of_subsingleton twoCat] at hu
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.smul_mk,
          smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add] at hu
        have h1 := congrArg Prod.fst hu
        have h2 := congrArg Prod.snd hu
        simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
        ext i
        fin_cases i
        · calc c 0 = c 0 * two σ (-σ) x * two σ (-σ) x := by
                rw [mul_assoc, two_sgn_mul_self hσ x, mul_one]
            _ = 0 := by rw [← h1, zero_mul]
        · exact h2.symm
      · rw [mfderiv_apply_of_subsingleton twoCat]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.smul_mk,
          smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add]
        ext
        · simp only [mul_assoc, two_sgn_mul_self hσ x, mul_one]
        · rfl)⟩
  incl := ⟨topNbhd twoLowEmb, affineGerm (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) 0,
    fun x => by
      simp only [affineGerm, twoLowEmb, twoTopEmb, ContinuousLinearEquiv.refl_apply, add_zero,
        two_top_eq]⟩

/-- The two points `{0, 1}` as a haloed `0`-manifold (`σ = 1`: `pt₊ ⊗ pt₋`; `σ = -1`:
`pt₋ ⊗ pt₊`).
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def twoPt (σ : ℝ) (hσ : σ * σ = 1) : HaloedObject 0 where
  X := twoCat
  finrank_eq := by simp only [finrank_euclideanSpace, Fintype.card_eq_zero]
  compactSpace := inferInstance
  boundaryless := inferInstance
  halo := twoHalo σ hσ

/-- The identity germs of `ℝ` and `ℝ²`: a map of halos of `pt ⊔ pt` onto the ends of the
interval.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def twoHom (σ : ℝ) (hσ : σ * σ = 1) : (twoHalo σ hσ).Hom intervalHalo twoEnds where
  low := ⟨topNbhd twoLowEmb, affineGerm (ContinuousLinearEquiv.prodUnique ℝ ℝ E₀) 0,
    fun x => by
      rcases x with x | x <;> simp only [affineGerm, twoLowEmb, intervalHalo, intervalLowEmb,
        twoEnds, two, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
        ContinuousLinearEquiv.prodUnique_apply, add_zero, twoHalo]⟩
  top := ⟨topNbhd twoTopEmb, affineGerm (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) E₀) 0,
    fun x => by
      rcases x with x | x <;> simp only [affineGerm, twoTopEmb, intervalHalo, intervalTopEmb,
        twoEnds, two, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
        ContinuousLinearEquiv.prodUnique_apply, add_zero, twoHalo]⟩
  incl_comm _ _ _ _ _ := by
    simp only [twoHalo, intervalHalo, affineGerm, ContinuousLinearEquiv.refl_apply,
      ContinuousLinearEquiv.prodUnique_apply, add_zero]

/-- `pt₊ ⊗ pt₋`: the points `0, 1`, cooriented by `e₁`, `-e₁` (and `e₂`), framed by `(e₁, e₂)`;
`pt₊` enters by a translation, `pt₋` by the reflection `x ↦ 1 - x`, both preserving framings.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def posNeg : FramedHaloedObject := ⟨twoPt 1 (one_mul 1), stdFraming twoTopEmb⟩

/-- `pt₋ ⊗ pt₊`: the points `0, 1`, cooriented by `-e₁`, `e₁` (and `e₂`), framed by `(e₁, e₂)`.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def negPos : FramedHaloedObject := ⟨twoPt (-1) (by norm_num), stdFraming twoTopEmb⟩

/-- The elbow `e : pt₊ ⊗ pt₋ → ∅`: `[0, 1] ⊆ ℝ ⊆ ℝ²`, both ends incoming, framed `(e₁, e₂)`.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def elbowE : FramedHaloedBordism posNeg emptyFramedObj :=
  have hlow : ∀ {σ s : ℝ} (hσ : σ * σ = 1), s * σ = 1 →
      (twoHom σ hσ).low.IsNormalTo (range intervalHalo.low.emb.toFun) s := by
    intro σ s hσ hs x
    refine ⟨frameBasisFun twoLowEmb _ (fun x => ![two σ (-σ) x]) _ x, rfl, fun i => ?_⟩
    refine ⟨two σ (-σ) x, (frameBasisFun_apply _ _ _ _ x i).trans
      (congrArg _ (Matrix.cons_val_fin_one _ _ _)), fun t => t • two σ (-σ) x + (twoEnds x : ℝ),
      by simp only [zero_smul, zero_add]; rfl, ?_, ?_, 1, one_pos,
      fun t ht => ⟨⟨_, twoEnds_mem hs x ht⟩, rfl⟩⟩
    · exact contMDiff_iff_contDiff.mpr (by fun_prop)
    · exact (mfderiv_line _ _).trans (mfderiv_opens_affine ⊤
        (ContinuousLinearEquiv.prodUnique ℝ ℝ E₀) 0 ⟨twoLowEmb.toFun x, trivial⟩ _).symm
  have htop : ∀ {σ s : ℝ} (hσ : σ * σ = 1), s * σ = 1 → (twoHom σ hσ).IsTopNormalTo s := by
    intro σ s hσ hs x
    refine ⟨frameBasisFun twoTopEmb _ (fun x => ![(two σ (-σ) x, (0 : ℝ)), (0, 1)]) _ x, rfl,
      fun i => ?_⟩
    have hk : twoTopEmb.codim = 2 := by simp only [InteriorEmbedding.codim,
      InteriorEmbedding.dim, finrank_prod, finrank_self, Nat.reduceAdd, finrank_euclideanSpace,
      Fintype.card_eq_zero, tsub_zero]
    obtain ⟨j, hij⟩ : ∃ j : Fin 2, i.val = j.val := ⟨finCongr hk i, rfl⟩
    refine ⟨_, frameBasisFun_apply_of_val_eq _ _ _ _ x i j hij, fun hi => ?_, fun hi => ?_⟩
    · obtain rfl : j = 0 := Fin.ext (hij ▸ hi)
      refine ⟨fun t => t • (two σ (-σ) x, (0 : ℝ)) + ((twoEnds x : ℝ), 0),
        by simp only [zero_smul]; exact Prod.ext (zero_add _) (zero_add _),
        contMDiff_iff_contDiff.mpr (by fun_prop), ?_, 1,
        one_pos, fun t _ => ⟨⟨t • two σ (-σ) x + (twoEnds x : ℝ), trivial⟩, ?_⟩,
        fun t ht => ⟨⟨_, twoEnds_mem hs x ht⟩, ?_⟩⟩
      · exact (mfderiv_line _ _).trans (mfderiv_opens_affine ⊤
          (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) E₀) 0 ⟨twoTopEmb.toFun x, trivial⟩ _).symm
      · simp only [intervalHalo, affineGerm, ContinuousLinearEquiv.refl_apply, add_zero,
          Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk]
      · simp only [intervalHalo, intervalTopEmb, Prod.smul_mk, smul_eq_mul, mul_zero,
          Prod.mk_add_mk, add_zero]
    · obtain rfl : j = 1 := Fin.ext (hij ▸ hi)
      refine ⟨frameBasis intervalTopEmb _ ![((0 : ℝ), (1 : ℝ))] _ _, rfl, fun j' => ?_⟩
      refine (frameBasis_apply intervalTopEmb _ _ _ _ j').trans
        (congrArg _ (Eq.trans ?_ (mfderiv_opens_affine ⊤
          (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) E₀) 0 ⟨twoTopEmb.toFun x, trivial⟩
          ((0 : ℝ), (1 : ℝ))).symm))
      simp only [Matrix.cons_val_fin_one, ContinuousLinearEquiv.prodUnique_apply]
  have hfr : ∀ (σ : ℝ) (hσ : σ * σ = 1), (twoHom σ hσ).top.PreservesTwoFraming
      (stdFraming intervalTopEmb) (stdFraming twoTopEmb) := fun σ hσ =>
    ⟨univ, Filter.univ_mem, topNbhd _, planeFrame ⊤, topNbhd _, planeFrame ⊤, rfl, rfl,
      fun y _ h₁ _ _ _ => mfderiv_opens_affine ⊤
        (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) E₀) 0 ⟨y, h₁⟩ _⟩
  { W := intervalCat
    finrank_eq := by simp only [finrank_euclideanSpace, Fintype.card_unique, zero_add]
    compactSpace := inferInstance
    halo := intervalHalo
    inclIn := twoEnds
    inclOut := isEmptyElim
    injective := ⟨twoEnds_injective, fun x => isEmptyElim x⟩
    disjoint_range := Set.disjoint_right.2 fun _ ⟨x, _⟩ => isEmptyElim x
    range_union := by
      rw [range_eq_empty (isEmptyElim : emptyFramedObj.X.M → Icc (0 : ℝ) 1), union_empty]
      exact range_twoEnds
    idIn := twoHom 1 (one_mul 1)
    idIn_normal := hlow _ (one_mul 1)
    idIn_top_normal := htop _ (one_mul 1)
    idOut := emptyHaloHom _ _
    idOut_normal := fun x => isEmptyElim x
    idOut_top_normal := fun x => isEmptyElim x
    framing := stdFraming intervalTopEmb
    framing_in := hfr _ _
    framing_out := ⟨univ, Filter.univ_mem, _, _, _, _, rfl, rfl, fun _ _ h₁ => h₁.elim⟩ }

/-- The elbow `c : ∅ → pt₋ ⊗ pt₊`: `[0, 1] ⊆ ℝ ⊆ ℝ²`, both ends outgoing, framed `(e₁, e₂)`.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def elbowC : FramedHaloedBordism emptyFramedObj negPos :=
  have hlow : ∀ {σ s : ℝ} (hσ : σ * σ = 1), s * σ = 1 →
      (twoHom σ hσ).low.IsNormalTo (range intervalHalo.low.emb.toFun) s := by
    intro σ s hσ hs x
    refine ⟨frameBasisFun twoLowEmb _ (fun x => ![two σ (-σ) x]) _ x, rfl, fun i => ?_⟩
    refine ⟨two σ (-σ) x, (frameBasisFun_apply _ _ _ _ x i).trans
      (congrArg _ (Matrix.cons_val_fin_one _ _ _)), fun t => t • two σ (-σ) x + (twoEnds x : ℝ),
      by simp only [zero_smul, zero_add]; rfl, ?_, ?_, 1, one_pos,
      fun t ht => ⟨⟨_, twoEnds_mem hs x ht⟩, rfl⟩⟩
    · exact contMDiff_iff_contDiff.mpr (by fun_prop)
    · exact (mfderiv_line _ _).trans (mfderiv_opens_affine ⊤
        (ContinuousLinearEquiv.prodUnique ℝ ℝ E₀) 0 ⟨twoLowEmb.toFun x, trivial⟩ _).symm
  have htop : ∀ {σ s : ℝ} (hσ : σ * σ = 1), s * σ = 1 → (twoHom σ hσ).IsTopNormalTo s := by
    intro σ s hσ hs x
    refine ⟨frameBasisFun twoTopEmb _ (fun x => ![(two σ (-σ) x, (0 : ℝ)), (0, 1)]) _ x, rfl,
      fun i => ?_⟩
    have hk : twoTopEmb.codim = 2 := by simp only [InteriorEmbedding.codim,
      InteriorEmbedding.dim, finrank_prod, finrank_self, Nat.reduceAdd, finrank_euclideanSpace,
      Fintype.card_eq_zero, tsub_zero]
    obtain ⟨j, hij⟩ : ∃ j : Fin 2, i.val = j.val := ⟨finCongr hk i, rfl⟩
    refine ⟨_, frameBasisFun_apply_of_val_eq _ _ _ _ x i j hij, fun hi => ?_, fun hi => ?_⟩
    · obtain rfl : j = 0 := Fin.ext (hij ▸ hi)
      refine ⟨fun t => t • (two σ (-σ) x, (0 : ℝ)) + ((twoEnds x : ℝ), 0),
        by simp only [zero_smul]; exact Prod.ext (zero_add _) (zero_add _),
        contMDiff_iff_contDiff.mpr (by fun_prop), ?_, 1,
        one_pos, fun t _ => ⟨⟨t • two σ (-σ) x + (twoEnds x : ℝ), trivial⟩, ?_⟩,
        fun t ht => ⟨⟨_, twoEnds_mem hs x ht⟩, ?_⟩⟩
      · exact (mfderiv_line _ _).trans (mfderiv_opens_affine ⊤
          (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) E₀) 0 ⟨twoTopEmb.toFun x, trivial⟩ _).symm
      · simp only [intervalHalo, affineGerm, ContinuousLinearEquiv.refl_apply, add_zero,
          Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk]
      · simp only [intervalHalo, intervalTopEmb, Prod.smul_mk, smul_eq_mul, mul_zero,
          Prod.mk_add_mk, add_zero]
    · obtain rfl : j = 1 := Fin.ext (hij ▸ hi)
      refine ⟨frameBasis intervalTopEmb _ ![((0 : ℝ), (1 : ℝ))] _ _, rfl, fun j' => ?_⟩
      refine (frameBasis_apply intervalTopEmb _ _ _ _ j').trans
        (congrArg _ (Eq.trans ?_ (mfderiv_opens_affine ⊤
          (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) E₀) 0 ⟨twoTopEmb.toFun x, trivial⟩
          ((0 : ℝ), (1 : ℝ))).symm))
      simp only [Matrix.cons_val_fin_one, ContinuousLinearEquiv.prodUnique_apply]
  have hfr : ∀ (σ : ℝ) (hσ : σ * σ = 1), (twoHom σ hσ).top.PreservesTwoFraming
      (stdFraming intervalTopEmb) (stdFraming twoTopEmb) := fun σ hσ =>
    ⟨univ, Filter.univ_mem, topNbhd _, planeFrame ⊤, topNbhd _, planeFrame ⊤, rfl, rfl,
      fun y _ h₁ _ _ _ => mfderiv_opens_affine ⊤
        (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) E₀) 0 ⟨y, h₁⟩ _⟩
  { W := intervalCat
    finrank_eq := by simp only [finrank_euclideanSpace, Fintype.card_unique, zero_add]
    compactSpace := inferInstance
    halo := intervalHalo
    inclIn := isEmptyElim
    inclOut := twoEnds
    injective := ⟨fun x => isEmptyElim x, twoEnds_injective⟩
    disjoint_range := Set.disjoint_left.2 fun _ ⟨x, _⟩ => isEmptyElim x
    range_union := by
      rw [range_eq_empty (isEmptyElim : emptyFramedObj.X.M → Icc (0 : ℝ) 1), empty_union]
      exact range_twoEnds
    idIn := emptyHaloHom _ _
    idIn_normal := fun x => isEmptyElim x
    idIn_top_normal := fun x => isEmptyElim x
    idOut := twoHom (-1) (by norm_num)
    idOut_normal := hlow _ (by norm_num)
    idOut_top_normal := htop _ (by norm_num)
    framing := stdFraming intervalTopEmb
    framing_in := ⟨univ, Filter.univ_mem, _, _, _, _, rfl, rfl, fun _ _ h₁ => h₁.elim⟩
    framing_out := hfr _ _ }

/-- The frame `(-e₁, e₂)` of `ℝ²`.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def negBasis : Basis (Fin 2) ℝ (ℝ × ℝ) :=
  (Basis.finTwoProd ℝ).isUnitSMul (w := ![-1, 1]) fun i => by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, isUnit_iff_ne_zero, ne_eq, neg_eq_zero,
      one_ne_zero, not_false_eq_true]

/-- The point `0 ∈ ℝ ⊆ ℝ²` framed by the constant frame `b`.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def framedPointOf (b : Basis (Fin 2) ℝ (ℝ × ℝ)) : FramedHaloedObject :=
  ⟨point, Quot.mk _ ⟨topNbhd pointTopEmb, planeFrameOf b ⊤⟩⟩

/-- The frame `rot(turn k x) b` of `ℝ²` at `(x, y)`: `b` turned `k` times round along
`[1/3, 2/3]`.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def twistFrame (b : Basis (Fin 2) ℝ (ℝ × ℝ)) (k : ℝ) :
    ((vecCat (ℝ × ℝ)).ofOpens ⊤).TwoFraming where
  vec i y := rotL (turn k (y : ℝ × ℝ).1) (b i)
  isLocalFrameOn := isLocalFrameOn_opens ⊤ (fun y => b.map (rotL (turn k (y : ℝ × ℝ).1)))
    fun i => contMDiff_opens_of_contDiff ⊤ (fun y : ℝ × ℝ => rotL (turn k y.1) (b i)) (by
      have := Real.smoothTransition.contDiff (n := ⊤)
      have := Real.contDiff_cos (n := ∞)
      have := Real.contDiff_sin (n := ∞)
      simp only [rotL_apply, turn]
      fun_prop)

/-- The twisted interval `pt_b → pt_b`: `[0, 1] ⊆ ℝ ⊆ ℝ²` with `Ŵ₂ = ℝ²` framed by `b` turned
`k = ±1` times round along the interval (Pstrągowski Fig. 17: `q₊^{±1}` for `b = (e₁, e₂)`,
`q₋^{±1}` for `b = (-e₁, e₂)`).
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def twistedInterval (b : Basis (Fin 2) ℝ (ℝ × ℝ)) (k : ℝ) (hk : k * k = 1) :
    FramedHaloedBordism (framedPointOf b) (framedPointOf b) :=
  have htw : ∀ (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1),
      (∀ x : ℝ, |x| < 1 / 3 → x + c < 1 / 3 ∨ 2 / 3 < x + c) →
      (endHom c hc).top.PreservesTwoFraming (Quot.mk _ ⟨topNbhd intervalTopEmb, twistFrame b k⟩)
        (Quot.mk _ ⟨topNbhd pointTopEmb, planeFrameOf b ⊤⟩) := by
    intro c hc hend
    refine ⟨{y : ℝ × ℝ | |y.1| < 1 / 3},
      (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).mem_nhdsSet.2 ?_,
      topNbhd _, planeFrameOf b ⊤, topNbhd _, twistFrame b k, rfl, rfl,
      fun y hy h₁ _ _ i => ?_⟩
    · rintro _ ⟨z, rfl⟩
      change |(ContinuousLinearEquiv.uniqueProd ℝ (ℝ × ℝ) E₀ (z, 0) + 0).1| < 1 / 3
      simp only [ContinuousLinearEquiv.uniqueProd_apply, add_zero, Prod.fst_zero, abs_zero]
      norm_num
    · exact (mfderiv_opens_affine ⊤ (ContinuousLinearEquiv.prodUnique ℝ (ℝ × ℝ) E₀) (c, 0)
        ⟨y, h₁⟩ (b i)).trans (rotL_turn_eq hk (hend y.1 hy) (b i)).symm
  { toHaloedBordism := interval
    framing := Quot.mk _ ⟨topNbhd intervalTopEmb, twistFrame b k⟩
    framing_in := htw 0 _ fun x hx => Or.inl (by rw [add_zero]; exact (abs_lt.1 hx).2)
    framing_out := htw 1 _ fun x hx => Or.inr (by linarith [(abs_lt.1 hx).1]) }

/-- The standard negatively framed point `pt₋`: `0 ∈ ℝ ⊆ ℝ²` framed by `(-e₁, e₂)`.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58, prose and Figure 16.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def negFramedPoint : FramedHaloedObject := framedPointOf negBasis

/-- The generator `q₊ : pt₊ → pt₊`: the interval with the frame `(e₁, e₂)` turned once round
anticlockwise along `[1/3, 2/3]`.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def qPos : FramedHaloedBordism framedPoint framedPoint :=
  twistedInterval (Basis.finTwoProd ℝ) 1 (one_mul 1)

/-- The generator `q₊⁻¹ : pt₊ → pt₊`: the frame `(e₁, e₂)` turned once round clockwise.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def qPosInv : FramedHaloedBordism framedPoint framedPoint :=
  twistedInterval (Basis.finTwoProd ℝ) (-1) (by norm_num)

/-- The generator `q₋ : pt₋ → pt₋`: the frame `(-e₁, e₂)` turned once round anticlockwise.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def qNeg : FramedHaloedBordism negFramedPoint negFramedPoint :=
  twistedInterval (negBasis) 1 (one_mul 1)

/-- The generator `q₋⁻¹ : pt₋ → pt₋`: the frame `(-e₁, e₂)` turned once round clockwise.
See more: Pstrągowski, Dualizable objects in bicategories, p. 58-59, prose and Figure 17.
Catalogue: qt-con-generating-framed-1-bordisms-e-c-q-q-1-q-q-1. -/
def qNegInv : FramedHaloedBordism negFramedPoint negFramedPoint :=
  twistedInterval (negBasis) (-1) (by norm_num)

end Generators

end FramedHaloedBordism