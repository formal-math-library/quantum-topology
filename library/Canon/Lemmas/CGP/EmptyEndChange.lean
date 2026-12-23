/-
Changing the surfaces without points at the ends of decorated cobordisms.
-/
import Canon.Lemmas.AlgebraicTopology.PullbackOn
import Canon.Lemmas.Bordism.Relabel
import Canon.Lemmas.CGP.EmptySumGluing
import Canon.Lemmas.CGP.GluingMappingCylinder
import Canon.Lemmas.CGP.IdentityUnion
import Canon.Lemmas.CGP.RelabelIn
import Canon.Lemmas.CGP.RelabelOut
import Canon.Lemmas.CGP.ValueInvariant
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Surfaces without points at the ends

The surface of `S ⊔ A`, for a surface `A` without points, is that of `S`.  A gluing out of a surface
without points stays a gluing when the incoming end of the first piece and of the result are read
through one diffeomorphism, and a decorated cobordism beside one without points, with its ends read through
the inclusions of the first summands, is that decorated cobordism.

## Main definitions

* `CGP.DecoratedSurface.inlEmpty S A`, `CGP.DecoratedSurface.inrEmpty A S`: the diffeomorphisms
  of `S` with `S ⊔ A` and with `A ⊔ S`.

## Main results

* `CGP.DecoratedCobordism.IsGluing.relabelIn`: reading the incoming end of a gluing.
* `CGP.DecoratedCobordism.IsDisjointUnion.isDiffeomorphic_inlEmpty`,
  `CGP.DecoratedCobordism.IsDisjointUnion.isDiffeomorphic_inrEmpty`: a union with a decorated
  cobordism without points, relabelled, is the other piece.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB RibbonGraphB Set

noncomputable section

namespace CGP

variable {r : ℕ}

namespace DecoratedSurface

variable (S A : DecoratedSurface r) [IsEmpty A.surface.carrier]

/-- The diffeomorphism from the surface of `S` onto that of `S ⊔ A`, for a surface `A` without
points: the inclusion of the first summand. -/
def inlEmpty : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (S.sum A).surface.carrier :=
  (Diffeomorph.sumEmpty (𝓡 2) S.surface.carrier (M' := A.surface.carrier) ∞).symm

/-- It preserves the orientation. -/
theorem preserves_inlEmpty :
    S.surface.orientation.Preserves (S.sum A).surface.orientation (S.inlEmpty A) :=
  Manifold.Orientation.preserves_inl _ _

/-- It carries the marked points onto the marked points. -/
theorem map_inlEmpty_marks : MarkedPoint.map (S.inlEmpty A) '' S.marks = (S.sum A).marks := by
  show _ = MarkedPoint.inl '' S.marks ∪ MarkedPoint.inr '' A.marks
  rw [A.marks_eq_empty_of_isEmpty, image_empty, union_empty]
  refine image_congr fun p _ => MarkedPoint.ext_of rfl rfl (heq_of_eq ?_) rfl rfl
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L p.vec)
    (mfderiv_sumInl (I := 𝓡 2) (M' := A.surface.carrier) (q := p.pt) (p := Sum.inl p.pt))

/-- It carries base points to base points. -/
theorem inlEmpty_base_mem_range (i : Fin S.numComponentsB) :
    S.inlEmpty A (S.base i) ∈ range (S.sum A).base :=
  (S.inl_mem_range_sumBase A _).2 ⟨i, rfl⟩

/-- It pulls the class of `S ⊔ A` back to that of `S`. -/
theorem isPullbackOn_inlEmpty :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 (S.inlEmpty A)
      S.cohomologyClass (S.sum A).cohomologyClass :=
  ⟨S.sumInl A, S.mapsTo_sumInl A, fun _ => rfl, S.map_sumInl_cohomologyClass A⟩

variable (S A : DecoratedSurface r) [IsEmpty S.surface.carrier]

/-- The diffeomorphism from the surface of `A` onto that of `S ⊔ A`, for a surface `S` without
points: the inclusion of the second summand. -/
def inrEmpty : A.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (S.sum A).surface.carrier :=
  (Diffeomorph.emptySum (𝓡 2) A.surface.carrier S.surface.carrier ∞).symm

/-- It preserves the orientation. -/
theorem preserves_inrEmpty :
    A.surface.orientation.Preserves (S.sum A).surface.orientation (S.inrEmpty A) :=
  Manifold.Orientation.preserves_inr _ _

/-- It carries the marked points onto the marked points. -/
theorem map_inrEmpty_marks : MarkedPoint.map (S.inrEmpty A) '' A.marks = (S.sum A).marks := by
  show _ = MarkedPoint.inl '' S.marks ∪ MarkedPoint.inr '' A.marks
  rw [S.marks_eq_empty_of_isEmpty, image_empty, empty_union]
  refine image_congr fun p _ => MarkedPoint.ext_of rfl rfl (heq_of_eq ?_) rfl rfl
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L p.vec)
    (mfderiv_sumInr (I := 𝓡 2) (M := S.surface.carrier) (q' := p.pt))

/-- It carries base points to base points. -/
theorem inrEmpty_base_mem_range (i : Fin A.numComponentsB) :
    S.inrEmpty A (A.base i) ∈ range (S.sum A).base :=
  (S.inr_mem_range_sumBase A _).2 ⟨i, rfl⟩

/-- It pulls the class of `S ⊔ A` back to that of `A`. -/
theorem isPullbackOn_inrEmpty :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 (S.inrEmpty A)
      A.cohomologyClass (S.sum A).cohomologyClass :=
  ⟨S.sumInr A, S.mapsTo_sumInr A, fun _ => rfl, S.map_sumInr_cohomologyClass A⟩

end DecoratedSurface

namespace DecoratedCobordism

variable [NeZero r]

/-- A gluing out of a surface without points, with the incoming ends of its first piece and of
the result read through one diffeomorphism, is a gluing. -/
theorem IsGluing.relabelIn {R₀ R S T : DecoratedSurface r} [IsEmpty R₀.surface.carrier]
    [IsEmpty R.surface.carrier]
    {M₁ : DecoratedCobordism R S} {M₂ : DecoratedCobordism S T} {X : DecoratedCobordism R T}
    (h : M₁.IsGluing M₂ X) (f : R₀.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ R.surface.carrier)
    (hf : R₀.surface.orientation.Preserves R.surface.orientation f)
    (hm : MarkedPoint.map f '' R₀.marks = R.marks) (hb : ∀ i, f (R₀.base i) ∈ range R.base)
    (hc : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      R₀.cohomologyClass R.cohomologyClass) :
    (M₁.relabelIn f hf hm hb hc).IsGluing M₂ (X.relabelIn f hf hm hb hc) := by
  obtain ⟨j₁, j₂, hg, hs, hf₁, hf₂, ⟨c, h₁, h₂, h₀⟩, β, hβ, hw⟩ := h
  have hsX : (X.relabelIn f hf hm hb hc).graph.support = X.graph.support :=
    X.support_relabelInGraph f hf hm
  let κ : C(↥((X.relabelIn f hf hm hb hc).graph.support)ᶜ, ↥(X.graph.support)ᶜ) :=
    X.relabelInCompl f hf hm
  have hκ : MapsTo κ
      ((X.relabelIn f hf hm hb hc).graph.basePoints ∪
        Subtype.val ⁻¹' ((j₁ ∘ M₁.toBordismB.outEnd) '' range S.base))
      (X.graph.basePoints ∪ Subtype.val ⁻¹' ((j₁ ∘ M₁.toBordismB.outEnd) '' range S.base)) := by
    rintro w (hw | hw)
    · exact Or.inl (X.mapsTo_relabelInCompl f hf hm hb hw)
    · exact Or.inr hw
  refine ⟨j₁, j₂, hg.relabelIn f hf, ?_, hf₁, hf₂,
    ⟨relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 κ hκ c, ?_, ?_, ?_⟩,
    β, hβ, ?_⟩
  · show _ = j₁ '' (M₁.relabelIn f hf hm hb hc).graph.support ∪ _
    rw [hsX, show (M₁.relabelIn f hf hm hb hc).graph.support = M₁.graph.support from
      M₁.support_relabelInGraph f hf hm]
    exact hs
  · obtain ⟨ι, hι, hv, he⟩ := h₁
    let ι' : C(↥((M₁.relabelIn f hf hm hb hc).graph.support)ᶜ,
        ↥((X.relabelIn f hf hm hb hc).graph.support)ᶜ) :=
      ⟨fun w => ⟨(ι (M₁.relabelInCompl f hf hm w)).1,
          fun h' => (ι (M₁.relabelInCompl f hf hm w)).2 (hsX.le h')⟩,
        (continuous_subtype_val.comp (ι.continuous.comp
          (M₁.relabelInCompl f hf hm).continuous)).subtype_mk _⟩
    have hv' : ∀ w, (ι' w).1 = j₁ w.1 := fun w => hv _
    have hι' : MapsTo ι' (M₁.relabelIn f hf hm hb hc).graph.basePoints
        ((X.relabelIn f hf hm hb hc).graph.basePoints ∪
          Subtype.val ⁻¹' ((j₁ ∘ M₁.toBordismB.outEnd) '' range S.base)) := by
      rintro w (⟨y, hy, hyw⟩ | ⟨y, hy, hyw⟩)
      · refine Or.inl (Or.inl ⟨y, hy, ?_⟩)
        exact ((hg.relabelIn f hf).apply_inEnd y).symm.trans
          ((congrArg j₁ hyw).trans (hv' w).symm)
      · exact Or.inr ⟨y, hy, (congrArg j₁ hyw).trans (hv' w).symm⟩
    refine ⟨ι', hι', hv', ?_⟩
    show relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι' hι' _ = relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      (M₁.relabelInCompl f hf hm) (M₁.mapsTo_relabelInCompl f hf hm hb) M₁.cohomologyClass
    rw [← he]
    exact (relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 κ ι' hκ hι' c (hκ.comp hι')).trans
      ((relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι (M₁.relabelInCompl f hf hm) hι (M₁.mapsTo_relabelInCompl f hf hm hb) c
        (hι.comp (M₁.mapsTo_relabelInCompl f hf hm hb))).trans rfl).symm
  · obtain ⟨ι, hι, hv, he⟩ := h₂
    let ι' : C(↥(M₂.graph.support)ᶜ, ↥((X.relabelIn f hf hm hb hc).graph.support)ᶜ) :=
      ⟨fun w => ⟨(ι w).1, fun h' => (ι w).2 (hsX.le h')⟩,
        (continuous_subtype_val.comp ι.continuous).subtype_mk _⟩
    have hv' : ∀ w, (ι' w).1 = j₂ w.1 := fun w => hv _
    have hι' : MapsTo ι' M₂.graph.basePoints
        ((X.relabelIn f hf hm hb hc).graph.basePoints ∪
          Subtype.val ⁻¹' ((j₁ ∘ M₁.toBordismB.outEnd) '' range S.base)) := by
      rintro w (⟨y, hy, hyw⟩ | ⟨y, hy, hyw⟩)
      · refine Or.inr ⟨y, hy, ((hg.eq_iff _ _).2 ⟨y, rfl, rfl⟩).trans ?_⟩
        exact (congrArg j₂ hyw).trans (hv' w).symm
      · exact Or.inl (Or.inr ⟨y, hy,
          ((hg.relabelIn f hf).apply_outEnd y).symm.trans ((congrArg j₂ hyw).trans (hv' w).symm)⟩)
    refine ⟨ι', hι', hv', ?_⟩
    rw [← he]
    exact (relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 κ ι' hκ hι' c (hκ.comp hι')).trans rfl
  · obtain ⟨ι, hι, hv, he⟩ := h₀
    let ι' : C(↥((X.relabelIn f hf hm hb hc).graph.support)ᶜ,
        ↥((X.relabelIn f hf hm hb hc).graph.support)ᶜ) := ContinuousMap.id _
    refine ⟨ι', fun _ hw => Or.inl hw, fun _ => rfl, ?_⟩
    show relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι' _ _ = relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      (X.relabelInCompl f hf hm) (X.mapsTo_relabelInCompl f hf hm hb) X.cohomologyClass
    rw [← he]
    exact (relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 κ ι' hκ (fun _ hw => Or.inl hw) c (hκ.comp fun _ hw => Or.inl hw)).trans
      ((relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι (X.relabelInCompl f hf hm) hι (X.mapsTo_relabelInCompl f hf hm hb) c
          (hι.comp (X.mapsTo_relabelInCompl f hf hm hb))).trans
        (LinearMap.congr_fun (relativeCohomology.map_congr ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
          _ _ (ContinuousMap.ext fun w => Subtype.ext (hv (X.relabelInCompl f hf hm w)))) c)).symm
  · have := subsingleton_singularCohomology_surface R
    have := subsingleton_singularCohomology_surface R₀
    have hp : (M₁.relabelIn f hf hm hb hc).toBordismB.pushLagrangian R₀.lagrangian =
        M₁.toBordismB.pushLagrangian R.lagrangian := by
      rw [Subsingleton.elim R₀.lagrangian ⊤, Subsingleton.elim R.lagrangian ⊤]
      unfold BordismB.pushLagrangian
      rw [Submodule.comap_top, Submodule.comap_top]
      rfl
    show X.weight = M₁.weight + M₂.weight - _
    rw [hw, hp]

variable {E E₁ S S₁ : DecoratedSurface r} [IsEmpty E.surface.carrier] [IsEmpty E₁.surface.carrier]

/-- Let a diffeomorphism `θ` identify the manifold of `W`, with its graph, class and weight, with
that of `U`, over diffeomorphisms `e` and `f` of the ends near the boundary.  If the incoming
surfaces have no points, `U` with its ends read through `e` and `f` is diffeomorphic to `W`. -/
theorem isDiffeomorphic_relabel {W : DecoratedCobordism E S} {U : DecoratedCobordism E₁ S₁}
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₁.surface.carrier)
    (hf : S.surface.orientation.Preserves S₁.surface.orientation f)
    (hfm : MarkedPoint.map f '' S.marks = S₁.marks) (hfb : ∀ i, f (S.base i) ∈ range S₁.base)
    (hfc : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S.cohomologyClass S₁.cohomologyClass)
    (e : E.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E₁.surface.carrier)
    (he : E.surface.orientation.Preserves E₁.surface.orientation e)
    (hem : MarkedPoint.map e '' E.marks = E₁.marks) (heb : ∀ i, e (E.base i) ∈ range E₁.base)
    (hec : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 e
      E.cohomologyClass E₁.cohomologyClass)
    (θ : W.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ U.toBordismB.carrier)
    (hθ : W.toBordismB.orientation.Preserves U.toBordismB.orientation θ)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.surface.carrier, p.1.1 0 < ε →
      θ (W.toBordismB.outCollar p) = U.toBordismB.outCollar (p.1, f p.2))
    (hfig : W.graph.figure.map θ = U.graph.figure)
    (hc : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 θ
      W.cohomologyClass U.cohomologyClass)
    (hw : W.weight = U.weight) :
    W.IsDiffeomorphic
      ((U.relabelOut f hf hfm hfb hfc).relabelIn e he hem heb hec) := by
  have h₁ : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 id
      (U.relabelOut f hf hfm hfb hfc).cohomologyClass U.cohomologyClass :=
    ⟨U.relabelOutCompl f hf hfm, U.mapsTo_relabelOutCompl f hf hfm hfb, fun _ => rfl, rfl⟩
  have h₁' := h₁.symm continuous_id (fun _ => rfl)
    (fun y hy h' => hy ((U.support_relabelOutGraph f hf hfm).le h'))
    (by
      rintro y (⟨x, -, -⟩ | ⟨_, ⟨i, rfl⟩, hy⟩)
      · exact isEmptyElim x
      · exact Or.inr ⟨f.symm (S₁.base i), DecoratedSurface.symm_base_mem_range hfb i,
          (congrArg U.toBordismB.outEnd (f.apply_symm_apply _)).trans hy⟩)
  have h₂ : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 id
      ((U.relabelOut f hf hfm hfb hfc).relabelIn e he hem heb hec).cohomologyClass
      (U.relabelOut f hf hfm hfb hfc).cohomologyClass :=
    ⟨(U.relabelOut f hf hfm hfb hfc).relabelInCompl e he hem,
      (U.relabelOut f hf hfm hfb hfc).mapsTo_relabelInCompl e he hem heb, fun _ => rfl, rfl⟩
  have h₂' := h₂.symm continuous_id (fun _ => rfl)
    (fun y hy h' => hy (((U.relabelOut f hf hfm hfb hfc).support_relabelInGraph e he hem).le h'))
    (by
      rintro y (⟨x, -, -⟩ | hy)
      · exact isEmptyElim x
      · exact Or.inr hy)
  exact ⟨θ, ⟨hθ, ⟨1, one_pos, fun p => isEmptyElim p.2⟩, hout⟩,
    ManifoldFigure.IsSame.of_eq hfig, (hc.trans h₁').trans h₂', hw⟩

/-- Reading an incoming end without points through a diffeomorphism keeps the values of `Z`. -/
theorem isValue_relabelIn_iff {X : DecoratedCobordism E₁ S}
    (e : E.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E₁.surface.carrier)
    (he : E.surface.orientation.Preserves E₁.surface.orientation e)
    (hem : MarkedPoint.map e '' E.marks = E₁.marks) (heb : ∀ i, e (E.base i) ∈ range E₁.base)
    (hec : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 e
      E.cohomologyClass E₁.cohomologyClass) (v : ℂ) :
    (X.relabelIn e he hem heb hec).IsValue v ↔ X.IsValue v := by
  have h : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 id
      (X.relabelIn e he hem heb hec).cohomologyClass X.cohomologyClass :=
    ⟨X.relabelInCompl e he hem, X.mapsTo_relabelInCompl e he hem heb, fun _ => rfl, rfl⟩
  have h' := h.symm continuous_id (fun _ => rfl)
    (fun y hy h' => hy ((X.support_relabelInGraph e he hem).le h'))
    (by
      rintro y (⟨x, -, -⟩ | hy)
      · exact isEmptyElim x
      · exact Or.inr hy)
  exact ⟨fun hv => hv.of_diffeomorph (X := X.relabelIn e he hem heb hec) (X' := X) (Diffeomorph.refl _ _ _)
      (fun x => X.toBordismB.orientation.preservesAt_id x)
      (ManifoldFigure.IsSame.of_eq (ManifoldFigure.map_id _)) h rfl,
    fun hv => hv.of_diffeomorph (X := X) (X' := X.relabelIn e he hem heb hec) (Diffeomorph.refl _ _ _)
      (fun x => X.toBordismB.orientation.preservesAt_id x)
      (ManifoldFigure.IsSame.of_eq (ManifoldFigure.map_id _)) h' rfl⟩

variable {A B : DecoratedSurface r} [IsEmpty A.surface.carrier] [IsEmpty B.surface.carrier]
  {C : DecoratedCobordism A B} [IsEmpty C.toBordismB.carrier]

/-- A disjoint union of a filling `W` and a decorated cobordism of weight `0` without points,
with both ends read through the inclusions of the first summands, is `W`. -/
theorem IsDisjointUnion.isDiffeomorphic_inlEmpty {W : DecoratedCobordism E S} (hC : C.weight = 0)
    {U : DecoratedCobordism (E.sum A) (S.sum B)} (hU : W.IsDisjointUnion C U) :
    W.IsDiffeomorphic
      ((U.relabelOut (S.inlEmpty B) (S.preserves_inlEmpty B) (S.map_inlEmpty_marks B)
        (S.inlEmpty_base_mem_range B) (S.isPullbackOn_inlEmpty B)).relabelIn (E.inlEmpty A)
        (E.preserves_inlEmpty A) (E.map_inlEmpty_marks A) (E.inlEmpty_base_mem_range A)
        (E.isPullbackOn_inlEmpty A)) := by
  obtain ⟨ψ, ⟨hψo, -, δ, hδ, hout⟩, hf₁, hf₂, hc₁, -, hw⟩ := hU
  refine isDiffeomorphic_relabel _ _ _ _ _ _ _ _ _ _
    ((Diffeomorph.sumEmpty (𝓡∂ (2 + 1)) W.toBordismB.carrier
      (M' := C.toBordismB.carrier) ∞).symm.trans ψ)
    (fun x => (hψo _).comp (Manifold.Orientation.preserves_inl _ _ x)
      (ψ.mdifferentiable (by simp) _) ((ContMDiff.inl (n := 1)).mdifferentiable one_ne_zero x))
    ⟨δ, hδ, fun p hp => hout (p.1, Sum.inl p.2) hp⟩ (Prod.ext ?_ ?_) hc₁
    (by rw [hw, hC, add_zero])
  · show (W.graph.figure.map (ψ ∘ Sum.inl)).1 = U.graph.figure.1
    rw [hf₁]
    refine (union_eq_left.2 ?_).symm
    rintro _ ⟨z, -, rfl⟩
    exact isEmptyElim z.1
  · show (W.graph.figure.map (ψ ∘ Sum.inl)).2 = U.graph.figure.2
    rw [hf₂]
    refine (union_eq_left.2 ?_).symm
    rintro _ ⟨z, -, rfl⟩
    exact isEmptyElim (z.1 ⟨(0, 0), by simp [unitSquare]⟩)

/-- A disjoint union of a decorated cobordism of weight `0` without points and a filling `W`,
with both ends read through the inclusions of the second summands, is `W`. -/
theorem IsDisjointUnion.isDiffeomorphic_inrEmpty {W : DecoratedCobordism E S} (hC : C.weight = 0)
    {U : DecoratedCobordism (A.sum E) (B.sum S)} (hU : C.IsDisjointUnion W U) :
    W.IsDiffeomorphic
      ((U.relabelOut (B.inrEmpty S) (B.preserves_inrEmpty S) (B.map_inrEmpty_marks S)
        (B.inrEmpty_base_mem_range S) (B.isPullbackOn_inrEmpty S)).relabelIn (A.inrEmpty E)
        (A.preserves_inrEmpty E) (A.map_inrEmpty_marks E) (A.inrEmpty_base_mem_range E)
        (A.isPullbackOn_inrEmpty E)) := by
  obtain ⟨ψ, ⟨hψo, -, δ, hδ, hout⟩, hf₁, hf₂, -, hc₂, hw⟩ := hU
  refine isDiffeomorphic_relabel _ _ _ _ _ _ _ _ _ _
    ((Diffeomorph.emptySum (𝓡∂ (2 + 1)) W.toBordismB.carrier
      C.toBordismB.carrier ∞).symm.trans ψ)
    (fun x => (hψo _).comp (Manifold.Orientation.preserves_inr _ _ x)
      (ψ.mdifferentiable (by simp) _) ((ContMDiff.inr (n := 1)).mdifferentiable one_ne_zero x))
    ⟨δ, hδ, fun p hp => hout (p.1, Sum.inr p.2) hp⟩ (Prod.ext ?_ ?_) hc₂
    (by rw [hw, hC, zero_add])
  · show (W.graph.figure.map (ψ ∘ Sum.inr)).1 = U.graph.figure.1
    rw [hf₁]
    refine (union_eq_right.2 ?_).symm
    rintro _ ⟨z, -, rfl⟩
    exact isEmptyElim z.1
  · show (W.graph.figure.map (ψ ∘ Sum.inr)).2 = U.graph.figure.2
    rw [hf₂]
    refine (union_eq_right.2 ?_).symm
    rintro _ ⟨z, -, rfl⟩
    exact isEmptyElim (z.1 ⟨(0, 0), by simp [unitSquare]⟩)

end DecoratedCobordism

end CGP
