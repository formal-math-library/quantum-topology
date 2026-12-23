/-
Gluing decorated cobordisms with mapping cylinders.
-/
import Canon.Lemmas.AlgebraicTopology.PullbackOn
import Canon.Lemmas.Bordism.IntersectionFormDiffeomorph
import Canon.Lemmas.Bordism.Relabel
import Canon.Lemmas.CGP.CylinderComposition
import Canon.Lemmas.LinearAlgebra.MaslovEquiv
import Canon.Lemmas.CGP.RelabelIn
import Canon.Lemmas.CGP.RelabelOut
import Canon.Lemmas.CGP.RightUnit

/-!
# Gluing a decorated cobordism with a mapping cylinder

Reading the incoming end of a mapping cylinder through a diffeomorphism gives a mapping cylinder,
and the middle surface of a gluing may be read through a diffeomorphism, which changes only the
weight, and does not change it when the diffeomorphism carries the Lagrangian subspaces.  With
the right unit law, every decorated cobordism to `S` can so be glued to a mapping cylinder of
every diffeomorphism from `S` which carries the decoration; when it carries the Lagrangian
subspace too, the result is the cobordism itself with its outgoing end read through it.

## Main results

* `CGP.DecoratedSurface.isPullbackOn_symm`: the inverse of a diffeomorphism which pulls the class
  back does so too.
* `CGP.DecoratedCobordism.IsMappingCylinder.relabelIn`: relabelled mapping cylinders.
* `CGP.DecoratedCobordism.IsGluing.relabel_middle`: the middle surface of a gluing.
* `CGP.DecoratedCobordism.IsDiffeomorphic.relabelOut`: relabelling keeps diffeomorphisms.
* `CGP.DecoratedCobordism.exists_isGluing_isMappingCylinder`: the gluing with a mapping cylinder.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set Function

noncomputable section

namespace CGP

variable {r : ℕ}

namespace MarkedPoint

/-- If `f` carries a set of marked points onto another, its inverse carries it back. -/
theorem map_symm_image {S T : ClosedOrientedManifold 2}
    (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.carrier) {s : Set (MarkedPoint r S)}
    {t : Set (MarkedPoint r T)} (h : MarkedPoint.map f '' s = t) :
    MarkedPoint.map f.symm '' t = s := by
  have hid : ∀ p : MarkedPoint r S, MarkedPoint.map f.symm (MarkedPoint.map f p) = p := by
    intro p
    rw [← map_trans f f.symm p, f.self_trans_symm]
    refine ext_of rfl rfl (heq_of_eq ?_) rfl rfl
    exact DFunLike.congr_fun (mfderiv_id (I := 𝓡 2) (x := p.pt)) p.vec
  rw [← h, image_image]
  simp [hid]

end MarkedPoint

namespace DecoratedSurface

variable {S T : DecoratedSurface r} {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}

/-- The inverse of a diffeomorphism which carries base points to base points does so too. -/
theorem symm_base_mem_range (hbase : ∀ i, f (S.base i) ∈ range T.base) (i : Fin T.numComponentsB) :
    f.symm (T.base i) ∈ range S.base := by
  obtain ⟨j, hj, -⟩ := S.existsUnique_base (f.symm (T.base i))
  obtain ⟨k, hk⟩ := hbase j
  obtain ⟨l, -, hl⟩ := T.existsUnique_base (T.base i)
  have hki : T.base k ∈ connectedComponent (T.base i) := by
    have := f.continuous.mapsTo_connectedComponent (f.symm (T.base i)) hj
    rw [f.apply_symm_apply, ← hk] at this
    exact this
  have hkk : k = i := (hl k hki).trans (hl i mem_connectedComponent).symm
  exact ⟨j, by rw [← hkk, hk, f.symm_apply_apply]⟩

/-- If `f` carries the decoration and pulls the class back, so does its inverse. -/
theorem isPullbackOn_symm (hbase : ∀ i, f (S.base i) ∈ range T.base)
    (hmarks : MarkedPoint.map f '' S.marks = T.marks)
    (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S.cohomologyClass T.cohomologyClass) :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f.symm
      T.cohomologyClass S.cohomologyClass := by
  refine hclass.symm f.symm.continuous f.apply_symm_apply (fun y hy h => hy ?_) ?_
  · have h' : f (f.symm y) ∈ MarkedPoint.pt '' (MarkedPoint.map f '' S.marks) := by
      rw [MarkedPoint.pt_image_map]
      exact mem_image_of_mem _ h
    rwa [f.apply_symm_apply, hmarks] at h'
  · rintro y ⟨i, hi⟩
    show f.symm y.1 ∈ range S.base
    rw [← hi]
    exact symm_base_mem_range hbase i

end DecoratedSurface

namespace DecoratedCobordism

variable [NeZero r] {S S' S'' T : DecoratedSurface r}

/-- A mapping cylinder of `g` with its incoming end read through `f` is a mapping cylinder of
`g ∘ f`. -/
theorem IsMappingCylinder.relabelIn {g : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier}
    {M : DecoratedCobordism T S'} (h : M.IsMappingCylinder g)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hmarks : MarkedPoint.map f '' S.marks = T.marks)
    (hbase : ∀ i, f (S.base i) ∈ range T.base)
    (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S.cohomologyClass T.cohomologyClass) :
    (M.relabelIn f hf hmarks hbase hclass).IsMappingCylinder (f.trans g) := by
  obtain ⟨ψ, ⟨hψ, ε, hε, hin, hout⟩, hfig, hc, hw⟩ := h
  have hid : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 id
      (M.relabelIn f hf hmarks hbase hclass).cohomologyClass M.cohomologyClass :=
    ⟨M.relabelInCompl f hf hmarks, M.mapsTo_relabelInCompl f hf hmarks hbase, fun _ => rfl, rfl⟩
  exact ⟨ψ, ⟨hψ, ε, hε, fun p hp => hin (p.1, f p.2) hp, hout⟩, hfig, hid.trans hc, hw⟩

/-- Relabelling the outgoing end along `f⁻¹` and then along `f` gives the cobordism back. -/
theorem relabelOut_symm_relabelOut (M : DecoratedCobordism S S')
    {f : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : S'.surface.orientation.Preserves T.surface.orientation f)
    (hmarks : MarkedPoint.map f '' S'.marks = T.marks)
    (hbase : ∀ i, f (S'.base i) ∈ range T.base)
    (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S'.cohomologyClass T.cohomologyClass) :
    (M.relabelOut f.symm (preserves_symm f hf) (MarkedPoint.map_symm_image f hmarks)
        (DecoratedSurface.symm_base_mem_range hbase)
        (DecoratedSurface.isPullbackOn_symm hbase hmarks hclass)).relabelOut f hf hmarks hbase
      hclass = M := by
  have h1 := Manifold.Orientation.Preserves.diffeomorph_trans hf (preserves_symm f hf)
  have h2 := MarkedPoint.map_trans_image (S := S') (S'' := S') hmarks
    (MarkedPoint.map_symm_image f hmarks)
  have h3 : ∀ i, (f.trans f.symm) (S'.base i) ∈ range S'.base := fun i =>
    ⟨i, (f.symm_apply_apply _).symm⟩
  have h4 := DecoratedSurface.isPullbackOn_trans (S := S') (S'' := S') hclass
    (DecoratedSurface.isPullbackOn_symm hbase hmarks hclass)
  rw [M.relabelOut_relabelOut f.symm (preserves_symm f hf) _ _ _ f hf hmarks hbase hclass h1 h2 h3
    h4, M.relabelOut_eq_self f.self_trans_symm]

/-- Relabelling the outgoing end along `f⁻¹` and then along `g⁻¹` is relabelling it along the
inverse of `g ∘ f`. -/
theorem relabelOut_symm_trans (M : DecoratedCobordism S S') {T' : DecoratedSurface r}
    {f : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    {g : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T'.surface.carrier}
    {h : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T'.surface.carrier} (heq : f.trans g = h)
    (hf : S'.surface.orientation.Preserves T.surface.orientation f)
    (hfm : MarkedPoint.map f '' S'.marks = T.marks) (hfb : ∀ i, f (S'.base i) ∈ range T.base)
    (hfc : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S'.cohomologyClass T.cohomologyClass)
    (hg : T.surface.orientation.Preserves T'.surface.orientation g)
    (hgm : MarkedPoint.map g '' T.marks = T'.marks) (hgb : ∀ i, g (T.base i) ∈ range T'.base)
    (hgc : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 g
      T.cohomologyClass T'.cohomologyClass)
    (hh : S'.surface.orientation.Preserves T'.surface.orientation h)
    (hhm : MarkedPoint.map h '' S'.marks = T'.marks) (hhb : ∀ i, h (S'.base i) ∈ range T'.base)
    (hhc : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 h
      S'.cohomologyClass T'.cohomologyClass) :
    (M.relabelOut f.symm (preserves_symm f hf) (MarkedPoint.map_symm_image f hfm)
        (DecoratedSurface.symm_base_mem_range hfb)
        (DecoratedSurface.isPullbackOn_symm hfb hfm hfc)).relabelOut g.symm (preserves_symm g hg)
        (MarkedPoint.map_symm_image g hgm) (DecoratedSurface.symm_base_mem_range hgb)
        (DecoratedSurface.isPullbackOn_symm hgb hgm hgc) =
      M.relabelOut h.symm (preserves_symm h hh) (MarkedPoint.map_symm_image h hhm)
        (DecoratedSurface.symm_base_mem_range hhb)
        (DecoratedSurface.isPullbackOn_symm hhb hhm hhc) := by
  subst heq
  exact M.relabelOut_relabelOut f.symm _ _ _ _ g.symm _ _ _ _ (preserves_symm (f.trans g) hh)
    (MarkedPoint.map_symm_image (f.trans g) hhm) (DecoratedSurface.symm_base_mem_range hhb)
    (DecoratedSurface.isPullbackOn_symm hhb hhm hhc)

/-- Relabelling the incoming end along `f` and then along `f⁻¹` gives the cobordism back. -/
theorem relabelIn_relabelIn_symm (M : DecoratedCobordism T S'')
    {f : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : S'.surface.orientation.Preserves T.surface.orientation f)
    (hmarks : MarkedPoint.map f '' S'.marks = T.marks)
    (hbase : ∀ i, f (S'.base i) ∈ range T.base)
    (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S'.cohomologyClass T.cohomologyClass) :
    (M.relabelIn f hf hmarks hbase hclass).relabelIn f.symm (preserves_symm f hf)
      (MarkedPoint.map_symm_image f hmarks) (DecoratedSurface.symm_base_mem_range hbase)
      (DecoratedSurface.isPullbackOn_symm hbase hmarks hclass) = M := by
  have h1 := Manifold.Orientation.Preserves.diffeomorph_trans (preserves_symm f hf) hf
  have h2 := MarkedPoint.map_trans_image (S := T) (S'' := T)
    (MarkedPoint.map_symm_image f hmarks) hmarks
  have h3 : ∀ i, (f.symm.trans f) (T.base i) ∈ range T.base := fun i =>
    ⟨i, (f.apply_symm_apply _).symm⟩
  have h4 := DecoratedSurface.isPullbackOn_trans (S := T) (S'' := T)
    (DecoratedSurface.isPullbackOn_symm hbase hmarks hclass) hclass
  rw [M.relabelIn_relabelIn f hf hmarks hbase hclass f.symm (preserves_symm f hf) _ _ _ h1 h2 h3
    h4, M.relabelIn_eq_self f.symm_trans_self]

/-- Relabelling the outgoing ends of diffeomorphic cobordisms along one diffeomorphism gives
diffeomorphic cobordisms. -/
theorem IsDiffeomorphic.relabelOut {M M' : DecoratedCobordism S S'} (h : M.IsDiffeomorphic M')
    (f : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hf : T.surface.orientation.Preserves S'.surface.orientation f)
    (hmarks : MarkedPoint.map f '' T.marks = S'.marks)
    (hbase : ∀ i, f (T.base i) ∈ range S'.base)
    (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      T.cohomologyClass S'.cohomologyClass) :
    (M.relabelOut f hf hmarks hbase hclass).IsDiffeomorphic
      (M'.relabelOut f hf hmarks hbase hclass) := by
  obtain ⟨ψ, ⟨hψ, hin, ε, hε, hout⟩, hfig, hc, hw⟩ := h
  have hid : ∀ N : DecoratedCobordism S S',
      relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 id
        (N.relabelOut f hf hmarks hbase hclass).cohomologyClass N.cohomologyClass := fun N =>
    ⟨N.relabelOutCompl f hf hmarks, N.mapsTo_relabelOutCompl f hf hmarks hbase, fun _ => rfl, rfl⟩
  refine ⟨ψ, ⟨hψ, hin, ε, hε, fun p hp => hout (p.1, f p.2) hp⟩, hfig,
    ((hid M).trans hc).trans ((hid M').symm continuous_id (fun _ => rfl)
      (fun y hy h => hy ((M'.support_relabelOutGraph f hf hmarks).le h)) ?_), hw⟩
  rintro y (⟨x, hx, hxy⟩ | ⟨_, ⟨i, rfl⟩, hy⟩)
  · exact Or.inl ⟨x, hx, hxy⟩
  · exact Or.inr ⟨f.symm (S'.base i), DecoratedSurface.symm_base_mem_range hbase i,
      (congrArg M'.toBordismB.outEnd (f.apply_symm_apply _)).trans hy⟩

/-- **Reading the middle surface of a gluing through a diffeomorphism.**  If `X` is a gluing of
`M₁` and `M₂` along `T`, it is, with a possibly different weight, a gluing of `M₁` and `M₂` with
both middle ends read through a diffeomorphism `f` onto `T`; and with the same weight when `f`
carries the Lagrangian subspace of `S'` to that of `T`. -/
theorem IsGluing.relabel_middle {M₁ : DecoratedCobordism S T} {M₂ : DecoratedCobordism T S''}
    {X : DecoratedCobordism S S''} (h : M₁.IsGluing M₂ X)
    (f : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : S'.surface.orientation.Preserves T.surface.orientation f)
    (hmarks : MarkedPoint.map f '' S'.marks = T.marks)
    (hbase : ∀ i, f (S'.base i) ∈ range T.base)
    (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S'.cohomologyClass T.cohomologyClass) :
    ∃ w : ℤ, (M₁.relabelOut f hf hmarks hbase hclass).IsGluing
        (M₂.relabelIn f hf hmarks hbase hclass)
        ({ X with weight := w } : DecoratedCobordism S S'') ∧
      (T.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = S'.lagrangian →
        w = X.weight) := by
  obtain ⟨β, hβ, -⟩ := S'.isLagrangian
  set M₁' := M₁.relabelOut f hf hmarks hbase hclass with hM₁'
  set M₂' := M₂.relabelIn f hf hmarks hbase hclass with hM₂'
  obtain ⟨j₁, j₂, hg, hsupp, hfig₁, hfig₂, hc, β', hβ', hw⟩ := h
  have hout : ∀ y, M₁'.toBordismB.outEnd y = M₁.toBordismB.outEnd (f y) := fun _ => rfl
  have hrange : range (j₁ ∘ M₁.toBordismB.outEnd) = range (j₁ ∘ M₁'.toBordismB.outEnd) := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨f.symm x, congrArg j₁ ((hout _).trans
        (congrArg M₁.toBordismB.outEnd (f.apply_symm_apply x)))⟩
    · rintro ⟨y, rfl⟩
      exact ⟨f y, rfl⟩
  have hseam : (j₁ ∘ M₁.toBordismB.outEnd) '' range T.base =
      (j₁ ∘ M₁'.toBordismB.outEnd) '' range S'.base := by
    ext z
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨f.symm (T.base i), DecoratedSurface.symm_base_mem_range hbase i,
        congrArg j₁ ((hout _).trans (congrArg M₁.toBordismB.outEnd (f.apply_symm_apply _)))⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨f (S'.base i), hbase i, rfl⟩
  have hsupp₁ := M₁.support_relabelOutGraph f hf hmarks
  have hsupp₂ := M₂.support_relabelInGraph f hf hmarks
  rw [hseam] at hc
  obtain ⟨c, h₁, h₂, h₃⟩ := hc
  rw [hrange] at hfig₁
  -- the bordisms
  have hbord : BordismB.IsGluing M₁'.toBordismB M₂'.toBordismB X.toBordismB j₁ j₂ := by
    refine (BordismB.IsGluing.relabelOut_left_iff f.symm (preserves_symm f hf)).2 ?_
    have key : ∀ (g : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
        (_ : g = Diffeomorph.refl (𝓡 2) T.surface.carrier ∞)
        (h : T.surface.orientation.Preserves T.surface.orientation g),
        BordismB.IsGluing M₁.toBordismB (M₂.toBordismB.relabelIn g h) X.toBordismB j₁ j₂ := by
      rintro g rfl h
      exact hg
    exact key (f.symm.trans f) f.symm_trans_self
      (Manifold.Orientation.Preserves.diffeomorph_trans (preserves_symm f hf) hf)
  refine ⟨M₁'.weight + M₂'.weight - β.maslovIndexB (M₁'.toBordismB.pushLagrangian S.lagrangian)
      S'.lagrangian (M₂'.toBordismB.pullLagrangian S''.lagrangian),
    ⟨j₁, j₂, hbord, ?_, hfig₁, hfig₂, ⟨c, ?_, ?_, h₃⟩, β, hβ, rfl⟩, fun hL => ?_⟩
  · show _ = j₁ '' (M₁.relabelOutGraph f hf hmarks).support ∪
      j₂ '' (M₂.relabelInGraph f hf hmarks).support
    rw [hsupp₂, hsupp₁]
    exact hsupp
  · have hid : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 id
        M₁'.cohomologyClass M₁.cohomologyClass :=
      ⟨M₁.relabelOutCompl f hf hmarks, M₁.mapsTo_relabelOutCompl f hf hmarks hbase,
        fun _ => rfl, rfl⟩
    exact hid.trans h₁
  · have hid : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 id
        M₂'.cohomologyClass M₂.cohomologyClass :=
      ⟨M₂.relabelInCompl f hf hmarks, M₂.mapsTo_relabelInCompl f hf hmarks hbase, fun _ => rfl,
        rfl⟩
    exact hid.trans h₂
  · -- the weights
    have he : Function.Bijective (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) := by
      refine Function.bijective_iff_has_inverse.2
        ⟨singularCohomologyB.map ℝ ℝ 1 ⟨f.symm, f.symm.continuous⟩, fun a => ?_, fun a => ?_⟩
      · rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
        have hi : (⟨f, f.continuous⟩ : C(S'.surface.carrier, T.surface.carrier)).comp
            ⟨f.symm, f.symm.continuous⟩ = ContinuousMap.id _ :=
          ContinuousMap.ext f.apply_symm_apply
        rw [hi, singularCohomologyB.map_id, LinearMap.id_apply]
      · rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
        have hi : (⟨f.symm, f.symm.continuous⟩ : C(T.surface.carrier, S'.surface.carrier)).comp
            ⟨f, f.continuous⟩ = ContinuousMap.id _ :=
          ContinuousMap.ext f.symm_apply_apply
        rw [hi, singularCohomologyB.map_id, LinearMap.id_apply]
    have hβe : β' = β.compl₁₂ (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩)
        (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) := by
      refine LinearMap.ext₂ fun a b => ?_
      exact (ClosedOrientedManifold.IsCupPairing.apply_map_map (k := 1) hβ hβ' f hf a b).symm
    have hpush : (M₁.toBordismB.pushLagrangian S.lagrangian).map
        (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) =
          M₁'.toBordismB.pushLagrangian S.lagrangian := by
      show ((S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 M₁.toBordismB.inEnd)).map
          (singularCohomologyB.map ℝ ℝ 1 M₁.toBordismB.outEnd)).map _ =
        (S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 M₁.toBordismB.inEnd)).map
          (singularCohomologyB.map ℝ ℝ 1 (M₁.toBordismB.outEnd.comp ⟨f, f.continuous⟩))
      rw [singularCohomologyB.map_comp, Submodule.map_comp]
    have hpull : (M₂.toBordismB.pullLagrangian S''.lagrangian).map
        (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) =
          M₂'.toBordismB.pullLagrangian S''.lagrangian := by
      show ((S''.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 M₂.toBordismB.outEnd)).map
          (singularCohomologyB.map ℝ ℝ 1 M₂.toBordismB.inEnd)).map _ =
        (S''.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 M₂.toBordismB.outEnd)).map
          (singularCohomologyB.map ℝ ℝ 1 (M₂.toBordismB.inEnd.comp ⟨f, f.continuous⟩))
      rw [singularCohomologyB.map_comp, Submodule.map_comp]
    rw [hw, hβe, LinearMap.BilinForm.maslovIndexB_compl₁₂ β _ he, hpush, hpull, hL]
    rfl

/-- **Gluing with a mapping cylinder.**  A diffeomorphism `f` from `S'` to `T` which carries the
decoration has a mapping cylinder with which every decorated cobordism `W` to `S'` glues; when
`f` carries the Lagrangian subspace too, the result is `W` with its outgoing end read through
`f⁻¹`. -/
theorem exists_isGluing_isMappingCylinder
    (f : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : S'.surface.orientation.Preserves T.surface.orientation f)
    (hmarks : MarkedPoint.map f '' S'.marks = T.marks)
    (hbase : ∀ i, f (S'.base i) ∈ range T.base)
    (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S'.cohomologyClass T.cohomologyClass) :
    ∃ M : DecoratedCobordism S' T, M.IsMappingCylinder f ∧
      ∀ (E : DecoratedSurface r) (W : DecoratedCobordism E S'),
        (∃ Y : DecoratedCobordism E T, W.IsGluing M Y) ∧
        (T.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = S'.lagrangian →
          W.IsGluing M (W.relabelOut f.symm (preserves_symm f hf)
            (MarkedPoint.map_symm_image f hmarks) (DecoratedSurface.symm_base_mem_range hbase)
            (DecoratedSurface.isPullbackOn_symm hbase hmarks hclass))) := by
  obtain ⟨I, hI, hunit⟩ := exists_isMappingCylinder_refl_isGluing_right T
  refine ⟨I.relabelIn f hf hmarks hbase hclass, ?_, fun E W => ?_⟩
  · have h := hI.relabelIn f hf hmarks hbase hclass
    rwa [Diffeomorph.trans_refl] at h
  · obtain ⟨w, hw, hwL⟩ := (hunit E (W.relabelOut f.symm (preserves_symm f hf)
      (MarkedPoint.map_symm_image f hmarks) (DecoratedSurface.symm_base_mem_range hbase)
      (DecoratedSurface.isPullbackOn_symm hbase hmarks hclass))).relabel_middle f hf hmarks hbase
      hclass
    rw [W.relabelOut_symm_relabelOut hf hmarks hbase hclass] at hw
    refine ⟨⟨_, hw⟩, fun hL => ?_⟩
    rw [hwL hL] at hw
    exact hw

end DecoratedCobordism

end CGP
