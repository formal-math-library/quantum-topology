/-
Existence and uniqueness of the cut of a bordered field.
-/
import Canon.Bordism.Monoidal
import Canon.ChernSimons.Classical.BorderedField
import Canon.Lemmas.ChernSimons.ConnectionPullback
import Canon.Lemmas.ChernSimons.FieldGroupoid
import Canon.Lemmas.ChernSimons.SurfaceModel
import Canon.Lemmas.Manifold.CutAlongModel.Diffeomorph
import Canon.Lemmas.Manifold.CutAlongModel.Exists
import Canon.Lemmas.Manifold.CutAlongModel.Unique
import Canon.Lemmas.Manifold.ImmersionRetraction

/-!
# The cut of a bordered field

A connection over a compact oriented surface, with a section over the boundary, is cut along every
closed oriented curve that is embedded in the interior and over which a section is given, in a way
that is unique up to a unique isomorphism.

## Main results

* `ChernSimons.BorderedField.exists_cut`: existence.
* `ChernSimons.BorderedField.Cut.existsUnique_iso`: uniqueness.
-/

open Set Function Manifold PrincipalBundle
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.BorderedField

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- **The cut of a bordered field exists.**  Let a closed oriented curve be embedded into the
interior of the surface of a bordered field, and let a section of the bundle over it be given.  Then
the field can be cut along this curve with this section. -/
theorem exists_cut (W : BorderedField I G) (S : BordismB.ClosedOrientedManifold 1)
    {e : S.carrier → W.carrier} (hinj : Injective e)
    (hed : ∀ y, Injective (mfderiv (𝓡 1) W.IY e y)) (hint : ∀ y, W.IY.IsInteriorPoint (e y))
    {t : S.carrier → W.bundle.E} (ht : ContMDiff (𝓡 1) W.IQ ∞ t)
    (htp : ∀ y, W.bundle.proj (t y) = e y) :
    ∃ (C : W.Cut) (Φ : C.curve.carrier ≃ₘ⟮𝓡 1, 𝓡 1⟯ S.carrier),
      C.curve.orientation.Preserves S.orientation Φ ∧ C.embedding = e ∘ Φ ∧
        C.curveSection = t ∘ Φ := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have he : ContMDiff (𝓡 1) W.IY ∞ e := (W.isSmooth.contMDiff_proj.comp ht).congr fun y =>
    (htp y).symm
  obtain ⟨cs, hM, o₁, h1, h2, hp1, hp2, hj₁, hb₁, -⟩ :=
    W.isBoundary.exists_halfSpaceModel W.contMDiff_incl
  let _ := cs
  let Φ : W.carrier ≃ₘ⟮𝓡∂ 2, W.IY⟯ W.carrier :=
    { toEquiv := Equiv.refl _
      contMDiff_toFun := h1
      contMDiff_invFun := h2 }
  have hb2 : ∀ y, Injective (mfderiv W.IY (𝓡∂ 2) (id : W.carrier → W.carrier) y) := fun y =>
    ((Φ.symm.isLocalDiffeomorph y).mfderivToContinuousLinearEquiv hn).injective
  obtain ⟨X', cs', hM', o, p, j, jp, jm, hcut₁, ho, hj, hpj, hb⟩ := exists_oriented_isCutAlong
    S.orientation hj₁ hb₁ (h2.comp he) hinj (fun y => by
      rw [mfderiv_comp y (h2.mdifferentiable hn _) (he.mdifferentiable hn y)]
      exact (hb2 _).comp (hed y)) fun y => (Φ.isLocalDiffeomorph.preimage_interior hn).le (hint y)
  have hcut : IsCutAlong W.IY (𝓡∂ 2) (𝓡 1) e p jp jm := hcut₁.diffeomorph
    (by rw [W.finrank_eq, finrank_euclideanSpace_fin]) Φ (.refl _ _ _) (.refl _ _ _)
  obtain ⟨-, -, ⟨hjp, -, -⟩, ⟨hjm, -, -⟩, -, ⟨hps, hpp, -, -⟩, ⟨hpjp, hpjm, -, -⟩, -⟩ := id hcut
  have : CompactSpace X' := ⟨by simpa using hpp.isCompact_preimage isCompact_univ⟩
  obtain ⟨Q, cQ, mQ, hQ, A, F, hA, hF, hFp⟩ := W.isConnection.exists_pullback hps
  let D := W.circles.sum (S.sum { S with orientation := -S.orientation })
  let i : D.carrier → X' := Sum.elim j (Sum.elim jp jm)
  have hi : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ i := hj.sumElim (hjp.sumElim hjm)
  let s : D.carrier → W.bundle.E := Sum.elim W.boundarySection (Sum.elim t t)
  have hs : ContMDiff (𝓡 1) W.IQ ∞ s := W.contMDiff_boundarySection.sumElim (ht.sumElim ht)
  have hsp : ∀ x, W.bundle.proj (s x) = p (i x) := by
    rintro (x | x | x)
    exacts [(W.proj_boundarySection x).trans (congrFun hpj x).symm,
      (htp x).trans (congrFun hpjp x).symm, (htp x).trans (congrFun hpjm x).symm]
  obtain ⟨r, hr, hrp, hrF⟩ := W.isSmooth.exists_lift hQ hF.1 hF.2.1 hFp hs hi hsp
  exact ⟨
    { curve := S
      embedding := e
      curveSection := t
      contMDiff_curveSection := ht
      proj_curveSection := htp
      cut :=
        { EY := EuclideanSpace ℝ (Fin 2)
          HY := EuclideanHalfSpace 2
          IY := 𝓡∂ 2
          carrier := X'
          finrank_eq := finrank_euclideanSpace_fin
          orientation := o
          circles := D
          incl := i
          contMDiff_incl := hi
          isBoundary := hb
          EQ := EuclideanSpace ℝ (Fin 2) × E
          HQ := ModelProd (EuclideanHalfSpace 2) H
          IQ := (𝓡∂ 2).prod I
          bundle := Q
          isSmooth := hQ
          connection := A
          isConnection := hA
          boundarySection := r
          contMDiff_boundarySection := hr
          proj_boundarySection := hrp }
      glue := p
      preserves := fun x => (hp1 _).comp (ho x) (h1.mdifferentiable hn _)
        (hcut₁.2.2.2.2.2.1.1.mdifferentiable hn x)
      glueMap := F
      glueMap_mem := hF
      proj_glueMap := hFp
      plus := Sum.inr ∘ Sum.inl
      minus := Sum.inr ∘ Sum.inr
      preserves_plus := (Manifold.Orientation.preserves_inr_comp_iff _ _ _ _).2
        (Manifold.Orientation.preserves_inl _ _)
      reverses_minus := Manifold.Orientation.neg_preserves_iff.1
        ((Manifold.Orientation.preserves_inr_comp_iff _ _ _ _).2
          (Manifold.Orientation.preserves_inr _ _))
      isCutAlong := hcut
      glueMap_boundarySection := by
        rintro _ ⟨x, rfl⟩
        rw [hrF]
        obtain x | x | x := x
        exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨x, rfl⟩, Or.inr ⟨x, rfl⟩] },
    .refl _ _ _, Manifold.Orientation.Preserves.id _, rfl, rfl⟩

variable {W : BorderedField I G}

/-- The sections over the boundary and over the curve have one value over each point. -/
theorem Cut.injOn_proj (C : W.Cut) :
    InjOn W.bundle.proj (range W.boundarySection ∪ range C.curveSection) := by
  have hd : ∀ x y, W.bundle.proj (W.boundarySection x) ≠ W.bundle.proj (C.curveSection y) :=
    fun x y h => by
      rw [W.proj_boundarySection, C.proj_curveSection] at h
      exact disjoint_left.1 (W.IY.disjoint_interior_boundary (M := W.carrier))
        (C.isCutAlong.2.1.2.2.2 ⟨y, rfl⟩) (h ▸ W.isBoundary.2.2.1 ▸ mem_range_self x)
  rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩) _ (⟨y, rfl⟩ | ⟨y, rfl⟩) h
  · rw [W.proj_boundarySection, W.proj_boundarySection] at h
    rw [W.isBoundary.2.1.injective h]
  · exact absurd h (hd x y)
  · exact absurd h.symm (hd y x)
  · rw [C.proj_curveSection, C.proj_curveSection] at h
    rw [C.isCutAlong.2.1.2.1.injective h]

/-- The section over the boundary of a cut field consists of the points over the boundary that go to
the section over the old boundary or to that over the curve. -/
theorem Cut.mem_range_boundarySection_iff (C : W.Cut) {q : C.cut.bundle.E} :
    q ∈ range C.cut.boundarySection ↔ C.cut.bundle.proj q ∈ C.cut.IY.boundary C.cut.carrier ∧
      C.glueMap q ∈ range W.boundarySection ∪ range C.curveSection := by
  refine ⟨?_, fun ⟨hb, hq⟩ => ?_⟩
  · rintro ⟨x, rfl⟩
    refine ⟨?_, C.glueMap_boundarySection ⟨x, rfl⟩⟩
    rw [C.cut.proj_boundarySection, ← C.cut.isBoundary.2.2.1]
    exact mem_range_self x
  · rw [← C.cut.isBoundary.2.2.1] at hb
    obtain ⟨x, hx⟩ := hb
    have hp : C.cut.bundle.proj (C.cut.boundarySection x) = C.cut.bundle.proj q :=
      (C.cut.proj_boundarySection x).trans hx
    refine ⟨x, PrincipalBundle.eq_of_map_eq C.glueMap_mem.2.1 hp
      (C.injOn_proj (C.glueMap_boundarySection ⟨x, rfl⟩) hq ?_)⟩
    rw [C.proj_glueMap, C.proj_glueMap, hp]

/-- **The cut of a bordered field is unique.**  Two cuts along the same curve, with the same section
over it, are isomorphic in exactly one way over the field that is cut. -/
theorem Cut.existsUnique_iso (C C' : W.Cut) (h : range C.curveSection = range C'.curveSection) :
    ∃! k : Iso C.cut C'.cut, C'.glue ∘ k.base = C.glue ∧ C'.glueMap ∘ k.map = C.glueMap := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨-, ⟨he, hee, hei, -⟩, -, -, -, ⟨hg, -, -, -⟩, -, -⟩ := id C.isCutAlong
  obtain ⟨-, ⟨he', hee', hei', -⟩, -, -, -, ⟨hg', -, -, -⟩, -, -⟩ := id C'.isCutAlong
  have hr : range C.embedding = range C'.embedding := by
    rw [← funext C.proj_curveSection, ← funext C'.proj_curveSection, range_comp' W.bundle.proj,
      range_comp' W.bundle.proj, h]
  obtain ⟨σ, hσ⟩ := exists_diffeomorph_of_range_eq he he' hee hee' hei hei' hr
  obtain ⟨cs, hM, -, a₁, a₂, -⟩ := C.cut.isBoundary.exists_halfSpaceModel C.cut.contMDiff_incl
  obtain ⟨cs', hM', -, a₁', a₂', -⟩ := C'.cut.isBoundary.exists_halfSpaceModel C'.cut.contMDiff_incl
  let _ := cs
  let _ := cs'
  let Ψ : C.cut.carrier ≃ₘ⟮C.cut.IY, 𝓡∂ 2⟯ C.cut.carrier := ⟨.refl _, a₂, a₁⟩
  let Ψ' : C'.cut.carrier ≃ₘ⟮C'.cut.IY, 𝓡∂ 2⟯ C'.cut.carrier := ⟨.refl _, a₂', a₁'⟩
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) + 1 = Module.finrank ℝ W.EY := by
    rw [W.finrank_eq, finrank_euclideanSpace_fin]
  have hc : IsCutAlong W.IY (𝓡∂ 2) (𝓡 1) C.embedding C.glue _ _ :=
    C.isCutAlong.diffeomorph hd (.refl _ _ _) Ψ (.refl _ _ _)
  have hc' : IsCutAlong W.IY (𝓡∂ 2) (𝓡 1) (C'.embedding ∘ σ) C'.glue _ _ :=
    C'.isCutAlong.diffeomorph hd (.refl _ _ _) Ψ' σ
  rw [show C'.embedding ∘ σ = C.embedding from funext hσ] at hc'
  obtain ⟨Θ, hΘ, hΘu⟩ := hc.existsUnique_diffeomorph_over hc'
  let Φ : C.cut.carrier ≃ₘ⟮C.cut.IY, C'.cut.IY⟯ C'.cut.carrier := (Ψ.trans Θ).trans Ψ'.symm
  have hΦ : C'.glue ∘ Φ = C.glue := hΘ
  have ho : C.cut.orientation.Preserves C'.cut.orientation Φ := fun x =>
    (C'.preserves (Φ x)).of_comp_left (by
      rw [hΦ]
      exact C.preserves x) (hg'.mdifferentiableAt hn) (Φ.mdifferentiable hn x)
  obtain ⟨β, hβ, hβp, hβF⟩ := PrincipalBundle.exists_lift_connectionMaps W.isSmooth C'.cut.isSmooth
    C.cut.isSmooth C'.glueMap_mem C'.proj_glueMap C.glueMap_mem Φ.contMDiff fun r =>
      (C.proj_glueMap r).trans (congrFun hΦ.symm _)
  have hβs : β '' range C.cut.boundarySection = range C'.cut.boundarySection := by
    have hq : ∀ q, β q ∈ range C'.cut.boundarySection ↔ q ∈ range C.cut.boundarySection := by
      intro q
      rw [C.mem_range_boundarySection_iff, C'.mem_range_boundarySection_iff, hβp,
        ← Φ.preimage_boundary hn, mem_preimage, h, ← hβF, comp_apply]
    refine Subset.antisymm (image_subset_iff.2 fun q => (hq q).2) fun q' hq' => ?_
    obtain ⟨q, rfl⟩ := PrincipalBundle.mem_range_of_proj hβ.2.1 hβp (q := q') (Φ.surjective _)
    exact ⟨q, (hq q).1 hq', rfl⟩
  refine ⟨⟨Φ, ho, β, hβ, hβp, hβs⟩, ⟨hΦ, hβF⟩, ?_⟩
  rintro ⟨b, _, m, _, hm, _⟩ ⟨hbg, hmF⟩
  obtain rfl : b = Φ := Diffeomorph.ext fun x =>
    DFunLike.congr_fun (hΘu ((Ψ.symm.trans b).trans Ψ') hbg) x
  obtain rfl : m = β := funext fun q => PrincipalBundle.eq_of_map_eq C'.glueMap_mem.2.1
    ((hm q).trans (hβp q).symm) (congrFun (hmF.trans hβF.symm) q)
  rfl

end ChernSimons.BorderedField
