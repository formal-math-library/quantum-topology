/-
Existence and uniqueness of the cut of a field on a three-manifold.
-/
import Canon.Bordism.Monoidal
import Canon.ChernSimons.Classical.Field
import Canon.Lemmas.ChernSimons.FieldRestriction
import Canon.Lemmas.Manifold.CutAlongModel.Exists
import Canon.Lemmas.Manifold.CutAlongModel.Unique

/-!
# The cut of a field

A connection over a compact oriented three-manifold is cut along every closed oriented surface that
is embedded in the interior, in a way that is unique up to a unique isomorphism.

## Main results

* `ChernSimons.ThreeManifoldField.exists_cut`: the cut along a surface with a given restriction of
  the connection.
* `ChernSimons.ThreeManifoldField.exists_cut_of_surface`: the cut along a surface.
* `ChernSimons.ThreeManifoldField.Cut.existsUnique_iso`: uniqueness.
-/

open Function Set
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.ThreeManifoldField

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  (W : ThreeManifoldField I G) {S : SurfaceField I G}

/-- **The cut of a field exists.**  The embedding of the surface and the restriction of the
connection to it may be prescribed. -/
theorem exists_cut {e : S.surface.carrier → W.carrier} (he : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ e)
    (hinj : Injective e) (hed : ∀ y, Injective (mfderiv (𝓡 2) (𝓡∂ 3) e y))
    (hint : ∀ y, (𝓡∂ 3).IsInteriorPoint (e y)) {φ : S.bundle.E → W.bundle.E}
    (hφ : φ ∈ PrincipalBundle.connectionMaps W.connection S.connection)
    (hp : ∀ q, W.bundle.proj (φ q) = e (S.bundle.proj q)) :
    ∃ C : W.Cut S, C.embedding = e ∧ C.embeddingMap = φ := by
  obtain ⟨X', cs, im, oX', π, j, jp, jm, hcut, ho, hj, hπj, hbd⟩ :=
    Manifold.exists_oriented_isCutAlong S.surface.orientation W.contMDiff_incl W.isBoundary he hinj
      hed hint
  obtain ⟨-, -, ⟨hps, -, -⟩, ⟨hms, -, -⟩, -, ⟨hπs, hπp, -, -⟩, ⟨hπjp, hπjm, -, -⟩, -⟩ := id hcut
  have hc : CompactSpace X' := ⟨hπp.isCompact_preimage isCompact_univ⟩
  obtain ⟨Q, csQ, imQ, hQ, A, F, hA, hF, hFp⟩ := W.isConnection.exists_pullback hπs
  let D : BordismB.ClosedOrientedManifold 2 :=
    W.boundary.surface.sum (S.surface.sum S.reverse.surface)
  let k : D.carrier → X' := Sum.elim j (Sum.elim jp jm)
  have hk : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ k := hj.sumElim (hps.sumElim hms)
  obtain ⟨R, csR, imR, hR, B, K, hB, hK, hKp⟩ := hA.exists_pullback hk
  have hFK := PrincipalBundle.comp_mem_connectionMaps hF hK
  have hFKp : ∀ q, W.bundle.proj ((F ∘ K) q) = (π ∘ k) (R.proj q) := fun q =>
    (hFp _).trans (congrArg π (hKp q))
  obtain ⟨βo, hβo, hβop, hβoF⟩ := PrincipalBundle.exists_lift_connectionMaps W.isSmooth hR
    W.boundary.isSmooth hFK hFKp W.mem_connectionMaps (b := Sum.inl) ContMDiff.inl fun r =>
      (W.proj_restriction r).trans (congrFun hπj.symm _)
  obtain ⟨βp, hβp, hβpp, hβpF⟩ := PrincipalBundle.exists_lift_connectionMaps W.isSmooth hR
    S.isSmooth hFK hFKp hφ (b := Sum.inr ∘ Sum.inl) (ContMDiff.inr.comp ContMDiff.inl) fun r =>
      (hp r).trans (congrFun hπjp.symm _)
  obtain ⟨βm, hβm, hβmp, hβmF⟩ := PrincipalBundle.exists_lift_connectionMaps W.isSmooth hR
    S.isSmooth hFK hFKp hφ (b := Sum.inr ∘ Sum.inr) (ContMDiff.inr.comp ContMDiff.inr) fun r =>
      (hp r).trans (congrFun hπjm.symm _)
  let bd : SurfaceField I G :=
    { surface := D
      EQ := _
      HQ := _
      IQ := _
      bundle := R
      isSmooth := hR
      connection := B
      isConnection := hB }
  let cut : ThreeManifoldField I G :=
    { carrier := X'
      orientation := oX'
      EP := _
      HP := _
      IP := _
      bundle := Q
      isSmooth := hQ
      connection := A
      isConnection := hA
      boundary := bd
      incl := k
      contMDiff_incl := hk
      isBoundary := hbd
      restriction := K
      mem_connectionMaps := hK
      proj_restriction := hKp }
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hoS : (S.surface.orientation.sum (-S.surface.orientation)).Preserves D.orientation Sum.inr :=
    Manifold.Orientation.preserves_inr _ _
  exact ⟨
    { embedding := e
      embeddingMap := φ
      embeddingMap_mem := hφ
      proj_embeddingMap := hp
      cut := cut
      glue := π
      preserves := ho
      glueMap := F
      glueMap_mem := hF
      proj_glueMap := hFp
      old :=
        { base := Sum.inl
          contMDiff_base := ContMDiff.inl
          injective_base := Sum.inl_injective
          preserves := Manifold.Orientation.preserves_inl _ _
          map := βo
          mem_connectionMaps := hβo
          proj_map := hβop }
      plus :=
        { base := Sum.inr ∘ Sum.inl
          contMDiff_base := ContMDiff.inr.comp ContMDiff.inl
          injective_base := Sum.inr_injective.comp Sum.inl_injective
          preserves := hoS.comp (Manifold.Orientation.preserves_inl _ _)
            (ContMDiff.inr.mdifferentiable hn) (ContMDiff.inl.mdifferentiable hn)
          map := βp
          mem_connectionMaps := hβp
          proj_map := hβpp }
      minus :=
        { base := Sum.inr ∘ Sum.inr
          contMDiff_base := ContMDiff.inr.comp ContMDiff.inr
          injective_base := Sum.inr_injective.comp Sum.inr_injective
          preserves := hoS.comp (Manifold.Orientation.preserves_inr _ _)
            (ContMDiff.inr.mdifferentiable hn) (ContMDiff.inr.mdifferentiable hn)
          map := βm
          mem_connectionMaps := hβm
          proj_map := hβmp }
      isCutAlong := hcut
      glue_old := hπj
      glueMap_old := hβoF
      glueMap_plus := hβpF
      glueMap_minus := hβmF }, rfl, rfl⟩

/-- **A field is cut along every closed oriented surface in the interior.** -/
theorem exists_cut_of_surface (Y : BordismB.ClosedOrientedManifold 2) {e : Y.carrier → W.carrier}
    (he : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ e) (hinj : Injective e)
    (hed : ∀ y, Injective (mfderiv (𝓡 2) (𝓡∂ 3) e y)) (hint : ∀ y, (𝓡∂ 3).IsInteriorPoint (e y)) :
    ∃ (S : SurfaceField I G) (C : W.Cut S) (Φ : S.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ Y.carrier),
      S.surface.orientation.Preserves Y.orientation Φ ∧ C.embedding = e ∘ Φ := by
  obtain ⟨Q, cs, im, hQ, A, F, hA, hF, hFp⟩ := W.isConnection.exists_pullback he
  obtain ⟨C, hC, -⟩ := W.exists_cut (S :=
    { surface := Y
      EQ := _
      HQ := _
      IQ := _
      bundle := Q
      isSmooth := hQ
      connection := A
      isConnection := hA }) he hinj hed hint hF hFp
  exact ⟨_, C, Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _, hC⟩

/-- **The cut of a field is unique.**  Two cuts along the same surface, with the same restriction of
the connection, are isomorphic in exactly one way over the field that is cut. -/
theorem Cut.existsUnique_iso (C C' : W.Cut S) (he : C.embedding = C'.embedding) :
    ∃! k : Iso C.cut C'.cut, C'.glue ∘ k.base = C.glue ∧ C'.glueMap ∘ k.map = C.glueMap := by
  obtain ⟨Φ, hΦ, hΦu⟩ := C.isCutAlong.existsUnique_diffeomorph_over (he ▸ C'.isCutAlong)
  have hs : ∀ D : W.Cut S, ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ D.glue := fun D => D.isCutAlong.2.2.2.2.2.1.1
  have ho : C.cut.orientation.Preserves C'.cut.orientation Φ := fun x =>
    (C'.preserves (Φ x)).of_comp_left (by
      rw [hΦ]
      exact C.preserves x) ((hs C').mdifferentiableAt (by simp)) (Φ.mdifferentiable (by simp) x)
  obtain ⟨β, hβ, hβp, hβF⟩ := PrincipalBundle.exists_lift_connectionMaps W.isSmooth C'.cut.isSmooth
    C.cut.isSmooth C'.glueMap_mem C'.proj_glueMap C.glueMap_mem Φ.contMDiff fun r =>
      (C.proj_glueMap r).trans (congrFun hΦ.symm _)
  obtain ⟨k, ⟨hkb, hkm⟩, hku⟩ := existsUnique_iso_of_map Φ ho hβ hβp
  refine ⟨k, ⟨hkb ▸ hΦ, hkm ▸ hβF⟩, fun l hl => hku l ?_⟩
  have hlb : l.base = Φ := hΦu l.base hl.1
  refine ⟨congrArg _ hlb, funext fun q => PrincipalBundle.eq_of_map_eq C'.glueMap_mem.2.1 ?_ ?_⟩
  · rw [l.proj_map, hβp, hlb]
  · exact (congrFun hl.2 q).trans (congrFun hβF q).symm

end ChernSimons.ThreeManifoldField
