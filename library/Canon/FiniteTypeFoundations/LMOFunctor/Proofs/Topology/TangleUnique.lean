/-
A tangle presents one cobordism, and tangles presenting one cobordism have homeomorphic tubes.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.SurfaceIsotopy
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.FrontPaths
import Canon.Lemmas.FiniteTypeFoundations.Topology.SideReparam
import Canon.Lemmas.FiniteTypeFoundations.Topology.TubeFill

/-!
# Uniqueness of presentations

Two identifications of the top surface with a dug face which send the loops `αᵢ`, `βᵢ` to the
longitudes and the meridians differ by an isotopy relative to the rim, which a collar of the
cobordism absorbs.  So a tangle presents one cobordism up to equivalence, and tangles presenting
equivalent cobordisms are carried to each other, parametrised unit tubes to parametrised unit
tubes.

Route: `exists_isotopy_rim` is the theorem of Dehn, Nielsen and Baer for `F_g`,
`Cobordism.exists_homeomorph_of_isotopy` the absorption by a collar and
`BottomTopTangle.exists_homeomorph_fill` the gluing back of the tubes.  The outer halves of the
cylinders, of radius between one and two, are not compared: digging forgets them.

## Main results

* `FiniteTypeFoundations.BottomTopTangle.Presents.cobordism_equivalent`.
* `FiniteTypeFoundations.BottomTopTangle.exists_homeomorph_of_presents`.
-/

open Set Function Topology TopManifold
open scoped unitInterval
open FundamentalGroup

noncomputable section

namespace FiniteTypeFoundations

/-- A homeomorphism between two identifications fixes a loop which both send to corresponding
loops. -/
theorem mapOfEq_eq_of_homotopic {F S S' : Type} [TopologicalSpace F] [TopologicalSpace S]
    [TopologicalSpace S'] (a : F ≃ₜ S) (a' : F ≃ₜ S') (R : S ≃ₜ S') {x : F}
    (hx : a'.symm (R (a x)) = x) {γ : Path x x} {μ : Path (a x) (a x)} {μ' : Path (a' x) (a' x)}
    (hμ : (γ.map a.continuous).Homotopic μ) (hμ' : (γ.map a'.continuous).Homotopic μ')
    (hR : ∀ t, R (μ t) = μ' t) :
    mapOfEq ((a.trans (R.trans a'.symm) : F ≃ₜ F) : C(F, F)) hx
        (fromPath (Path.Homotopic.Quotient.mk γ)) = fromPath (Path.Homotopic.Quotient.mk γ) := by
  refine (mapOfEq_fromPath_mk _ hx γ).trans ?_
  refine congrArg fromPath (Path.Homotopic.Quotient.eq.2 ?_)
  have hx' : R (a x) = a' x := by
    rw [← a'.apply_symm_apply (R (a x)), hx]
  have e0 : a'.symm (a' x) = x := a'.symm_apply_apply x
  have h1 := ((hμ.map ⟨R, R.continuous⟩).map ⟨a'.symm, a'.symm.continuous⟩).pathCast hx.symm hx.symm
  have h2 := (hμ'.map ⟨a'.symm, a'.symm.continuous⟩).pathCast e0.symm e0.symm
  have e1 : ((μ.map R.continuous).map a'.symm.continuous).cast hx.symm hx.symm =
      (μ'.map a'.symm.continuous).cast e0.symm e0.symm :=
    Path.ext (funext fun t => congrArg a'.symm (hR t))
  have e2 : ((γ.map a'.continuous).map a'.symm.continuous).cast e0.symm e0.symm = γ :=
    Path.ext (funext fun t => a'.symm_apply_apply (γ t))
  exact e2 ▸ h1.trans (e1 ▸ h2.symm)

namespace BottomTopTangle

variable {g f : ℕ}

/-- The loop in the top dug face under a loop of the exterior. -/
theorem exists_eq_longitude_meridian {T T' : BottomTopTangle g f}
    {D : C(standardSurface g, T.exterior)} {D' : C(standardSurface g, T'.exterior)}
    (hf : ∀ x ∈ flatPart g, (D x : T.carrier) = T.param (faceUnder true x))
    (ht : ∀ j t ζ, (D (handleTube g (j, t, ζ)) : T.carrier) =
      T.tube (.inl j) (sideParam (σ t) ζ))
    (hf' : ∀ x ∈ flatPart g, (D' x : T'.carrier) = T'.param (faceUnder true x))
    (ht' : ∀ j t ζ, (D' (handleTube g (j, t, ζ)) : T'.carrier) =
      T'.tube (.inl j) (sideParam (σ t) ζ)) (i : Fin g) (s : I) :
    (∃ x, (D x : T.carrier) = T.longitude (.inl i) s ∧
        (D' x : T'.carrier) = T'.longitude (.inl i) s) ∧
      ∃ x, (D x : T.carrier) = T.meridian (.inl i) s ∧
        (D' x : T'.carrier) = T'.meridian (.inl i) s := by
  have hflat : ∀ right r, footApproach i right r ∈ flatPart g := fun right r => by
    show (footApproach i right r : Space) 2 = 0
    simp [footApproach]
  have happ : ∀ right r, ∃ x, (D x : T.carrier) = T.approach (.inl i) right r ∧
      (D' x : T'.carrier) = T'.approach (.inl i) right r := fun right r =>
    ⟨_, (hf _ (hflat right r)).trans rfl, (hf' _ (hflat right r)).trans rfl⟩
  have hpar : ∀ r, ∃ x, (D x : T.carrier) = T.parallel (.inl i) r ∧
      (D' x : T'.carrier) = T'.parallel (.inl i) r := fun r => by
    refine ⟨handleTube g (i, σ r, 1), ?_, ?_⟩
    · rw [ht, unitInterval.symm_symm]; rfl
    · rw [ht', unitInterval.symm_symm]; rfl
  have hcirc : ∀ r, ∃ x, (D x : T.carrier) = T.endCircle (.inl i) r ∧
      (D' x : T'.carrier) = T'.endCircle (.inl i) r := fun r => by
    refine ⟨handleTube g (i, 0, Circle.exp (2 * Real.pi * (r : ℝ))), ?_, ?_⟩
    · rw [ht, unitInterval.symm_zero]; rfl
    · rw [ht', unitInterval.symm_zero]; rfl
  constructor
  · simp only [longitude, Path.trans_apply, Path.symm_apply, Function.comp_apply]
    split_ifs
    · exact happ false _
    · exact hpar _
    · exact happ true _
  · simp only [meridian, Path.trans_apply, Path.symm_apply, Function.comp_apply]
    split_ifs
    · exact happ true _
    · exact hcirc _
    · exact happ true _

/-- The identification of the top surface with the dug face. -/
theorem exists_topHomeomorph (T : BottomTopTangle g f) {M : Cobordism g f}
    {j : C(M.carrier, T.carrier)} (hj : IsEmbedding j)
    (hjT : range (j.comp M.top) = T.dugFace true) :
    ∃ a : standardSurface g ≃ₜ T.dugFace true, ∀ x, (a x : T.carrier) = j (M.top x) := by
  have h : IsEmbedding (j.comp M.top) := hj.comp (M.isEmbedding_param.comp
    ((modelTop g f).continuous.isClosedEmbedding modelTop_injective).isEmbedding)
  exact ⟨h.toHomeomorph.trans (Homeomorph.setCongr hjT), fun x => rfl⟩

/-- The parametrised dug faces of two tangles correspond. -/
theorem exists_dugHomeomorph (T T' : BottomTopTangle g f) :
    ∃ R : T.dugFace true ≃ₜ T'.dugFace true,
      (∀ q (h : T.param q ∈ T.dugFace true), (R ⟨_, h⟩ : T'.carrier) = T'.param q) ∧
      (∀ i t ζ (h : T.tube (.inl i) (sideParam t ζ) ∈ T.dugFace true),
        (R ⟨_, h⟩ : T'.carrier) = T'.tube (.inl i) (sideParam t ζ)) ∧
      ∀ i, (∀ s (h : (T.longitude (.inl i) s : T.carrier) ∈ T.dugFace true),
          (R ⟨_, h⟩ : T'.carrier) = T'.longitude (.inl i) s) ∧
        ∀ s (h : (T.meridian (.inl i) s : T.carrier) ∈ T.dugFace true),
          (R ⟨_, h⟩ : T'.carrier) = T'.meridian (.inl i) s := by
  have := T.isTopologicalManifold.t2Space
  have := T'.isTopologicalManifold.t2Space
  have : CompactSpace (standardSurface g) :=
    isCompact_iff_compactSpace.1 (isCompact_standardSurface g)
  have hemb : ∀ U : BottomTopTangle g f, ∀ D : C(standardSurface g, U.exterior), Injective D →
      IsEmbedding fun x => (D x : U.carrier) := fun U D hD =>
    have := U.isTopologicalManifold.t2Space
    ((continuous_subtype_val.comp D.continuous).isClosedEmbedding
      (Subtype.val_injective.comp hD)).isEmbedding
  obtain ⟨D, hD, hDf, hDt, hDr, hDR⟩ := T.isFaceArcs_top.exists_map T
  obtain ⟨D', hD', hDf', hDt', -, hDR'⟩ := T'.isFaceArcs_top.exists_map T'
  let b := (hemb T D hD).toHomeomorph.trans (Homeomorph.setCongr hDR)
  let b' := (hemb T' D' hD').toHomeomorph.trans (Homeomorph.setCongr hDR')
  have hb : ∀ x (y : T.dugFace true), (D x : T.carrier) = y →
      (b.symm.trans b' y : T'.carrier) = D' x := fun x y h => by
    rw [show y = b x from Subtype.ext h.symm, Homeomorph.trans_apply, b.symm_apply_apply]
    rfl
  refine ⟨b.symm.trans b', fun q h => ?_, fun i t ζ h => ?_, fun i =>
    ⟨fun s h => ?_, fun s h => ?_⟩⟩
  · obtain ⟨x, hx⟩ := hDR.symm.subset h
    obtain ⟨hflat, rfl⟩ := hDr x q hx
    exact (hb x _ hx).trans (hDf' x hflat)
  · refine (hb (handleTube g (i, σ t, ζ)) _ ?_).trans ?_
    · rw [hDt]; simp
    · rw [hDt']; simp
  · obtain ⟨⟨x, hx, hx'⟩, -⟩ := exists_eq_longitude_meridian hDf hDt hDf' hDt' i s
    exact (hb x _ hx).trans hx'
  · obtain ⟨-, x, hx, hx'⟩ := exists_eq_longitude_meridian hDf hDt hDf' hDt' i s
    exact (hb x _ hx).trans hx'

/-- An isotopy relative to the rim is absorbed by the cobordism. -/
theorem exists_homeomorph_top_of_isotopy (M : Cobordism g f) (k : standardSurface g ≃ₜ standardSurface g)
    (W : C(I × standardSurface g, standardSurface g)) (h0 : ∀ x, W (0, x) = x)
    (h1 : ∀ x, W (1, x) = k x) (hb : ∀ s, Bijective fun x => W (s, x))
    (hrim : ∀ s (x : standardSurface g), max |(x : Space) 0| |(x : Space) 1| = 1 → W (s, x) = x) :
    ∃ H : M.carrier ≃ₜ M.carrier, (∀ x, H (M.top x) = M.top (k x)) ∧
      (∀ p, H (M.side p) = M.side p) ∧ ∀ x, H (M.bottom x) = M.bottom x := by
  obtain ⟨Φ, hΦt, hΦs, hΦb⟩ := exists_map_modelSurface
    (ContinuousMap.curry ((modelTop g f).comp
      (W.comp ⟨fun p : standardSurface g × I => (σ p.2, p.1), by fun_prop⟩)))
    (ContinuousMap.curry ((modelSide g f).comp ContinuousMap.fst : C(sideFaces × I, _)))
    (ContinuousMap.curry ((modelBottom g f).comp ContinuousMap.fst : C(standardSurface f × I, _)))
    (fun x y e0 e1 e2 => ContinuousMap.ext fun t => by
      show modelTop g f (W (σ t, x)) = modelSide g f y
      rw [hrim _ x (by rw [e0, e1]; exact y.2.1)]
      exact modelTop_eq_modelSide_iff.2 ⟨e0, e1, e2⟩)
    (fun x y e0 e1 e2 => ContinuousMap.ext fun t =>
      modelBottom_eq_modelSide_iff.2 ⟨e0, e1, e2⟩)
  have ht : ∀ x t, Φ.uncurry (modelTop g f x, t) = modelTop g f (W (σ t, x)) := fun x t =>
    DFunLike.congr_fun (hΦt x) t
  have hs : ∀ y t, Φ.uncurry (modelSide g f y, t) = modelSide g f y := fun y t =>
    DFunLike.congr_fun (hΦs y) t
  have hbo : ∀ x t, Φ.uncurry (modelBottom g f x, t) = modelBottom g f x := fun x t =>
    DFunLike.congr_fun (hΦb x) t
  have hts : ∀ x y t, modelTop g f (W (t, x)) = modelSide g f y →
      modelTop g f x = modelSide g f y := fun x y t e => by
    obtain ⟨e0, e1, -⟩ := modelTop_eq_modelSide_iff.1 e
    rwa [show W (t, x) = x from (hb t).1 (hrim t _ (by rw [e0, e1]; exact y.2.1))] at e
  have hbij : ∀ t, Bijective fun p => Φ.uncurry (p, t) := fun t => by
    refine ⟨fun p q e => ?_, fun p => ?_⟩
    · simp only at e
      rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
        rcases modelSurface_cases' q with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩ <;>
          simp only [ht, hs, hbo] at e
      · rw [(hb _).1 (modelTop_injective e)]
      · exact hts x y _ e
      · exact absurd e (modelTop_ne_modelBottom _ _)
      · exact (hts y x _ e.symm).symm
      · exact e
      · exact e
      · exact absurd e.symm (modelTop_ne_modelBottom _ _)
      · exact e
      · exact e
    · rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
      · obtain ⟨x', hx'⟩ := (hb (σ t)).2 x
        exact ⟨modelTop g f x', (ht x' t).trans (congrArg _ hx')⟩
      · exact ⟨_, hs x t⟩
      · exact ⟨_, hbo x t⟩
  obtain ⟨H, hH⟩ := M.exists_homeomorph_of_isotopy Φ.uncurry hbij
    (fun p => by
      rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
      · rw [ht, unitInterval.symm_one, h0]
      · rw [hs]
      · rw [hbo])
  refine ⟨H, fun x => ?_, fun p => ?_, fun x => ?_⟩
  · exact (hH _).trans (congrArg M.param ((ht x 0).trans
      (by rw [unitInterval.symm_zero, h1])))
  · exact (hH _).trans (congrArg M.param (hs p 0))
  · exact (hH _).trans (congrArg M.param (hbo x 0))

/-- Two presentations are matched by a homeomorphism of the cobordism fixing side and bottom. -/
theorem exists_topMove {T T' : BottomTopTangle g f} {M M' : Cobordism g f}
    {j : C(M.carrier, T.carrier)} {j' : C(M'.carrier, T'.carrier)} (hj : IsEmbedding j)
    (hj' : IsEmbedding j') (hjT : range (j.comp M.top) = T.dugFace true)
    (hjT' : range (j'.comp M'.top) = T'.dugFace true)
    (hjs : ∀ p, j (M.side p) = T.side p) (hjs' : ∀ p, j' (M'.side p) = T'.side p)
    (hl : ∀ i : Fin g,
      HomotopicWithin (T.dugFace true) (T.basePoint (.inl i) : T.carrier)
        (fun s => j (M.top (alphaLoop i s))) (fun s => T.longitude (.inl i) s) ∧
      HomotopicWithin (T.dugFace true) (T.basePoint (.inl i) : T.carrier)
        (fun s => j (M.top (betaLoop i s))) (fun s => T.meridian (.inl i) s))
    (hl' : ∀ i : Fin g,
      HomotopicWithin (T'.dugFace true) (T'.basePoint (.inl i) : T'.carrier)
        (fun s => j' (M'.top (alphaLoop i s))) (fun s => T'.longitude (.inl i) s) ∧
      HomotopicWithin (T'.dugFace true) (T'.basePoint (.inl i) : T'.carrier)
        (fun s => j' (M'.top (betaLoop i s))) (fun s => T'.meridian (.inl i) s)) :
    ∃ (R : T.dugFace true ≃ₜ T'.dugFace true) (H : M.carrier ≃ₜ M.carrier)
      (k : standardSurface g ≃ₜ standardSurface g),
      (∀ q (h : T.param q ∈ T.dugFace true), (R ⟨_, h⟩ : T'.carrier) = T'.param q) ∧
      (∀ i t ζ (h : T.tube (.inl i) (sideParam t ζ) ∈ T.dugFace true),
        (R ⟨_, h⟩ : T'.carrier) = T'.tube (.inl i) (sideParam t ζ)) ∧
      (∀ x (h : j (M.top x) ∈ T.dugFace true), (R ⟨_, h⟩ : T'.carrier) = j' (M'.top (k x))) ∧
      (∀ x, H (M.top x) = M.top (k x)) ∧
      (∀ p, H (M.side p) = M.side p) ∧ ∀ x, H (M.bottom x) = M.bottom x := by
  obtain ⟨a, ha⟩ := T.exists_topHomeomorph hj hjT
  obtain ⟨a', ha'⟩ := T'.exists_topHomeomorph hj' hjT'
  obtain ⟨R, hRp, hRt, hRl⟩ := exists_dugHomeomorph T T'
  let k : standardSurface g ≃ₜ standardSurface g := a.trans (R.trans a'.symm)
  have hk : ∀ x, (R (a x) : T'.carrier) = j' (M'.top (k x)) := fun x => by
    rw [← ha', show a' (k x) = R (a x) from a'.apply_symm_apply _]
  have hrim : ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 → k x = x :=
    fun x hx => by
      let y : sideFaces := ⟨!₂[(x : Space) 0, (x : Space) 1, 1], hx, abs_one.le⟩
      have hy : ∀ N : Cobordism g f, N.top x = N.side y := fun N =>
        congrArg N.param (modelTop_eq_modelSide_iff.2 ⟨rfl, rfl, rfl⟩)
      have h : (R (a x) : T'.carrier) = T'.side y := by
        rw [show a x = ⟨T.param (modelSide 0 0 y), (show T.side y ∈ T.dugFace true from
          hjT ▸ ⟨x, (congrArg j (hy M)).trans (hjs y)⟩)⟩ from
            Subtype.ext ((ha x).trans ((congrArg j (hy M)).trans (hjs y)))]
        exact hRp _ _
      refine a'.injective (Subtype.ext ?_)
      rw [show a' (k x) = R (a x) from a'.apply_symm_apply _, h, ha', hy, hjs']
  have hloop : ∀ (i : Fin g) (γ : Path (surfaceBasepoint g) (surfaceBasepoint g))
      (μ : Path (T.basePoint (.inl i)) (T.basePoint (.inl i)))
      (μ' : Path (T'.basePoint (.inl i)) (T'.basePoint (.inl i))),
      HomotopicWithin (T.dugFace true) (T.basePoint (.inl i) : T.carrier)
        (fun s => j (M.top (γ s))) (fun s => μ s) →
      HomotopicWithin (T'.dugFace true) (T'.basePoint (.inl i) : T'.carrier)
        (fun s => j' (M'.top (γ s))) (fun s => μ' s) →
      (∀ s (h : (μ s : T.carrier) ∈ T.dugFace true), (R ⟨_, h⟩ : T'.carrier) = μ' s) →
      mapOfEq (k : C(standardSurface g, standardSurface g))
        (hrim (surfaceBasepoint g) (by simp [surfaceBasepoint]))
        (fromPath (Path.Homotopic.Quotient.mk γ)) = fromPath (Path.Homotopic.Quotient.mk γ) := by
    intro i γ μ μ' h h' hR
    obtain ⟨F, hF0, hF1, hFx, hFS⟩ := h
    obtain ⟨F', hF'0, hF'1, hF'x, hF'S⟩ := h'
    have hbase : (a (surfaceBasepoint g) : T.carrier) = T.basePoint (.inl i) := by
      rw [ha, ← γ.source]; exact (hF0 0).symm.trans (hFx 0).1
    have hbase' : (a' (surfaceBasepoint g) : T'.carrier) = T'.basePoint (.inl i) := by
      rw [ha', ← γ.source]; exact (hF'0 0).symm.trans (hF'x 0).1
    let μS : Path (a (surfaceBasepoint g)) (a (surfaceBasepoint g)) :=
      { toFun := fun s => ⟨(μ s : T.carrier), (show F (1, s) = (μ s : T.carrier) from hF1 s) ▸ hFS (1, s)⟩
        continuous_toFun := (continuous_subtype_val.comp μ.continuous).subtype_mk _
        source' := Subtype.ext ((congrArg Subtype.val μ.source).trans hbase.symm)
        target' := Subtype.ext ((congrArg Subtype.val μ.target).trans hbase.symm) }
    let μS' : Path (a' (surfaceBasepoint g)) (a' (surfaceBasepoint g)) :=
      { toFun := fun s => ⟨(μ' s : T'.carrier), (show F' (1, s) = (μ' s : T'.carrier) from hF'1 s) ▸ hF'S (1, s)⟩
        continuous_toFun := (continuous_subtype_val.comp μ'.continuous).subtype_mk _
        source' := Subtype.ext ((congrArg Subtype.val μ'.source).trans hbase'.symm)
        target' := Subtype.ext ((congrArg Subtype.val μ'.target).trans hbase'.symm) }
    refine mapOfEq_eq_of_homotopic a a' R _ (μ := μS) (μ' := μS') ?_ ?_
      fun s => Subtype.ext (hR s _)
    · exact homotopic_of_homotopicWithin ⟨F, fun s => (hF0 s).trans (ha _).symm, hF1,
        fun t => ⟨(hFx t).1.trans hbase.symm, (hFx t).2.trans hbase.symm⟩, hFS⟩
    · exact homotopic_of_homotopicWithin ⟨F', fun s => (hF'0 s).trans (ha' _).symm, hF'1,
        fun t => ⟨(hF'x t).1.trans hbase'.symm, (hF'x t).2.trans hbase'.symm⟩, hF'S⟩
  obtain ⟨W, h0, h1, hb, hW⟩ := exists_isotopy_rim k hrim fun c hc => by
    rcases hc with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact hloop i _ _ _ (hl i).1 (hl' i).1 (hRl i).1
    · exact hloop i _ _ _ (hl i).2 (hl' i).2 (hRl i).2
  obtain ⟨H, hHt, hHs, hHb⟩ := exists_homeomorph_top_of_isotopy M k W h0 h1 hb hW
  refine ⟨R, H, k, hRp, hRt, fun x h => ?_, hHt, hHs, hHb⟩
  rw [show (⟨_, h⟩ : T.dugFace true) = a x from Subtype.ext (ha x).symm, hk]

/-- The bottom surface of a presentation lies where the parameters say. -/
theorem bottom_eq_of_presents {T : BottomTopTangle g f} {M : Cobordism g f}
    {j : C(M.carrier, T.carrier)}
    (hjf : ∀ (q : standardSurface f) (q' : standardSurface 0),
      (q' : Space) = q → j (M.bottom q) = T.bottom q')
    (hjt : ∀ (i : Fin f) (t : I) (θ : ℝ) (q : standardSurface f),
      (q : Space) = handleTubePoint i t θ →
        j (M.bottom q) =
          T.tube (.inr i) (TubeDomain.of t (Circle.exp θ) (by rw [Circle.norm_coe]; norm_num)))
    (x : standardSurface f) :
    (∀ p : Fin f × I × Circle, x = handleTube f p →
      j (M.bottom x) = T.tube (.inr p.1) (sideParam p.2.1 p.2.2)) ∧
    (x ∈ flatPart f → j (M.bottom x) = T.param (faceUnder false x)) := by
  refine ⟨?_, fun hx => ?_⟩
  · rintro ⟨i, t, ζ⟩ rfl
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective ζ
    exact hjt i t θ _ (by rw [handleTube_exp, coe_tubeStrip i t.2])
  · have hx2 : (x : Space) 2 = 0 := hx
    refine (hjf x ⟨x, square_mem x.2.1 x.2.2.1 hx2⟩ rfl).trans (congrArg T.param (Subtype.ext ?_))
    obtain ⟨c0, c1, c2⟩ := coe_modelBottom (g := 0) (f := 0) ⟨x, square_mem x.2.1 x.2.2.1 hx2⟩
    rw [coe_faceUnder]
    refine eq_iff_coord.2 ⟨c0, c1, c2.trans ?_⟩
    simp [hx2, faceHeight]

/-- **A tangle presents at most one cobordism.** -/
theorem Presents.cobordism_equivalent {T : BottomTopTangle g f} {M M' : Cobordism g f}
    (hM : T.Presents M) (hM' : T.Presents M') : M.Equivalent M' := by
  obtain ⟨j, hj, hjr, hjs, hjf, hjt, hjT, hl⟩ := hM
  obtain ⟨j', hj', hjr', hjs', hjf', hjt', hjT', hl'⟩ := hM'
  obtain ⟨R, H, k, hRp, hRt, hRk, hHt, hHs, hHb⟩ := exists_topMove hj hj' hjT hjT' hjs hjs' hl hl'
  let F : M.carrier ≃ₜ M'.carrier :=
    hj.toHomeomorph.trans ((Homeomorph.setCongr (hjr.trans hjr'.symm)).trans
      hj'.toHomeomorph.symm)
  have hF : ∀ a, j' (F a) = j a := fun a => congrArg Subtype.val
    (hj'.toHomeomorph.apply_symm_apply ⟨j a, (hjr.trans hjr'.symm).subset ⟨a, rfl⟩⟩)
  have hFeq : ∀ {a b}, j' b = j a → F a = b := fun e => hj'.injective ((hF _).trans e.symm)
  have hid : ∀ y : T.dugFace true, (R y : T.carrier) = y := by
    rintro ⟨y, hy⟩
    rcases hy with hp | ht
    · obtain ⟨⟨q, -, rfl⟩, -⟩ := hp
      exact hRp q _
    · obtain ⟨b, hb, ⟨t, w⟩, hw, rfl⟩ := mem_iUnion₂.1 ht
      rcases b with i | i
      · exact hRt i t ⟨(w : ℂ), by simpa [Submonoid.unitSphere] using hw⟩ _
      · simp [ArcIndex.isTop] at hb
  refine Cobordism.equivalent_of_homeomorph (H.symm.trans F) fun p => ?_
  show F (H.symm (M.param p)) = M'.param p
  rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · have hx : H.symm (M.top x) = M.top (k.symm x) := by
      rw [Homeomorph.symm_apply_eq, hHt, k.apply_symm_apply]
    show F (H.symm (M.top x)) = M'.top x
    rw [hx]
    refine hFeq ?_
    have h := hRk (k.symm x) (hjT ▸ mem_range_self (k.symm x))
    rw [hid, k.apply_symm_apply] at h
    exact h.symm
  · show F (H.symm (M.side x)) = M'.side x
    rw [(Homeomorph.symm_apply_eq H).2 (hHs x).symm]
    exact hFeq ((hjs' x).trans (hjs x).symm)
  · show F (H.symm (M.bottom x)) = M'.bottom x
    rw [(Homeomorph.symm_apply_eq H).2 (hHb x).symm]
    refine hFeq ?_
    rcases (range_handleTube_union_flatPart f).symm.subset (mem_univ x) with ⟨p, rfl⟩ | hx
    · rw [(bottom_eq_of_presents hjf' hjt' _).1 p rfl, (bottom_eq_of_presents hjf hjt _).1 p rfl]
    · rw [(bottom_eq_of_presents hjf' hjt' x).2 hx, (bottom_eq_of_presents hjf hjt x).2 hx]

/-- **Tangles presenting one cobordism are carried to each other**, parametrised boundary to
parametrised boundary and parametrised unit tubes to parametrised unit tubes. -/
theorem exists_homeomorph_of_presents {T T' : BottomTopTangle g f} {M M' : Cobordism g f}
    (he : M.Equivalent M') (hM : T.Presents M) (hM' : T'.Presents M') :
    ∃ F : T.carrier ≃ₜ T'.carrier, (∀ q, F (T.param q) = T'.param q) ∧
      T.orientation.PreservesOn T'.orientation F univ ∧
      ∀ a p, ‖((p : TubeDomain).2 : ℂ)‖ ≤ 1 → F (T.tube a p) = T'.tube a p := by
  obtain ⟨j, hj, hjr, hjs, hjf, hjt, hjT, hl⟩ := hM
  obtain ⟨j', hj', hjr', hjs', hjf', hjt', hjT', hl'⟩ := hM'
  obtain ⟨e, he, -⟩ := he
  obtain ⟨R, H, k, hRp, hRt, hRk, hHt, hHs, hHb⟩ := exists_topMove hj hj' hjT hjT' hjs hjs' hl hl'
  let G : T.exterior ≃ₜ T'.exterior :=
    ((Homeomorph.setCongr hjr.symm).trans hj.toHomeomorph.symm).trans
      ((H.trans e).trans (hj'.toHomeomorph.trans (Homeomorph.setCongr hjr')))
  have hG : ∀ (y : M.carrier) (h : j y ∈ T.exterior), (G ⟨_, h⟩ : T'.carrier) = j' (e (H y)) :=
    fun y h => by
      have : hj.toHomeomorph.symm (Homeomorph.setCongr hjr.symm ⟨_, h⟩) = y :=
        (Homeomorph.symm_apply_eq _).2 rfl
      show j' (e (H (hj.toHomeomorph.symm (Homeomorph.setCongr hjr.symm ⟨_, h⟩)))) = _
      rw [this]
  have htop : ∀ (z : T.carrier) (hz : z ∈ T.dugFace true) (h : z ∈ T.exterior),
      (G ⟨z, h⟩ : T'.carrier) = R ⟨z, hz⟩ := fun z hz h => by
    obtain ⟨x, rfl⟩ := hjT.symm.subset hz
    refine (hG (M.top x) h).trans ?_
    rw [hHt, show e (M.top (k x)) = M'.top (k x) from he _]
    exact (hRk x hz).symm
  have hbot : ∀ (x : standardSurface f) (h : j (M.bottom x) ∈ T.exterior),
      (G ⟨_, h⟩ : T'.carrier) = j' (M'.bottom x) := fun x h => by
    rw [hG, hHb]
    exact congrArg j' (he _)
  have hGp : ∀ q (h : T.param q ∈ T.exterior), (G ⟨_, h⟩ : T'.carrier) = T'.param q := fun q h => by
    rcases modelSurface_cases' q with ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨x, rfl⟩
    · have hz : T.param (modelTop 0 0 x) ∈ T.dugFace true := by
        refine Or.inl ⟨⟨_, ?_, rfl⟩, h⟩
        show (modelTop 0 0 x : Space) 2 = _
        rw [(coe_modelTop (f := 0) x).2.2, apply_two_eq_zero_of_square]
        simp [faceHeight]
      rw [htop _ hz h, hRp]
    · obtain ⟨_, h', e1⟩ : ∃ h₀ h', (G ⟨T.param (modelSide 0 0 y), h₀⟩ : T'.carrier) =
          (G ⟨j (M.side y), h'⟩ : T'.carrier) := ⟨h, hjr ▸ mem_range_self _, by
            simp only [hjs]; rfl⟩
      refine e1.trans ((hG _ h').trans ?_)
      rw [hHs]
      exact (congrArg j' (he _)).trans (hjs' y)
    · have hx2 : (x : Space) 2 = 0 := apply_two_eq_zero_of_square x
      have hout : ∀ i : Fin f, (1 / 12 : ℝ) ^ 2 ≤ coreDistSq f i (x : Space) := fun i => by
        by_contra hc
        obtain ⟨l, w, hw, hxw⟩ := exists_foot_of_coreDistSq_lt i
          (x := (x : Space) 0) (y := (x : Space) 1) (by
            rwa [show (!₂[(x : Space) 0, (x : Space) 1, 0] : Space) = x from
              eq_iff_coord.2 ⟨rfl, rfl, hx2.symm⟩, ← not_le])
        have hq : modelBottom 0 0 x = footFacePoint false i l w := by
          refine Subtype.ext ?_
          rw [coe_footFacePoint false i l (by linarith : ‖w‖ ≤ 2)]
          obtain ⟨c0, c1, c2⟩ := coe_modelBottom (g := 0) (f := 0) x
          obtain ⟨e0, e1, -⟩ := eq_iff_coord.1 hxw
          exact eq_iff_coord.2 ⟨c0.trans e0.symm, c1.trans e1.symm,
            c2.trans (by simp [hx2, faceHeight, handlePoint])⟩
        have hw2 : w ∈ Metric.closedBall (0 : ℂ) 2 := mem_closedBall_zero_iff.2 (by linarith)
        rw [hq, ← T.isFaceArcs_bottom.tube_eq i l ⟨w, hw2⟩] at h
        exact absurd ((T.tube_mem_exterior_iff _ _).1 h) (not_le.2 hw)
      have hmem : (x : Space) ∈ standardSurface f :=
        ⟨x.2.1, x.2.2.1, hx2.ge, Or.inl ⟨hx2, hout⟩⟩
      have e1 : j (M.bottom ⟨x, hmem⟩) = T.param (modelBottom 0 0 x) :=
        hjf ⟨x, hmem⟩ x rfl
      have h' : j (M.bottom ⟨x, hmem⟩) ∈ T.exterior := e1 ▸ h
      rw [show (⟨_, h⟩ : T.exterior) = ⟨_, h'⟩ from Subtype.ext e1.symm, hbot]
      exact hjf' ⟨x, hmem⟩ x rfl
  have hGt : ∀ a t ζ (h : T.tube a (sideParam t ζ) ∈ T.exterior),
      (G ⟨_, h⟩ : T'.carrier) = T'.tube a (sideParam t ζ) := fun a t ζ h => by
    rcases a with i | i
    · have hz : T.tube (.inl i) (sideParam t ζ) ∈ T.dugFace true :=
        Or.inr (mem_iUnion₂.2 ⟨.inl i, rfl, _, Circle.norm_coe ζ, rfl⟩)
      rw [htop _ hz h, hRt]
    · have e1 := (bottom_eq_of_presents hjf hjt _).1 (i, t, ζ) rfl
      have h' : j (M.bottom (handleTube f (i, t, ζ))) ∈ T.exterior := e1 ▸ h
      rw [show (⟨_, h⟩ : T.exterior) = ⟨_, h'⟩ from Subtype.ext e1.symm, hbot]
      exact (bottom_eq_of_presents hjf' hjt' _).1 (i, t, ζ) rfl
  obtain ⟨F, hFp, hFo, hFt, -⟩ := exists_homeomorph_fill G hGp hGt
  exact ⟨F, hFp, hFo, hFt⟩

end BottomTopTangle

end FiniteTypeFoundations

end
