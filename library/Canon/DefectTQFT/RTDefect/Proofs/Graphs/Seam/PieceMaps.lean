/-
The maps of the sheets of a model into those of a glued model, and the circles of a sheet.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.PictureEnds
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.SeamCoords
import Canon.Lemmas.Bordism.GluingMaps

/-!
# Sheets mapped into glued sheets

A map of sheets which carries bicollars to bicollars along a smooth immersion of bordisms is a
smooth immersion, positive inside.  The circle of a rim is a whole component of the boundary of
its sheet.

## Main results

* `FieldTheoryResults.RTDefect.exists_pieceMap`: the maps of the pieces.
* `FieldTheoryResults.RTDefect.range_rim_eq_component`: the circles.
* `FieldTheoryResults.RTDefect.preservesAt_left_of_interior`,
  `FieldTheoryResults.RTDefect.preservesAt_right_of_interior`: the inclusions of a gluing inside.
-/

open Set Function Filter Topology Manifold CategoryTheory MonoidalCategory BordismB
open DefectTQFT DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

section Inclusions

variable {A B D : BordismB.ClosedOrientedManifold 2} {V : BordismB A B} {V' : BordismB B D}
  {X : BordismB A D} {j₁ : V.carrier → X.carrier} {j₂ : V'.carrier → X.carrier}

/-- Inside, the first inclusion of a gluing keeps the orientation. -/
theorem preservesAt_left_of_interior (h : BordismB.IsGluing V V' X j₁ j₂) {w : V.carrier}
    (hw : w ∈ (𝓡∂ (2 + 1)).interior V.carrier) :
    V.orientation.PreservesAt X.orientation j₁ w := by
  refine (h.2.2.2.1 w fun hs => ?_).2
  obtain ⟨y, rfl⟩ := (BordismB.IsGluing.mem_outSeam_iff V w).1 hs
  refine disjoint_left.1 (𝓡∂ (2 + 1)).disjoint_interior_boundary hw ?_
  rw [V.boundary_eq]
  exact Or.inr ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩

/-- Inside, the second inclusion of a gluing keeps the orientation. -/
theorem preservesAt_right_of_interior (h : BordismB.IsGluing V V' X j₁ j₂) {w : V'.carrier}
    (hw : w ∈ (𝓡∂ (2 + 1)).interior V'.carrier) :
    V'.orientation.PreservesAt X.orientation j₂ w := by
  refine (h.2.2.2.2.1 w fun hs => ?_).2
  obtain ⟨y, rfl⟩ := (BordismB.IsGluing.mem_inSeam_iff V' w).1 hs
  refine disjoint_left.1 (𝓡∂ (2 + 1)).disjoint_interior_boundary hw ?_
  rw [V'.boundary_eq]
  exact Or.inl ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩

end Inclusions

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S S' T T' : BordismB.ExtendedSurface}
  {P : CircleModel θ S} {P' : CircleModel θ S'} {R : CircleModel θ T} {R' : CircleModel θ T'}
  {V : BordismB S.surface S'.surface} {X : BordismB T.surface T'.surface}
  (M : WallModel k P P' V) (N : WallModel k R R' X)

/-- **The map of a piece.**  It is smooth and immersive everywhere and positive inside. -/
theorem exists_pieceMap {j : V.carrier → X.carrier}
    (hj : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j)
    (hji : ∀ w, Injective (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j w))
    (hjo : ∀ w ∈ (𝓡∂ (2 + 1)).interior V.carrier, V.orientation.PreservesAt X.orientation j w)
    {σ : Fin M.count → Fin N.count} {φ : ∀ a, (M.sheet a).carrier → (N.sheet (σ a)).carrier}
    (hf : Continuous fun p : Σ a, (M.sheet a).carrier =>
      (⟨σ p.1, φ p.1 p.2⟩ : Σ i, (N.sheet i).carrier))
    (hband : ∀ a x r, N.band (σ a) (φ a x, r) = j (M.band a (x, r))) {a : Fin M.count}
    {i : Fin N.count} (h : σ a = i) :
    ∃ ψ : (M.sheet a).carrier → (N.sheet i).carrier,
      (∀ x, (⟨i, ψ x⟩ : Σ i, (N.sheet i).carrier) = ⟨σ a, φ a x⟩) ∧
      (∀ x r, N.band i (ψ x, r) = j (M.band a (x, r))) ∧
      (∀ x, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ ψ x ∧ Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x)) ∧
      (∀ x ∈ (𝓡∂ 2).interior (M.sheet a).carrier,
        (M.sheet a).orientation.PreservesAt (N.sheet i).orientation ψ x) ∧
      ∀ x, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (φ a) x →
        IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ ψ x := by
  subst h
  refine ⟨φ a, fun x => rfl, hband a, ?_⟩
  have hc : Continuous (φ a) :=
    (IsEmbedding.sigmaMk (σ := fun i => (N.sheet i).carrier) (i := σ a)).isInducing.continuous_iff.2
      (hf.comp (continuous_sigmaMk (σ := fun a => (M.sheet a).carrier) (i := a)))
  set H : (M.sheet a).carrier × ℝ → (N.sheet (σ a)).carrier × ℝ := Prod.map (φ a) id
  have hH : N.band (σ a) ∘ H = j ∘ M.band a := funext fun q => hband a q.1 q.2
  have hHs : ∀ q, ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ)) ∞ H q := fun q => by
    obtain ⟨Φ, hq, hΦ⟩ := N.isLocalDiffeomorph_band (σ a) (H q)
    have hjq : ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ (N.band (σ a) ∘ H) q :=
      hH ▸ (hj.comp (M.isLocalDiffeomorph_band a).contMDiff) q
    refine ((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds ?_)).comp q
      hjq).congr_of_eventuallyEq ?_
    · show N.band (σ a) (H q) ∈ Φ.target
      rw [hΦ hq]
      exact Φ.map_source' hq
    · filter_upwards [(hc.prodMap continuous_id).continuousAt.preimage_mem_nhds
        (Φ.open_source.mem_nhds hq)] with y hy
      show H y = Φ.symm (N.band (σ a) (H y))
      rw [hΦ hy]
      exact (Φ.left_inv' hy).symm
  have hs : ∀ x, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (φ a) x := fun x =>
    (contMDiffAt_fst.comp x ((hHs (x, 0)).comp x
      (contMDiffAt_id.prodMk (contMDiffAt_const (c := (0 : ℝ))))) :)
  have hd : ∀ x, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (φ a) x := fun x =>
    (hs x).mdifferentiableAt (by simp)
  have hi : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ a) x) := fun x => by
    have e : mfderiv ((𝓡∂ 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) (N.band (σ a) ∘ H) (x, (0 : ℝ)) =
        mfderiv ((𝓡∂ 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) (j ∘ M.band a) (x, (0 : ℝ)) := by rw [hH]
    have e' : ∀ v, mfderiv ((𝓡∂ 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) (N.band (σ a)) (H (x, (0 : ℝ)))
          (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ)) H (x, (0 : ℝ)) v) =
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (M.band a (x, 0))
          (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) (M.band a) (x, (0 : ℝ)) v) := fun v =>
      (mfderiv_comp_apply (x, (0 : ℝ)) ((N.isLocalDiffeomorph_band _ _).mdifferentiableAt (by simp))
        ((hHs _).mdifferentiableAt (by simp)) v).symm.trans
      ((congrFun (congrArg DFunLike.coe e) v).trans
        (mfderiv_comp_apply (x, (0 : ℝ)) (hj.mdifferentiableAt (by simp))
          ((M.isLocalDiffeomorph_band a _).mdifferentiableAt (by simp)) v))
    have hinj : Injective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ)) H (x, (0 : ℝ))) :=
      fun v w hvw => ((M.isLocalDiffeomorph_band a _).mfderivToContinuousLinearEquiv
        (by simp)).injective (hji _ ((e' v).symm.trans ((congrArg _ hvw).trans (e' w))))
    intro v w hvw
    have hvw' : mfderiv ((𝓡∂ 2).prod 𝓘(ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ)) H (x, (0 : ℝ)) (v, (0 : ℝ)) =
        mfderiv ((𝓡∂ 2).prod 𝓘(ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ)) H (x, (0 : ℝ)) (w, (0 : ℝ)) := by
      rw [mfderiv_prodMap (hd x) mdifferentiableAt_id]
      exact Prod.ext hvw rfl
    exact congrArg Prod.fst (hinj hvw')
  refine ⟨fun x => ⟨hs x, hi x⟩, fun x hx => ?_, fun x hx => hx⟩
  have hw : M.band a (x, 0) ∈ (𝓡∂ (2 + 1)).interior V.carrier := by
    by_contra hn
    exact disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary hx
      ((band_mem_boundary_iff M a x 0).1 ((𝓡∂ (2 + 1)).compl_interior.subset hn))
  have hcomp : ((M.sheet a).orientation.prod DefectTQFT.FRS.realLine).PreservesAt X.orientation
      (j ∘ M.band a) (x, 0) :=
    Manifold.Orientation.PreservesAt.comp (hjo _ hw) (M.preserves_band a _)
      (hj.mdifferentiableAt (by simp))
      ((M.isLocalDiffeomorph_band a _).mdifferentiableAt (by simp))
  have hHo : ((M.sheet a).orientation.prod DefectTQFT.FRS.realLine).PreservesAt
      ((N.sheet (σ a)).orientation.prod DefectTQFT.FRS.realLine) H (x, 0) :=
    Manifold.Orientation.PreservesAt.of_comp_left (N.preserves_band _ _) (hH.symm ▸ hcomp)
      ((N.isLocalDiffeomorph_band _ _).mdifferentiableAt (by simp))
      ((hHs _).mdifferentiableAt (by simp))
  have hsurj : ∀ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      Function.Injective L → Function.Surjective L := fun L hL =>
    LinearMap.surjective_of_injective (f := L.toLinearMap) hL
  exact hHo.fst_of_prodMap (Manifold.Orientation.preservesAt_id _ _)
    ⟨hi x, hsurj _ (hi x)⟩ (hd x) mdifferentiableAt_id

/-- The circle of a rim is on the boundary of its sheet. -/
theorem rim_zero_mem_boundary (b : Fin P.count ⊕ Fin P'.count) (z : Circle) :
    M.rim b (halfLineMk 0, z) ∈ (𝓡∂ 2).boundary (M.sheet (M.owner b)).carrier := by
  obtain ⟨η, hη, hprod, -⟩ := exists_trace M
  refine (band_mem_boundary_iff M _ _ 0).1 ?_
  rw [hprod b _ (by simpa using hη.le) z 0]
  exact (V.doubleCollar_mem_boundary_iff _).2 (by simp)

/-- **The circle of a rim is a component of the boundary** of its sheet. -/
theorem range_rim_eq_component (b : Fin P.count ⊕ Fin P'.count) :
    range (fun z => M.rim b (halfLineMk 0, z)) =
      connectedComponentIn ((𝓡∂ 2).boundary (M.sheet (M.owner b)).carrier)
        (M.rim b (halfLineMk 0, 1)) := by
  classical
  set a := M.owner b
  set F : {c // M.owner c = a} → Set (M.sheet a).carrier := fun c =>
    range fun z => sheetRim M a c (halfLineMk 0, z)
  have hFc : ∀ c, IsClosed (F c) := fun c => (isCompact_range
    ((isLocalDiffeomorph_sheetRim M a c).contMDiff.continuous.comp
      (Continuous.prodMk_right (halfLineMk 0)))).isClosed
  have hdisj : ∀ c c', ∀ x ∈ F c, x ∈ F c' → c = c' := by
    rintro c c' _ ⟨z, rfl⟩ ⟨z', e⟩
    exact (congrArg Prod.fst (injective_sheetRim M a (a₁ := (c', (halfLineMk 0, z')))
      (a₂ := (c, (halfLineMk 0, z))) e)).symm
  have hb : F ⟨b, rfl⟩ = range fun z => M.rim b (halfLineMk 0, z) := rfl
  rw [← hb]
  refine Subset.antisymm ((isPreconnected_range
    ((M.isLocalDiffeomorph_rim b).contMDiff.continuous.comp
      (Continuous.prodMk_right (halfLineMk 0)))).subset_connectedComponentIn
        (mem_range_self (1 : Circle)) ?_) ?_
  · rintro _ ⟨z, rfl⟩
    exact rim_zero_mem_boundary M b z
  · set Ro : Set (M.sheet a).carrier := ⋃ c ∈ {c | c ≠ ⟨b, rfl⟩}, F c with hRo
    have hRc : IsClosed Ro := (Set.toFinite _).isClosed_biUnion fun c _ => hFc c
    have hcov : connectedComponentIn ((𝓡∂ 2).boundary (M.sheet a).carrier)
        (M.rim b (halfLineMk 0, 1)) ⊆ F ⟨b, rfl⟩ ∪ Ro := by
      intro x hx
      obtain ⟨c, ⟨u, z⟩, hu, rfl⟩ := mem_iUnion.1
        (boundary_subset_sheetRim M a (connectedComponentIn_subset _ _ hx))
      obtain rfl : u = halfLineMk 0 := by rw [← halfLineMk_coord u, hu]
      by_cases hc : c = ⟨b, rfl⟩
      · exact Or.inl (hc ▸ mem_range_self z)
      · exact Or.inr (mem_biUnion (x := c) hc (mem_range_self z))
    have hdis : Disjoint (F ⟨b, rfl⟩) Ro := disjoint_left.2 fun x hx hx' => by
      obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx'
      exact hc (hdisj c _ x hxc hx)
    intro x hx
    refine (hcov hx).resolve_right fun hxR => ?_
    obtain ⟨y, -, hy⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn
      _ _ (hFc _) hRc hcov
      ⟨_, mem_connectedComponentIn (rim_zero_mem_boundary M b 1), mem_range_self (1 : Circle)⟩
      ⟨x, hx, hxR⟩
    exact disjoint_left.1 hdis hy.1 hy.2

/-- Different circles of the ends are different in the sheets. -/
theorem sigmaRim_ne {c c' : Fin P.count ⊕ Fin P'.count} (h : c ≠ c')
    (q q' : EuclideanHalfSpace 1 × Circle) : sigmaRim M c q ≠ sigmaRim M c' q' := fun e =>
  h (congrArg Sigma.fst (M.injective_rim (a₁ := ⟨c, q⟩) (a₂ := ⟨c', q'⟩) e))

/-- An insertion is the point over `1` of a circle of an end. -/
theorem exists_port_rim (a : Fin M.count) (b : (M.sheet a).Bdry) :
    ∃ c, (⟨M.owner c, M.port c⟩ : Σ a, (M.sheet a).Bdry) = ⟨a, b⟩ ∧
      sigmaRim M c (halfLineMk 0, 1) = ⟨a, (M.sheet a).bdryPt b⟩ := by
  obtain ⟨c, e⟩ := M.exists_port a b
  cases e
  exact ⟨c, rfl, congrArg (Sigma.mk _) (M.bdryPt_port c).symm⟩

/-- The boundary of a sheet off some of the circles is closed. -/
theorem isClosed_boundary_off (a : Fin M.count) (s : Set (Fin P.count ⊕ Fin P'.count)) :
    IsClosed {x : (M.sheet a).carrier | x ∈ (𝓡∂ 2).boundary (M.sheet a).carrier ∧
      ∀ c ∈ s, ∀ z, sigmaRim M c (halfLineMk 0, z) ≠ ⟨a, x⟩} := by
  have hc : IsClosed (⋃ c ∈ sᶜ, range fun z => sigmaRim M c (halfLineMk 0, z)) :=
    (Set.toFinite _).isClosed_biUnion fun c _ => (isCompact_range
      ((continuous_sigmaMk (σ := fun a => (M.sheet a).carrier) (i := M.owner c)).comp
        ((M.isLocalDiffeomorph_rim _).contMDiff.continuous.comp
          (Continuous.prodMk_right _)))).isClosed
  convert hc.preimage (continuous_sigmaMk (σ := fun a => (M.sheet a).carrier) (i := a)) using 1
  ext x
  simp only [mem_ofPred_eq, mem_preimage, mem_iUnion, mem_range, exists_prop, mem_compl_iff]
  constructor
  · rintro ⟨hx, hne⟩
    obtain ⟨c, z, e⟩ := M.boundary_eq a x hx
    exact ⟨c, fun hc => hne c hc z e, z, e⟩
  · rintro ⟨c, hc, z, e⟩
    refine ⟨?_, fun c' hc' z' e' => sigmaRim_ne M (c := c') (c' := c)
      (fun h => hc (h ▸ hc')) _ _ (e'.trans e.symm)⟩
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
    exact eq_of_heq e ▸ rim_zero_mem_boundary M _ z

end FieldTheoryResults.RTDefect

end
