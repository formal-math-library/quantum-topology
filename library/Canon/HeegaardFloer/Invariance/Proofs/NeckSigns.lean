/-
The signs of the discs of a long neck model are those of the discs of the diagram.
-/
import Canon.HeegaardFloer.Invariance.Proofs.NeckCrossing
import Canon.Lemmas.FloerApplications.Signs.CoordinateSystems
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SystemChange
import Canon.Lemmas.FloerApplications.Signs.Proofs.DiskSignUnit
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.CrossedDiskSign
import Canon.Lemmas.FloerTheory.HFInvariance.PointedMatching
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.FramedQuadruple
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusModelInvariance
import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.SphereFrame
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SignSystemNormal
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TorusFraming
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateFrames.GluedFrames

/-!
# The signs of a long neck

The discs of index one and bounded multiplicity of a long neck model are the old discs with the
crossing of the torus added and carried by the map of the neck.  The systems of orientations of
the product framings, carried by that map, give such a disc the sign of the old one, and its
domain is the old one off the disc of the neck (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, §10).

## Main results

* `HeegaardFloer.NeckSigns.exists_systems_hasDiskSign_neck`: the signs.
* `HeegaardFloer.NeckSigns.exists_model_levelOrbits_diskSign`: a model whose discs up to a
  multiplicity correspond to those of the diagram with their signs and domains.
-/

open Set Metric Topology Filter Function SymmetricProductSpace HeegaardFloer FloerAnalysis
open FloerAnalysis.Stab FloerAnalysis.Orientation
open FarFloer.Signs (CarriesCrossed IsCoordinateFrame IsCoordinateSystem hasDiskSign_crossed
  isCoordinateSystem_orientationOfSigns isTamedPath_of_isPath
  isStraightJoining_const diskSign_eq_one_or_of_isRegularDisc restrictSigns
  isSignSystem_restrictSigns isNormalised_restrictSigns pushDeriv glueDeriv_apply blockMap
  fst_blockMap snd_blockMap scalarBlock scalarBlock_apply lastSplitting orientationOfSigns)
open RefinedNotions.SignedNaturality (isCoordinateFrame_glued)

open scoped Manifold ContDiff NNReal ENNReal

noncomputable section

namespace HeegaardFloer.NeckSigns

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}
  {S : StabSetup D A J} {B : ℝ} {K : ℝ≥0} {χ : AngleTorus → ℝ}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {t : ℝ}
  {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {β : ℂ → ℝ} {A' : AnalyticData (modelDiagram D c hc hdis)}
  {J' : MinusContinuation.DiagramPath (modelDiagram D c hc hdis)}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}

/-- A map that intertwines the path of the disjoint union with a path carries the crossed path. -/
theorem carriesCrossed_sumPath {L : MinusContinuation.DiagramPath D} (hL : A.IsPath L)
    {φ : OpenPartialHomeomorph (D.Surface ⊕ AngleTorus) ℂ}
    {L' : EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ)
      (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Θ.source, ∀ v : Fin (D.d + 1) → ℂ,
      mfderiv 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) Θ y (sumPath L s y v) =
        L' s (Θ y) (mfderiv 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) Θ y v)) :
    CarriesCrossed (sumOld D.Surface) (Sum.inr '' crossNbhd 1) φ Θ L L' :=
  ⟨fun s _ x => Scaling.scaleToI 1 (Scaling.modelMap (L s x)), sumPath L,
    isSplit_sumPath (image_subset_range _ _),
    fun _ hs _ _ x => scaleToI_one_of_isPath hL hs x, h⟩

/-- The tuples of a torus are outer tuples. -/
theorem mem_outerTuples_of_mem_torus (hM : IsNeckModel S B K χ O t c hc hdis β A' J' Θ)
    {γ : Fin D.d → Circle → D.Surface}
    (hγ : ∀ i s, γ i s ∉ (S.coord.coord 0).source) {x : SymmetricProductSpace D.Surface D.d}
    (hx : x ∈ torus (range ∘ γ)) : x ∈ outerTuples (d := D.d) S.coord (t ^ 5) := by
  intro a ha hd
  obtain ⟨-, -, h4⟩ := neck_radii hM
  obtain ⟨w, hw, rfl⟩ := hd
  have hs := (S.coord.coord 0).map_target (hM.shrunk.target₀ ▸ closedBall_subset_ball h4 hw)
  refine Stab.notMem_points_of_mem_torus (fun i hi => ?_) hx ha
  obtain ⟨r, hr⟩ := hi
  exact hγ i r (hr ▸ hs)

/-- The frame of the model at a glued tuple is the carried frame of the disjoint union. -/
theorem pushDeriv_glueDeriv_eq (hM : IsNeckModel S B K χ O t c hc hdis β A' J' Θ)
    (hG : IsGluedNeckMap S t c Θ) {ξ : D.Surface ⊕ AngleTorus → ℂ} {ξ' : ModelSurface c → ℂ}
    (hξ : ∀ a : ℂ, (∀ b : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (sumToModel D c)
        (Sum.inr (AngleTorus.mk 1 1)) b = (a * b : ℂ)) →
      a * ξ (Sum.inr (AngleTorus.mk 1 1)) = ξ' (newMap c (AngleTorus.mk 1 1)))
    {x : SymmetricProductSpace D.Surface D.d}
    (hx : x ∈ outerTuples (d := D.d) S.coord (t ^ 5)) (M : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ))
    (v : Fin (D.d + 1) → ℂ) :
    FarFloer.Signs.glueDeriv (oldPiece c) (x, newMap c (AngleTorus.mk 1 1))
        (blockMap (lastSplitting D.d) M (scalarBlock (ξ' (newMap c (AngleTorus.mk 1 1)))) v) =
      pushDeriv Θ (gluePoint (sumOld D.Surface) (x, Sum.inr (AngleTorus.mk 1 1)))
        (FarFloer.Signs.glueDeriv (sumOld D.Surface) (x, Sum.inr (AngleTorus.mk 1 1))
          (blockMap (lastSplitting D.d) M (scalarBlock (ξ (Sum.inr (AngleTorus.mk 1 1)))) v)) := by
  obtain ⟨a, ha, hglue⟩ := exists_pushDeriv_glue hM hG hx
    (e := AngleTorus.mk 1 1) ((torusCircles_subset_crossNbhd one_pos).1 ⟨1, rfl⟩)
  rw [glueDeriv_apply, glueDeriv_apply]
  refine Eq.trans ?_ (hglue _ _).symm
  simp only [fst_blockMap, snd_blockMap, scalarBlock_apply, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, hξ a ha]
  rfl

/-- **Framings by coordinate fields.**  The tori of a diagram have framings by coordinate frames. -/
theorem exists_coordinateFramedTori (D : PointedDiagram) :
    ∃ F : FramedTori (d := D.d) (torus (range ∘ D.lower)) (torus (range ∘ D.upper)),
      F.ExtendsLocally ∧ IsCoordinateFrame (torus (range ∘ D.lower)) F.frameα ∧
        IsCoordinateFrame (torus (range ∘ D.upper)) F.frameβ := by
  obtain ⟨f, hf, P, hP⟩ := FloerTheory.RectangleSigns.exists_coordinateFrames
    (C := ![D.lower, D.upper])
    (fun i => by fin_cases i; exacts [D.isCurveFamily_lower, D.isCurveFamily_upper])
    (fun i j h => by
      fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | exact D.crosses)
    (fun i => by fin_cases i; exacts [D.contMDiff_lower, D.contMDiff_upper])
    fun i j l h h' => by omega
  obtain ⟨hF, hα, hβ⟩ := hP 0 1 (by decide)
  exact ⟨_, hF, hα ▸ hf 0, hβ ▸ hf 1⟩

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **The signs on a long neck.**  Some coordinate systems of orientations, for all tamed paths,
give each regular disc of the diagram that is in the domain of the map and its image one sign. -/
theorem exists_systems_hasDiskSign_neck (hM : IsNeckModel S B K χ O t c hc hdis β A' J' Θ)
    (hG : IsGluedNeckMap S t c Θ) :
    ∃ (o : TamedOrientations D) (o' : TamedOrientations (modelDiagram D c hc hdis)),
      IsCoordinateSystem o ∧ IsCoordinateSystem o' ∧
      ∀ (x y : D.Generator)
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
        (ψ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
          (torus (range ∘ (modelDiagram D c hc hdis).upper))
          (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1)
        (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) (ε : ℤ),
        u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          x.1 y.1 φ →
        TR.IsRegularDisc 3 J (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u →
        (∀ z, sumTuple (u z) (AngleTorus.mk 1 1) ∈ Θ.source) →
        sumTuple x.1 (AngleTorus.mk 1 1) ∈ Θ.source →
        sumTuple y.1 (AngleTorus.mk 1 1) ∈ Θ.source →
        neckImage Θ u ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) J'
          (torus (range ∘ (modelDiagram D c hc hdis).lower))
          (torus (range ∘ (modelDiagram D c hc hdis).upper))
          (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1 ψ →
        o.HasDiskSign J φ {f | IsTranslate u f} ε →
          o'.HasDiskSign (x := modelGenerator hc hdis x) (y := modelGenerator hc hdis y) J' ψ
            {g | IsTranslate (neckImage Θ u) g} ε := by
  obtain ⟨ξ, η, ξ', η', φc, hflat', hflat, hφ, hφd, hdir, r, r', hr, hr', hξ, hη⟩ :=
    exists_neckCrossings hc hdis
  obtain ⟨⟨hls, hli, hlv⟩, hus, hui, huv⟩ := modelCircles_spec hc hdis
  obtain ⟨sgn, hsys, hins⟩ := exists_isSignSystem_insertion (D.d + 1)
  obtain ⟨F, hF, hα, hβ⟩ := exists_coordinateFramedTori D
  obtain ⟨F', hF', hFα, hFβ, hangle⟩ := hflat'.exists_framedTori hF
  obtain ⟨P, hP, hPc, hP1, hP0, hPcar⟩ := exists_neckHomotopy hM hG
  let 𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ)
      (SymmetricProductSpace (ModelSurface c) (D.d + 1))) :=
    {L | Orientation.IsTamedPath
      (show Set (SymmetricProductSpace (ModelSurface c) (D.d + 1)) from
        torus (range ∘ (modelDiagram D c hc hdis).lower))
      (show Set (SymmetricProductSpace (ModelSurface c) (D.d + 1)) from
        torus (range ∘ (modelDiagram D c hc hdis).upper)) L}
  let o : TamedOrientations D := orientationOfSigns (isSignSystem_restrictSigns D.d_pos hsys)
    (isNormalised_restrictSigns D.d_pos hins) hF fun _ h => h
  let o' : TamedOrientations (modelDiagram D c hc hdis) :=
    orientationOfSigns hsys hins (P := 𝒥') hF' fun _ h => h
  have hα' := isCoordinateFrame_glued hflat'.contMDiffOn hflat'.contMDiffOn_symm hflat'.disjoint
    hls hli hlv hflat'.lower_new hflat'.lower_source hα hr hξ hFα
  have hβ' := isCoordinateFrame_glued hflat'.contMDiffOn hflat'.contMDiffOn_symm hflat'.disjoint
    hus hui huv hflat'.upper_new hflat'.upper_source hβ hr' hη hFβ
  rw [← hflat'.torus_lower] at hα'
  rw [← hflat'.torus_upper] at hβ'
  refine ⟨o, o', isCoordinateSystem_orientationOfSigns _ _ hF hα hβ,
    isCoordinateSystem_orientationOfSigns hsys hins hF' hα' hβ',
    fun x y φ ψ u ε hu hreg hs hxs hys hw h => ?_⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hJ := S.good.1
  obtain ⟨hsm, hends⟩ := TR.hasSmoothDiscs A x y ⟨J, hJ⟩ u
    ((TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J, hJ⟩)).1 hu).1
  have hlo : ∀ i s, D.lower i s ∉ (S.coord.coord 0).source := fun i s hq =>
    Set.disjoint_left.1 S.disjoint hq (Or.inl (Or.inl (mem_iUnion.2 ⟨i, s, rfl⟩)))
  have hup : ∀ i s, D.upper i s ∉ (S.coord.coord 0).source := fun i s hq =>
    Set.disjoint_left.1 S.disjoint hq (Or.inl (Or.inr (mem_iUnion.2 ⟨i, s, rfl⟩)))
  have hy₀ := (torusCircles_subset_crossNbhd (η := 1) one_pos).1 ⟨1, rfl⟩
  have hout : ∀ {z}, z ∈ torus (range ∘ D.lower) ∪ torus (range ∘ D.upper) →
      z ∈ outerTuples (d := D.d) S.coord (t ^ 5) := fun hz =>
    hz.elim (mem_outerTuples_of_mem_torus hM hlo) (mem_outerTuples_of_mem_torus hM hup)
  have hval : ∀ {z}, z ∈ outerTuples (d := D.d) S.coord (t ^ 5) →
      Θ (gluePoint (sumOld D.Surface) (z, Sum.inr (AngleTorus.mk 1 1))) =
        gluePoint (oldPiece c) (z, newMap c (AngleTorus.mk 1 1)) := fun hz =>
    (hG.eq_glue _ hz _ hy₀).2
  have hθ : ∀ τ, Real.smoothTransition τ ∈ Icc (0 : ℝ) 1 := fun τ =>
    ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩
  exact hasDiskSign_crossed (d := D.d) (Y := SymmetricProductSpace (ModelSurface c) (D.d + 1))
    (J' := (show EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ)
      (SymmetricProductSpace (ModelSurface c) (D.d + 1)) from J'))
    (P := P) (θ := Real.smoothTransition) (T := 0) (T' := 0) (F := F) (F' := F')
    D.d_pos hp ENNReal.ofNat_ne_top hsys hflat hφ hφd hM.contMDiffOn hM.contMDiffOn_symm
    hM.lower_iff hM.upper_iff hF hF'
    (fun z hz _ v => by
      rw [hval (hout (Or.inl hz)), hFα z hz (newMap c (AngleTorus.mk 1 1)) ⟨1, rfl⟩ v]
      exact pushDeriv_glueDeriv_eq hM hG (fun a ha => (hdir a ha).1) (hout (Or.inl hz)) _ v)
    (fun z hz _ v => by
      rw [hval (hout (Or.inr hz)), hFβ z hz (newMap c (AngleTorus.mk 1 1)) ⟨1, rfl⟩ v]
      exact pushDeriv_glueDeriv_eq hM hG (fun a ha => (hdir a ha).2) (hout (Or.inr hz)) _ v)
    (fun z hz _ => by rw [hval (hout (Or.inl hz.1))]; exact hangle z hz)
    (isStraightJoining_const A.toNearlySymmetricData hJ 0)
    (isStraightJoining_const A'.toNearlySymmetricData hM.isPath 0)
    (isTamedPath_of_isPath hM.isPath) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun τ hτ => isTamedPath_of_isPath (hP τ hτ)) hPc.continuousOn hP1 hP0
    Real.smoothTransition.contDiff hθ Real.smoothTransition.zero Real.smoothTransition.one
    (carriesCrossed_sumPath hJ hM.intertwines)
    (fun τ hτ => carriesCrossed_sumPath (A.toNearlySymmetricData.isPath_scaledPath hJ (hθ τ))
      (hPcar τ hτ))
    hu hsm hends hreg (fun z => ⟨fun _ _ => mem_sumOld_source _, hs z⟩) hxs hys
    (hM.map_generator x).symm (hM.map_generator y).symm hw (fun z => neckImage_apply hs z)
    h (IsTranslate.refl u) ⟨_, hw, rfl⟩ (IsTranslate.refl _)

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- **The domain of the image** is the old one on the old piece. -/
theorem domain_neckImage_eq (hM : IsNeckModel S B K χ O t c hc hdis β A' J' Θ)
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : ∀ z, sumTuple (v z) (AngleTorus.mk 1 1) ∈ Θ.source) {x y : D.Generator}
    (hW : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 v)
    {f : D.Surface → ℤ}
    (hf : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper)
      (Quot.mk _ ⟨v, hW⟩ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1) f) {g : ModelSurface c → ℤ}
    (hg : FloerAnalysis.IsDomain (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper)
      (Quot.mk _ ⟨neckImage Θ v, hM.isWhitneyDisk_neckImage hv hW⟩ :
        WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
          (torus (range ∘ (modelDiagram D c hc hdis).upper))
          (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1) g)
    {q : D.Surface} (hq : q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hqo : q ∈ (oldMap c).source) : g (oldMap c q) = f q := by
  by_cases hqK : q ∈ (S.coord.coord 0).symm '' closedBall 0 2
  swap
  · exact hM.domain_neckImage_oldMap hv hW hf hg hqK hq
  obtain ⟨φ, f₀, n₀, hf₀, hold, -⟩ := exists_class_of_model hg
  have hw : D.w S.index ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := D.w_notMem S.index
  have hqR : q ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper))
      (D.w S.index) := by
    obtain ⟨ζ, hζ, rfl⟩ := hqK
    exact S.source_subset ((S.coord.coord 0).map_target
      (S.target.symm ▸ closedBall_subset_ball (by norm_num) hζ))
  have hcl := fun i => (D.isClosed_circles i).1
  have hcu := fun i => (D.isClosed_circles i).2
  obtain ⟨-, -, hwsrc⟩ := notMem_coord_source D c hdis
  rw [hold q hqo hq, hf₀.eq_of_mem_connectedComponentIn hcl hcu hw hqR,
    hf.eq_of_mem_connectedComponentIn hcl hcu hw hqR,
    ← hold _ (oldMap_mem_offCurves_model (hc := hc) (hdis := hdis) (hwsrc S.index) hw).1 hw]
  exact hM.domain_neckImage_oldMap hv hW hf hg
    (notMem_disc S.target (by norm_num) fun h =>
      Set.disjoint_left.1 S.disjoint h (Or.inr ⟨S.index, rfl⟩)) hw

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
open FlavourLevels in
/-- **A model with corresponding discs, signs and domains up to a multiplicity.**  At a regular
path of an admissible diagram with one basepoint some model at a point of its region has a path
regular up to `N` and some systems of orientations for which the discs of index one of each
multiplicity up to `N` correspond, with equal signs and with domains equal on the old piece. -/
theorem exists_model_levelOrbits_diskSign {D : PointedDiagram} (hk : D.k = 1)
    (hD : D.IsAdmissible) {A : AnalyticData D} {J : PlusPath D} (hJ : IsPlusRegular A J)
    (m : Fin D.k) (N : ℕ) :
    ∃ (c : BoundaryCoordinates D.Surface 1) (hc : (c.coord 0).target = ball 0 4)
      (hdis : Disjoint (c.coord 0).source
        (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
      (A' : AnalyticData (modelDiagram D c hc hdis)) (J' : PlusPath (modelDiagram D c hc hdis)),
      c.point 0 ∈
        connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m) ∧
      IsPlusRegularUpTo A' J' N ∧
      ∃ (o : TamedOrientations D) (o' : TamedOrientations (modelDiagram D c hc hdis)),
        IsCoordinateSystem o ∧ IsCoordinateSystem o' ∧
        ∀ (x y : D.Generator) (n : ℤ), n ≤ (N : ℤ) →
          ∃ e : levelOrbits D m J x y n ≃ levelOrbits (modelDiagram D c hc hdis) m J'
              (modelGenerator hc hdis x) (modelGenerator hc hdis y) n,
            ∀ (O : levelOrbits D m J x y n)
              (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
              (ψ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
                (torus (range ∘ (modelDiagram D c hc hdis).upper))
                (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1),
              IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
              O.1 ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
                (torus (range ∘ D.upper)) x.1 y.1 φ →
              (e O).1 ∈ unparametrizedModuli 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) J'
                (torus (range ∘ (modelDiagram D c hc hdis).lower))
                (torus (range ∘ (modelDiagram D c hc hdis).upper))
                (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1 ψ →
              o'.diskSign (x := modelGenerator hc hdis x) (y := modelGenerator hc hdis y) J' ψ
                  (e O).1 = o.diskSign (x := x) (y := y) J φ O.1 ∧
                ∀ (f : D.Surface → ℤ) (g : ModelSurface c → ℤ),
                  FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
                  FloerAnalysis.IsDomain (range ∘ (modelDiagram D c hc hdis).lower)
                    (range ∘ (modelDiagram D c hc hdis).upper) ψ g →
                  ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), p ∈ (oldMap c).source →
                    g (oldMap c p) = f p := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  obtain ⟨S, rfl, hlevel, hR⟩ := exists_plusStabSetup hk hD hJ m N
  obtain ⟨B, K, χ, O, hχ, hO, hξ, hev⟩ := exists_gluedNeckModels S
  obtain ⟨t, ⟨c, hc, hdis, β, A', J', Θ, hM, hG⟩, hconf, hfit⟩ :=
    (hev.and ((S.hasConfinedDiscs_of_level hk hD (S.hasNeckBounds hD) N hlevel.le
      B K χ O hχ hO hξ).and (S.eventually_fit_discs hR hO hξ))).exists
  have hconf := hconf c hc hdis β A' J' Θ hM
  obtain ⟨o, o', ho, ho', hsign⟩ := exists_systems_hasDiskSign_neck hM hG
  refine ⟨c, hc, hdis, A', J', ?_, ⟨hM.isPath, fun x y ψ ν hν hν1 hle u hu hne =>
      hM.isRegularDisc_of_model hfit hconf hR x y ψ ν hν hν1
        (fun n hn => hlevel ▸ WithTop.coe_le_coe.2 (hle S.index n hn)) u hu hne⟩,
    o, o', ho, ho', fun x y n hn => ?_⟩
  · rw [hM.point_eq]
    have := S.source_subset (S.coord.point_mem 0)
    rwa [offCurves_eq] at this
  have hnL : (n : WithTop ℤ) ≤ S.level := hlevel ▸ WithTop.coe_le_coe.2 hn
  have h1 := levelOrbits_eq S.index J x y hnL
  have h2 := levelOrbits_eq (D := modelDiagram D c hc hdis) S.index J' (modelGenerator hc hdis x)
    (modelGenerator hc hdis y) hnL
  refine ⟨(Equiv.setCongr h1).trans (((hM.bijOn_orbits hfit hconf x y
    (fun M => M S.index n ∧ ∀ k : ℤ, M S.index k → (k : WithTop ℤ) ≤ S.level)
    fun _ h => h.2).equiv).trans (Equiv.setCongr h2).symm), fun Q φ ψ hμ hφO hψO => ?_⟩
  obtain ⟨O₁, hO₁⟩ := Q
  replace hφO : O₁ ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
    (torus (range ∘ D.upper)) x.1 y.1 φ := hφO
  change neckImage Θ '' O₁ ∈ _ at hψO
  show o'.diskSign (x := modelGenerator hc hdis x) (y := modelGenerator hc hdis y) J' ψ
    (neckImage Θ '' O₁) = _ ∧ _
  obtain ⟨φ₀, -, hmult, hφ₀⟩ := hO₁
  obtain rfl := Stab.eq_of_mem_unparametrizedModuli hφO hφ₀
  have hlev : ∀ k : ℤ, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w S.index) φ k →
      (k : WithTop ℤ) ≤ S.level := fun k hk' =>
    (Degeneration.existsUnique_mult φ (D.w_notMem S.index)).unique hk' hmult ▸ hnL
  obtain ⟨u, hu, rfl⟩ := id hφO
  obtain ⟨hus, ψ₀, -, -, hw⟩ := hM.exists_class_neckImage hfit hμ le_rfl hlev hu
  obtain rfl : ψ = ψ₀ := Stab.eq_of_mem_unparametrizedModuli hψO
    ⟨_, hw, image_neckImage_orbit hus⟩
  refine ⟨(congrArg (o'.diskSign (x := modelGenerator hc hdis x) (y := modelGenerator hc hdis y)
    J' ψ) (image_neckImage_orbit hus)).trans ?_, fun f g hf hg p hp hpo => ?_⟩
  · have hreg : ∀ v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ,
        TR.IsRegularDisc 3 J (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 v :=
      fun v hv => hR.regular x y φ 1 hμ le_rfl hlev v hv (by
        exact GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower
          D.isCurveFamily_upper D.crosses x.2 hμ one_ne_zero hv.2.choose hv.2.choose_spec.1)
    have hunit := diskSign_eq_one_or_of_isRegularDisc A hp ENNReal.ofNat_ne_top
      (fun _ hK => isTamedPath_of_isPath hK) o hJ.1 hμ hreg hφO
    have hsg : ∀ ε : ℤ, o.diskSign (x := x) (y := y) J φ {f | IsTranslate u f} = ε →
        (ε = 1 ∨ ε = -1) → o.HasDiskSign (x := x) (y := y) J φ {f | IsTranslate u f} ε := by
      rintro ε hd (rfl | rfl) <;> unfold CoherentOrientation.diskSign at hd <;>
        split_ifs at hd <;> first | assumption | norm_num at hd
    exact Orientation.diskSign_eq o' (hsign x y φ ψ u _ hu (hreg u hu) hus
      (IsNeckModel.sumTuple_mem_source S hM (hfit.1 x))
      (IsNeckModel.sumTuple_mem_source S hM (hfit.1 y)) hw (hsg _ rfl hunit))
  · obtain ⟨-, hW, rfl, -⟩ := hu
    obtain ⟨-, hW', rfl, -⟩ := hw
    exact domain_neckImage_eq hM hus hW hf hg hp hpo

end HeegaardFloer.NeckSigns

end
