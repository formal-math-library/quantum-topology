/-
Lemmas only: the model stabilisation keeps the groups of the levels.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Diffeomorphism
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.ModelDiskSigns
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SamePaths
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SystemChange
import Canon.Lemmas.FloerApplications.Signs.Proofs.DiskSignUnit
import Canon.Lemmas.FloerApplications.Signs.SquareZero
import Canon.Lemmas.FloerAnalysis.Grid.GridComparison
import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign
import Canon.Lemmas.FloerAnalysis.Stab.ContainingData
import Canon.Lemmas.FloerAnalysis.Stab.ModelEquivalence
import Canon.Lemmas.FloerAnalysis.Stab.ModelGradings
import Canon.Lemmas.FloerAnalysis.Stab.ModelRegular

/-!
# The model stabilisation and the groups of the levels

Let the point of the connected sum lie in the region of a basepoint and let the further points
avoid the coordinate disc.  For the split path of a regular path the discs of the model in classes
of index one that meet neither kind of points are the discs of the diagram with the crossing of
the new circles added, with the same sign for suitable systems of orientations, so the signed
counts agree and with them the groups of every level (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, Theorem 10.1).  A split path is regular but
need not be generic; the groups are independent of the regular path.

## Main results

* `FarFloer.Signs.signedCount_modelGenerator`: equal signed counts.
* `FarFloer.Signs.exists_signedCount_modelGenerator`: data, systems and paths with equal counts.
* `FarFloer.Signs.hasSameLineGroups_model`: the groups of the levels.
-/

open Set Metric Topology Function HeegaardFloer SymmetricProductSpace FloerAnalysis FloerAnalysis.BP
open FloerAnalysis.Stab PointedDiagram
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FarFloer.Signs

/-- **A bijection over one pair of paths.**  Where data, paths and systems do not matter, a
bijection of the generators that gives isomorphic groups of the levels over one pair of systems
gives both directions. -/
theorem hasSameLineGroups_of_levelEquiv {P Q : MarkedDiagram} (hP : IsRigid P.1 P.2)
    (hQ : IsRigid Q.1 Q.2) (hPP : HasSameLineGroups P P) (hQQ : HasSameLineGroups Q Q)
    (e : P.1.Generator ≃ Q.1.Generator)
    (hlev : ∀ L : P.1.Generator → ℤ, Q.1.IsLevel Q.2 (L ∘ e.symm) ↔ P.1.IsLevel P.2 L)
    {A : AnalyticData P.1} {A' : AnalyticData Q.1}
    (o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ P.1.lower))
      (torus (range ∘ P.1.upper)))
    (o' : CoherentOrientation {K | A'.IsPath K} (torus (range ∘ Q.1.lower))
      (torus (range ∘ Q.1.upper)))
    (h : ∀ Good Good', A.HoldsForGenericPath Good → A'.HoldsForGenericPath Good' →
      ∃ J J', Good J ∧ Good' J' ∧ ∀ L, P.1.IsLevel P.2 L → ∀ b,
        Nonempty (lineGroup P.1 P.2 o J L b ≃+ lineGroup Q.1 Q.2 o' J' (L ∘ e.symm) b)) :
    HasSameLineGroups P Q ∧ HasSameLineGroups Q P := by
  refine ⟨hasSameLineGroups_of_generic_pair hPP hQQ A A' fun Good Good' hG hG' => ?_,
    hasSameLineGroups_of_generic_pair hQQ hPP A' A fun Good' Good hG' hG => ?_⟩
  · obtain ⟨J, J', hJ, hJ', hiso⟩ := h Good Good' hG hG'
    refine ⟨J, J', hJ, hJ', fun o₁ L' hL' => ?_⟩
    have he : (L' ∘ e) ∘ e.symm = L' := funext fun x => congrArg L' (e.apply_symm_apply x)
    have hL : P.1.IsLevel P.2 (L' ∘ e) := (hlev _).1 (he.symm ▸ hL')
    refine ⟨o, L' ∘ e, 0, hL, fun b => ?_⟩
    have h₁ := hiso _ hL b
    rw [he] at h₁
    rw [add_zero]
    exact ⟨h₁.some.trans (nonempty_lineGroup_addEquiv_system hQ o' o₁ J' hL' b).some⟩
  · obtain ⟨J, J', hJ, hJ', hiso⟩ := h Good Good' hG hG'
    refine ⟨J', J, hJ', hJ, fun o₁ L hL => ⟨o', L ∘ e.symm, 0, (hlev L).2 hL, fun b => ?_⟩⟩
    rw [add_zero]
    exact ⟨(hiso L hL b).some.symm.trans (nonempty_lineGroup_addEquiv_system hP o o₁ J hL b).some⟩

/-- A class meets neither kind of points exactly when it avoids all points of a tuple that lists
both kinds. -/
theorem isBlockedClass_iff_isCounted {D : PointedDiagram} {z : Finset D.Surface} {n : ℕ}
    {q : Fin n → D.Surface} (hq : range q = range D.w ∪ ↑z) {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y} :
    IsBlockedClass D z x y φ ↔ Stab.IsCounted (range ∘ D.lower) (range ∘ D.upper) q φ := by
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses φ
  constructor
  · rintro ⟨h1, hw, hz⟩
    refine ⟨h1 μ hμ ▸ hμ, h1, fun i n => ?_⟩
    rcases (hq.le (mem_range_self i) : q i ∈ range D.w ∪ ↑z) with ⟨j, hj⟩ | hp
    · exact hj ▸ hw j n
    · exact hz _ hp n
  · rintro ⟨-, h1, hn⟩
    refine ⟨h1, fun i m => ?_, fun p hp m => ?_⟩
    · obtain ⟨j, hj⟩ := hq.ge (Or.inl (mem_range_self i))
      exact hj ▸ hn j m
    · obtain ⟨j, hj⟩ := hq.ge (Or.inr hp)
      exact hj ▸ hn j m

section Counts

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {A : AnalyticData D}
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {χ : ModelSurface c → ℝ}

/-- A split path is the complex structure near the tuples with the image of a point of the old
piece near whose tuples the path is. -/
theorem isStandardNear_splitPath
    (hAV : ∀ x : SymmetricProductSpace D.Surface D.d, (∃ a ∈ points x, a ∉ oldCore c) →
      x ∈ A.nearDiagonal)
    (hJ : A.IsPath J) (hχ0 : ∀ e ∉ torusCore c, χ e = 0) (hc : (c.coord 0).target = ball 0 4)
    {p : D.Surface} (hp : p ∈ (oldPiece c).source)
    (hpV : ∀ x : SymmetricProductSpace D.Surface D.d, p ∈ points x → x ∈ A.nearDiagonal) :
    IsStandardNear
      (splitPath (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) χ J)
      (oldPiece c p) := by
  obtain ⟨J₀, ⟨-, -, hVo, -, -, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨hfh, hfh'⟩ := contMDiffOn_oldPiece c
  have hK₀f := oldCore_subset_source c
  have hK₁W := torusCore_subset_band c hc
  refine ⟨_, isOpen_splitNearDiagonal (oldPiece c) (isOpen_torusBand c)
    (disjoint_oldPiece_torusBand c) (isCompact_oldCore c hc) hK₀f (isCompact_torusCore c hc) hK₁W
    hVo, fun y hy => ?_, fun s hs y hy v => splitPath_apply_of_mem (oldPiece c) (isOpen_torusBand c)
      (disjoint_oldPiece_torusBand c) hfh hfh' hAV hJ hχ0 (s := s) hs (y := y) hy v⟩
  by_cases hcore : y ∈ splitChart (d := D.d) (oldPiece c) (isOpen_torusBand c)
      (disjoint_oldPiece_torusBand c) '' ({x | ∀ a ∈ points x, a ∈ oldCore c} ×ˢ torusCore c)
  · obtain ⟨⟨x, e⟩, ⟨hx, he⟩, rfl⟩ := hcore
    have hq : ((x, e) : SymmetricProductSpace D.Surface D.d × ModelSurface c) ∈
        piece D.d (oldPiece c) (torusBand c) := ⟨fun a h => hK₀f (hx a h), hK₁W he⟩
    rw [coe_splitChart, mem_points_gluePoint_iff (disjoint_oldPiece_torusBand c) hq hp] at hy
    exact Or.inr ⟨(x, e), ⟨⟨hpV x hy, mem_univ _⟩, (mem_splitChart_source _ _ _).2 hq⟩, rfl⟩
  · exact Or.inl hcore

variable {z : Finset D.Surface} {z₁ : Finset (ModelSurface c)}

/-- With the further points counted among the basepoints the diagram and its model are a split
pair. -/
theorem isSplitPair_marked
    (hreg : ∃ m, c.point 0 ∈
      connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m))
    (hAV : ∀ x : SymmetricProductSpace D.Surface D.d, (∃ a ∈ points x, a ∉ oldCore c) →
      x ∈ A.nearDiagonal)
    (hAz : ∀ p ∈ z, ∀ x : SymmetricProductSpace D.Surface D.d, p ∈ points x → x ∈ A.nearDiagonal)
    (hR : IsRigid D z) (hz : Disjoint (c.coord 0).source (z : Set D.Surface))
    (hJ : A.IsPath J) (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ) (hχI : ∀ e, χ e ∈ Icc (0 : ℝ) 1)
    (hχ0 : ∀ e ∉ torusCore c, χ e = 0)
    (hχ1 : ∀ᶠ e in 𝓝ˢ (newMap c '' (range torusLower ∪ range torusUpper)), χ e = 1)
    {n : ℕ} {q : Fin n → D.Surface} (hq : range q = range D.w ∪ ↑z) :
    IsSplitPair (oldPiece c) (torusBand c) (range (newMap c ∘ torusLower))
      (range (newMap c ∘ torusUpper)) (newMap c (AngleTorus.mk 1 1)) (range ∘ D.lower)
      (range ∘ D.upper) q J (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) (oldMap c ∘ q)
      (splitPath (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) χ J) := by
  have h := isSplitPair_modelData (hc := hc) (hdis := hdis) hreg hAV hJ hχ hχI hχ0 hχ1
  obtain ⟨-, -, hw⟩ := notMem_coord_source D c hdis
  have hqm : ∀ i, q i ∈ range D.w ∪ ↑z := fun i => hq.le (mem_range_self i)
  have hqc : ∀ i, q i ∉ (c.coord 0).source := fun i => by
    rcases hqm i with ⟨j, hj⟩ | hp
    exacts [hj ▸ hw j, Set.disjoint_right.1 hz hp]
  have hqo : ∀ i, q i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun i => by
    rcases hqm i with ⟨j, hj⟩ | hp
    exacts [hj ▸ D.w_notMem j, hR.vanishes.mem_offCurves hp]
  have hqo' := fun i => (oldMap_mem_offCurves_model (hc := hc) (hdis := hdis) (hqc i) (hqo i)).2
  have hqV : ∀ i (x : SymmetricProductSpace D.Surface D.d), q i ∈ points x →
      x ∈ A.nearDiagonal := fun i x hx => by
    obtain ⟨J₀, ⟨-, -, -, -, hVB, -, -⟩, -⟩ := A.exists_isNearlySymmetric
    rcases hqm i with ⟨j, hj⟩ | hp
    · obtain ⟨r, rfl⟩ := mk_surjective x
      obtain ⟨k, hk⟩ := mem_points_mk.1 hx
      exact hVB ⟨r, ⟨k, by rw [hk, ← hj]; exact A.w_mem j⟩, rfl⟩
    · exact hAz _ hp x hx
  obtain ⟨J₀, ⟨-, -, hVo, -, -, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  exact
    { h with
      w_off := fun i j => ⟨(notMem_of_mem_offCurves (hqo i)).1 j,
        (notMem_of_mem_offCurves (hqo i)).2 j⟩
      w_off' := fun i j => ⟨(notMem_of_mem_offCurves (hqo' i)).1 j,
        (notMem_of_mem_offCurves (hqo' i)).2 j⟩
      w_source := fun i => mem_oldPiece_source c hc (hqc i)
      w_eq := fun _ => rfl
      standard_w := fun i => ⟨_, hVo, hqV i, fun s hs x hx v => hJ.2.1 s hs x hx v⟩
      standard_w' := fun i =>
        isStandardNear_splitPath hAV hJ hχ0 hc (mem_oldPiece_source c hc (hqc i)) (hqV i)
      neck := fun p hp => by
        obtain ⟨⟨m, hm⟩, hst⟩ := h.neck p hp
        obtain ⟨j, hj⟩ := hq.ge (Or.inl (mem_range_self m))
        exact ⟨⟨j, hj ▸ hm⟩, hst⟩
      neck' := fun p hp => by
        obtain ⟨⟨m, hm⟩, hst⟩ := h.neck' p hp
        obtain ⟨j, hj⟩ := hq.ge (Or.inl (mem_range_self m))
        refine ⟨⟨j, ?_⟩, hst⟩
        rw [Function.comp_apply, hj]
        exact hm }

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ} {q : Fin n → D.Surface}
  {A' : AnalyticData (modelDiagram D c hc hdis)}
  {o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ D.lower)) (torus (range ∘ D.upper))}
  {o' : CoherentOrientation {K | A'.IsPath K} (torus (range ∘ (modelDiagram D c hc hdis).lower))
    (torus (range ∘ (modelDiagram D c hc hdis).upper))}
  {J' : EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ) (SymmetricProductSpace (ModelSurface c) (D.d + 1))}

/-- **The signed counts of the model are those of the diagram**, when the split discs keep the
signs. -/
theorem signedCount_modelGenerator (hp : 2 < p) (hp' : p ≠ ⊤) (hR : IsRigid D z)
    (hq : range q = range D.w ∪ ↑z) (hq' : (z₁ : Set (ModelSurface c)) = oldMap c '' z)
    (h : IsSplitPair (oldPiece c) (torusBand c) (range (newMap c ∘ torusLower))
      (range (newMap c ∘ torusUpper)) (newMap c (AngleTorus.mk 1 1)) (range ∘ D.lower)
      (range ∘ D.upper) q J (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) (oldMap c ∘ q) J')
    (hJ : A.IsPath J) (hJr : D.IsHatRegular p J)
    (hsign : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y)
      (φ' : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
        (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
        (modelGenerator hc hdis y).1)
      (O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) (ε : ℤ),
      (∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x : SymmetricProductSpace D.Surface D.d) y φ,
        TR.IsRegularDisc p J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x : SymmetricProductSpace D.Surface D.d) y u) →
      (∀ u ∈ O, ∀ v, ∀ a ∈ points (u v), a ∈ (oldPiece c).source) →
      glueDisk (oldPiece c) (newMap c (AngleTorus.mk 1 1)) '' O ∈
        unparametrizedModuli 𝓘(ℝ, Fin (D.d + 1) → ℂ) J'
          (torus (range ∘ (modelDiagram D c hc hdis).lower))
          (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
          (modelGenerator hc hdis y).1 φ' →
      o.HasDiskSign J φ O ε →
        o'.HasDiskSign (x := modelGenerator hc hdis x) (y := modelGenerator hc hdis y) J' φ'
          (glueDisk (oldPiece c) (newMap c (AngleTorus.mk 1 1)) '' O) ε)
    (x y : D.Generator) :
    o'.signedCount J' (modelGenerator hc hdis x) (modelGenerator hc hdis y)
        (IsBlockedClass (modelDiagram D c hc hdis) z₁ (modelGenerator hc hdis x)
          (modelGenerator hc hdis y)) =
      o.signedCount J x y (IsBlockedClass D z x y) := by
  obtain ⟨hls, hus, -⟩ := mem_oldPiece_source_of_circles (hc := hc) (hdis := hdis)
  have hq₁ : range (oldMap c ∘ q) =
      range (modelDiagram D c hc hdis).w ∪ (z₁ : Set (ModelSurface c)) := by
    rw [range_comp, hq, image_union, ← range_comp, hq']
    rfl
  have hnew : newMap c (AngleTorus.mk 1 1) ∈
      range (newMap c ∘ torusLower) ∩ range (newMap c ∘ torusUpper) :=
    h.inter_eq.ge (mem_singleton _)
  have hbij := h.isSplitAlong.bijOn_image_glueDisk hnew (fun u hu hu' hs μ =>
    hasClassMaslovIndex_glueDisk_iff h.contMDiffOn h.contMDiffOn_symm h.isOpen h.disjoint
      D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      (modelDiagram D c hc hdis).isCurveFamily_lower (modelDiagram D c hc hdis).isCurveFamily_upper
      (modelDiagram D c hc hdis).crosses (finRotate (D.d + 1)) h.lower_new hnew.1
      hnew.2 (range_modelCircles D.lower torusLower) (range_modelCircles D.upper torusUpper)
      hls hus hs hu hu' μ) x.2.1 y.2.1
  let T := Σ φ : {φ // IsBlockedClass D z x y φ},
    ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y φ.1)
  have hex : ∀ t : T, ∃ t' : Σ φ : {φ // IsBlockedClass (modelDiagram D c hc hdis) z₁
      (modelGenerator hc hdis x) (modelGenerator hc hdis y) φ},
      ↥(unparametrizedModuli 𝓘(ℝ, Fin (D.d + 1) → ℂ) J'
        (torus (range ∘ (modelDiagram D c hc hdis).lower))
        (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
        (modelGenerator hc hdis y).1 φ.1),
      t'.2.1 = glueDisk (oldPiece c) (newMap c (AngleTorus.mk 1 1)) '' t.2.1 := fun t => by
    obtain ⟨φ', hφ', hO⟩ :=
      hbij.mapsTo ⟨t.1.1, (isBlockedClass_iff_isCounted hq).1 t.1.2, t.2.2⟩
    exact ⟨⟨⟨φ', (isBlockedClass_iff_isCounted hq₁).2 hφ'⟩, _, hO⟩, rfl⟩
  choose e he using hex
  have hebij : Bijective e := by
    refine ⟨fun t t' ht => ?_, fun t' => ?_⟩
    · obtain ⟨⟨φ, hφ⟩, O, hO⟩ := t
      obtain ⟨⟨φ', hφ'⟩, O', hO'⟩ := t'
      obtain rfl : O = O' := hbij.injOn ⟨φ, (isBlockedClass_iff_isCounted hq).1 hφ, hO⟩
        ⟨φ', (isBlockedClass_iff_isCounted hq).1 hφ', hO'⟩
        (((he ⟨⟨φ, hφ⟩, O, hO⟩).symm.trans (congrArg (fun s => s.2.1) ht)).trans
          (he ⟨⟨φ', hφ'⟩, O', hO'⟩))
      obtain rfl := Stab.eq_of_mem_unparametrizedModuli hO hO'
      rfl
    · obtain ⟨⟨φ', hφ'⟩, O', hO'⟩ := t'
      obtain ⟨O, ⟨φ, hφ, hO⟩, hOO⟩ :=
        hbij.surjOn ⟨φ', (isBlockedClass_iff_isCounted hq₁).1 hφ', hO'⟩
      refine ⟨⟨⟨φ, (isBlockedClass_iff_isCounted hq).2 hφ⟩, O, hO⟩, ?_⟩
      have ht := he ⟨⟨φ, (isBlockedClass_iff_isCounted hq).2 hφ⟩, O, hO⟩
      generalize e ⟨⟨φ, (isBlockedClass_iff_isCounted hq).2 hφ⟩, O, hO⟩ = s at ht ⊢
      obtain ⟨⟨ψ, hψ⟩, P, hP⟩ := s
      obtain rfl : P = O' := ht.trans hOO
      obtain rfl := Stab.eq_of_mem_unparametrizedModuli hP hO'
      rfl
  -- finitely many orbits
  have hone : ∀ {φ}, IsBlockedClass D z x y φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 := fun hφ =>
    ((isBlockedClass_iff_isCounted hq).1 hφ).1
  have hfin : Finite T := by
    have hS := (A.finite_classes_of_isPath hJ hR.isAdmissible x y 1).biUnion fun φ hφ =>
      A.finite_unparametrizedModuli_of_isHatRegular hp hp' hJ hJr hφ.1 hφ.2.1
    set U := ⋃ φ ∈ {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y |
        IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
          (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y φ).Nonempty},
      unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y φ with hU
    have := hS.to_subtype
    have hmem : ∀ t : T, t.2.1 ∈ U := fun t =>
      mem_biUnion (x := t.1.1) ⟨t.1.2.2.1, hone t.1.2, ⟨_, t.2.2⟩⟩ t.2.2
    refine Finite.of_injective (fun t : T => (⟨t.2.1, hmem t⟩ : ↥U)) fun t t' ht => ?_
    obtain ⟨⟨φ, hφ⟩, O, hO⟩ := t
    obtain ⟨⟨φ', hφ'⟩, O', hO'⟩ := t'
    obtain rfl : O = O' := congrArg Subtype.val ht
    obtain rfl := Stab.eq_of_mem_unparametrizedModuli hO hO'
    rfl
  rw [Signs.signedCount_eq_finsum o hfin,
    Signs.signedCount_eq_finsum o' (Finite.of_surjective e hebij.2)]
  refine (finsum_eq_of_bijective e hebij fun t => ?_).symm
  obtain ⟨⟨φ, hφ⟩, O, hO⟩ := t
  have hs : ∀ u ∈ O, ∀ v, ∀ a ∈ points (u v), a ∈ (oldPiece c).source := fun u hu => by
    obtain ⟨u₀, hu₀, rfl⟩ := id hO
    exact forall_mem_of_isTranslate
      (h.isSplitAlong.forall_mem_source ((isBlockedClass_iff_isCounted hq).1 hφ) hu₀) hu
  have hval := he ⟨⟨φ, hφ⟩, O, hO⟩
  set s := e ⟨⟨φ, hφ⟩, O, hO⟩
  have hreg : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y φ,
      TR.IsRegularDisc p J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y u := fun u hu => hJr x y φ hφ.2.1 u hu (by
    obtain ⟨v, v', hv⟩ := GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses x.2 (hone hφ) one_ne_zero hu.2.choose hu.2.choose_spec.1
    by_contra! hx
    exact hv (by rw [hx v, hx v']))
  have hunit := diskSign_eq_one_or_of_isRegularDisc A hp hp' (fun _ hK => hK) o hJ (hone hφ) hreg
    hO
  have hsg : ∀ ε : ℤ, o.diskSign J φ O = ε → (ε = 1 ∨ ε = -1) → o.HasDiskSign J φ O ε := by
    rintro ε hd (rfl | rfl) <;> unfold CoherentOrientation.diskSign at hd <;>
      split_ifs at hd with h1 h2 <;> first | assumption | norm_num at hd
  exact ((congrArg (o'.diskSign J' s.1.1) hval).trans (Orientation.diskSign_eq o'
    (hsign x y φ s.1.1 O _ hreg hs (hval ▸ s.2.2) (hsg _ rfl hunit)))).symm

end Counts

/-- **The model at split paths.**  For some data and systems of a rigid diagram and of its model,
every generic set of paths of the diagram contains one that has, with a regular path of the model,
the same signed counts of the rigid discs that meet neither kind of points. -/
theorem exists_signedCount_modelGenerator {D : PointedDiagram} {z : Finset D.Surface}
    (hR : IsRigid D z) (c : BoundaryCoordinates D.Surface 1) (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
    (hz : Disjoint (c.coord 0).source (z : Set D.Surface))
    (hreg : ∃ m, c.point 0 ∈
      connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m))
    {z₁ : Finset (ModelSurface c)} (hz₁ : (z₁ : Set (ModelSurface c)) = oldMap c '' z)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) :
    ∃ (A : AnalyticData D) (A' : AnalyticData (modelDiagram D c hc hdis))
      (o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
      (o' : CoherentOrientation {K | A'.IsPath K} (torus (range ∘ (modelDiagram D c hc hdis).lower))
        (torus (range ∘ (modelDiagram D c hc hdis).upper))),
      ∀ Good, A.HoldsForGenericPath Good → ∃ J J', Good J ∧ A'.IsPath J' ∧
        (modelDiagram D c hc hdis).IsHatRegular p J' ∧ ∀ x y,
          o'.signedCount J' (modelGenerator hc hdis x) (modelGenerator hc hdis y)
              (IsBlockedClass (modelDiagram D c hc hdis) z₁ (modelGenerator hc hdis x)
                (modelGenerator hc hdis y)) =
            o.signedCount J x y (IsBlockedClass D z x y) := by
  classical
  -- data that hold the tuples with a point in the disc or among the further points
  have hKs : closedBall (0 : ℂ) 1 ⊆ (c.coord 0).target := by
    rw [hc]; exact closedBall_subset_ball (by norm_num)
  obtain ⟨A₀⟩ := Diag.nonempty_analyticData D
  obtain ⟨A, -, -, -, hKA, -⟩ := exists_data_containing A₀
    (((isCompact_closedBall _ _).image_of_continuousOn
      ((c.coord 0).continuousOn_symm.mono hKs)).union
      z.finite_toSet.isCompact)
    (disjoint_union_left.2 ⟨Set.disjoint_left.2 fun x ⟨v, hv, hvx⟩ hU => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 hU
        exact Set.disjoint_left.1 hdis (hvx ▸ (c.coord 0).map_target (hKs hv)) (Or.inl
          (hj.imp (fun h => mem_iUnion.2 ⟨j, h⟩) fun h => mem_iUnion.2 ⟨j, h⟩)),
      Set.disjoint_left.2 fun x hx hU => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 hU
        exact hR.notMem_range x hx j hj⟩)
  have hAV : ∀ x : SymmetricProductSpace D.Surface D.d, (∃ a ∈ points x, a ∉ oldCore c) →
      x ∈ A.nearDiagonal := fun x ⟨a, ha, haK⟩ =>
    hKA x ⟨a, ha, Or.inl (image_mono ball_subset_closedBall (not_not.1 haK))⟩
  have hAz : ∀ p ∈ z, ∀ x : SymmetricProductSpace D.Surface D.d, p ∈ points x →
      x ∈ A.nearDiagonal := fun p hp x hx => hKA x ⟨p, hx, Or.inr hp⟩
  obtain ⟨A', χ, -, -, hχ, hχI, hχ0, hχ1, hsplit⟩ := exists_modelData D c hc hdis A hAV
  have hmem : newMap c (AngleTorus.mk 1 1) ∈ newMap c '' (range torusLower ∪ range torusUpper) :=
    ⟨torusLower 1, Or.inl (mem_range_self _), rfl⟩
  obtain ⟨o, o', hsign⟩ := exists_systems_hasDiskSign_model hc hdis hp hp' A'
    (hχ1.filter_mono (nhds_le_nhdsSet hmem)) hsplit
  -- all points in one tuple
  set Z : Finset D.Surface := Finset.univ.image D.w ∪ z
  set q : Fin Z.card → D.Surface := fun i => (Z.equivFin.symm i).1
  have hq : range q = range D.w ∪ ↑z := by
    rw [show q = Subtype.val ∘ Z.equivFin.symm from rfl, range_comp, Equiv.range_eq_univ,
      image_univ, Subtype.range_coe]
    simp [Z]
  refine ⟨A, A', o, o', fun Good hG => ?_⟩
  obtain ⟨J, hGJ, hJ, hJr⟩ := Grid.exists_and_of_holdsForGenericPath A.toNearlySymmetricData hG
    (A.holdsForGenericPath_isPath_and (A.holdsForGenericPath_isHatRegular hp hp'))
  exact ⟨J, _, hGJ, hsplit J hJ, isHatRegular_model (hc := hc) (hdis := hdis) hp hp' hJ
    (isSplitPair_modelData hreg hAV hJ hχ hχI hχ0 hχ1)
    (hχ1.filter_mono (nhds_le_nhdsSet hmem)) hJr, signedCount_modelGenerator hp hp' hR hq hz₁
      (isSplitPair_marked hreg hAV hAz hR hz hJ hχ hχI hχ0 hχ1 hq) hJ hJr (hsign J hJ)⟩

/-- **The model stabilisation** of a rigid diagram at a point in the region of a basepoint has the
same groups of the levels as the diagram, in both directions. -/
theorem hasSameLineGroups_model {D : PointedDiagram} {z : Finset D.Surface} (hR : IsRigid D z)
    {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = ball 0 4}
    {hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
    (hz : Disjoint (c.coord 0).source (z : Set D.Surface))
    (hreg : ∃ m, c.point 0 ∈
      connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m))
    {z₁ : Finset (ModelSurface c)} (hz₁ : (z₁ : Set (ModelSurface c)) = oldMap c '' z)
    (hR₁ : IsRigid (modelDiagram D c hc hdis) z₁) :
    HasSameLineGroups ⟨D, z⟩ ⟨modelDiagram D c hc hdis, z₁⟩ ∧
      HasSameLineGroups ⟨modelDiagram D c hc hdis, z₁⟩ ⟨D, z⟩ := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨A, A', o, o', h⟩ :=
    exists_signedCount_modelGenerator hR c hc hdis hz hreg hz₁ hp hp'
  have hlev := fun L : D.Generator → ℤ =>
    isLevel_modelGenerator_iff (hc := hc) (hdis := hdis) z z₁ hz₁ hz hR.notMem_range L
  refine hasSameLineGroups_of_levelEquiv (P := ⟨D, z⟩) (Q := ⟨modelDiagram D c hc hdis, z₁⟩) hR hR₁
    (hasSameLineGroups_self _ hR) (hasSameLineGroups_self _ hR₁) (modelGenerator hc hdis) hlev o o'
    fun Good Good' hG hG' => ?_
  obtain ⟨J, J₁, hGJ, hJ₁, hJ₁r, hcount⟩ := h Good hG
  obtain ⟨J', hGJ', hJ', hJ'r⟩ := Grid.exists_and_of_holdsForGenericPath A'.toNearlySymmetricData
    hG' (A'.holdsForGenericPath_isPath_and (A'.holdsForGenericPath_isHatRegular hp hp'))
  refine ⟨J, J', hGJ, hGJ', fun L hL b => ?_⟩
  have key := nonempty_lineGroup_addEquiv_of_entries (P := ⟨D, z⟩)
    (Q := ⟨modelDiagram D c hc hdis, z₁⟩) (o := o) (o' := o') (J := J) (J' := J₁) hL
    ((hlev L).2 hL) (modelGenerator hc hdis) (fun _ => 1) (κ := 0)
    (fun x => (congrArg L ((modelGenerator hc hdis).symm_apply_apply x)).trans (add_zero _).symm)
    (fun x y => (hcount x y).trans (by rw [mul_one, Units.val_one, one_mul])) b
  rw [add_zero] at key
  exact ⟨key.some.trans (nonempty_lineGroup_addEquiv_of_isRigid
    (P := ⟨modelDiagram D c hc hdis, z₁⟩) hR₁ hp hp' o' hJ₁ hJ₁r hJ' hJ'r ((hlev L).2 hL) b).some⟩

end FarFloer.Signs

end
