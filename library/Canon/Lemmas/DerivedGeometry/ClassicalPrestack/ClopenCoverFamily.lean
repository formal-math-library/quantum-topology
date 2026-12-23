import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClopenCover

/-!
# Clopen covers in families

Sections of modules over the pairs of a point of a family over dg algebras and a point of a
de Rham prestack descend along a morphism that covers the points on clopen parts, so the
factor by which a prestack is multiplied plays no part in the descent.

## Main results

* `DerivedGeometry.ClassicalPrestack.descends_baseChange_of_clopen`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  Limits
open InfinityCat.MarkedPair (Descends)

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X Z : ClassicalPrestack k}
  (G : Z.toBasedCategory ⥤ᵇ X.toBasedCategory)
  (hff : ∀ z z' : Z.obj, IsReduced (Z.p.obj z') → Nontrivial (Z.p.obj z') →
    Function.Bijective (G.map : (z ⟶ z') → (G.obj z ⟶ G.obj z')))
  (hcov : ∀ a : X.obj, IsReduced (X.p.obj a) → ∃ (n : ℕ) (e : Fin n → X.p.obj a),
    CompleteOrthogonalIdempotents e ∧ ∀ (i : Fin n) (b : X.obj) (φ : a ⟶ b),
      IsReduced (X.p.obj b) → (X.p.map φ).hom (e i) = 1 → ∃ z, Nonempty (G.obj z ⟶ b))
  {K KX KZ : SSet.{u + 1}} {c : K ⟶ DGAlgebra k} (hc : leftFibrations c)
  {aX : KX ⟶ (Prestack.dgPoints (deRham X) : SSet.{u + 1})} {bX : KX ⟶ K}
  (sqX : IsPullback aX bX (Prestack.dgPoints.algebra (deRham X)) c)
  {aZ : KZ ⟶ (Prestack.dgPoints (deRham Z) : SSet.{u + 1})} {bZ : KZ ⟶ K}
  (sqZ : IsPullback aZ bZ (Prestack.dgPoints.algebra (deRham Z)) c)
  (f : KZ ⟶ KX) (hfb : f ≫ bX = bZ) (hfa : f ≫ aX = aZ ≫ Prestack.dgPointsMap (deRhamMap G))

include hff hcov hc sqX sqZ hfb hfa in
/-- **Sections in a family descend along a morphism that covers the points on clopen parts.** -/
theorem descends_baseChange_of_clopen :
    Descends (moduleFamilyProj k) ((bX ≫ c) ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1))) f := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  have halg : ∀ W : ClassicalPrestack k, leftFibrations (Prestack.dgPoints.algebra (deRham W)) :=
    fun W => MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (Prestack.isPullback_dgPoints (deRham W)) (deRham W).2
  have hleft : ∀ {W : ClassicalPrestack k} {KW : SSet.{u + 1}}
      {a : KW ⟶ (Prestack.dgPoints (deRham W) : SSet.{u + 1})} {b : KW ⟶ K},
      IsPullback a b (Prestack.dgPoints.algebra (deRham W)) c → leftFibrations (b ≫ c) :=
    fun sq => MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sq (halg _)) hc
  -- the points that are reached
  let P : ObjectProperty X.obj := fun b => ∃ z, Nonempty (G.obj z ⟶ b)
  have hP : ∀ {a b : X.obj}, (a ⟶ b) → P a → P b := fun φ ⟨z, ⟨ψ⟩⟩ => ⟨z, ⟨ψ ≫ φ⟩⟩
  let X' := restrictPoints X P hP
  let i := restrictPointsι X P hP
  let L := restrictPointsLift (P := P) (hP := hP) G fun z => ⟨z, ⟨𝟙 _⟩⟩
  let dL := Prestack.dgPointsMap (deRhamMap L)
  let di := Prestack.dgPointsMap (deRhamMap i)
  have hGi : Prestack.dgPointsMap (deRhamMap G) = dL ≫ di :=
    Prestack.dgPointsMap_comp (deRhamMap L) (deRhamMap i)
  let K' := Limits.pullback (Prestack.dgPoints.algebra (deRham X')) c
  let a' : K' ⟶ (Prestack.dgPoints (deRham X') : SSet.{u + 1}) := pullback.fst _ _
  let b' : K' ⟶ K := pullback.snd _ _
  have sq' : IsPullback a' b' (Prestack.dgPoints.algebra (deRham X')) c :=
    IsPullback.of_hasPullback _ _
  let fi : K' ⟶ KX := sqX.lift (a' ≫ di) b' (by
    rw [Category.assoc, Prestack.dgPointsMap_algebra]
    exact sq'.w)
  have hfia : fi ≫ aX = a' ≫ di := sqX.lift_fst _ _ _
  have hfib₀ : fi ≫ bX = b' := sqX.lift_snd _ _ _
  let fL : KZ ⟶ K' := sq'.lift (aZ ≫ dL) bZ (by
    rw [Category.assoc, Prestack.dgPointsMap_algebra]
    exact sqZ.w)
  have hfLa : fL ≫ a' = aZ ≫ dL := sq'.lift_fst _ _ _
  have hfLb : fL ≫ b' = bZ := sq'.lift_snd _ _ _
  have hfac : f = fL ≫ fi := by
    refine sqX.hom_ext ?_ ?_
    · rw [hfa, hGi, Category.assoc, hfia, reassoc_of% hfLa]
    · rw [hfb, Category.assoc, hfib₀, hfLb]
  let v := lift (𝟙 (DGAlgebra k)) (SSet.const (NFin.pt.{u + 1} 1))
  -- descent to the reached points, by idempotents lifted from the reduced quotient
  have hdi : Descends (moduleFamilyProj k) ((bX ≫ c) ≫ v) fi := by
    obtain ⟨τ, hτ, hτn⟩ := exists_natural_reduction naturalOnEdges_toAnimatedPiZeroIso (bX ≫ c)
      (aX ≫ classicalPoints X) X.p (by
        refine (Category.assoc _ _ _).trans (((congrArg (aX ≫ ·)
          (isPullback_classicalPoints X).w).trans (Category.assoc _ _ _).symm).trans ?_)
        rw [sqX.w]
        simp only [ClosedSupport.dgReducedPiZero, animatedAlgebras.reducedPiZero,
          Category.assoc])
    let W : Set (KX _⦋0⦌) := {x | P (classicalPointAt (aX.app _ x))}
    have hW := descends_fullSubcomplex_of_forall_idempotents (hleft sqX) W
      (fun e ha => hP (classicalHom (e.map aX)) ha) fun x => by
        obtain ⟨n, e, he, heP⟩ := hcov _ (hτ x).2.2
        obtain ⟨r, hr, hre⟩ := CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker
          (τ x).hom.toRingHom (fun a ha => (hτ x).2.1 a ha) he fun j => (hτ x).1 (e j)
        refine ⟨n, r, hr, fun j y ε hy => heP j _ (nerve.homEquiv (ε.map (aX ≫ classicalPoints X)))
          (hτ y).2.2 ?_⟩
        have hn := congrArg (fun g => g.hom (r j)) (hτn ε)
        rw [← congrFun hre j]
        exact hn.symm.trans ((congrArg (τ y).hom hy).trans (map_one _))
    have sqi : IsPullback a' fi di aX := by
      refine IsPullback.of_bot ?_ hfia.symm sqX
      rw [hfib₀, Prestack.dgPointsMap_algebra]
      exact sq'
    have hmono : Mono fi := by
      have := mono_pointsMap_restrictPointsι (X := X) (P := P) (hP := hP)
      exact MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms SSet.{u + 1})
        (sqi.paste_horiz (isPullback_dgPointsMap_classicalPoints i)) this
    have hrange : Subcomplex.range fi = InfinityCat.fullSubcomplex _ W := by
      have sq := sqi.paste_horiz (isPullback_dgPointsMap_classicalPoints i)
      refine le_antisymm ?_ fun d x hx => ?_
      · rintro d _ ⟨w, rfl⟩ e
        have h : (classicalPoints X).app d (aX.app d (fi.app d w)) ∈
            (Subcomplex.range (pointsMap i)).obj d :=
          ⟨(classicalPoints X').app d (a'.app d w),
            ConcreteCategory.congr_hom (NatTrans.congr_app sq.w d) w⟩
        have h' : P (nerveEquiv (X.points.map e.op
            ((classicalPoints X).app d (aX.app d (fi.app d w))))) :=
          (range_pointsMap_restrictPointsι (X := X) (P := P) (hP := hP)).le d h e
        rw [map_classicalPoints_app, ← NatTrans.naturality_apply aX] at h'
        exact h'
      · obtain ⟨w, hw⟩ : (classicalPoints X).app d (aX.app d x) ∈
            (Subcomplex.range (pointsMap i)).obj d := by
          refine (range_pointsMap_restrictPointsι (X := X) (P := P) (hP := hP)).ge d fun e => ?_
          show P (nerveEquiv (X.points.map e.op ((classicalPoints X).app d (aX.app d x))))
          rw [map_classicalPoints_app, ← NatTrans.naturality_apply aX]
          exact hx e
        obtain ⟨x', -, hx'⟩ := Types.exists_of_isPullback
          (sq.map ((evaluation _ _).obj d)) w x hw
        exact ⟨x', hx'⟩
    rw [show fi = (Subcomplex.toRange fi ≫ (Subcomplex.eqToIso hrange).hom) ≫
      (InfinityCat.fullSubcomplex _ W).ι from rfl]
    exact hW.comp (MarkedPair.descends_of_isIso hq.1 _)
  -- away from zero algebras the reached points are those of `Z`
  have hdL : Descends (moduleFamilyProj k) ((b' ≫ c) ≫ v) fL := by
    let B : Set (K _⦋0⦌) := nontrivialObjects c
    let j := (InfinityCat.fullSubcomplex K B).ι
    obtain ⟨gZ, hgZ, sqZB⟩ := exists_isPullback_fullSubcomplex_preimage bZ B
    obtain ⟨gX, hgX, sqXB⟩ := exists_isPullback_fullSubcomplex_preimage b' B
    have hdZ : Descends (moduleFamilyProj k) ((bZ ≫ c) ≫ v)
        (InfinityCat.fullSubcomplex _ {x | bZ.app _ x ∈ B}).ι :=
      descends_nontrivialObjects (hleft sqZ)
    have hdX : Descends (moduleFamilyProj k) ((b' ≫ c) ≫ v)
        (InfinityCat.fullSubcomplex _ {x | b'.app _ x ∈ B}).ι :=
      descends_nontrivialObjects (hleft sq')
    let φ := sqXB.lift ((InfinityCat.fullSubcomplex _ _).ι ≫ fL) gZ (by
      rw [Category.assoc, hfLb]
      exact sqZB.w)
    have hφ : φ ≫ gX = gZ := sqXB.lift_snd _ _ _
    have hφι : φ ≫ (InfinityCat.fullSubcomplex _ _).ι =
        (InfinityCat.fullSubcomplex _ _).ι ≫ fL := sqXB.lift_fst _ _ _
    have hfib : ∀ b : (InfinityCat.fullSubcomplex K B : SSet.{u + 1}) _⦋0⦌,
        HigherCat.IsWeakEquivalence (SSet.pullbackFibreMap φ hφ (SSet.const (X := Δ[0]) b)) := by
      intro b
      refine SSet.isWeakEquivalence_pullbackFibreMap_of_isPullback (pointsMap_pointsProjection L)
        ((sqZB.paste_horiz sqZ).paste_horiz (isPullback_classicalPoints Z))
        ((sqXB.paste_horiz sq').paste_horiz (isPullback_classicalPoints X')) hφ ?_ b ?_
      · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ classicalPoints X')
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a') hφι).trans
            ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hfLa)))))).trans ?_
        refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
          (congrArg (aZ ≫ ·) (dgPointsMap_classicalPoints L))))).trans ?_
        exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pointsMap L)
            (Category.assoc _ _ _).symm))
      let R : CommAlgCat.{u} k := nerveEquiv ((ClosedSupport.dgReducedPiZero k).app _
        (c.app _ b.1))
      let A : CommAlgCat.{u} k := nerveEquiv ((animatedAlgebras.piZero k).app _
        ((toAnimated k).app _ (c.app _ b.1)))
      have : Nontrivial A := by
        have : Nontrivial ↑(nerveEquiv ((dgAlgebraPiZero k).app (op ⦋0⦌) (c.app _ b.1))) :=
          (vertex_mem_fullSubcomplex_iff (P := B) b.1).1 b.2
        exact (CommAlgCat.algEquivOfIso (toAnimatedPiZeroIso (c.app _ b.1))).toEquiv.symm.nontrivial
      have hR : R = (CommAlgCat.nilradicalReduction k).obj A := rfl
      have : IsReduced R := hR.symm ▸ ReducedPoints.isReduced_quotient_nilradical
      have : Nontrivial R := hR.symm ▸ Ideal.Quotient.nontrivial_iff.2 (fun h => by
        have := (Ideal.eq_top_iff_one _).1 h
        exact not_isNilpotent_one (mem_nilradical.1 this))
      have := isEquivalence_inducedFunctor_restrictPointsLift G hff R (hG := fun z => ⟨z, ⟨𝟙 _⟩⟩)
        (hP := hP)
      exact isWeakEquivalence_fibre_pointsMap L R
        (congrArg SSet.const (nerveEquiv.symm_apply_apply _).symm)
    have hZX := MarkedPair.descends_of_isWeakEquivalence_fibres hq.1
      (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sqZB
        (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sqZ (halg Z)))
      (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sqXB
        (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sq' (halg X')))
      φ hφ hfib ((j ≫ c) ≫ v)
    rw [← Category.assoc, ← Category.assoc gX, hgX, Category.assoc, Category.assoc,
      ← Category.assoc b' c v] at hZX
    have h := hdX.comp hZX
    rw [hφι] at h
    refine MarkedPair.Descends.of_comp_right ?_ h
    rw [← Category.assoc, ← Category.assoc fL, hfLb]
    exact hdZ
  rw [hfac]
  refine hdi.comp ?_
  rw [← Category.assoc, ← Category.assoc fi, hfib₀]
  exact hdL

end DerivedGeometry.ClassicalPrestack

end
