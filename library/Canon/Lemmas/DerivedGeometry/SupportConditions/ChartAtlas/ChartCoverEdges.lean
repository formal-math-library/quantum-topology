import Canon.Lemmas.DerivedGeometry.AffineMorphism.SliceEdges
import Canon.Lemmas.DerivedGeometry.BaseChange.AffineSlices
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasCover
import Canon.Lemmas.DerivedGeometry.SmoothDescent.CoveredDescent
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SmoothEdgeBaseChange
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.SectionPullback
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.SmoothPushforward
import Canon.Lemmas.InfinityCat.PathPointInitial
import Canon.Lemmas.InfinityCat.UniversalArrowEdges
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# Maps between the points of charts

Let `G : Y ⟶ U` be a map of prestacks, `r : w₀ ⟶ w` a smooth map of points of `U` and let the
base changes of `Y` to both points be corepresented.  The point over `w₀` maps smoothly to the
point over `w`, and whatever it maps to over a map of `w₀` that factors through `r` it reaches
through this map, on `π₀`.

## Main results

* `DerivedGeometry.Prestack.exists_isStronglyInitial_chartPoint_slice`: base change of a chart.
* `DerivedGeometry.Prestack.exists_chartEdge`: the map between the points of two charts.
* `DerivedGeometry.Prestack.isSmooth_chartEdge`: every edge with its composite is smooth.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry

namespace Prestack

variable {k : Type u} [CommRing k] {Y U : Prestack k} [Quasicategory U.points]
  [Quasicategory Y.points] (G : Y.points ⟶ U.points)

/-- A smooth map out of a point is a point of its affine with smooth affine base changes. -/
private theorem exists_smooth_slicePoint [Algebra ℚ k]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {w₀ w : U.points _⦋0⦌} (r : Edge w₀ w)
    (hr : animatedAlgebras.IsSmooth (U.proj.app _ r.edge)) :
    ∃ x : (altSlice (SSet.const w₀ : Δ[0] ⟶ U.points)) _⦋0⦌,
      (altSlice.forget (SSet.const w₀ : Δ[0] ⟶ U.points)).app _ x = w ∧
      (slicePointEdge x).edge = r.edge ∧
      IsAffineMorphismWith (altSlice.forget (SSet.const w₀ : Δ[0] ⟶ U.points) ≫ U.proj)
        {e | animatedAlgebras.IsSmooth e}
        (altSlice.forget (SSet.const x : Δ[0] ⟶ altSlice (SSet.const w₀ : Δ[0] ⟶ U.points))) := by
  have := animatedAlgebras.quasicategory k
  let σ₀ := altSlice.forget (SSet.const w₀ : Δ[0] ⟶ U.points)
  have hσ₀ : leftFibrations σ₀ := altSlice.leftFibrations_forget _
  have := quasicategory_of_leftFibrations hσ₀
  obtain ⟨x, hx, hxr⟩ := exists_slicePointEdge_eq r
  have hid₀ := HomInitial.isStronglyInitial_identity w₀
  have hidx := HomInitial.isStronglyInitial_identity x
  obtain ⟨α⟩ := hid₀.nonempty_edge x
  have hα : animatedAlgebras.IsSmooth (U.proj.app _ (σ₀.app _ α.edge)) :=
    isSmooth_of_homMk_eq
      (f := (α.map σ₀).ofEq (SSet.yonedaEquiv_const w₀) rfl) (g := slicePointEdge x)
      (DerivedGeometry.homMk_slicePointEdge α _ rfl).symm
      ((congrArg (fun s ↦ animatedAlgebras.IsSmooth (U.proj.app _ s)) hxr).mpr hr)
  exact ⟨x, hx, hxr, isAffineMorphismWith_of_isSmooth hT
    (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hσ₀ U.2)
    (altSlice.leftFibrations_forget _) hid₀ hidx
    (α.ofEq rfl (SSet.yonedaEquiv_const x).symm) hα⟩

/-- **Base change of a chart along a map out of its point.**  For a point `x` of the affine of
`w₀` over `w`, an initial point of the base change to the affine of `x` of the chart over `w₀`
gives the point of the chart over `w`. -/
theorem exists_isStronglyInitial_chartPoint_slice {w₀ w : U.points _⦋0⦌}
    {x : (altSlice (SSet.const w₀ : Δ[0] ⟶ U.points)) _⦋0⦌}
    (hx : (altSlice.forget (SSet.const w₀ : Δ[0] ⟶ U.points)).app _ x = w)
    {b : (Limits.pullback ((pointFibreProduct G w₀).ι ≫ snd _ _)
      (altSlice.forget (SSet.const x : Δ[0] ⟶ altSlice (SSet.const w₀ : Δ[0] ⟶ U.points))) :
        SSet.{u + 1}) _⦋0⦌} (hb : IsStronglyInitial b) :
    ∃ c : (pointFibreProduct G w : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial c ∧
      c.1.1 = ((pointFibreProduct G w₀).ι ≫ fst _ _).app _
        ((Limits.pullback.fst _ _ : Limits.pullback ((pointFibreProduct G w₀).ι ≫ snd _ _)
          (altSlice.forget (SSet.const x : Δ[0] ⟶ altSlice (SSet.const w₀ : Δ[0] ⟶ U.points))) ⟶ _).app
            _ b) ∧
      ∀ {z : U.points _⦋0⦌} (a a' : Edge w z), a.edge = (slicePointEdge c.1.2).edge →
        a'.edge = (forgetEdge (slicePointEdge ((Limits.pullback.snd ((pointFibreProduct G w₀).ι ≫
          snd _ _) (altSlice.forget (SSet.const x : Δ[0] ⟶ altSlice (SSet.const w₀ : Δ[0] ⟶
            U.points)))).app _ b))).edge →
        homMk (V := (truncation 2).obj U.points) a.toTruncated = homMk a'.toTruncated := by
  let σ₀ := altSlice.forget (SSet.const w₀ : Δ[0] ⟶ U.points)
  let σ₁ := altSlice.forget (SSet.const w : Δ[0] ⟶ U.points)
  have hσ₀ : leftFibrations σ₀ := altSlice.leftFibrations_forget _
  have hσ₁ : leftFibrations σ₁ := altSlice.leftFibrations_forget _
  have := quasicategory_of_leftFibrations hσ₀
  let F₀ := pointFibreProduct G w₀
  let F₁ := pointFibreProduct G w
  let m := F₀.ι ≫ snd _ _
  have hF₁ : leftFibrations (F₁.ι ≫ fst _ _) := leftFibrations_pointFibreProduct_fst G w
  have := quasicategory_of_leftFibrations hF₁
  let γ := altSlice.forget (SSet.const x : Δ[0] ⟶ altSlice (SSet.const w₀ : Δ[0] ⟶ U.points))
  have hγ : leftFibrations γ := altSlice.leftFibrations_forget _
  let p₀ : Limits.pullback m γ ⟶ (F₀ : SSet.{u + 1}) := Limits.pullback.fst m γ
  let p₁ := Limits.pullback.snd m γ
  have hidx := HomInitial.isStronglyInitial_identity x
  obtain ⟨φ, hφ, hφx⟩ := hσ₁.exists_map_of_isStronglyInitial (γ ≫ σ₀) hidx
    (sliceIdentity w) ((SSet.yonedaEquiv_const w).trans
      (hx.symm.trans (congrArg (σ₀.app _) (SSet.yonedaEquiv_const x).symm)))
  have hE := leftFibrations.isEquivalence_pullback_map
    (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hγ hσ₀) hσ₁ φ hφ hidx
    (hφx.symm ▸ HomInitial.isStronglyInitial_identity w) G
  have sq : IsPullback p₁ (p₀ ≫ F₀.ι ≫ fst _ _) (γ ≫ σ₀) G :=
    ((IsPullback.of_hasPullback m γ).paste_horiz (isPullback_fibreProduct G σ₀)).flip
  let ψ : Limits.pullback (γ ≫ σ₀) G ⟶ Limits.pullback σ₁ G :=
    Limits.pullback.lift (Limits.pullback.fst (γ ≫ σ₀) G ≫ φ) (Limits.pullback.snd (γ ≫ σ₀) G)
      (by rw [Category.assoc, hφ, Limits.pullback.condition])
  let ι₁ := (isPullback_fibreProduct G σ₁).flip.isoPullback
  let Φ : Limits.pullback m γ ⟶ (F₁ : SSet.{u + 1}) := sq.isoPullback.hom ≫ ψ ≫ ι₁.inv
  have hb' : IsStronglyInitial (Φ.app _ b) :=
    (isStronglyInitial_app_iff_of_isIso ι₁.inv _).2
      (hE.isStronglyInitial_app ((isStronglyInitial_app_iff_of_isIso sq.isoPullback.hom b).2 hb))
  have hΦ : Φ ≫ F₁.ι ≫ fst _ _ = p₀ ≫ F₀.ι ≫ fst _ _ := by
    simp only [Φ, ψ, ι₁, F₁, pointFibreProduct, Category.assoc]
    rw [IsPullback.isoPullback_inv_snd, Limits.pullback.lift_snd, IsPullback.isoPullback_hom_snd]
  have hΦb : (F₁.ι ≫ fst _ _).app _ (Φ.app _ b) = (F₀.ι ≫ fst _ _).app _ (p₀.app _ b) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hΦ (op ⦋0⦌)) b
  refine ⟨_, hb', hΦb, fun {z} a a' ha ha' => ?_⟩
  obtain ⟨ω⟩ := hidx.nonempty_edge (p₁.app _ b)
  have hΦsnd : (Φ.app _ b).1.2 = φ.app _ (p₁.app _ b) := by
    have e : Φ ≫ F₁.ι ≫ snd _ _ = p₁ ≫ φ := by
      simp only [Φ, ψ, ι₁, F₁, pointFibreProduct, Category.assoc]
      rw [IsPullback.isoPullback_inv_fst, Limits.pullback.lift_fst,
        IsPullback.isoPullback_hom_fst_assoc]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) b
  let ω' := (ω.map φ).ofEq hφx hΦsnd.symm
  have hz : σ₀.app _ (γ.app _ (p₁.app _ b)) = z := by
    rw [← a'.tgt_eq, ha']
    exact (forgetEdge (slicePointEdge (p₁.app _ b))).tgt_eq.symm
  let S := slicePointEdge (p₁.app _ b)
  let T := (ω.map γ).ofEq (SSet.yonedaEquiv_const x) rfl
  have hST : homMk (V := (truncation 2).obj (altSlice (SSet.const w₀ : Δ[0] ⟶ U.points)))
      S.toTruncated = homMk T.toTruncated :=
    DerivedGeometry.homMk_slicePointEdge ω T rfl
  obtain rfl : z = σ₁.app _ (Φ.app _ b).1.2 := hz.symm.trans (((congrArg (σ₁.app _) hΦsnd).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app hφ (op ⦋0⦌)) _)).symm)
  obtain rfl : a = slicePointEdge (Φ.app _ b).1.2 := SSet.Edge.ext ha
  let e' : Edge w (σ₁.app _ (Φ.app _ b).1.2) :=
    (ω'.map σ₁).ofEq (SSet.yonedaEquiv_const w) rfl
  refine (DerivedGeometry.homMk_slicePointEdge ω' e' rfl).trans ?_
  have hσφ : e'.edge = ((T.map σ₀).ofEq hx rfl).edge :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hφ (op ⦋1⦌)) ω.edge
  have hm : homMk (V := (truncation 2).obj U.points) (T.map σ₀).toTruncated =
      homMk (S.map σ₀).toTruncated := congrArg (hoFunctor.map σ₀).toFunctor.map hST.symm
  have key : ∀ {q q' r r' : U.points _⦋0⦌} (u v : Edge q r),
      homMk (V := (truncation 2).obj U.points) u.toTruncated = homMk v.toTruncated →
      ∀ (e₁ e₂ : Edge q' r'), e₁.edge = u.edge → e₂.edge = v.edge →
        homMk (V := (truncation 2).obj U.points) e₁.toTruncated = homMk e₂.toTruncated :=
    fun {q q' r r'} u v huv e₁ e₂ h₁ h₂ => by
      obtain rfl : q = q' := u.src_eq.symm.trans ((congrArg _ h₁.symm).trans e₁.src_eq)
      obtain rfl : r = r' := u.tgt_eq.symm.trans ((congrArg _ h₁.symm).trans e₁.tgt_eq)
      rwa [SSet.Edge.ext h₁, SSet.Edge.ext h₂]
  exact key (T.map σ₀) (S.map σ₀) hm e' a' hσφ ha'

/-- The affine of a map out of `w₀`, base changed to the affine over `w₀` of a chart, is the
chart at its end. -/
private theorem exists_invertible_edge_chartPoint {w₀ w : U.points _⦋0⦌}
    {x : (altSlice (SSet.const w₀ : Δ[0] ⟶ U.points)) _⦋0⦌}
    (hx : (altSlice.forget (SSet.const w₀ : Δ[0] ⟶ U.points)).app _ x = w)
    {b : (Limits.pullback ((pointFibreProduct G w₀).ι ≫ snd _ _)
      (altSlice.forget (SSet.const x : Δ[0] ⟶ altSlice (SSet.const w₀ : Δ[0] ⟶ U.points))) :
        SSet.{u + 1}) _⦋0⦌} (hb : IsStronglyInitial b)
    {c : (pointFibreProduct G w : SSet.{u + 1}) _⦋0⦌} (hc : IsStronglyInitial c) :
    ∃ j : Edge (((pointFibreProduct G w₀).ι ≫ fst _ _).app _
        ((Limits.pullback.fst _ _ : Limits.pullback ((pointFibreProduct G w₀).ι ≫ snd _ _)
          (altSlice.forget (SSet.const x : Δ[0] ⟶ altSlice (SSet.const w₀ : Δ[0] ⟶ U.points))) ⟶ _).app
            _ b)) c.1.1, InfinityCat.IsInvertibleEdge j ∧
      ∀ a : Edge w (G.app _ (((pointFibreProduct G w₀).ι ≫ fst _ _).app _
          ((Limits.pullback.fst _ _ : Limits.pullback ((pointFibreProduct G w₀).ι ≫ snd _ _)
            (altSlice.forget (SSet.const x : Δ[0] ⟶ altSlice (SSet.const w₀ : Δ[0] ⟶ U.points))) ⟶
              _).app _ b))),
        a.edge = (forgetEdge (slicePointEdge ((Limits.pullback.snd ((pointFibreProduct G w₀).ι ≫
          snd _ _) (altSlice.forget (SSet.const x : Δ[0] ⟶ altSlice (SSet.const w₀ : Δ[0] ⟶
            U.points)))).app _ b))).edge →
        homMk (V := (truncation 2).obj U.points) a.toTruncated ≫ homMk (j.map G).toTruncated =
          homMk ((slicePointEdge c.1.2).ofEq rfl c.2.symm).toTruncated := by
  let F₁ := pointFibreProduct G w
  have := quasicategory_of_leftFibrations (leftFibrations_pointFibreProduct_fst G w)
  obtain ⟨c', hc', hcb, harr⟩ := exists_isStronglyInitial_chartPoint_slice G hx hb
  obtain ⟨j⟩ := hc'.nonempty_edge c
  refine ⟨(j.map (F₁.ι ≫ fst _ _)).ofEq hcb rfl, (isInvertibleEdge_iff_edge _).2
    ((isInvertibleEdge_iff_edge (j.map (F₁.ι ≫ fst _ _))).1
      ((hc'.isInvertibleEdge hc j).map (F₁.ι ≫ fst _ _)) :), fun a ha => ?_⟩
  obtain ⟨t⟩ := nonempty_compStruct_slicePointEdge (j.map (F₁.ι ≫ snd _ _))
  have hj : (forgetEdge (j.map (F₁.ι ≫ snd _ _))).edge =
      (((j.map (F₁.ι ≫ fst _ _)).ofEq hcb rfl).map G).edge := (j.edge.2 : _ = _).symm
  let s := (slicePointEdge c'.1.2).ofEq rfl (c'.2.symm.trans (congrArg (G.app _) hcb))
  rw [show homMk (V := (truncation 2).obj U.points) a.toTruncated = homMk s.toTruncated from
    (harr s a rfl ha).symm]
  exact (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t.ofEq rfl hj rfl⟩

/-- **The map between the points of two charts.**  A smooth map of points of the target gives a
smooth map of the points over them, and an edge out of the first point whose image factors
through the given map has the map on `π₀` of an edge through it. -/
theorem exists_chartEdge [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hG : G ≫ U.proj = Y.proj) {w₀ w : U.points _⦋0⦌} (r : Edge w₀ w)
    (hr : animatedAlgebras.IsSmooth (U.proj.app _ r.edge))
    {c₀ : (pointFibreProduct G w₀ : SSet.{u + 1}) _⦋0⦌} (hc₀ : IsStronglyInitial c₀)
    {c : (pointFibreProduct G w : SSet.{u + 1}) _⦋0⦌} (hc : IsStronglyInitial c) :
    ∃ f : Edge c₀.1.1 c.1.1, animatedAlgebras.IsSmooth (Y.proj.app _ f.edge) ∧
      homMk (V := (truncation 2).obj U.points) ((slicePointEdge c₀.1.2).ofEq rfl c₀.2.symm).toTruncated ≫
          homMk (f.map G).toTruncated =
        homMk r.toTruncated ≫ homMk ((slicePointEdge c.1.2).ofEq rfl c.2.symm).toTruncated ∧
      ∀ (z : Y.points _⦋0⦌) (e : Edge c₀.1.1 z) (d : Edge w (G.app _ z)),
        homMk (V := (truncation 2).obj U.points) r.toTruncated ≫ homMk d.toTruncated =
            homMk ((slicePointEdge c₀.1.2).ofEq rfl c₀.2.symm).toTruncated ≫
              homMk (e.map G).toTruncated →
          ∃ g : Edge c.1.1 z, pointMap (animatedAlgebras.piZero k) Y.proj f ≫
            pointMap (animatedAlgebras.piZero k) Y.proj g =
              pointMap (animatedAlgebras.piZero k) Y.proj e := by
  have := animatedAlgebras.quasicategory k
  let σ₀ := altSlice.forget (SSet.const w₀ : Δ[0] ⟶ U.points)
  let F₀ := pointFibreProduct G w₀
  let m := F₀.ι ≫ snd _ _
  have hσ₀ : leftFibrations σ₀ := altSlice.leftFibrations_forget _
  have := quasicategory_of_leftFibrations hσ₀
  have hF₀ : leftFibrations (F₀.ι ≫ fst _ _) := leftFibrations_pointFibreProduct_fst G w₀
  have := quasicategory_of_leftFibrations hF₀
  let W : Prestack k := ⟨Over.mk (σ₀ ≫ U.proj),
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hσ₀ U.2⟩
  have : Quasicategory W.points := quasicategory_of_leftFibrations hσ₀
  obtain ⟨x, hx, hxr, hxW⟩ := exists_smooth_slicePoint hT r hr
  let γ := altSlice.forget (SSet.const x : Δ[0] ⟶ altSlice (SSet.const w₀ : Δ[0] ⟶ U.points))
  have hmY : m ≫ σ₀ ≫ U.proj = (F₀.ι ≫ fst _ _) ≫ Y.proj := by
    rw [← hG, ← Category.assoc (F₀.ι ≫ fst _ _) G U.proj, ← Category.assoc m σ₀ U.proj]
    exact congrArg (· ≫ U.proj) (isPullback_fibreProduct G σ₀).w.symm
  obtain ⟨b, hb, hbs⟩ := exists_smooth_pullback (Y := W) hxW m (by
    exact hmY.symm ▸ MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hF₀ Y.2) hc₀
  let p₀ : Limits.pullback m γ ⟶ (F₀ : SSet.{u + 1}) := Limits.pullback.fst m γ
  obtain ⟨a⟩ := hc₀.nonempty_edge (p₀.app _ b)
  obtain ⟨j₁, hj₁, hjG⟩ := exists_invertible_edge_chartPoint G hx hb hc
  let a₁ : Edge c₀.1.1 ((F₀.ι ≫ fst _ _).app _ (p₀.app _ b)) := a.map (F₀.ι ≫ fst _ _)
  obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq
    (homMk (V := (truncation 2).obj Y.points) a₁.toTruncated ≫ homMk j₁.toTruncated)
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff a₁ j₁ f).2 hf.symm
  have ha : animatedAlgebras.IsSmooth (Y.proj.app _ a₁.edge) := by
    have h : animatedAlgebras.IsSmooth ((m ≫ σ₀ ≫ U.proj).app _ a.edge) := hbs a
    rw [hmY] at h
    exact h
  have hf' : animatedAlgebras.IsSmooth (Y.proj.app _ f.edge) :=
    animatedAlgebras.IsSmooth.comp (e₀₁ := a₁.map Y.proj) (e₁₂ := j₁.map Y.proj)
      (e₀₂ := f.map Y.proj) (t.map Y.proj) ha
      (animatedAlgebras.isSmooth_of_isInvertibleEdge (j₁.map Y.proj) (hj₁.map Y.proj))
  refine ⟨f, hf', ?_, fun z e d hd ↦ ?_⟩
  · -- the composite
    obtain ⟨tm⟩ := nonempty_compStruct_slicePointEdge (a.map m)
    obtain ⟨tx⟩ := nonempty_compStruct_slicePointEdge (slicePointEdge ((Limits.pullback.snd m γ).app _ b))
    have hcond : m.app _ (p₀.app _ b) = γ.app _ ((Limits.pullback.snd m γ).app _ b) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (Limits.pullback.condition (f := m) (g := γ)) (op ⦋0⦌)) b
    have hv : G.app _ ((F₀.ι ≫ fst _ _).app _ (p₀.app _ b)) = σ₀.app _ (m.app _ (p₀.app _ b)) :=
      (p₀.app _ b).2
    have hma : (forgetEdge (a.map m)).edge = (a₁.map G).edge := (a.edge.2 : _ = _).symm
    have h₁ := (TwoCells.nonempty_compStruct_iff
      ((slicePointEdge c₀.1.2).ofEq rfl c₀.2.symm) (a₁.map G)
      ((slicePointEdge (m.app _ (p₀.app _ b))).ofEq rfl hv.symm)).1 ⟨tm.ofEq rfl hma rfl⟩
    let δ : Edge w (G.app _ ((F₀.ι ≫ fst _ _).app _ (p₀.app _ b))) :=
      (forgetEdge (slicePointEdge ((Limits.pullback.snd m γ).app _ b))).ofEq hx
        ((congrArg (σ₀.app _) hcond.symm).trans hv.symm)
    have h₂ := (TwoCells.nonempty_compStruct_iff r δ
      ((slicePointEdge (m.app _ (p₀.app _ b))).ofEq rfl hv.symm)).1
        ⟨tx.ofEq hxr rfl (congrArg (fun v => (slicePointEdge v).edge) hcond.symm)⟩
    obtain ⟨tG⟩ := (TwoCells.nonempty_compStruct_iff a₁ j₁ f).2 hf.symm
    rw [← (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨tG.map G⟩, ← Category.assoc, h₁, ← h₂,
      Category.assoc, hjG δ rfl]
  -- a point reached from `c₀` over an arrow through the chart lies in the base change
  obtain ⟨v, e', hv, he'⟩ := hF₀.exists_edge_lift c₀ e
  obtain rfl : v.1.1 = z := hv
  obtain ⟨t'⟩ := nonempty_compStruct_slicePointEdge (e'.map m)
  have hfe : (forgetEdge (e'.map m)).edge = (e.map G).edge :=
    (e'.edge.2 : _ = _).symm.trans (congrArg (G.app _) he')
  let S := (slicePointEdge v.1.2).ofEq rfl v.2.symm
  have hS : homMk (V := (truncation 2).obj U.points) r.toTruncated ≫ homMk d.toTruncated =
      homMk S.toTruncated :=
    hd.trans ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t'.ofEq rfl hfe rfl⟩)
  obtain ⟨τ⟩ := (TwoCells.nonempty_compStruct_iff r d S).2 hS
  let s : Edge.CompStruct (slicePointEdge x) (d.ofEq hx.symm v.2) (slicePointEdge v.1.2) :=
    τ.ofEq hxr.symm rfl rfl
  obtain ⟨l, -⟩ := exists_edge_of_compStruct_slicePointEdge s
  obtain ⟨y, hy, -⟩ := exists_slicePointEdge_eq l
  let q : (Limits.pullback m γ) _⦋0⦌ := SSet.yonedaEquiv (Limits.pullback.lift (SSet.const v)
    (SSet.const y) (by
      rw [SSet.const_comp, SSet.const_comp]
      exact congrArg SSet.const hy.symm))
  have hq : p₀.app _ q = v := by
    rw [← SSet.yonedaEquiv_comp, Limits.pullback.lift_fst, SSet.yonedaEquiv_const]
  obtain ⟨η⟩ := hb.nonempty_edge q
  let η₀ : Edge (p₀.app _ b) v := (η.map p₀).ofEq rfl hq
  obtain ⟨t₀⟩ := hc₀.nonempty_compStruct a η₀ e'
  let η₁ : Edge ((F₀.ι ≫ fst _ _).app _ (p₀.app _ b)) v.1.1 := η₀.map (F₀.ι ≫ fst _ _)
  obtain ⟨i₁, -, ⟨u₁⟩, -⟩ := id hj₁
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq
    (homMk (V := (truncation 2).obj Y.points) i₁.toTruncated ≫ homMk η₁.toTruncated)
  obtain ⟨t₁⟩ := (TwoCells.nonempty_compStruct_iff i₁ η₁ g).2 hg.symm
  refine ⟨g, ?_⟩
  let π := animatedAlgebras.piZero k
  have h₁ := nerve.homEquiv_comp (t.map (Y.proj ≫ π))
  have h₂ := nerve.homEquiv_comp (t₁.map (Y.proj ≫ π))
  have h₃ : pointMap π Y.proj j₁ ≫ pointMap π Y.proj i₁ = 𝟙 _ := by
    refine (nerve.homEquiv_comp (u₁.map (Y.proj ≫ π))).trans ?_
    rw [SSet.Edge.map_id]
    exact nerve.homEquiv_id _
  have h₄ : pointMap π Y.proj a₁ ≫ pointMap π Y.proj η₁ = pointMap π Y.proj e := by
    refine (nerve.homEquiv_comp ((t₀.map (F₀.ι ≫ fst _ _)).map (Y.proj ≫ π))).trans ?_
    exact congrArg nerve.homEquiv (Edge.ext (congrArg ((Y.proj ≫ π).app _) he'))
  calc pointMap π Y.proj f ≫ pointMap π Y.proj g
      = (pointMap π Y.proj a₁ ≫ pointMap π Y.proj j₁) ≫
          pointMap π Y.proj i₁ ≫ pointMap π Y.proj η₁ := congrArg₂ (· ≫ ·) h₁.symm h₂.symm
    _ = _ := by rw [Category.assoc, reassoc_of% h₃]; exact h₄

omit [Quasicategory U.points] [Quasicategory Y.points] in
/-- The arrow of a strongly initial point over a point is strongly initial along the map. -/
theorem isStronglyInitial_ofEdge_slicePointEdge {w : U.points _⦋0⦌}
    {c : (pointFibreProduct G w : SSet.{u + 1}) _⦋0⦌} (hc : IsStronglyInitial c) :
    IsStronglyInitial (underObjects.ofEdge (G := G) ((slicePointEdge c.1.2).ofEq rfl c.2.symm)) := by
  obtain ⟨v, hv, hvx, hve⟩ :=
    underObjects.exists_pointFibreProduct ((slicePointEdge c.1.2).ofEq rfl c.2.symm)
  obtain rfl : v = c := Subtype.ext (Prod.ext hvx (eq_of_slicePointEdge_eq hve))
  exact hv.1 hc

/-- **Every edge between the points of two charts over the map of their points is smooth.** -/
theorem isSmooth_chartEdge [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hG : G ≫ U.proj = Y.proj) {w₀ w : U.points _⦋0⦌} (r : Edge w₀ w)
    (hr : animatedAlgebras.IsSmooth (U.proj.app _ r.edge))
    {c₀ : (pointFibreProduct G w₀ : SSet.{u + 1}) _⦋0⦌} (hc₀ : IsStronglyInitial c₀)
    {c : (pointFibreProduct G w : SSet.{u + 1}) _⦋0⦌} (hc : IsStronglyInitial c)
    (e : Edge c₀.1.1 c.1.1)
    (he : homMk (V := (truncation 2).obj U.points)
        ((slicePointEdge c₀.1.2).ofEq rfl c₀.2.symm).toTruncated ≫ homMk (e.map G).toTruncated =
      homMk r.toTruncated ≫ homMk ((slicePointEdge c.1.2).ofEq rfl c.2.symm).toTruncated) :
    animatedAlgebras.IsSmooth (Y.proj.app _ e.edge) := by
  obtain ⟨f, hf, hfG, -⟩ := exists_chartEdge G hT hG r hr hc₀ hc
  obtain ⟨t, ht⟩ := TwoCells.exists_homMk_eq
    (homMk (V := (truncation 2).obj U.points) r.toTruncated ≫
      homMk ((slicePointEdge c.1.2).ofEq rfl c.2.symm).toTruncated)
  exact isSmooth_of_homMk_eq
    ((underObjects.isUniversalArrow_of_isStronglyInitial
      (isStronglyInitial_ofEdge_slicePointEdge G hc₀)).homotopic
      ((TwoCells.nonempty_compStruct_iff _ _ _).2 (he.trans ht.symm))
      ((TwoCells.nonempty_compStruct_iff _ _ _).2 (hfG.trans ht.symm))) hf

end Prestack

end DerivedGeometry

end
