import Canon.Lemmas.DerivedGeometry.BaseChange.AffineSlices
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothProductLocal
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ProductIdempotents
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ProductPoints
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.SliceDiscretePoints
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.SmoothPushforward

/-!
# Smooth points over products

Let `Y` have affine diagonal and let a point `a` of `Y` have maps to points `a' i` that are
coCartesian over `π₀` and invert the members of a complete family of orthogonal idempotents
universally.  Then `a` is smooth as soon as every `a' i` is.

## Main results

* `DerivedGeometry.Prestack.isSmoothPoint_of_idempotents`: the general criterion.
* `DerivedGeometry.DiscretePoint.isSmoothPoint_product`: the point over a product of discrete
  algebras is smooth, and `isSmooth_projection`, `isCoCartesianEdge_projection`: so are its
  projections, which are coCartesian over `π₀`.
* `DerivedGeometry.DiscretePoint.isSmoothAtlas_product`: one point for a finite atlas.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k} [Quasicategory Y.points]

/-- A map to `Y` from an affine has affine base changes when the diagonal of `Y` is affine. -/
theorem exists_isStronglyInitial_pullback_slice (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hdiag : HasAffineDiagonal Y.proj) {A : SSet.{u + 1}} {p : A ⟶ Y.points}
    (hp : leftFibrations p) {a : A _⦋0⦌} (ha : IsStronglyInitial a) (b : Y.points _⦋0⦌) :
    ∃ v : (Limits.pullback (altSlice.forget (SSet.const b : Δ[0] ⟶ Y.points)) p : SSet.{u + 1})
      _⦋0⦌, IsStronglyInitial v := by
  let fa := altSlice.forget (SSet.const b : (Δ[0] : SSet.{u + 1}) ⟶ Y.points)
  let fb := altSlice.forget (SSet.const (p.app _ a) : (Δ[0] : SSet.{u + 1}) ⟶ Y.points)
  obtain ⟨c, hc⟩ := isAffineMorphism_forget_points hT hdiag (p.app _ a) b
  obtain ⟨φ, w, hφ⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial hp fb
    (HomInitial.isStronglyInitial_identity (p.app _ a)) a (SSet.yonedaEquiv_const _).symm
  have hφe := SSet.leftFibrations.isEquivalence_of_isStronglyInitial
    (altSlice.leftFibrations_forget _) hp φ w (HomInitial.isStronglyInitial_identity _)
    (Eq.mpr (congrArg IsStronglyInitial hφ) ha)
  have hN := isEquivalence_pullback_map_snd (π := fa) (altSlice.leftFibrations_forget _) w hφe
  let i := (isPullback_fibreProduct fb fa).flip.isoPullback
  exact ⟨_, hN.isStronglyInitial_app ((isStronglyInitial_app_iff_of_isIso i.hom c).2 hc)⟩

omit [Algebra ℚ k] in
/-- A property of the map of rings of an edge that holds over one structure map holds over an
equal one. -/
private theorem bijective_pointMap_congr {P : SSet.{u + 1}} {q₁ q₂ : P ⟶ animatedAlgebras k}
    (h : q₁ = q₂) {n : ℕ} {v : P _⦋0⦌} {z : Fin n → P _⦋0⦌} (l : ∀ i, SSet.Edge v (z i))
    (hb : Function.Bijective fun r i => (pointMap (animatedAlgebras.piZero k) q₁ (l i)).hom r) :
    Function.Bijective fun r i => (pointMap (animatedAlgebras.piZero k) q₂ (l i)).hom r := by
  subst h
  exact hb

set_option maxHeartbeats 600000 in
/-- **The factor at an element.**  When a point of the affine of `a` that corepresents the locus
where `r` is invertible is smooth over `Y`, every base change of that affine has a localisation at
the image of `r` that is smooth over the base. -/
theorem exists_smooth_localised (hT : InfinityCat.IsEquivalence (toAnimated k))
    {A : SSet.{u + 1}} {p : A ⟶ Y.points} (hp : leftFibrations p) {a a' : A _⦋0⦌}
    (ha : IsStronglyInitial a) (l : SSet.Edge a a')
    (hco : IsCoCartesianEdge (animatedAlgebras.piZero k) ((p ≫ Y.proj).app _ l.edge))
    {r : pointRing (animatedAlgebras.piZero k) (p ≫ Y.proj) a}
    (hr : InvertsUniversally (pointMap (animatedAlgebras.piZero k) (p ≫ Y.proj) l) r)
    (hs : IsSmoothPoint Y (p.app _ a')) (b : Y.points _⦋0⦌)
    {v : (Limits.pullback (altSlice.forget (SSet.const b : Δ[0] ⟶ Y.points)) p : SSet.{u + 1})
      _⦋0⦌} (hv : IsStronglyInitial v)
    (e₀ : SSet.Edge a ((Limits.pullback.snd _ p).app _ v)) :
    ∃ (z : _) (l' : SSet.Edge v z),
      InvertsUniversally (pointMap (animatedAlgebras.piZero k)
        (Limits.pullback.snd _ p ≫ p ≫ Y.proj) l')
        ((pointMap (animatedAlgebras.piZero k) (p ≫ Y.proj) e₀).hom r) ∧
      animatedAlgebras.IsSmooth
        ((Limits.pullback.snd _ p ≫ p ≫ Y.proj).app _ l'.edge) ∧
      ∀ c : SSet.Edge (altSlice.coconeVertexOf
          (p := (SSet.const b : (Δ[0] : SSet.{u + 1}) ⟶ Y.points)) (SSet.const b) b
          (SSet.comp_const _ _) (SSet.comp_const _ _))
          ((Limits.pullback.fst (altSlice.forget (SSet.const b : Δ[0] ⟶ Y.points)) p).app _ z),
        animatedAlgebras.IsSmooth
          (Y.proj.app _ (c.map (altSlice.forget (SSet.const b : Δ[0] ⟶ Y.points))).edge) := by
  have := animatedAlgebras.quasicategory k
  have : InnerFibration (animatedAlgebras.piZero k) := innerFibration_of_quasicategory_nerve _
  let σb := altSlice.forget (SSet.const b : Δ[0] ⟶ Y.points)
  have hb : leftFibrations σb := altSlice.leftFibrations_forget _
  have hid := InfinityCat.HomInitial.isStronglyInitial_identity (X := Y.points) b
  let pA := p ≫ Y.proj
  have hpA : leftFibrations pA := MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hp Y.2
  obtain ⟨ha', hi⟩ := exists_isStronglyInitial_unitLocus _ hpA ha l hco hr.1 hr.2
  let S := unitPoints (animatedAlgebras.piZero k) pA a r
  have hS : leftFibrations (InfinityCat.fullSubcomplex A S).ι :=
    InfinityCat.leftFibrations_fullSubcomplex_ι _ fun y z w hy e ↦ by
      obtain ⟨e₁⟩ := ha.nonempty_edge y
      obtain ⟨t⟩ := ha.nonempty_compStruct e₁ w e
      rw [← show pointMap (animatedAlgebras.piZero k) pA e₁ ≫ pointMap _ pA w = pointMap _ pA e
        from nerve.homEquiv_comp (t.map (pA ≫ animatedAlgebras.piZero k))]
      exact IsUnit.map (pointMap (animatedAlgebras.piZero k) pA w).hom (hy e₁)
  let q := Limits.pullback.snd σb p ≫ pA
  have hsnd : leftFibrations (Limits.pullback.snd σb p) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) σb p hb
  have hq : leftFibrations q := MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hsnd hpA
  let r' : pointRing (animatedAlgebras.piZero k) q v := (pointMap _ pA e₀).hom r
  obtain ⟨t, ε, hεc, hεu, hεs⟩ := exists_smooth_localisation hT (q.app _ v) r'
  obtain ⟨z, l', hz, hl'⟩ := hq.exists_edge_lift v ε
  have hmap : InvertsUniversally (pointMap (animatedAlgebras.piZero k) q l') r' := by
    subst hz
    obtain rfl : l'.map q = ε := SSet.Edge.ext hl'
    exact hεu
  refine ⟨z, l', hmap, hl'.symm ▸ hεs, fun c ↦ ?_⟩
  obtain ⟨hz', hzi⟩ := exists_isStronglyInitial_unitLocus _ hq hv l' (hl'.symm ▸ hεc) hmap.1 hmap.2
  obtain ⟨f', -, sq⟩ :=
    InfinityCat.exists_isPullback_fullSubcomplex_preimage (Limits.pullback.snd σb p) S
  have hset : {w | (Limits.pullback.snd σb p).app _ w ∈ S} =
      unitPoints (animatedAlgebras.piZero k) q v r' := Set.ext fun w ↦ by
    obtain ⟨ε'⟩ := hv.nonempty_edge w
    obtain ⟨e₁⟩ := ha.nonempty_edge ((Limits.pullback.snd σb p).app _ w)
    have key : ∀ (e₁ : SSet.Edge a ((Limits.pullback.snd σb p).app _ w)) (ε' : SSet.Edge v w),
        (pointMap _ pA e₁).hom r = (pointMap (animatedAlgebras.piZero k) q ε').hom r' :=
      fun e₁ ε' ↦ by
        obtain ⟨t⟩ := ha.nonempty_compStruct e₀ (ε'.map (Limits.pullback.snd σb p)) e₁
        exact (congrArg (fun F ↦ F.hom r)
          (nerve.homEquiv_comp (t.map (pA ≫ animatedAlgebras.piZero k)))).symm
    exact ⟨fun hw ε'' ↦ (congrArg IsUnit (key e₁ ε'')).mp (hw e₁),
      fun hw e' ↦ (congrArg IsUnit (key e' ε')).mpr (hw ε')⟩
  have transport : ∀ T : Set ((Limits.pullback σb p : SSet.{u + 1}) _⦋0⦌),
      T = unitPoints (animatedAlgebras.piZero k) q v r' →
      ∃ h, IsStronglyInitial (X := (InfinityCat.fullSubcomplex _ T).toSSet) ⟨z, h⟩ := by
    rintro T rfl
    exact ⟨hz', hzi⟩
  obtain ⟨hzS, hzSi⟩ := transport _ hset
  let pS := (InfinityCat.fullSubcomplex A S).ι ≫ p
  have hpS : leftFibrations pS := MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hS hp
  let ι := (sq.paste_horiz (IsPullback.of_hasPullback σb p)).isoIsPullback _ _
    (IsPullback.of_hasPullback σb pS)
  -- the base change of the smooth point has another initial vertex with smooth edges to it
  obtain ⟨w, hw, hws⟩ := exists_smooth_baseChange (p := pS) hpS hi hs hb hid
  have hzi' := (InfinityCat.isStronglyInitial_app_iff_of_isIso ι.hom _).2 hzSi
  obtain ⟨ω⟩ := hw.nonempty_edge (ι.hom.app _ ⟨z, hzS⟩)
  have h₁ : (Limits.pullback.fst σb pS).app _ (ι.hom.app _ ⟨z, hzS⟩) =
      (Limits.pullback.fst σb p).app _ z := by
    have h : ι.hom ≫ Limits.pullback.fst σb pS =
        (InfinityCat.fullSubcomplex _ _).ι ≫ Limits.pullback.fst σb p :=
      IsPullback.isoIsPullback_hom_fst _ _ _ _
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) _
  obtain ⟨c₀⟩ := hid.nonempty_edge ((Limits.pullback.fst σb pS).app _ w)
  obtain ⟨τ⟩ := hid.nonempty_compStruct c₀ (ω.map (Limits.pullback.fst σb pS)) (c.ofEq rfl h₁.symm)
  have h₂ : animatedAlgebras.IsSmooth (((c.ofEq rfl h₁.symm).map σb).map Y.proj).edge :=
    animatedAlgebras.IsSmooth.comp ((τ.map σb).map Y.proj) (hws c₀)
      (animatedAlgebras.isSmooth_of_isInvertibleEdge _
        ((((hw.isInvertibleEdge hzi' ω).map _).map _).map _))
  exact h₂

/-- **A point over a product is smooth when its factors are.** -/
theorem isSmoothPoint_of_idempotents (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hdiag : HasAffineDiagonal Y.proj) {A : SSet.{u + 1}} {p : A ⟶ Y.points}
    (hp : leftFibrations p) {a : A _⦋0⦌} (ha : IsStronglyInitial a) {n : ℕ}
    {a' : Fin n → A _⦋0⦌} (l : ∀ i, SSet.Edge a (a' i))
    (hco : ∀ i, IsCoCartesianEdge (animatedAlgebras.piZero k) ((p ≫ Y.proj).app _ (l i).edge))
    {e : Fin n → pointRing (animatedAlgebras.piZero k) (p ≫ Y.proj) a}
    (he : CompleteOrthogonalIdempotents e)
    (hr : ∀ i, InvertsUniversally (pointMap (animatedAlgebras.piZero k) (p ≫ Y.proj) (l i)) (e i))
    (hs : ∀ i, IsSmoothPoint Y (p.app _ (a' i))) : IsSmoothPoint Y (p.app _ a) := by
  refine isSmoothPoint_of_baseChanges hp ha fun b ↦ ?_
  let σb := altSlice.forget (SSet.const b : Δ[0] ⟶ Y.points)
  have hid := InfinityCat.HomInitial.isStronglyInitial_identity (X := Y.points) b
  obtain ⟨v, hv⟩ := exists_isStronglyInitial_pullback_slice hT hdiag hp ha b
  obtain ⟨e₀⟩ := ha.nonempty_edge ((Limits.pullback.snd σb p).app _ v)
  choose z l' hmap hls hz using fun i ↦
    exists_smooth_localised hT hp ha (l i) (hco i) (hr i) (hs i) b hv e₀
  refine ⟨v, hv, fun c ↦ ?_⟩
  let c' := fun i ↦ (hid.nonempty_edge ((Limits.pullback.fst σb p).app _ (z i))).some
  have hqY : Limits.pullback.snd σb p ≫ p ≫ Y.proj =
      (Limits.pullback.fst σb p ≫ σb) ≫ Y.proj := by
    rw [Category.assoc, Limits.pullback.condition_assoc]
  refine animatedAlgebras.IsSmooth.of_bijective_pi
    (g := (c.map σb).map Y.proj) (c := fun i ↦ ((c' i).map σb).map Y.proj)
    (l := fun i ↦ (((l' i).map (Limits.pullback.fst σb p)).map σb).map Y.proj)
    (fun i ↦ ((hid.nonempty_compStruct c ((l' i).map (Limits.pullback.fst σb p)) (c' i)).some.map
      σb).map Y.proj) (fun i ↦ ?_) ?_ fun i ↦ hz i (c' i)
  · have h₂ := hls i
    rw [hqY] at h₂
    exact h₂.1
  · exact bijective_pointMap_congr hqY l'
      (bijective_pi_of_invertsUniversally (he.map (pointMap _ _ e₀).hom.toRingHom) hmap)

end DerivedGeometry.Prestack

namespace DerivedGeometry.DiscretePoint

variable {k : Type u} [CommRing k]

/-- Edges with one simplex to equal points over one algebra have one map. -/
theorem hom_eq_of_edge_eq {P : SSet.{u + 1}} {p : P ⟶ animatedAlgebras k} {y x : DiscretePoint p}
    {w : P _⦋0⦌} (hw : w = x.pt) (ho : p.app _ w = discreteVertex x.R) {f : SSet.Edge y.pt w}
    {e : SSet.Edge y.pt x.pt} (hf : f.edge = e.edge) :
    hom (y := ⟨w, x.R, ho⟩) f = hom e := by
  subst hw
  exact congrArg (hom (y := x)) (SSet.Edge.ext hf)

variable [Algebra ℚ k] {Y : Prestack k} [Quasicategory Y.points] {n : ℕ}
  {y : DiscretePoint Y.proj} {x : Fin n → DiscretePoint Y.proj}
  (e : ∀ i, SSet.Edge y.pt (x i).pt)
  (hy : Function.Bijective fun (a : y.R) i ↦ (hom (e i)).hom a)
include hy

omit [Algebra ℚ k] in
/-- The projections from the point over a product are smooth. -/
theorem isSmooth_projection (i : Fin n) :
    animatedAlgebras.IsSmooth (Y.proj.app _ (e i).edge) := by
  obtain ⟨ε, -, hε⟩ := exists_idempotents_of_bijective (fun i ↦ hom (e i)) hy
  obtain ⟨e', he', hc⟩ := exists_edge_over_homMk Y.2 (e i)
  exact Prestack.isSmooth_of_homMk_eq hc.symm (he'.symm ▸ isSmooth_discreteEdge (hε i).smooth)

omit [Quasicategory Y.points] in
/-- The projections from the point over a product, over their maps, are coCartesian over `π₀`. -/
theorem isCoCartesianEdge_projection (hT : InfinityCat.IsEquivalence (toAnimated k)) (i : Fin n)
    (he : Y.proj.app _ (e i).edge = (discreteEdge (hom (e i))).edge) :
    IsCoCartesianEdge (animatedAlgebras.piZero k) (Y.proj.app _ (e i).edge) := by
  obtain ⟨ε, -, hε⟩ := exists_idempotents_of_bijective (fun i ↦ hom (e i)) hy
  exact isCoCartesianEdge_piZero hT he (hε i)

/-- **The point over a product of discrete algebras is smooth** when the points at the factors
are. -/
theorem isSmoothPoint_product (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hdiag : HasAffineDiagonal Y.proj) (hs : ∀ i, Prestack.IsSmoothPoint Y (x i).pt) :
    Prestack.IsSmoothPoint Y y.pt := by
  let σ := altSlice.forget (SSet.const y.pt : (Δ[0] : SSet.{u + 1}) ⟶ Y.points)
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  have hσp : leftFibrations (σ ≫ Y.proj) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hσ Y.2
  have hid := InfinityCat.HomInitial.isStronglyInitial_identity (X := Y.points) y.pt
  choose w hw hwe using fun i ↦ exists_slicePointEdge_eq (e i)
  let x' : ∀ i, DiscretePoint (σ ≫ Y.proj) := fun i ↦
    ⟨w i, (x i).R, (congrArg (Y.proj.app _) (hw i)).trans (x i).over⟩
  have hl : ∀ i, ∃ l : SSet.Edge (identity y).pt (x' i).pt,
      (σ ≫ Y.proj).app _ l.edge = (discreteEdge (R := y.R) (hom (e i))).edge := fun i ↦ by
    obtain ⟨ω⟩ := hid.nonempty_edge (w i)
    obtain ⟨l, hl, -⟩ := exists_edge_over (x := identity y) (y := x' i) hσp ω
    refine ⟨l, hl.trans (congrArg (fun φ : y.R ⟶ (x i).R ↦ (discreteEdge φ).edge) ?_)⟩
    exact ((hom_slicePointEdge y (x' i) ω).symm.trans
      (hom_eq_of_edge_eq (x := x i) (hw i) _ (hwe i)))
  choose l hl using hl
  obtain ⟨ε, hε, hεu⟩ := exists_idempotents_of_bijective (fun i ↦ hom (e i)) hy
  let ε' : Fin n → pointRing (animatedAlgebras.piZero k) (σ ≫ Y.proj) (identity y).pt :=
    fun i ↦ (identity y).ringIso.inv.hom (ε i)
  have hε' : CompleteOrthogonalIdempotents ε' := hε.map (identity y).ringIso.inv.hom.toRingHom
  have hco := fun i ↦ isCoCartesianEdge_piZero (x := identity y) (y := x' i) hT (hl i) (hεu i)
  have hr : ∀ i, InvertsUniversally
      (pointMap (animatedAlgebras.piZero k) (σ ≫ Y.proj) (l i)) (ε' i) := fun i ↦ by
    refine invertsUniversally_pointMap (x := identity y) (y := x' i) (l i) ?_
    rw [hom_eq_of_edge (hl i)]
    exact hεu i
  have hs' : ∀ i, Prestack.IsSmoothPoint Y (σ.app _ (x' i).pt) := fun i ↦ (hw i).symm ▸ hs i
  have h := Prestack.isSmoothPoint_of_idempotents (p := σ) (a := (identity y).pt)
    (a' := fun i ↦ (x' i).pt) (e := ε') hT hdiag hσ hid l hco hε' hr hs'
  have hpt : σ.app _ (identity y).pt = y.pt := SSet.yonedaEquiv_const y.pt
  exact Eq.mp (congrArg (Prestack.IsSmoothPoint Y) hpt) h

/-- **One point for a finite atlas**: the point over the product of the algebras of finitely many
smooth points that cover is an atlas. -/
theorem isSmoothAtlas_product (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hdiag : HasAffineDiagonal Y.proj)
    (hx : Prestack.IsSmoothAtlas Y fun i : ULift.{u + 1} (Fin n) ↦ (x i.down).pt) :
    Prestack.IsSmoothAtlas Y fun _ : PUnit.{u + 2} ↦ y.pt := by
  refine ⟨fun _ ↦ isSmoothPoint_product e hy hT hdiag fun i ↦ hx.1 ⟨i⟩, fun z q ↦ ?_⟩
  obtain ⟨i, w, f, f', hq⟩ := hx.2 z q
  obtain ⟨g, -⟩ := TwoCells.exists_homMk_eq
    (SSet.Truncated.HomotopyCategory.homMk (V := (truncation 2).obj Y.points)
      (e i.down).toTruncated ≫ SSet.Truncated.HomotopyCategory.homMk f'.toTruncated)
  exact ⟨⟨⟩, w, f, g, hq⟩

end DerivedGeometry.DiscretePoint

end
