/-
Points of families in the affine Grassmannian.
-/
import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.ChartPoints
import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.GrassmannianRigid

/-!
# Points of families in the affine Grassmannian

Let the first of two charts of a curve be contained in the complement of a point `x`. Then a family
in the affine Grassmannian at `x` is trivialised over the chart, and this determines its maps: two
affine schemes over the base of the family have the same inverse image if there is a map of the
torsors that respects the points over the chart.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits TensorProduct
open AlgebraicGeometry BeilinsonDrinfeldGrassmannian ClassicalLanglands
open ClassicalLanglands.BunG (TwoChartTorsor Model)
open ClassicalLanglands.Picard (TwoChartCover)

namespace ClassicalLanglands.Picard.TwoChartCover

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)

/-- The first chart is dense. -/
theorem isFlatlyDense_U₀ : IsFlatlyDense C.U₀ := by
  have := CurveBridge.isIntegral X.hom
  refine isFlatlyDense_of_exists_regular fun y => ?_
  rcases (C.sup_eq_top.ge trivial : y ∈ C.U₀ ⊔ C.U₁) with hy | hy
  · exact ⟨C.U₀, C.isAffineOpen₀, hy, 1, IsSMulRegular.one _, X.left.basicOpen_le _⟩
  · refine ⟨C.U₁, C.isAffineOpen₁, hy, C.s, ?_, C.basicOpen_s.trans_le inf_le_left⟩
    have : Nonempty C.U₁ := ⟨⟨y, hy⟩⟩
    refine (isRegular_iff_ne_zero.2 fun h => ?_).left
    have := C.nonempty_inf
    exact one_ne_zero (C.mul_eq_one.symm.trans (by rw [h, map_zero, mul_zero]))

/-- The first chart is dense in products. -/
theorem isFlatlyDense_preimage (S : Over (Spec (CommRingCat.of k))) :
    IsFlatlyDense ((fst X S).left ⁻¹ᵁ C.U₀) := by
  have : Flat (fst X S).left := inferInstanceAs (Flat (pullback.fst X.hom S.hom))
  exact C.isFlatlyDense_U₀.preimage _

variable [IsAlgClosed k]

/-- A map to the product of the curve with an affine scheme factors through the first chart if its
image in the curve lies there. -/
theorem exists_comp_chart₀_eq {R : Type u} [CommRing R] [Algebra k R]
    {Z : Over (Spec (CommRingCat.of k))} (f : Z ⟶ X ⊗ (Spec (.of R)).asOver (Spec (.of k)))
    (h : ∀ z, (f ≫ fst _ _).left z ∈ C.U₀) : ∃ v, v ≫ C.chart₀ R = f := by
  have : IsOpenImmersion C.ι₀.left := C.isAffineOpen₀.isOpenImmersion_fromSpec
  have hr : Set.range (f ≫ fst _ _).left ⊆ Set.range C.ι₀.left := by
    rintro _ ⟨z, rfl⟩
    exact C.isAffineOpen₀.range_fromSpec.ge (h z)
  have hp := isPullback_prodChart C.ι₀ R
  let g : Z ⟶ (Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k)) :=
    Over.homMk (IsOpenImmersion.lift C.ι₀.left _ hr)
      (by rw [← Over.w C.ι₀, IsOpenImmersion.lift_fac_assoc, Over.w])
  have hg : g ≫ C.ι₀ = f ≫ fst _ _ := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  exact ⟨hp.lift f g hg.symm, hp.lift_fst _ _ _⟩

variable {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} (hx : ratPointImage x ∉ C.U₀)

include hx in
/-- The first chart lies in the complement of a point outside it. -/
theorem exists_comp_punctureAt_eq {R : Type u} [CommRing R] [Algebra k R]
    {S : Over (Spec (CommRingCat.of k))} (i : (Spec (.of R)).asOver (Spec (.of k)) ⟶ S) :
    ∃ l : _ ⟶ Over.mk ((punctureAt x S).ι ≫ (X ⊗ S).hom),
      l ≫ Over.homMk (punctureAt x S).ι = C.chart₀ R ≫ X ◁ i := by
  have hr : Set.range (C.chart₀ R ≫ X ◁ i).left ⊆ Set.range (punctureAt x S).ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    have h : (C.chart₀ R ≫ X ◁ i) ≫ fst X S = algHomEquivSpec Algebra.TensorProduct.includeRight ≫
        C.ι₀ := by
      rw [Category.assoc, whiskerLeft_fst]
      exact prodChart_fst C.ι₀ R
    have h' := congr(($h).left y)
    have hy : (fst X S).left ((C.chart₀ R ≫ X ◁ i).left y) ∈ C.U₀ :=
      h' ▸ C.isAffineOpen₀.range_fromSpec.le ⟨_, rfl⟩
    exact fun e => hx (e ▸ hy)
  exact ⟨Over.homMk (IsOpenImmersion.lift (punctureAt x S).ι _ hr)
    ((IsOpenImmersion.lift_fac_assoc _ _ _ _).trans (Over.w (C.chart₀ R ≫ X ◁ i))),
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)⟩

end ClassicalLanglands.Picard.TwoChartCover

namespace ClassicalLanglands.CurveGrassmannian

section InverseImage

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  (z : CurveGrassmannian x G) {y : Bun X G} (u : y ⟶ z.bundle)

/-- The inverse image of the trivialisation of a family along a map of bundles. -/
def pullTriv : Over.mk ((punctureAt x y.base).ι ≫ (X ⊗ y.base).hom) ⟶ y.torsor.tot :=
  (Bun.Hom.map u).isPullback.lift (punctureMap x (Bun.Hom.base u) ≫ z.triv)
    (Over.homMk (punctureAt x y.base).ι) (by rw [Category.assoc, z.triv_proj, punctureMap_comp])

theorem pullTriv_comp :
    z.pullTriv u ≫ (Bun.Hom.map u).hom = punctureMap x (Bun.Hom.base u) ≫ z.triv :=
  IsPullback.lift_fst _ _ _ _

theorem pullTriv_proj : z.pullTriv u ≫ y.torsor.proj = Over.homMk (punctureAt x y.base).ι :=
  IsPullback.lift_snd _ _ _ _

/-- The inverse image of a family along a map of bundles. -/
abbrev inverseImage : CurveGrassmannian x G :=
  ⟨y, z.pullTriv u, z.pullTriv_proj u⟩

/-- The map from the inverse image. -/
abbrev inverseImageMap : z.inverseImage u ⟶ z :=
  ⟨u, z.pullTriv_comp u⟩

end InverseImage

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {z : CurveGrassmannian x ((Spec (.of H)).asOver (Spec (.of k)))} {R : Type u} [CommRing R]
  [Algebra k R] {T T' : TwoChartTorsor H C.toTwoChartCurve R} {M : Model T} {M' : Model T'}

open Supplements

/-- The inverse image of the trivialisation over the chart. -/
theorem comp_pullTriv {u : M.obj ⟶ z.bundle}
    {τ : T.P₀ →ₐ[R ⊗[k] C.toTwoChartCurve.A₀] R ⊗[k] C.toTwoChartCurve.A₀}
    (hτ : IsChartPoint z.toTorsor M u τ)
    {l : _ ⟶ Over.mk ((punctureAt x M.obj.base).ι ≫ (X ⊗ M.obj.base).hom)}
    (hl : l ≫ Over.homMk (punctureAt x M.obj.base).ι = C.chart₀ R) :
    l ≫ z.pullTriv u = pointSection τ ≫ M.q₀ := by
  obtain ⟨l₀, hl₀, e⟩ := hτ
  have h : l₀ = l ≫ punctureMap x (Bun.Hom.base u) := hom_ext_punctureAt (by
    rw [Category.assoc, punctureMap_comp, ← Category.assoc, hl]
    exact hl₀)
  refine (Bun.Hom.map u).isPullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullTriv_comp, ← Category.assoc, ← h, Category.assoc]
    exact e.symm
  · rw [Category.assoc, pullTriv_proj, hl, Category.assoc]
    refine Eq.trans ?_ (congrArg (pointSection τ ≫ ·)
      M.isRealisation.isBaseChange₀.isPullback.w).symm
    rw [← Category.assoc, pointSection_proj, Category.id_comp]

omit [CommRing R] [Algebra k R] [Algebra.FinitePresentation k H] in
/-- Trivialisations away from `x` are determined over the chart. -/
theorem triv_ext (hx : ratPointImage x ∉ C.U₀) {R : Type u} [CommRing R] [Algebra k R]
    {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
    {f g : Over.mk ((punctureAt x ((Spec (.of R)).asOver (Spec (.of k)))).ι ≫
      (X ⊗ (Spec (.of R)).asOver (Spec (.of k))).hom) ⟶ Q.tot}
    (hf : f ≫ Q.proj = Over.homMk (punctureAt x _).ι)
    (hg : g ≫ Q.proj = Over.homMk (punctureAt x _).ι)
    (h : ∀ l, l ≫ Over.homMk (punctureAt x _).ι = C.chart₀ R → l ≫ f = l ≫ g) : f = g := by
  obtain ⟨l, hl⟩ := C.exists_comp_punctureAt_eq hx (𝟙 ((Spec (.of R)).asOver (Spec (.of k))))
  rw [whiskerLeft_id, Category.comp_id] at hl
  have : IsAffine ((Spec (.of H)).asOver (Spec (.of k))).left := inferInstanceAs (IsAffine (Spec _))
  let π : Over.mk ((punctureAt x ((Spec (.of R)).asOver (Spec (.of k)))).ι ≫
      (X ⊗ (Spec (.of R)).asOver (Spec (.of k))).hom) ⟶ _ := Over.homMk (punctureAt x _).ι
  have : Flat π.left := inferInstanceAs (Flat (punctureAt x _).ι)
  refine (C.isFlatlyDense_preimage _).torsor_hom_ext Q π hf hg ?_
  set V := π.left ⁻¹ᵁ (fst X ((Spec (.of R)).asOver (Spec (.of k)))).left ⁻¹ᵁ C.U₀
  obtain ⟨r, hr⟩ := C.exists_comp_chart₀_eq (openInclusion V ≫ π) fun y => y.2
  have hrl : r ≫ l = openInclusion V := hom_ext_punctureAt (by rw [Category.assoc, hl, hr])
  rw [← hrl, Category.assoc, h l hl, Category.assoc]

/-- A map of torsors that respects the points over the chart respects the trivialisations. -/
theorem pullTriv_comp_map (hx : ratPointImage x ∉ C.U₀) {u : M.obj ⟶ z.bundle}
    {τ : T.P₀ →ₐ[R ⊗[k] C.toTwoChartCurve.A₀] R ⊗[k] C.toTwoChartCurve.A₀}
    (hτ : IsChartPoint z.toTorsor M u τ) {u' : M'.obj ⟶ z.bundle}
    {τ' : T'.P₀ →ₐ[R ⊗[k] C.toTwoChartCurve.A₀] R ⊗[k] C.toTwoChartCurve.A₀}
    (hτ' : IsChartPoint z.toTorsor M' u' τ') (φ : TwoChartTorsor.Hom (AlgHom.id k R) T T')
    (hφ : ∀ y, τ' (φ.map₀ y) = τ y) :
    z.pullTriv u' ≫ (M.map M' φ).map.hom = z.pullTriv u := by
  have hb : X ◁ (M.map M' φ).base = 𝟙 _ := (congrArg (X ◁ ·) algHomEquivSpec_id).trans
    (whiskerLeft_id _ _)
  have hτφ : pointSection τ' ≫ φ.hom₀.specMap = pointSection τ :=
    (algHomEquivSpec_comp _ _).symm.trans (congrArg algHomEquivSpec (AlgHom.ext hφ))
  refine triv_ext (C := C) hx (Q := M.E) ?_ (z.pullTriv_proj u) fun l hl => ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (z.pullTriv u' ≫ ·)
      ((M.map M' φ).map.isPullback.w.trans ((congrArg (M'.E.proj ≫ ·) hb).trans
        (Category.comp_id _)))).trans (z.pullTriv_proj u'))
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (M.map M' φ).map.hom)
      (comp_pullTriv hτ' hl)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (pointSection τ' ≫ ·)
      (M.map_spec M' φ).2.1).trans ?_)
    rw [← Category.assoc, hτφ]
    exact (comp_pullTriv hτ hl).symm

/-- **Maps from affine schemes to a closed part of the affine Grassmannian** agree if there is a map
of torsors that respects the points over the chart. -/
theorem base_eq_of_hom (hx : ratPointImage x ∉ C.U₀) (hz : ∀ w, Subsingleton (w ⟶ z))
    {u : M.obj ⟶ z.bundle}
    {τ : T.P₀ →ₐ[R ⊗[k] C.toTwoChartCurve.A₀] R ⊗[k] C.toTwoChartCurve.A₀}
    (hτ : IsChartPoint z.toTorsor M u τ) {u' : M'.obj ⟶ z.bundle}
    {τ' : T'.P₀ →ₐ[R ⊗[k] C.toTwoChartCurve.A₀] R ⊗[k] C.toTwoChartCurve.A₀}
    (hτ' : IsChartPoint z.toTorsor M' u' τ') (φ : TwoChartTorsor.Hom (AlgHom.id k R) T T')
    (hφ : ∀ y, τ' (φ.map₀ y) = τ y) : u.base = u'.base := by
  have hb : (M.map M' φ).base = 𝟙 _ := algHomEquivSpec_id
  have hp : punctureMap x (M.map M' φ).base = 𝟙 _ := hom_ext_punctureAt
    ((punctureMap_comp _).trans ((congrArg (_ ≫ ·) ((congrArg (X ◁ ·) hb).trans
      (whiskerLeft_id _ _))).trans ((Category.comp_id _).trans (Category.id_comp _).symm)))
  let w : z.inverseImage u' ⟶ z.inverseImage u := ⟨M.map M' φ,
    (pullTriv_comp_map hx hτ hτ' φ hφ).trans
      ((congrArg (· ≫ z.pullTriv u) hp).trans (Category.id_comp _)).symm⟩
  have h := (hz _).elim (w ≫ z.inverseImageMap u) (z.inverseImageMap u')
  exact ((congrArg (· ≫ u.base) hb).trans (Category.id_comp _)).symm.trans
    (congrArg (fun f => Bun.Hom.base (Hom.map f)) h)

end ClassicalLanglands.CurveGrassmannian
