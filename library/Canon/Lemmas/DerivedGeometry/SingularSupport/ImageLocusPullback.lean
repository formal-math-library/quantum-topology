import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.SingularSupport.AnnihilatesImageSmooth
import Canon.Lemmas.DerivedGeometry.SingularSupport.SmoothSquareAlgebras
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasPair
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SmoothEdgeBaseChange
import Canon.Lemmas.InfinityCat.Filtered.LeftKan

/-!
# Points annihilating images from another prestack, along smooth maps

For a map `F : Y' ⟶ Y` of prestacks with quasi-smooth smooth points of finite type, the points of
the singularities of a smooth point of `Y` under the kernel of the singular codifferential of some
smooth point of `Y'` over it correspond along smooth maps of smooth points: one way by composing,
the other by the smooth base change of the smooth map.

## Main results

* `DerivedGeometry.Prestack.exists_annihilatesImage_iff_of_smooth`: the theorem.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory CommDGAlgCat
open SSet.Truncated.HomotopyCategory (homMk)
open InfinityCat (IsEquivalence)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- The edge of dg points lies over a smooth edge of points when it is one of smooth points. -/
theorem isSmooth_point_of_smoothPoints {Y : Prestack k}
    {y y₁ : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} (e : Edge y y₁) :
    animatedAlgebras.IsSmooth (Y.proj.app _ ((dgPoints.point Y).app _ e.edge.1)) := by
  have h := (e.edge.2 (𝟙 _)).2.2
  rw [op_id, Functor.map_id_apply] at h
  exact h

variable [IsNoetherianRing k]

/-- **The points under the kernels of singular codifferentials from `Y'` correspond along smooth
maps of smooth points.** -/
theorem exists_annihilatesImage_iff_of_smooth (hT : IsEquivalence (toAnimated k))
    {Y Y' : Prestack k} (F : Y' ⟶ Y)
    (hft : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
      (zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
    (hqs : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
      DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ y)))
    (hft' : ∀ y : (smoothPoints Y' : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
      (zeroHomology (algebraOf ((smoothPoints.algebra Y').app _ y)).1))
    (hqs' : ∀ y : (smoothPoints Y' : SSet.{u + 1}) _⦋0⦌,
      DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y').app _ y)))
    (y y₁ : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (e : Edge y y₁)
    {ψ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ y₁)).1}
    (hψ : (algebraEdge ψ).edge = (smoothPoints.algebra Y).app _ e.edge)
    {p : PrimeSpectrum (DG.SingularityRing (algebraOf ((smoothPoints.algebra Y).app _ y)).1)}
    {q₁ : PrimeSpectrum (DG.SingularityRing (algebraOf ((smoothPoints.algebra Y).app _ y₁)).1)}
    (hq : DG.LiesOver ψ q₁ p) :
    (∃ (y' : (smoothPoints Y' : SSet.{u + 1}) _⦋0⦌)
        (a : Edge y₁.1 ((dgPointsMap F).app _ y'.1))
        (φ : (algebraOf ((smoothPoints.algebra Y).app _ y₁)).1 ⟶
          (algebraOf ((smoothPoints.algebra Y').app _ y')).1)
        (x : PrimeSpectrum (DG.SingularityRingAlong φ)),
      (algebraEdge φ).edge = (dgPoints.algebra Y).app _ a.edge ∧ DG.AnnihilatesImage φ x ∧
        PrimeSpectrum.comap (DG.singularityProjection φ) x = q₁) ↔
    ∃ (y' : (smoothPoints Y' : SSet.{u + 1}) _⦋0⦌)
        (a : Edge y.1 ((dgPointsMap F).app _ y'.1))
        (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
          (algebraOf ((smoothPoints.algebra Y').app _ y')).1)
        (x : PrimeSpectrum (DG.SingularityRingAlong φ)),
      (algebraEdge φ).edge = (dgPoints.algebra Y).app _ a.edge ∧ DG.AnnihilatesImage φ x ∧
        PrimeSpectrum.comap (DG.singularityProjection φ) x = p := by
  have := quasicategory_dgAlgebra k
  let alg := dgPoints.algebra Y
  have hl : leftFibrations alg := leftFibrations_dgPointsAlgebra Y
  have := hl.innerFibration
  have : Quasicategory (dgPoints Y : SSet.{u + 1}) := quasicategory_of_innerFibration alg
  let e' : Edge y.1 y₁.1 := e.map (smoothPoints Y).ι
  obtain ⟨hψf, hψs⟩ := isFlatMap_and_smooth_of_edge e' (φ := ψ) hψ (isSmooth_point_of_smoothPoints e)
  have := hft y
  have := hft y₁
  have hv : ∀ x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌,
      alg.app _ x = algebraVertex (algebraOf (alg.app _ x)) :=
    fun x => (algebraVertex_algebraOf _).symm
  have hF : ∀ (x : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌),
      alg.app _ ((dgPointsMap F).app _ x) = (dgPoints.algebra Y').app _ x := fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra F) (op ⦋0⦌)) x
  constructor
  · rintro ⟨y', a, φ, x, hφ, hx, rfl⟩
    obtain ⟨c, hc⟩ := InfinityCat.TwoCells.exists_homMk_eq
      (homMk (V := (truncation 2).obj (dgPoints Y : SSet.{u + 1})) e'.toTruncated ≫
        homMk (V := (truncation 2).obj (dgPoints Y : SSet.{u + 1})) a.toTruncated)
    obtain ⟨t⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff e' a c).2 hc.symm
    obtain ⟨φ', hφ'⟩ := exists_algebraEdge_eq ((c.map alg).ofEq (hv _)
      ((hF y'.1).trans (algebraVertex_algebraOf _).symm))
    obtain ⟨H, hH₀, hH₁⟩ := exists_path_of_compStruct (f := ψ) (g := φ) (h := φ')
      (Edge.CompStruct.mk (alg.app _ t.simplex)
        (((t.map alg).d₂).trans hψ.symm) (((t.map alg).d₀).trans hφ.symm)
        (((t.map alg).d₁).trans hφ'.symm))
    obtain ⟨x', hx', hp⟩ := (DG.AnnihilatesImageAt.of_smooth (algebraOf _).2 (algebraOf _).2
      (algebraOf _).2 (hqs y) (hqs y₁) hψf hψs hH₀ hH₁ hq
      hx.annihilatesImageAt).exists_annihilatesImage (algebraOf _).2 (algebraOf _).2 (hqs y)
    exact ⟨y', c, φ', x', hφ', hx', hp⟩
  rintro ⟨y', a, φ, x, hφ, hx, rfl⟩
  obtain ⟨U, χ, φ'', ⟨sq⟩, hχf, hχs, hpts⟩ := exists_smooth_square ψ hψf hψs φ
  -- the smooth point over the cobase change
  let alg' := dgPoints.algebra Y'
  have hl' : leftFibrations alg' := leftFibrations_dgPointsAlgebra Y'
  obtain ⟨l, hl₁, hlχ⟩ := leftFibrations.exists_lift_edge hl' y'.1 (algebraEdge χ).edge
    ((algebraEdge χ).src_eq.trans (algebraVertex_algebraOf _))
  obtain ⟨v, l, rfl, hlv⟩ : ∃ (v : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌) (l : Edge y'.1 v),
      algebraOf (alg'.app _ v) = U ∧ alg'.app _ l.edge = (algebraEdge χ).edge :=
    ⟨_, Edge.mk l hl₁ rfl, (congrArg algebraOf ((δ_naturality_apply alg' 0 l).trans
      ((congrArg ((DGAlgebra k).δ 0) hlχ).trans (algebraEdge χ).tgt_eq))), hlχ⟩
  have hvs : IsSmoothPoint Y' ((dgPoints.point Y').app _ v) := by
    refine DerivedGeometry.Prestack.IsSmoothPoint.of_isSmooth_edge hT
      (isSmoothPoint_of_mem_smoothPoints y') (l.map (dgPoints.point Y')) ?_
    refine (congrArg animatedAlgebras.IsSmooth (show Y'.proj.app _
      ((dgPoints.point Y').app _ l.edge) = (toAnimated k).app _ (algebraEdge χ).edge from
        l.edge.2.trans (congrArg ((toAnimated k).app _) hlv))).mpr ?_
    exact (isSmooth_toAnimated_morphismEdge_iff χ).2
      ⟨hχf, by rwa [mapZeroHomology_eq_zeroHomologyMap]⟩
  let y'' : (smoothPoints Y' : SSet.{u + 1}) _⦋0⦌ := ⟨v, mem_smoothPoints_of_isSmoothPoint hvs⟩
  -- its edge from `y₁`
  let l' := l.map (dgPointsMap F)
  obtain ⟨c, hc⟩ := InfinityCat.TwoCells.exists_homMk_eq
    (homMk (V := (truncation 2).obj (dgPoints Y : SSet.{u + 1})) a.toTruncated ≫
      homMk (V := (truncation 2).obj (dgPoints Y : SSet.{u + 1})) l'.toTruncated)
  obtain ⟨t⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff a l' c).2 hc.symm
  let cA : Edge (algebraVertex (algebraOf ((smoothPoints.algebra Y).app _ y)))
      (algebraVertex (algebraOf (alg'.app _ v))) :=
    (c.map alg).ofEq (hv _) ((hF v).trans (algebraVertex_algebraOf _).symm)
  have hcA : homMk (V := (truncation 2).obj (DGAlgebra k)) cA.toTruncated =
      homMk (algebraEdge (φ ≫ χ)).toTruncated := by
    have tA : Edge.CompStruct (algebraEdge φ) (algebraEdge χ) cA :=
      Edge.CompStruct.mk (alg.app _ t.simplex) (((t.map alg).d₂).trans hφ.symm)
        (((t.map alg).d₀).trans ((ConcreteCategory.congr_hom
          (NatTrans.congr_app (dgPointsMap_algebra F) (op ⦋1⦌)) l.edge).trans hlv))
        ((t.map alg).d₁)
    exact ((InfinityCat.TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨tA⟩).symm.trans
      (homMk_algebraEdge_comp φ χ)
  have hsq := (InfinityCat.TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨sq⟩
  obtain ⟨σ⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff (algebraEdge ψ) (algebraEdge φ'')
    cA).2 (hsq.trans hcA.symm)
  obtain ⟨τ, hτ₂, hτ₁, hτ⟩ := hl.exists_triangle e'.edge c.edge σ.simplex
    (e'.src_eq.trans c.src_eq.symm) (σ.d₂.trans hψ) σ.d₁
  let b : Edge y₁.1 ((dgPointsMap F).app _ v) :=
    Edge.mk ((dgPoints Y : SSet.{u + 1}).δ 0 τ)
      ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
        ((congrArg _ hτ₂).trans e'.tgt_eq))
      ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
        ((congrArg _ hτ₁).trans c.tgt_eq))
  have hb : (algebraEdge φ'').edge = alg.app _ b.edge :=
    σ.d₀.symm.trans ((congrArg ((DGAlgebra k).δ 0) hτ.symm).trans
      (δ_naturality_apply alg 0 τ).symm)
  obtain ⟨u⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff (algebraEdge (φ ≫ χ))
    (algebraEdge (𝟙 _)) (algebraEdge (ψ ≫ φ''))).2 (by
      rw [homMk_algebraEdge_id, ← homMk_algebraEdge_comp, ← homMk_algebraEdge_comp]
      exact (Category.comp_id _).trans (hsq.trans (homMk_algebraEdge_comp φ χ).symm).symm)
  obtain ⟨H, hH₀, hH₁⟩ := exists_path_of_compStruct u
  rw [Category.comp_id] at hH₀
  have := hft' y'
  have := hft' y''
  obtain ⟨q'', hq''⟩ := DG.AnnihilatesImageAt.exists_of_smooth_square (algebraOf _).2
    (algebraOf _).2 (algebraOf _).2 (hqs y) (hqs y₁) hψf hψs (algebraOf _).2 (hqs' y') (hqs' y'')
    hχf hχs hH₀ hH₁ hpts hq hx.annihilatesImageAt
  obtain ⟨x'', hx''⟩ := hq''.exists_annihilatesImage (algebraOf _).2 (algebraOf _).2 (hqs y₁)
  exact ⟨y'', b, φ'', x'', hb, hx''⟩

end DerivedGeometry.Prestack

end
