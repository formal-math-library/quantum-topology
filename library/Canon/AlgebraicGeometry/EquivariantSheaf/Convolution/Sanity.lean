/-
Tests for Fourier–Mukai transforms and convolution.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Convolution
import Canon.AlgebraicGeometry.EquivariantSheaf.Pushforward.Sanity
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.FreeKernel
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.AffineChart
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.FourierMukaiPoint
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.ConvolutionCoherent
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.PointVariety
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.DiagonalUnit
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.KernelComposition
import Canon.Lemmas.StatementNotions.EquivariantSheaf.TransformToModules

/-!
# Tests for Fourier–Mukai transforms and convolution

On smooth projective varieties both operations are those of the bounded derived categories of
coherent sheaves, with the right adjoint of the pullback as the pushforward.  The transform of a
convolution is the composite of the transforms, and convolution is associative.

For an affine `X` the transform by the kernel `O(w)` on `X × Y` sends `O(v)` to the functions on
`X × Y` with weights shifted by `v + w`, in degree zero only.  For affine `X`, `Y`, `Z` the
convolution of `O(a)` and `O(b)` is the functions on the triple product shifted by `a + b`.  For
the line with coordinate of weight one over a point these are one line in each weight from the
shift on.  On the projective line the transform of the free module on one chart has first
cohomology in the weights below the shift.  Between the varieties of Cautis and Kamnitzer both
operations keep the bounded derived categories of coherent sheaves, and the diagonal is the kernel
of the identity.
-/

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram.ConvolutionSanity

open CategoryTheory CategoryTheory.Linear Limits LaurentCoaction ProjectiveLine AffineChart

/-- A free module in degree zero. -/
abbrev freeObject {P : Type} [Preorder P] {X : GradedRingDiagram P} (A : X.Site) :
    DerivedCategory X.Modules :=
  (DerivedCategory.singleFunctor X.Modules 0).obj (RightModule.corep ℂ A)

section Composition

variable {ι κ : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] [LinearOrder κ] [Fintype κ]
  [Nonempty κ] {P R : Type} [Preorder P] [Preorder R]

/-- **The transform of a convolution is the composite of the transforms**, that of `P` first. -/
theorem nonempty_fourierMukai_convolution_iso (X : GradedRingDiagram {s : Finset ι // s.Nonempty})
    (Y : GradedRingDiagram {s : Finset κ // s.Nonempty}) (Z : GradedRingDiagram R)
    (P : DerivedCategory (X.prod Y).Modules) (Q : DerivedCategory (Y.prod Z).Modules) :
    Nonempty ((fourierMukai X Z).obj (((convolution X Y Z).obj Q).obj P) ≅
      (fourierMukai X Y).obj P ⋙ (fourierMukai Y Z).obj Q) :=
  ⟨fourierMukaiConvolutionObjIso X Y Z Q P⟩

/-- **Convolution is associative.** -/
theorem nonempty_convolution_convolution_iso (W : GradedRingDiagram P)
    (X : GradedRingDiagram {s : Finset ι // s.Nonempty})
    (Y : GradedRingDiagram {s : Finset κ // s.Nonempty}) (Z : GradedRingDiagram R)
    (K : DerivedCategory (W.prod X).Modules) (L : DerivedCategory (X.prod Y).Modules)
    (M : DerivedCategory (Y.prod Z).Modules) :
    Nonempty (((convolution W Y Z).obj M).obj (((convolution W X Y).obj L).obj K) ≅
      ((convolution W X Z).obj (((convolution X Y Z).obj M).obj L)).obj K) :=
  ⟨convolutionObjAssocIso W X Y Z M L K⟩

end Composition

section SmoothProjective

open FurtherTheory.EquivariantSheaf

variable {ι P R : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] [Preorder P] [Preorder R]

/-- **On smooth projective varieties** the transform is the functor `F ↦ π₂₊ (π₁⁺ F ⊗ K)` between
bounded derived categories of coherent sheaves, `π₂₊` being the right adjoint of `π₂⁺`. -/
theorem nonempty_transform_toModules_iso {X : GradedRingDiagram {s : Finset ι // s.Nonempty}}
    {Y : GradedRingDiagram R} [IsSmoothProjective X] [IsSmoothVariety Y]
    (K : BoundedDerived (X.prod Y)) : Nonempty (transform K ⋙ toModules Y ≅
      toModules X ⋙ (fourierMukai X Y).obj ((toModules (X.prod Y)).obj K)) :=
  ⟨transformToModules K⟩

/-- **On smooth projective varieties** convolution is that of kernels in bounded derived categories
of coherent sheaves. -/
theorem nonempty_convolve_toModules_iso {X : GradedRingDiagram P}
    {Y : GradedRingDiagram {s : Finset ι // s.Nonempty}} {Z : GradedRingDiagram R}
    [IsSmoothVariety X] [IsSmoothProjective Y] [IsSmoothVariety Z] (L : BoundedDerived (Y.prod Z)) :
    Nonempty (convolve L ⋙ toModules (X.prod Z) ≅
      toModules (X.prod Y) ⋙ (convolution X Y Z).obj ((toModules (Y.prod Z)).obj L)) :=
  ⟨convolveToModules L⟩

end SmoothProjective

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Unique ι]

section FourierMukai

variable (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram PUnit)
  (w v : ℤ)

/-- The transform of `O(v)` by the kernel `O(w)`. -/
abbrev transform : DerivedCategory Y.Modules :=
  ((fourierMukai X Y).obj
      (freeObject (⟨(chartPos {default}, PUnit.unit), w⟩ : (X.prod Y).Site))).obj
    (freeObject (⟨chartPos {default}, v⟩ : X.Site))

/-- It is the pushforward of `O(v + w)`. -/
def transformIso :
    transform X Y w v ≅ (derivedPushforwardSnd X Y).obj
      (freeObject (⟨(chartPos {default}, PUnit.unit), v + w⟩ : (X.prod Y).Site)) :=
  (derivedPushforwardSnd X Y).mapIso
    (((derivedTensor (X.prod Y)).mapIso (derivedPullbackFreeIso (Map.fst X Y)
        (⟨chartPos {default}, v⟩ : X.Site) (chartPos {default}, PUnit.unit)
        fun _ => ⟨fun h => ⟨h, le_rfl⟩, fun h => h.1⟩)).app _ ≪≫
      derivedTensorFreeIso (X := X.prod Y) _ v w)

/-- Its sections are the functions on the product, of the weight lowered by `v + w`. -/
theorem nonempty_transform_zero (e : ℤ) :
    Nonempty (((DerivedCategory.homologyFunctor Y.Modules 0).obj (transform X Y w v)).obj.obj
        ⟨PUnit.unit, e⟩ ≅
      ModuleCat.of ℂ ((X.prod Y).piece (chartPos {default}, PUnit.unit) (e - (v + w)))) :=
  ⟨(ObjectProperty.ι _ ⋙ (evaluation _ _).obj _).mapIso
      ((DerivedCategory.homologyFunctor Y.Modules 0).mapIso (transformIso X Y w v)) ≪≫
    homologyPushforwardSingleIso X Y _ ⟨PUnit.unit, e⟩ ≪≫
    LinearEquiv.toModuleIso
      { toFun := fun f => ⟨f.1, f.2.1⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun f => ⟨f.1, f.2, fun h => absurd le_rfl h⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }⟩

/-- It has no cohomology in other degrees. -/
theorem isZero_transform (n : ℤ) (hn : n ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor Y.Modules n).obj (transform X Y w v)) :=
  IsZero.of_iso (isZero_homology_single _ hn)
    ((DerivedCategory.homologyFunctor Y.Modules n).mapIso
      (transformIso X Y w v ≪≫ derivedPushforwardSingleIso X Y _))

end FourierMukai

section Convolution

variable (X : GradedRingDiagram PUnit) (Y : GradedRingDiagram {s : Finset ι // s.Nonempty})
  (Z : GradedRingDiagram PUnit) (a b : ℤ)

/-- The convolution of `O(a)` on `X × Y` and `O(b)` on `Y × Z`. -/
abbrev convolved : DerivedCategory (X.prod Z).Modules :=
  ((convolution X Y Z).obj
      (freeObject (⟨(chartPos {default}, PUnit.unit), b⟩ : (Y.prod Z).Site))).obj
    (freeObject (⟨(PUnit.unit, chartPos {default}), a⟩ : (X.prod Y).Site))

/-- It is the pushforward of `O(a + b)` on the triple product. -/
def convolvedIso :
    convolved X Y Z a b ≅ (derivedPushforwardSnd Y (X.prod Z)).obj
      (freeObject (⟨(chartPos {default}, (PUnit.unit, PUnit.unit)), a + b⟩ :
        (Y.prod (X.prod Z)).Site)) :=
  (derivedPushforwardSnd Y (X.prod Z)).mapIso
    (((derivedTensor (Y.prod (X.prod Z))).mapIso (derivedPullbackFreeIso (Map.proj₁₂ X Y Z)
        (⟨(PUnit.unit, chartPos {default}), a⟩ : (X.prod Y).Site)
        (chartPos {default}, (PUnit.unit, PUnit.unit))
        fun _ => ⟨fun h => ⟨h.2, le_rfl⟩, fun h => ⟨le_rfl, h.1⟩⟩)).app _ ≪≫
      ((derivedTensor (Y.prod (X.prod Z))).obj _).mapIso (derivedPullbackFreeIso (Map.proj₂₃ X Y Z)
        (⟨(chartPos {default}, PUnit.unit), b⟩ : (Y.prod Z).Site)
        (chartPos {default}, (PUnit.unit, PUnit.unit))
        fun _ => ⟨fun h => ⟨h.1, le_rfl⟩, fun h => ⟨h.1, le_rfl⟩⟩) ≪≫
      derivedTensorFreeIso (X := Y.prod (X.prod Z)) _ a b)

/-- Its sections are the functions on the triple product, of the weight lowered by `a + b`. -/
theorem nonempty_convolved_zero (e : ℤ) :
    Nonempty (((DerivedCategory.homologyFunctor (X.prod Z).Modules 0).obj
        (convolved X Y Z a b)).obj.obj ⟨(PUnit.unit, PUnit.unit), e⟩ ≅
      ModuleCat.of ℂ ((Y.prod (X.prod Z)).piece (chartPos {default}, (PUnit.unit, PUnit.unit))
        (e - (a + b)))) :=
  ⟨(ObjectProperty.ι _ ⋙ (evaluation _ _).obj _).mapIso
      ((DerivedCategory.homologyFunctor (X.prod Z).Modules 0).mapIso (convolvedIso X Y Z a b)) ≪≫
    homologyPushforwardSingleIso Y (X.prod Z) _ ⟨(PUnit.unit, PUnit.unit), e⟩ ≪≫
    LinearEquiv.toModuleIso
      { toFun := fun f => ⟨f.1, f.2.1⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun f => ⟨f.1, f.2, fun h => absurd le_rfl h⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }⟩

/-- It has no cohomology in other degrees. -/
theorem isZero_convolved (n : ℤ) (hn : n ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor (X.prod Z).Modules n).obj (convolved X Y Z a b)) :=
  IsZero.of_iso (isZero_homology_single _ hn)
    ((DerivedCategory.homologyFunctor (X.prod Z).Modules n).mapIso
      (convolvedIso X Y Z a b ≪≫ derivedPushforwardSingleIso Y (X.prod Z) _))

end Convolution

/-! ### The affine line -/

/-- On the line over a point `O(v)` goes to one line in each weight from `v + w` on. -/
theorem nontrivial_transform_affineLine_iff (w v e : ℤ) :
    Nontrivial (((DerivedCategory.homologyFunctor point.Modules 0).obj
      (transform affineLine point w v)).obj.obj ⟨PUnit.unit, e⟩) ↔ v + w ≤ e := by
  rw [(nonempty_transform_zero affineLine point w v e).some.toLinearEquiv.toEquiv.nontrivial_congr]
  exact (nontrivial_affineLine_prod_piece (toPoint affineLine) _
    (fun d hd f hf => eq_zero_of_mem_piece_point hd.ne hf) _).trans sub_nonneg

/-- Through the line between two points `O(a)` and `O(b)` give one line in each weight from
`a + b` on. -/
theorem nontrivial_convolved_affineLine_iff (a b e : ℤ) :
    Nontrivial (((DerivedCategory.homologyFunctor (point.prod point).Modules 0).obj
      (convolved point affineLine point a b)).obj.obj ⟨(PUnit.unit, PUnit.unit), e⟩) ↔
        a + b ≤ e := by
  rw [(nonempty_convolved_zero point affineLine point a b
    e).some.toLinearEquiv.toEquiv.nontrivial_congr]
  exact (nontrivial_affineLine_prod_piece (Map.lift (toPoint affineLine) (toPoint affineLine)) _
    (fun _ hd _ hf => prod_piece_eq_zero (U := (PUnit.unit, PUnit.unit))
      (fun d hd f hf => eq_zero_of_mem_piece_point hd.ne hf)
      (fun d hd f hf => eq_zero_of_mem_piece_point hd.ne hf) hd hf) _).trans sub_nonneg

/-! ### The projective line -/

/-- The chart around the fixed point `0`. -/
abbrev chartZero : {s : Finset (Fin 2) // s.Nonempty} := chartPos {0}

/-- **The transform is computed by the Čech complex**: on the line, `O(v)` of the chart around `0`
and the kernel `O(w)` there give first cohomology in weight `v + w - 1`, as the functions on the
overlap do not all extend. -/
theorem nontrivial_transform_projectiveLine_one (w v : ℤ) :
    Nontrivial (((DerivedCategory.homologyFunctor point.Modules 1).obj
      (((fourierMukai projectiveLine point).obj
          (freeObject (⟨(chartZero, PUnit.unit), w⟩ : (projectiveLine.prod point).Site))).obj
        (freeObject (⟨chartZero, v⟩ : projectiveLine.Site)))).obj.obj
      ⟨PUnit.unit, v + w - 1⟩) := by
  let M := RightModule.corep ℂ (⟨(chartZero, PUnit.unit), v + w⟩ : (projectiveLine.prod point).Site)
  let B : point.Site := ⟨PUnit.unit, v + w - 1⟩
  let e : ((fourierMukai projectiveLine point).obj
        (freeObject (⟨(chartZero, PUnit.unit), w⟩ : (projectiveLine.prod point).Site))).obj
        (freeObject (⟨chartZero, v⟩ : projectiveLine.Site)) ≅
      (derivedPushforwardSnd projectiveLine point).obj
        ((DerivedCategory.singleFunctor _ 0).obj M) :=
    (derivedPushforwardSnd projectiveLine point).mapIso
      (((derivedTensor (projectiveLine.prod point)).mapIso (derivedPullbackFreeIso
          (Map.fst projectiveLine point) (⟨chartZero, v⟩ : projectiveLine.Site)
          (chartZero, PUnit.unit) fun _ => ⟨fun h => ⟨h, le_rfl⟩, fun h => h.1⟩)).app _ ≪≫
        derivedTensorFreeIso (X := projectiveLine.prod point) _ v w)
  refine ((ObjectProperty.ι _ ⋙ (evaluation _ _).obj B).mapIso
    ((DerivedCategory.homologyFunctor point.Modules 1).mapIso e)).toLinearEquiv.toEquiv
      |>.nontrivial_congr.2 ?_
  refine not_subsingleton_iff_nontrivial.1 fun hsub => ?_
  have hsurj := (PushforwardSanity.subsingleton_pushCohomology_one (Fintype.card_fin 2) M B).1 hsub
  let u : {s : Finset (Fin 2) // s.Nonempty} := chartPos Finset.univ
  have hu : u = ⟨Finset.univ, Finset.univ_nonempty⟩ := chartPos_of_nonempty Finset.univ_nonempty
  let m : projectiveLine.ring u := AddMonoidAlgebra.single
    (⟨-1, by rw [hu]; exact ⟨fun h => absurd (Finset.mem_univ _) h,
      fun h => absurd (Finset.mem_univ _) h⟩⟩ : lineWeights u) (1 : ℂ)
  have hm : (Map.fst projectiveLine point).app (u, PUnit.unit) m ∈
      (projectiveLine.prod point).piece (u, PUnit.unit) (v + w - 1 - (v + w)) := by
    rw [show v + w - 1 - (v + w) = (-1 : ℤ) by ring]
    exact Map.app_mem_piece _ ((mem_piece _).2 (coneCoaction_single _ _ _))
  let f : M.obj.obj (siteAt projectiveLine point u B) :=
    (⟨_, hm, fun h => absurd ⟨chartPos_mono (Finset.singleton_nonempty 0) (Finset.subset_univ _),
      le_rfl⟩ h⟩ : (⟨(chartZero, PUnit.unit), v + w⟩ : (projectiveLine.prod point).Site) ⟶
        siteAt projectiveLine point u B)
  have hf : f ≠ 0 := fun h => by
    have h' := congrArg ((Map.lift (Map.id projectiveLine) (toPoint projectiveLine)).app u)
      (congrArg Subtype.val h)
    have h1 : ((Map.lift (Map.id projectiveLine) (toPoint projectiveLine)).app u)
        (m ⊗ₜ[ℂ] (1 : ℂ)) = m :=
      (Algebra.TensorProduct.lift_tmul _ _ (fun _ _ => Commute.all _ _) _ _).trans
        ((congrArg (m * ·) (map_one ((toPoint projectiveLine).app u))).trans (mul_one m))
    exact one_ne_zero (α := ℂ) (AddMonoidAlgebra.single_eq_zero.1
      ((h1.symm.trans h').trans (map_zero _)))
  obtain ⟨x, hx⟩ := (bijective_components
    (fun s : FinsetComplex.Simplex (Fin 2) 1 => (PushforwardSanity.chartSystem M).obj s.1) B).2
    fun s => fun hS => (show s.1 = Finset.univ from Finset.eq_univ_of_card s.1 (by simp [s.2])) ▸ f
  have hzero : Subsingleton ((evalAt B).obj
      (FinsetComplex.obj (PushforwardSanity.chartSystem M) 0)) := by
    refine ⟨fun y z => (bijective_components _ _).1 (funext fun ⟨s, hs⟩ => ?_)⟩
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hs
    refine funext fun hS => Subtype.ext ?_
    have hzero : ∀ g : (⟨(chartZero, PUnit.unit), v + w⟩ : (projectiveLine.prod point).Site) ⟶
        siteAt projectiveLine point (chartPos {i}) B, g.1 = 0 := fun g => by
      by_cases hi : i = 0
      · subst hi
        exact prod_piece_eq_zero (U := (chartPos {0}, PUnit.unit))
          (fun d hd a ha => eq_zero_of_notMem (M := lineWeights (chartPos {0})) (fun hd' => by
            have := hd'.1 (by rw [chartPos_of_nonempty (Finset.singleton_nonempty _)]; decide)
            omega) ha)
          (fun d hd a ha => eq_zero_of_mem_piece_point hd.ne ha)
          (by show v + w - 1 - (v + w) < 0; omega)
          g.2.1
      · refine g.2.2 fun h => hi ?_
        have h' := h.1
        change chartPos ({0} : Finset (Fin 2)) ≤ chartPos {i} at h'
        rw [chartPos_of_nonempty (Finset.singleton_nonempty _),
          chartPos_of_nonempty (Finset.singleton_nonempty _)] at h'
        exact (Finset.mem_singleton.1 (h' (Finset.mem_singleton_self _))).symm
    exact (hzero _).trans (hzero _).symm
  obtain ⟨y, hy⟩ := hsurj x
  rw [Subsingleton.elim y 0, map_zero] at hy
  have hx' := congrFun (congrFun hx ⟨Finset.univ, rfl⟩) ⟨Finset.univ_nonempty⟩
  simp only [← hy, map_zero] at hx'
  exact hf hx'.symm

/-! ### The varieties of Cautis and Kamnitzer -/

section ChartDiagrams

open CautisKamnitzer

variable {N a b c : ℕ} (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) (d : ℤ) (w : Fin 2 → ℤ)
  [LinearOrder (Fin b → Fin 2)]

/-- Bounded coherent kernels give functors of bounded derived categories of coherent sheaves. -/
theorem fourierMukai_mem_boundedCoherent
    (K : BoundedCoherentDerived ((chartDiagram hb d w).prod (chartDiagram hc d w)))
    (A : BoundedCoherentDerived (chartDiagram hb d w)) :
    isBoundedCoherent (chartDiagram hc d w)
      (((fourierMukai (chartDiagram hb d w) (chartDiagram hc d w)).obj K.obj).obj A.obj) :=
  isBoundedCoherent_fourierMukai hb d w (isPolynomialLocalization_chartDiagram hc d w)
    K.property A.property

/-- The convolution of bounded coherent kernels is a bounded coherent kernel. -/
theorem convolution_mem_boundedCoherent
    (L : BoundedCoherentDerived ((chartDiagram ha d w).prod (chartDiagram hb d w)))
    (K : BoundedCoherentDerived ((chartDiagram hb d w).prod (chartDiagram hc d w))) :
    isBoundedCoherent ((chartDiagram ha d w).prod (chartDiagram hc d w))
      (((convolution (chartDiagram ha d w) (chartDiagram hb d w) (chartDiagram hc d w)).obj
        K.obj).obj L.obj) :=
  isBoundedCoherent_convolution hb d w (isPolynomialLocalization_chartDiagram ha d w)
    (isPolynomialLocalization_chartDiagram hc d w) K.property L.property

/-- **The diagonal is the kernel of the identity functor.** -/
theorem nonempty_fourierMukai_diagonalSheaf_iso :
    Nonempty ((isBoundedCoherent (chartDiagram hb d w)).ι ⋙
        (fourierMukai (chartDiagram hb d w) (chartDiagram hb d w)).obj
          ((DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf hb d w)) ≅
      (isBoundedCoherent (chartDiagram hb d w)).ι) :=
  ⟨fourierMukaiDiagonalSheafIso hb d w⟩

end ChartDiagrams

/-- On a point the structure line is the kernel of the identity functor. -/
theorem nonempty_fourierMukai_pointLikeLine_iso (X : GradedRingDiagram {s : Finset ι // s.Nonempty})
    [IsPointLike X] :
    Nonempty ((fourierMukai X X).obj ((DerivedCategory.singleFunctor (X.prod X).Modules 0).obj
      (pointLikeLine (X.prod X) 0)) ≅ 𝟭 _) :=
  ⟨fourierMukaiIdentityIso X (Iso.refl _)⟩

end AlgebraicGeometry.GradedRingDiagram.ConvolutionSanity

end
