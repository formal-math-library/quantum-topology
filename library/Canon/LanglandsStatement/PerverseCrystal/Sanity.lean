import Canon.LanglandsStatement.PerverseCrystal
import Canon.DerivedGeometry.QCoh.Sanity
import Canon.Lemmas.LanglandsTheory.PerverseShift
import Canon.Lemmas.LanglandsStatement.GrassmannianValueFixtures
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.AffinePerverse
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Charts
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Copies
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.CuspidalCubic
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.DeltaCrystal
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.DisjointUnion
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.FreeLines
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.LineExtension
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.PerverseDegree
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.PolynomialMaps
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.RationalPoints
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Restrictions
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.SpacePoints
import Canon.MainEquivalence.AddedAutomorphisms
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Tests of perverse crystals

* A prestack without points has one crystal, which is perverse, vanishes everywhere and is not
  simple; a simple perverse crystal is not zero.
* An ordinary algebra is smooth and integral of dimension `d` when it is a smooth domain of that
  dimension: the cuspidal cubic is not.  The condition is invariant under quasi-isomorphism.
* A polynomial map of affine spaces is a chart exactly when its fibres are finite: `x ↦ x²` is one
  and `(x, y) ↦ (x, xy)` is none.
* Further automorphisms of the points do not change the charts: over the classifying prestack of a
  group the point is a chart and the line is none.
* On affine `n`-space the shift `O[l]` is coconnective exactly for `l ≤ -n` and perverse exactly for
  `l = -n`.
* On affine space only the zero crystals are supported nowhere.
* The shifted structure crystal of a union of components is supported in a set exactly when the set
  has all its rational points.  It is the delta crystal at `b` exactly when the shift is zero and
  `b` is the only rational point: so affine `n`-space has one among them only for `n = 0`.
* Affine `n`-space has a delta crystal at the origin.  It is perverse, and its module on affine
  space has homology in degree `-n` alone.
* On affine `n`-space a crystal is coconnective exactly when its module has no homology in degrees
  above `-n`, and perverse exactly when it has homology in degree `-n` alone.  The coconnective
  crystals are the coconnective part of a t-structure.
* On the line the delta crystal and `O[-1]` are simple perverse crystals, and an extension of the
  two is indecomposable and not simple.
* On the point a crystal is perverse exactly when its cohomology is in degree zero, and the simple
  perverse crystals and the delta crystals are the lines.
* On a disjoint union a crystal is perverse exactly when its restrictions to the parts are, whatever
  their dimensions.
* On a union of closed parts, like an ind-scheme, a crystal is coconnective exactly when its
  restrictions to the parts are.  On infinite affine space no shift of `O` is coconnective.
* A crystal is supported in a set exactly when its restriction to the complement is supported
  nowhere.
* On a gerbe with a section the coconnective crystals and the delta crystals are those whose
  pullbacks along the section are.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry MonoidalCategory

namespace LanglandsStatement.PerverseCrystalSanity

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] (X : ClassicalPrestack k)

/-- The crystals on `X`. -/
abbrev Crystal : Type (u + 1) := (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌

/-- The value of a perverse crystal at a smooth chart of dimension `d` has no cohomology below
degree `d`: homology of degree `n` vanishes for `n > -d`. -/
theorem valueVanishes_of_isPerverse {F : Crystal X} (hF : IsPerverse X F) {d : ℕ}
    {y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : IsSmoothQuasiFiniteChart X d y) {n : ℤ} (hn : -(d : ℤ) < n) :
    ValueVanishes X F y n :=
  hF.2 d y hy n hn

/-- At a rational point cohomology of a coconnective crystal starts in degree zero. -/
theorem valueVanishes_point {F : Crystal X} (hF : F ∈ perverseCoconnective X)
    {y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : IsSmoothQuasiFiniteChart X 0 y) : ValueVanishes X F y 1 :=
  hF 0 y hy 1 (by simp [excludedDegrees])

/-- A crystal whose value at a curve has homology in degree zero, like the unshifted structure
crystal, is not perverse. -/
theorem not_isPerverse_of_curve {F : Crystal X}
    {y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : IsSmoothQuasiFiniteChart X 1 y) (hF : ¬ ValueVanishes X F y 0) : ¬ IsPerverse X F :=
  fun h => hF (h.2 1 y hy 0 (by simp [excludedDegrees]))

/-- A larger set supports more. -/
theorem IsSupportedIn.mono {F : Crystal X} {Z Z' : Set X.obj} (h : IsSupportedIn X F Z)
    (hZ : Z ⊆ Z') : IsSupportedIn X F Z' :=
  fun d y hy hd => h d y hy fun b hbZ hb => hd b (hZ hbZ) hb

/-- A crystal supported nowhere is coconnective: all its values vanish. -/
theorem IsSupportedIn.empty_mem {F : Crystal X} (h : IsSupportedIn X F ∅) :
    F ∈ perverseCoconnective X :=
  fun d y hy n _ => h d y hy (fun _ hb => hb.elim) n

omit [IsAlgClosed k] in
/-- On a prestack without points each level of the crystals has at most one simplex. -/
theorem subsingleton_crystals (hX : ∀ n, IsEmpty (X.deRham.points _⦋n⦌)) (d : SimplexCategoryᵒᵖ) :
    Subsingleton ((Prestack.QCoh X.deRham : SSet.{u + 1}).obj d) := by
  have hK : ∀ e, IsEmpty ((Prestack.dgPoints X.deRham : SSet.{u + 1}).obj e) := fun e =>
    ⟨fun x => (hX e.unop.len).false x.1.1⟩
  refine ⟨fun x y => Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))⟩
  · apply SSet.yonedaEquiv.symm.injective
    apply MonoidalClosed.uncurry_injective
    ext e z
    exact (hK e).elim z.1
  · have h : ∀ w : (Prestack.QCoh X.deRham : SSet.{u + 1}).obj d,
        (Prestack.qcohProj X.deRham).app d w.1 =
          (SSet.const (InfinityCat.NFin.pt 1)).app d w :=
      fun w => ConcreteCategory.congr_hom
        (NatTrans.congr_app (InfinityCat.fibre_ι_comp (Prestack.qcohProj X.deRham) _) d) w
    have := (h x).trans (h y).symm
    exact this

/-- On a prestack without points there is exactly one crystal; it is perverse and supported
nowhere. -/
theorem isPerverse_of_isEmpty (hX : ∀ n, IsEmpty (X.deRham.points _⦋n⦌)) :
    ∃ F : Crystal X, (∀ G, G = F) ∧ IsPerverse X F ∧ IsSupportedIn X F ∅ := by
  have := subsingleton_crystals X hX
  obtain ⟨w, hw, -⟩ := DerivedGeometry.QCohSanity.existsUnique_vertex_of_isEmpty X.deRham hX
    (InfinityCat.NFin.pt.{u + 1} 1)
  let F : Crystal X := ⟨w, (DerivedGeometry.QCohSanity.mem_QCoh_iff _ w).2 hw⟩
  have hc : ∀ d y, ¬ IsSmoothQuasiFiniteChart X d y := fun d y _ => (hX 0).false y.1.1
  refine ⟨F, fun G => Subsingleton.elim _ _, ⟨fun G _ G' _ => ?_, fun d y hy => absurd hy (hc d y)⟩,
    fun d y hy => absurd hy (hc d y)⟩
  let C : SSet.{u + 1} := (Prestack.QCoh X.deRham : SSet.{u + 1})
  let v : (d : SimplexCategoryᵒᵖ) → C.obj d := fun d =>
    C.map (SimplexCategory.const d.unop (SimplexCategory.mk 0) 0).op F
  let t : C ⟶ nerve (Discrete PUnit.{u + 2}) :=
    { app := fun d => ↾fun _ => (Functor.const _).obj ⟨PUnit.unit⟩ }
  have : IsIso t := by
    have : ∀ d, IsIso (t.app d) := fun d => (isIso_iff_bijective _).2
      ⟨fun a b _ => Subsingleton.elim a b,
        fun b => ⟨v d, ComposableArrows.ext (fun _ => Subsingleton.elim _ _)
          (by intros; exact Subsingleton.elim _ _)⟩⟩
    exact NatIso.isIso_of_isIso_app _
  let Φ := Cat.equivOfIso (SSet.hoFunctor.mapIso (asIso t) ≪≫
    nerveFunctorCompHoFunctorIso.app (Cat.of (Discrete PUnit.{u + 2})))
  exact ⟨fun f g => Φ.functor.map_injective
    (Discrete.instSubsingletonDiscreteHom _ _ |>.elim _ _)⟩

/-- A simple perverse crystal is perverse and not zero. -/
theorem isSimplePerverse_ne_zero {F : Crystal X} (hF : IsSimplePerverse X F) :
    IsPerverse X F ∧ ¬ IsZeroVertex _ F :=
  ⟨hF.1, (hF.2 F hF.1 (𝟙 _) fun _ _ f g e => by simpa using e).1 inferInstance⟩

/-! ### Affine spaces -/

section AffineSpace

variable (n : ℕ)

/-- The degrees excluded at a curve contain zero and not minus one. -/
theorem excludedDegrees_curve : (0 : ℤ) ∈ excludedDegrees 1 ∧ (-1 : ℤ) ∉ excludedDegrees 1 := by
  simp [excludedDegrees]

omit [CharZero k] [IsAlgClosed k] in
/-- The polynomial algebra in `n` variables is smooth and integral of dimension `n`. -/
theorem isSmoothIntegral_polynomial :
    IsSmoothIntegralOfDimension (CommDGAlgCat.ofAlgebra k (MvPolynomial (Fin n) k)) n := by
  let e := CommDGAlgCat.zeroHomologyOfAlgebraEquiv k (MvPolynomial (Fin n) k)
  refine ⟨fun m hm => CommDGAlgCat.subsingleton_homologyModule_ofAlgebra k _ hm, ?_,
    e.toMulEquiv.isDomain, ?_⟩
  · have : Algebra.Smooth k (MvPolynomial (Fin n) k) := {}
    exact Algebra.Smooth.of_equiv e.symm
  · rw [ringKrullDim_eq_of_ringEquiv e.toRingEquiv, MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin]

omit [CharZero k] [IsAlgClosed k] in
/-- A product of two lines is not integral. -/
theorem not_isSmoothIntegral_pair :
    ¬ IsSmoothIntegralOfDimension (CommDGAlgCat.ofAlgebra k (k × k)) 0 := fun h => by
  have := h.isDomain
  have := (CommDGAlgCat.zeroHomologyOfAlgebraEquiv k (k × k)).symm.toMulEquiv.isDomain
  exact one_ne_zero (α := k) (congrArg Prod.fst ((mul_eq_zero.1
    (show ((1, 0) : k × k) * (0, 1) = 0 by ext <;> simp)).resolve_right fun h =>
      one_ne_zero (α := k) (congrArg Prod.snd h)))

omit [CharZero k] [IsAlgClosed k] in
/-- `k` extended by `k` in degree one is not discrete, so not a variety. -/
theorem not_isSmoothIntegral_squareZero :
    ¬ IsSmoothIntegralOfDimension (squareZeroShift k k k 1) 0 :=
  fun h => not_subsingleton_homologyModule_squareZeroShift k (h.discrete 1 one_ne_zero)

omit [CharZero k] in
/-- The identity of affine `n`-space is a chart of dimension `n`. -/
theorem isChart_affineSpace :
    IsSmoothQuasiFiniteChart (affineSpacePrestack k n) n (affineSpaceChart k n) := by
  refine ⟨isSmoothIntegral_polynomial n, fun b _ => ?_⟩
  refine @Finite.of_subsingleton _ ⟨?_⟩
  rintro ⟨f, φ, rfl⟩ ⟨g, ψ, rfl⟩
  refine Subtype.ext ((?_ : _ = b.2).trans (?_ : _ = b.2).symm)
  · exact (Category.id_comp _).symm.trans φ.2
  · exact (Category.id_comp _).symm.trans ψ.2

omit [CharZero k] in
/-- It is a chart of that dimension only. -/
theorem not_isChart_affineSpace :
    ¬ IsSmoothQuasiFiniteChart (affineSpacePrestack k n) (n + 1) (affineSpaceChart k n) :=
  fun h => by
    have := h.1.dimension.symm.trans (isChart_affineSpace n).1.dimension
    norm_cast at this
    omega

/-- A chart has a rational point. -/
theorem exists_rationalPoint_chart {d : ℕ}
    {y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌} (hy : IsSmoothQuasiFiniteChart X d y) :
    ∃ b : X.obj, Nonempty (X.p.obj b ≅ CommAlgCat.of k k) ∧ Nonempty (deRhamPointObject X y ⟶ b) :=
  have := hy.1.isDomain
  have := hy.1.smooth
  exists_rational_hom X y

/-- Every crystal is supported in a set that has all rational points up to isomorphism. -/
theorem isSupportedIn_of_forall (F : Crystal X) {Z : Set X.obj}
    (hZ : ∀ b, Nonempty (X.p.obj b ≅ CommAlgCat.of k k) → ∃ c ∈ Z, Nonempty (b ≅ c)) :
    IsSupportedIn X F Z := fun d y hy h => by
  obtain ⟨b, ⟨e⟩, ⟨φ⟩⟩ := exists_rationalPoint_chart X hy
  obtain ⟨c, hc, ⟨i⟩⟩ := hZ b ⟨e⟩
  exact ((h c hc ⟨X.p.mapIso i.symm ≪≫ e⟩).false (φ ≫ i.hom)).elim

/-- In particular in the set of all points. -/
theorem isSupportedIn_univ (F : Crystal X) : IsSupportedIn X F Set.univ :=
  isSupportedIn_of_forall X F fun b _ => ⟨b, trivial, ⟨Iso.refl b⟩⟩

/-- The structure crystal has homology in degree zero at every chart and none elsewhere. -/
theorem valueVanishes_structureSheaf_iff {d : ℕ}
    {y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌} (hy : IsSmoothQuasiFiniteChart X d y)
    (m : ℤ) : ValueVanishes X (Prestack.structureSheaf X.deRham) y m ↔ m ≠ 0 := by
  have := hy.1.isDomain
  unfold ValueVanishes
  rw [Prestack.tupleOf_sectionValue_structureSheaf]
  refine ⟨fun h hm => ?_, fun hm a => ?_⟩
  · subst hm
    exact not_unit_homologyVanishes _ (h (0 : Fin 1))
  · have := hy.1.discrete m hm
    exact unit_homologyVanishes _

/-- The unshifted structure crystal of affine space of positive dimension is not coconnective. -/
theorem structureSheaf_notMem_coconnective :
    Prestack.structureSheaf (affineSpacePrestack k (n + 1)).deRham ∉
      perverseCoconnective (affineSpacePrestack k (n + 1)) := fun h =>
  (valueVanishes_structureSheaf_iff _ (isChart_affineSpace (n + 1)) 0).1
    (h _ _ (isChart_affineSpace (n + 1)) 0 (by simp [excludedDegrees]; omega)) rfl

/-- So it is not perverse. -/
theorem structureSheaf_not_isPerverse :
    ¬ IsPerverse (affineSpacePrestack k (n + 1))
      (Prestack.structureSheaf (affineSpacePrestack k (n + 1)).deRham) :=
  fun h => structureSheaf_notMem_coconnective n h.2

/-- Every chart of the point has dimension zero. -/
theorem dimension_chart_point {d : ℕ}
    {y : (Prestack.dgPoints (affineSpacePrestack k 0).deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : IsSmoothQuasiFiniteChart (affineSpacePrestack k 0) d y) : d = 0 := by
  have := hy.1.isDomain
  have := hy.1.smooth
  exact_mod_cast hy.1.dimension.symm.trans (ringKrullDim_eq_zero_of_finite_points hy.2)

/-- On the point the structure crystal is coconnective. -/
theorem structureSheaf_point_mem :
    Prestack.structureSheaf (affineSpacePrestack k 0).deRham ∈
      perverseCoconnective (affineSpacePrestack k 0) := fun d y hy m hm => by
  obtain rfl := dimension_chart_point hy
  refine (valueVanishes_structureSheaf_iff _ hy m).2 ?_
  simp [excludedDegrees] at hm
  omega

/-- The structure crystal is not supported in the empty set. -/
theorem structureSheaf_not_isSupportedIn_empty :
    ¬ IsSupportedIn (affineSpacePrestack k n)
      (Prestack.structureSheaf (affineSpacePrestack k n).deRham) ∅ := fun h =>
  (valueVanishes_structureSheaf_iff _ (isChart_affineSpace n) 0).1
    (h _ _ (isChart_affineSpace n) (fun _ hb => hb.elim) 0) rfl

end AffineSpace

/-! ### Varieties and charts -/

section Varieties

variable (k : Type u) [Field k]

/-- For an ordinary algebra, in degree zero, the condition says that it is a smooth domain of the
given dimension. -/
theorem isSmoothIntegral_ofAlgebra_iff (R : Type u) [CommRing R] [Algebra k R] (d : ℕ) :
    IsSmoothIntegralOfDimension (CommDGAlgCat.ofAlgebra k R) d ↔
      Algebra.Smooth k R ∧ IsDomain R ∧ ringKrullDim R = d := by
  let e := CommDGAlgCat.zeroHomologyOfAlgebraEquiv k R
  refine ⟨fun ⟨_, hs, hD, hd⟩ => ⟨.of_equiv e, e.symm.toMulEquiv.isDomain, ?_⟩,
    fun ⟨hs, hD, hd⟩ => ⟨fun m hm => CommDGAlgCat.subsingleton_homologyModule_ofAlgebra k _ hm,
      .of_equiv e.symm, e.toMulEquiv.isDomain, ?_⟩⟩
  · rw [← ringKrullDim_eq_of_ringEquiv e.toRingEquiv, hd]
  · rw [ringKrullDim_eq_of_ringEquiv e.toRingEquiv, hd]

variable {k} in
/-- **The condition is one on homology**: it holds for both or none of two algebras joined by a
quasi-isomorphism. -/
theorem isSmoothIntegral_iff_of_quasiIso {A B : CommDGAlgCat.{u} k} {f : A ⟶ B}
    (hf : IsHomologyBijective f) (d : ℕ) :
    IsSmoothIntegralOfDimension A d ↔ IsSmoothIntegralOfDimension B d := by
  let e := AlgEquiv.ofBijective (CommDGAlgCat.zeroHomologyMap f)
    (CommDGAlgCat.bijective_zeroHomologyMap_of_isHomologyBijective hf)
  have h (n : ℤ) := (Equiv.ofBijective _
    (CommDGAlgCat.bijective_homologyModuleMap_of_isHomologyBijective hf n)).subsingleton_congr
  exact ⟨fun ⟨h₁, _, _, h₄⟩ => ⟨fun n hn => (h n).1 (h₁ n hn), .of_equiv e,
      e.symm.toMulEquiv.isDomain, (ringKrullDim_eq_of_ringEquiv e.toRingEquiv).symm.trans h₄⟩,
    fun ⟨h₁, _, _, h₄⟩ => ⟨fun n hn => (h n).2 (h₁ n hn), .of_equiv e.symm,
      e.toMulEquiv.isDomain, (ringKrullDim_eq_of_ringEquiv e.toRingEquiv).trans h₄⟩⟩

/-- So it can be read off from semifree resolutions: that of an ordinary algebra `R` is smooth and
integral of dimension `d` exactly when `R` is a smooth domain of that dimension. -/
theorem isSmoothIntegral_resolution_iff [CharZero k] (R : Type u) [CommRing R] [Algebra k R]
    (d : ℕ) : IsSmoothIntegralOfDimension (semifreeResolution (CommDGAlgCat.ofAlgebra k R)) d ↔
      Algebra.Smooth k R ∧ IsDomain R ∧ ringKrullDim R = d :=
  (isSmoothIntegral_iff_of_quasiIso (isHomologyBijective_of_surjective _
    (surjective_resolutionProj _ fun _ hi _ h => CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hi.ne h)
    (resolutionProj_exists_primitive _)) d).trans (isSmoothIntegral_ofAlgebra_iff k R d)

/-- The cuspidal cubic is an integral curve of finite type, but not smooth. -/
theorem not_isSmoothIntegral_cuspidalCubic :
    Algebra.FiniteType k (CuspidalCubic.functions k) ∧ IsDomain (CuspidalCubic.functions k) ∧
      ringKrullDim (CuspidalCubic.functions k) = 1 ∧
      ¬ IsSmoothIntegralOfDimension (CommDGAlgCat.ofAlgebra k (CuspidalCubic.functions k)) 1 :=
  ⟨CuspidalCubic.finiteType k, inferInstance, CuspidalCubic.ringKrullDim_functions k, fun h =>
    have := ((isSmoothIntegral_ofAlgebra_iff k _ _).1 h).1
    CuspidalCubic.not_formallySmooth k inferInstance⟩

variable {k} [CharZero k] [IsAlgClosed k]

/-- A polynomial map of affine spaces is a chart exactly when every system of equations `F = v` has
finitely many solutions. -/
theorem isChart_polynomial_iff {m n : ℕ} (F : Fin n → MvPolynomial (Fin m) k) :
    IsSmoothQuasiFiniteChart (affineSpacePrestack k n) m (polynomialChart F) ↔
      ∀ v : Fin n → k, {w | ∀ i, MvPolynomial.eval w (F i) = v i}.Finite :=
  (and_iff_right (isSmoothIntegral_polynomial m)).trans (finite_fibres_iff F)

/-- Example: squaring is a chart of the line, and not injective. -/
theorem isChart_square :
    IsSmoothQuasiFiniteChart (affineSpacePrestack k 1) 1
        (polynomialChart fun _ : Fin 1 => (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) k)) ∧
      ¬ Function.Injective fun w : Fin 1 → k =>
        MvPolynomial.eval w (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) k) := by
  refine ⟨⟨isSmoothIntegral_polynomial 1, (finite_fibres_iff _).2 fun v => ?_⟩, fun h => ?_⟩
  · obtain h | ⟨s, hs⟩ := (solutions _ v).eq_empty_or_nonempty
    · exact h ▸ Set.finite_empty
    refine (Set.toFinite {s, -s}).subset fun w hw => ?_
    have h2 : w 0 ^ 2 = s 0 ^ 2 := by simpa using (hw 0).trans (hs 0).symm
    refine (sq_eq_sq_iff_eq_or_eq_neg.1 h2).imp (fun h => ?_) fun h => ?_ <;>
      exact funext fun i => by rw [Subsingleton.elim i 0, h]; try rfl
  · exact one_ne_zero (self_eq_neg.1 (congrFun (@h 1 (-1) (by simp)) 0))

/-- The map `(x, y) ↦ (x, xy)` of the plane is no chart: it contracts a line. -/
theorem not_isChart_blowup :
    ¬ IsSmoothQuasiFiniteChart (affineSpacePrestack k 2) 2
      (polynomialChart ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) k),
        MvPolynomial.X 0 * MvPolynomial.X 1]) := fun h => by
  refine Set.infinite_of_injective_forall_mem (f := fun c : k => ![0, c])
    (fun _ _ hc => congrFun hc 1) (fun c => ?_) ((finite_fibres_iff _).1 h.2 0)
  intro i
  fin_cases i <;> simp

omit [CharZero k] in
open ClassicalPrestack in
/-- Further automorphisms of the points do not change the charts. -/
theorem isChart_withAutomorphisms_iff {X : ClassicalPrestack k} (N : X.obj ⥤ GrpCat.{u}) (d : ℕ)
    (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) :
    IsSmoothQuasiFiniteChart (withAutomorphisms N) d
        ((Prestack.dgPointsMap (deRhamMap (toWithAutomorphisms N))).app _ y) ↔
      IsSmoothQuasiFiniteChart X d y := by
  let a := deRhamPointObject X y
  let e (b : (withAutomorphisms N).obj) : {f : X.p.obj a ⟶ X.p.obj b.point //
      ∃ φ : (toWithAutomorphisms N).obj a ⟶ b, (withAutomorphisms N).p.map φ = f} ≃
        {f : X.p.obj a ⟶ X.p.obj b.point // ∃ φ : a ⟶ b.point, X.p.map φ = f} :=
    Equiv.subtypeEquivRight fun _ => ⟨fun ⟨φ, h⟩ => ⟨φ.point, h⟩, fun ⟨φ, h⟩ => ⟨⟨φ, 1⟩, h⟩⟩
  exact and_congr_right fun _ => ⟨fun h b hb => (e ⟨b⟩).finite_iff.1 (h ⟨b⟩ hb),
    fun h b hb => (e b).finite_iff.2 (h b.point hb)⟩

open ClassicalPrestack in
/-- Example: over the classifying prestack of a group, a point with further automorphisms, the
constant map from affine `m`-space is a chart exactly for `m = 0`. -/
theorem isChart_classifying_iff (G : Type u) [Group G] (m : ℕ) :
    IsSmoothQuasiFiniteChart
        (withAutomorphisms ((Functor.const (affineSpacePrestack k 0).obj).obj (GrpCat.of G))) m
        ((Prestack.dgPointsMap (deRhamMap (toWithAutomorphisms _))).app _
          (polynomialChart (m := m) ![])) ↔ m = 0 := by
  rw [isChart_withAutomorphisms_iff, isChart_polynomial_iff]
  refine ⟨fun h => by_contra fun hm => ?_, fun h v => ?_⟩
  · have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
    exact Set.infinite_univ ((h ![]).subset fun w _ i => i.elim0)
  · subst h
    exact Set.toFinite _

/-- A chart of affine `n`-space has dimension at most `n`. -/
theorem dimension_chart_affineSpace {n d : ℕ}
    {y : (Prestack.dgPoints (affineSpacePrestack k n).deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : IsSmoothQuasiFiniteChart (affineSpacePrestack k n) d y) : d ≤ n :=
  LanglandsTheory.dimension_le_of_chart_affineSpace hy

end Varieties

/-! ### Shifts and supports -/

section Supports

/-- The shift `O[l]` of the structure crystal has homology in degree `l` at every chart and none
elsewhere. -/
theorem valueVanishes_freeSheaf_iff (X : ClassicalPrestack k) {d : ℕ}
    {y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌} (hy : IsSmoothQuasiFiniteChart X d y)
    (l m : ℤ) : ValueVanishes X (Prestack.freeSheaf X.deRham l) y m ↔ m ≠ l := by
  have := hy.1.isDomain
  exact Prestack.homologyVanishes_freeSheaf_iff _ l hy.1.discrete m

/-- On affine `n`-space `O[l]` is coconnective exactly for `l ≤ -n`. -/
theorem freeSheaf_mem_coconnective_iff (n : ℕ) (l : ℤ) :
    Prestack.freeSheaf (affineSpacePrestack k n).deRham l ∈
      perverseCoconnective (affineSpacePrestack k n) ↔ l ≤ -n :=
  LanglandsTheory.mem_perverseCoconnective_iff_of_degree fun _ _ hy m =>
    valueVanishes_freeSheaf_iff _ hy l m

/-- And it can be perverse only for `l = -n`. -/
theorem eq_neg_of_isPerverse_freeSheaf {n : ℕ} {l : ℤ} (h : IsPerverse (affineSpacePrestack k n)
    (Prestack.freeSheaf (affineSpacePrestack k n).deRham l)) : l = -n :=
  by_contra fun hl => (valueVanishes_freeSheaf_iff _ (isChart_affineSpace n) l l).1
    (isPerverse_affineSpace_iff.1 h l hl) rfl

/-- **On affine `n`-space `O[l]` is perverse exactly for `l = -n`.** -/
theorem freeSheaf_isPerverse_iff (n : ℕ) (l : ℤ) : IsPerverse (affineSpacePrestack k n)
    (Prestack.freeSheaf (affineSpacePrestack k n).deRham l) ↔ l = -n :=
  ⟨eq_neg_of_isPerverse_freeSheaf, fun h => isPerverse_affineSpace_iff.2 fun m hm =>
    (valueVanishes_freeSheaf_iff _ (isChart_affineSpace n) l m).2 (by omega)⟩

/-- A crystal supported in `Z` vanishes at every rational point that is not isomorphic to a point of
`Z`. -/
theorem valueVanishes_of_isSupportedIn {F : Crystal X} {Z : Set X.obj} (h : IsSupportedIn X F Z)
    {b : X.obj} (hb : ∀ c ∈ Z, IsEmpty (b ≅ c)) {d : ℕ}
    {y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌} (hy : IsSmoothQuasiFiniteChart X d y)
    (j : deRhamPointObject X y ≅ b) (hk : Nonempty (X.p.obj b ≅ CommAlgCat.of k k)) (n : ℤ) :
    ValueVanishes X F y n :=
  h d y hy (fun c hc hck => ⟨fun φ =>
    have := isIso_of_rational X ⟨X.p.mapIso j ≪≫ hk.some⟩ hck φ
    (hb c hc).false (j.symm ≪≫ asIso φ)⟩) n

/-- A zero crystal is supported in every set. -/
theorem isSupportedIn_of_isZeroVertex {F : Crystal X}
    (hF : IsZeroVertex (Prestack.QCoh X.deRham : SSet.{u + 1}) F) (Z : Set X.obj) :
    IsSupportedIn X F Z := fun d y _ _ m => by
  have h := homologyVanishes_of_isZeroVertex ((Prestack.isZeroVertex_qcoh_iff _ F).1 hF y) m
  rwa [← Prestack.sectionValue_eq_underlyingEvaluation] at h

/-- **On affine space only the zero crystals are supported nowhere.** -/
theorem isSupportedIn_empty_iff {n : ℕ} {F : Crystal (affineSpacePrestack k n)} :
    IsSupportedIn (affineSpacePrestack k n) F ∅ ↔
      IsZeroVertex (Prestack.QCoh (affineSpacePrestack k n).deRham : SSet.{u + 1}) F := by
  refine ⟨fun h => ?_, fun h => isSupportedIn_of_isZeroVertex _ h ∅⟩
  have hv (m : ℤ) := h n _ (isChart_affineSpace n) (fun _ hb => hb.elim) m
  have hC := (SheafSuspensions.qcoh_stable_colimits (affineSpacePrestack k n).deRham).1
  obtain ⟨G, hG⟩ := InfinityCat.exists_isSuspension hC F
  have := (isTStructure_affineSpace 0).hom_subsingleton (fun m _ => hv m) (fun m _ => by
    rw [← sub_add_cancel m 1]
    exact (MainEquivalence.PerverseExamples.valueVanishes_iff_of_isSuspension hG _ _).2 (hv _)) hG
  exact (FurtherTheory.isZeroVertex_iff_isZero hC).2
    ((Limits.IsZero.iff_id_eq_zero (InfinityCat.stableObj hC F)).2 (this.elim _ _))

/-- The structure crystal of a union `S` of components, in any degree, is supported in `Z` exactly
when every rational point of `S` is isomorphic to a point of `Z`. -/
theorem isSupportedIn_componentCrystal_iff {S Z : Set X.obj}
    (hS : ∀ {a b : X.obj}, (a ⟶ b) → (a ∈ S ↔ b ∈ S)) (l : ℤ) :
    IsSupportedIn X (componentCrystal X hS l) Z ↔
      ∀ b ∈ S, Nonempty (X.p.obj b ≅ CommAlgCat.of k k) → ∃ c ∈ Z, Nonempty (b ≅ c) := by
  refine ⟨fun h b hb hk => ?_, fun h d y hy ha n => ?_⟩
  · obtain ⟨y, hy, ⟨j⟩⟩ := GrassmannianValueFixtures.exists_point_over X b hk
    by_contra! hc
    have hch := isChart_ground X hy
    have := hch.1.isDomain
    exact (homologyVanishes_componentCrystal_iff X hS l hch.1.discrete l).1
      (valueVanishes_of_isSupportedIn X h hc hch j hk l) ((hS j.hom).2 hb) rfl
  · have := hy.1.isDomain
    refine (homologyVanishes_componentCrystal_iff X hS l hy.1.discrete n).2 fun hs => ?_
    obtain ⟨b, ⟨e⟩, ⟨φ⟩⟩ := exists_rationalPoint_chart X hy
    obtain ⟨c, hc, ⟨i⟩⟩ := h b ((hS φ).1 hs) ⟨e⟩
    exact ((ha c hc ⟨X.p.mapIso i.symm ≪≫ e⟩).false (φ ≫ i.hom)).elim

/-- A delta crystal at `b` is supported in `Z` exactly when `b` is isomorphic to a point of `Z`. -/
theorem isSupportedIn_iff_of_isDeltaCrystal {F : Crystal X} {b : X.obj} (hF : IsDeltaCrystal X b F)
    (Z : Set X.obj) : IsSupportedIn X F Z ↔ ∃ c ∈ Z, Nonempty (b ≅ c) := by
  refine ⟨fun h => ?_, fun ⟨c, hc, ⟨i⟩⟩ d y hy ha => hF.2.1 d y hy fun b' ⟨i'⟩ hb' => ⟨fun φ =>
    (ha c hc ⟨X.p.mapIso (i.symm ≪≫ i') ≪≫ hb'.some⟩).false (φ ≫ i'.inv ≫ i.hom)⟩⟩
  by_contra! hc
  obtain ⟨y, hy, ⟨j⟩⟩ := GrassmannianValueFixtures.exists_point_over X b hF.1
  have hch := isChart_ground X hy
  exact (hF.2.2 y hch ⟨j⟩).not_valueVanishes
    (valueVanishes_of_isSupportedIn X h hc hch j hF.1 0)

/-- The structure crystal of a union `S` of components, in degree `l`, is the delta crystal at a
rational point `b` exactly when `l = 0` and the rational points of `S` are those isomorphic to
`b`. -/
theorem isDeltaCrystal_componentCrystal_iff {S : Set X.obj}
    (hS : ∀ {a b : X.obj}, (a ⟶ b) → (a ∈ S ↔ b ∈ S)) (l : ℤ) {b : X.obj}
    (hb : Nonempty (X.p.obj b ≅ CommAlgCat.of k k)) :
    IsDeltaCrystal X b (componentCrystal X hS l) ↔
      l = 0 ∧ b ∈ S ∧ ∀ c ∈ S, Nonempty (X.p.obj c ≅ CommAlgCat.of k k) → Nonempty (b ≅ c) := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨y, hy, ⟨j⟩⟩ := GrassmannianValueFixtures.exists_point_over X b hb
    have hch := isChart_ground X hy
    have := hch.1.isDomain
    have hl := h.2.2 y hch ⟨j⟩
    have h0 : deRhamPointObject X y ∈ S ∧ l = 0 := by
      by_contra hn
      exact hl.not_valueVanishes ((homologyVanishes_componentCrystal_iff X hS l hch.1.discrete 0).2
        fun hs hl0 => hn ⟨hs, hl0⟩)
    refine ⟨h0.2, (hS j.hom).1 h0.1, fun c hc hck => ?_⟩
    obtain ⟨c', ⟨i⟩, ⟨i'⟩⟩ := (isSupportedIn_componentCrystal_iff X hS l).1 h.2.1 c hc hck
    exact ⟨i ≪≫ i'.symm⟩
  · rintro ⟨rfl, hbS, h⟩
    exact ⟨hb, (isSupportedIn_componentCrystal_iff X hS 0).2 fun c hc hck =>
      ⟨c, h c hc hck, ⟨Iso.refl c⟩⟩, fun y hy ⟨j⟩ =>
        (valueIsLine_componentCrystal_iff hy hS).2 ((hS j.hom).2 hbS)⟩

omit [IsAlgClosed k] in
/-- Different rational points of affine space are not isomorphic. -/
theorem eq_of_hom_rationalPoint {n : ℕ} {v w : Fin n → k}
    (φ : affineSpaceRationalPoint k n v ⟶ affineSpaceRationalPoint k n w) : v = w :=
  funext fun a => by
    have h := congrArg (fun f => f.hom ((affineSpaceRingEquiv k n).symm (MvPolynomial.X a))) φ.2
    change φ.1.hom (MvPolynomial.aeval v (affineSpaceRingEquiv k n _)) =
      MvPolynomial.aeval w (affineSpaceRingEquiv k n _) at h
    rw [AlgEquiv.apply_symm_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X] at h
    exact (φ.1.hom.commutes (v a)).symm.trans h

/-- On the line the structure crystal is not the delta crystal at the origin: it does not vanish
at the point `1`. -/
theorem structureSheaf_not_isDeltaCrystal :
    ¬ IsDeltaCrystal (affineSpacePrestack k 1) (affineSpaceRationalPoint k 1 fun _ => 0)
      (Prestack.structureSheaf (affineSpacePrestack k 1).deRham) := fun h => by
  obtain ⟨y, hy, ⟨j⟩⟩ := GrassmannianValueFixtures.exists_point_over _
    (affineSpaceRationalPoint k 1 fun _ => 1) ⟨Iso.refl _⟩
  refine (valueVanishes_structureSheaf_iff _ (isChart_ground _ hy) 0).1
    (valueVanishes_of_isSupportedIn _ h.2.1 (fun c ⟨i⟩ => ⟨fun i' => ?_⟩) (isChart_ground _ hy) j
      ⟨Iso.refl _⟩ 0) rfl
  exact zero_ne_one (congrFun (eq_of_hom_rationalPoint (i ≪≫ i'.symm).hom) 0)

/-- A rational point of a copy of affine space. -/
abbrev pointOfCopy {n : ℕ} {I : Type u} (v : Fin n → k) (i : I) : (affineCopies k n I).obj :=
  ⟨CommAlgCat.of k k, (affineSpaceRationalPoint k n v).2, i⟩

omit [IsAlgClosed k] in
/-- Different ones are not isomorphic. -/
theorem eq_of_hom_pointOfCopy {n : ℕ} {I : Type u} {v w : Fin n → k} {i j : I}
    (φ : pointOfCopy v i ⟶ pointOfCopy w j) : v = w ∧ i = j :=
  ⟨eq_of_hom_rationalPoint (CategoryOfElements.homMk _ _ φ.1 (congrArg Prod.fst φ.2)),
    congrArg Prod.snd φ.2⟩

/-- Example: on a disjoint union of copies of affine space the structure crystal of the copies in
`J`, in any degree, is supported in the copies in `Z` exactly when `J ⊆ Z`. -/
theorem isSupportedIn_copies_iff (n : ℕ) {I : Type u} (J Z : Set I) (l : ℤ) :
    IsSupportedIn (affineCopies k n I) (copiesCrystal k n J l) {a | copyOf a ∈ Z} ↔ J ⊆ Z := by
  refine (isSupportedIn_componentCrystal_iff _ (copyOf_mem_iff J) l).trans
    ⟨fun h i hi => ?_, fun h b hb _ => ⟨b, h hb, ⟨Iso.refl b⟩⟩⟩
  obtain ⟨c, hc, ⟨e⟩⟩ := h (pointOfCopy 0 i) hi ⟨Iso.refl _⟩
  exact (copyOf_mem_iff Z e.hom).2 hc

/-- It is the delta crystal at a point of the copy `i` exactly when `n = 0`, the degree is zero and
`J` is `{i}`. -/
theorem isDeltaCrystal_copies_iff {n : ℕ} {I : Type u} (J : Set I) (l : ℤ) (v : Fin n → k) (i : I) :
    IsDeltaCrystal (affineCopies k n I) (pointOfCopy v i) (copiesCrystal k n J l) ↔
      n = 0 ∧ l = 0 ∧ J = {i} := by
  refine (isDeltaCrystal_componentCrystal_iff _ (copyOf_mem_iff J) l ⟨Iso.refl _⟩).trans
    ⟨fun ⟨hl, hi, h⟩ => ⟨?_, hl, Set.eq_singleton_iff_unique_mem.2 ⟨hi, fun j hj => ?_⟩⟩, ?_⟩
  · by_contra hn
    obtain ⟨e⟩ := h (pointOfCopy (v + 1) i) (show i ∈ J from hi) ⟨Iso.refl _⟩
    have := congrFun (eq_of_hom_pointOfCopy e.hom).1 ⟨0, Nat.pos_of_ne_zero hn⟩
    simp at this
  · obtain ⟨e⟩ := h (pointOfCopy v j) hj ⟨Iso.refl _⟩
    exact (eq_of_hom_pointOfCopy e.hom).2.symm
  · rintro ⟨rfl, hl, rfl⟩
    refine ⟨hl, rfl, fun c hc hk => ?_⟩
    have φ : pointOfCopy v i ⟶ c := CategoryOfElements.homMk _ _
      (CommAlgCat.ofHom (Algebra.ofId k ((affineCopies k 0 I).p.obj c)))
      (Prod.ext (eq_of_affineSpaceRing_zero _ _) hc.symm)
    have := isIso_of_rational _ ⟨Iso.refl _⟩ hk φ
    exact ⟨asIso φ⟩

variable (k) in
/-- **Affine `n`-space has a delta crystal at the origin, and it is perverse**: the local cohomology
of the structure crystal there.  Its module on affine space has homology in degree `-n` alone. -/
theorem exists_isDeltaCrystal_affineSpace (n : ℕ) :
    ∃ F, IsDeltaCrystal (affineSpacePrestack k n) (affineSpaceRationalPoint k n 0) F ∧
      IsPerverse (affineSpacePrestack k n) F ∧
      ∀ m, ValueVanishes (affineSpacePrestack k n) F (affineSpaceChart k n) m ↔ m ≠ -n := by
  obtain ⟨F, h₁, h₂, h₃⟩ := exists_originCrystal k n
  exact ⟨F, isDeltaCrystal_of_values h₁ h₂, isPerverse_affineSpace_iff.2 fun m => (h₃ m).2, h₃⟩

variable (k) in
/-- In particular there is a delta crystal at the origin whose module on affine space has homology
in degree `-n` alone. -/
theorem exists_isDeltaCrystal_homology (n : ℕ) :
    ∃ F, IsDeltaCrystal (affineSpacePrestack k n) (affineSpaceRationalPoint k n 0) F ∧
      ∀ m, ValueVanishes (affineSpacePrestack k n) F (affineSpaceChart k n) m ↔ m ≠ -n :=
  (exists_isDeltaCrystal_affineSpace k n).imp fun _ h => ⟨h.1, h.2.2⟩

/-- **A crystal on affine `n`-space is coconnective exactly when its module there has no homology in
degrees above `-n`.** -/
theorem mem_coconnective_affineSpace_iff {n : ℕ} {F : Crystal (affineSpacePrestack k n)} :
    F ∈ perverseCoconnective (affineSpacePrestack k n) ↔
      ∀ m > -(n : ℤ), ValueVanishes (affineSpacePrestack k n) F (affineSpaceChart k n) m :=
  mem_perverseCoconnective_affineSpace_iff

variable (k) in
/-- **The coconnective crystals on affine `n`-space are the coconnective part of a t-structure.**
Its connective part are the crystals whose module has no homology in degrees below `-n`. -/
theorem isTStructure_coconnective_affineSpace (n : ℕ) :
    InfinityCat.IsTStructure (Prestack.QCoh (affineSpacePrestack k n).deRham : SSet.{u + 1})
      {F | ∀ m < -(n : ℤ), ValueVanishes (affineSpacePrestack k n) F (affineSpaceChart k n) m}
      (perverseCoconnective (affineSpacePrestack k n)) :=
  isTStructure_perverseCoconnective

/-- **A crystal on affine `n`-space is perverse exactly when its module has homology in degree `-n`
alone.** -/
theorem isPerverse_affineSpace_iff {n : ℕ} {F : Crystal (affineSpacePrestack k n)} :
    IsPerverse (affineSpacePrestack k n) F ↔
      ∀ m ≠ -(n : ℤ), ValueVanishes (affineSpacePrestack k n) F (affineSpaceChart k n) m :=
  LanglandsStatement.isPerverse_affineSpace_iff

/-- It is perverse if its module has homology in degree `-n` alone. -/
theorem isPerverse_affineSpace {n : ℕ} {F : Crystal (affineSpacePrestack k n)}
    (h : ∀ m ≠ -(n : ℤ), ValueVanishes (affineSpacePrestack k n) F (affineSpaceChart k n) m) :
    IsPerverse (affineSpacePrestack k n) F :=
  isPerverse_affineSpace_iff.2 h

/-- A crystal on the line is coconnective exactly when its module on the line has no homology in
degrees at least zero. -/
theorem mem_coconnective_line_iff {F : Crystal (affineSpacePrestack k 1)} :
    F ∈ perverseCoconnective (affineSpacePrestack k 1) ↔
      ∀ m ≥ 0, ValueVanishes (affineSpacePrestack k 1) F (affineSpaceChart k 1) m :=
  mem_perverseCoconnective_line_iff

/-- It is perverse if its module has homology in degree `-1` alone. -/
theorem isPerverse_line {F : Crystal (affineSpacePrestack k 1)}
    (h : ∀ m ≠ -1, ValueVanishes (affineSpacePrestack k 1) F (affineSpaceChart k 1) m) :
    IsPerverse (affineSpacePrestack k 1) F :=
  isPerverse_affineSpace (n := 1) h

/-- **On the line `O[l]` is a simple perverse crystal exactly for `l = -1`.** -/
theorem freeSheaf_line_isSimplePerverse_iff (l : ℤ) : IsSimplePerverse (affineSpacePrestack k 1)
    (Prestack.freeSheaf (affineSpacePrestack k 1).deRham l) ↔ l = -1 :=
  ⟨fun h => eq_neg_of_isPerverse_freeSheaf (isSimplePerverse_ne_zero _ h).1,
    fun h => h ▸ isSimplePerverse_freeSheaf⟩

variable (k) in
/-- **The line has a delta crystal at the origin that is simple perverse**, although its value at
the origin is in degree zero. -/
theorem exists_isDeltaCrystal_line :
    ∃ F, IsDeltaCrystal (affineSpacePrestack k 1) (affineSpaceRationalPoint k 1 0) F ∧
      IsSimplePerverse (affineSpacePrestack k 1) F := by
  obtain ⟨F, h₁, h₂, h₃⟩ := exists_originCrystal k 1
  exact ⟨F, isDeltaCrystal_of_values h₁ h₂, isSimplePerverse_of_values h₁ h₂ h₃⟩

variable (k) in
/-- **Simple is more than indecomposable**: an extension of the delta crystal of the line by `O[-1]`
is perverse and not zero, each endomorphism of it is an isomorphism or factors through zero, and it
is not simple. -/
theorem exists_not_isSimplePerverse_line :
    ∃ F : Crystal (affineSpacePrestack k 1), IsPerverse (affineSpacePrestack k 1) F ∧
      ¬ IsZeroVertex _ F ∧
      (∀ e : hoObj F ⟶ hoObj F, IsIso e ∨ ∃ Z, IsZeroVertex _ Z ∧
        ∃ (a : hoObj F ⟶ hoObj Z) (b : hoObj Z ⟶ hoObj F), a ≫ b = e) ∧
      ¬ IsSimplePerverse (affineSpacePrestack k 1) F :=
  exists_extension_line k

end Supports

/-! ### The point -/

section Point

variable {F : Crystal (affineSpacePrestack k 0)}

/-- A crystal on the point is coconnective exactly when its cohomology is in degrees at least
zero. -/
theorem mem_coconnective_point_iff : F ∈ perverseCoconnective (affineSpacePrestack k 0) ↔
    ∀ n > 0, ValueVanishes (affineSpacePrestack k 0) F (affineSpaceChart k 0) n :=
  mem_perverseCoconnective_point_iff (isChart_affineSpace 0)

/-- It is perverse exactly when its cohomology is in degree zero. -/
theorem isPerverse_point_iff : IsPerverse (affineSpacePrestack k 0) F ↔
    ∀ n ≠ 0, ValueVanishes (affineSpacePrestack k 0) F (affineSpaceChart k 0) n :=
  LanglandsStatement.isPerverse_point_iff (isChart_affineSpace 0)

/-- On the point the shift `O[l]` is perverse exactly for `l = 0`. -/
theorem freeSheaf_point_isPerverse_iff (l : ℤ) : IsPerverse (affineSpacePrestack k 0)
    (Prestack.freeSheaf (affineSpacePrestack k 0).deRham l) ↔ l = 0 := by
  simp only [isPerverse_point_iff, valueVanishes_freeSheaf_iff _ (isChart_affineSpace 0)]
  exact ⟨fun h => by_contra fun hl => h l hl rfl, fun h n hn => h ▸ hn⟩

/-- A free crystal on generators of degree zero is perverse on the point, whatever their number, and
simple exactly when there is one of them. -/
theorem isSimplePerverse_free_iff (ι : Type u) :
    IsPerverse (affineSpacePrestack k 0)
        (Prestack.freeFamilySheaf (fun _ : ι => 0) (affineSpacePrestack k 0).deRham) ∧
      (IsSimplePerverse (affineSpacePrestack k 0)
        (Prestack.freeFamilySheaf (fun _ : ι => 0) (affineSpacePrestack k 0).deRham) ↔
          Nonempty (Unique ι)) :=
  ⟨isPerverse_point_iff.2 fun n hn =>
      (valueVanishes_freeFamilySheaf_iff (isChart_affineSpace 0) _ n).2 fun _ => hn.symm,
    (isSimplePerverse_point_iff (isChart_affineSpace 0)).trans
      (valueIsLine_freeFamilySheaf_iff (isChart_affineSpace 0) ι)⟩

/-- On the point the delta crystals are the simple perverse crystals. -/
theorem isDeltaCrystal_point_iff :
    IsDeltaCrystal (affineSpacePrestack k 0) (affineSpacePoint k 0) F ↔
      IsSimplePerverse (affineSpacePrestack k 0) F := by
  rw [isSimplePerverse_point_iff (isChart_affineSpace 0)]
  exact ⟨fun h => h.2.2 _ (isChart_affineSpace 0) ⟨Iso.refl _⟩, fun h =>
    ⟨nonempty_iso_affineSpaceRing_zero, isSupportedIn_of_forall _ F fun b hb =>
      ⟨b, nonempty_affineSpacePoint_iso hb, ⟨Iso.refl b⟩⟩,
    fun y hy _ => (valueIsLine_point_iff hy (isChart_affineSpace 0)).2 h⟩⟩

/-- A free crystal on generators of degree zero is the delta crystal of the point exactly when there
is one of them. -/
theorem isDeltaCrystal_free_iff (ι : Type u) :
    IsDeltaCrystal (affineSpacePrestack k 0) (affineSpacePoint k 0)
      (Prestack.freeFamilySheaf (fun _ : ι => 0) (affineSpacePrestack k 0).deRham) ↔
        Nonempty (Unique ι) :=
  isDeltaCrystal_point_iff.trans (isSimplePerverse_free_iff ι).2

end Point

/-! ### Disjoint unions -/

section DisjointUnions

open ClassicalPrestack (coproduct coproductι dmodPullback)

/-- A perverse crystal with a coconnective suspension is zero. -/
theorem isZeroVertex_of_isSuspension {F G : Crystal X} (hF : IsPerverse X F)
    (h : InfinityCat.IsSuspension (Prestack.QCoh X.deRham : SSet.{u + 1}) F G)
    (hG : G ∈ perverseCoconnective X) :
    IsZeroVertex (Prestack.QCoh X.deRham : SSet.{u + 1}) F := by
  have := hF.1 G hG F h
  have hC := (SheafSuspensions.qcoh_stable_colimits X.deRham).1
  exact (FurtherTheory.isZeroVertex_iff_isZero hC).2
    ((Limits.IsZero.iff_id_eq_zero (InfinityCat.stableObj hC F)).2 (this.elim _ _))

variable {ι : Type (u + 1)}

/-- **A crystal on a disjoint union is perverse exactly when its restrictions to the parts are.** -/
theorem isPerverse_coproduct_iff {X' : ι → ClassicalPrestack k} {F : Crystal (coproduct X')} :
    IsPerverse (coproduct X') F ↔ ∀ i, IsPerverse (X' i) ((dmodPullback (coproductι i)).app _ F) :=
  LanglandsStatement.isPerverse_coproduct_iff

variable (k) in
/-- Example: on a disjoint union of affine spaces of dimensions `n i` there is exactly one crystal
that is `O[l i]` on each part `i`.  It is perverse exactly when `l i = -n i` for all `i`. -/
theorem existsUnique_crystal_affineSpaces (n : ι → ℕ) (l : ι → ℤ) :
    ∃! F : Crystal (coproduct fun i => affineSpacePrestack k (n i)),
      (∀ i, (dmodPullback (coproductι i)).app _ F = Prestack.freeSheaf _ (l i)) ∧
        (IsPerverse _ F ↔ ∀ i, l i = -n i) := by
  obtain ⟨F, hF⟩ := (bijective_dmodPullback_coproductι 0).2 fun i =>
    Prestack.freeSheaf (affineSpacePrestack k (n i)).deRham (l i)
  refine ⟨F, ⟨congrFun hF, isPerverse_coproduct_iff.trans (forall_congr' fun i => ?_)⟩,
    fun G hG => (bijective_dmodPullback_coproductι 0).1 ((funext hG.1).trans hF.symm)⟩
  exact (iff_of_eq (congrArg (IsPerverse _) (congrFun hF i))).trans (freeSheaf_isPerverse_iff _ _)

end DisjointUnions

/-! ### Unions, complements and gerbes -/

section Restrictions

open ClassicalPrestack

/-- In general `O[l]` is coconnective exactly when `l ≤ -d` for all dimensions `d` of charts. -/
theorem freeSheaf_mem_coconnective_iff_charts (l : ℤ) :
    Prestack.freeSheaf X.deRham l ∈ perverseCoconnective X ↔
      ∀ d y, IsSmoothQuasiFiniteChart X d y → l ≤ -d :=
  ⟨fun h d y hy => not_lt.1 fun hl =>
    (valueVanishes_freeSheaf_iff X hy l l).1 (h d y hy l hl) rfl, fun h d y hy m hm =>
      (valueVanishes_freeSheaf_iff X hy l m).2 ((h d y hy).trans_lt hm).ne'⟩

/-- **A crystal on a union is coconnective exactly when its restrictions to the members are**: an
ind-scheme is a union of schemes, and a variety one of its components. -/
theorem mem_coconnective_iff_of_union {ι : Type*} {P : ι → ObjectProperty X.obj}
    (hP : ∀ i {a b : X.obj}, (a ⟶ b) → P i a → P i b)
    (h : ∀ a, IsDomain (X.p.obj a) → ∃ i, P i a) {F : Crystal X} :
    F ∈ perverseCoconnective X ↔
      ∀ i, (dmodPullback (X.restrictPointsι (P i) (hP i))).app _ F ∈
        perverseCoconnective (X.restrictPoints (P i) (hP i)) :=
  mem_perverseCoconnective_iff_of_union hP h

/-- The finite sequences of functions. -/
def finiteSequences (k : Type u) [Field k] : CommAlgCat.{u} k ⥤ Type u where
  obj A := ℕ →₀ A
  map f := ↾ fun v => v.mapRange f.hom (map_zero f.hom)
  map_id A := by ext; rfl
  map_comp f g := by ext; rfl

/-- Infinite affine space, the union of the affine spaces of all dimensions. -/
abbrev infiniteSpace (k : Type u) [Field k] : ClassicalPrestack k := ofFunctor (finiteSequences k)

/-- The part of dimension `n`: the sequences of length `n`. -/
def sequencesOfLength (n : ℕ) : ObjectProperty (infiniteSpace k).obj :=
  fun a => ∀ i ≥ n, (show ℕ →₀ a.1 from a.2) i = 0

omit [CharZero k] [IsAlgClosed k] in
/-- It is a sub-prestack. -/
theorem sequencesOfLength_of_hom (n : ℕ) {a b : (infiniteSpace k).obj} (φ : a ⟶ b)
    (h : sequencesOfLength n a) : sequencesOfLength n b := fun i hi =>
  (DFunLike.congr_fun (show Finsupp.mapRange φ.1.hom (map_zero _) a.2 = b.2 from φ.2) i).symm.trans
    ((congrArg φ.1.hom (h i hi)).trans (map_zero _))

/-- Example: a crystal on infinite affine space is coconnective exactly when its restrictions to the
parts of finite dimension are. -/
theorem mem_coconnective_infiniteSpace_iff {F : Crystal (infiniteSpace k)} :
    F ∈ perverseCoconnective (infiniteSpace k) ↔ ∀ n : ℕ, (dmodPullback (restrictPointsι _
        (sequencesOfLength n) (sequencesOfLength_of_hom n))).app _ F ∈ perverseCoconnective _ :=
  mem_coconnective_iff_of_union _ sequencesOfLength_of_hom fun a _ => by
    obtain ⟨n, hn⟩ := (show ℕ →₀ a.1 from a.2).support.exists_nat_subset_range
    exact ⟨n, fun i hi => Finsupp.notMem_support_iff.1 fun h =>
      hi.not_gt (Finset.mem_range.1 (hn h))⟩

/-- No shift of the structure crystal of infinite affine space is coconnective. -/
theorem freeSheaf_notMem_coconnective_infiniteSpace (l : ℤ) :
    Prestack.freeSheaf (infiniteSpace k).deRham l ∉ perverseCoconnective (infiniteSpace k) := by
  rw [freeSheaf_mem_coconnective_iff_charts]
  intro h
  let d := l.natAbs + 1
  let x : ℕ →₀ affineSpaceRing k d := Finsupp.embDomain Fin.valEmbedding
    (Finsupp.equivFunOnFinite.symm fun i => (affineSpaceRingEquiv k d).symm (MvPolynomial.X i))
  have := h d (SpacePoints.elementPoint (finiteSequences k) (affineSpaceAlgebra k d) x)
    ⟨isSmoothIntegral_polynomial d, fun b hb => @Finite.of_subsingleton _ ⟨?_⟩⟩
  · omega
  · rintro ⟨f, φ, rfl⟩ ⟨g, ψ, rfl⟩
    refine Subtype.ext (affineSpaceRing_hom_ext fun i => ?_)
    have h (χ : (show (infiniteSpace k).obj from ⟨affineSpaceRing k d, x⟩) ⟶ b) :
        χ.1.hom ((affineSpaceRingEquiv k d).symm (MvPolynomial.X i)) = (show ℕ →₀ b.1 from b.2) i :=
      (congrArg χ.1.hom (Finsupp.embDomain_apply_self _ _ i).symm).trans
        (DFunLike.congr_fun (show Finsupp.mapRange χ.1.hom (map_zero _) x = b.2 from χ.2) (i : ℕ))
    exact (h φ).trans (h ψ).symm

/-- **A crystal is supported in a set** exactly when its restriction to the complement is supported
nowhere. -/
theorem isSupportedIn_iff_restrict {F : Crystal X} {Z : Set X.obj} : IsSupportedIn X F Z ↔
    IsSupportedIn (X.restrictPoints (fun a => AvoidsPoints X a Z) .of_hom)
      ((dmodPullback (X.restrictPointsι _ _)).app _ F) ∅ :=
  LanglandsStatement.isSupportedIn_iff_restrict

variable {N : X.obj ⥤ GrpCat.{u}} {F : Crystal (withAutomorphisms N)}

/-- **A crystal on a gerbe with a section is coconnective** exactly when its pullback along the
section is. -/
theorem mem_coconnective_withAutomorphisms_iff : F ∈ perverseCoconnective (withAutomorphisms N) ↔
    (dmodPullback (toWithAutomorphisms N)).app _ F ∈ perverseCoconnective X := by
  refine ⟨fun hF d y hy n hn => (valueVanishes_dmodPullback_iff _ F y n).2
    (hF d _ ((isChart_withAutomorphisms_iff N d y).2 hy) n hn), fun hF d z hz n hn => ?_⟩
  obtain ⟨y, rfl⟩ := surjective_toWithAutomorphisms N z
  exact (valueVanishes_dmodPullback_iff _ F y n).1
    (hF d y ((isChart_withAutomorphisms_iff N d y).1 hz) n hn)

/-- It is supported in a set of points exactly when its pullback is. -/
theorem isSupportedIn_withAutomorphisms_iff (Z : Set X.obj) :
    IsSupportedIn (withAutomorphisms N) F {a | a.point ∈ Z} ↔
      IsSupportedIn X ((dmodPullback (toWithAutomorphisms N)).app _ F) Z := by
  refine ⟨fun hF d y hy ha n => (valueVanishes_dmodPullback_iff _ F y n).2
    (hF d _ ((isChart_withAutomorphisms_iff N d y).2 hy) (fun b hb hk => ⟨fun φ =>
      (ha b.point hb hk).false φ.point⟩) n), fun hF d z hz ha n => ?_⟩
  obtain ⟨y, rfl⟩ := surjective_toWithAutomorphisms N z
  exact (valueVanishes_dmodPullback_iff _ F y n).1
    (hF d y ((isChart_withAutomorphisms_iff N d y).1 hz) (fun b hb hk => ⟨fun φ =>
      (ha ⟨b⟩ hb hk).false ⟨φ, 1⟩⟩) n)

/-- **It is the delta crystal at a point** exactly when its pullback is: the fibre has rank one. -/
theorem isDeltaCrystal_withAutomorphisms_iff (b : X.obj) :
    IsDeltaCrystal (withAutomorphisms N) ⟨b⟩ F ↔
      IsDeltaCrystal X b ((dmodPullback (toWithAutomorphisms N)).app _ F) := by
  have e (a c : AddedPoint N) : Nonempty (a ≅ c) ↔ Nonempty (a.point ≅ c.point) :=
    ⟨fun ⟨i⟩ => ⟨(AddedPoint.forget N).mapIso i⟩,
      fun ⟨i⟩ => ⟨(toWithAutomorphisms N).toFunctor.mapIso i⟩⟩
  refine and_congr Iff.rfl (and_congr ((iff_of_eq (congrArg (IsSupportedIn _ F)
    (Set.ext fun c => e ⟨b⟩ c))).trans
      (isSupportedIn_withAutomorphisms_iff X {c | Nonempty (b ≅ c)}))
        ⟨fun h y hy hb => ?_, fun h z hz hb => ?_⟩)
  · exact (valueIsLine_dmodPullback_iff _ F y).2
      (h _ ((isChart_withAutomorphisms_iff N 0 y).2 hy) ((e _ ⟨b⟩).2 hb))
  · obtain ⟨y, rfl⟩ := surjective_toWithAutomorphisms N z
    exact (valueIsLine_dmodPullback_iff _ F y).1
      (h y ((isChart_withAutomorphisms_iff N 0 y).1 hz) ((e _ ⟨b⟩).1 hb))

end Restrictions

end LanglandsStatement.PerverseCrystalSanity

end
