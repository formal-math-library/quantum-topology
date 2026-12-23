import Canon.LanglandsStatement.Satake.Fusion.Product
import Canon.ClassicalLanglands.DModule.TopForm.Sanity
import Canon.ClassicalLanglands.FormalDiscAtPoint.Sanity
import Canon.ClassicalLanglands.TrivialisedTorsor.Sanity
import Canon.DerivedGeometry.DifferentialOperatorSheaf.Sanity
import Canon.LanglandsSatake.Torus.Convolve.Sanity
import Canon.LanglandsStatement.Satake.Torus.Sanity
import Canon.LanglandsStatement.TorusDivisor.Sanity
import Canon.Lemmas.LanglandsSatake.Torus.FamilyRigidity
import Canon.Lemmas.LanglandsSatake.Torus.FusionProduct
import Canon.Lemmas.LanglandsSatake.Torus.StratumClosure
import Canon.Lemmas.LanglandsSatake.Torus.UnitDisc
import Canon.Lemmas.LanglandsSatake.TorusHorizontal
import Canon.Lemmas.LanglandsStatement.Torus.DeltaTensor
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Tests for fusion products on the Grassmannian of a torus

Sections of the fusion product glue, a section is determined by its values over the pairs of
different points of the curve, its stalk there is `A_a ⊗ B_b`, and over two equal points it is the
stalk of the convolution.

The trivial torsor has the base point of `Gr_T` as its only loop class, and the coordinate `t` gives
the point `t⁻¹`.  The involution of the Grassmannian over `X²` lies over the exchange of the two
points, fixes what lies over two equal ones and exchanges the points of a section.
On the affine line the function `x - x₁` gives a section over the square, which the exchange of the
two points carries to the one given by `x - x₂`.  Horizontal functions on a connected smooth scheme
are the constants.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite
open scoped MonObj

namespace LanglandsStatement.Satake.FusionTests

open DerivedGeometry ClassicalLanglands AlgebraicGeometry.BeilinsonDrinfeld

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
  {X : Over (Spec (CommRingCat.of k))}

/-! ### The fusion product -/

section FusionProduct

open scoped Classical
open LanglandsSatake LanglandsSatake.Torus Topology DirectSum Limits

attribute [local instance] zariskiTopologyPoints

variable [IsAlgClosed k] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  [ConnectedSpace X.left] {A B : TorusSatakeCat k M} {f g : PairPoint M X → pairCohomology A B}
  {V : Set (PairPoint M X)}

/-- Sections of the fusion product restrict and glue. -/
theorem isFusionProductSection_iUnion {J : Type*} (V : J → Set (PairPoint M X)) :
    IsFusionProductSection A B f (⋃ i, V i) ↔ ∀ i, IsFusionProductSection A B f (V i) := by
  simp only [IsFusionProductSection, Set.mem_iUnion, forall_exists_index]
  exact ⟨fun h i y hy => h y i hy, fun h y i hy => h i y hy⟩

/-- Over an open set only the vectors at its points matter. -/
theorem isFusionProductSection_congr (hV : IsOpen V) (h : Set.EqOn f g V) :
    IsFusionProductSection A B f V ↔ IsFusionProductSection A B g V := by
  refine forall₂_congr fun y hy => exists_congr fun v => Filter.eventually_congr ?_
  filter_upwards [hV.mem_nhds hy] with z hz
  rw [h hz]

/-- Sections form a vector space. -/
theorem isFusionProductSection_smul_add (c : k) (hf : IsFusionProductSection A B f V)
    (hg : IsFusionProductSection A B g V) : IsFusionProductSection A B (c • f + g) V := by
  intro y hy
  obtain ⟨v, hv⟩ := hf y hy
  obtain ⟨w, hw⟩ := hg y hy
  refine ⟨c • v + w, ?_⟩
  filter_upwards [hv, hw] with z hz hz'
  rw [Pi.add_apply, Pi.smul_apply, hz, hz']
  refine DFinsupp.ext fun p => ?_
  change c • v.filter _ p + w.filter _ p = (c • v + w).filter _ p
  simp only [DFinsupp.filter_apply]
  split_ifs
  · rfl
  · rw [smul_zero, add_zero]

/-- The possible values at a point: the vectors with components only at the pairs `(a, b)` for
which the point lies on the closure of the stratum. -/
theorem exists_isFusionProductSection_iff (y : PairPoint M X) (v : pairCohomology A B) :
    (∃ f, IsFusionProductSection A B f Set.univ ∧ f y = v) ↔
      ∀ p, y ∉ closure (pairStratum p.1 p.2) → v p = 0 := by
  refine ⟨?_, fun h => ⟨_, isFusionProductSection_filter v _, DFinsupp.ext fun p => ?_⟩⟩
  · rintro ⟨f, hf, rfl⟩ p hp
    obtain ⟨w, hw⟩ := hf y trivial
    rw [hw.self_of_nhds, DFinsupp.filter_apply, if_neg hp]
  · refine (DFinsupp.filter_apply _ _ _).trans ?_
    split_ifs with hp
    · rfl
    · exact (h p hp).symm

/-- A section that vanishes at a point vanishes near it. -/
theorem eventually_eq_zero (hf : IsFusionProductSection A B f V) {y : PairPoint M X} (hy : y ∈ V)
    (h : f y = 0) : ∀ᶠ z in 𝓝 y, f z = 0 := by
  obtain ⟨v, hv⟩ := hf y hy
  have hv' : ∀ p ∈ v.support, y ∉ closure (pairStratum p.1 p.2) := fun p hp hyp => by
    refine DFinsupp.mem_support_iff.1 hp ?_
    rw [← DFinsupp.filter_apply_pos (p := fun p => y ∈ closure (pairStratum p.1 p.2)) v hyp,
      ← hv.self_of_nhds, h]
    rfl
  have hev : ∀ᶠ z in 𝓝 y, ∀ p ∈ v.support, z ∉ closure (pairStratum p.1 p.2) :=
    (Filter.eventually_all_finset v.support).2 fun p hp =>
      isClosed_closure.isOpen_compl.mem_nhds (hv' p hp)
  filter_upwards [hv, hev] with z hz hz'
  rw [hz]
  refine DFinsupp.ext fun p => (DFinsupp.filter_apply _ _ _).trans ?_
  split_ifs with hp
  · exact by_contra fun h0 => hz' p (DFinsupp.mem_support_iff.2 h0) hp
  · rfl

/-- **A section over the pairs of different points of the curve extends in at most one way.** -/
theorem eqOn_of_eqOn_ne (hV : IsOpen V) (hf : IsFusionProductSection A B f V)
    (hg : IsFusionProductSection A B g V)
    (h : ∀ y ∈ V, y.coordinate false ≠ y.coordinate true → f y = g y) : Set.EqOn f g V := by
  intro y hy
  obtain ⟨v, hv⟩ := hf y hy
  obtain ⟨w, hw⟩ := hg y hy
  rw [hv.self_of_nhds, hw.self_of_nhds]
  refine DFinsupp.ext fun p => ?_
  rw [DFinsupp.filter_apply, DFinsupp.filter_apply]
  refine ite_congr rfl (fun hp => ?_) fun _ => rfl
  obtain ⟨z, hz, hzv, hzw, hzV⟩ := ((mem_closure_iff_frequently.1 hp).and_eventually
    (hv.and (hw.and (hV.mem_nhds hy)))).exists
  have hzp := congrArg (fun u : pairCohomology A B => u p) (h z hzV hz.1)
  rw [hzv, hzw] at hzp
  simpa only [DFinsupp.filter_apply, if_pos (subset_closure hz)] using hzp

/-- **The exchange over different points extends in one way**, as the exchange over all points. -/
theorem eqOn_exchangeFactors (hV : IsOpen V) (hf : IsFusionProductSection A B f V)
    {g : PairPoint M X → pairCohomology B A}
    (hg : IsFusionProductSection B A g (PairPoint.exchange ⁻¹' V))
    (h : ∀ y ∈ PairPoint.exchange ⁻¹' V, y.coordinate false ≠ y.coordinate true →
      g y = exchangeFactors A B (f y.exchange)) :
    Set.EqOn g (fun y => exchangeFactors A B (f y.exchange)) (PairPoint.exchange ⁻¹' V) :=
  eqOn_of_eqOn_ne (hV.preimage PairPoint.continuous_exchange) hg hf.exchange h

/-- **An example**: the fusion product of the delta modules at `a` and `b` has a section that is not
zero exactly on the closure of the points with `a` first and `b` second. -/
theorem exists_isFusionProductSection_delta (a b : TorusGrassmannianPoints k M) :
    ∃ f : PairPoint M X → pairCohomology (TorusSatakeCat.delta a) (TorusSatakeCat.delta b),
      IsFusionProductSection (TorusSatakeCat.delta a) (TorusSatakeCat.delta b) f Set.univ ∧
        ∀ y, f y ≠ 0 ↔ y ∈ closure (pairStratum a b) := by
  obtain ⟨w, hw⟩ := TorusSatakeCat.exists_tensor_delta_ne_zero (k := k) a b
  let v : pairCohomology (TorusSatakeCat.delta a) (TorusSatakeCat.delta b) := lof k _ _ (a, b) w
  have hv : v (a, b) = w := DFinsupp.single_eq_same
  refine ⟨_, isFusionProductSection_filter v _, fun y => ?_⟩
  by_cases hy : y ∈ closure (pairStratum a b)
  · have h : v.filter (fun p => y ∈ closure (pairStratum p.1 p.2)) = v :=
      DFinsupp.filter_single_pos _ _ hy
    rw [h]
    exact iff_of_true (fun h0 => hw (hv.symm.trans (h0 ▸ rfl))) hy
  · have h : v.filter (fun p => y ∈ closure (pairStratum p.1 p.2)) = 0 :=
      DFinsupp.filter_single_neg _ _ hy
    exact iff_of_false (not_not.2 h) hy

/-- Continuing a vector by zero over the diagonal gives no section. -/
theorem not_isFusionProductSection_extendByZero [Module.Free ℤ M] [Module.Finite ℤ M]
    {v : pairCohomology A B} (hv : v ≠ 0) :
    ¬ IsFusionProductSection A B (fun y : PairPoint M X =>
      if y.coordinate false = y.coordinate true then 0
      else v.filter fun p => y ∈ closure (pairStratum p.1 p.2)) Set.univ := by
  intro h
  obtain ⟨p, hp⟩ := DFinsupp.ne_iff.1 hv
  obtain ⟨y, hy, hyy⟩ := exists_mem_closure_coordinate_eq (X := X) p.1 p.2
  have h' := eqOn_of_eqOn_ne isOpen_univ h (isFusionProductSection_filter v _)
    (fun y _ hne => if_neg hne) (Set.mem_univ y)
  refine hp (Eq.trans
    (DFinsupp.filter_apply_pos (p := fun p => y ∈ closure (pairStratum p.1 p.2)) v hy).symm
    (congrArg (fun u : pairCohomology A B => u p) (h'.symm.trans (if_pos hyy))))

variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- **The points with `a` first and `b` second**: over two different points of the curve the torsor
has the point `a` of `Gr_T` at the first and the point `b` at the second. -/
theorem mem_pairStratum_iff {a b : TorusGrassmannianPoints k M} {y : PairPoint M X} :
    y ∈ pairStratum a b ↔ y.coordinate false ≠ y.coordinate true ∧
      ∃ r, TrivialisedTorsor.toClass r = fibreClass (Point.cls y) (algebraPoint k) ∧
        HasLoopClassAt r (y.coordinate false) a ∧ HasLoopClassAt r (y.coordinate true) b :=
  LanglandsSatake.mem_pairStratum_iff

variable [CharZero k] [QuasiCompact X.hom]

/-- **The closure of these points** is the image of the section over `X²` through `a` and `b`. -/
theorem mem_closure_pairStratum_iff {a b : TorusGrassmannianPoints k M} {s}
    (hs : IsFusionSection (X := X) a b s) {y : PairPoint M X} :
    y ∈ closure (pairStratum a b) ↔ sectionPoint s (Point.x y) = y :=
  mem_closure_pairStratum_iff_eq hs

/-- **Over two different points** with `a` at the first and `b` at the second the fusion product is
the exterior product: its stalk is `A_a ⊗ B_b`. -/
theorem exists_isFusionProductSection_iff_of_ne {a b : TorusGrassmannianPoints k M}
    {y : PairPoint M X} (hy : y ∈ pairStratum a b) (v : pairCohomology A B) :
    (∃ f, IsFusionProductSection A B f Set.univ ∧ f y = v) ↔ ∃ w, lof k _ _ (a, b) w = v := by
  rw [exists_isFusionProductSection_iff]
  refine ⟨fun h => ⟨v (a, b), DFinsupp.ext fun p => ?_⟩, ?_⟩
  · by_cases hp : p = (a, b)
    · subst hp
      exact DFinsupp.single_eq_same
    · rw [h p fun hc => hp (Prod.ext_iff.2 ((mem_closure_pairStratum_iff_of_mem hy).1 hc))]
      exact DFinsupp.single_eq_of_ne hp
  · rintro ⟨w, rfl⟩ p hp
    refine DFinsupp.single_eq_of_ne fun h => hp ?_
    rw [h]
    exact subset_closure hy

/-- **Over two equal points the fusion product is the convolution**: at a point with `g` there its
stalk is that of `A ⋆ B` at `g`. -/
theorem exists_isFusionProductSection_iff_of_eq {y : PairPoint M X}
    (hy : y.coordinate false = y.coordinate true) {r}
    (hr : TrivialisedTorsor.toClass r = fibreClass (Point.cls y) (algebraPoint k))
    {g : TorusGrassmannianPoints k M} (hg : HasLoopClassAt r (y.coordinate false) g)
    (v : pairCohomology A B) :
    (∃ f, IsFusionProductSection A B f Set.univ ∧ f y = v) ↔
      ∃ w, (Sigma.ι
        ((stalks k M).obj (convolve A B) : TorusGrassmannianPoints k M → ModuleCat.{u} k) g).hom w =
          pairToConvolution A B v := by
  rw [exists_isFusionProductSection_iff, exists_ι_eq_pairToConvolution_iff]
  exact forall_congr' fun p => by rw [mem_closure_pairStratum_iff_of_eq hy hr hg]

end FusionProduct

/-! ### The cohomology of a convolution -/

section Cohomology

open scoped Classical
open LanglandsSatake LanglandsSatake.Torus DirectSum Limits

/-- The exchange of the factors of a pure tensor, with no sign. -/
theorem exchangeFactors_tmul {A B : TorusSatakeCat k M} {a b : TorusGrassmannianPoints k M}
    (v : (stalks k M).obj A a) (w : (stalks k M).obj B b) :
    exchangeFactors A B (lof k _ _ (a, b) (v ⊗ₜ[k] w)) = lof k _ _ (b, a) (w ⊗ₜ[k] v) :=
  exchangeFactors_lof (a, b) (v ⊗ₜ[k] w)

/-- **The cohomology of a convolution is the tensor product of the cohomologies.** -/
theorem pairToConvolution_bijective (A B : TorusSatakeCat k M) :
    Function.Bijective (pairToConvolution A B) :=
  LanglandsStatement.pairToConvolution_bijective A B

end Cohomology

/-! ### The point of the Grassmannian of a trivialised torsor -/

section Loop

variable [Flat (torusScheme k M).hom] [LocallyOfFinitePresentation (torusScheme k M).hom]
  {U : X.left.Opens}

omit [Flat (torusScheme k M).hom] [LocallyOfFinitePresentation (torusScheme k M).hom] in
/-- The unit loop gives the unit map from the punctured disc. -/
theorem loopMap_one : loopMap (1 : LoopGroup k (AddMonoidAlgebra k M) k) = 1 :=
  map_one (Spec.mapMulEquiv (R := k) (S := AddMonoidAlgebra k M) (T := LaurentSeries k))

/-- The trivial torsor with its unit section has the base point as loop class. -/
theorem hasLoopClassAt_trivial {p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    {t : X.left.presheaf.stalk (ratPointImage p)} (ht : IsUniformizerAt p t)
    (q : puncturedDiscOver k k ⟶ Over.mk (U.ι ≫ X.hom))
    (hq : q ≫ openInclusion U = puncturedDiscInclusion k k ≫ discMap ht) :
    HasLoopClassAt (TrivialisedTorsor.trivial (torusScheme k M) (openInclusion U)) p 0 := by
  refine ⟨t, ht, lift (discMap ht) 1, q, 1, lift_fst _ _, hq, ?_, rfl⟩
  rw [loopMap_one, GrpObj.RightAction.act_one_point]
  apply CartesianMonoidalCategory.hom_ext
  · erw [Category.assoc, Category.assoc, lift_fst, lift_fst]
    exact hq.symm
  · erw [Category.assoc, Category.assoc, lift_snd, lift_snd, MonObj.comp_one, MonObj.comp_one]

/-- The trivial torsor with its unit section has no loop class but the base point. -/
theorem eq_zero_of_hasLoopClassAt_trivial {p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    {y : TorusGrassmannianPoints k M}
    (h : HasLoopClassAt (TrivialisedTorsor.trivial (torusScheme k M) (openInclusion U)) p y) :
    y = 0 := by
  obtain ⟨t, ht, e, q, g, -, -, he, hy⟩ := h
  let h₀ : discOver k k ⟶ torusScheme k M := e ≫ snd X (torusScheme k M)
  let a := (Spec.mapMulEquiv (R := k) (S := AddMonoidAlgebra k M) (T := PowerSeries k)).symm h₀
  have hg : loopMap g = puncturedDiscInclusion k k ≫ h₀ := by
    have h1 := congrArg (fun φ : puncturedDiscOver k k ⟶ X ⊗ torusScheme k M =>
      φ ≫ snd X (torusScheme k M)) he
    refine Eq.trans ?_ (h1.symm.trans (Category.assoc _ _ _))
    let x : puncturedDiscOver k k ⟶ X ⊗ torusScheme k M := q ≫ lift (openInclusion U) 1
    change loopMap g = (lift x (loopMap g) ≫ lift (fst (X ⊗ torusScheme k M) _ ≫ fst _ _)
      ((fst (X ⊗ torusScheme k M) _ ≫ snd _ _) * snd _ _)) ≫ snd _ _
    rw [Category.assoc, lift_snd, MonObj.comp_mul, lift_snd, lift_fst_assoc]
    simp only [x, Category.assoc, lift_snd, MonObj.comp_one, one_mul]
  have ha : Spec.mapMulEquiv (R := k) (S := AddMonoidAlgebra k M) (T := PowerSeries k) a = h₀ :=
    MulEquiv.apply_symm_apply _ _
  have hval : g.val = WithConv.toConv ((LaurentSeries.ofPowerSeriesAlgHom k k).comp a.ofConv) := by
    apply (Spec.mapMulEquiv (R := k) (S := AddMonoidAlgebra k M) (T := LaurentSeries k)).injective
    refine hg.trans ?_
    rw [← ha]
    apply Over.OverMorphism.ext
    exact (Spec.map_comp _ _).symm
  refine hy.symm.trans (congrArg Additive.ofMul ((QuotientGroup.eq_one_iff g).2
    ⟨Units.map (Spec.mapMulEquiv (R := k) (S := AddMonoidAlgebra k M)
      (T := PowerSeries k)).symm.toMonoidHom (toUnits h₀), Units.ext hval.symm⟩))

/-- Over a scheme with a uniformiser at every rational point, the trivial torsor is the section
through two base points. -/
theorem isFusionSection_trivial [IsAlgClosed k] [IsSeparated X.hom]
    (hX : ∀ p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X, ∃ t, IsUniformizerAt p t) :
    IsFusionSection (X := X) (0 : TorusGrassmannianPoints k M) 0
      (TrivialisedTorsor.Class.unit (torusScheme k M)
        (openInclusion (offGraphs (𝟙 (power X (ULift.{u} Bool)))))) := by
  intro z _
  let V := (lift (𝟙 X) (toUnit X ≫ z)).left ⁻¹ᵁ offGraphs (𝟙 (power X (ULift.{u} Bool)))
  have key : ∀ p, HasLoopClassAt
      (TrivialisedTorsor.trivial (torusScheme k M) (openInclusion V)) p 0 := fun p => by
    obtain ⟨t, ht⟩ := hX p
    have hmem : ∀ q, (puncturedDiscInclusion k k ≫ discMap ht).left q ∈ V := fun q => by
      refine mem_offGraphs.2 fun i ⟨w, hw⟩ =>
        LanglandsSatake.puncturedDisc_ne ht (coord z i) q ?_
      set x := (puncturedDiscInclusion k k ≫ discMap ht).left q
      have h1 := congrArg (fun v => (fst X (power X (ULift.{u} Bool))).left v) hw
      have h2 := congrArg (fun v => (snd X (power X (ULift.{u} Bool))).left v) hw
      simp only [← Scheme.Hom.comp_apply, ← Over.comp_left, graph, lift_fst, lift_snd] at h1 h2
      change _ = x at h1
      change w = _ at h2
      rw [← h1, h2]
      change (coord (𝟙 _) i).left (z.left ((toUnit X).left x)) = _
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ← coord_comp, Category.comp_id]
      exact congrArg (coord z i).left (Subsingleton.elim (α := PrimeSpectrum k) _ _)
    refine hasLoopClassAt_trivial ht
      (Over.homMk (IsOpenImmersion.lift V.ι (puncturedDiscInclusion k k ≫ discMap ht).left
        (Set.range_subset_iff.2 fun q => by simpa using hmem q)) ?_) (Over.OverMorphism.ext ?_)
    · change IsOpenImmersion.lift _ _ _ ≫ V.ι ≫ X.hom = _
      erw [IsOpenImmersion.lift_fac_assoc]
      exact Over.w _
    · exact IsOpenImmersion.lift_fac _ _ _
  exact ⟨TrivialisedTorsor.trivial (torusScheme k M) (openInclusion V),
    (TrivialisedTorsor.Class.pullbackOpen_trivial _ _).symm, key _, key _⟩

end Loop

/-- When the trivial torsor is a section through `a` and `b` and `X` has two different points,
`a` and `b` are the base point. -/
theorem eq_zero_of_isFusionSection_trivial [IsAlgClosed k] [Flat (torusScheme k M).hom]
    [LocallyOfFinitePresentation (torusScheme k M).hom] [IsSeparated X.hom]
    {a b : TorusGrassmannianPoints k M}
    (h : IsFusionSection (X := X) a b (TrivialisedTorsor.Class.unit (torusScheme k M)
      (openInclusion (offGraphs (𝟙 (power X (ULift.{u} Bool)))))))
    (z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X (ULift.{u} Bool))
    (hz : coord z ⟨false⟩ ≠ coord z ⟨true⟩) : a = 0 ∧ b = 0 := by
  obtain ⟨r, hr, ha, hb⟩ := h z hz
  have hr' : r.toClass = (TrivialisedTorsor.trivial (torusScheme k M)
      (openInclusion ((lift (𝟙 X) (toUnit X ≫ z)).left ⁻¹ᵁ
        offGraphs (𝟙 (power X (ULift.{u} Bool)))))).toClass :=
    hr.trans (TrivialisedTorsor.Class.pullbackOpen_trivial _ _)
  obtain ⟨i, hi⟩ := TrivialisedTorsor.toClass_eq_iff.1 hr'
  have key : ∀ {p y}, HasLoopClassAt r p y → y = 0 := fun ⟨t, ht, e, q, g, he, hq, hg, hy⟩ => by
    refine eq_zero_of_hasLoopClassAt_trivial ⟨t, ht, e ≫ i.hom.hom, q, g, ?_, hq, ?_, hy⟩
    · exact (Category.assoc _ _ _).trans ((congrArg (e ≫ ·) i.hom.hom_proj).trans he)
    · rw [← hi, ← Category.assoc, hg, Category.assoc, i.hom.act_hom, comp_lift_assoc]
      rw [lift_fst_assoc, lift_snd, Category.assoc]
  exact ⟨key ha, key hb⟩

/-! ### A loop class other than the base point -/

section Disc

open AlgebraicGeometry.PowerSeriesSpec LanglandsStatement.TorusDivisorTests

variable (k : Type) [Field k]

/-- The rational point of the formal disc. -/
def centre : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ TorusDivisorTests.discOver k :=
  Over.homMk (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := k)))) (by
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1)

/-- The rational point is the closed point. -/
theorem ratPointImage_centre : ratPointImage (centre k) = closedPt k := by
  have : IsSeparated (TorusDivisorTests.discOver k).hom :=
    inferInstanceAs (IsSeparated (Spec.map _))
  refine PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal ?_)
  exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).1
    (isClosed_singleton_ratPointImage (centre k))

/-- The local ring at the closed point is a discrete valuation ring. -/
theorem isDiscreteValuationRing_centre :
    IsDiscreteValuationRing
      ((TorusDivisorTests.discOver k).left.presheaf.stalk (ratPointImage (centre k))) := by
  rw [ratPointImage_centre]
  let S := (disc k).presheaf.stalk (closedPt k)
  have : (closedPt k).asIdeal.IsPrime := (closedPt k).isPrime
  let : Algebra (PowerSeries k) S := StructureSheaf.stalkAlgebra _ (closedPt k)
  have : IsLocalization.AtPrime S (closedPt k).asIdeal :=
    StructureSheaf.IsLocalization.to_stalk _ (closedPt k)
  have hne : (closedPt k).asIdeal ≠ ⊥ := IsDiscreteValuationRing.not_a_field (PowerSeries k)
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
    (CommRingCat.of (PowerSeries k)) hne S

/-- The trivial torsor trivialised by the coordinate `t` of the disc has the point `t⁻¹` of
`Gr` at the closed point, as the section on the disc is the trivialisation times `t⁻¹`, and not
the point `t` or the base point. -/
theorem hasLoopClassAt_coord :
    HasLoopClassAt (twisted (coordMap k)) (centre k) (cocharacterPoint k (-AddMonoidHom.id ℤ)) ∧
      ¬ HasLoopClassAt (twisted (coordMap k)) (centre k) (cocharacterPoint k (AddMonoidHom.id ℤ)) ∧
      ¬ HasLoopClassAt (twisted (coordMap k)) (centre k) 0 := by
  have := isDiscreteValuationRing_centre k
  have hc : HasCoefficientAt (twisted (coordMap k)) (ratPointImage (centre k))
      (AddMonoidHom.id ℤ) := by
    rw [ratPointImage_centre]
    exact hasCoefficientAt_coord k
  refine ⟨hasLoopClassAt_of_hasCoefficientAt hc, fun h => ?_, fun h => ?_⟩
  · refine TorusTests.cocharacterPoint_ne_zero (k := k) (M := ℤ)
      (lam := AddMonoidHom.id ℤ + AddMonoidHom.id ℤ) (χ := 1) (by simp) ?_
    rw [TorusTests.cocharacterPoint_add (k := k) (M := ℤ)]
    nth_rw 1 [eq_cocharacterPoint_of_hasLoopClassAt hc h]
    rw [← TorusTests.cocharacterPoint_add (k := k) (M := ℤ), neg_add_cancel,
      TorusTests.cocharacterPoint_zero (k := k) (M := ℤ)]
  · exact TorusTests.cocharacterPoint_ne_zero (k := k) (M := ℤ) (lam := -AddMonoidHom.id ℤ) (χ := 1)
      (by simp) (eq_cocharacterPoint_of_hasLoopClassAt hc h).symm

end Disc

/-! ### The involution of the Grassmannian over the square -/

section Exchange

variable [IsSeparated X.hom]

omit [IsSeparated X.hom] in
/-- The exchange of the square is an involution that swaps the coordinates. -/
theorem coord_comp_exchangePair
    (z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X (ULift.{u} Bool)) :
    coord (z ≫ exchangePair X) ⟨false⟩ = coord z ⟨true⟩ ∧
      coord (z ≫ exchangePair X) ⟨true⟩ = coord z ⟨false⟩ := by
  constructor <;> rw [exchangePair, coord_comp_powerMap] <;> rfl

omit [IsSeparated X.hom] in
/-- The exchange of the square is its own inverse. -/
theorem exchangePair_exchangePair :
    exchangePair X ≫ exchangePair X = 𝟙 (power X (ULift.{u} Bool)) :=
  exchangePair_comp_exchangePair

/-- The involution of the Grassmannian lies over the exchange of the two points of `X`. -/
theorem exchangeGrassmannian_comp_proj (G : Over (Spec (CommRingCat.of k))) [GrpObj G] :
    (exchangeGrassmannian X G).hom ≫ proj X G (ULift.{u} Bool) = proj X G (ULift.{u} Bool) ≫
      Functor.whiskerRight ((Scheme.schemePoints (.of k)).map (exchangePair X)) uliftFunctor :=
  rfl

/-- **It fixes what lies over two equal points of `X`, and nothing else.** -/
theorem exchangeGrassmannian_app_eq_self_iff (G : Over (Spec (CommRingCat.of k))) [GrpObj G]
    {R : CommAlgCat.{u} k} (y : (grassmannian X G (ULift.{u} Bool)).obj R) :
    (exchangeGrassmannian X G).hom.app R y = y ↔
      coord (Point.x y) ⟨false⟩ = coord (Point.x y) ⟨true⟩ := by
  have hx (i : ULift.{u} Bool) : coord (Point.x ((exchangeGrassmannian X G).hom.app R y)) i =
      coord (Point.x y) ⟨!i.down⟩ := coord_comp_powerMap _ _ i
  refine ⟨fun h => ?_, fun h => Point.ext_of_pullbackOpen (power_hom_ext fun i => (hx i).trans ?_)
    ((TrivialisedTorsor.Class.pullbackOpen_pullbackOpen _ _ _ _ _).trans
      ((TrivialisedTorsor.Class.pullbackOpen_congr _ (by simp) _).trans
        (TrivialisedTorsor.Class.pullbackOpen_id _ le_rfl)))⟩
  · simpa [h] using hx ⟨false⟩
  · obtain ⟨_ | _⟩ := i
    exacts [h.symm, h]

/-- It carries the unit section to the unit section. -/
theorem unit_comp_exchangeGrassmannian (G : Over (Spec (CommRingCat.of k))) [GrpObj G] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] :
    unit X G (ULift.{u} Bool) ≫ (exchangeGrassmannian X G).hom =
      Functor.whiskerRight ((Scheme.schemePoints (.of k)).map (exchangePair X)) uliftFunctor ≫
        unit X G (ULift.{u} Bool) := by
  ext R x
  exact congrArg (Point.mk _) (TrivialisedTorsor.Class.pullbackOpen_trivial _ _)

/-- The exchange of two sections is the diagonal map `Δ_σ` of the Grassmannian of the
factorisation property, followed by the change of base along `σ`. -/
theorem exchangeSection_eq_repeatCoordinates
    (s : TrivialisedTorsor.Class (torusScheme k M)
      (openInclusion (offGraphs (𝟙 (power X (ULift.{u} Bool)))))) :
    (Point.mk (𝟙 (power X (ULift.{u} Bool))) (exchangeSection s) :
        Point X (torusScheme k M) (ULift.{u} Bool) _) =
      ((Point.mk (𝟙 (power X (ULift.{u} Bool))) s).repeatCoordinates
        (φ := fun i : ULift.{u} Bool => ⟨!i.down⟩) (fun i => ⟨⟨!i.down⟩, by simp⟩)).map
          (exchangePair X) :=
  LanglandsStatement.exchangeSection_eq_repeatCoordinates s

/-- The involution of the points of the Grassmannian exchanges the two points of the curve. -/
theorem coordinate_exchange (y : PairPoint M X) : y.exchange.coordinate false = y.coordinate true ∧
    y.exchange.coordinate true = y.coordinate false :=
  ⟨PairPoint.coordinate_exchange y false, PairPoint.coordinate_exchange y true⟩

/-- The involution of the points of the Grassmannian and the one of its sections agree: exchanging
the value of a section at `z` gives the value of the exchanged section at the exchanged pair. -/
theorem exchange_sectionPoint
    (s : TrivialisedTorsor.Class (torusScheme k M)
      (openInclusion (offGraphs (𝟙 (power X (ULift.{u} Bool))))))
    (z : algSpecObj (CommAlgCat.of k k) ⟶ power X (ULift.{u} Bool)) :
    PairPoint.exchange (LanglandsSatake.sectionPoint s z) =
      LanglandsSatake.sectionPoint (exchangeSection s) (z ≫ exchangePair X) :=
  PairPoint.exchange_sectionPoint z

/-- Exchanging twice gives the section back. -/
theorem exchangeSection_exchangeSection
    (s : TrivialisedTorsor.Class (torusScheme k M)
      (openInclusion (offGraphs (𝟙 (power X (ULift.{u} Bool)))))) :
    exchangeSection (exchangeSection s) = s := by
  have h : (X ◁ exchangePair X) ≫ (X ◁ exchangePair X) = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp]
    rw [exchangePair_exchangePair]
    simp
  simp only [exchangeSection, TrivialisedTorsor.Class.pullbackOpen_pullbackOpen]
  exact (TrivialisedTorsor.Class.pullbackOpen_congr _ h _).trans
    (TrivialisedTorsor.Class.pullbackOpen_id _ le_rfl)

/-- The exchange fixes the unit section. -/
theorem exchangeSection_unit [Flat (torusScheme k M).hom]
    [LocallyOfFinitePresentation (torusScheme k M).hom] :
    exchangeSection (X := X) (TrivialisedTorsor.Class.unit (torusScheme k M) (openInclusion _)) =
      TrivialisedTorsor.Class.unit (torusScheme k M) (openInclusion _) :=
  TrivialisedTorsor.Class.pullbackOpen_trivial _ _

variable [IsAlgClosed k]

/-- A section through `a` and `b` is carried to one through `b` and `a`. -/
theorem isFusionSection_exchangeSection {a b : TorusGrassmannianPoints k M}
    {s : TrivialisedTorsor.Class (torusScheme k M)
      (openInclusion (offGraphs (𝟙 (power X (ULift.{u} Bool)))))}
    (h : IsFusionSection a b s) : IsFusionSection b a (exchangeSection s) :=
  h.exchange

/-- The involution exchanges the points with `a` first and `b` second with those with `b` first and
`a` second. -/
theorem exchange_mem_pairStratum_iff {a b : TorusGrassmannianPoints k M} {y : PairPoint M X} :
    y.exchange ∈ pairStratum a b ↔ y ∈ pairStratum b a :=
  PairPoint.exchange_mem_pairStratum_iff

variable [Module.Free ℤ M] [Module.Finite ℤ M]
  [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace X.left]

/-- A section through two different points is moved by the exchange. -/
theorem exchangeSection_ne {a b : TorusGrassmannianPoints k M} (hab : a ≠ b)
    {s : TrivialisedTorsor.Class (torusScheme k M)
      (openInclusion (offGraphs (𝟙 (power X (ULift.{u} Bool)))))}
    (h : IsFusionSection a b s) : exchangeSection s ≠ s := by
  intro he
  obtain ⟨z, hz⟩ := LanglandsSatake.exists_coord_ne (X := X)
  obtain ⟨r, hr, h1, -⟩ := h z hz
  obtain ⟨r', hr', h2, -⟩ := (he ▸ h.exchange) z hz
  have := ClassicalLanglands.CurveBridge.isIntegral_of_connectedSpace X.hom
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := LanglandsSatake.nonempty_slice_offGraphs z
  exact hab (((LanglandsSatake.hasLoopClassAt_iff_loopClass _ hr a).1 h1).symm.trans
    ((LanglandsSatake.hasLoopClassAt_iff_loopClass _ hr' b).1 h2))

/-- A torsor has at most one loop class at a point, whatever the uniformiser and the loop. -/
theorem hasLoopClassAt_singleValued {U : X.left.Opens}
    {r : TrivialisedTorsor (torusScheme k M) (openInclusion U)}
    {p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {y y' : TorusGrassmannianPoints k M}
    (h : HasLoopClassAt r p y) (h' : HasLoopClassAt r p y') : y = y' :=
  LanglandsSatake.hasLoopClassAt_unique h h'

/-- Every torsor trivialised on a non-empty open set has a loop class at each rational point. -/
theorem exists_hasLoopClassAt {U : X.left.Opens} [Nonempty U]
    (r : TrivialisedTorsor (torusScheme k M) (openInclusion U))
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    ∃! y, HasLoopClassAt r p y :=
  LanglandsSatake.existsUnique_hasLoopClassAt r p

/-- Any two points lie on a fusion section, and only for two base points is it the trivial one. -/
theorem exists_isFusionSection_ne_unit [Flat (torusScheme k M).hom]
    [LocallyOfFinitePresentation (torusScheme k M).hom] (a b : TorusGrassmannianPoints k M) :
    ∃ s, IsFusionSection (X := X) a b s ∧
      (a ≠ 0 →
        s ≠ TrivialisedTorsor.Class.unit (torusScheme k M) (openInclusion (offGraphs _))) := by
  obtain ⟨s, hs⟩ := exists_isFusionSection X a b
  refine ⟨s, hs, fun ha he => ha ?_⟩
  subst he
  have := ClassicalLanglands.CurveBridge.isIntegral_of_connectedSpace X.hom
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  obtain ⟨z, hz⟩ := LanglandsSatake.exists_coord_ne (X := X)
  have := LanglandsSatake.nonempty_slice_offGraphs z
  have h := ((LanglandsSatake.isFusionSection_iff_loopClass a b _).1 hs z hz).1
  rw [fibreClass, TrivialisedTorsor.Class.pullbackOpen_trivial, LanglandsSatake.loopClass_unit] at h
  exact h.symm

/-- The section through two points is unique, so the choice of `s` in fusion is harmless. -/
theorem existsUnique_section (a b : TorusGrassmannianPoints k M) :
    ∃! s, IsFusionSection (X := X) a b s := by
  have := ClassicalLanglands.CurveBridge.isIntegral_of_connectedSpace X.hom
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  exact LanglandsSatake.existsUnique_isFusionSection a b

/-- Through any two points there is a section; the exchange carries it to the section through the
points in the other order, and fixes it only if they are equal. -/
theorem exists_exchangeSection (a b : TorusGrassmannianPoints k M) :
    ∃ s s', IsFusionSection (X := X) a b s ∧ IsFusionSection (X := X) b a s' ∧
      exchangeSection s = s' ∧ (exchangeSection s = s ↔ a = b) := by
  obtain ⟨s, hs, hu⟩ := existsUnique_section (X := X) a b
  refine ⟨s, exchangeSection s, hs, hs.exchange, rfl,
    fun h => by_contra fun hab => exchangeSection_ne hab hs h, ?_⟩
  rintro rfl
  exact hu _ hs.exchange

/-- On the Grassmannian of a torus with two different points the exchange moves some section. -/
theorem exists_exchangeSection_ne {a b : TorusGrassmannianPoints k M} (hab : a ≠ b) :
    ∃ s : TrivialisedTorsor.Class (torusScheme k M)
      (openInclusion (offGraphs (𝟙 (power X (ULift.{u} Bool))))), exchangeSection s ≠ s :=
  let ⟨s, _, _, _, _, h⟩ := exists_exchangeSection (X := X) a b
  ⟨s, fun hs => hab (h.1 hs)⟩

/-- On the diagonal the section through `a` and `b` goes through `a + b`. -/
theorem exists_hasLoopClassAt_add {a b : TorusGrassmannianPoints k M}
    {s : TrivialisedTorsor.Class (torusScheme k M)
      (openInclusion (offGraphs (𝟙 (power X (ULift.{u} Bool)))))} (h : IsFusionSection a b s)
    (z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X (ULift.{u} Bool))
    (hz : coord z ⟨false⟩ = coord z ⟨true⟩) :
    ∃ r, TrivialisedTorsor.toClass r = fibreClass s z ∧
      HasLoopClassAt r (coord z ⟨false⟩) (a + b) := by
  obtain ⟨s', hs', hd⟩ := exists_isFusionSection_add X a b
  exact (existsUnique_section a b).unique hs' h ▸ hd z hz

/-- A section goes through at most one pair of points. -/
theorem isFusionSection_pair_unique {a b a' b' : TorusGrassmannianPoints k M}
    {s : TrivialisedTorsor.Class (torusScheme k M)
      (openInclusion (offGraphs (𝟙 (power X (ULift.{u} Bool)))))}
    (h : IsFusionSection a b s) (h' : IsFusionSection a' b' s) : (a, b) = (a', b') := by
  have := ClassicalLanglands.CurveBridge.isIntegral_of_connectedSpace X.hom
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  obtain ⟨z, hz⟩ := LanglandsSatake.exists_coord_ne (X := X)
  have h₁ := (LanglandsSatake.isFusionSection_iff_loopClass a b s).1 h z hz
  have h₂ := (LanglandsSatake.isFusionSection_iff_loopClass a' b' s).1 h' z hz
  exact Prod.ext (h₁.1.symm.trans h₂.1) (h₁.2.symm.trans h₂.2)

end Exchange

section Divisor

variable [IsSeparated X.hom] [IsAlgClosed k] [Module.Free ℤ M] [Module.Finite ℤ M]
  [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace X.left] [IsIntegral X.left]
  [IsLocallyNoetherian X.left]

open scoped Classical in
/-- The section through `t^{-l}` and `t^{-m}` is the one whose divisor over a pair of points
`(x₁, x₂)` of the curve, equal or not, is `l x₁ + m x₂`. -/
theorem exists_isFusionSection_divisor (l m : M →+ ℤ) :
    ∃ s, IsFusionSection (X := X) (cocharacterPoint k (-l)) (cocharacterPoint k (-m)) s ∧
      ∀ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X (ULift.{u} Bool),
        ∃ r, TrivialisedTorsor.toClass r = fibreClass s z ∧
          ∀ p, HasCoefficientAt r (ratPointImage p)
            ((if coord z ⟨false⟩ = p then l else 0) + if coord z ⟨true⟩ = p then m else 0) := by
  obtain ⟨s, hs⟩ := exists_hasCoefficientAt_fibreClass (X := X)
    fun i : ULift.{u} Bool => if i.down then m else l
  have hsum : ∀ (z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X (ULift.{u} Bool)) p,
      (∑ i : ULift.{u} Bool, if coord z i = p then (if i.down then m else l) else 0) =
      (if coord z ⟨false⟩ = p then l else 0) + if coord z ⟨true⟩ = p then m else 0 := fun z p => by
    rw [show (Finset.univ : Finset (ULift.{u} Bool)) = {⟨false⟩, ⟨true⟩} by
      ext ⟨i⟩; cases i <;> simp, Finset.sum_pair (by simp)]
    simp
  simp only [hsum] at hs
  refine ⟨s, fun z hne => ?_, hs⟩
  obtain ⟨r, hr, hc⟩ := hs z
  refine ⟨r, hr, ?_, ?_⟩
  · simpa [Ne.symm hne] using hasLoopClassAt_of_hasCoefficientAt_of_smooth (hc (coord z ⟨false⟩))
  · simpa [hne] using hasLoopClassAt_of_hasCoefficientAt_of_smooth (hc (coord z ⟨true⟩))

end Divisor

/-! ### Horizontal functions -/

section Horizontal

attribute [local instance] sectionsAlgebra

/-- The constants are horizontal. -/
theorem algebraMap_mem_horizontalFunctions (c : k) :
    algebraMap k Γ(X.left, ⊤) c ∈ horizontalFunctions X := by
  simp only [horizontalFunctions, Submodule.mem_iInf, LinearMap.mem_ker]
  intro U θ
  change vectorFieldApply θ (restrictSections X (le_top : U ≤ ⊤) (algebraMap k _ c)) = 0
  rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul]
  have h := vectorFieldApply_mul θ (1 : Γ(X.left, U)) 1
  rw [one_mul, one_mul, left_eq_add] at h
  rw [h, smul_zero]

/-- The function one is horizontal. -/
theorem one_mem_horizontalFunctions : (1 : Γ(X.left, ⊤)) ∈ horizontalFunctions X := by
  rw [← map_one (algebraMap k Γ(X.left, ⊤))]
  exact algebraMap_mem_horizontalFunctions 1

/-- A product of horizontal functions is horizontal, so they form a subalgebra. -/
theorem mul_mem_horizontalFunctions {f g : Γ(X.left, ⊤)} (hf : f ∈ horizontalFunctions X)
    (hg : g ∈ horizontalFunctions X) : f * g ∈ horizontalFunctions X := by
  simp only [horizontalFunctions, Submodule.mem_iInf, LinearMap.mem_ker] at hf hg ⊢
  intro U θ
  change vectorFieldApply θ (restrictSections X (le_top : U ≤ ⊤) (f * g)) = 0
  rw [map_mul, vectorFieldApply_mul]
  have h1 : vectorFieldApply θ (restrictSections X (le_top : U ≤ ⊤) f) = 0 := hf U θ
  have h2 : vectorFieldApply θ (restrictSections X (le_top : U ≤ ⊤) g) = 0 := hg U θ
  rw [h1, h2, mul_zero, mul_zero, add_zero]

/-- On a connected smooth scheme over an algebraically closed field of characteristic zero the
horizontal functions are exactly the constants. -/
theorem mem_horizontalFunctions_iff [IsAlgClosed k] [CharZero k] [Smooth X.hom]
    [ConnectedSpace X.left] {f : Γ(X.left, ⊤)} :
    f ∈ horizontalFunctions X ↔ ∃ c : k, algebraMap k Γ(X.left, ⊤) c = f := by
  refine ⟨fun h => ?_, fun ⟨c, hc⟩ => hc ▸ algebraMap_mem_horizontalFunctions c⟩
  obtain ⟨c, hc⟩ := LanglandsSatake.exists_eq_algebraMap_of_mem_horizontalFunctions h
  exact ⟨c, hc.symm⟩

open DifferentialOperatorSheafTests in
/-- The coordinate of the affine line is not horizontal. -/
theorem coordinate_not_horizontal :
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv.hom Polynomial.X ∉
      horizontalFunctions
        (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))))) := by
  intro h
  simp only [horizontalFunctions, Submodule.mem_iInf, LinearMap.mem_ker] at h
  have hd : derivationOperator (k := k) (A := Polynomial k) Polynomial.derivative' ∈
      vectorFields (specOver k (Polynomial k)) ⊤ :=
    fun V a b => germ_injective fun x => localDerivation_mul _ (germ a x) (germ b x)
  have h0 : (derivationOperator (k := k) (A := Polynomial k) Polynomial.derivative').1 ⟨⊤, le_rfl⟩
      (restrictSections (specOver k (Polynomial k)) le_rfl
        ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv.hom Polynomial.X)) = 0 :=
    h ⊤ ⟨_, hd⟩
  rw [restrictSections_self, derivationOperator_apply] at h0
  have h1 := congrArg (fun f : Γ(Spec (CommRingCat.of (Polynomial k)), ⊤) =>
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).hom.hom f) h0
  simp at h1

end Horizontal

/-! ### An explicit section over the square of the affine line -/

section Pair

/-- Restrictions of maps to open sets compose. -/
theorem openRestriction_comp {Y Y' Y'' : Over (Spec (CommRingCat.of k))}
    {f : Y' ⟶ Y} {g : Y'' ⟶ Y'} {φ : Y'' ⟶ Y} (hφ : g ≫ f = φ) {U : Y.left.Opens}
    {U' : Y'.left.Opens} {U'' : Y''.left.Opens} (h : U' ≤ f.left ⁻¹ᵁ U) (h' : U'' ≤ g.left ⁻¹ᵁ U')
    (h'' : U'' ≤ φ.left ⁻¹ᵁ U) :
    openRestriction g h' ≫ openRestriction f h = openRestriction φ h'' :=
  hom_ext_openInclusion (by
    rw [Category.assoc, openRestriction_comp_inclusion, openRestriction_comp_inclusion,
      ← Category.assoc, openRestriction_comp_inclusion, Category.assoc, hφ])

variable [IsSeparated X.hom] [AddGroup.FG M]

/-- Off the two graphs a point `x` of the curve differs from the point `x_b` of the pair. -/
theorem offGraphs_le_pair (b : Bool) :
    offGraphs (𝟙 (power X (ULift.{u} Bool))) ≤
      (X ◁ coord (𝟙 (power X (ULift.{u} Bool))) ⟨b⟩).left ⁻¹ᵁ diagonalComplement X := fun y hy =>
  (mem_offGraphs_iff_forall _ y).1 hy ⟨b⟩

/-- The trivial torsor, trivialised off the two graphs by the value `δ(x, x_b)` of a map `δ` from
the pairs of different points to the torus. -/
def pairSection (δ : Over.mk ((diagonalComplement X).ι ≫ (X ⊗ X).hom) ⟶ torusScheme k M)
    (b : Bool) : TrivialisedTorsor.Class (torusScheme k M)
      (openInclusion (offGraphs (𝟙 (power X (ULift.{u} Bool))))) :=
  TrivialisedTorsor.toClass (TorusDivisorTests.twisted
    (openRestriction (X ◁ coord (𝟙 (power X (ULift.{u} Bool))) ⟨b⟩) (offGraphs_le_pair b) ≫ δ))

/-- The exchange carries the section given by `δ(x, x₁)` to the one given by `δ(x, x₂)`, and
back. -/
theorem exchangeSection_pairSection
    (δ : Over.mk ((diagonalComplement X).ι ≫ (X ⊗ X).hom) ⟶ torusScheme k M) (b : Bool) :
    exchangeSection (pairSection δ b) = pairSection δ (!b) := by
  refine (TrivialisedTorsorTests.pullback_twisted _ _ _ _).trans
    (congrArg (fun g => (TorusDivisorTests.twisted g).toClass) ?_)
  rw [← Category.assoc]
  refine congrArg (· ≫ δ) (hom_ext_openInclusion ?_)
  simp only [Category.assoc, openRestriction_comp_inclusion]
  rw [← Category.assoc, openRestriction_comp_inclusion, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, ← coord_comp, Category.comp_id]
  refine congrArg (fun f => openInclusion _ ≫ X ◁ f) ?_
  have h := coord_comp_powerMap (X := X) (fun i : ULift.{u} Bool => (⟨!i.down⟩ : ULift.{u} Bool))
    (𝟙 _) ⟨b⟩
  rwa [Category.id_comp] at h

end Pair

section AffineLine

open DifferentialOperatorSheafTests (specOver)

attribute [local instance] sectionsAlgebra

variable (k) in
/-- The affine line. -/
abbrev line : Over (Spec (CommRingCat.of k)) := specOver k (Polynomial k)

/-- Maps into an affine scheme agree when they agree on the functions. -/
theorem hom_ext_specOver {A : Type u} [CommRing A] [Algebra k A]
    {T : Over (Spec (CommRingCat.of k))}
    {f g : T ⟶ specOver k A}
    (h : ∀ a : A, f.left.appTop ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) =
      g.left.appTop ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) : f = g := by
  have : IsAffine (specOver k A).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of A)))
  refine Over.OverMorphism.ext (ext_of_isAffine ?_)
  refine CommRingCat.hom_ext (RingHom.ext fun s => ?_)
  obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of A)).inv).2 s
  exact h a

/-- The constants of a scheme over `k`. -/
theorem algebraMap_top (T : Over (Spec (CommRingCat.of k))) (c : k) :
    algebraMap k Γ(T.left, ⊤) c = T.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) := by
  have h : T.hom.appLE ⊤ ⊤ (le_top.trans_eq T.hom.preimage_top.symm) = T.hom.appTop := by
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    rfl
  change ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ T.hom.appLE ⊤ ⊤ _).hom c = _
  rw [h]
  rfl

/-- Pullback of functions preserves constants. -/
theorem appTop_constant {S T : Over (Spec (CommRingCat.of k))} (f : T ⟶ S) (c : k) :
    f.left.appTop (algebraMap k Γ(S.left, ⊤) c) = algebraMap k Γ(T.left, ⊤) c := by
  rw [algebraMap_top, algebraMap_top, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
  exact congrArg (fun g : T.left ⟶ Spec (CommRingCat.of k) =>
    g.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) (Over.w f)

/-- The constants of an affine scheme. -/
theorem specIso_inv_algebraMap {A : Type u} [CommRing A] [Algebra k A] (c : k) :
    (Scheme.ΓSpecIso (CommRingCat.of A)).inv (algebraMap k A c) =
      algebraMap k Γ((specOver k A).left, ⊤) c := by
  rw [algebraMap_top]
  exact congrArg (fun φ => φ.hom c)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k A)))

/-- Constants on an affine scheme go to constants. -/
theorem appTop_algebraMap {A : Type u} [CommRing A] [Algebra k A]
    {T : Over (Spec (CommRingCat.of k))}
    (f : T ⟶ specOver k A) (c : k) :
    f.left.appTop ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (algebraMap k A c)) =
      algebraMap k Γ(T.left, ⊤) c :=
  (congrArg f.left.appTop.hom (specIso_inv_algebraMap c)).trans (appTop_constant f c)

/-- Maps into the line agree when they agree on the coordinate. -/
theorem hom_ext_line {T : Over (Spec (CommRingCat.of k))} {f g : T ⟶ line k}
    (h : f.left.appTop ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv Polynomial.X) =
      g.left.appTop ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv Polynomial.X)) :
    f = g := by
  refine hom_ext_specOver fun a => ?_
  have : (f.left.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv.hom) =
      g.left.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv.hom :=
    Polynomial.ringHom_ext (fun c => by
      rw [Polynomial.C_eq_algebraMap]
      exact (appTop_algebraMap f c).trans (appTop_algebraMap g c).symm) h
  exact RingHom.congr_fun this a

end AffineLine

section Line

open LanglandsSatake

attribute [local instance] sectionsAlgebra

variable (k : Type) [Field k]

/-- The map to `𝔾_m` given by an invertible function on an open set. -/
def unitMap {Y : Over (Spec (CommRingCat.of k))} {U : Y.left.Opens} (u : Γ(Y.left, U)ˣ) :
    Over.mk (U.ι ≫ Y.hom) ⟶ torusScheme k ℤ :=
  (SplitTorus.charactersEquiv ℤ (openOver U)).symm
    (zpowersHom _ (Units.map U.topIso.inv.hom.toMonoidHom u))

/-- Its characters are the powers of the function. -/
theorem characterValue_unitMap {Y : Over (Spec (CommRingCat.of k))} {U : Y.left.Opens}
    (u : Γ(Y.left, U)ˣ) (n : ℤ) :
    characterValue (unitMap k u) n = ((u ^ n : Γ(Y.left, U)ˣ) : Γ(Y.left, U)) := by
  rw [characterValue_eq_charactersEquiv, unitMap, MulEquiv.apply_symm_apply, zpowersHom_apply,
    toAdd_ofAdd, ← map_zpow]
  exact U.topIso.inv_hom_id_apply _

variable {k} in
/-- The coordinate of a point of the affine line. -/
def lineCoord {T : Over (Spec (CommRingCat.of k))} (f : T ⟶ line k) : Γ(T.left, ⊤) :=
  f.left.appTop ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv Polynomial.X)

instance : IsSeparated (line k).hom := inferInstanceAs (IsSeparated (Spec.map _))

/-- The difference of the coordinates of two points of the affine line. -/
def lineDifference : Γ((line k ⊗ line k).left, ⊤) :=
  lineCoord (fst (line k) (line k)) - lineCoord (snd (line k) (line k))

variable {k} in
/-- The coordinate of a composite. -/
theorem lineCoord_comp {T T' : Over (Spec (CommRingCat.of k))} (g : T' ⟶ T) (f : T ⟶ line k) :
    lineCoord (g ≫ f) = g.left.appTop (lineCoord f) :=
  rfl

/-- The difference is invertible at the pairs of different points. -/
theorem diagonalComplement_le_basicOpen :
    diagonalComplement (line k) ≤
      (line k ⊗ line k).left.basicOpen (lineDifference k) := fun y hy => by
  by_contra hd
  let P := line k ⊗ line k
  let φ : Spec (P.left.residueField y) ⟶ P.left := P.left.fromSpecResidueField y
  let ψ : Over.mk (φ ≫ P.hom) ⟶ P := Over.homMk φ rfl
  have h0 : φ.appTop (lineDifference k) = 0 := by
    rw [← basicOpen_eq_bot_iff, ← Scheme.Hom.preimage_basicOpen_top]
    refine TopologicalSpace.Opens.ext (Set.eq_empty_of_forall_notMem fun s hs => hd ?_)
    have h := P.left.fromSpecResidueField_apply y s
    exact h ▸ hs
  have h1 : ψ ≫ fst _ _ = ψ ≫ snd _ _ := hom_ext_line (sub_eq_zero.1 (by
    change lineCoord _ - lineCoord _ = 0
    rw [lineCoord_comp, lineCoord_comp, ← map_sub]
    exact h0))
  refine hy ⟨(ψ ≫ fst _ _).left (IsLocalRing.closedPoint _), ?_⟩
  have h2 : (ψ ≫ fst _ _) ≫ lift (𝟙 (line k)) (𝟙 (line k)) = ψ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.comp_id]
    · rw [Category.assoc, lift_snd, Category.comp_id, h1]
  exact (congrArg (fun f : Over.mk (φ ≫ P.hom) ⟶ P => f.left (IsLocalRing.closedPoint _)) h2).trans
    (P.left.fromSpecResidueField_apply y _)

/-- The difference as an invertible function on the pairs of different points. -/
def differenceUnit : Γ((line k ⊗ line k).left, diagonalComplement (line k))ˣ :=
  IsUnit.unit (a := (line k ⊗ line k).left.presheaf.map
    (homOfLE (le_top : diagonalComplement (line k) ≤ ⊤)).op (lineDifference k))
    ((line k ⊗ line k).left.toRingedSpace.isUnit_of_isUnit_germ _ _ fun y hy => by
      have h := (Scheme.mem_basicOpen_top _ _ _).1 (diagonalComplement_le_basicOpen k hy)
      change IsUnit ((line k ⊗ line k).left.presheaf.germ _ y hy _)
      rwa [TopCat.Presheaf.germ_res_apply])

/-- The trivial `𝔾_m`-torsor on the line times the pairs of its points `(x₁, x₂)`, trivialised off
the two graphs by the function `x - x₁`, or `x - x₂` for the label `true`. -/
def lineSection (b : Bool) : TrivialisedTorsor.Class (torusScheme k ℤ)
    (openInclusion (offGraphs (𝟙 (power (line k) (ULift Bool))))) :=
  pairSection (unitMap k (differenceUnit k)) b

/-- Exchange carries `x - x₁` to `x - x₂` and back. -/
theorem exchangeSection_lineSection (b : Bool) :
    exchangeSection (lineSection k b) = lineSection k (!b) :=
  exchangeSection_pairSection _ b

/-- The coordinate of a rational point. -/
def pointCoord (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ line k) : k :=
  (Scheme.ΓSpecIso (CommRingCat.of k)).hom (lineCoord p)

/-- The coordinate of a rational point, as a function on the spectrum of the field. -/
theorem lineCoord_rational (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ line k) :
    lineCoord p = (Scheme.ΓSpecIso (CommRingCat.of k)).inv (pointCoord k p) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).hom_inv_id_apply _).symm

open FormalDiscAtPointTests in
/-- A rational point of the line is given by its coordinate. -/
theorem eq_point (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ line k) :
    p = point k (pointCoord k p) := by
  refine hom_ext_line ((lineCoord_rational k p).trans ?_)
  have h := congrArg (fun φ => φ.hom Polynomial.X)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Polynomial.evalRingHom (pointCoord k p))))
  refine Eq.trans ?_ h
  exact congrArg (Scheme.ΓSpecIso (CommRingCat.of k)).inv Polynomial.eval_X.symm

/-- The coordinate of a constant point is constant. -/
theorem lineCoord_const {T : Over (Spec (CommRingCat.of k))}
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ line k) :
    lineCoord (toUnit T ≫ p) = algebraMap k Γ(T.left, ⊤) (pointCoord k p) := by
  rw [lineCoord_comp, lineCoord_rational, algebraMap_top]
  exact congrArg (fun g : T.left ⟶ Spec (CommRingCat.of k) =>
    g.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv (pointCoord k p)))
    ((Category.comp_id _).symm.trans (Over.w (toUnit T)))

/-- The function `x - x_b` on the line, for a rational point `x_b`. -/
theorem slice_lineDifference (z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ line k) :
    (lift (𝟙 (line k)) (toUnit (line k) ≫ z)).left.appTop (lineDifference k) =
      (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv
        (Polynomial.X - Polynomial.C (pointCoord k z)) := by
  rw [lineDifference, map_sub, ← lineCoord_comp, ← lineCoord_comp, lift_fst, lift_snd,
    lineCoord_const, map_sub]
  refine congrArg₂ (· - ·) ?_ (specIso_inv_algebraMap _).symm
  exact congrArg (fun φ : Γ((line k).left, ⊤) ⟶ Γ((line k).left, ⊤) => φ.hom _)
    (Scheme.Hom.id_appTop (X := (line k).left))

instance : IsIntegral (line k).left :=
  inferInstanceAs (IsIntegral (Spec (CommRingCat.of (Polynomial k))))

instance : IsLocallyNoetherian (line k).left :=
  inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of (Polynomial k))))

open FormalDiscAtPointTests in
/-- The local ring at a rational point is a discrete valuation ring. -/
theorem isDiscreteValuationRing_line (a : k) : IsDiscreteValuationRing
    ((line k).left.presheaf.stalk (ratPointImage (X := line k) (point k a))) := by
  let p : PrimeSpectrum (Polynomial k) := ratPointImage (X := line k) (point k a)
  let S := (Spec (CommRingCat.of (Polynomial k))).presheaf.stalk p
  have : p.asIdeal.IsPrime := p.isPrime
  let : Algebra (Polynomial k) S := StructureSheaf.stalkAlgebra _ p
  have : IsLocalization.AtPrime S p.asIdeal := StructureSheaf.IsLocalization.to_stalk _ p
  have hne : p.asIdeal ≠ ⊥ := by
    rw [show p.asIdeal = _ from asIdeal_point k a, Ne, Ideal.span_singleton_eq_bot]
    exact Polynomial.X_sub_C_ne_zero a
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
    (CommRingCat.of (Polynomial k)) hne S

open FormalDiscAtPointTests in
/-- At the point `a` the function `x - a` is irreducible. -/
theorem irreducible_germ (a : k) :
    Irreducible ((line k).left.presheaf.germ ⊤ (ratPointImage (X := line k) (point k a)) trivial
      ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv
        (Polynomial.X - Polynomial.C a))) := by
  have := isDiscreteValuationRing_line k a
  refine (IsDiscreteValuationRing.irreducible_iff_uniformizer _).2 ?_
  exact (isUniformizerAt_line k a).span_eq.symm

open FormalDiscAtPointTests in
/-- At the other points the function `x - c` is invertible. -/
theorem isUnit_germ {a c : k} (h : a ≠ c) :
    IsUnit ((line k).left.presheaf.germ ⊤ (ratPointImage (X := line k) (point k a)) trivial
      ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv
        (Polynomial.X - Polynomial.C c))) := by
  let p : PrimeSpectrum (Polynomial k) := ratPointImage (X := line k) (point k a)
  let S := (Spec (CommRingCat.of (Polynomial k))).presheaf.stalk p
  have : p.asIdeal.IsPrime := p.isPrime
  let : Algebra (Polynomial k) S := StructureSheaf.stalkAlgebra _ p
  have : IsLocalization.AtPrime S p.asIdeal := StructureSheaf.IsLocalization.to_stalk _ p
  refine IsLocalization.map_units S (⟨Polynomial.X - Polynomial.C c, fun hm => h ?_⟩ :
    p.asIdeal.primeCompl)
  rw [show p.asIdeal = _ from asIdeal_point k a] at hm
  have h1 := Polynomial.dvd_iff_isRoot.1 (Ideal.mem_span_singleton.1 hm)
  rwa [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_eq_zero] at h1

open FormalDiscAtPointTests in
/-- The point `a` has coordinate `a`. -/
theorem pointCoord_point (a : k) : pointCoord k (point k a) = a := by
  have h := congrArg (fun φ => φ.hom Polynomial.X)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Polynomial.evalRingHom a)))
  refine (congrArg (Scheme.ΓSpecIso (CommRingCat.of k)).hom h.symm).trans ?_
  exact ((Scheme.ΓSpecIso (CommRingCat.of k)).inv_hom_id_apply _).trans Polynomial.eval_X

open FormalDiscAtPointTests in
/-- On the slice through a rational point the powers of the difference have their only zero or pole
at this point. -/
theorem ord_slice_differenceUnit (x p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ line k)
    {U : (line k).left.Opens} [Nonempty U]
    (h : U ≤ (lift (𝟙 (line k)) (toUnit (line k) ≫ x)).left ⁻¹ᵁ diagonalComplement (line k))
    (n : ℤ) [Decidable (x = p)] :
    Scheme.ord ((line k).left.germToFunctionField U
      ((lift (𝟙 (line k)) (toUnit (line k) ≫ x)).left.appLE (diagonalComplement (line k)) U h
        ((differenceUnit k ^ n : Γ((line k ⊗ line k).left, diagonalComplement (line k))ˣ) :
          Γ((line k ⊗ line k).left, diagonalComplement (line k))))) (ratPointImage p) =
      if x = p then n else 0 := by
  let σ := lift (𝟙 (line k)) (toUnit (line k) ≫ x)
  let ρ := σ.left.appLE (diagonalComplement (line k)) U h
  let v : Γ((line k).left, U)ˣ := Units.map ρ.hom.toMonoidHom (differenceUnit k)
  have : Nonempty (⊤ : (line k).left.Opens) := ⟨⟨genericPoint (line k).left, trivial⟩⟩
  have hv : (v : Γ((line k).left, U)) = (line k).left.presheaf.map (homOfLE le_top).op
      ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv
        (Polynomial.X - Polynomial.C (pointCoord k x))) := by
    rw [← slice_lineDifference]
    change σ.left.appLE (diagonalComplement (line k)) U h ((line k ⊗ line k).left.presheaf.map
      (homOfLE (le_top : diagonalComplement (line k) ≤ ⊤)).op (lineDifference k)) = _
    rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
    delta Scheme.Hom.appLE
    rfl
  have h1 := ord_germToFunctionField_prod_zpow (x := ratPointImage p) (fun _ : Unit => v) fun _ => n
  rw [Finset.univ_unique, Finset.prod_singleton, Finset.sum_singleton, hv,
    germToFunctionField_res] at h1
  have h2 : ((v ^ n : Γ((line k).left, U)ˣ) : Γ((line k).left, U)) =
      ρ ((differenceUnit k ^ n : Γ((line k ⊗ line k).left, diagonalComplement (line k))ˣ) :
          Γ((line k ⊗ line k).left, diagonalComplement (line k))) :=
    congrArg Units.val (map_zpow (Units.map ρ.hom.toMonoidHom) _ n).symm
  refine (congrArg (fun s => Scheme.ord ((line k).left.germToFunctionField U s)
    (ratPointImage p)) h2.symm).trans (h1.trans ?_)
  obtain ⟨a, rfl⟩ : ∃ a, p = point k a := ⟨_, eq_point k p⟩
  have := isDiscreteValuationRing_line k a
  split_ifs with hx
  · rw [hx, pointCoord_point, ord_germToFunctionField_of_irreducible (V := ⊤)
      (show ratPointImage (X := line k) (point k a) ∈ (⊤ : (line k).left.Opens) from trivial) _
      (irreducible_germ k a), mul_one]
  · rw [ord_germToFunctionField_of_isUnit (V := ⊤)
      (show ratPointImage (X := line k) (point k a) ∈ (⊤ : (line k).left.Opens) from trivial) _
      (isUnit_germ k fun h' => hx ?_), mul_zero]
    rw [h']
    exact eq_point k x

/-- The order of the fibre of the section over a pair of points. -/
theorem exists_hasCoefficientAt_lineSection (b : Bool)
    (z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power (line k) (ULift Bool)) :
    ∃ r, TrivialisedTorsor.toClass r = fibreClass (lineSection k b) z ∧
      ∀ p, HasCoefficientAt r (ratPointImage p)
        (open scoped Classical in if coord z ⟨b⟩ = p then AddMonoidHom.id ℤ else 0) := by
  classical
  let f : line k ⟶ line k ⊗ power (line k) (ULift Bool) :=
    lift (𝟙 (line k)) (toUnit (line k) ≫ z)
  let U := f.left ⁻¹ᵁ offGraphs (𝟙 (power (line k) (ULift Bool)))
  have : Nonempty U := by
    refine ⟨⟨genericPoint (line k).left,
      (mem_preimage_slice_offGraphs_iff z (IsLocalRing.closedPoint k)).2 fun i hi => ?_⟩⟩
    obtain ⟨a, ha⟩ : ∃ a, coord z i = FormalDiscAtPointTests.point k a := ⟨_, eq_point k _⟩
    have h := isDiscreteValuationRing_line k a
    rw [← ha, show ratPointImage (coord z i) = genericPoint (line k).left from hi.symm] at h
    exact IsDiscreteValuationRing.not_isField ((line k).left.presheaf.stalk (genericPoint _))
      (Field.toIsField (line k).left.functionField)
  refine ⟨TorusDivisorTests.twisted _, (TrivialisedTorsorTests.pullback_twisted _ _ _ _).symm,
    fun p => TorusDivisorTests.hasCoefficientAt_twisted _ _ _ fun n => ?_⟩
  have hσ : f ≫ line k ◁ coord (𝟙 _) ⟨b⟩ = lift (𝟙 (line k)) (toUnit (line k) ≫ coord z ⟨b⟩) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [f]
    · simp only [f, Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd]
      rw [← coord_comp, Category.comp_id]
  have hU : U ≤ (lift (𝟙 (line k)) (toUnit (line k) ≫ coord z ⟨b⟩)).left ⁻¹ᵁ
      diagonalComplement (line k) := by
    rw [← hσ]
    intro y hy
    have hy' : f.left y ∈ offGraphs (𝟙 (power (line k) (ULift Bool))) := hy
    exact offGraphs_le_pair (X := line k) b hy'
  have hg := openRestriction_comp hσ (offGraphs_le_pair b)
    (show U ≤ f.left ⁻¹ᵁ offGraphs (𝟙 (power (line k) (ULift Bool))) from le_rfl) hU
  have hc := ord_slice_differenceUnit k (coord z ⟨b⟩) p hU n
  rw [← characterValue_unitMap, ← characterValue_openRestriction, ← hg, Category.assoc] at hc
  refine hc.trans ?_
  split_ifs <;> rfl

/-- The section given by `x - x₁` goes through `t⁻¹` and the base point. -/
theorem isFusionSection_lineSection [IsAlgClosed k] :
    IsFusionSection (X := line k) (cocharacterPoint k (-AddMonoidHom.id ℤ)) 0
      (lineSection k false) := by
  classical
  intro z hne
  obtain ⟨r, hr, hc⟩ := exists_hasCoefficientAt_lineSection k false z
  have hl : ∀ p, HasLoopClassAt r p
      (cocharacterPoint k (-if coord z ⟨false⟩ = p then AddMonoidHom.id ℤ else 0)) := fun p => by
    obtain ⟨a, rfl⟩ : ∃ a, p = FormalDiscAtPointTests.point k a := ⟨_, eq_point k p⟩
    have := isDiscreteValuationRing_line k a
    exact hasLoopClassAt_of_hasCoefficientAt (hc (FormalDiscAtPointTests.point k a))
  have h0 : cocharacterPoint k (-(0 : ℤ →+ ℤ)) = 0 := by
    rw [neg_zero, TorusTests.cocharacterPoint_zero (k := k) (M := ℤ)]
  refine ⟨r, hr, ?_, ?_⟩
  · have h := hl (coord z ⟨false⟩)
    rwa [if_pos rfl] at h
  · have h := hl (coord z ⟨true⟩)
    rwa [if_neg hne, h0] at h

/-- The affine line is smooth of relative dimension one. -/
instance : SmoothOfRelativeDimension 1 (line k).hom := by
  change SmoothOfRelativeDimension 1 (Spec.map _)
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1), CommRingCat.hom_ofHom]
  refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ ?_
  have h : (algebraMap k (MvPolynomial PUnit k)).IsStandardSmoothOfRelativeDimension 1 :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2 (by
      simpa using Algebra.isStandardSmoothOfRelativeDimension_mvPolynomial k PUnit)
  have he : algebraMap k (Polynomial k) =
      (MvPolynomial.uniqueAlgEquiv k PUnit).toRingEquiv.toRingHom.comp
        (algebraMap k (MvPolynomial PUnit k)) :=
    RingHom.ext fun c => ((MvPolynomial.uniqueAlgEquiv k PUnit).commutes c).symm
  exact he ▸ RingHom.isStandardSmoothOfRelativeDimension_respectsIso.1 _
    (MvPolynomial.uniqueAlgEquiv k PUnit).toRingEquiv h

/-- **An explicit section and its exchange**: on the affine line the function `x - x₁` gives a
section through `t⁻¹` and the base point of the Grassmannian of `𝔾_m`; the exchange carries it to
the section given by `x - x₂`, which is another one. -/
theorem exchangeSection_lineSection_ne [IsAlgClosed k] :
    IsFusionSection (X := line k) (cocharacterPoint k (-AddMonoidHom.id ℤ)) 0
        (lineSection k false) ∧
      exchangeSection (lineSection k false) = lineSection k true ∧
      lineSection k true ≠ lineSection k false := by
  have h := isFusionSection_lineSection k
  have h' := exchangeSection_lineSection k false
  exact ⟨h, h', fun he => exchangeSection_ne (TorusTests.cocharacterPoint_ne_zero (k := k) (M := ℤ)
    (lam := -AddMonoidHom.id ℤ) (χ := 1) (by simp)) h (h'.trans he)⟩

/-- Over two different points `x₁`, `x₂` of the line the torsor trivialised by `x - x₁` has `t⁻¹` at
the first and the base point at the second, and the other way round for `x - x₂`. -/
theorem lineSection_mem_pairStratum [IsAlgClosed k]
    (z : algSpecObj (CommAlgCat.of k k) ⟶ power (line k) (ULift Bool))
    (hz : coord z ⟨false⟩ ≠ coord z ⟨true⟩) :
    (sectionPoint (lineSection k false) z : PairPoint ℤ (line k)) ∈
        pairStratum (cocharacterPoint k (-AddMonoidHom.id ℤ)) 0 ∧
      (sectionPoint (lineSection k true) z : PairPoint ℤ (line k)) ∈
        pairStratum (M := ℤ) 0 (cocharacterPoint k (-AddMonoidHom.id ℤ)) := by
  have h := isFusionSection_lineSection k
  exact ⟨sectionPoint_mem_pairStratum h z hz, sectionPoint_mem_pairStratum
    (exchangeSection_lineSection k false ▸ h.exchange) z hz⟩

end Line

end LanglandsStatement.Satake.FusionTests

end
