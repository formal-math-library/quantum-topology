/-
Tests for degree-one ideal triangulations.
-/
import Canon.Hyperbolic.RefinedBlochInvariant
import Canon.FiniteTypeFoundations.ComplexVolume.Sanity
import Canon.Hyperbolic.BlochInvariant.Sanity
import Canon.Topology.Triangulation.LocalClass.Sanity
import Canon.RingTheory.KTheory.StrongFlattening.Sanity
import Canon.Lemmas.Checks.Witnesses.BlochClassOrders
import Canon.Lemmas.Checks.Witnesses.MovedTetrahedra
import Canon.Lemmas.ExtendedBloch.Decorated.GluingFlattening
import Canon.Lemmas.FurtherTheory.ChernSimons.RogersHom
import Canon.Lemmas.FurtherTheory.FoldedOctahedron
import Canon.Lemmas.FurtherTheory.RefinedFiveTerm
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.GeometricCycle
import Canon.Lemmas.FiniteTypeFoundations.RefinedBlochInvariant.Existence
import Canon.Lemmas.FiniteTypeFoundations.RefinedBlochInvariant.Independence
import Canon.Lemmas.FiniteTypeFoundations.RefinedBlochInvariant.StrongOfContinuous
import Canon.Lemmas.FiniteTypeFoundations.WhiteheadTriangulation.DegreeOne
import Canon.Lemmas.FiniteTypeFoundations.WhiteheadTriangulation.Fold
import Canon.Lemmas.FiniteTypeFoundations.WhiteheadTriangulation.IdealLift
import Canon.Lemmas.FiniteTypeFoundations.WhiteheadTriangulation.Orientation
import Canon.Lemmas.Links3.NormalSurface.FaceArc
import Canon.Lemmas.FurtherNotions.FigureEightFilling.Flattening
import Canon.Lemmas.FurtherNotions.IdealDegree.LiftedLoop

/-!
# Tests for degree-one ideal triangulations

No map of a glued space to hyperbolic space has degree one, so `H³` has no degree-one ideal
triangulation. An admissible choice of flattenings has the shapes of the triangulation, and its
class lies over the class of the shapes.

The complement of the Whitehead link has one with four tetrahedra, of shapes `i, -i, -i, i`. The
flattenings with first integers `-1, 0, 0, -1` and second ones `0` are admissible, the principal
ones are not. Their class is not zero, lies over the Bloch invariant `2 [i] - 2 [-i]`, and has the
value `i (Vol + i π²/4)` under the extended Rogers dilogarithm.

A map of degree one covers every point of an oriented manifold and does not have degree one for the
opposite signs. It need not be injective: two more tetrahedra, both mapped onto a neighbour and one
of them folded back, keep the degree one and the class of the shapes. The fold of two copies of the
link's triangulation has degree one for no signs. A map that leaves the ideal simplices, or sends a
vertex to a point of the manifold, is no degree-one ideal triangulation, although its ideal
simplices cover the manifold once. On the two tetrahedra of the figure-eight knot
the strong flattenings are `q = -1 - 2 p`, `(r, s) = -(p, q)`.

The tetrahedra may also be mapped to the manifold off their vertices only, as near the core of a
filled cusp: if the ideal simplices on the limits of the lifts at the vertices cover the manifold
with degree one, the signed sum of their shapes is the class of the shapes of every degree-one ideal
triangulation. The complement of the figure-eight knot, a filling of that of the Whitehead link, has
a triangulation of this kind by the four tetrahedra of the link. It has admissible flattenings, but
no strong ones.

Before the transfer relation is divided out, the combinations of any two strong flattenings for the
link already differ by lifted five-term relations alone.
-/

namespace RefinedBlochInvariantSanity

open Hyperbolic AlgebraicTopology MeasureTheory

/-- The compactification of `H³` itself as hyperbolic space. -/
theorem exists_injective_bot : ∃ g : C(CuspCompactification ⊥, Hyperbolic.UpperHalfSpace),
    Function.Injective g ∧ ∀ x, g (CuspCompactification.mk (CuspidalHalfSpace.ofPoint x)) = x := by
  let g : CuspidalHalfSpace ⊥ → Hyperbolic.UpperHalfSpace := fun x =>
    match x with
    | Sum.inl y => y
    | Sum.inr p => absurd p.2 (CuspCompactificationSanity.not_isParabolicFixedPoint_bot p.1)
  have hg : ∀ x y, CuspidalHalfSpace.OrbitRel x y → g x = g y := by
    rintro (x | p) (y | q) h
    · obtain ⟨γ, hγ, rfl⟩ := h
      rw [Subgroup.mem_bot] at hγ
      subst hγ
      rfl
    · exact absurd q.2 (CuspCompactificationSanity.not_isParabolicFixedPoint_bot q.1)
    all_goals exact absurd p.2 (CuspCompactificationSanity.not_isParabolicFixedPoint_bot p.1)
  have hc : Continuous g := by
    refine continuous_def.2 fun V hV => ?_
    have e : g ⁻¹' V = CuspidalHalfSpace.ofPoint '' V := by
      ext (x | p)
      · refine ⟨fun hx => ⟨x, hx, rfl⟩, ?_⟩
        rintro ⟨y, hy, hyx⟩
        rwa [← Sum.inl_injective hyx]
      · exact absurd p.2 (CuspCompactificationSanity.not_isParabolicFixedPoint_bot p.1)
    rw [e]
    exact CuspCompactificationSanity.ofPoint_continuous_and_open.2 V hV
  refine ⟨⟨Quot.lift g hg, continuous_quot_lift hg hc⟩, ?_, fun x => rfl⟩
  rintro ⟨x | p⟩ ⟨y | q⟩ h
  · exact congrArg (fun z => CuspCompactification.mk (CuspidalHalfSpace.ofPoint z)) h
  · exact absurd q.2 (CuspCompactificationSanity.not_isParabolicFixedPoint_bot q.1)
  all_goals exact absurd p.2 (CuspCompactificationSanity.not_isParabolicFixedPoint_bot p.1)

/-- The tetrahedron with a vertex at height `c` over `0` and edge vectors the unit vectors. -/
noncomputable def corner (c : ℝ) (hc : 0 < c) :
    C(stdSimplex ℝ (Fin 4), Hyperbolic.UpperHalfSpace) where
  toFun x := Hyperbolic.UpperHalfSpace.mk ⟨x.1 1, x.1 2⟩ (x.1 3 + c) (by linarith [x.2.1 3])
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact Complex.equivRealProdCLM.symm.continuous.comp
        (f := fun x : stdSimplex ℝ (Fin 4) => (x.1 1, x.1 2))
        (((continuous_apply 1).comp continuous_subtype_val).prodMk
          ((continuous_apply 2).comp continuous_subtype_val))
    · exact ((continuous_apply 3).comp continuous_subtype_val).add continuous_const

theorem corner_apply (c : ℝ) (hc : 0 < c) (x : stdSimplex ℝ (Fin 4)) :
    corner c hc x =
      Hyperbolic.UpperHalfSpace.mk ⟨x.1 1, x.1 2⟩ (x.1 3 + c) (by linarith [x.2.1 3]) :=
  rfl

theorem corner_spec (c : ℝ) (hc : 0 < c) :
    Function.Injective (corner c hc) ∧
      ∀ b : stdSimplex ℝ (Fin 4), (∀ i, 0 < b.1 i) →
        Set.range (corner c hc) ∈ nhds (corner c hc b) := by
  constructor
  · intro x y h
    have h₁ : x.1 1 = y.1 1 := congrArg (fun p => (Hyperbolic.UpperHalfSpace.z p).re) h
    have h₂ : x.1 2 = y.1 2 := congrArg (fun p => (Hyperbolic.UpperHalfSpace.z p).im) h
    have h₃ : x.1 3 + c = y.1 3 + c := congrArg Hyperbolic.UpperHalfSpace.t h
    have hx := x.2.2
    have hy := y.2.2
    simp only [Fin.sum_univ_four] at hx hy
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i
    · show x.1 0 = y.1 0
      linarith
    · exact h₁
    · exact h₂
    · show x.1 3 = y.1 3
      linarith
  · intro b hb
    let U : Set Hyperbolic.UpperHalfSpace := {p | 0 < p.z.re ∧ 0 < p.z.im ∧ c < p.t ∧
      p.z.re + p.z.im + (p.t - c) < 1}
    have hz : Continuous Hyperbolic.UpperHalfSpace.z := continuous_fst.comp continuous_subtype_val
    have ht : Continuous Hyperbolic.UpperHalfSpace.t := continuous_snd.comp continuous_subtype_val
    have hU : IsOpen U :=
      (isOpen_lt continuous_const (Complex.continuous_re.comp hz)).inter
        ((isOpen_lt continuous_const (Complex.continuous_im.comp hz)).inter
          ((isOpen_lt continuous_const ht).inter (isOpen_lt
            (((Complex.continuous_re.comp hz).add (Complex.continuous_im.comp hz)).add
              (ht.sub continuous_const)) continuous_const)))
    refine Filter.mem_of_superset (hU.mem_nhds ?_) fun p hp => ?_
    · have hsum := b.2.2
      simp only [Fin.sum_univ_four] at hsum
      show 0 < b.1 1 ∧ 0 < b.1 2 ∧ c < b.1 3 + c ∧ b.1 1 + b.1 2 + (b.1 3 + c - c) < 1
      refine ⟨hb 1, hb 2, by linarith [hb 3], by linarith [hb 0]⟩
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hp
      refine ⟨⟨![1 - (p.z.re + p.z.im + (p.t - c)), p.z.re, p.z.im, p.t - c], ?_, ?_⟩, ?_⟩
      · intro i
        fin_cases i <;> simp <;> linarith
      · simp [Fin.sum_univ_four]
        ring
      · exact Hyperbolic.UpperHalfSpace.ext (Complex.ext rfl rfl) (sub_add_cancel p.t c)

/-- No map of a glued space to hyperbolic space has degree one, whatever the signs. -/
theorem not_hasDegreeOne_bot (K : OrderedGluing) (ε : Fin K.numTet → ℤ)
    (f : C(K.Space, CuspCompactification ⊥)) : ¬ HasDegreeOne K ε f := by
  classical
  intro h
  obtain ⟨g, hg, hgp⟩ := exists_injective_bot
  have : CompactSpace K.Space := OrderedGluingSanity.compactSpace K
  have : T2Space (CuspCompactification ⊥) := T2Space.of_injective_continuous hg g.continuous
  obtain ⟨R, hR⟩ := (isCompact_range
    (show Continuous fun v => Hyperbolic.UpperHalfSpace.t (g (f v)) from
      (continuous_snd.comp continuous_subtype_val).comp (g.continuous.comp f.continuous))).bddAbove
  have hc : (0 : ℝ) < max R 0 + 1 := by positivity
  obtain ⟨b, hb, hgen⟩ :=
    AlgebraicTopology.relativeHomology.exists_bijective_smul_ofSimplex_of_mem_nhds.{0} 2
  let s := corner _ hc
  let σ := projectedSimplex ⊥ s
  have hgσ : ∀ u, g (σ u) = s u := fun u => hgp _
  have hinj : Function.Injective σ := fun u u' e =>
    (corner_spec _ hc).1 (by rw [← hgσ, ← hgσ, e])
  have hb' : ∀ i, 0 < b.1 i := fun i => lt_of_le_of_ne (b.2.1 i) (Ne.symm (hb i))
  have hn : Set.range σ ∈ nhds (σ b) := by
    have e : Set.range σ = g ⁻¹' Set.range s := by
      ext x
      refine ⟨?_, fun ⟨u, hu⟩ => ⟨u, hg ((hgσ u).trans hu)⟩⟩
      rintro ⟨u, rfl⟩
      exact ⟨u, (hgσ u).symm⟩
    rw [e]
    exact g.continuous.continuousAt.preimage_mem_nhds
      (by rw [hgσ]; exact (corner_spec _ hc).2 b hb')
  have : CompactSpace (stdSimplex ℝ (Fin 4)) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin 4))
  have hbij := hgen σ (σ.continuous.isClosedEmbedding hinj).isEmbedding hn
  have hy : σ b ∉ Set.range f := fun ⟨v, hv⟩ => by
    have h₁ : Hyperbolic.UpperHalfSpace.t (g (f v)) ≤ R := hR ⟨v, rfl⟩
    rw [hv, hgσ] at h₁
    replace h₁ : b.1 3 + (max R 0 + 1) ≤ R := h₁
    linarith [le_max_left R 0, b.2.1 3]
  have e := h.localClass_eq s b hinj hb'
  rw [LocalClassSanity.localClass_eq_zero hy] at e
  have hsign : simplexSign (fun u => (s u).coordinates) ≠ 0 := by
    rw [simplexSign]
    split_ifs <;> decide
  exact hsign (hbij.1 (e.symm.trans (zero_zsmul _).symm))

/-- No map has degree one onto the quotient by all isometries, which is no manifold. -/
theorem not_hasDegreeOne_top (K : OrderedGluing) (ε : Fin K.numTet → ℤ)
    (f : C(K.Space, CuspCompactification ⊤)) : ¬ HasDegreeOne K ε f := fun h =>
  UpperHalfSpaceSanity.reflection_notMem_range_moebius (h.regime.le_range (Subgroup.mem_top _))

/-- A map of degree one starts from tetrahedra with the signs `1` and `-1`. -/
theorem sign_of_hasDegreeOne {Γ : Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)}
    (K : OrderedGluing) (ε : Fin K.numTet → ℤ) (f : C(K.Space, CuspCompactification Γ))
    (h : HasDegreeOne K ε f) (t : Fin K.numTet) : ε t = 1 ∨ ε t = -1 :=
  h.isOrientation.1 t

/-! ### Degree-one ideal triangulations -/

/-- The covering degree is integrable over a fundamental domain. -/
theorem integrableOn_coveringDegree {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    {T : Set Hyperbolic.UpperHalfSpace} (hT : IsFundamentalDomain S.Γ T) {K : OrderedGluing}
    {f : K.Space → CuspCompactification S.Γ} (D : IdealizationData S.Γ K f)
    (ε : Fin K.numTet → ℤ) : IntegrableOn (fun p => (D.coveringDegree ε p : ℂ)) T := by
  have h : IntegrableOn (fun p => ∑ t, ((ε t * SignType.sign (D.shape t).1.im : ℤ) : ℂ) *
      ({γ : S.Γ | γ • p ∈ idealSimplex (D.point t)}.ncard : ℂ)) T :=
    integrable_finsetSum _ fun t _ => Integrable.const_mul (setIntegral_ncard (S := S) hT
      (nullMeasurableSet_and_volume_idealSimplex _ (D.distinct t)).1
      (by rw [volume_idealSimplex _ (D.distinct t)]; exact ENNReal.ofReal_ne_top)).1 _
  refine h.congr (.of_forall fun p => ?_)
  simp only [IdealizationData.coveringDegree, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  rfl

/-- A manifold with a degree-one ideal triangulation has finite volume. -/
theorem volume_lt_top {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    (R : DegreeOneTriangulation S.Γ) : S.volume < ⊤ := by
  obtain ⟨T, -, -, hT, -⟩ := S.exists_fundamentalDomain MeasurableSet.univ
    fun p => ⟨1, S.Γ.one_mem, trivial⟩
  have h : IntegrableOn (fun _ => (1 : ℂ)) T :=
    (integrableOn_coveringDegree hT R.idealization R.sign).congr
      (ae_restrict_of_ae (R.degree_one.mono fun p hp => by simp [hp]))
  rw [FiniteTypeFoundations.volume_eq_of_isFundamentalDomain hT]
  exact ((integrableOn_const_iff (by simp)).1 h).resolve_left (by simp)

/-- Hyperbolic space has no degree-one ideal triangulation. -/
theorem isEmpty_degreeOneTriangulation_bot :
    IsEmpty (DegreeOneTriangulation
      (⊥ : Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace))) := by
  refine ⟨fun R => ?_⟩
  let S : CompleteStructure (MulAction.orbitRel.Quotient
      (⊥ : Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace))
        Hyperbolic.UpperHalfSpace) :=
    ⟨⊥, R.idealization.regime.free, R.idealization.regime.properlyDiscontinuous, Homeomorph.refl _⟩
  obtain ⟨T, -, -, hT, -⟩ := S.exists_fundamentalDomain MeasurableSet.univ
    fun p => ⟨1, S.Γ.one_mem, trivial⟩
  have h := volume_lt_top (S := S) R
  rw [FiniteTypeFoundations.volume_eq_of_isFundamentalDomain hT] at h
  have hu : volume (Set.univ : Set Hyperbolic.UpperHalfSpace) ≤ volume T :=
    measure_mono_ae (hT.ae_covers.mono fun p ⟨⟨γ, hγ⟩, hp⟩ _ => by
      obtain rfl := Subgroup.mem_bot.1 hγ
      exact hp)
  rw [Hyperbolic.UpperHalfSpace.volume_univ] at hu
  exact h.ne (top_le_iff.1 hu)

/-- The opposite signs give the opposite degree. -/
theorem coveringDegree_neg {Γ : Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)}
    {K : OrderedGluing} {f : K.Space → CuspCompactification Γ} (D : IdealizationData Γ K f)
    (ε : Fin K.numTet → ℤ) (p : Hyperbolic.UpperHalfSpace) :
    D.coveringDegree (fun t => -ε t) p = -D.coveringDegree ε p := by
  simp only [IdealizationData.coveringDegree, neg_mul, Finset.sum_neg_distrib]

/-- If the map is continuous at the vertices as well, then the degree of the ideal simplices is that
of the map to the compactification. -/
theorem hasDegreeOne_iff {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    (hS : S.IsOriented) {k : ℕ} {m l : Fin k → S.Γ}
    {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ} {a b : Fin k → ℂ}
    (h : S.IsCuspCoordinates m l g a b) (hvol : S.volume < ⊤) {K : OrderedGluing}
    (ε : Fin K.numTet → ℤ) (f : C(K.Space, CuspCompactification S.Γ))
    (D : IdealizationData S.Γ K f) :
    HasDegreeOne K ε f ↔
      K.IsOrientation ε ∧ ∀ᵐ p : Hyperbolic.UpperHalfSpace, D.coveringDegree ε p = 1 :=
  ⟨fun hf => ⟨hf.isOrientation, FurtherNotions.IdealDegree.ae_coveringDegree_eq_one hS h hvol hf D⟩,
    fun hf => FurtherNotions.IdealDegree.hasDegreeOne_of_ae_coveringDegree_eq_one hS h hvol hf.1 D hf.2⟩

/-- Neumann and Yang map the glued tetrahedra to the manifold off the vertices only. If maps of the
tetrahedra to ideal simplices take corners to corners, project to one map of the glued space, and
the simplices cover almost every point once, counted with signs, then this map is a degree-one ideal
triangulation, with the cross-ratios of the vertices as shapes. -/
theorem exists_of_lifts_off_vertices {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    (hS : S.IsOriented) (K : OrderedGluing) (ε : Fin K.numTet → ℤ) (hε : K.IsOrientation ε)
    (f : K.Space → CuspCompactification S.Γ)
    (L : Fin K.numTet → stdSimplex ℝ (Fin 4) → Hyperbolic.UpperHalfSpace)
    (hc : ∀ t, ContinuousOn (L t) {x | ∀ i, x ≠ stdSimplex.vertex i})
    (v : Fin K.numTet → Fin 4 → OnePoint ℂ) (hv : ∀ t, Function.Injective (v t))
    (hL : ∀ t x, (∀ i, x ≠ stdSimplex.vertex i) → L t x ∈ idealSimplex (v t) ∧
      CuspCompactification.mk (CuspidalHalfSpace.ofPoint (L t x)) = f (K.toSpace t x))
    (hLv : ∀ t i, Filter.Tendsto (L t) (nhdsWithin (stdSimplex.vertex i) {stdSimplex.vertex i}ᶜ)
      (idealNhds (v t i)))
    (hdeg : ∀ᵐ p : Hyperbolic.UpperHalfSpace, ∑ t, ε t *
      (SignType.sign (PreBloch.shape (v t) (hv t)).1.im : ℤ) *
        ({γ : S.Γ | γ • p ∈ idealSimplex (v t)}.ncard : ℤ) = 1) :
    ∃ R : DegreeOneTriangulation S.Γ, R.gluing = K ∧ HEq R.map f ∧
      R.blochClass = ∑ t, ε t • PreBloch.Group.symbol (PreBloch.shape (v t) (hv t)) :=
  ⟨⟨K, ε, hε, f, .ofLifts hS L hc (fun t x hx => (hL t x hx).2) v hv hLv,
    fun t x hx => (hL t x hx).1, hLv, hdeg⟩, rfl, HEq.rfl, rfl⟩

/-- All degree-one ideal triangulations of a manifold have one class, whether or not their maps are
continuous at the vertices. Its Bloch–Wigner function is the volume. -/
theorem blochClass_eq {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    (hS : S.IsOriented) {k : ℕ} {m l : Fin k → S.Γ}
    {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ} {a b : Fin k → ℂ}
    (h : S.IsCuspCoordinates m l g a b) (R R' : DegreeOneTriangulation S.Γ) :
    R.blochClass = R'.blochClass ∧
      FiniteTypeFoundations.blochWignerHom R.blochClass = S.volume.toReal :=
  ⟨R.blochClass_eq hS h (volume_lt_top R) R', R.blochWignerHom_blochClass⟩

variable {Γ : Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)}
  (R : DegreeOneTriangulation Γ)
  (F : Fin R.gluing.numTet → FlattenedBloch.Flattening)

/-- The tetrahedra have the signs `1` and `-1`. -/
theorem sign_eq (t : Fin R.gluing.numTet) : R.sign t = 1 ∨ R.sign t = -1 :=
  R.isOrientation.1 t

/-- With the opposite signs the degree is not one. -/
theorem not_coveringDegree_neg :
    ¬ ∀ᵐ p : Hyperbolic.UpperHalfSpace,
      R.idealization.coveringDegree (fun t => -R.sign t) p = 1 := by
  intro h
  have : (ae (volume : Measure Hyperbolic.UpperHalfSpace)).NeBot := by
    rw [ae_neBot, ne_eq, ← Measure.measure_univ_eq_zero, Hyperbolic.UpperHalfSpace.volume_univ]
    exact ENNReal.top_ne_zero
  obtain ⟨p, h₁, h₂⟩ := (R.degree_one.and h).exists
  rw [coveringDegree_neg, h₁] at h₂
  norm_num at h₂

/-- Only vertices are sent to the added points. -/
theorem map_ne_cusp (p : {p : OnePoint ℂ // IsParabolicFixedPoint Γ p})
    (t : Fin R.gluing.numTet) (x : stdSimplex ℝ (Fin 4)) (hx : ∀ i, x ≠ stdSimplex.vertex i) :
    R.map (R.gluing.toSpace t x) ≠ CuspCompactification.mk (CuspidalHalfSpace.ofCusp p) := fun e =>
  CuspCompactification.mk_ofCusp_ne_mk_ofPoint _ _
    (e.symm.trans (R.idealization.lift_spec t x hx).symm)

/-- The values of the map at the vertices do not matter. -/
theorem exists_of_eq_off_vertices (f : R.gluing.Space → CuspCompactification Γ)
    (hf : ∀ t x, (∀ i, x ≠ stdSimplex.vertex i) →
      f (R.gluing.toSpace t x) = R.map (R.gluing.toSpace t x)) :
    ∃ R' : DegreeOneTriangulation Γ, R'.gluing = R.gluing ∧ HEq R'.map f ∧
      R'.blochClass = R.blochClass :=
  ⟨⟨R.gluing, R.sign, R.isOrientation, f, { R.idealization with
    lift_spec := fun t x hx => (R.idealization.lift_spec t x hx).trans (hf t x hx).symm },
    R.lift_mem, R.tendsto_lift, R.degree_one⟩, rfl, HEq.rfl, rfl⟩

/-- If a map of a gluing belongs to a degree-one ideal triangulation, then each lift of a
tetrahedron without its corners, whichever is chosen, goes to an ideal simplex and tends to the
vertices of that simplex at the corners. -/
theorem exists_idealSimplex_of_lift {K : OrderedGluing} {f : K.Space → CuspCompactification Γ}
    (D : IdealizationData Γ K f) (hK : R.gluing = K) (hf : HEq R.map f) (t : Fin K.numTet) :
    ∃ v : Fin 4 → OnePoint ℂ,
      (∀ x, (∀ i, x ≠ stdSimplex.vertex i) → D.lift t x ∈ idealSimplex v) ∧
        ∀ i, Filter.Tendsto (D.lift t) (nhdsWithin (stdSimplex.vertex i) {stdSimplex.vertex i}ᶜ)
          (idealNhds (v i)) := by
  obtain ⟨K, ε, _, f, I, hm, ht, _⟩ := R
  subst hK
  obtain rfl := eq_of_heq hf
  obtain ⟨g, -, e⟩ :=
    BlochInvariantSanity.exists_translate I t (D.continuousOn_lift t) (D.lift_spec t)
  refine ⟨fun i => moebiusAtInfinity g (I.point t i), fun x hx => ?_, fun i => ?_⟩
  · rw [← e x hx]
    exact smul_mem_idealSimplex g _ (hm t x hx)
  · refine ((tendsto_smul_idealNhds g _).comp (ht t i)).congr' ?_
    filter_upwards [stdSimplex.eventually_ne_vertex i] with x hx using e x hx

/-- Neumann and Yang take the vertices of each ideal simplex in an order that agrees with the
orientation and add up the cross-ratios without signs. This gives the same class. -/
theorem blochClass_eq_sum_of_positive (σ : Fin R.gluing.numTet → Equiv.Perm (Fin 4))
    (hσ : ∀ t, (Equiv.Perm.sign (σ t) : ℤ) = R.sign t) :
    R.blochClass = ∑ t, PreBloch.Group.symbol (PreBloch.shape (R.idealization.point t ∘ σ t)
      ((R.idealization.distinct t).comp (σ t).injective)) :=
  Checks.BlochClassOrders.blochClass_eq_sum_symbol R σ hσ

/-- A choice with another shape somewhere is not admissible. -/
theorem not_isAdmissible_of_ne (t : Fin R.gluing.numTet) (h : (F t).z ≠ R.idealization.shape t) :
    ¬ R.IsAdmissible F :=
  fun hF => h (hF.1.2.1 t)

/-- Forgetting the integers of an admissible choice gives the class of the shapes. -/
theorem toPreBloch_flatteningClass (h : R.IsAdmissible F) :
    FlattenedBloch.toPreBloch (FlattenedBloch.flatteningClass R.sign F) = R.blochClass := by
  simp only [FlattenedBloch.flatteningClass, map_sum, map_zsmul,
    (FlattenedBlochSanity.nu_symbol _).2, h.1.2.1]
  rfl

/-- Two admissible choices differ only in the kernel of forgetting the integers. -/
theorem toPreBloch_flatteningClass_sub (G : Fin R.gluing.numTet → FlattenedBloch.Flattening)
    (hF : R.IsAdmissible F) (hG : R.IsAdmissible G) : FlattenedBloch.toPreBloch
      (FlattenedBloch.flatteningClass R.sign F - FlattenedBloch.flatteningClass R.sign G) = 0 := by
  rw [map_sub, toPreBloch_flatteningClass R F hF, toPreBloch_flatteningClass R G hG, sub_self]

/-- A class of shapes other than zero forces the class of every admissible choice to be non-zero. -/
theorem flatteningClass_ne_zero (hF : R.IsAdmissible F) (h : R.blochClass ≠ 0) :
    FlattenedBloch.flatteningClass R.sign F ≠ 0 := fun e =>
  h (by rw [← toPreBloch_flatteningClass R F hF, e, map_zero])

/-- Where the signs are those of the lifts in hyperbolic space the class of the shapes is the
class of the idealization. -/
theorem blochClass_eq_idealization
    (h : ∀ t, R.sign t = simplexSign fun x => (R.idealization.lift t x).coordinates) :
    R.blochClass = ∑ t, signedSymbol (R.idealization.lift t) (R.idealization.shape t) :=
  Finset.sum_congr rfl fun t _ => by rw [signedSymbol, h t]

/-- Opposite tetrahedra with one flattening cancel. -/
theorem flatteningClass_eq_zero_of_alike (G : FlattenedBloch.Flattening)
    (h : ∑ t, R.sign t = 0) : FlattenedBloch.flatteningClass R.sign (fun _ => G) = 0 := by
  rw [FlattenedBloch.flatteningClass, ← Finset.sum_smul, h, zero_smul]

/-- Opposite tetrahedra with one shape cancel. -/
theorem blochClass_eq_zero_of_alike (z : PreBloch.Shape)
    (hz : ∀ t, R.idealization.shape t = z) (h : ∑ t, R.sign t = 0) : R.blochClass = 0 := by
  simp only [DegreeOneTriangulation.blochClass, hz, ← Finset.sum_smul, h, zero_smul]

/-- Two tetrahedra in a ring round their edges `01` with first integers of different parity have no
admissible flattening. -/
theorem not_isAdmissible_of_parity (s t : Fin R.gluing.numTet)
    (h₃ : R.gluing.partner (s, 3) = (t, 3)) (h₂ : R.gluing.partner (t, 2) = (s, 2))
    (hp : Odd ((F s).p + (F t).p)) : ¬ R.IsAdmissible F :=
  fun hF => by
    have h := hF.1.2.2.2 2 _ (NormalPathSanity.isLinkCurve_pair R.gluing s t h₃ h₂).1.1
      (by simp [Fin.forall_fin_two])
    have e : (((F s).p + (F t).p : ℤ) : ZMod 2) = 0 := by
      simpa [Fin.sum_univ_two, FlattenedBloch.Flattening.edgeParity, FlattenedBloch.edgePair,
        FlattenedBloch.Flattening.parity] using h
    rw [(ZMod.intCast_eq_one_iff_odd).2 hp] at e
    exact one_ne_zero e

/-- A path that leaves a tetrahedron and comes back at once lifts to a closed path. -/
theorem liftsToLoop_return (t : Fin R.gluing.numTet) (i : Fin 4) :
    R.LiftsToLoop ![(t, i, i), ((R.gluing.partner (t, i)).1, (R.gluing.partner (t, i)).2,
      (R.gluing.partner (t, i)).2)] := by
  obtain ⟨g, hg, -, h⟩ := R.idealization.exists_glue (t, i)
  refine ⟨![g, 1], Fin.forall_fin_two.2 ⟨hg, by simp [Γ.one_mem]⟩,
    Fin.forall_fin_two.2 ⟨fun j => ?_, fun j => ?_⟩⟩
  · exact (h j).trans (moebiusAtInfinity_one _).symm
  · exact (moebiusAtInfinity_one _).trans (h j).symm

/-- Along a path that lifts to a closed path the triangles in the link come back to their size, so
the log-parameter has real part zero, whatever the integers of the flattenings. -/
theorem re_linkLogParam {m : ℕ} {γ : Fin (m + 1) → Fin R.gluing.numTet × Fin 4 × Fin 4}
    {a : Fin (m + 1) → Fin 4} (h : R.LiftsToLoop γ) (hγ : R.gluing.IsLinkCurve γ a)
    (hF : ∀ t, (F t).z = R.idealization.shape t) :
    (FurtherNotions.linkLogParam R.gluing R.sign F γ a).re = 0 :=
  h.re_linkLogParam hγ hF

/-- If all vertices are at cusps, the admissible choices are the strong flattenings of the
shapes. -/
theorem isAdmissible_iff_of_cusps
    (h : ∀ t i, IsParabolicFixedPoint Γ (R.idealization.point t i)) :
    R.IsAdmissible F ↔ (∀ t, (F t).z = R.idealization.shape t) ∧
      FlattenedBloch.IsStrongFlattening R.gluing R.sign F :=
  ⟨fun hF => ⟨hF.1.2.1, hF.1.1, hF.1.2.2.1, fun m γ a hγ => hF.2 m γ a hγ (.inl (h _ _)),
    fun m => hF.1.2.2.2 (m + 1)⟩,
    fun hF => DegreeOneTriangulation.isAdmissible_of_isStrongFlattening hF.1 hF.2⟩

/-- So they are if the points at infinity are those of a map that is continuous at the vertices. -/
theorem isAdmissible_iff_of_continuous {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    (hS : S.IsOriented) {k : ℕ} {m l : Fin k → S.Γ}
    {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ} {a b : Fin k → ℂ}
    (h : S.IsCuspCoordinates m l g a b) {K : OrderedGluing} {ε : Fin K.numTet → ℤ}
    {f : K.Space → CuspCompactification S.Γ} (hf : Continuous f) {D : IdealizationData S.Γ K f}
    {R : DegreeOneTriangulation S.Γ} (hR : R.IsStraightening ε D)
    (F : Fin R.gluing.numTet → FlattenedBloch.Flattening) :
    R.IsAdmissible F ↔ (∀ t, (F t).z = R.idealization.shape t) ∧
      FlattenedBloch.IsStrongFlattening R.gluing R.sign F :=
  hR.isAdmissible_iff hS h hf

/-- The vertices are moved to their points at infinity, so the shapes and their class remain. -/
theorem blochClass_of_isStraightening {K : OrderedGluing} {ε : Fin K.numTet → ℤ}
    {f : K.Space → CuspCompactification Γ} {D : IdealizationData Γ K f}
    (h : R.IsStraightening ε D) : R.blochClass = ∑ t, ε t • PreBloch.Group.symbol (D.shape t) := by
  obtain ⟨L, -, h⟩ := h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  obtain ⟨hs, hp⟩ := Prod.ext_iff.1 (eq_of_heq h)
  refine Finset.sum_congr rfl fun t _ => congrArg₂ _ (congrFun hs t) (congrArg _ ?_)
  unfold IdealizationData.shape
  congr 1
  exact congrFun (congrArg Prod.fst hp) t

/-- The lifts of an idealization deform into themselves. -/
theorem deformsTo_lift {K : OrderedGluing} {f : K.Space → CuspCompactification Γ}
    (D : IdealizationData Γ K f) : D.DeformsTo D.lift := by
  refine ⟨fun _ => D.lift, rfl, rfl,
    fun t => (D.continuousOn_lift t).comp continuousOn_snd fun _ h => h, fun a => ?_⟩
  obtain ⟨g, hg, h, -⟩ := D.exists_glue a
  exact ⟨g, hg, fun _ => h⟩

/-- The points at infinity determine the deformation: every degree-one ideal triangulation with the
same tetrahedra, signs and points at infinity arises by moving the vertices there. -/
theorem isStraightening_of_point_eq {f : R.gluing.Space → CuspCompactification Γ}
    (D : IdealizationData Γ R.gluing f) :
    R.IsStraightening R.sign D ↔ R.idealization.point = D.point := by
  refine ⟨fun ⟨L, _, h⟩ => congrArg (·.2.1) (eq_of_heq (Sigma.mk.inj_iff.1 h).2), fun h =>
    ⟨_, D.exists_deformation R.idealization h.symm, ?_⟩⟩
  rw [h]

/-- While the vertices move to their points at infinity the map to the manifold is deformed: off the
vertices the map of the ideal triangulation is homotopic to the given one. -/
theorem exists_homotopy_of_isStraightening {f : R.gluing.Space → CuspCompactification Γ}
    {D : IdealizationData Γ R.gluing f} (h : R.IsStraightening R.sign D) :
    ∃ F : unitInterval → R.gluing.Space → CuspCompactification Γ,
      (∀ t x, (∀ i, x ≠ stdSimplex.vertex i) →
        F 0 (R.gluing.toSpace t x) = f (R.gluing.toSpace t x) ∧
          F 1 (R.gluing.toSpace t x) = R.map (R.gluing.toSpace t x)) ∧
      ∀ t, ContinuousOn (fun p : unitInterval × stdSimplex ℝ (Fin 4) =>
        F p.1 (R.gluing.toSpace t p.2)) {p | ∀ i, p.2 ≠ stdSimplex.vertex i} := by
  classical
  obtain ⟨L, ⟨H, h0, h1, hc, hg⟩, e⟩ := h
  have hL : R.idealization.lift = L := congrArg (·.2.2) (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
  let G (s : unitInterval) (p : Fin R.gluing.numTet × stdSimplex ℝ (Fin 4)) :
      CuspCompactification Γ := CuspCompactification.mk (CuspidalHalfSpace.ofPoint
    (if ∀ i, p.2 i < 1 then H s p.1 p.2 else Hyperbolic.UpperHalfSpace.mk 0 1 one_pos))
  have hG (s a b) (hab : R.gluing.GlueStep a b) : G s a = G s b := by
    obtain ⟨t, x⟩ := a
    obtain ⟨_, x'⟩ := b
    obtain ⟨i, hi, rfl, hj⟩ := hab
    change x i = 0 at hi
    change ∀ j, x' ((R.gluing.partner (t, i)).2.succAbove j) = x (i.succAbove j) at hj
    have hi' := (FurtherNotions.IdealDegree.apply_eq_apply_of_succAbove hj).trans hi
    obtain ⟨y, hy, rfl⟩ := Published3.exists_map_succAbove hi
    obtain ⟨y', hy', rfl⟩ := Published3.exists_map_succAbove hi'
    obtain rfl : y' = y := DFunLike.ext _ _ fun k => by rw [hy', hj, hy]
    have hx : (∀ k, stdSimplex.map i.succAbove y' k < 1) ↔
        ∀ k, stdSimplex.map (R.gluing.partner (t, i)).2.succAbove y' k < 1 := by
      rw [Fin.forall_iff_succAbove i, Fin.forall_iff_succAbove (R.gluing.partner (t, i)).2, hi, hi']
      simp only [hj]
    simp only [G, ← hx]
    split_ifs with hv
    · obtain ⟨g, hg, hs⟩ := hg (t, i)
      refine (CuspCompactification.mk_ofPoint_eq_mk_ofPoint_iff _ _).2 ⟨_, hg, hs s y' ?_⟩
      rintro j rfl
      have := hv (i.succAbove j)
      simp [stdSimplex.map_vertex] at this
    · rfl
  refine ⟨fun s => Quot.lift (G s) (hG s), fun t x hx => ?_, fun t => ?_⟩
  · have hv := stdSimplex.ne_vertex_iff.1 hx
    have hs (s) : G s (t, x) = CuspCompactification.mk (CuspidalHalfSpace.ofPoint (H s t x)) :=
      congrArg (CuspCompactification.mk ∘ CuspidalHalfSpace.ofPoint) (if_pos hv)
    constructor
    · refine (hs 0).trans ?_
      rw [h0]
      exact D.lift_spec t x hx
    · refine (hs 1).trans ?_
      rw [h1, ← hL]
      exact R.idealization.lift_spec t x hx
  · refine ((continuous_quot_mk.comp
      CuspCompactificationSanity.ofPoint_continuous_and_open.1).comp_continuousOn (hc t)).congr
      fun p hp => congrArg (CuspCompactification.mk ∘ _) (if_pos (stdSimplex.ne_vertex_iff.1 hp))

/-- A vertex that a continuous map sends to an added point has the fixed point of a parabolic
subgroup as its point at infinity, and is moved nowhere else. -/
theorem isParabolicFixedPoint_of_map_eq_ofCusp {X : Type*} [TopologicalSpace X]
    {S : CompleteStructure X} (hS : S.IsOriented) {k : ℕ} {m l : Fin k → S.Γ}
    {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ} {a b : Fin k → ℂ}
    (h : S.IsCuspCoordinates m l g a b) {R : DegreeOneTriangulation S.Γ}
    {f : R.gluing.Space → CuspCompactification S.Γ} (hf : Continuous f)
    {D : IdealizationData S.Γ R.gluing f} (hR : R.IsStraightening R.sign D)
    (t : Fin R.gluing.numTet) (i : Fin 4) (p : {p : OnePoint ℂ // IsParabolicFixedPoint S.Γ p})
    (hp : f (R.gluing.toSpace t (stdSimplex.vertex i)) =
      CuspCompactification.mk (CuspidalHalfSpace.ofCusp p)) :
    IsParabolicFixedPoint S.Γ (R.idealization.point t i) := by
  rw [(isStraightening_of_point_eq R D).1 hR]
  obtain ⟨L, hL, -, hc⟩ := h.exists_closedLift hS hf D t
  rcases e : L (stdSimplex.vertex i) with q | q
  · have hq := (hL (stdSimplex.vertex i)).trans hp
    rw [e] at hq
    exact (CuspCompactification.mk_ofCusp_ne_mk_ofPoint q p hq.symm).elim
  · rw [hc i q e]
    exact q.2

/-! ### Oriented manifolds -/

/-- A map of degree one to an oriented manifold covers each of its points. -/
theorem mem_range_of_hasDegreeOne {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    (hS : S.IsOriented) (K : OrderedGluing) (ε : Fin K.numTet → ℤ)
    (f : C(K.Space, CuspCompactification S.Γ)) (h : HasDegreeOne K ε f)
    (p : Hyperbolic.UpperHalfSpace) :
    CuspCompactification.mk (CuspidalHalfSpace.ofPoint p) ∈ Set.range f := by
  obtain ⟨s, v, P, hv, rfl, hP, hinj, hbij⟩ := S.exists_smallSimplex hS p
  by_contra hp
  obtain rfl : P = projectedSimplex S.Γ s := ContinuousMap.ext hP
  have e := h.localClass_eq s v hinj hv
  rw [LocalClassSanity.localClass_eq_zero (by rwa [hP v])] at e
  have hsign : simplexSign (fun u => (s u).coordinates) ≠ 0 := by
    rw [simplexSign]
    split_ifs <;> decide
  exact hsign (hbij.1 (e.symm.trans (zero_zsmul _).symm))

/-- With the opposite signs a map of degree one does not have degree one. -/
theorem not_hasDegreeOne_neg {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    (hS : S.IsOriented) (K : OrderedGluing) (ε : Fin K.numTet → ℤ)
    (f : C(K.Space, CuspCompactification S.Γ)) (h : HasDegreeOne K ε f) :
    ¬ HasDegreeOne K (fun t => -ε t) f := by
  intro h'
  obtain ⟨s, v, P, hv, -, hP, hinj, hbij⟩ :=
    S.exists_smallSimplex hS (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos)
  obtain rfl : P = projectedSimplex S.Γ s := ContinuousMap.ext hP
  have e := h.localClass_eq s v hinj hv
  have e' := h'.localClass_eq s v hinj hv
  have hneg : K.localClass (fun t => -ε t) f (projectedSimplex S.Γ s v) =
      -K.localClass ε f (projectedSimplex S.Γ s v) := by
    rw [LocalClassSanity.localClass_eq, LocalClassSanity.localClass_eq]
    simp only [Finsupp.single_neg, Finset.sum_neg_distrib]
    rw [SingularSubdivision.relativeClass, SingularSubdivision.relativeClass, map_neg, map_neg]
    by_cases hz : IsCycle ℤ (relativeChainComplex ℤ Set.univ
        {projectedSimplex S.Γ s v}ᶜ (Set.subset_univ _)) 3
        (((toRelativeChainComplex ℤ Set.univ
          {projectedSimplex S.Γ s v}ᶜ (Set.subset_univ _)).f 3).hom
          (SingularSubdivision.univChain _ 3
            (∑ t, Finsupp.single (f.comp (K.simplexMap t)) (ε t))))
    · exact cycleClass_neg ℤ 3 _ hz
    · rw [cycleClass_of_not_isCycle ℤ 3 _ hz, cycleClass_of_not_isCycle ℤ 3 _
        fun h₀ => hz (by simpa using h₀.neg ℤ 3)]
      exact neg_zero.symm
  rw [hneg, e, ← neg_zsmul] at e'
  have e₂ := hbij.1 e'
  unfold simplexSign at e₂
  split_ifs at e₂
  all_goals norm_num at e₂

/-- A triangulation of the compactification with an idealization gives a degree-one ideal
triangulation: it has the same tetrahedra, signs, points at infinity and class of shapes, and it has
admissible flattenings, whose classes lie over that class. -/
theorem exists_degreeOneTriangulation_of_admissibleData {X : Type*} [TopologicalSpace X]
    {S : CompleteStructure X} (hS : S.IsOriented) {k : ℕ} {m l : Fin k → S.Γ}
    {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ} {a b : Fin k → ℂ}
    (h : S.IsCuspCoordinates m l g a b) (hvol : S.volume < ⊤) (D : AdmissibleData S.Γ) :
    ∃ R : DegreeOneTriangulation S.Γ, R.IsStraightening D.sign D.idealization ∧
      R.blochClass = D.idealization.blochClass ∧
        ∃ F : Fin R.gluing.numTet → FlattenedBloch.Flattening, R.IsAdmissible F ∧
          FlattenedBloch.toPreBloch (FlattenedBloch.flatteningClass R.sign F) =
            D.idealization.blochClass := by
  obtain ⟨F, hz, hF⟩ := (D.hasDegreeOne hS h).exists_isStrongFlattening hS h hvol D.idealization
  have hR := DegreeOneTriangulation.isAdmissible_of_isStrongFlattening
    (R := D.toDegreeOne hS h hvol) hz hF
  exact ⟨D.toDegreeOne hS h hvol,
    (D.hasDegreeOne hS h).isStraightening_toDegreeOne hS h hvol D.idealization,
    D.blochClass_toDegreeOne hS h hvol, F, hR,
    (toPreBloch_flatteningClass _ _ hR).trans (D.blochClass_toDegreeOne hS h hvol)⟩

/-! ### The Whitehead link -/

open FiniteTypeFoundations.Whitehead (octData octFlattening shapeI shapeNegI)

/-- The triangulation of the compactified complement by four tetrahedra has degree one. -/
theorem hasDegreeOne_whitehead :
    HasDegreeOne octData.gluing octData.sign ⟨octData.homeo, octData.homeo.continuous⟩ :=
  AdmissibleData.hasDegreeOne (S := Hyperbolic.Whitehead.model)
    FiniteTypeFoundations.Whitehead.isOriented_model
    FiniteTypeFoundations.Whitehead.isCuspCoordinates octData

open FiniteTypeFoundations.Whitehead (octVertex vertexPoint) in
/-- At their corners the four tetrahedra go to the vertices of four ideal simplices. -/
theorem tendsto_lift_whitehead (t i : Fin 4) : Filter.Tendsto (octData.idealization.lift t)
    (nhdsWithin (stdSimplex.vertex i) {stdSimplex.vertex i}ᶜ)
      (idealNhds (vertexPoint (octVertex t i))) :=
  FiniteTypeFoundations.Whitehead.point_octIdealization t i ▸
    FiniteTypeFoundations.Whitehead.tendsto_lift t i

/-- These ideal simplices cover almost every point of the complement once. -/
theorem coveringDegree_whitehead :
    ∀ᵐ p : Hyperbolic.UpperHalfSpace, octData.idealization.coveringDegree octData.sign p = 1 :=
  FiniteTypeFoundations.Whitehead.ae_sum_ncard_idealSimplex

/-- The degree-one ideal triangulation of the complement by the four tetrahedra. -/
noncomputable def whitehead : DegreeOneTriangulation Hyperbolic.Whitehead.group where
  gluing := octData.gluing
  sign := octData.sign
  isOrientation := FiniteTypeFoundations.Whitehead.isOrientation_sign_octData
  map := octData.homeo
  idealization := octData.idealization
  lift_mem := FiniteTypeFoundations.Whitehead.lift_mem_idealSimplex
  tendsto_lift := FiniteTypeFoundations.Whitehead.tendsto_lift
  degree_one := coveringDegree_whitehead

/-- Its vertices are at their points at infinity already, so it is its own straightening, but not
that of the same tetrahedra with the opposite signs. -/
theorem isStraightening_whitehead : whitehead.IsStraightening octData.sign octData.idealization ∧
    ¬ whitehead.IsStraightening (fun t => -octData.sign t) octData.idealization := by
  refine ⟨⟨_, deformsTo_lift _, rfl⟩, fun ⟨L, _, h⟩ => ?_⟩
  have e : octData.sign (0 : Fin 4) = -octData.sign (0 : Fin 4) :=
    congrFun (Prod.ext_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).1 (0 : Fin 4)
  have hs : octData.sign (0 : Fin 4) = 1 ∨ octData.sign (0 : Fin 4) = -1 :=
    sign_eq whitehead (0 : Fin 4)
  omega

/-- With the opposite signs it does not have degree one: its degree is `-1`. -/
theorem not_hasDegreeOne_neg_whitehead :
    ¬ HasDegreeOne octData.gluing (fun t => -octData.sign t)
      ⟨octData.homeo, octData.homeo.continuous⟩ :=
  not_hasDegreeOne_neg (S := Hyperbolic.Whitehead.model)
    FiniteTypeFoundations.Whitehead.isOriented_model _ _ _ hasDegreeOne_whitehead

open FiniteTypeFoundations.Whitehead (twoCopies foldMap localClass_foldMap sign_twoCopies) in
open SingularSubdivision in
/-- The fold of two copies of the triangulation onto the compactified complement does not have
degree one for any signs: with an orientation on each copy its degree is `2`, `0` or `-2`. -/
theorem not_hasDegreeOne_foldMap (ε : Fin 8 → ℤ) : ¬ HasDegreeOne twoCopies ε foldMap := by
  intro h
  obtain ⟨s, v, P, hv, -, hP, hinj, hbij⟩ := Hyperbolic.Whitehead.model.exists_smallSimplex
    FiniteTypeFoundations.Whitehead.isOriented_model (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos)
  obtain rfl : P = projectedSimplex Hyperbolic.Whitehead.model.Γ s := ContinuousMap.ext hP
  have e := h.localClass_eq s v hinj hv
  have e₁ := hasDegreeOne_whitehead.localClass_eq s v hinj hv
  have hsign : simplexSign (fun u => (s u).coordinates) ≠ 0 := by
    rw [simplexSign]
    split_ifs <;> decide
  let τ (t : Fin 4) := (⟨octData.homeo, octData.homeo.continuous⟩ :
    C(octData.gluing.Space, _)).comp (octData.gluing.simplexMap t)
  have hsum : (∑ t : Fin 4, Finsupp.single (τ t) (ε (Fin.castAdd 4 t) + ε (Fin.natAdd 4 t))) =
      (ε 0 + ε 4) • ∑ t : Fin 4, Finsupp.single (τ t) (octData.sign t) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [(sign_twoCopies h.isOrientation t).1, (sign_twoCopies h.isOrientation t).2, ← add_mul,
      Finsupp.smul_single']
  rw [localClass_foldMap, hsum] at e
  rw [LocalClassSanity.localClass_eq] at e₁
  rw [relativeClass] at e₁
  rw [relativeClass, map_zsmul, map_zsmul] at e
  by_cases hz : IsCycle ℤ (relativeChainComplex ℤ Set.univ
      {projectedSimplex Hyperbolic.Whitehead.model.Γ s v}ᶜ (Set.subset_univ _)) 3
      (((toRelativeChainComplex ℤ Set.univ
        {projectedSimplex Hyperbolic.Whitehead.model.Γ s v}ᶜ (Set.subset_univ _)).f 3).hom
        (univChain _ 3 (∑ t : Fin 4, Finsupp.single (τ t) (octData.sign t))))
  · erw [← Int.cast_smul_eq_zsmul ℤ, cycleClass_smul ℤ 3 _ _ hz] at e
    erw [e₁] at e
    erw [Int.cast_smul_eq_zsmul ℤ, smul_smul] at e
    have e₂ := hbij.1 e
    rcases h.isOrientation.1 (0 : Fin 8) with h₀ | h₀ <;>
      rcases h.isOrientation.1 (4 : Fin 8) with h₄ | h₄ <;> simp [h₀, h₄] at e₂ <;> omega
  · erw [cycleClass_of_not_isCycle ℤ 3 _ hz] at e₁
    exact hsign (hbij.1 (e₁.symm.trans (zero_zsmul _).symm))

/-- The flattenings `(i; -1, 0), (-i; 0, 0), (-i; 0, 0), (i; -1, 0)` are admissible for the
triangulation by four tetrahedra. -/
theorem isAdmissible_whitehead : whitehead.IsAdmissible octFlattening :=
  DegreeOneTriangulation.isAdmissible_of_isStrongFlattening
    (fun t => Subtype.ext (FiniteTypeFoundations.Whitehead.shape_octData t).symm)
    FiniteTypeFoundations.Whitehead.isStrongFlattening_sign_octData

/-- Its vertices are at the cusps, so its admissible choices are the strong flattenings. -/
theorem isStrongFlattening_of_isAdmissible_whitehead (F : Fin 4 → FlattenedBloch.Flattening)
    (hF : whitehead.IsAdmissible F) :
    FlattenedBloch.IsStrongFlattening octData.gluing octData.sign F :=
  ((isAdmissible_iff_of_continuous (S := Hyperbolic.Whitehead.model)
    FiniteTypeFoundations.Whitehead.isOriented_model
    FiniteTypeFoundations.Whitehead.isCuspCoordinates octData.homeo.continuous
    isStraightening_whitehead.1 F).1 hF).2

/-- Its principal flattenings are not admissible. -/
theorem not_isAdmissible_principal_whitehead :
    ¬ whitehead.IsAdmissible fun t => ⟨octData.idealization.shape t, 0, 0⟩ :=
  fun hF => FiniteTypeFoundations.Whitehead.not_isStrongFlattening_sign_octData _ (fun _ => rfl)
    (fun _ => rfl) (isStrongFlattening_of_isAdmissible_whitehead _ hF)

/-- The classes of its admissible choices lie over the Bloch invariant of Neumann and Yang. -/
theorem toPreBloch_flatteningClass_whitehead (F : Fin 4 → FlattenedBloch.Flattening)
    (hF : whitehead.IsAdmissible F) :
    FlattenedBloch.toPreBloch (FlattenedBloch.flatteningClass whitehead.sign F) =
      octData.idealization.blochClass :=
  toPreBloch_flatteningClass _ _ hF

/-- The class of its shapes is the Bloch invariant of Neumann and Yang. -/
theorem blochClass_whitehead : whitehead.blochClass = octData.idealization.blochClass :=
  rfl

/-- So all degree-one ideal triangulations of the complement have the class `2 [i] - 2 [-i]`. -/
theorem blochClass_eq_whitehead (R : DegreeOneTriangulation Hyperbolic.Whitehead.group) :
    R.blochClass =
      (2 : ℤ) • PreBloch.Group.symbol shapeI - (2 : ℤ) • PreBloch.Group.symbol shapeNegI :=
  (blochClass_eq (S := Hyperbolic.Whitehead.model) FiniteTypeFoundations.Whitehead.isOriented_model
    FiniteTypeFoundations.Whitehead.isCuspCoordinates R whitehead).1.trans
      FiniteTypeFoundations.Whitehead.sum_sign_symbol_eq

/-- The complement has a degree-one ideal triangulation with an admissible choice of flattenings
whose class is in the extended Bloch group, is not zero, and lies over `2 [i] - 2 [-i]`, an
element of the Bloch group that is not minus itself. -/
theorem exists_flatteningClass_whitehead :
    ∃ (R : DegreeOneTriangulation Hyperbolic.Whitehead.group)
      (F : Fin R.gluing.numTet → FlattenedBloch.Flattening), R.IsAdmissible F ∧
      FlattenedBloch.flatteningClass R.sign F ∈ FlattenedBloch.blochGroup ∧
      FlattenedBloch.flatteningClass R.sign F ≠ 0 ∧ R.blochClass ≠ -R.blochClass ∧
      R.blochClass ∈ PreBloch.blochGroup ∧
      R.blochClass =
        (2 : ℤ) • PreBloch.Group.symbol shapeI - (2 : ℤ) • PreBloch.Group.symbol shapeNegI := by
  have hS := FiniteTypeFoundations.Whitehead.isOriented_model
  have hc := FiniteTypeFoundations.Whitehead.isCuspCoordinates
  have e := FiniteTypeFoundations.Whitehead.sum_sign_symbol_eq
  have hne := FiniteTypeFoundations.Whitehead.sum_sign_symbol_ne.1
  refine ⟨whitehead, _, isAdmissible_whitehead,
    DegreeOneTriangulation.flatteningClass_mem_blochGroup (S := Hyperbolic.Whitehead.model) hS hc
      isAdmissible_whitehead,
    fun h0 => hne ?_, fun h => ?_, ?_, e⟩
  · exact ((toPreBloch_flatteningClass _ _ isAdmissible_whitehead).symm.trans
      (congrArg _ h0)).trans (map_zero _)
  · exact FiniteTypeFoundations.Whitehead.two_smul_symbol_sub_ne_neg
      ((e.symm.trans h).trans (congrArg Neg.neg e))
  · exact hc.blochClass_mem_blochGroup hS octData

/-- All admissible choices for all its degree-one ideal triangulations have that class. -/
theorem flatteningClass_whitehead (R : DegreeOneTriangulation Hyperbolic.Whitehead.group)
    (F : Fin R.gluing.numTet → FlattenedBloch.Flattening) (hF : R.IsAdmissible F) :
    FlattenedBloch.flatteningClass R.sign F =
      FlattenedBloch.flatteningClass octData.sign octFlattening :=
  DegreeOneTriangulation.flatteningClass_eq (S := Hyperbolic.Whitehead.model)
    FiniteTypeFoundations.Whitehead.isOriented_model
    FiniteTypeFoundations.Whitehead.isCuspCoordinates
    FiniteTypeFoundations.Whitehead.volume_model_lt_top (R' := whitehead) hF isAdmissible_whitehead

/-- The extended Rogers dilogarithm of the class of the Whitehead link is `i (Vol + i π²/4)`, with
the hyperbolic volume of the complement and its Chern–Simons invariant `π²/4`. -/
theorem rogersHom_flatteningClass_whitehead
    (R : DegreeOneTriangulation Hyperbolic.Whitehead.group)
    (F : Fin R.gluing.numTet → FlattenedBloch.Flattening) (hF : R.IsAdmissible F) :
    FurtherTheory.ChernSimons.rogersHom (FlattenedBloch.flatteningClass R.sign F) =
      QuotientAddGroup.mk (Complex.I * ((Hyperbolic.Whitehead.model.volume.toReal : ℂ) +
        Complex.I * ((Real.pi : ℂ) ^ 2 / 4))) := by
  have hv : Hyperbolic.Whitehead.model.volume.toReal = 8 * lobachevsky (Real.pi / 4) := by
    rw [Hyperbolic.Whitehead.volume_eq_eight_mul_lobachevsky_of_Γ_eq_group _ rfl,
      ENNReal.toReal_ofReal (by linarith [Hyperbolic.lt_lobachevsky_pi_div_four])]
  have h₁ : (Complex.dilog Complex.I).im = 2 * lobachevsky (Real.pi / 4) := by
    have h := Complex.dilog_exp_mul_I_im (Real.pi / 2)
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I] at h
    rw [h]
    ring_nf
  have h₂ : (Complex.dilog (-Complex.I)).im = -(2 * lobachevsky (Real.pi / 4)) := by
    have h := Complex.dilog_exp_mul_I_im (-(Real.pi / 2))
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I, Complex.inv_I] at h
    rw [h, show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Hyperbolic.lobachevsky_neg]
    ring
  refine ((congrArg _ (flatteningClass_whitehead R F hF)).trans
    (FurtherTheory.ChernSimons.rogersHom_flatteningClass (N := 4) octData.sign octFlattening)).trans
      (FiniteTypeFoundations.ComplexVolumeSanity.sum_extendedRogers_whitehead.trans ?_)
  rw [h₁, h₂, hv]
  congr 1
  push_cast
  linear_combination (-(Real.pi : ℂ) ^ 2 / 4) * Complex.I_sq

/-! ### A tetrahedron folded back -/

/-- Two tetrahedra inserted at a triangle, both mapped onto a neighbour, leave the degree one. -/
theorem hasDegreeOne_folded : HasDegreeOne FurtherTheory.FoldedOctahedron.gluing
    FurtherTheory.FoldedOctahedron.sign FurtherTheory.FoldedOctahedron.map :=
  ⟨octData.idealization.regime, FurtherTheory.FoldedOctahedron.isOrientation_sign,
    fun s v hs hv => (FurtherTheory.FoldedOctahedron.localClass_map _).trans
      (hasDegreeOne_whitehead.localClass_eq s v hs hv)⟩

/-- So a map of degree one need not be injective. -/
theorem not_injective_folded : ¬ Function.Injective FurtherTheory.FoldedOctahedron.map := by
  intro h
  obtain ⟨b, hb⟩ : ∃ b : stdSimplex ℝ (Fin 4), ∀ i, 0 < b i :=
    ⟨⟨fun _ => 1 / 4, fun _ => by norm_num, by norm_num⟩, fun _ => by
      show (0 : ℝ) < 1 / 4
      norm_num⟩
  have e := OrderedGluing.eq_of_toSpace_eq_of_pos hb
    (h (a₁ := FurtherTheory.FoldedOctahedron.gluing.toSpace (0 : Fin 6) b)
      (a₂ := FurtherTheory.FoldedOctahedron.gluing.toSpace (4 : Fin 6) b) rfl)
  exact absurd e.1 (by decide)

/-- The ideal simplices of the six tetrahedra cover almost every point once as well, one of them
negatively. -/
theorem coveringDegree_folded : ∀ᵐ p : Hyperbolic.UpperHalfSpace,
    FurtherTheory.FoldedOctahedron.idealization.coveringDegree
      FurtherTheory.FoldedOctahedron.sign p = 1 := by
  refine coveringDegree_whitehead.mono fun p hp => Eq.trans ?_ hp
  let c (t : Fin 4) : ℤ := SignType.sign (octData.idealization.shape t).1.im *
    {γ : Hyperbolic.Whitehead.group | γ.1 p ∈ idealSimplex (octData.idealization.point t)}.ncard
  have h₁ : FurtherTheory.FoldedOctahedron.idealization.coveringDegree
      FurtherTheory.FoldedOctahedron.sign p = ∑ t : Fin 6,
        FurtherTheory.FoldedOctahedron.sign t * c (FurtherTheory.FoldedOctahedron.under t) :=
    Finset.sum_congr rfl fun t _ => mul_assoc _ _ _
  have h₂ : octData.idealization.coveringDegree octData.sign p =
      ∑ t : Fin 4, octData.sign t * c t := Finset.sum_congr rfl fun t _ => mul_assoc _ _ _
  rw [h₁, h₂]
  simp only [FiniteTypeFoundations.Whitehead.sign_octData]
  simp [Fin.sum_univ_succ, FurtherTheory.FoldedOctahedron.sign,
    FurtherTheory.FoldedOctahedron.under, FiniteTypeFoundations.Whitehead.octSign]

/-- The degree-one ideal triangulation by the six tetrahedra. -/
noncomputable def folded : DegreeOneTriangulation Hyperbolic.Whitehead.group where
  gluing := FurtherTheory.FoldedOctahedron.gluing
  sign := FurtherTheory.FoldedOctahedron.sign
  isOrientation := FurtherTheory.FoldedOctahedron.isOrientation_sign
  map := FurtherTheory.FoldedOctahedron.map
  idealization := FurtherTheory.FoldedOctahedron.idealization
  lift_mem t := whitehead.lift_mem (FurtherTheory.FoldedOctahedron.under t)
  tendsto_lift t := whitehead.tendsto_lift (FurtherTheory.FoldedOctahedron.under t)
  degree_one := coveringDegree_folded

/-- The class of the shapes of the six tetrahedra is that of the four: the sign of the tetrahedron
that is folded back is its sign in the glued space, not that of its lift. -/
theorem blochClass_folded : folded.blochClass = octData.idealization.blochClass := by
  refine Eq.trans ?_ FiniteTypeFoundations.Whitehead.sum_sign_symbol_eq.symm
  show ∑ t : Fin 6, FurtherTheory.FoldedOctahedron.sign t • PreBloch.Group.symbol
    (octData.idealization.shape (FurtherTheory.FoldedOctahedron.under t)) = _
  simp only [FiniteTypeFoundations.Whitehead.shape_octData_eq]
  simp [Fin.sum_univ_succ, FurtherTheory.FoldedOctahedron.sign,
    FurtherTheory.FoldedOctahedron.under]
  module

/-- The flattenings of the tetrahedra below are admissible for the six tetrahedra. -/
theorem isAdmissible_folded :
    folded.IsAdmissible fun t => octFlattening (FurtherTheory.FoldedOctahedron.under t) :=
  DegreeOneTriangulation.isAdmissible_of_isStrongFlattening
    (fun _ => Subtype.ext (FiniteTypeFoundations.Whitehead.shape_octData _).symm)
    (FurtherTheory.FoldedOctahedron.isStrongFlattening_under
      FiniteTypeFoundations.Whitehead.isStrongFlattening_octFlattening)

/-! ### Tetrahedra that leave their ideal simplices -/

/-- The tetrahedra have to stay in their ideal simplices: the map of the Whitehead link's four
tetrahedra can be changed inside the first one, with the same points at infinity, limits at the
corners and degree, so that it belongs to no degree-one ideal triangulation. -/
theorem exists_leaving_idealSimplex :
    ∃ (f : octData.gluing.Space → CuspCompactification Hyperbolic.Whitehead.group)
      (D : IdealizationData Hyperbolic.Whitehead.group octData.gluing f),
      D.point = octData.idealization.point ∧
        (∀ t i, Filter.Tendsto (D.lift t)
          (nhdsWithin (stdSimplex.vertex i) {stdSimplex.vertex i}ᶜ) (idealNhds (D.point t i))) ∧
        (∀ᵐ p : Hyperbolic.UpperHalfSpace, D.coveringDegree octData.sign p = 1) ∧
        ¬ ∃ R : DegreeOneTriangulation Hyperbolic.Whitehead.group,
          R.gluing = octData.gluing ∧ HEq R.map f := by
  obtain ⟨q, hq⟩ : ∃ q, q ∉ idealSimplex (octData.idealization.point (0 : Fin 4)) := by
    by_contra! h
    have e := volume_idealSimplex _ (octData.idealization.distinct (0 : Fin 4))
    rw [Set.eq_univ_of_forall h, Hyperbolic.UpperHalfSpace.volume_univ] at e
    exact ENNReal.ofReal_ne_top e.symm
  obtain ⟨f, D, hp, hc, hl⟩ :=
    Checks.MovedTetrahedra.exists_idealization_centre octData.idealization (0 : Fin 4) q
  have ht (t i) : Filter.Tendsto (D.lift t)
      (nhdsWithin (stdSimplex.vertex i) {stdSimplex.vertex i}ᶜ) (idealNhds (D.point t i)) := by
    rw [hp]
    exact (whitehead.tendsto_lift t i).congr' (hl t i).symm
  refine ⟨f, D, hp, ht, coveringDegree_whitehead.mono fun p h => Eq.trans ?_ h, ?_⟩
  · simp only [IdealizationData.coveringDegree, IdealizationData.shape, hp]
  · rintro ⟨R, hK, hf⟩
    obtain ⟨v, hm, hv⟩ := exists_idealSimplex_of_lift R D hK hf (0 : Fin 4)
    have e : v = octData.idealization.point (0 : Fin 4) :=
      (funext fun i => eq_of_tendsto_idealNhds (hv i) (ht _ i)).trans (congrFun hp _)
    exact hq (hc ▸ e ▸ hm _ Checks.MovedTetrahedra.centre_ne_vertex)

open FurtherTheory in
/-- Their vertices have to go to points at infinity: the vertex that the two folded tetrahedra have
in common can be sent to a point of the manifold, with all lifts in the ideal simplices and the same
degree, but such a map belongs to no degree-one ideal triangulation. -/
theorem exists_vertex_in_manifold :
    ∃ (f : FoldedOctahedron.gluing.Space → CuspCompactification Hyperbolic.Whitehead.group)
      (D : IdealizationData Hyperbolic.Whitehead.group FoldedOctahedron.gluing f),
      D.point = FoldedOctahedron.idealization.point ∧
        (∀ t x, (∀ i, x ≠ stdSimplex.vertex i) → D.lift t x ∈ idealSimplex (D.point t)) ∧
        (∀ᵐ p : Hyperbolic.UpperHalfSpace, D.coveringDegree FoldedOctahedron.sign p = 1) ∧
        ¬ ∃ R : DegreeOneTriangulation Hyperbolic.Whitehead.group,
          R.gluing = FoldedOctahedron.gluing ∧ HEq R.map f := by
  obtain ⟨f, D, hp, hm, p, hl⟩ := Checks.MovedTetrahedra.exists_idealization_vertex
  refine ⟨f, D, hp, hm, coveringDegree_folded.mono fun p h => Eq.trans ?_ h, ?_⟩
  · simp only [IdealizationData.coveringDegree, IdealizationData.shape, hp]
  · rintro ⟨R, hK, hf⟩
    obtain ⟨v, -, hv⟩ := exists_idealSimplex_of_lift R D hK hf (4 : Fin 6)
    exact FurtherNotions.IdealDegree.not_tendsto_nhds_of_tendsto_idealNhds (hv 0) p hl

/-- The points at infinity count as well: a vertex that goes to a point of the manifold can be moved to
other points at infinity, and the lifts still deform into those of the six tetrahedra, but these do
not arise from such an idealization. -/
theorem exists_deformsTo_not_isStraightening :
    ∃ (R : DegreeOneTriangulation Hyperbolic.Whitehead.group)
      (f : R.gluing.Space → CuspCompactification Hyperbolic.Whitehead.group)
      (D : IdealizationData Hyperbolic.Whitehead.group R.gluing f),
      D.DeformsTo R.idealization.lift ∧ ¬ R.IsStraightening R.sign D := by
  classical
  obtain ⟨f, L, -, -, h⟩ := Checks.MovedTetrahedra.exists_idealization_vertexPoint
  obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset
    (Finset.univ.image (octData.idealization.point (0 : Fin 4)))
  have hw' (i : Fin 4) : octData.idealization.point (0 : Fin 4) i ≠ w := fun e =>
    hw (e ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
  obtain ⟨D₀, h₀, e₀⟩ := h (octData.idealization.point (0 : Fin 4) 0) fun i hi e =>
    hi (octData.idealization.distinct _ e)
  obtain ⟨D, rfl, e⟩ := h w fun i _ => hw' i
  obtain ⟨H, h0, h1, hc, hg⟩ := D₀.exists_deformation FurtherTheory.FoldedOctahedron.idealization
    (e₀.trans Checks.MovedTetrahedra.vertexPoint_zero)
  refine ⟨folded, f, D, ⟨H, h0.trans h₀, h1, hc, hg⟩, fun hR => hw' 0 ?_⟩
  exact (congrFun (congrFun ((isStraightening_of_point_eq folded D).1 hR) (4 : Fin 6)) 0).trans
    (congrFun (congrFun e (4 : Fin 6)) 0)

/-! ### A filled cusp -/

/-- Dehn fillings have the triangulations of the manifolds that are filled: the four tetrahedra of
the Whitehead link form a degree-one ideal triangulation of the complement of the figure-eight knot,
where one cusp of the link is filled. No values at the vertices make its map continuous. -/
theorem exists_filled_cusp :
    ∃ R : DegreeOneTriangulation FurtherTheorems.FigureEight.model.Γ,
      R.gluing = FiniteTypeFoundations.Whitehead.octGluing ∧
        ¬ ∃ f : R.gluing.Space → CuspCompactification FurtherTheorems.FigureEight.model.Γ,
          Continuous f ∧ ∀ t x, (∀ i, x ≠ stdSimplex.vertex i) →
            f (R.gluing.toSpace t x) = R.map (R.gluing.toSpace t x) :=
  FurtherNotions.FigureEightFilling.exists_degreeOneTriangulation

/-- Its four shapes have admissible flattenings, but no strong ones: along some closed path in the
link of the vertex at the filled cusp the log-parameter is never zero. -/
theorem exists_isAdmissible_not_isStrongFlattening :
    ∃ R : DegreeOneTriangulation FurtherTheorems.FigureEight.model.Γ, (∃ F, R.IsAdmissible F) ∧
      ∀ F, R.IsAdmissible F → ¬ FlattenedBloch.IsStrongFlattening R.gluing R.sign F := by
  obtain ⟨R, F, -, -, h, hR⟩ := FurtherNotions.FigureEightFilling.exists_flattenings
  exact ⟨R, ⟨F 0, (h 0).2 rfl⟩, fun F hF => hR F hF.1.2.1⟩

/-- The meridian of the added solid torus counts: a flattening of the gluing with log-parameter zero
along all paths in the link of the vertex at the cusp of the complement need not be admissible. -/
theorem exists_isFlattening_not_isAdmissible :
    ∃ (R : DegreeOneTriangulation FurtherTheorems.FigureEight.model.Γ)
      (F F' : Fin R.gluing.numTet → FlattenedBloch.Flattening),
      R.IsAdmissible F ∧ ¬ R.IsAdmissible F' ∧
        FurtherNotions.IsFlattening R.gluing R.sign R.idealization.shape F' ∧
        ∀ m (γ : Fin (m + 1) → Fin R.gluing.numTet × Fin 4 × Fin 4) a, R.gluing.IsLinkCurve γ a →
          IsParabolicFixedPoint FurtherTheorems.FigureEight.model.Γ
            (R.idealization.point (γ 0).1 (a 0)) →
          FurtherNotions.linkLogParam R.gluing R.sign F' γ a = 0 := by
  obtain ⟨R, F, hF, hp, h, -⟩ := FurtherNotions.FigureEightFilling.exists_flattenings
  exact ⟨R, F 0, F 1, (h 0).2 rfl, fun h1 => one_ne_zero ((h 1).1 h1), hF 1, hp 1⟩

/-! ### The figure-eight knot -/

section FigureEight

open Complex RogersSheets StrongFlattening
open scoped Real

/-- The two tetrahedra of the figure-eight knot, the face opposite `i` glued to the face opposite
`i + 2` of the other one. -/
abbrev figureEight : OrderedGluing where
  numTet := 2
  partner a := (1 - a.1, a.2 + 2)
  partner_partner := by decide
  partner_ne := by decide

theorem isOrientation_figureEight : figureEight.IsOrientation ![1, -1] := by
  refine ⟨?_, ?_⟩ <;> decide

/-- The logarithms at `ω = exp (π i / 3)`, whose complement is `ω⁻¹`. -/
theorem log_omega :
    log (exp (π / 3 * I)) = π / 3 * I ∧ log (1 - exp (π / 3 * I)) = -(π / 3 * I) ∧
      log (exp (-(π / 3 * I))) = -(π / 3 * I) ∧ log (1 - exp (-(π / 3 * I))) = π / 3 * I := by
  have hπ := Real.pi_pos
  have key : ∀ θ : ℝ, -π < θ → θ ≤ π → log (exp (θ * I)) = θ * I := fun θ h h' =>
    log_exp (by simpa using h) (by simpa using h')
  have e : exp (π / 3 * I) + exp (-(π / 3 * I)) = 1 := by
    rw [← neg_mul, ← two_cos, ← ofReal_ofNat 3, ← ofReal_div, ← ofReal_cos, Real.cos_pi_div_three]
    norm_num
  have a := key (π / 3) (by linarith) (by linarith)
  have b := key (-(π / 3)) (by linarith) (by linarith)
  push_cast at a b
  rw [neg_mul] at b
  exact ⟨a, by rw [← e, add_sub_cancel_left]; exact b, b,
    by rw [← e, add_sub_cancel_right]; exact a⟩

/-- The strong flattenings of the figure-eight knot are those of the source. -/
theorem isStrongFlattening_figureEight_iff (F : Fin 2 → FlattenedBloch.Flattening)
    (h₀ : (F 0).z.1 = exp (π / 3 * I)) (h₁ : (F 1).z.1 = exp (-(π / 3 * I))) :
    FlattenedBloch.IsStrongFlattening figureEight ![1, -1] F ↔
      (F 0).q = -1 - 2 * (F 0).p ∧ (F 1).p = -(F 0).p ∧ (F 1).q = -(F 0).q := by
  obtain ⟨l₀, l₁, m₀, m₁⟩ := log_omega
  constructor
  · intro h
    obtain ⟨c, g, -, hc, -⟩ :=
      StrongFlattening.exists_potentials_of_isStrongFlattening isOrientation_figureEight h
    have E := fun (i : Fin 4) (k : Fin 3) => congrArg Complex.im (hc ((0 : Fin 2), i) k)
    have e00 := E 0 0
    have e01 := E 0 1
    have e02 := E 0 2
    have e10 := E 1 0
    have e11 := E 1 1
    have e12 := E 1 2
    have e20 := E 2 0
    have e21 := E 2 1
    have e22 := E 2 2
    have e30 := E 3 0
    have e31 := E 3 1
    have e32 := E 3 2
    simp [pair, pairLog, flatFst, flatSnd, Fin.succAbove, h₀, h₁, l₀, l₁, m₀, m₁]
      at e00 e01 e02 e10 e11 e12 e20 e21 e22 e30 e31 e32
    have hπ := Real.pi_pos
    have a : ((F 0).q + 1 + 2 * (F 0).p : ℝ) * π = 0 := by linarith
    have b : ((F 1).p + (F 0).p : ℝ) * π = 0 := by linarith
    have d : ((F 1).q + (F 0).q : ℝ) * π = 0 := by linarith
    simp [hπ.ne'] at a b d
    norm_cast at a b d
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · rintro ⟨hq, hr, hs⟩
    refine StrongFlattening.isStrongFlattening_of_potentials isOrientation_figureEight
      (fun t a => ((![![0, 1 + 3 * (F 0).p, 1 + 3 * (F 0).p, 0],
        ![-1 - 3 * (F 0).p, -2 - 6 * (F 0).p, -2 - 6 * (F 0).p, -1 - 3 * (F 0).p]] :
          Fin 2 → Fin 4 → ℤ) t a) * (π / 3) * I)
      ![1, (-1) ^ ((F 0).p + (F 0).q)] ?_ ?_ ?_
    · intro t
      fin_cases t
      · simp
      · simp [← mul_zpow]
    · rintro ⟨t, i⟩ k
      fin_cases t <;> fin_cases i <;> fin_cases k <;>
        simp [pair, pairLog, flatFst, flatSnd, Fin.succAbove, h₀, h₁, l₀, l₁, m₀, m₁, hq, hr,
          hs] <;>
        ring
    · rintro ⟨t, i⟩
      fin_cases t <;> fin_cases i <;>
        simp [sideSign, hq, hr, hs, ← zpow_add₀] <;>
          norm_num [zpow_neg, zpow_add₀, zpow_sub₀, zpow_mul, zpow_ne_zero]

/-- So for a degree-one triangulation by the two regular tetrahedra with its vertices at cusps the
admissible choices are the `(ω; p, q)`, `(ω⁻¹; r, s)` with `q = -1 - 2 p` and `(r, s) = -(p, q)`. -/
theorem isAdmissible_figureEight_iff (hR : (⟨R.gluing, R.sign⟩ :
      Σ K : OrderedGluing, Fin K.numTet → ℤ) = ⟨figureEight, ![1, -1]⟩)
    (hp : ∀ t i, IsParabolicFixedPoint Γ (R.idealization.point t i)) (t t' : Fin R.gluing.numTet)
    (ht : R.sign t = 1 ∧ (R.idealization.shape t).1 = exp (π / 3 * I))
    (ht' : R.sign t' = -1 ∧ (R.idealization.shape t').1 = exp (-(π / 3 * I))) :
    R.IsAdmissible F ↔ (∀ j, (F j).z = R.idealization.shape j) ∧
      (F t).q = -1 - 2 * (F t).p ∧ (F t').p = -(F t).p ∧ (F t').q = -(F t).q := by
  rw [isAdmissible_iff_of_cusps R F hp]
  obtain ⟨K, ε, _, f, D, _, _, _⟩ := R
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hR
  obtain rfl := eq_of_heq h
  obtain rfl : t = 0 := by
    revert ht
    fin_cases t <;> simp
  obtain rfl : t' = 1 := by
    revert ht'
    fin_cases t' <;> simp
  refine and_congr_right fun hz => isStrongFlattening_figureEight_iff F ?_ ?_
  · exact (congrArg Subtype.val (hz 0)).trans ht.2
  · exact (congrArg Subtype.val (hz 1)).trans ht'.2

end FigureEight

/-! ### Before the transfer relation -/

open FurtherTheory.RefinedFiveTerm (combination)

/-- The class of a triangulation with flattenings is that of their formal combination
`∑ εⱼ (zⱼ; pⱼ, qⱼ)`. -/
theorem mk_combination_eq_flatteningClass (R : DegreeOneTriangulation Γ)
    (F : Fin R.gluing.numTet → FlattenedBloch.Flattening) :
    QuotientAddGroup.mk' _ (combination R.sign F) = FlattenedBloch.flatteningClass R.sign F := by
  rw [combination, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finsupp.smul_single_one, map_zsmul]
  rfl

/-- The combinations of any two strong flattenings for the Whitehead link differ by lifted
five-term relations alone, without the transfer relation. -/
theorem combination_sub_mem_whitehead (R R' : DegreeOneTriangulation Hyperbolic.Whitehead.group)
    (F : Fin R.gluing.numTet → FlattenedBloch.Flattening)
    (F' : Fin R'.gluing.numTet → FlattenedBloch.Flattening) (hF : R.IsAdmissible F)
    (hF' : R'.IsAdmissible F') (hs : FlattenedBloch.IsStrongFlattening R.gluing R.sign F)
    (hs' : FlattenedBloch.IsStrongFlattening R'.gluing R'.sign F') :
    combination R.sign F - combination R'.sign F' ∈ FlattenedBloch.fiveTermRelations := by
  have hS := FiniteTypeFoundations.Whitehead.isOriented_model
  have hc := FiniteTypeFoundations.Whitehead.isCuspCoordinates
  have hvol := FiniteTypeFoundations.Whitehead.volume_model_lt_top
  obtain ⟨φ, I, hφ, hz⟩ := DegreeOneTriangulation.exists_hasDegreeOne
    (S := Hyperbolic.Whitehead.model) hS hc hvol hF.1.2.1 hs
  obtain ⟨φ', I', hφ', hz'⟩ := DegreeOneTriangulation.exists_hasDegreeOne
    (S := Hyperbolic.Whitehead.model) hS hc hvol hF'.1.2.1 hs'
  exact FurtherTheory.RefinedFiveTerm.combination_sub_mem (S := Hyperbolic.Whitehead.model) hS hc
    octData hφ hφ' I I' hz hz' hs hs'

end RefinedBlochInvariantSanity
