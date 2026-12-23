/-
Tests for the canonical grading modulo two of instanton homology.
-/
import Canon.InstantonFloer.Admissible.CanonicalParity
import Canon.Lemmas.SharedLemmasB.TrivialInstantons
import Canon.Lemmas.InstantonFloer.Admissible.TorusClasses
import Canon.Lemmas.InstantonFloer.Admissible.TorusGrading
import Canon.Lemmas.InstantonFloer.Admissible.TorusKernel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.ExistsRegular
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.CylinderDegree
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Parity

/-!
# Tests for the canonical grading modulo two of instanton homology

The canonical grading exists and is unique for all data.  It does not depend on the reducible
connections and on the orientations of the generators, and it is a grading.  The two generators of
the three-torus are odd.  The map of a cobordism has a degree for the canonical gradings, which is
that of the source for cylinders and for surgeries.  The definition agrees with that of the source:
for a cobordism from the three-torus the canonical grading is the only one with this degree.  Each
admissible bundle has reducible connections, and no generator is reducible.
-/

noncomputable section

namespace GaugeAnalysis.CanonicalParitySanity

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb InstantonFloer.Admissible
open SpectralFlow (IsSpectralFlow eigenspace)
open FurtherProofs
open SharedLemmasB.TrivialInstantons (trivialFrames constantSection constantSection_apply
  isConnection_trivial isZeroForm_constantSection)
open InstantonWeb.FlatModel (smul_zero_end)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {w : Set M} {a : FloerData o w}

section Grading

variable {d : OrientationData a} {ε : a.CriticalClass → ZMod 2}

/-- Property. The canonical grading exists and is unique. -/
theorem existsUnique_isCanonicalParity (d : OrientationData a) : ∃! ε, IsCanonicalParity d ε :=
  let ⟨_, h⟩ := InstantonKnot.exists_isCanonicalParity d
  ⟨_, h, fun _ h' => InstantonKnot.isCanonicalParity_unique h' h⟩

/-- Property. It is the same for all representatives and orientations of the generators. -/
theorem isCanonicalParity_iff (d d' : OrientationData a) (ε : a.CriticalClass → ZMod 2) :
    IsCanonicalParity d ε ↔ IsCanonicalParity d' ε :=
  InstantonKnot.isCanonicalParity_iff

/-- Property. Every reducible connection on the bundle of a generator gives its degree. -/
theorem eventually_eq_one_add (hε : IsCanonicalParity d ε) (x : a.CriticalClass)
    {θ : FrameOneForm a.atlas} (hθ : IsReducible (d.rep x).bundle θ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ n : ℤ,
      IsSpectralFlow (hessianPath a.metric a.perturbation (d.rep x).spin θ (d.rep x).form δ) 0 1 n →
        ε x = (1 + n : ℤ) := by
  have := a.t2Space
  have := a.compactSpace
  have := a.connectedSpace
  have hA (i : a.atlas.Index) := (a.isPositive i).1
  obtain ⟨b, hb⟩ := InstantonKnot.Official.exists_isFraming_endOperator a.isOriented hA d.field
    (π := a.perturbation) (L := (d.rep x).spin) (d.rep x).isConnection
  obtain ⟨b₀, hb₀⟩ := InstantonKnot.Official.exists_isFraming_endOperator a.isOriented hA d.field
    (π := ([] : Perturbation a.atlas univ w)) (L := (d.rep x).spin) hθ.1
  have e := InstantonKnot.eq_intCast_of_isCanonicalParity hε (d.representative x).1 hb hθ hb₀
  rw [(d.representative x).2] at e
  filter_upwards [InstantonKnot.Official.eventually_even_of_isSpectralFlow a.isOriented hA hθ.1
    (d.rep x).isConnection (Supplements.isGoodOver a.isGood _ (d.representative x).1.2).1 hb hb₀]
    with δ h n hn
  obtain ⟨r, hr⟩ := h n hn
  rw [e, ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact ⟨r - (b₀.n - b₀.m), by push_cast; linarith⟩

/-- Non-example. The opposite grading is not canonical. -/
theorem not_isCanonicalParity_add_one (hε : IsCanonicalParity d ε) (x : a.CriticalClass) :
    ¬ IsCanonicalParity d fun y => ε y + 1 := fun h => by
  simpa using congrFun (InstantonKnot.isCanonicalParity_unique h hε) x

/-- Property. It is a grading: the degrees at the ends of a path of connections differ by the index
of the linearised equation. -/
theorem isParity_of_isCanonicalParity (hε : IsCanonicalParity d ε) : d.IsParity ε :=
  InstantonKnot.isParity_of_isCanonicalParity hε

end Grading

section Torus

open InstantonFloer.Admissible.TorusModel (data isGood card_criticalClass
  eq_one_of_isCanonicalParity)

/-- Computed value. The flat three-torus has two generators, and both are odd. -/
theorem isCanonicalParity_torus : Nat.card (data isGood).CriticalClass = 2 ∧
    ∃ d : OrientationData (data isGood), ∀ ε, IsCanonicalParity d ε ↔ ε = fun _ => 1 := by
  have hA (i : (data isGood).atlas.Index) := ((data isGood).isPositive i).1
  have := (data isGood).t2Space
  have := (data isGood).compactSpace
  choose c hc using fun x : (data isGood).CriticalClass => Quot.exists_rep x
  choose b hb using fun x => InstantonKnot.Official.exists_isFraming_endOperator
    (data isGood).isOriented hA TorusParity.axisField (π := (data isGood).perturbation)
    (L := (c x).1.spin) (c x).1.isConnection
  let d : OrientationData (data isGood) := ⟨TorusParity.axisField, fun x => ⟨c x, hc x⟩, fun x =>
    Quot.mk _ ⟨b x, hb x⟩⟩
  refine ⟨card_criticalClass isGood, d, fun ε => ⟨eq_one_of_isCanonicalParity, ?_⟩⟩
  rintro rfl
  obtain ⟨ε, hε⟩ := InstantonKnot.exists_isCanonicalParity d
  rwa [← eq_one_of_isCanonicalParity hε]

end Torus

section Cobordisms

variable {K N : InstantonKnot.FloerSlice} (e : InstantonKnot.SliceIso K N)

/-- Property. The rule for cobordisms: for the canonical gradings of its ends the map of a cobordism
with a complex line bundle has a degree which belongs to the cobordism alone.  It is the index of
`d* ⊕ d⁺` on real one-forms, which the source writes in Betti numbers, and the number of the ends.
-/
theorem hasShiftFor_of_isCanonicalParity {ι κ : Type} [Fintype ι] [Fintype κ]
    {N : ι → InstantonKnot.FloerSlice} {N' : κ → InstantonKnot.FloerSlice}
    {X : InstantonKnot.Bordism N N'} {i : ℤ} (hi : X.HasFormIndex i) {s : X.Space → ℍ[ℝ]}
    (hs : X.bundle.IsUnitSection s) {ε : ∀ e, (Sum.elim N N' e).data.CriticalClass → ZMod 2}
    (hε : ∀ e, IsCanonicalParity (Sum.elim N N' e).orientation (ε e)) :
    X.HasShiftFor ε (i + Fintype.card (ι ⊕ κ)) :=
  hi.hasShiftFor hs hε

/-- Computed value. The cylinder has `ι(W) = 0`, and its map has degree zero for the canonical
gradings, whatever the metrics, perturbations and vector fields at its two ends. -/
theorem hasShift_cylinder (he : e.HasSign true) (hK : IsCanonicalParity K.orientation K.parity)
    (hN : IsCanonicalParity N.orientation N.parity) : (e.cylinder he).toBordism.HasShift 0 :=
  e.hasShift_cylinder he hK hN

/-- Computed value. With both ends coming in the cylinder has `ι(W) = 1 - b₁`, and its map has the
degree `b₁ + 1`. -/
theorem hasShift_evaluation (he : e.HasSign false) (hK : IsCanonicalParity K.orientation K.parity)
    (hN : IsCanonicalParity N.orientation N.parity) :
    (e.evaluation he).toBordism.HasShift (K.marked.betti + 1) := by
  have h := e.hasShift_evaluation he hN hK
  rwa [K.harmonicRank_eq, Nat.cast_add, Nat.cast_one] at h

/-- Computed values. The cobordism of a surgery that makes the first Betti number larger has
`ι(W) = 1`, and its map is odd; one that makes it smaller has `ι(W) = 0`, and its map is even. -/
theorem hasShift_surgery {N : Fin 3 → InstantonKnot.FloerSlice} {κ : ℝ × ℂ → (N 0).Space}
    {f : (N 0).Space → (N 1).Space} {ν : ℝ × ℂ → (N 1).Space} {f' : (N 0).Space → (N 2).Space}
    {ν' : ℝ × ℂ → (N 2).Space} {hτ : InstantonKnot.IsTube (InstantonKnot.unroll κ)}
    {ψ : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) (N 0).Space (N k).Space ∞}
    {τ : ∀ k, Circle × ℂ → (N k).Space} {h : InstantonKnot.IsTriangle N κ f ν f' ν' hτ ψ τ}
    {T : InstantonKnot.MetricFrame (𝓡 4) (InstantonKnot.Circuit hτ) 4}
    {F : InstantonKnot.QuaternionBundle T}
    {W : ∀ i, InstantonKnot.Bordism (fun _ : Unit => N i) fun _ : Unit => N (i + 1)}
    (hF : h.IsBundle F) (hW : h.IsTrace F W)
    (hN : ∀ i, IsCanonicalParity (N i).orientation (N i).parity) (i : Fin 3) :
    ((N (i + 1)).marked.betti = (N i).marked.betti + 1 → (W i).HasShift 1) ∧
      ((N i).marked.betti = (N (i + 1)).marked.betti + 1 → (W i).HasShift 0) :=
  ⟨(hW.hasShift hF hN i).1, fun hb => (hW.hasShift hF hN i).2 (i + 1) (by omega)⟩

/-- Two gradings of the ends for which the map of a cobordism has the same degree have the same sums.
-/
theorem sum_eq_of_hasShiftFor {ι κ : Type} [Fintype ι] [Fintype κ]
    {N : ι → InstantonKnot.FloerSlice} {N' : κ → InstantonKnot.FloerSlice}
    {X : InstantonKnot.Bordism N N'} {s : ZMod 2}
    {ε ε' : ∀ e, (Sum.elim N N' e).data.CriticalClass → ZMod 2} (h : X.HasShiftFor ε s)
    (h' : X.HasShiftFor ε' s) (x : ∀ e, (Sum.elim N N' e).data.CriticalClass) :
    ∑ e, ε e (x e) = ∑ e, ε' e (x e) := by
  let _ := borel X.Space
  have : BorelSpace X.Space := ⟨rfl⟩
  obtain ⟨m⟩ := X.nonempty_model
  obtain ⟨P, -, -, -, hP⟩ := m.exists_isRegularOver one_pos
  obtain ⟨R, hR⟩ := hP.isCylindrical.isAdapted
  let y (e) : (InstantonKnot.Bordism.slice N N' e).CriticalClass :=
    (Sum.elim N N' e).classEquiv.symm (x e)
  obtain ⟨A, hA, hAx⟩ := m.ends.isEndSystem.exists_isConnection_map_eq (Φ := m.ends.toEnd)
    fun e => (Quotient.out (y e)).2.1
  have hAy (R') (hR' : 1 ≤ R') (e) : (m.ends.toEnd e).IsConstantAfter A (y e) R' :=
    ⟨Quotient.out (y e), Quotient.out_eq (y e), fun t z ht => hAx e t z (hR'.trans_lt ht)⟩
  obtain ⟨C, hC⟩ := m.ends.isEndSystem.exists_isSobolevPiece_univ
  have hC := m.bundle.imaginaryForms.isEmbedded hC
  have hA' := m.ends.exists_norm_le hA (hAy 1 le_rfl)
  have hR' (e) : (m.ends.toEnd e).IsSliceTermAfter P.fixedTerm.toFun (max 1 R) :=
    fun A hA t z ht => hR e A hA t z ((le_max_right _ _).trans_lt ht)
  have e1 := h m P.fixedTerm A _ (max 1 R) hA hA' hC y hR' (hAy _ (le_max_left _ _))
  have e2 := h' m P.fixedTerm A _ (max 1 R) hA hA' hC y hR' (hAy _ (le_max_left _ _))
  simpa [y] using add_right_cancel (e1.symm.trans e2)

/-- The flat three-torus as an end of cobordisms, with odd generators. -/
def torusSlice (d : OrientationData (TorusModel.data TorusModel.isGood))
    (c : MarkedConnection (TorusModel.data TorusModel.isGood).atlas univ TwistedTorus.dualCircle) :
    InstantonKnot.FloerSlice where
  marked :=
    { Y := Manifold.FlatTorus 3
      connectedSpace := InstantonFloer.TorusAxis.connectedSpace
      orientation := Manifold.FlatTorus.orientation 3
      surface := TwistedTorus.thirdPhase
      contMDiff_surface := TwistedTorus.contMDiff_thirdPhase
      norm_surface := fun m => Manifold.FlatTorus.norm_torusPhase _ m
      regular_surface := fun m _ => TwistedTorus.angularForm_thirdPhase_ne_zero m
      grading := fun _ => 1
      contMDiff_grading := contMDiff_const
      norm_grading := by simp
      curve := TwistedTorus.dualCircle
      isTransverseCurve := TwistedTorus.isTransverseCurve_dualCircle
      odd_ncard := by
        rw [TwistedTorus.dualCircle_inter_thirdPhase, ncard_singleton]
        exact odd_one
      genus := 1 }
  data := TorusModel.data TorusModel.isGood
  orientation := d
  parity := fun _ => 1
  isParity := isParity_of_isCanonicalParity ((TorusModel.isCanonicalParity_iff d).2 rfl)
  reference := c
  nonempty_orientedFrame := ⟨InstantonFloer.Closed.torusModel⟩

/-- Property. **The definition agrees with that of the source**, which fixes the grading by the odd
generators of the three-torus and by the degrees of the maps of cobordisms: for a cobordism from the
torus the canonical grading of the other end is the only one for which its map has the right degree.
-/
theorem isCanonicalParity_iff_hasShiftFor {d c} {N : InstantonKnot.FloerSlice}
    {X : InstantonKnot.Bordism (fun _ : Unit => torusSlice d c) fun _ : Unit => N} {i : ℤ}
    (hi : X.HasFormIndex i) {s : X.Space → ℍ[ℝ]} (hs : X.bundle.IsUnitSection s)
    {ε : N.data.CriticalClass → ZMod 2} : IsCanonicalParity N.orientation ε ↔
      X.HasShiftFor (fun | .inl _ => fun _ => 1 | .inr _ => ε) i := by
  have key {ε' : N.data.CriticalClass → ZMod 2} (h : IsCanonicalParity N.orientation ε') :
      X.HasShiftFor (fun | .inl _ => fun _ => 1 | .inr _ => ε') i := by
    have h1 := hasShiftFor_of_isCanonicalParity hi hs
      (ε := fun | .inl _ => fun _ => 1 | .inr _ => ε') (by
        rintro (_ | _)
        exacts [(TorusModel.isCanonicalParity_iff d).2 rfl, h])
    rwa [show ((Fintype.card (Unit ⊕ Unit) : ℕ) : ZMod 2) = 0 from rfl, add_zero] at h1
  refine ⟨key, fun h => ?_⟩
  obtain ⟨ε', h', -⟩ := existsUnique_isCanonicalParity N.orientation
  suffices ε = ε' from this ▸ h'
  funext y
  simpa using sum_eq_of_hasShiftFor h (key h') fun
    | .inl _ => Quot.mk _ (TorusModel.criticalPoint TorusModel.isGood true)
    | .inr _ => y

end Cobordisms

section Reducible

omit [IsManifold (𝓡 3) ∞ M] in
/-- Example. The trivial connection is reducible: the constant sections are parallel. -/
theorem isReducible_trivial [Nonempty M] (A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)) :
    IsReducible (trivialFrames A) 0 := by
  obtain ⟨i, x, hx, -⟩ := A.exists_chart (Classical.arbitrary M)
  refine ⟨isConnection_trivial, constantSection A (soBasis 0),
    isZeroForm_constantSection (star_soBasis 0), fun h => ?_, fun j y hy => funext fun μ => ?_⟩
  · have e := congrFun (congrFun h i) x
    rw [constantSection_apply hx] at e
    have := congrArg (fun a : End3 => a (EuclideanSpace.single 1 1) 2) e
    simp [soBasis] at this
  · have h1 : constantSection A (soBasis 0) j =ᶠ[𝓝 y] fun _ => soBasis 0 :=
      Filter.eventually_of_mem ((A.isOpen_domain j).mem_nhds hy) fun z hz =>
        constantSection_apply hz
    simp [covDeriv, pderiv, h1.fderiv_eq]

/-- Property. Each bundle of the theory has a reducible connection. -/
theorem exists_isReducible (c : MarkedConnection a.atlas univ w) : ∃ θ, IsReducible c.bundle θ :=
  InstantonKnot.exists_isReducible c

omit [IsManifold (𝓡 3) ∞ M] in
/-- The extended Hessian vanishes at a parallel section. -/
theorem extendedHessian_parallel {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} (g : BifoldMetric A)
    {w' : Set M} (π : Perturbation A univ w') {P : BifoldBundle A}
    (L : SpinLift P (univ \ (∅ ∪ w'))) {θ : FrameOneForm A} {γ : FrameZeroForm A}
    (h : ∀ i, ∀ x ∈ A.domain i, covDeriv θ γ i x = 0)
    (i : A.Index) {x : Coord 3} (hx : x ∈ A.domain i) :
    (extendedHessian g π L θ (γ, 0)).1 i x = 0 ∧ (extendedHessian g π L θ (γ, 0)).2 i x = 0 := by
  have h0 (s : ℝ) : θ + s • (0 : FrameOneForm A) = θ := by
    funext j y ν
    exact (congrArg _ (smul_zero_end s)).trans (add_zero _)
  have e (ν) : raised g (0 : FrameOneForm A) i ν = fun _ => 0 := funext fun z => by
    simp [raised, smul_zero_end]
  refine ⟨?_, funext fun μ => ?_⟩
  · simp [extendedHessian, covAdjoint, pderiv, e]
  · simp [extendedHessian, starTwo, covCurl, Perturbation.gradientDeriv, congrFun (h i x hx) μ,
      pderiv, h0]

/-- Non-example. No generator is reducible. -/
theorem not_isReducible (c : a.toWebData.CriticalPoint) : ¬ IsReducible c.1.bundle c.1.form := by
  rintro ⟨-, γ, hγ, h0, h⟩
  exact h0 (congrArg Prod.fst ((Supplements.isGoodOver a.isGood c.1 c.2).1 (γ, 0) hγ
    GaugeAnalysis.isOneForm_zero fun i x hx => extendedHessian_parallel _ _ _ h i hx))

end Reducible

section Operators

variable {P : BifoldBundle a.atlas} {θ α : FrameOneForm a.atlas} {w' : Set M}
  (π : Perturbation a.atlas univ w') (L : SpinLift P (univ \ (∅ ∪ w')))

/-- Property. The eigenvectors of the operators from `θ` to `α` are those of the combinations of the
extended Hessians, on the smooth pairs of a section and a 1-form. -/
theorem mem_eigenspace_hessianPath_iff (hθ : P.IsConnection θ) (hα : P.IsConnection α)
    (δ s μ : ℝ) {u : FramePair a.atlas} (h0 : P.IsZeroForm u.1) (h1 : P.IsOneForm u.2) :
    u ∈ eigenspace (hessianPath a.metric π L θ α δ s) μ ↔
      restrictPair ((1 - s) • (extendedHessian a.metric ([] : Perturbation a.atlas univ w') L θ u -
        δ • u) + s • extendedHessian a.metric π L α u) = μ • u := by
  have := a.t2Space
  have := a.compactSpace
  have hA (i : a.atlas.Index) := (a.isPositive i).1
  borelize M
  obtain ⟨S, hS⟩ :=
    InstantonKnot.Official.exists_isTermOf (I := 𝓡 3) a.metric a.isOriented hA π L hα
  set e := InstantonKnot.Official.pairEquiv (I := 𝓡 3) a.metric a.isOriented hA hα
  obtain ⟨v, hv⟩ := e.symm.surjective ⟨u, h0, h1⟩
  obtain rfl : (e.symm v).1 = u := congrArg Subtype.val hv
  rw [InstantonKnot.Official.eigenspace_hessianPath a.isOriented hA hα hS hθ hα,
    InstantonKnot.Official.restrictPair_hessianPath a.isOriented hA hα hS hθ hα]
  constructor
  · rintro ⟨v', hv', h⟩
    obtain rfl := e.symm.injective (Subtype.ext h)
    exact congrArg (fun z => (e.symm z).1) (SpectralFlow.mem_eigenspace_toPMap_iff.1 hv') |>.trans
      (congrArg Subtype.val (map_smul e.symm μ v'))
  · exact fun h => ⟨v, SpectralFlow.mem_eigenspace_toPMap_iff.2 (e.symm.injective
      (Subtype.ext (h.trans (congrArg Subtype.val (map_smul e.symm μ v)).symm))), rfl⟩

/-- Property. A parallel section is an eigenvector of the first operator, with the eigenvalue `-δ`.
-/
theorem parallel_mem_eigenspace (hθ : P.IsConnection θ) (hα : P.IsConnection α) (δ : ℝ)
    {γ : FrameZeroForm a.atlas} (hγ : P.IsZeroForm γ)
    (h : ∀ i, ∀ x ∈ a.atlas.domain i, covDeriv θ γ i x = 0) :
    (γ, 0) ∈ eigenspace (hessianPath a.metric π L θ α δ 0) (-δ) := by
  refine (mem_eigenspace_hessianPath_iff π L hθ hα δ 0 (-δ) hγ isOneForm_zero).2 ?_
  have h1 := InstantonKnot.Official.isLinearMap_restrictPair (A := a.atlas)
  have h2 : restrictPair (extendedHessian a.metric ([] : Perturbation a.atlas univ w') L θ (γ, 0)) =
      0 := by
    refine Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => ?_) <;>
    by_cases hx : x ∈ a.atlas.domain i
    · simp [restrictPair, hx, (extendedHessian_parallel a.metric [] L h i hx).1]
    · simp [restrictPair, hx]
    · simp [restrictPair, hx, congrFun (extendedHessian_parallel a.metric [] L h i hx).2 μ]
    · simp [restrictPair, hx]
  have h3 : restrictPair ((γ, 0) : FramePair a.atlas) = (γ, 0) :=
    InstantonKnot.Official.restrictPair_eq_self (P := P) ⟨hγ, isOneForm_zero⟩
  rw [h1.map_add, h1.map_smul, h1.map_smul, h1.map_sub, h1.map_smul, h2, h3]
  module

end Operators

end GaugeAnalysis.CanonicalParitySanity

namespace Supplements.CanonicalParity

open scoped Manifold
open Set InstantonWeb GaugeAnalysis InstantonFloer.Admissible.TorusModel

/-- Non-example. On the flat torus the constant connection with two generators of `so(3)` and zero
for components is not reducible: parallel sections commute with the curvature. -/
theorem not_isReducible_torus : ¬ IsReducible bundle connection := by
  rintro ⟨-, γ, hγ, h0, h⟩
  refine h0 (eq_zero_of_covAdjoint_covDeriv hγ fun i x hx ↦ ?_)
  rw [covAdjoint_of_eq (v := 0) (fun y hy μ ↦ congrFun (h i y hy) μ) hx]
  simp

/-- Computed value. On the trivial bundle of the flat torus the constant sections have the eigenvalue
`-δ` for the first operator at the trivial connection. -/
theorem constant_mem_eigenspace {w : Set Torus} (L : SpinLift bundle (univ \ (∅ ∪ w))) (δ : ℝ)
    {c : End3} (hc : star c = -c) : (constZero c, 0) ∈ SpectralFlow.eigenspace
      (hessianPath metric ([] : Perturbation atlas univ w) L 0 0 δ 0) (-δ) :=
  have h : bundle.IsConnection 0 := SharedLemmasB.TrivialInstantons.isConnection_trivial
  CanonicalParitySanity.parallel_mem_eigenspace (a := data isGood) [] L h h δ
    (isZeroForm_constZero hc) fun i x hx ↦ funext fun μ ↦
      (covDeriv_constZero 0 c hx μ).trans (by change (0 : End3) * c - c * 0 = 0; simp)

end Supplements.CanonicalParity

end
