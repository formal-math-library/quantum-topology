/-
Families of curves with finitely many parameters have no defects, for almost all coefficients.
-/
import Canon.Lemmas.BareCurves.Position.Jets
import Canon.Lemmas.BareCurves.Position.Near
import Canon.Lemmas.BareCurves.Position.Slice
import Canon.Lemmas.BareCurves.RegularMaps

/-!
# Curves without defects

A defect of a curve is given by equations for the values and derivatives at its points.  There are
more of them than coordinates of these points, by two at least, and they are regular if the curves
of the family move freely at the defects.  So in a family with one parameter more than coefficients
there are no defects, for almost all coefficients.

## Main results

* `BareCurves.IsMapFamily.ae_defects_eq_empty`: **general position**.
* `BareCurves.IsMapFamily.frequently_defects_eq_empty`: curves without defects are dense.
-/

open Filter Function Manifold Manifold.BoundaryChartChange MeasureTheory Module Set SkeinCount
  Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Algebra

/-- An equation for dependent vectors in space, regular where they are not both zero. -/
private theorem exists_minor {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A B : W →L[ℝ] EuclideanSpace ℝ (Fin 3)) {w₀ : W} (h0 : A w₀ ≠ 0 ∨ B w₀ ≠ 0)
    (hd : ¬ LinearIndependent ℝ ![A w₀, B w₀]) :
    ∃ (g : W → ℝ) (ψ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (a b : ℝ), ContDiff ℝ ∞ g ∧
      (∀ w, ¬ LinearIndependent ℝ ![A w, B w] → g w = 0) ∧
      HasFDerivAt g (ψ.comp (b • A - a • B)) w₀ ∧ Surjective ψ ∧ ψ (A w₀) = 0 ∧ ψ (B w₀) = 0 ∧
      (a ≠ 0 ∨ b ≠ 0) ∧ (B w₀ ≠ 0 → b ≠ 0) := by
  obtain ⟨v, a, b, hv, ha, hb⟩ : ∃ (v : EuclideanSpace ℝ (Fin 3)) (a b : ℝ), v ≠ 0 ∧
      A w₀ = a • v ∧ B w₀ = b • v := by
    by_cases h1 : B w₀ = 0
    · exact ⟨A w₀, 1, 0, h0.resolve_right (not_not.2 h1), (one_smul _ _).symm, by simp [h1]⟩
    · by_contra! h2
      refine hd (LinearIndependent.pair_symm_iff.1 ((LinearIndependent.pair_iff' h1).2
        fun a ha => h2 (B w₀) a 1 h1 ha.symm (one_smul _ _).symm))
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h1
    exact hv (PiLp.ext h1)
  obtain ⟨l, hl⟩ := exists_ne j
  let φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := (v j)⁻¹ • EuclideanSpace.proj j
  let ψ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj l - v l • φ
  have hφ : φ v = 1 := inv_mul_cancel₀ hj
  have hψ : ψ v = 0 := by simp [ψ, hφ]
  refine ⟨fun w => φ (B w) * ψ (A w) - φ (A w) * ψ (B w), ψ, a, b, by fun_prop, fun w hw => ?_, ?_,
    fun r => ⟨r • EuclideanSpace.single l 1, by simp [ψ, φ, hl.symm]⟩, by simp [ha, hψ],
    by simp [hb, hψ], ?_, ?_⟩
  · simp only [LinearIndependent.pair_iff, not_forall, not_and_or] at hw
    obtain ⟨s, t, h1, h2⟩ := hw
    have h3 := congrArg φ h1
    have h4 := congrArg ψ h1
    simp only [map_add, map_smul, smul_eq_mul, map_zero] at h3 h4
    obtain h2 | h2 := h2
    · exact (mul_eq_zero_iff_left h2).1 (by linear_combination φ (B w) * h4 - ψ (B w) * h3)
    · exact (mul_eq_zero_iff_left h2).1 (by linear_combination ψ (A w) * h3 - φ (A w) * h4)
  · have h1 := (((φ.comp B).hasFDerivAt (x := w₀)).mul ((ψ.comp A).hasFDerivAt (x := w₀))).sub
      (((φ.comp A).hasFDerivAt (x := w₀)).mul ((ψ.comp B).hasFDerivAt (x := w₀)))
    refine h1.congr_fderiv ?_
    ext w
    simp [ha, hb, hψ, hφ]
  · by_contra! h1
    simp [ha, hb, h1] at h0
  · rintro h1 rfl
    simp [hb] at h1

/-- Multiples of the images of dependent vectors are dependent. -/
private theorem not_linearIndependent_smul {W R : Type*} [AddCommGroup W] [Module ℝ W]
    [AddCommGroup R] [Module ℝ R] (A : W →ₗ[ℝ] R) {u v : W} (h : ¬ LinearIndependent ℝ ![u, v])
    (a b : ℝ) : ¬ LinearIndependent ℝ ![a • A u, b • A v] := fun h1 => by
  refine h (LinearIndependent.pair_iff.2 fun s t h2 => ?_)
  have ha : a ≠ 0 := left_ne_zero_of_smul (h1.ne_zero 0)
  have hb : b ≠ 0 := left_ne_zero_of_smul (h1.ne_zero 1)
  have h3 := LinearIndependent.pair_iff.1 h1 (s * b) (t * a) <| calc
    _ = (a * b) • A (s • u + t • v) := by rw [map_add, map_smul, map_smul]; module
    _ = 0 := by rw [h2, map_zero, smul_zero]
  exact ⟨(mul_eq_zero_iff_right hb).1 h3.1, (mul_eq_zero_iff_right ha).1 h3.2⟩

/-- Vectors of the plane in coordinates. -/
private theorem eq_add_smul_single (v : EuclideanSpace ℝ (Fin 2)) :
    v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
  ext j
  fin_cases j <;> simp

end Algebra

section Directions

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The direction of the boundary. -/
private def edge (p : S) : directions p :=
  ⟨EuclideanSpace.single 1 1, fun _ => by simp⟩

/-- It is a direction. -/
private theorem edge_ne_zero (p : S) : edge p ≠ 0 := fun h => by
  simpa [edge] using congrArg (fun a : directions p => (a : EuclideanSpace ℝ (Fin 2)) 1) h

/-- It is the only one at the boundary. -/
private theorem exists_eq_smul_edge {p : S} (hp : p ∈ (𝓡∂ 2).boundary S) (k : directions p) :
    ∃ r : ℝ, k = r • edge p := by
  refine ⟨(k : EuclideanSpace ℝ (Fin 2)) 1, Subtype.ext ?_⟩
  ext j
  fin_cases j
  · simpa [edge] using k.2 hp
  · simp [edge]

/-- A point has at most two coordinates. -/
private theorem finrank_directions_le (p : S) : finrank ℝ (directions p) ≤ 2 := by
  simpa using (directions p).finrank_le

end Directions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {c : OpenPartialHomeomorph X E}
  {L : E ≃L[ℝ] EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}

variable (c L) in
/-- A map and its derivative along the boundary, in the threefold. -/
private def edgeJet (u : S → X) (q : S) : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  ((L (c (u q))).1, (L (coordinatesDeriv (E := E) c (u q) (edgeDeriv E u q))).1)

variable (c) in
/-- A map and its derivative in the coordinates `c`. -/
private def innerJet (u : S → X) (q : S) : E × (EuclideanSpace ℝ (Fin 2) →L[ℝ] E) :=
  (c (u q), (coordinatesDeriv (E := E) c (u q)).comp (curveDeriv u q))

variable [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {J : V → EndoField E X} {U : Set V} {w : V → S → X}
  (h : IsMapFamily J i U w)

include h

section Equations

variable {z : V} (hz : z ∈ U)

include hz

/-- Double points, if one of the points is inside. -/
private theorem exists_equations_pair {P : Fin 2 → S} (hPi : Injective P)
    (hP : P 0 ∈ (𝓡∂ 2).interior S) (hPw : w z (P 0) = w z (P 1))
    (hv : HasVelocities (E := E) i w z (range P)) {T : Set (V × (Fin 2 → S))}
    (hT : ∀ x ∈ T, (P 1 ∈ (𝓡∂ 2).boundary S → x.2 1 ∈ (𝓡∂ 2).boundary S) ∧
      w x.1 (x.2 0) = w x.1 (x.2 1)) :
    ∃ e : Equations V (Fin 2 → S), e.pairs ∈ 𝓝[T] (z, P) ∧ e.a + 2 ≤ e.b := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by rw [h.finrank_eq]; norm_num)
  have h1 : ∀ᶠ q in 𝓝 (P 0), q ∉ (𝓡∂ 2).boundary S :=
    (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isOpen_compl.mem_nhds
      ((𝓡∂ 2).compl_boundary.ge hP)
  let G : (∀ l, E × (directions (P l) →L[ℝ] E)) →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ _ _).comp (.proj 0) - (ContinuousLinearMap.fst ℝ _ _).comp (.proj 1)
  refine (h.exists_equations_jets hz (IsManifold.chart_mem_maximalAtlas (w z (P 0))) (P := P)
    (Fin.forall_fin_two.2 ⟨mem_chart_source E _, hPw ▸ mem_chart_source E _⟩) hPi hv
    (k := edge) (fun l => edge_ne_zero _) (T := ![⊤, ⊥]) (Fin.forall_fin_two.2 ⟨?_, ?_⟩) (g := G)
    (by fun_prop) (ContinuousLinearMap.hasFDerivAt (E := ∀ l, E × (directions (P l) →L[ℝ] E))
      (F := E) G) (fun b => ⟨![b, 0], 0, by simp, fun j hj => ?_⟩) (Q := T) ?_).imp
    fun e he => ⟨he.1, ?_⟩
  · exact h1.mono fun q hq hqb => absurd hqb hq
  · refine .of_forall fun q hq e he => ?_
    obtain ⟨m, hm⟩ := h.mapsTo z hz hq
    obtain rfl : e = 0 := by simpa using he
    exact ⟨m, hm, 0, (map_zero _).trans (map_zero _).symm⟩
  · simp [G, hj]
  · filter_upwards [self_mem_nhdsWithin] with x hx
    refine ⟨Fin.forall_fin_two.2 ⟨fun hb => absurd hb h1.self_of_nhds, (hT x hx).1⟩, ?_⟩
    simp [G, jets, (hT x hx).2]
  · rw [he.2.1, he.2.2, h.finrank_eq, Fin.sum_univ_two]
    exact Nat.add_le_add_right
      (Nat.add_le_add (finrank_directions_le (P 0)) (finrank_directions_le (P 1))) 2

/-- Equations for the jets at several boundary points. -/
private theorem exists_equations_edge (hc : IsSliceChart (E := E) i c L) {ι : Type} [Fintype ι]
    {P : ι → S} (hPi : Injective P) (hPc : ∀ l, w z (P l) ∈ c.source)
    (hv : HasVelocities (E := E) i w z (range P)) {B : Type} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [FiniteDimensional ℝ B] (hB : Fintype.card ι + 2 ≤ finrank ℝ B)
    {G : (ι → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → B} {G' : _ →L[ℝ] B}
    (hG : ContDiff ℝ ∞ G) (hG' : HasFDerivAt G G' fun l => edgeJet c L (w z) (P l))
    (hs : ∀ b, ∃ a₀ a₁ : ι → EuclideanSpace ℝ (Fin 3), ∀ r : ι → ℝ,
      G' (fun l => (a₀ l, a₁ l + r l • (edgeJet c L (w z) (P l)).2)) = b)
    {T : Set (V × (ι → S))} (hPT : (z, P) ∈ T)
    (hT : ∀ x ∈ T, (∀ l, x.2 l ∈ (𝓡∂ 2).boundary S) ∧
      ∀ r : ι → ℝ, G (fun l => (edgeJet c L (w x.1) (x.2 l)).map id (r l • ·)) = 0) :
    ∃ e : Equations V (ι → S), e.pairs ∈ 𝓝[T] (z, P) ∧ e.a + 2 ≤ e.b := by
  let A : E →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearMap.fst ℝ _ _).comp L.toContinuousLinearMap
  let Λ : (∀ l, E × (directions (P l) →L[ℝ] E)) →L[ℝ]
      (ι → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
    .pi fun l => ((A.comp (.fst ℝ _ _)).prod (A.comp ((ContinuousLinearMap.apply ℝ E
      (edge (P l))).comp (.snd ℝ _ _)))).comp (.proj l)
  let T' : Submodule ℝ E :=
    LinearMap.ker (LinearMap.snd ℝ _ (EuclideanSpace ℝ (Fin 3)) ∘ₗ L.toLinearEquiv.toLinearMap)
  have hPb := (hT _ hPT).1
  have h1 : Λ (jets E c (w z) P P) = fun l => edgeJet c L (w z) (P l) :=
    funext fun l => Prod.ext rfl (congrArg A (jets_self_snd_apply _ _ _ _ _))
  refine (h.exists_equations_jets hz hc.mem_maximalAtlas hPc hPi hv (k := edge)
    (fun l => edge_ne_zero _) (T := fun _ => T') (fun l => ?_) (g := G ∘ Λ) (hG.comp (by fun_prop))
    (HasFDerivAt.comp _ (h1 ▸ hG') (ContinuousLinearMap.hasFDerivAt
      (E := ∀ l, E × (directions (P l) →L[ℝ] E))
      (F := ι → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) Λ)) (fun b => ?_) (Q := T)
      ?_).imp fun e he => ⟨he.1, ?_⟩
  · filter_upwards [(h.contMDiff hz).continuous.continuousAt.eventually
      (c.open_source.eventually_mem (hPc l))] with q hq hqb e he
    obtain ⟨m, hm⟩ := h.mapsTo z hz hqb
    obtain ⟨a, ha⟩ := hc.exists_eq m (hm ▸ hq) e he
    exact ⟨m, hm, a, hm ▸ ha⟩
  · obtain ⟨a₀, a₁, ha⟩ := hs b
    refine ⟨fun l => L.symm (a₀ l, 0), fun l => L.symm (a₁ l, 0), fun l => by simp [T'],
      fun j hj => ?_⟩
    choose hj0 β hβ using hj
    choose r hr using fun l => exists_eq_smul_edge (hPb l) (β l)
    refine (congrArg G' (funext fun l => ?_)).trans (ha fun l => -r l)
    refine Prod.ext ((congrArg A (hj0 l)).trans (by simp [A])) ?_
    refine (congrArg A (eq_sub_of_add_eq (hβ l))).trans ?_
    rw [hr, map_smul, map_sub, map_smul, sub_eq_add_neg, neg_smul, ← congrFun h1 l]
    simp [A, Λ]
  · have h2 : ∀ᶠ x in 𝓝 (z, P), ∀ l, x.2 l ∈ (chartAt (EuclideanHalfSpace 2) (P l)).source :=
      eventually_all.2 fun l => (by fun_prop : ContinuousAt (fun x : V × (ι → S) => x.2 l)
        (z, P)).eventually ((chartAt _ (P l)).open_source.mem_nhds (mem_chart_source _ (P l)))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h2] with x hx h2
    obtain ⟨h3, h4⟩ := hT x hx
    choose r hr using fun l => exists_eq_smul_edge (h3 l) ⟨_, fun _ =>
      tangentCoordChange_apply_zero_eq_zero (h2 l) (mem_chart_source _ (x.2 l)) (h3 l)
        (v := edge (P l)) rfl⟩
    refine ⟨fun l _ => h3 l, Eq.trans ?_ (h4 r)⟩
    refine congrArg G (funext fun l => Prod.ext rfl ?_)
    refine (congrArg (fun k => A (coordinatesDeriv (E := E) c (w x.1 (x.2 l))
      (curveDeriv (w x.1) (x.2 l) k))) (congrArg Subtype.val (hr l))).trans ?_
    simp [A, edge, edgeJet, edgeDeriv]
  · rw [he.2.1, he.2.2, Finset.sum_congr rfl fun l _ => finrank_directions_of_mem (hPb l)]
    simpa using hB

/-- Equations for the jet at an inner point. -/
private theorem exists_equations_inner (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    {P : Unit → S} (hP : P () ∈ (𝓡∂ 2).interior S) (hPc : w z (P ()) ∈ c.source)
    (hv : HasVelocities (E := E) i w z (range P)) {B : Type} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [FiniteDimensional ℝ B] (hB : 4 ≤ finrank ℝ B)
    {G : E × (EuclideanSpace ℝ (Fin 2) →L[ℝ] E) → B} {G' : _ →L[ℝ] B}
    (hG : ContDiff ℝ ∞ G) (hG' : HasFDerivAt G G' (innerJet c (w z) (P ())))
    {k : EuclideanSpace ℝ (Fin 2)} (hk : k ≠ 0)
    (hs : ∀ b, ∃ e₀ e₁, ∀ A v, A k + (innerJet c (w z) (P ())).2 v = e₁ → G' (e₀, A) = b)
    {T : Set (V × (Unit → S))} (hT : ∀ x ∈ T, w x.1 (x.2 ()) ∈ c.source →
      ∀ τ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2), Surjective τ →
        let j := innerJet c (w x.1) (x.2 ())
        G (j.1, j.2.comp τ) = 0) :
    ∃ e : Equations V (Unit → S), e.pairs ∈ 𝓝[T] (z, P) ∧ e.a + 2 ≤ e.b := by
  have h1 : ∀ᶠ q in 𝓝 (P ()), q ∉ (𝓡∂ 2).boundary S :=
    (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isOpen_compl.mem_nhds
      ((𝓡∂ 2).compl_boundary.ge hP)
  let π := (directions (P ())).orthogonalProjectionOnto
  have hπ (v : EuclideanSpace ℝ (Fin 2)) : (π v : EuclideanSpace ℝ (Fin 2)) = v :=
    congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨v, fun hb => absurd hb h1.self_of_nhds⟩ : directions (P ())))
  let Λ : (∀ l, E × (directions (P l) →L[ℝ] E)) →L[ℝ] E × (EuclideanSpace ℝ (Fin 2) →L[ℝ] E) :=
    ((ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.precomp E π).comp
      (.snd ℝ _ _))).comp (.proj ())
  have h2 : Λ (jets E c (w z) P P) = innerJet c (w z) (P ()) := Prod.ext rfl <|
    ContinuousLinearMap.ext fun v => (jets_self_snd_apply _ _ _ _ _).trans
      (congrArg (innerJet c (w z) (P ())).2 (hπ v))
  have h3 : ContDiff ℝ ∞ Λ := ContinuousLinearMap.contDiff (𝕜 := ℝ)
    (E := ∀ l, E × (directions (P l) →L[ℝ] E)) (F := E × (EuclideanSpace ℝ (Fin 2) →L[ℝ] E)) Λ
  have h4 : HasFDerivAt Λ Λ (jets E c (w z) P P) := ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ)
    (E := ∀ l, E × (directions (P l) →L[ℝ] E)) (F := E × (EuclideanSpace ℝ (Fin 2) →L[ℝ] E)) Λ
  refine (h.exists_equations_jets hz hc (fun _ => hPc) (injective_of_subsingleton P) hv
    (k := fun p => (directions p).orthogonalProjectionOnto k)
    (fun l => ?_) (T := fun _ => ⊤) (fun l => ?_) (g := G ∘ Λ) (hG.comp h3)
    (HasFDerivAt.comp _ (h2 ▸ hG') h4) (fun b => ?_) (Q := T)
      ?_).imp fun e he => ⟨he.1, ?_⟩
  · exact fun h => hk ((hπ k).symm.trans (congrArg Subtype.val h))
  · exact h1.mono fun q hq hqb => absurd hqb hq
  · obtain ⟨e₀, e₁, hb⟩ := hs b
    refine ⟨fun _ => e₀, fun _ => e₁, fun _ => ⟨trivial, trivial⟩, fun j hj => ?_⟩
    obtain ⟨hj0, β, hβ⟩ := hj ()
    have h5 : Λ j = (e₀, (j ()).2.comp π) := Prod.ext hj0 rfl
    exact (congrArg G' h5).trans (hb ((j ()).2.comp π) β
      ((congrArg _ (jets_self_snd_apply _ _ _ _ _).symm).trans hβ))
  · have h5 : ∀ᶠ x in 𝓝 (z, P), x.2 () ∈ (extChartAt (𝓡∂ 2) (P ())).source :=
      (by fun_prop : ContinuousAt (fun x : V × (Unit → S) => x.2 ()) (z, P)).eventually
        (extChartAt_source_mem_nhds (P ()))
    have h6 : ∀ᶠ x in 𝓝 (z, P), w x.1 (x.2 ()) ∈ c.source :=
      ((h.contMDiffOn.contMDiffAt (x := (z, P ())) (prod_mem_nhds (h.isOpen.mem_nhds hz)
        univ_mem)).continuousAt.comp (f := fun x : V × (Unit → S) => (x.1, x.2 ())) (x := (z, P))
          (by fun_prop)).eventually (c.open_source.eventually_mem hPc)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h5,
      mem_nhdsWithin_of_mem_nhds h6] with x hx h5 h6
    refine ⟨fun l hb => absurd hb h1.self_of_nhds, Eq.trans ?_ (hT x hx h6
      (tangentCoordChange (𝓡∂ 2) (P ()) (x.2 ()) (x.2 ())) fun v => ⟨_, (tangentCoordChange_comp
        ⟨⟨mem_extChartAt_source _, h5⟩, mem_extChartAt_source _⟩).trans
          (tangentCoordChange_self (mem_extChartAt_source _))⟩)⟩
    exact congrArg G (Prod.ext rfl (ContinuousLinearMap.ext fun v => congrArg (fun v =>
      (innerJet c (w x.1) (x.2 ())).2 (tangentCoordChange (𝓡∂ 2) _ _ _ v)) (hπ v)))
  · rw [he.2.1, he.2.2, Fintype.sum_unique]
    exact (Nat.add_le_add_right (finrank_directions_le _) 2).trans hB

/-- Critical points on the boundary. -/
private theorem exists_equations_critical_edge {P : Unit → S}
    (hv : HasVelocities (E := E) i w z (range P)) {T : Set (V × (Unit → S))} (hPT : (z, P) ∈ T)
    (hT : ∀ x ∈ T, x.2 () ∈ (𝓡∂ 2).boundary S ∧ curveDeriv (E := E) (w x.1) (x.2 ()) = 0) :
    ∃ e : Equations V (Unit → S), e.pairs ∈ 𝓝[T] (z, P) ∧ e.a + 2 ≤ e.b := by
  obtain ⟨m, hm⟩ := h.mapsTo z hz (hT _ hPT).1
  obtain ⟨c, L, hmc, hc⟩ := exists_isSliceChart h.finrank_eq h.isSmoothEmbedding m
  rw [hm] at hmc
  have h1 {x} (hx : x ∈ T) : (edgeJet c L (w x.1) (x.2 ())).2 = 0 := by
    simp [edgeJet, edgeDeriv, (hT x hx).2]
  let G : (Unit → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →L[ℝ]
    EuclideanSpace ℝ (Fin 3) := (ContinuousLinearMap.snd ℝ _ _).comp (.proj ())
  exact exists_equations_edge h hz hc (injective_of_subsingleton P) (fun _ => hmc) hv (by simp)
    G.contDiff G.hasFDerivAt (fun b => ⟨0, fun _ => b, fun r => by simp [G, h1 hPT]⟩) hPT
    fun x hx => ⟨fun _ => (hT x hx).1, fun r => by simp [G, h1 hx]⟩

/-- Critical points inside. -/
private theorem exists_equations_critical_inner {P : Unit → S} (hP : P () ∈ (𝓡∂ 2).interior S)
    (hv : HasVelocities (E := E) i w z (range P)) {T : Set (V × (Unit → S))} (hPT : (z, P) ∈ T)
    (hT : ∀ x ∈ T, curveDeriv (E := E) (w x.1) (x.2 ()) = 0) :
    ∃ e : Equations V (Unit → S), e.pairs ∈ 𝓝[T] (z, P) ∧ e.a + 2 ≤ e.b := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by rw [h.finrank_eq]; norm_num)
  have h0 : curveDeriv (E := E) (w z) (P ()) = 0 := hT _ hPT
  let k : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let G : E × (EuclideanSpace ℝ (Fin 2) →L[ℝ] E) →L[ℝ] E :=
    (ContinuousLinearMap.apply ℝ E k).comp (.snd ℝ _ _)
  exact exists_equations_inner h hz (IsManifold.chart_mem_maximalAtlas (w z (P ()))) hP
    (mem_chart_source E _) hv (h.finrank_eq ▸ by simp) G.contDiff G.hasFDerivAt (k := k)
    (by simp [k]) (fun b => ⟨0, b, fun A v hA => by simpa [G, innerJet, h0] using hA⟩)
    fun x hx _ τ _ => by simp [G, innerJet, hT x hx]

omit [T2Space S] in
/-- Where a map is immersed, so is its boundary, as a curve in the threefold. -/
private theorem edgeJet_snd_ne_zero [T2Space X] (hc : IsSliceChart (E := E) i c L) {p : S}
    (hp : p ∈ (𝓡∂ 2).boundary S) (hpc : w z p ∈ c.source) (h0 : curveDeriv (E := E) (w z) p ≠ 0) :
    (edgeJet c L (w z) p).2 ≠ 0 := fun h1 => by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by rw [h.finrank_eq]; norm_num)
  obtain ⟨m, hm⟩ := h.mapsTo z hz hp
  obtain ⟨a, ha⟩ := mfderiv_mem_range_threefoldDeriv h.isSmoothEmbedding
    ((h.contMDiff hz).mdifferentiable (by simp) p) (h.mapsTo z hz) hp hm
    (v := EuclideanSpace.single 1 1) (by simp)
  have h2 := hc.snd_threefoldDeriv m (hm ▸ hpc) a
  rw [hm, ha] at h2
  have h3 := (FloerAnalysis.mdifferentiable_of_mem_maximalAtlas
    hc.mem_maximalAtlas).mfderiv_injective hpc ((L.map_eq_zero_iff.1 (Prod.ext h1 h2)).trans
      (map_zero _).symm)
  have h4 := (h.injective_or z hz p).resolve_right h0 (h3.trans (map_zero _).symm)
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h4

/-- Double points on the boundary with one tangent. -/
private theorem exists_equations_tangent [T2Space X] {P : Fin 2 → S} (hPi : Injective P)
    (hv : HasVelocities (E := E) i w z (range P)) (h0 : curveDeriv (E := E) (w z) (P 1) ≠ 0)
    {T : Set (V × (Fin 2 → S))} (hPT : (z, P) ∈ T)
    (hT : ∀ x ∈ T, (∀ l, x.2 l ∈ (𝓡∂ 2).boundary S) ∧ w x.1 (x.2 0) = w x.1 (x.2 1) ∧
      ¬ LinearIndependent ℝ ![edgeDeriv E (w x.1) (x.2 0), edgeDeriv E (w x.1) (x.2 1)]) :
    ∃ e : Equations V (Fin 2 → S), e.pairs ∈ 𝓝[T] (z, P) ∧ e.a + 2 ≤ e.b := by
  obtain ⟨m, hm⟩ := h.mapsTo z hz ((hT _ hPT).1 1)
  obtain ⟨c, L, hmc, hc⟩ := exists_isSliceChart h.finrank_eq h.isSmoothEmbedding m
  rw [hm] at hmc
  let A (l : Fin 2) : (Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →L[ℝ]
    EuclideanSpace ℝ (Fin 3) := (ContinuousLinearMap.fst ℝ _ _).comp (.proj l)
  let D (l : Fin 2) : (Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →L[ℝ]
    EuclideanSpace ℝ (Fin 3) := (ContinuousLinearMap.snd ℝ _ _).comp (.proj l)
  have h1 {x} (hx : x ∈ T) (r : Fin 2 → ℝ) : ¬ LinearIndependent ℝ
      ![r 0 • (edgeJet c L (w x.1) (x.2 0)).2, r 1 • (edgeJet c L (w x.1) (x.2 1)).2] := by
    have h2 := not_linearIndependent_smul (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) _ ∘ₗ
      L.toLinearMap ∘ₗ (coordinatesDeriv (E := E) c (w x.1 (x.2 0))).toLinearMap) (hT x hx).2.2
      (r 0) (r 1)
    rw [edgeJet, edgeJet, ← (hT x hx).2.1]
    exact h2
  have h2 := edgeJet_snd_ne_zero h hz hc ((hT _ hPT).1 1) hmc h0
  obtain ⟨g, ψ, a, b, hg, hg0, hg', hψ, hψA, hψB, -, hb⟩ := exists_minor (D 0) (D 1)
    (w₀ := fun l => edgeJet c L (w z) (P l)) (.inr h2) (by simpa [D] using h1 hPT 1)
  refine exists_equations_edge h hz hc hPi (Fin.forall_fin_two.2 ⟨(hT _ hPT).2.1 ▸ hmc, hmc⟩) hv
    (by simp) (G := fun a => ((A 0 - A 1) a, g a)) ((A 0 - A 1).contDiff.prodMk hg)
    ((A 0 - A 1).hasFDerivAt.prodMk hg') (fun y => ?_) hPT fun x hx => ⟨(hT x hx).1, fun r => ?_⟩
  · obtain ⟨y', hy'⟩ := hψ (b⁻¹ * y.2)
    refine ⟨![y.1, 0], ![y', 0], fun r => ?_⟩
    have h3 : ψ (edgeJet c L (w z) (P 0)).2 = 0 := hψA
    have h4 : ψ (edgeJet c L (w z) (P 1)).2 = 0 := hψB
    simp [A, D, h3, h4, hy', hb h2]
  · refine Prod.ext ?_ (hg0 _ ?_)
    · simp [A, edgeJet, (hT x hx).2.1]
    · simpa [D] using h1 hx r

/-- Inner points where the curve is tangent to the threefold. -/
private theorem exists_equations_tangent_inner {P : Unit → S} (hP : P () ∈ (𝓡∂ 2).interior S)
    (hv : HasVelocities (E := E) i w z (range P)) {T : Set (V × (Unit → S))} (hPT : (z, P) ∈ T)
    (hT : ∀ x ∈ T, ∃ m, i m = w x.1 (x.2 ()) ∧
      ∀ v, curveDeriv (E := E) (w x.1) (x.2 ()) v ∈ range (threefoldDeriv (E := E) i m)) :
    ∃ e : Equations V (Unit → S), e.pairs ∈ 𝓝[T] (z, P) ∧ e.a + 2 ≤ e.b := by
  obtain ⟨m, hm, -⟩ := hT _ hPT
  obtain ⟨c, L, hmc, hc⟩ := exists_isSliceChart h.finrank_eq h.isSmoothEmbedding m
  rw [hm] at hmc
  have h1 {x} (hx : x ∈ T) (hxc : w x.1 (x.2 ()) ∈ c.source) :
      (L (innerJet c (w x.1) (x.2 ())).1).2 = 0 ∧
        ∀ v, (L ((innerJet c (w x.1) (x.2 ())).2 v)).2 = 0 := by
    obtain ⟨m, hm, h1⟩ := hT x hx
    rw [← hm] at hxc
    refine ⟨(congrArg (fun x => (L (c x)).2) hm).symm.trans (hc.snd_eq_zero m hxc), fun v => ?_⟩
    obtain ⟨a, ha⟩ := h1 v
    have h2 := hc.snd_threefoldDeriv m hxc a
    rw [ha, hm] at h2
    exact h2
  let k : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let A : E →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearMap.snd ℝ _ _).comp L.toContinuousLinearMap
  let G : E × (EuclideanSpace ℝ (Fin 2) →L[ℝ] E) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
    (A.comp (.fst ℝ _ _)).prod (A.comp ((ContinuousLinearMap.apply ℝ E k).comp (.snd ℝ _ _)))
  refine exists_equations_inner h hz hc.mem_maximalAtlas hP hmc hv (by simp) G.contDiff
    G.hasFDerivAt (k := k) (by simp [k]) (fun b => ⟨L.symm (0, b.1), L.symm (0, b.2),
      fun B v hB => Prod.ext (by simp [G, A]) ?_⟩) fun x hx hxc τ _ => ?_
  · have h2 := congrArg A hB
    have h3 : A ((innerJet c (w z) (P ())).2 v) = 0 := (h1 hPT hmc).2 v
    rw [map_add, h3, add_zero] at h2
    exact h2.trans (by simp [A])
  · simp [G, A, h1 hx hxc]

/-- Inner points on the threefold where the curve is not transverse to it. -/
private theorem exists_equations_not_transverse {P : Unit → S} (hP : P () ∈ (𝓡∂ 2).interior S)
    (hv : HasVelocities (E := E) i w z (range P)) {T : Set (V × (Unit → S))} (hPT : (z, P) ∈ T)
    (hT : ∀ x ∈ T, ∃ m, i m = w x.1 (x.2 ()) ∧
      ∃ b ≠ 0, curveDeriv (E := E) (w x.1) (x.2 ()) b ∈ range (threefoldDeriv (E := E) i m))
    (h0 : ∀ m, i m = w z (P ()) →
      ∃ v, curveDeriv (E := E) (w z) (P ()) v ∉ range (threefoldDeriv (E := E) i m)) :
    ∃ e : Equations V (Unit → S), e.pairs ∈ 𝓝[T] (z, P) ∧ e.a + 2 ≤ e.b := by
  obtain ⟨m, hm, -⟩ := hT _ hPT
  obtain ⟨c, L, hmc, hc⟩ := exists_isSliceChart h.finrank_eq h.isSmoothEmbedding m
  rw [hm] at hmc
  let A : E →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearMap.snd ℝ _ _).comp L.toContinuousLinearMap
  let D (l : Fin 2) : E × (EuclideanSpace ℝ (Fin 2) →L[ℝ] E) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    A.comp ((ContinuousLinearMap.apply ℝ E (EuclideanSpace.single l 1)).comp (.snd ℝ _ _))
  have hD (j : E × (EuclideanSpace ℝ (Fin 2) →L[ℝ] E)) (v : EuclideanSpace ℝ (Fin 2)) :
      A (j.2 v) = v 0 • D 0 j + v 1 • D 1 j := by
    conv_lhs => rw [eq_add_smul_single v]
    simp [D]
  have h1 {x} (hx : x ∈ T) (hxc : w x.1 (x.2 ()) ∈ c.source)
      (τ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (hτ : Surjective τ) :
      let j := innerJet c (w x.1) (x.2 ())
      A j.1 = 0 ∧ ¬ LinearIndependent ℝ ![D 0 (j.1, j.2.comp τ), D 1 (j.1, j.2.comp τ)] := by
    obtain ⟨m, hm, b, hb, a, ha⟩ := hT x hx
    obtain ⟨b, rfl⟩ := hτ b
    rw [← hm] at hxc
    refine ⟨(congrArg (fun x => A (c x)) hm).symm.trans (hc.snd_eq_zero m hxc), fun h2 => ?_⟩
    have h3 := hc.snd_threefoldDeriv m hxc a
    rw [ha, hm] at h3
    obtain ⟨h4, h5⟩ := LinearIndependent.pair_iff.1 h2 (b 0) (b 1) ((hD (_, _) b).symm.trans h3)
    exact hb (by rw [eq_add_smul_single b, h4, h5]; simp)
  have h2 : D 0 (innerJet c (w z) (P ())) ≠ 0 ∨ D 1 (innerJet c (w z) (P ())) ≠ 0 := by
    by_contra! h2
    obtain ⟨v, hv⟩ := h0 m hm
    obtain ⟨a, ha⟩ := hc.exists_eq m (hm ▸ hmc) ((innerJet c (w z) (P ())).2 v)
      ((hD (innerJet c (w z) (P ())) v).trans (by simp [h2]))
    refine hv ⟨a, ha.symm.trans ?_⟩
    rw [hm]
    exact (FloerAnalysis.mdifferentiable_of_mem_maximalAtlas
      hc.mem_maximalAtlas).mfderiv_injective hmc (mfderiv_chartField hc.mem_maximalAtlas hmc _)
  obtain ⟨g, ψ, a, b, hg, hg0, hg', hψ, hψA, hψB, hab, -⟩ := exists_minor (D 0) (D 1)
    (w₀ := innerJet c (w z) (P ())) h2 (h1 hPT hmc (.id ℝ _) surjective_id).2
  refine exists_equations_inner h hz hc.mem_maximalAtlas hP hmc hv (by simp)
    (G := fun j => (A j.1, g j)) ((A.comp (.fst ℝ _ _)).contDiff.prodMk hg)
    ((A.comp (.fst ℝ _ _)).hasFDerivAt.prodMk hg')
    (k := b • EuclideanSpace.single 0 1 - a • EuclideanSpace.single 1 1) ?_ (fun y => ?_)
    fun x hx hxc τ hτ => Prod.ext (h1 hx hxc τ hτ).1 (hg0 _ (h1 hx hxc τ hτ).2)
  · refine fun h3 => hab.elim (fun ha => ha ?_) fun hb => hb ?_
    · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h3
    · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h3
  · obtain ⟨y', hy'⟩ := hψ y.2
    refine ⟨L.symm (0, y.1), L.symm (0, y'), fun B v hB => Prod.ext (by simp [A]) ?_⟩
    calc
      _ = ψ (A (B (b • EuclideanSpace.single 0 1 - a • EuclideanSpace.single 1 1))) := by simp [D]
      _ = ψ (A (L.symm (0, y'))) - ψ (A ((innerJet c (w z) (P ())).2 v)) := by
        rw [eq_sub_of_add_eq hB, map_sub, map_sub]
      _ = y.2 := by
        rw [hD, map_add, map_smul, map_smul, hψA, hψB]
        simp [A, hy']

/-- Triple points on the boundary. -/
private theorem exists_equations_triple {P : Fin 3 → S} (hPi : Injective P)
    (hv : HasVelocities (E := E) i w z (range P)) {T : Set (V × (Fin 3 → S))} (hPT : (z, P) ∈ T)
    (hT : ∀ x ∈ T, ∀ l, x.2 l ∈ (𝓡∂ 2).boundary S ∧ w x.1 (x.2 l) = w x.1 (x.2 0)) :
    ∃ e : Equations V (Fin 3 → S), e.pairs ∈ 𝓝[T] (z, P) ∧ e.a + 2 ≤ e.b := by
  obtain ⟨m, hm⟩ := h.mapsTo z hz (hT _ hPT 0).1
  obtain ⟨c, L, hmc, hc⟩ := exists_isSliceChart h.finrank_eq h.isSmoothEmbedding m
  rw [hm] at hmc
  let A (l : Fin 3) : (Fin 3 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →L[ℝ]
    EuclideanSpace ℝ (Fin 3) := (ContinuousLinearMap.fst ℝ _ _).comp (.proj l)
  let G := (A 1 - A 0).prod (A 2 - A 0)
  exact exists_equations_edge h hz hc hPi (fun l => (hT _ hPT l).2 ▸ hmc) hv (by simp)
    G.contDiff G.hasFDerivAt (fun b => ⟨![0, b.1, b.2], 0, fun r => by simp [G, A]⟩) hPT
    fun x hx => ⟨fun l => (hT x hx l).1, fun r => by simp [G, A, edgeJet, (hT x hx _).2]⟩

end Equations

variable {C : Type} [FiniteDimensional ℝ V] [NormedAddCommGroup C] [NormedSpace ℝ C]
  [FiniteDimensional ℝ C] [MeasurableSpace C] [BorelSpace C] (μ : Measure C) [μ.IsAddHaarMeasure]
  {y : V → C} [T2Space X] [SigmaCompactSpace S]

/-- **General position.** If a family of curves has at most one parameter more than there are
equations `y z = c`, then for almost all `c` the solutions do not have the defect number `k`, if the
curves have no earlier ones. -/
theorem IsMapFamily.ae_defects_eq_empty (hy : LocallyLipschitzOn U y)
    (hd : finrank ℝ V ≤ finrank ℝ C + 1) {k : ℕ}
    (hk : ∀ z ∈ U, ∀ j < k, defects (E := E) i (w z) j = ∅)
    (hj : ∀ z ∈ U, ∀ Q ∈ defects (E := E) i (w z) k, HasVelocities (E := E) i w z Q) :
    ∀ᵐ c ∂μ, ∀ z ∈ U, y z = c → defects (E := E) i (w z) k = ∅ := by
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S
  have h1 {ι : Type} [Finite ι] {R : V → (ι → S) → Prop} (hR : ∀ z ∈ U, ∀ P, R z P →
      HasVelocities (E := E) i w z (range P) →
      ∃ e : Equations V (ι → S), e.pairs ∈ 𝓝[{x | R x.1 x.2}] (z, P) ∧ e.a + 2 ≤ e.b) :
      ∀ᵐ c ∂μ, ∀ z ∈ U, y z = c → ∀ P, R z P → ¬ HasVelocities (E := E) i w z (range P) := by
    refine (ae_forall_apply_ne μ hy (T := {x : V × (ι → S) | x.1 ∈ U ∧ R x.1 x.2 ∧
      HasVelocities (E := E) i w x.1 (range x.2)}) (fun x hx => hx.1) fun x hx =>
      ?_).mono fun c hc z hz hzc P hRP hP => hc (z, P) ⟨hz, hRP, hP⟩ hzc
    obtain ⟨e, he, he'⟩ := hR x.1 hx.1 x.2 hx.2.1 hx.2.2
    exact ⟨e, nhdsWithin_mono x (fun x hx => hx.2.1) he, by lia⟩
  have hib : Disjoint ((𝓡∂ 2).interior S) ((𝓡∂ 2).boundary S) :=
    (𝓡∂ 2).disjoint_interior_boundary
  match k with
  | 0 =>
    filter_upwards [h1 (R := fun z P => P () ∈ (𝓡∂ 2).boundary S ∧
      curveDeriv (E := E) (w z) (P ()) = 0) fun z hz P hP hv =>
        exists_equations_critical_edge h hz hv hP fun x hx => hx] with c hc z hz hzc
    refine eq_empty_of_forall_notMem fun Q hQ => ?_
    obtain ⟨p, hp, rfl, h0⟩ := id hQ
    exact hc z hz hzc (fun _ => p) ⟨hp, h0⟩ (by rw [range_const]; exact hj z hz _ hQ)
  | 1 =>
    filter_upwards [h1 (R := fun z P => P () ∈ (𝓡∂ 2).interior S ∧
      curveDeriv (E := E) (w z) (P ()) = 0) fun z hz P hP hv =>
        exists_equations_critical_inner h hz hP.1 hv hP fun x hx => hx.2] with c hc z hz hzc
    refine eq_empty_of_forall_notMem fun Q hQ => ?_
    obtain ⟨p, rfl, h0⟩ := id hQ
    have hp : p ∈ (𝓡∂ 2).interior S := (𝓡∂ 2).compl_boundary.le fun hp =>
      eq_empty_iff_forall_notMem.1 (hk z hz 0 one_pos) {p} ⟨p, hp, rfl, h0⟩
    exact hc z hz hzc (fun _ => p) ⟨hp, h0⟩ (by rw [range_const]; exact hj z hz _ hQ)
  | 2 =>
    filter_upwards [h1 (R := fun z P => Injective P ∧ (∀ l : Fin 2, P l ∈ (𝓡∂ 2).boundary S) ∧
      w z (P 0) = w z (P 1) ∧ ¬ LinearIndependent ℝ ![edgeDeriv E (w z) (P 0),
        edgeDeriv E (w z) (P 1)]) fun z hz P hP hv => exists_equations_tangent h hz hP.1 hv
          (fun h0 => eq_empty_iff_forall_notMem.1 (hk z hz 0 two_pos) {P 1}
            ⟨P 1, hP.2.1 1, rfl, h0⟩) hP fun x hx => hx.2] with c hc z hz hzc
    refine eq_empty_of_forall_notMem fun Q hQ => ?_
    obtain ⟨p, hp, q, hq, rfl, hpq, h0⟩ := id hQ
    exact hc z hz hzc ![p, q] ⟨injective_pair_iff_ne.2 hpq, Fin.forall_fin_two.2 ⟨hp, hq⟩, h0⟩
      (by rw [Matrix.range_cons_cons_empty]; exact hj z hz _ hQ)
  | 3 =>
    filter_upwards [h1 (R := fun z P => Injective P ∧ P 0 ∈ (𝓡∂ 2).interior S ∧
      P 1 ∈ (𝓡∂ 2).boundary S ∧ w z (P 0) = w z (P 1)) fun z hz P hP hv =>
        exists_equations_pair h hz hP.1 hP.2.1 hP.2.2.2 hv
          fun x hx => ⟨fun _ => hx.2.2.1, hx.2.2.2⟩] with c hc z hz hzc
    refine eq_empty_of_forall_notMem fun Q hQ => ?_
    obtain ⟨p, hp, q, hq, rfl, h0⟩ := id hQ
    exact hc z hz hzc ![p, q] ⟨injective_pair_iff_ne.2 (hib.ne_of_mem hp hq), hp, hq, h0⟩
      (by rw [Matrix.range_cons_cons_empty]; exact hj z hz _ hQ)
  | 4 =>
    filter_upwards [h1 (R := fun z P => Injective P ∧ (∀ l : Fin 2, P l ∈ (𝓡∂ 2).interior S) ∧
        w z (P 0) = w z (P 1)) fun z hz P hP hv => exists_equations_pair h hz hP.1 (hP.2.1 0)
          hP.2.2 hv fun x hx => ⟨fun hb => absurd hb (hib.notMem_of_mem_left (hP.2.1 1)), hx.2.2⟩,
      h1 (R := fun z P => P () ∈ (𝓡∂ 2).interior S ∧ ∃ m, i m = w z (P ()) ∧
        ∀ v, curveDeriv (E := E) (w z) (P ()) v ∈ range (threefoldDeriv (E := E) i m))
          fun z hz P hP hv => exists_equations_tangent_inner h hz hP.1 hv hP fun x hx => hx.2,
      h1 (R := fun z P => (P () ∈ (𝓡∂ 2).interior S ∧ ∀ m, i m = w z (P ()) →
        ∃ v, curveDeriv (E := E) (w z) (P ()) v ∉ range (threefoldDeriv (E := E) i m)) ∧
        ∃ m, i m = w z (P ()) ∧ ∃ b ≠ 0, curveDeriv (E := E) (w z) (P ()) b ∈
          range (threefoldDeriv (E := E) i m)) fun z hz P hP hv =>
            exists_equations_not_transverse h hz hP.1.1 hv hP (fun x hx => hx.2) hP.1.2]
      with c hc hc' hc'' z hz hzc
    refine eq_empty_of_forall_notMem fun Q hQ => ?_
    obtain ⟨p, hp, q, hq, rfl, h0, h2⟩ := id hQ
    by_cases hpq : p = q
    · subst hpq
      have hv : HasVelocities (E := E) i w z (range fun _ : Unit => p) := by
        rw [range_const, ← pair_eq_singleton]
        exact hj z hz _ hQ
      refine hc'' z hz hzc (fun _ => p) ⟨⟨hp, fun m hm => ?_⟩, h2 rfl⟩ hv
      by_contra! h3
      exact hc' z hz hzc (fun _ => p) ⟨hp, m, hm, h3⟩ hv
    · exact hc z hz hzc ![p, q] ⟨injective_pair_iff_ne.2 hpq, Fin.forall_fin_two.2 ⟨hp, hq⟩, h0⟩
        (by rw [Matrix.range_cons_cons_empty]; exact hj z hz _ hQ)
  | 5 =>
    filter_upwards [h1 (R := fun z P => Injective P ∧ ∀ l : Fin 3, P l ∈ (𝓡∂ 2).boundary S ∧
      w z (P l) = w z (P 0)) fun z hz P hP hv => exists_equations_triple h hz hP.1 hv hP
        fun x hx => hx.2] with c hc z hz hzc
    refine eq_empty_of_forall_notMem fun Q hQ => ?_
    obtain ⟨P, hP, hPb, rfl, h0⟩ := id hQ
    exact hc z hz hzc P ⟨hP, fun l => ⟨hPb (mem_range_self l), h0 l⟩⟩ (hj z hz _ hQ)
  | k + 6 => exact .of_forall fun _ _ _ _ => rfl

/-- **Curves without defects are dense**: near each curve without the first `k` defects there are
curves that do not have the defect number `k`, either. -/
theorem IsMapFamily.frequently_defects_eq_empty {k : ℕ}
    (hk : ∀ z ∈ U, ∀ j < k, defects (E := E) i (w z) j = ∅)
    (hj : ∀ z ∈ U, ∀ Q ∈ defects (E := E) i (w z) k, HasVelocities (E := E) i w z Q) {z₀ : V}
    (hz : z₀ ∈ U) : ∃ᶠ z in 𝓝 z₀, defects (E := E) i (w z) k = ∅ := by
  borelize V
  exact ((mem_closure_iff_frequently.1 (Measure.dense_of_ae (h.ae_defects_eq_empty Measure.addHaar
    LipschitzWith.id.locallyLipschitz.locallyLipschitzOn (Nat.le_succ _) hk hj) z₀)).and_eventually
      (h.isOpen.mem_nhds hz)).mono fun z hz => hz.1 z hz.2 rfl

end BareCurves
