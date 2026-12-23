/-
Equivalences of states in other coordinates on the residual fields.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.Transitivity
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedSeries
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.Cohomological
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Lagrangian.Symmetric

/-!
# Equivalences in other coordinates

A linear change of the coordinates on the residual fields commutes with conjugations of the boundary
operator and with the operator of the master equation.  So the conjugation by which the sums over
graphs of two gauge fixings are equivalent serves in all coordinates.

## Main definitions

* `StatementNotions.BVBFV.sumOverGraphs`: the sum over graphs of a gauge fixing in given coordinates.

## Main results

* `StatementNotions.BVBFV.extendToResidual_comap`
* `StatementNotions.BVBFV.masterOperator_comap`
* `StatementNotions.BVBFV.AreEquivalentThrough.of_bases`
-/

open scoped Manifold ContDiff Topology Matrix
open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

section Choices

variable {A B : GradedSpace.{0}} {s : ℤ} (L : GradedMap A B s)

/-- If a linear map keeps the entries outside `p` single, the choices of images of the entries in
`p` are those of the list without the others. -/
theorem map_filter_choices {p : A.Point → Bool} {q : B.Point → Bool}
    (h : ∀ x, (p x = true ∧ ∀ y ∈ L.apply x, q y = true) ∨
      p x = false ∧ ∃ y, L.apply x = [y] ∧ q y = false) (l : List A.Point) :
    (L.choices l).map (List.filter q) = L.choices (l.filter p) := by
  induction l with
  | nil => simp [GradedMap.choices]
  | cons x l ih =>
    rcases h x with ⟨hx, hy⟩ | ⟨hx, y, hy, hq⟩
    · rw [List.filter_cons_of_pos hx]
      simp only [GradedMap.choices, List.map_flatMap, List.map_map, ← ih]
      exact List.flatMap_congr fun y hy' => List.map_congr_left fun r _ => by
        simp [hy y hy']
    · rw [List.filter_cons_of_neg (by simp [hx]), ← ih]
      simp [GradedMap.choices, hy, hq]

/-- What the images of an entry share with it, the choices share with the list. -/
theorem map_of_mem_choices {α : Type*} {f : A.Point → α} {g : B.Point → α}
    (h : ∀ x, ∀ y ∈ L.apply x, g y = f x) {l : List A.Point} {k : List B.Point}
    (hk : k ∈ L.choices l) : k.map g = l.map f := by
  induction l generalizing k with
  | nil =>
    obtain rfl : k = [] := by simpa [GradedMap.choices] using hk
    rfl
  | cons x l ih =>
    obtain ⟨y, hy, hk⟩ := List.mem_flatMap.1 hk
    obtain ⟨k, hk', rfl⟩ := List.mem_map.1 hk
    rw [List.map_cons, List.map_cons, h x y hy, ih hk']

end Choices

section Conjugation

variable {n : ℕ} {ι M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  [T2Space N] [CompactSpace N] {G : GaugeData n M N} {V : Interaction n M ι}
  {oN : Manifold.Orientation (𝓡 n) N}
  {η : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
  {u : (List ((G.boundaryData η).variables ι).Point → StateRing) →
    List ((G.boundaryData η).variables ι).Point → StateRing}

/-- A conjugation respects sums over lists. -/
theorem conjugation_list_sum (hu : IsBoundaryConjugation G η V oN u) {κ : Type*} (ks : List κ)
    {f : κ → List ((G.boundaryData η).variables ι).Point → StateRing}
    (hf : ∀ k, IsSymmetricFunctional (f k)) :
    IsSymmetricFunctional (fun b => (ks.map fun k => f k b).sum) ∧
      u (fun b => (ks.map fun k => f k b).sum) = fun m => (ks.map fun k => u (f k) m).sum := by
  induction ks with
  | nil =>
    have h0 : IsSymmetricFunctional (G := G.boundaryData η) (ι := ι) 0 :=
      ⟨Submodule.zero_mem _, fun _ _ _ _ _ _ _ _ _ => by simp⟩
    have h := (hu 0 h0.1 h0.2).2.2.2.1 0
    rw [zero_smul, zero_smul] at h
    exact ⟨h0, h⟩
  | cons k ks ih =>
    refine ⟨(hf k).add ih.1, ((hu _ (hf k).1 (hf k).2).2.2.1 _ ih.1.1 ih.1.2).trans ?_⟩
    rw [ih.2]
    rfl

end Conjugation

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] {V : Interaction n P.M ι}
  {oN : Manifold.Orientation (𝓡 n) P.N} {W W' : ResidualSpace P} {η η' : P.PairForm n}
  {u : (List ((W.gaugeData.boundaryData W.gaugeData.eta).variables ι).Point → StateRing) →
    List ((W.gaugeData.boundaryData W.gaugeData.eta).variables ι).Point → StateRing}

/-- **A conjugation commutes with substitutions** of the residual coordinates. -/
theorem extendToResidual_comap (hu : IsBoundaryConjugation { W.gaugeData with eta := η } η' V oN u)
    (M : Bool × ι × W'.Res → Bool × ι × W.Res → ℝ)
    {F : List (W.gaugeData.variables ι).Point → StateRing} (hF : IsSymmetricFunctional F) :
    extendToResidual W'.gaugeData W'.gaugeData.eta u (comap (substitutionMap M) F) =
      comap (substitutionMap M) (extendToResidual W.gaugeData W.gaugeData.eta u F) := by
  funext l
  set S := substitutionMap M
  set p := boundaryPart? W.gaugeData (ι := ι) W.gaugeData.eta
  let p' : (W'.gaugeData.variables ι).Point →
    Option ((W.gaugeData.boundaryData W.gaugeData.eta).variables ι).Point :=
      boundaryPart? W'.gaugeData W'.gaugeData.eta
  have hp : ∀ x, ∀ y ∈ S.apply x, p y = p' x := by
    rintro ⟨x | a, v⟩ y hy
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hc
      rfl
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
      obtain rfl := List.mem_singleton.1 hc
      rfl
  have hfilter := map_filter_choices S (p := fun x => (p' x).isNone) (q := fun y => (p y).isNone)
    (fun x => by
      rcases x with ⟨x | a, v⟩
      · exact Or.inl ⟨rfl, fun y hy => by rw [hp _ y hy]; rfl⟩
      · exact Or.inr ⟨rfl, _, rfl, rfl⟩) l
  let f : List (W.gaugeData.variables ι).Point → StateRing := fun r =>
    u (fun b => F (b.map (boundaryInclusion W.gaugeData W.gaugeData.eta) ++ r)) (l.filterMap p')
  have hE : ∀ k ∈ S.choices l, extendToResidual W.gaugeData W.gaugeData.eta u F k =
      (boundarySortingSign (G := W'.gaugeData) W'.gaugeData.eta l : StateRing) *
        f (k.filter fun y => (p y).isNone) := fun k hk => by
    have h₁ : k.filterMap p = l.filterMap p' := by
      have h := congrArg List.reduceOption (map_of_mem_choices S hp hk)
      simpa [List.reduceOption, List.filterMap_map, Function.comp_def] using h
    have h₂ : boundarySortingSign (G := W.gaugeData) W.gaugeData.eta k =
        boundarySortingSign (G := W'.gaugeData) W'.gaugeData.eta l := by
      refine congrArg (fun m => ((sortingSign m : ℤˣ) : ℤ)) (map_of_mem_choices S
        (fun x y hy => ?_) hk)
      rw [S.degree_of_mem_apply hy, add_zero,
        show boundaryPart? W.gaugeData W.gaugeData.eta y = p' x from hp x y hy]
      rfl
    exact congrArg₂ (fun (s : ℤ) m =>
      (s : StateRing) * u (F ∘ withResidualTail W.gaugeData.eta k) m) h₂ h₁
  have hi : ∀ x : ((W.gaugeData.boundaryData W.gaugeData.eta).variables ι).Point,
      S.apply (boundaryInclusion W'.gaugeData W'.gaugeData.eta x) =
        [boundaryInclusion W.gaugeData W.gaugeData.eta x] := by
    rintro ⟨x | a, v⟩
    · exact x.2.2.elim
    · rfl
  have hsum := (conjugation_list_sum hu (S.choices (l.filter fun x => (p' x).isNone))
    (f := fun r b => F (b.map (boundaryInclusion W.gaugeData W.gaugeData.eta) ++ r))
    fun r => ⟨mem_formalFunctionals_inclusion_append W.gaugeData hF.1 r,
      isWordSymmetric_inclusion_append W.gaugeData hF.2 r⟩).2
  have hL : extendToResidual W'.gaugeData W'.gaugeData.eta u (comap S F) l =
      (boundarySortingSign (G := W'.gaugeData) W'.gaugeData.eta l : StateRing) *
        ((S.choices (l.filter fun x => (p' x).isNone)).map f).sum :=
    congrArg (_ * ·) (congrFun ((congrArg u (funext fun b =>
      comap_map_append S _ _ hi F b _)).trans hsum) _)
  rw [hL, ← hfilter, List.map_map, ← List.sum_map_mul_left]
  exact (congrArg List.sum (List.map_congr_left hE)).symm

section Bases

variable {gf gf' : GaugeFixing P} {c : ResidualBases gf} {c' : ResidualBases gf'}
  {N : Bool → (ResidualSpace.ofBases c').Res → (ResidualSpace.ofBases c).Res → ℝ}
  (hN : IsResidualReduction (ResidualSpace.ofBases c) (ResidualSpace.ofBases c') N)

include hN

/-- A change of bases of the classes keeps the pairing. -/
theorem transpose_mul_pairingMatrix_mul_ofBases :
    (reductionMatrix (ResidualSpace.ofBases c) (ResidualSpace.ofBases c') ι N)ᵀ *
      pairingMatrix (ι := ι) n (ResidualSpace.ofBases c').deg *
        reductionMatrix (ResidualSpace.ofBases c) (ResidualSpace.ofBases c') ι N =
      pairingMatrix (ι := ι) n (ResidualSpace.ofBases c).deg := by
  classical
  have h : (Matrix.of (N false))ᵀ * Matrix.of (N true) = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (resEquiv c c')).1 (Matrix.ext fun t t' =>
      (hN.2.1 t t').trans (if_congr Iff.rfl rfl rfl))
  have h' : ∀ r s, ∑ t, N false t r * N true t s = if r = s then 1 else 0 := fun r s =>
    (congrFun (congrFun h r) s).trans (Matrix.one_apply ..)
  ext ⟨k, i, r⟩ ⟨k', i', s⟩
  rw [transpose_mul_pairingMatrix_mul_apply _ _ hN, pairingMatrix, Matrix.of_apply]
  have hk : k' = !k → ∑ t, N k t r * N k' t s = if r = s then 1 else 0 := by
    rintro rfl
    cases k
    · exact h' r s
    · exact (Finset.sum_congr rfl fun t _ => mul_comm _ _).trans ((h' s r).trans
        (if_congr eq_comm rfl rfl))
  by_cases h₁ : k' = !k ∧ i = i'
  · rw [if_pos h₁, hk h₁.1, mul_ite, mul_one, mul_zero]
    exact if_congr (by simp [h₁.1, h₁.2, eq_comm]) rfl rfl
  · rw [if_neg h₁, if_neg fun e => h₁ (by simp_all)]

/-- **A change of bases of the classes carries the operator of the master equation** of the one
coordinates to that of the other. -/
theorem masterOperator_comap (hn : n ≠ 0)
    {X : List ((ResidualSpace.ofBases c).gaugeData.variables ι).Point → StateRing}
    (hX : X ∈ formalFunctionals ((ResidualSpace.ofBases c).gaugeData.variables ι) StateRing) :
    masterOperator V { (ResidualSpace.ofBases c').gaugeData with eta := gf.propagator }
        P.boundaryOrientation (comap (substitutionMap (componentMatrix ι N)) X) =
      comap (substitutionMap (componentMatrix ι N))
        (masterOperator V (ResidualSpace.ofBases c).gaugeData P.boundaryOrientation X) := by
  classical
  have h := masterOperator_mul_exp_comap (V := V) hn hN hX
  rw [show ((ResidualSpace.ofBases c').residualAction :
      List ((ResidualSpace.ofBases c').gaugeData.variables ι).Point → StateRing) = 0 from
    funext fun l => residualAction_ofBases_eq_zero c' l, exp_zero', one_mul', one_mul'] at h
  refine h.trans (congrArg _ ?_)
  have hD : derivation (residualDifferential (ResidualSpace.ofBases c) ι) X = 0 :=
    MasterEquationFree.derivation_eq_zero_of_apply _
      (apply_residualDifferential_eq_zero (ResidualSpace.ofBases c) fun _ _ => rfl) hX
  unfold reducedMaster
  rw [transpose_mul_pairingMatrix_mul_ofBases hN, hD, smul_zero, add_zero,
    ← residualLaplacian_eq_secondOrder hX]
  rfl

end Bases

section Coordinates

variable {gf gf' : GaugeFixing P}

/-- The sum over graphs for `g` in the coordinates of `c`. -/
def sumOverGraphs (V : Interaction n P.M ι) (c : ResidualBases gf) (g : GaugeFixing P) :
    List (c.gaugeData.variables ι).Point → StateRing :=
  feynmanState V (transportedBases c g).gaugeData P.orientation P.boundaryOrientation

omit [Fintype ι] in
/-- The sum over graphs is symmetric in the letters of composite fields. -/
theorem isSymmetricFunctional_feynmanState (c : ResidualBases gf) :
    IsSymmetricFunctional (feynmanState V c.gaugeData P.orientation P.boundaryOrientation) :=
  ⟨feynmanState_mem_formalFunctionals (ResidualSpace.ofBases c).deg_le
    (feynmanStateConverges (ResidualSpace.ofBases c) V),
    isWordSymmetric_feynmanState V c.gaugeData (ResidualSpace.ofBases c).deg_le P.orientation
    P.boundaryOrientation⟩

omit [Fintype ι] in
/-- So it is in other coordinates. -/
theorem isSymmetricFunctional_sumOverGraphs (c : ResidualBases gf) (g : GaugeFixing P) :
    IsSymmetricFunctional (G := c.gaugeData) (sumOverGraphs V c g) :=
  have h := isSymmetricFunctional_feynmanState (V := V) (transportedBases c g)
  ⟨h.1, fun pre post inA v v' x y q α => h.2 pre post inA v v' x y q α⟩

/-- **Equivalence of the states of two gauge fixings does not see the coordinates** on the residual
fields. -/
theorem AreEquivalentThrough.of_bases (hn : n ≠ 0) {d : ResidualBases gf} (c : ResidualBases gf)
    {u : (List ((d.gaugeData.boundaryData gf'.propagator).variables ι).Point → StateRing) →
      List ((d.gaugeData.boundaryData gf'.propagator).variables ι).Point → StateRing}
    (h : AreEquivalentThrough d gf' V u (sumOverGraphs V d gf) (sumOverGraphs V d gf')) :
    AreEquivalentThrough c gf' V u (sumOverGraphs V c gf) (sumOverGraphs V c gf') := by
  classical
  obtain ⟨hu, ξ, hξ, hd, he⟩ := h
  obtain ⟨N, hN⟩ := exists_isResidualReduction_ofBases
    (ResidualSpace.ofBases (transportedBases d gf')) c
  let S : GradedMap (c.gaugeData.variables ι) (d.gaugeData.variables ι) 0 :=
    substitutionMap (W := ResidualSpace.ofBases (transportedBases d gf'))
      (W' := ResidualSpace.ofBases c) (componentMatrix ι N)
  have hS : ∀ {F : List (d.gaugeData.variables ι).Point → StateRing},
      F ∈ formalFunctionals (d.gaugeData.variables ι) StateRing →
        comap S F = comap (c.transition ι (transportedBases d gf')) F := fun hF =>
    funext fun l => (comap_componentSubstitution hN hF l).symm.trans
      (GluedState.comap_eq_of_perm (GluedState.perm_componentSubstitution_transition hN) _ l)
  have hw : IsWordSymmetric (ResidualSpace.ofBases c).gaugeData (comap S ξ) :=
    isWordSymmetric_comap_substitutionMap _ hξ.2
  refine ⟨hu, comap S ξ, ⟨comap_mem _ hξ.1, hw⟩, hasDegree_comap _ hd, ?_⟩
  have hF := isSymmetricFunctional_sumOverGraphs (V := V) d gf
  have h₁ : comap S (sumOverGraphs V d gf) = sumOverGraphs V c gf := by
    have hext : ∀ {A B : GradedSpace.{0}} (L₁ L₂ : GradedMap A B 0),
        L₁.components = L₂.components → L₁ = L₂ := by
      rintro A B ⟨⟩ ⟨⟩ rfl
      rfl
    exact (hS hF.1).trans ((congrArg (fun L => comap L (sumOverGraphs V d gf))
      (hext (A := c.gaugeData.variables ι) (B := d.gaugeData.variables ι) _ (c.transition ι d)
        (funext fun i => by rcases i with ⟨_ | _, j, p, k⟩ | a <;> rfl))).trans
          (comap_transition_feynmanState_transported c d V))
  have h₂ : comap S (sumOverGraphs V d gf') = sumOverGraphs V c gf' :=
    (hS (isSymmetricFunctional_sumOverGraphs (V := V) d gf').1).trans
      (comap_transition_feynmanState_transported c (transportedBases d gf') V)
  have h₆ : extendToResidual c.gaugeData gf'.propagator u (comap S (sumOverGraphs V d gf)) =
      comap S (extendToResidual d.gaugeData gf'.propagator u (sumOverGraphs V d gf)) := by
    have h₄ := extendToResidual_comap (W := ResidualSpace.ofBases (transportedBases d gf'))
      (W' := ResidualSpace.ofBases c) hu (componentMatrix ι N) hF
    exact (extendToResidual_with_eta _ _).trans (h₄.trans (congrArg (comap S)
      ((extendToResidual_transportedBases (c := d) (gf₁ := gf') (gf' := gf') u _).trans
        (extendToResidual_with_eta _ _))))
  have h₇ : masterOperator V { c.gaugeData with eta := gf'.propagator } P.boundaryOrientation
      (comap S ξ) = comap S (masterOperator V { d.gaugeData with eta := gf'.propagator }
        P.boundaryOrientation ξ) := by
    exact (masterOperator_comap (V := V) hN hn hξ.1).trans (congrArg (comap S)
      (masterOperator_withForms_eq (V := V) (G := d.gaugeData) gf'.propagator
        (transportedBases d gf').gaugeData.chi (transportedBases d gf').gaugeData.chiDual
        P.boundaryOrientation ξ))
  rw [h₇, ← h₁, h₆, sub_eq_iff_eq_add, ← comap_add, ← sub_eq_iff_eq_add.1 he, h₂]

end Coordinates

end StatementNotions.BVBFV
