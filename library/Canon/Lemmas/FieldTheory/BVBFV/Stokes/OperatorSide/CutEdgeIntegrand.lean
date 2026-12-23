/-
The integrand of a graph with one edge cut.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.CutEdge
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.CutEdgeProduct
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.BoundaryField

/-!
# A propagator cut into residual fields: the integrand

The integrand of a graph on `z⁺ :: z :: l` with the two coordinates at the ends of a cut edge,
with the coefficient of the Laplacian, is minus the product of the graph on `l` with the propagator
replaced by the product of the two representatives, with the signs of the differential.  Summed
over the basis this is minus the term of the differential at that edge.

## Main definitions

* `BVBFV.cutTerm`: the product with the propagator replaced by one summand of its derivative.

## Main results

* `BVBFV.graphIntegrand_cutGraph`: one summand.
* `BVBFV.sum_cutTerm`: the sum over the basis.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {l : List (G.variables ι).Point} {k : ℕ} {τ : Fin k → V.Monomial}

/-- The representative of a basis element at an insertion. -/
def cutFormA (x : Fin k → M) (y : Fin (boundaryCount G l) → N) (g : HalfEdge V G τ l) (r : G.Res) :
    HomForm (ConfigurationVector n k (boundaryCount G l)) :=
  HomForm.comp (⟨G.deg r, show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (G.deg r)]→L[ℝ] ℝ from
    G.chi r (g.point x y)⟩ : HomForm (EuclideanSpace ℝ (Fin (n + 1)))) (g.pointDeriv y)

/-- The dual representative of a basis element at an insertion. -/
def cutFormB (x : Fin k → M) (y : Fin (boundaryCount G l) → N) (g : HalfEdge V G τ l) (r : G.Res) :
    HomForm (ConfigurationVector n k (boundaryCount G l)) :=
  HomForm.comp (⟨n + 1 - G.deg r,
    show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1 - G.deg r)]→L[ℝ] ℝ from
      G.chiDual r (g.point x y)⟩ : HomForm (EuclideanSpace ℝ (Fin (n + 1)))) (g.pointDeriv y)

/-- The product with the propagator at the slot in the place `i`, from `g` to `g'`, replaced by
the summand of `r` in its derivative, with the signs of the differential. -/
def cutTerm (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (i : Fin (graphSlots V G τ l P).length) (g g' : HalfEdge V G τ l) (r : G.Res) (x : Fin k → M)
    (y : Fin (boundaryCount G l) → N)
    (w : Fin (k * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n k (boundaryCount G l)) : ℂ :=
  (((graphSign P * ((configurationDimension n k (boundaryCount G l) : ℤ) +
      (G.variables ι).listDegree l +
      (((graphSlots V G τ l P).take i).map fun s => (slotDegree P s : ℤ)).sum +
        ((n : ℤ) + ((n : ℤ) + 1) * (G.deg r : ℤ))).negOnePow : ℤˣ) : ℤ) : ℂ) *
    (wedgeValue (((graphSlots V G τ l P).map (slotHom P x y)).set i
      ⟨n + 1, wedgeForm (n + 1) [cutFormA x y g r, cutFormB x y g' r]⟩) w : ℂ)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The integrand as a signed product. -/
theorem graphIntegrand_eq_ofReal (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (x : Fin k → M) (y : Fin (boundaryCount G l) → N)
    (w : Fin (k * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n k (boundaryCount G l)) :
    graphIntegrand V G τ l P x y w =
      ((signValue (sortingSign (actionOrder V G τ l (HalfEdge.rank P))) *
        signedProduct (graphFactors V G τ l P x y) (k * (n + 1) + boundaryCount G l * n) w : ℝ) :
          ℂ) := by
  simp [graphIntegrand, signedProduct, signValue, mul_assoc]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The field of the coordinate `z`. -/
theorem residualForm_cutList_one (j : ι) (r : G.Res) (x : M) :
    residualForm (G := G) (l := cutList l j r) (Fin.succ 0) x =
      ⟨G.deg r, show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (G.deg r)]→L[ℝ] ℝ from G.chi r x⟩ := by
  show (⟨G.deg r, (1 : ℝ) • (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (G.deg r)]→L[ℝ] ℝ from
    G.chi r x)⟩ : HomForm (EuclideanSpace ℝ (Fin (n + 1)))) = _
  rw [one_smul]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The field of the coordinate `z⁺`. -/
theorem residualForm_cutList_zero (j : ι) (r : G.Res) (x : M) :
    residualForm (G := G) (l := cutList l j r) ⟨0, Nat.succ_pos _⟩ x =
      ⟨n + 1 - G.deg r, show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1 - G.deg r)]→L[ℝ] ℝ from
        G.chiDual r x⟩ := by
  show (⟨n + 1 - G.deg r, (1 : ℝ) •
    (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1 - G.deg r)]→L[ℝ] ℝ from
      G.chiDual r x)⟩ : HomForm (EuclideanSpace ℝ (Fin (n + 1)))) = _
  rw [one_smul]

variable {j : ι} {r : G.Res} {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
  {g g' : HalfEdge V G τ l} (hP : IsGraph V G τ l P) (hg : P g = Sum.inl g')
  (hgA : g.field = Sum.inl j)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
include hP hg hgA in
/-- **An edge cut**: the integrand on `z⁺ :: z :: l` times the coefficient of the Laplacian is minus
one summand of the differential. -/
theorem graphIntegrand_cutGraph (hdeg : ∀ r, G.deg r ≤ n + 1)
    (i : Fin (graphSlots V G τ l P).length) (hi : (graphSlots V G τ l P).get i = Sum.inr g)
    (x : Fin k → M) (y : Fin (boundaryCount G (cutList l j r)) → N)
    (w : Fin (k * (n + 1) + boundaryCount G (cutList l j r) * n) →
      ConfigurationVector n k (boundaryCount G (cutList l j r))) :
    (((1 + (n : ℤ) * (1 - (G.deg r : ℤ))).negOnePow : ℤ) : ℂ) *
        graphIntegrand V G τ (cutList l j r) (cutGraph P g g' j r) x y w =
      -cutTerm P i g g' r x
        (y ∘ Fin.cast (boundaryCount_relabel boundaryPositions_cutList).symm)
        (configurationCast n k (boundaryCount_relabel boundaryPositions_cutList) ∘ w ∘
          Fin.cast (by rw [boundaryCount_relabel boundaryPositions_cutList])) := by
  obtain ⟨hg', hfg', hne⟩ := cut_partner hP hg hgA
  set hc := boundaryCount_relabel (boundaryPositions_cutList (G := G) (l := l) (j := j) (r := r))
  set P' := cutGraph P g g' j r
  have hP' : IsGraph V G τ (cutList l j r) P' := isGraph_cutGraph (isCuttable_of_isGraph hP hg hgA)
  set pre := (graphSlots V G τ l P).take i.1 with hpre
  set post := (graphSlots V G τ l P).drop (i.1 + 1) with hpost
  have hsplit : graphSlots V G τ l P = pre ++ Sum.inr g :: post := by
    rw [← hi, hpre, hpost, List.get_eq_getElem, ← List.drop_eq_getElem_cons i.2,
      List.take_append_drop]
  have hs' : ∀ s ∈ pre ++ post, ∀ h, s = Sum.inr h →
      P' (cutRelabel V j r h) = Sum.map (cutRelabel V j r) (cutPosition l j r) (P h) :=
    fun s hs h he => cutGraph_of_ne
      (fun e => (ne_of_mem_cut hP hg hgA hsplit hs).1 (he.trans (congrArg Sum.inr e)))
      fun e => (ne_of_mem_cut hP hg hgA hsplit hs).2 (he.trans (congrArg Sum.inr e))
  -- the data of the two products
  let φ : ℤ × Option (ℤ × ℕ) → ℤ × Option (ℤ × ℕ) :=
    fun d => (d.1, d.2.map fun p => (p.1, p.2 + 2))
  have hdata : ∀ s ∈ pre ++ post, slotData P' (cutSlot V j r s) = φ (slotData P s) :=
    fun s hs => by
      rw [cutSlot, slotData_relabel _ _ s (hs' s hs) fun a _ => rfl]
      simp [φ, slotData, cutPosition, Function.comp_def]
  have hdata₁ : slotData P' (cutSlot V j r (Sum.inr g)) =
      ((G.deg r : ℤ), some (1 - (G.deg r : ℤ), 1)) := by
    simp only [slotData, cutSlot, slotTransport, Sum.map_inr, slotDegree, slotPosition]
    rw [show P' (relabel V boundaryPositions_cutList block_cutList τ g) = Sum.inr (Fin.succ 0)
      from cutGraph_left]
    rfl
  have hdata₀ : slotData P' (cutSlot V j r (Sum.inr g')) =
      (((n + 1 - G.deg r : ℕ) : ℤ), some ((G.deg r : ℤ) - 2, 0)) := by
    simp only [slotData, cutSlot, slotTransport, Sum.map_inr, slotDegree, slotPosition]
    rw [show P' (relabel V boundaryPositions_cutList block_cutList τ g') = Sum.inr 0
      from cutGraph_right hne]
    rfl
  have hdataP : slotData P (Sum.inr g) = ((n : ℤ), none) := by
    simp [slotData, slotDegree, slotPosition, hg, insertionDegree]
  set L := pre.map (cutSlot V j r) ++ cutSlot V j r (Sum.inr g) ::
    cutSlot V j r (Sum.inr g') :: post.map (cutSlot V j r) with hL
  set D := configurationDimension n k (boundaryCount G l)
  have hdim : k * (n + 1) + boundaryCount G (cutList l j r) * n = D := by rw [hc]
  have hsign : parameterSign (L.map (slotFactor P' x y))
      (k * (n + 1) + boundaryCount G (cutList l j r) * n) =
      (((1 - (G.deg r : ℤ)) + ((G.deg r : ℤ) - 2)) *
          (((pre.map (slotData P)).map Prod.fst).sum +
            degreeTotal (dataItems (pre.map (slotData P))) + (D : ℤ)) +
        (G.deg r : ℤ) * ((G.deg r : ℤ) - 2) + (1 - (G.deg r : ℤ)) * ((G.deg r : ℤ) - 2) +
        degreeTotal (dataItems (post.map (slotData P)))).negOnePow *
      dataSign D ((graphSlots V G τ l P).map (slotData P)) := by
    rw [parameterSign_eq_dataSign, hdim, hsplit, List.map_map,
      show factorData ∘ slotFactor P' x y = slotData P' from rfl]
    simp only [hL, List.map_append, List.map_cons, List.map_map]
    rw [List.map_congr_left (l := pre) (f := slotData P' ∘ cutSlot V j r)
        fun s hs => hdata s (List.mem_append_left _ hs),
      List.map_congr_left (l := post) (f := slotData P' ∘ cutSlot V j r)
        fun s hs => hdata s (List.mem_append_right _ hs), hdata₁, hdata₀, hdataP,
      dataSign_insert_pair _ _ _ _ _ _ _ ?_]
    · have hmerge : dataSign D ((pre.map fun s => φ (slotData P s)) ++
          ((G.deg r : ℤ) + ((n + 1 - G.deg r : ℕ) : ℤ), none) :: post.map fun s => φ (slotData P s)) =
            (degreeTotal (dataItems (post.map (slotData P)))).negOnePow *
              dataSign D (pre.map (slotData P) ++ ((n : ℤ), none) :: post.map (slotData P)) := by
        rw [← dataSign_raise_none, ← dataSign_map_key (D : ℤ) (· + 2)
          (fun a b h => Nat.add_lt_add_right h 2)
          (pre.map (slotData P) ++ ((n : ℤ) + 1, none) :: post.map (slotData P))]
        congr 1
        simp [φ, hdeg r, Function.comp_def]
      have hφ : ∀ L₀ : List (GraphSlot V G τ l),
          ((L₀.map fun s => φ (slotData P s)).map Prod.fst).sum =
              ((L₀.map (slotData P)).map Prod.fst).sum ∧
            degreeTotal (dataItems (L₀.map fun s => φ (slotData P s))) =
              degreeTotal (dataItems (L₀.map (slotData P))) := fun L₀ => by
        constructor
        · simp [φ, Function.comp_def]
        · simp only [dataItems, degreeTotal, List.filterMap_map, List.map_filterMap]
          congr 2
          funext s
          simp [φ, slotData]
          cases slotPosition P s <;> rfl
      rw [hmerge, ← mul_assoc, ← Int.negOnePow_add, (hφ pre).1, (hφ pre).2]
      congr 1
      refine (Int.negOnePow_eq_iff _ _).mpr ⟨(((n + 1 - G.deg r : ℕ) : ℤ) * 0), ?_⟩
      simp only [List.map_map]
      ring
    · intro p hp
      obtain ⟨d, hd, hdp⟩ := List.mem_filterMap.mp hp
      rw [← List.map_append] at hd
      obtain ⟨s, -, rfl⟩ := List.mem_map.mp hd
      simp only [φ] at hdp
      obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.mp hdp
      exact Nat.le_add_left 2 _
  -- the two products
  set y₀ := y ∘ Fin.cast hc.symm
  have hforms : (L.map (slotFactor P' x y)).map Prod.fst =
      (pre.map fun s => (slotHom P x y₀ s).comp (configurationCast n k hc)) ++
        (cutFormA x y₀ g r).comp (configurationCast n k hc) ::
        (cutFormB x y₀ g' r).comp (configurationCast n k hc) ::
        post.map fun s => (slotHom P x y₀ s).comp (configurationCast n k hc) := by
    rw [List.map_map, show Prod.fst ∘ slotFactor P' x y = slotHom P' x y from rfl]
    simp only [hL, List.map_append, List.map_cons, List.map_map]
    congr 1
    · exact List.map_congr_left fun s hs => slotHom_relabel _ _ (block_eq_none_of_isGraph hP) s
        (hs' s (List.mem_append_left _ hs)) (fun a _ => rfl) x y
    congr 1
    · rw [show cutSlot V j r (Sum.inr g) = Sum.inr (cutRelabel V j r g) from rfl,
        slotHom_leaf (P := P') cutGraph_left rfl]
      rw [residualForm_cutList_one]
      rcases g with q | q <;> rfl
    congr 1
    · rw [show cutSlot V j r (Sum.inr g') = Sum.inr (cutRelabel V j r g') from rfl,
        slotHom_leaf (P := P') (cutGraph_right hne) rfl]
      refine (congrArg (fun a : HomForm _ => a.comp _) (residualForm_cutList_zero j r _)).trans ?_
      rcases g' with q | q <;> rfl
    · exact List.map_congr_left fun s hs => slotHom_relabel _ _ (block_eq_none_of_isGraph hP) s
        (hs' s (List.mem_append_right _ hs)) (fun a _ => rfl) x y
  have hwedge : wedgeValue ((L.map (slotFactor P' x y)).map Prod.fst) w =
      wedgeValue (((graphSlots V G τ l P).map (slotHom P x y₀)).set i
        ⟨n + 1, wedgeForm (n + 1) [cutFormA x y₀ g r, cutFormB x y₀ g' r]⟩)
        (configurationCast n k hc ∘ w ∘ Fin.cast (by rw [hc])) := by
    have hlist : ((graphSlots V G τ l P).map (slotHom P x y₀)).set i.1
        ⟨n + 1, wedgeForm (n + 1) [cutFormA x y₀ g r, cutFormB x y₀ g' r]⟩ =
        pre.map (slotHom P x y₀) ++
          ⟨n + 1, wedgeForm (n + 1) [cutFormA x y₀ g r, cutFormB x y₀ g' r]⟩ ::
            post.map (slotHom P x y₀) := by
      refine (congrArg (fun T => (List.map (slotHom P x y₀) T).set i.1
        ⟨n + 1, wedgeForm (n + 1) [cutFormA x y₀ g r, cutFormB x y₀ g' r]⟩) hsplit).trans ?_
      rw [List.map_append, List.map_cons, List.set_append, if_neg (by simp [pre]),
        List.length_map, show i.1 - pre.length = 0 by simp [pre], List.set_cons_zero]
    rw [hforms, hlist, ← wedgeValue_merge _ _ _ _
      (show G.deg r + (n + 1 - G.deg r) = n + 1 from Nat.add_sub_cancel' (hdeg r)),
      wedgeValue_congr_cast _ (show k * (n + 1) + boundaryCount G l * n =
        k * (n + 1) + boundaryCount G (cutList l j r) * n by rw [hc]) w,
      ← wedgeValue_map_comp, List.map_append, List.map_cons, List.map_cons, List.map_map,
      List.map_map]
    rfl
  rw [graphIntegrand_eq_ofReal,
    graphIntegrand_eq_signedProduct hP' hdeg (cutKey P j r) (cutSlots_perm hP hg hgA hsplit)
      (pairwise_cutSlots hP hg hgA hsplit) x y w _, sortingSign_actionSlots_cut, signedProduct,
    hsign, hwedge, cutTerm]
  simp only [signValue, graphSign, Complex.ofReal_mul, Complex.ofReal_intCast]
  have hT := degreeTotal_dataItems_graphSlots hP
  rw [hsplit, List.map_append, List.map_cons, hdataP, dataItems_append, dataItems_cons] at hT
  simp only [Option.toList_none, List.nil_append, degreeTotal_append] at hT
  have hQ : ((pre.map (slotData P)).map Prod.fst).sum =
      (((graphSlots V G τ l P).take i).map fun s => (slotDegree P s : ℤ)).sum := by
    rw [List.map_map]; rfl
  rw [hQ]
  set σ := sortingSign (actionOrder V G τ l (HalfEdge.rank P))
  set δ := dataSign (D : ℤ) ((graphSlots V G τ l P).map (slotData P))
  set Q := (((graphSlots V G τ l P).take i).map fun s => (slotDegree P s : ℤ)).sum
  set E := ((1 - (G.deg r : ℤ)) + ((G.deg r : ℤ) - 2)) *
      (Q + degreeTotal (dataItems (pre.map (slotData P))) + (D : ℤ)) +
    (G.deg r : ℤ) * ((G.deg r : ℤ) - 2) + (1 - (G.deg r : ℤ)) * ((G.deg r : ℤ) - 2) +
    degreeTotal (dataItems (post.map (slotData P)))
  set F := (D : ℤ) + (G.variables ι).listDegree l + Q + ((n : ℤ) + ((n : ℤ) + 1) * (G.deg r : ℤ))
  have key : (1 + (n : ℤ) * (1 - (G.deg r : ℤ))).negOnePow * (σ * (E.negOnePow * δ)) =
      -(σ * δ * F.negOnePow) := by
    rw [← mul_neg, ← Int.negOnePow_succ, mul_left_comm, ← mul_assoc (Int.negOnePow _),
      ← Int.negOnePow_add, mul_comm _ δ, mul_assoc]
    congr 2
    refine (Int.negOnePow_eq_iff _ _).mpr ?_
    simp only [E, F, ← hT]
    exact ⟨-(n : ℤ) * G.deg r - Q - degreeTotal (dataItems (pre.map (slotData P))) - D - 1, by
      ring⟩
  have key' := congrArg (fun u : ℤˣ => ((u : ℤ) : ℂ)) key
  simp only [Units.val_mul, Units.val_neg, Int.cast_mul, Int.cast_neg] at key'
  simp only [Units.val_mul, Int.cast_mul]
  linear_combination (wedgeValue (((graphSlots V G τ l P).map (slotHom P x y₀)).set i
    ⟨n + 1, wedgeForm (n + 1) [cutFormA x y₀ g r, cutFormB x y₀ g' r]⟩)
      (configurationCast n k hc ∘ w ∘ Fin.cast (by rw [hc])) : ℂ) * key'

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The weight of the Laplacian as a sign. -/
theorem negOnePow_cutWeight (p : ℕ) :
    signValue ((n : ℤ) + ((n : ℤ) + 1) * (p : ℤ)).negOnePow = (-1) ^ (n + (n + 1) * p) := by
  rw [← signValue_negOnePow]
  push_cast
  rfl

include hg in
/-- **The sum over the basis**: with the derivative of the propagator the kernel of the
representatives, the summands make up the term of the differential at the edge. -/
theorem sum_cutTerm (i : Fin (graphSlots V G τ l P).length)
    (hi : (graphSlots V G τ l P).get i = Sum.inr g) (x : Fin k → M)
    (y : Fin (boundaryCount G l) → N)
    (hη : ∀ u : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) G.eta (g.point x y, g'.point x y) u =
        ∑ r, (-1) ^ (n + (n + 1) * G.deg r) *
          crossValue (G.chi r (g.point x y)) (G.chiDual r (g'.point x y)) u)
    (w : Fin (k * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n k (boundaryCount G l)) :
    ∑ r, cutTerm P i g g' r x y w = differentialTerm P i x y w := by
  set A : G.Res → ConfigurationVector n k (boundaryCount G l) [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
    fun r => wedgeForm (n + 1) [cutFormA x y g r, cutFormB x y g' r]
  have hA : slotDifferentialHom P x y (Sum.inr g) =
      ⟨n + 1, ∑ r, ((-1 : ℝ) ^ (n + (n + 1) * G.deg r)) • A r⟩ := by
    show (⟨insertionDegree (P g) + 1, insertionDifferentialAt x y g (P g)⟩ : HomForm _) = _
    rw [hg]
    refine congrArg (Sigma.mk (β := fun q =>
      ConfigurationVector n k (boundaryCount G l) [⋀^Fin q]→L[ℝ] ℝ) (n + 1))
        (ContinuousAlternatingMap.ext fun u => ?_)
    refine (hη _).trans (Eq.trans (Finset.sum_congr rfl fun r _ => ?_)
      (ContinuousAlternatingMap.sum_apply
        (fun r => ((-1 : ℝ) ^ (n + (n + 1) * G.deg r)) • A r) u (s := Finset.univ)).symm)
    refine Eq.trans ?_ (congrArg (((-1 : ℝ) ^ (n + (n + 1) * G.deg r)) * ·)
      (wedgeForm_apply [cutFormA x y g r, cutFormB x y g' r] u).symm)
    exact congrArg (((-1 : ℝ) ^ (n + (n + 1) * G.deg r)) * ·) (crossValue_comp _ _ _ _ u)
  set pre := ((graphSlots V G τ l P).map (slotHom P x y)).take i.1
  set post := ((graphSlots V G τ l P).map (slotHom P x y)).drop (i.1 + 1)
  have hset : ∀ a : HomForm (ConfigurationVector n k (boundaryCount G l)),
      ((graphSlots V G τ l P).map (slotHom P x y)).set i.1 a = pre ++ a :: post := fun a =>
    List.set_eq_take_append_cons_drop.trans (if_pos (by simp))
  rw [differentialTerm, hi, hA, hset, wedgeValue_sum, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [cutTerm, hset, wedgeValue_smul, ← negOnePow_cutWeight (n := n)]
  simp only [Int.negOnePow_add, Units.val_mul, Int.cast_mul, signValue, Complex.ofReal_mul,
    Complex.ofReal_intCast, A]
  ring

end BVBFV
