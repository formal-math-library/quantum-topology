/-
The disoriented complex of a diagram is the tensor product of the complexes of its crossings.
-/
import Canon.ClarkMorrisonWalker.Cube
import Canon.Lemmas.ClarkMorrisonWalker.CrossingTensor.Summands
import Canon.Lemmas.ClarkMorrisonWalker.SaddleSelf

/-!
# The disoriented complex as a tensor product

A crossing has the complex with its `A`-smoothing and its `B`-smoothing as the terms, in the
heights `0` and `1` if the crossing is positive and `-1` and `0` if it is negative, and the saddle
as the differential.  The disoriented complex of an oriented diagram is the tensor product of the
complexes of its crossings.

## Main definitions

* `Diagram.PD.saddles`: the smoothings of a diagram as an operation on those of its crossings.

## Main results

* `Diagram.PD.nonempty_disorientedComplex_iso`.
* `Diagram.PD.summand_comp_d_eq_sum_edgeMap`: the edge maps are the entries of the differential.
-/

open CategoryTheory Limits ClarkMorrisonWalker ClarkMorrisonWalker.CrossingTensor

noncomputable section

namespace Diagram.PD

variable (D : PD) (o : D.Orientation)

variable {D o} in
/-- Between comparable states every crossing changes at most once. -/
theorem changesOnce_of_hom {s t u : Fin D.numCrossings → Bool} (f : s ⟶ t) (g : t ⟶ u) :
    D.ChangesOnce o s t u := fun c => by
  have h := leOfHom (f c)
  have h' := leOfHom (g c)
  unfold IsDisorientedAt
  revert h h'
  cases s c <;> cases t c <;> cases u c <;> simp

/-- The lower of the two heights of a crossing. -/
def lowerHeight (c : Fin D.numCrossings) : ℤ := if D.sign o c = 1 then 0 else -1

/-- The height of a state is the sum of the heights of its crossings. -/
theorem height_lowerHeight (s : D.State) : height (D.lowerHeight o) s = D.stateHeight o s :=
  Finset.sum_congr rfl fun c _ => by
    unfold lowerHeight
    split_ifs <;> rfl

/-- The disoriented resolution of a crossing is the one in odd height. -/
theorem isDisorientedAt_iff_sign (s : D.State) (c : D.Crossing) :
    D.IsDisorientedAt o s c ↔ s c = decide (D.sign o c = 1) := by
  rw [IsDisorientedAt, orientedState_apply, sign]
  cases o.out (c, 0) == o.out (c, 1) <;> cases D.oddOver c <;> cases s c <;> decide

/-- The heights at the later crossings add up to the number of disoriented ones, up to parity. -/
theorem negOnePow_later (s : D.State) (c : D.Crossing) :
    (later (D.lowerHeight o) s c).negOnePow = (D.laterDisoriented o s c : ℤ).negOnePow := by
  rw [Int.negOnePow_eq_iff, later, laterDisoriented, ← Finset.filter_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.even_sum _ fun x _ => ?_
  simp only [isDisorientedAt_iff_sign, lowerHeight]
  by_cases h : D.sign o x = 1 <;> simp only [h] <;> cases s x <;> decide

variable (R : Type) [CommRing R] (ω : Rˣ)

/-- The disoriented smoothings of a diagram and the saddles between them, as an operation whose
variables are the smoothings of the single crossings. -/
def saddles : (Fin D.numCrossings → Bool) ⥤ DisCob R ω where
  obj s := DisCob.of (D.disorientedSmoothing o s)
  map {s t} _ := DisCob.ofSurface (D.saddleSurface o s t)
  map_id _ := SaddleSelf.ofSurface_saddleSurface_self _ _ _
  map_comp {s t u} f g := Eq.symm <| (DisCob.ofCobordism_comp
    (.mk (D.saddleSurface o s t)) (.mk (D.saddleSurface o t u))).trans <|
      congrArg DisCob.ofCobordism <| Quotient.sound <|
        saddleSurface_comp_isHomeomorphic (changesOnce_of_hom f g)

/-- The summand of a state in the formal sum of its height. -/
def stateTerm (s : D.State) (r : ℤ) (h : D.stateHeight o s = r) :
    (D.saddles o R ω ⋙ Mat_.embedding _).obj s ⟶ D.cubeObj o R ω r :=
  fun _ t => (𝟙 (D.cubeObj o R ω r) : Mat_.Hom _ _) ⟨s, h⟩ t

/-- A matrix at the summand of a state is its row. -/
theorem stateTerm_comp (s : D.State) (r : ℤ) (h : D.stateHeight o s = r) {A : Mat_ (DisCob R ω)}
    (φ : D.cubeObj o R ω r ⟶ A) : D.stateTerm o R ω s r h ≫ φ = fun _ j => φ ⟨s, h⟩ j :=
  funext fun _ => funext fun j => congrFun (congrFun (Category.id_comp φ) ⟨s, h⟩) j

/-- A saddle followed by the summand of its upper state. -/
theorem map_comp_stateTerm {s u : Fin D.numCrossings → Bool} (f : s ⟶ u) (r : ℤ)
    (h : D.stateHeight o u = r) (i) (t : D.StateLayer o r) :
    ((D.saddles o R ω ⋙ Mat_.embedding _).map f ≫ D.stateTerm o R ω u r h) i t =
      if t.1 = u then DisCob.ofSurface (D.saddleSurface o s t.1) else 0 := by
  refine (Mat_.comp_apply _ _ _ _).trans ((Fintype.sum_unique (ι := PUnit) _).trans ?_)
  by_cases ht : t.1 = u
  · obtain rfl : t = ⟨u, h⟩ := Subtype.ext ht
    rw [if_pos rfl]
    exact (congrArg _ (Mat_.id_apply_self _ _)).trans (Category.comp_id _)
  · rw [if_neg ht]
    exact (congrArg _ (Mat_.id_apply_of_ne _ _ _ fun e => ht (congrArg Subtype.val e).symm)).trans
      comp_zero

variable {D o R ω}

/-- The entries of a matrix. -/
def matrixEntry {M N : Mat_ (DisCob R ω)} (i : M.ι) (j : N.ι) : (M ⟶ N) →+ (M.X i ⟶ N.X j) :=
  ⟨⟨fun f => f i j, rfl⟩, fun _ _ => rfl⟩

/-- The entries of a matrix with a sign. -/
theorem negOnePow_smul_apply {M N : Mat_ (DisCob R ω)} (n : ℕ) (f : M ⟶ N) (i : M.ι) (j : N.ι) :
    ((n : ℤ).negOnePow • f) i j = (-1 : R) ^ n • f i j := by
  rcases n.even_or_odd with h | h
  · rw [Int.negOnePow_even _ ((Int.even_coe_nat n).2 h), h.neg_one_pow, one_smul, one_smul]
  · rw [Int.negOnePow_odd _ ((Int.odd_coe_nat n).2 h), h.neg_one_pow, neg_one_smul]
    exact congrFun (congrFun (neg_one_smul ℤ f) i) j

variable (D o R ω)

/-- **The disoriented complex is the tensor product of the complexes of the crossings**, each with
its two smoothings as the terms and the saddle as the differential. -/
theorem nonempty_disorientedComplex_iso : Nonempty ((D.disorientedComplex o R ω).1 ≅
    (tensor (D.lowerHeight o)).obj (D.saddles o R ω ⋙ Mat_.embedding _)) := by
  refine nonempty_iso _ _ _
    (fun s r h => D.stateTerm o R ω s r ((D.height_lowerHeight o s).symm.trans h))
    (fun r A a => ?_) fun s r h => ?_
  · refine ⟨fun s j => a s.1 ((D.height_lowerHeight o s.1).trans s.2) PUnit.unit j,
      fun s h => D.stateTerm_comp o R ω s r _ _, fun φ hφ => funext fun s => funext fun j => ?_⟩
    have h := hφ s.1 ((D.height_lowerHeight o s.1).trans s.2)
    exact congrFun (congrFun ((D.stateTerm_comp o R ω s.1 r s.2 φ).symm.trans h) PUnit.unit) j
  · refine (congrArg _ (CochainComplex.of_d _ _ r)).trans
      ((D.stateTerm_comp o R ω s r _ (D.cubeDifferential o R ω r)).trans ?_)
    funext i t
    change D.edgeMap o R ω s t.1 = _
    rw [edgeMap]
    refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) (map_sum (matrixEntry i t) _ _).symm
    by_cases hc : s c = false
    · rw [dif_pos hc, negOnePow_later]
      refine Eq.trans ?_ (negOnePow_smul_apply _ _ i t).symm
      have e := D.map_comp_stateTerm o R ω (CrossingTensor.edge s c) (r + 1)
        ((D.stateHeight_update o s c hc).trans (by rw [← h, height_lowerHeight])) i t
      by_cases ht : t.1 = Function.update s c true
      · exact (if_pos ⟨hc, ht⟩).trans (congrArg _ (e.trans (if_pos ht)).symm)
      · exact (if_neg fun h => ht h.2).trans
          ((congrArg _ (e.trans (if_neg ht))).trans (smul_zero _)).symm
    · rw [dif_neg hc]
      exact if_neg fun h => hc h.1

variable {R ω}

/-- **The edge maps are the entries of the tensor product.**  The tensor product of the complexes of
the crossings is the direct sum of the smoothings of the states, and the edge maps are the entries
of its differential. -/
theorem summand_comp_d_eq_sum_edgeMap {ι : Terms (Mat_ (DisCob R ω)) (D.lowerHeight o)}
    (hι : IsSummands ι) (s : D.State) (r : ℤ) (h : height (D.lowerHeight o) s = r) :
    ι (D.saddles o R ω ⋙ Mat_.embedding _) s r h ≫ HomologicalComplex.d _ r (r + 1) =
      ∑ t : D.StateLayer o (r + 1), (Mat_.embedding _).map (D.edgeMap o R ω s t.1) ≫
        ι (D.saddles o R ω ⋙ Mat_.embedding _) t.1 (r + 1)
          ((D.height_lowerHeight o t.1).trans t.2) := by
  have key (t : D.State) {A : Mat_ (DisCob R ω)}
      (f : (Mat_.embedding _).obj (DisCob.of (D.disorientedSmoothing o t)) ⟶ A) :
      (Mat_.embedding _).map (D.edgeMap o R ω s t) ≫ f =
      ∑ c, if s c = false ∧ t = Function.update s c true then
        (later (D.lowerHeight o) s c).negOnePow • (Mat_.embedding _).map
          (DisCob.ofSurface (D.saddleSurface o s t)) ≫ f else 0 := by
    rw [edgeMap, Functor.map_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · rw [negOnePow_later, ← Linear.units_smul_comp]
      refine congrArg (· ≫ f) (funext fun i => funext fun j => ?_)
      exact (negOnePow_smul_apply _ ((Mat_.embedding _).map _) i j).symm
    · rw [Functor.map_zero, zero_comp]
  refine (hι.d _ s r h).trans (((Finset.sum_congr rfl fun t _ => key t.1 _).trans
    Finset.sum_comm).trans (Finset.sum_congr rfl fun c _ => ?_)).symm
  by_cases hc : s c = false
  · have hu : D.stateHeight o (Function.update s c true) = r + 1 := by
      rw [D.stateHeight_update o s c hc, ← h, height_lowerHeight]
    rw [dif_pos hc]
    exact (Finset.sum_eq_single (⟨_, hu⟩ : D.StateLayer o (r + 1))
      (fun t _ ht => if_neg fun h => ht (Subtype.ext h.2))
      fun h => absurd (Finset.mem_univ _) h).trans (if_pos ⟨hc, rfl⟩)
  · rw [dif_neg hc]
    exact Finset.sum_eq_zero fun t _ => if_neg fun h => hc h.1

end Diagram.PD
