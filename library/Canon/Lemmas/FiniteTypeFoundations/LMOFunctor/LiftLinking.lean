import Canon.Lemmas.FiniteTypeFoundations.Diagrams.LinkInvariance
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.SmallLinks
import Canon.Lemmas.FiniteTypeFoundations.QTangle.OpenSeriesGaussian

/-!
# The matrix of a Gaussian lift

A series of open diagrams that lifts a series on a skeleton and is Gaussian along some colours
has as matrix the coefficients of the chords between the components of these colours, as closing
and symmetrisation keep the struts. So the linking matrix of a lift can be read on the skeleton.

## Main results

* `DiagramSpace.strutCount`: the coefficient of one strut.
* `FiniteTypeFoundations.component_zero_ofOpenSeries_of_isSymmetrizedLift`.
* `FiniteTypeFoundations.chordCount_eq_of_isGaussianAlong`.
* `FiniteTypeFoundations.IsGaussianAlong.matrix_eq`: the covariance matrix is unique.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

namespace DiagramSpace

variable {k : Type} [CommRing k] {C : Type} [DecidableEq C]

open Classical in
/-- The coefficient of the strut from `a` to `b`. -/
def strutCount (a b : C) : DiagramSpace k C →ₗ[k] k :=
  lift
    (fun L _ _ col => Space.lift
      (fun n _ => if n = 0 ∧ ∀ x, Nat.card {l : L // col l = x} = TangleSpace.chordFeet a b x
        then 1 else 0)
      (fun _ _ _ => rfl)
      (fun n _ v _ _ _ => by simp [Nat.ne_zero_of_lt v.2])
      (fun n _ v _ _ _ => by simp [Nat.ne_zero_of_lt v.2]))
    (fun L L' _ _ _ _ e col x => by
      induction x using Space.induction_on with
      | h0 => simp
      | hadd x y hx hy => simp only [map_add, hx, hy]
      | hsmul r x hx => simp only [map_smul, hx]
      | hof n G =>
        rw [Space.relabelLegs_of, Space.lift_of, Space.lift_of]
        refine if_congr (and_congr Iff.rfl (forall_congr' fun x => ?_)) rfl rfl
        rw [← Nat.card_congr (e.subtypeEquiv (p := fun l => col (e l) = x) fun _ => Iff.rfl)]
        rfl)

/-- Its value on a coloured graph. -/
theorem strutCount_of (a b : C) {V L : Type} [Fintype V] [Fintype L] (G : Diagram V L)
    (col : L → C) [Decidable (Fintype.card V = 0 ∧
      ∀ x, Nat.card {l : L // col l = x} = TangleSpace.chordFeet a b x)] :
    strutCount a b (of k G col) =
      if Fintype.card V = 0 ∧ ∀ x, Nat.card {l : L // col l = x} = TangleSpace.chordFeet a b x
      then 1 else 0 := by
  classical
  rw [strutCount, lift_of, Diagram.cls, Space.lift_of]
  congr

open Classical in
/-- Its value on a strut. -/
theorem strutCount_strut (a b x y : C) :
    strutCount a b (strut k x y) =
      if TangleSpace.chordFeet x y = TangleSpace.chordFeet a b then 1 else 0 := by
  classical
  refine (strutCount_of (V := SmallDiagram.strut.V) (L := SmallDiagram.strut.L) a b
    SmallDiagram.strut.graph ![x, y]).trans (if_congr ?_ rfl rfl)
  have hcard : ∀ z, Nat.card {l : Fin 2 // ![x, y] l = z} = TangleSpace.chordFeet x y z := by
    intro z
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_two]
    simp [TangleSpace.chordFeet, eq_comm]
    congr
  rw [funext_iff]
  exact ⟨fun h z => (hcard z).symm.trans (h.2 z),
    fun h => ⟨rfl, fun z => (hcard z).trans (h z)⟩⟩

/-- It vanishes on diagrams without a strut among colours containing both ends. -/
theorem strutCount_eq_zero {a b : C} {T : Set C} (ha : a ∈ T) (hb : b ∈ T)
    {x : DiagramSpace k C}
    (hx : x ∈ substantialPart k T) : strutCount a b x = 0 := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, m, G, col, hG, rfl⟩ := hx
    rw [strutCount_of, if_neg]
    rintro ⟨hn, hcol⟩
    have hT : ∀ l, col l ∈ T := fun l => by
      have hpos : 0 < Nat.card {i : Fin m // col i = col l} :=
        Nat.card_pos_iff.mpr ⟨⟨⟨l, rfl⟩⟩, inferInstance⟩
      rw [hcol, TangleSpace.chordFeet] at hpos
      by_cases h1 : col l = a
      · rwa [h1]
      · by_cases h2 : col l = b
        · rwa [h2]
        · simp [h1, h2] at hpos
    have hlegs : ∃ l : Fin m, col l = a := by
      have h := hcol a
      have hpos : 0 < Nat.card {i : Fin m // col i = a} := by
        rw [h, TangleSpace.chordFeet, if_pos rfl]
        omega
      obtain ⟨⟨l, hl⟩⟩ := (Nat.card_pos_iff.mp hpos).1
      exact ⟨l, hl⟩
    obtain ⟨l, -⟩ := hlegs
    rcases hp : G.pair (Sum.inr l) with q | l'
    · exact (Fintype.card_eq_zero_iff.mp hn).elim q.1
    · exact hG l l' hp ⟨hT l, hT l'⟩
  | zero => exact map_zero _
  | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
  | smul r u _ hu => rw [map_smul, hu, smul_zero]

end DiagramSpace

variable {C S : Type} [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S]

/-- Open diagrams on named sites keep their struts. -/
theorem strutCount_ofOpenSpace (a b : C) (x : TangleSpace ℚ (fun _ : C => SiteKind.asterisk)) :
    DiagramSpace.strutCount a b (ofOpenSpace C x) = TangleSpace.chordCount ℚ _ a b x := by
  classical
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hadd u v hu hv => simp only [map_add, hu, hv]
  | hsmul r u hu => simp only [map_smul, hu]
  | hof D =>
    rw [ofOpenSpace_of, DiagramSpace.strutCount_of, TangleSpace.chordCount_of]
    refine if_congr (and_congr Iff.rfl ?_) rfl rfl
    rw [funext_iff]
    refine forall_congr' fun s => ?_
    rw [TangleDiagram.numLegs, ← List.toFinset_card_of_nodup (D.legs_nodup s),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Eq.congr_left (congrArg Finset.card (Finset.ext fun l => ?_))
    rw [Finset.mem_filter, List.mem_toFinset, and_iff_right (Finset.mem_univ _)]
    exact ⟨fun h => h ▸ D.mem_legs_site l, fun h => TangleDiagram.site_eq_of_mem D h⟩

/-- Symmetrising and closing keeps the struts. -/
theorem chordCount_symmetrizeClose (closed : C → Bool) (a b : C)
    (x : TangleSpace ℚ (fun _ : C => SiteKind.asterisk)) :
    TangleSpace.chordCount ℚ (skeletonKinds closed) a b (symmetrizeClose closed x) =
      TangleSpace.chordCount ℚ _ a b x := by
  rw [symmetrizeClose, LinearMap.comp_apply, symmetrization_eq_symmetrizationAlong,
    ← TangleSpace.chordCount_symmetrizationAlong (k := ℚ)
      (Finset.univ : Finset C).toList (Finset.nodup_toList _) (fun _ _ => ⟨rfl, rfl⟩)
      (fun t ht => absurd (Finset.mem_toList.2 (Finset.mem_univ t)) ht) a b x]
  induction TangleSpace.symmetrizationAlong ℚ (Finset.univ : Finset C).toList _ _ _ _ _ x using
    TangleSpace.induction_on with
  | h0 => simp
  | hadd u v hu hv => simp only [map_add, hu, hv]
  | hsmul r u hu => simp only [map_smul, hu]
  | hof D => rw [TangleSpace.closeStrands_of, TangleSpace.chordCount_of, TangleSpace.chordCount_of]

open StrandChord in
/-- **A lift of a series that begins with the empty diagram begins with it.** -/
theorem component_zero_ofOpenSeries_of_isSymmetrizedLift {closed : C → Bool}
    {Z : GradedCompletion.space (TangleSpace.degreePart ℚ (skeletonKinds closed))}
    {G : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : C => SiteKind.asterisk))}
    (hG : IsSymmetrizedLift closed Z G) (hZ : Z.1 0 = chordsToJacobi ℚ closed 1) :
    GradedCompletion.component _ 0 (ofOpenSeries C G) = 1 := by
  set η := TangleSpace.legCount ℚ (skeletonKinds closed) fun n => if n = 0 then 1 else 0 with hη
  have key : ∀ x ∈ TangleSpace.degreePart ℚ (fun _ : C => SiteKind.asterisk) 0,
      ofOpenSpace C x = η (symmetrizeClose closed x) • 1 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨D, hD, rfl⟩ := hx
      obtain ⟨r, hr⟩ := D.two_dvd_card
      change (Fintype.card D.V + Fintype.card D.L) / 2 = 0 at hD
      have hV : Fintype.card D.V = 0 := by omega
      have hn : D.numLegs = 0 :=
        funext (TangleSpace.numLegs_eq_zero_of_card D (by omega))
      have : IsEmpty D.V := Fintype.card_eq_zero_iff.mp hV
      have : IsEmpty D.L := Fintype.card_eq_zero_iff.mp (by omega)
      rw [ofOpenSpace_of, LMOExamples.symmetrizeClose_of closed D (fun s => by rw [hn]; simp), hη,
        TangleSpace.legCount_of, if_pos hV, if_pos hn, one_smul]
      exact SmallPairings.of_eq_one _ _
    | zero => simp
    | add u v _ _ hu hv => simp only [map_add, hu, hv, add_smul]
    | smul r u _ hu => simp only [map_smul, hu, smul_eq_mul, mul_smul]
  rw [component_ofOpenSeries, key _ (G.2 0), hG 0, hZ, ← map_one (ChordAlgebra.of ℚ C),
    chordsToJacobi_of, hη, TangleSpace.legCount_of]
  have : IsEmpty (chordTangle (1 : StrandChord.Diagram C)).L :=
    ⟨fun z => by simpa [StrandChord.Raw.points] using z.2⟩
  rw [if_pos (Fintype.card_eq_zero_iff.mpr (inferInstanceAs (IsEmpty (Fin 0)))),
    if_pos (funext (TangleSpace.numLegs_eq_zero_of_card _ Fintype.card_eq_zero) :
      (chordTangle (1 : StrandChord.Diagram C)).numLegs = 0),
    one_smul]

omit [Fintype C] in
/-- **The struts between integrated colours read the matrix** of a Gaussian series that begins
with the empty diagram. -/
theorem strutCount_component_one_of_isGaussianAlong {G : JacobiSeries ℚ (C ⊕ S)}
    (h0 : GradedCompletion.component _ 0 G = 1) {L : Matrix S S ℚ} (hL : IsGaussianAlong L G)
    (a b : S) :
    DiagramSpace.strutCount (Sum.inr a) (Sum.inr b) (GradedCompletion.component _ 1 G) =
      (if a = b then (1 / 2 : ℚ) else 1) * L a b := by
  rw [← expStruts_mul_gaussianRemainder L G, component_expStruts_half_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.sum_range_one]
  have hP0 :
      GradedCompletion.component _ 0 (gaussianRemainder L G) = 1 := by
    rw [gaussianRemainder, GradedCompletion.component_zero_mul,
      h0, mul_one, JacobiSeries.recolour,
      GradedCompletion.component_map, JacobiSeries.expStruts, GradedCompletion.component_zero_exp,
      map_one (DiagramSpace.recolour ℚ _)]
  have h1 := JacobiSeries.mem_substantial.mp hL.2 1
  rw [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, one_smul, pow_zero,
    one_mul, pow_one, Nat.sub_zero, Nat.sub_self, hP0, mul_one, map_add,
    DiagramSpace.strutCount_eq_zero (Set.mem_range_self a) (Set.mem_range_self b) h1, zero_add]
  simp only [DiagramSpace.halfStruts, DiagramSpace.strutsOfMatrix, map_sum, map_smul,
    DiagramSpace.recolour_strut, DiagramSpace.strutCount_strut, smul_eq_mul, Matrix.smul_apply]
  have hfeet : ∀ i j, TangleSpace.chordFeet (Sum.inr i : C ⊕ S) (Sum.inr j) =
      TangleSpace.chordFeet (Sum.inr a) (Sum.inr b) ↔ i = a ∧ j = b ∨ i = b ∧ j = a := by
    intro i j
    refine ⟨fun h => ?_, ?_⟩
    · have h1 := congrFun h (Sum.inr i)
      have h2 := congrFun h (Sum.inr j)
      have h3 := congrFun h (Sum.inr a)
      have h4 := congrFun h (Sum.inr b)
      simp only [TangleSpace.chordFeet, Sum.inr.injEq] at h1 h2 h3 h4
      have hi : i = a ∨ i = b := by
        by_contra hc
        rw [not_or] at hc
        rw [if_neg hc.1, if_neg hc.2] at h1
        simp at h1
      have hj : j = a ∨ j = b := by
        by_contra hc
        rw [not_or] at hc
        rw [if_neg hc.1, if_neg hc.2] at h2
        simp at h2
      rcases hi with hi | hi <;> rcases hj with hj | hj
      · by_cases hab : b = a
        · exact Or.inl ⟨hi, hj.trans hab.symm⟩
        · simp [hi, hj, hab] at h4
      · exact Or.inl ⟨hi, hj⟩
      · exact Or.inr ⟨hi, hj⟩
      · by_cases hab : a = b
        · exact Or.inl ⟨hi.trans hab.symm, hj⟩
        · simp [hi, hj, hab] at h3
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · funext s
        simp [TangleSpace.chordFeet, add_comm]
  simp only [hfeet, mul_ite, mul_one, mul_zero]
  rcases eq_or_ne a b with rfl | hab
  · simp [Finset.sum_ite_eq', ite_and]
  · have hsplit : ∀ i j : S, (if i = a ∧ j = b ∨ i = b ∧ j = a then 1 / 2 * L i j else 0) =
        (if i = a ∧ j = b then 1 / 2 * L i j else 0) +
          if i = b ∧ j = a then 1 / 2 * L i j else 0 := fun i j => by
      by_cases h : i = a ∧ j = b
      · obtain ⟨rfl, rfl⟩ := h
        simp [hab]
      · simp [h]
    simp only [hsplit, Finset.sum_add_distrib, ite_and, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, hL.1.apply a b,
      if_neg hab]
    ring

open StrandChord in
/-- **The matrix of a Gaussian lift is read on the chords of the skeleton.** -/
theorem chordCount_eq_of_isGaussianAlong {closed : C ⊕ S → Bool}
    {Z : GradedCompletion.space (TangleSpace.degreePart ℚ (skeletonKinds closed))}
    {G : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : C ⊕ S => SiteKind.asterisk))}
    (hG : IsSymmetrizedLift closed Z G) (hZ : Z.1 0 = chordsToJacobi ℚ closed 1)
    {L : Matrix S S ℚ} (hL : IsGaussianAlong L (ofOpenSeries (C ⊕ S) G)) (a b : S) :
    TangleSpace.chordCount ℚ (skeletonKinds closed) (Sum.inr a) (Sum.inr b) (Z.1 1) =
      (if a = b then (1 / 2 : ℚ) else 1) * L a b := by
  rw [← hG 1, chordCount_symmetrizeClose, ← strutCount_ofOpenSpace, ← component_ofOpenSeries]
  exact strutCount_component_one_of_isGaussianAlong
    (component_zero_ofOpenSeries_of_isSymmetrizedLift hG hZ) hL a b

/-- **The covariance matrix of a Gaussian series that begins with the empty diagram is unique.** -/
theorem IsGaussianAlong.matrix_eq {C S : Type} [Fintype S] [DecidableEq S]
    {G : JacobiSeries ℚ (C ⊕ S)} (h0 : GradedCompletion.component _ 0 G = 1)
    {L L' : Matrix S S ℚ} (h : IsGaussianAlong L G) (h' : IsGaussianAlong L' G) : L = L' := by
  classical
  ext a b
  exact mul_left_cancel₀ (by split_ifs <;> norm_num)
    ((strutCount_component_one_of_isGaussianAlong h0 h a b).symm.trans
      (strutCount_component_one_of_isGaussianAlong h0 h' a b))

end FiniteTypeFoundations

end
