/-
The field theory of the complex glued from the crossings of a code is Khovanov's bracket.
-/
import Canon.Khovanov.ColouredHomology.DegreePart
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CrossingCube
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.KhovanovEdge
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.StateLabels
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.GradedRank
import Canon.Lemmas.Homology.Subquotient
import Canon.Lemmas.Khovanov.IncidenceBridge
import Canon.Lemmas.MatrixFactorization.LiftSplitting
import Canon.Lemmas.MatrixFactorization.SplittingHomology

/-!
# The bracket of a code from the complexes of its crossings

The complexes of the crossings of a code, composed along its arcs, form the cube of its
smoothings with the Koszul signs.  Khovanov's field theory in quantum degree `j` makes of it the
complex of Khovanov's bracket in degree `j`.

## Main results

* `BarNatan.ArcDiagram.nonempty_homology_boundedAboveOperation_linearEquiv`: the homology of
  this complex is that of Khovanov's bracket.
-/

open CategoryTheory MatrixFactorization

namespace BarNatan

noncomputable section

/-- A morphism from a smoothing without loops is homogeneous exactly when its coordinates are
supported on the states of that degree. -/
theorem mem_homogeneous_iff_dottedEvalEquiv {O₀ O : Smoothing 0} [IsEmpty O₀.Loop] (d : ℤ)
    (f : Cob3Dotl.of ℚ O₀ ⟶ Cob3Dotl.of ℚ O) :
    f ∈ Cob3Dotl.homogeneous ℚ O₀ O d ↔
      ∀ S, dottedEvalEquiv ℚ O₀ O f S ≠ 0 → O.stateDegree S = d := by
  classical
  rw [Cob3Dotl.homogeneous_eq_span_dotDisks]
  constructor
  · intro hf S hS
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hf
    by_contra hne
    refine hS ?_
    rw [← ha, map_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun T _ => ?_
    rw [map_smul, dottedEvalEquiv_homMk_dotDisks, Pi.smul_apply,
      Pi.single_eq_of_ne (fun h : S = T.1 => hne ((congrArg O.stateDegree h).trans T.2)), smul_zero]
  · intro hf
    rw [← (dottedDisksBasis ℚ O₀ O).sum_repr f]
    refine Submodule.sum_mem _ fun S _ => ?_
    by_cases h0 : dottedEvalEquiv ℚ O₀ O f S = 0
    · rw [show (dottedDisksBasis ℚ O₀ O).repr f S = 0 from h0, zero_smul]
      exact zero_mem _
    · rw [dottedDisksBasis_apply]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨S, hf S h0⟩, rfl⟩)

namespace ArcDiagram

open Diagram

variable (Q : PD)

/-- The glued smoothing of a state, shifted by the sum of the shifts of the crossings. -/
def stateObj (s : Q.State) : ShiftedDotted ℚ 0 :=
  gluedObj ℚ (ofPD Q) (isDrawable_ofPD Q) Q.oddOver s

/-- The shift of a state is its number of ones. -/
theorem shift_stateObj (s : Q.State) :
    (stateObj Q s).obj.shift = ((Finset.univ.filter fun c => s c = true).card : ℤ) := by
  show ∑ c, (if s c = true then (1 : ℤ) else 0) = _
  exact Finset.sum_boole _ _

/-- The coordinates of a morphism from the shifted empty collection of circles to the smoothing
of a state, on the labellings of the circles. -/
def stateEval (j : ℤ) (s : Q.State) :
    (ShiftedDotted.emptyShifted ℚ j ⟶ stateObj Q s) →ₗ[ℚ] ((Q.Circle s → Bool) → ℚ) :=
  (LinearMap.funLeft ℚ ℚ (labelState Q s)).comp
    ((dottedEval ℚ (Smoothing.circles 0) ((ofPD Q).smoothing (stateSmoothings Q s))).comp
      ((Cob3Dotl.shiftedHom ℚ (ShiftedDotted.emptyShifted ℚ j).obj (stateObj Q s).obj).subtype.comp
        (ShiftedDotted.homLinearEquiv ℚ (ShiftedDotted.emptyShifted ℚ j)
          (stateObj Q s)).toLinearMap))

/-- The coordinates are injective. -/
theorem stateEval_injective (j : ℤ) (s : Q.State) : Function.Injective (stateEval Q j s) := by
  intro f g h
  refine WideSubcategory.hom_ext _ ((dottedEvalEquiv ℚ (Smoothing.circles 0)
    ((ofPD Q).smoothing (stateSmoothings Q s))).injective (funext fun S => ?_))
  obtain ⟨ℓ, rfl⟩ := (labelState_bijective Q s).2 S
  exact congrFun h ℓ

/-- The coordinates in degree `j` are the functions supported on the labellings of degree `j`. -/
theorem mem_range_stateEval (j : ℤ) (s : Q.State) (v : (Q.Circle s → Bool) → ℚ) :
    v ∈ LinearMap.range (stateEval Q j s) ↔
      ∀ ℓ, v ℓ ≠ 0 → (KhovanovB.EnhancedState.mk s ℓ).qDegree = j := by
  have hdeg : ∀ ℓ, (KhovanovB.EnhancedState.mk s ℓ).qDegree = j ↔
      Smoothing.stateDegree ((ofPD Q).smoothing (stateSmoothings Q s)) (labelState Q s ℓ) =
        j - (stateObj Q s).obj.shift := fun ℓ => by
    rw [← stateDegree_labelState, shift_stateObj]
    omega
  let O := (ofPD Q).smoothing (stateSmoothings Q s)
  constructor
  · rintro ⟨f, rfl⟩ ℓ hℓ
    exact (hdeg ℓ).2
      ((mem_homogeneous_iff_dottedEvalEquiv (O₀ := Smoothing.circles 0) (O := O) _ _).1
      f.property _ hℓ)
  · intro hv
    let B := Equiv.ofBijective _ (labelState_bijective Q s)
    let f : Cob3Dotl.of ℚ (Smoothing.circles 0) ⟶ Cob3Dotl.of ℚ O :=
      (dottedEvalEquiv ℚ (Smoothing.circles 0) O).symm fun S => v (B.symm S)
    have hfv : ∀ S, dottedEvalEquiv ℚ (Smoothing.circles 0) O f S = v (B.symm S) := fun S =>
      congrFun ((dottedEvalEquiv ℚ (Smoothing.circles 0) O).apply_symm_apply _) S
    refine ⟨ShiftedDotted.homMk ℚ f
      ((mem_homogeneous_iff_dottedEvalEquiv (O₀ := Smoothing.circles 0) (O := O) _ _).2
        fun S hS => ?_),
      funext fun ℓ => (hfv _).trans (congrArg v (B.symm_apply_apply ℓ))⟩
    rw [hfv] at hS
    have h := (hdeg _).1 (hv _ hS)
    rwa [show labelState Q s (B.symm S) = S from B.apply_symm_apply S] at h

/-- On an edge the composition with the cobordism is the edge map of Khovanov. -/
theorem stateEval_comp {j : ℤ} {s : Q.State} {c : Q.Crossing} (hc : s c = false)
    (g : stateObj Q s ⟶ stateObj Q (Function.update s c true))
    (hg : g.hom = Cob3Dotl.homMk ℚ
      (DottedCobordism.ofCobordism (stateCobordism Q s (Function.update s c true))))
    (f : ShiftedDotted.emptyShifted ℚ j ⟶ stateObj Q s)
    (ℓ' : Q.Circle (Function.update s c true) → Bool) :
    stateEval Q j (Function.update s c true) (f ≫ g) ℓ' =
      ∑ ℓ : Q.Circle s → Bool, stateEval Q j s f ℓ *
        (KhovanovB.edgeIncidence KhovanovB.mulCoeff KhovanovB.comulCoeff Q c ⟨s, ℓ⟩
          ⟨Function.update s c true, ℓ'⟩ : ℚ) := by
  show dottedEval ℚ (Smoothing.circles 0) _ (f.hom ≫ g.hom) _ = _
  rw [hg]
  refine ((congrFun (dottedEval_comp (R := ℚ) f.hom _) _).trans
    (dottedFunctor_map_homMk_ofCobordism _ _ _ _)).trans ?_
  refine (Fintype.sum_bijective _ (labelState_bijective Q s) _ _ fun ℓ => ?_).symm
  rw [edgeIncidence_update Q hc, ← khovanovEntry_stateCobordism_update Q hc rfl]
  rfl

/-- The coordinates of the image under the field theory of a multiple of a morphism. -/
theorem stateEval_map_zsmul (j : ℤ) {s t : Q.State} (n : ℤ) (g : stateObj Q s ⟶ stateObj Q t)
    (f : ShiftedDotted.emptyShifted ℚ j ⟶ stateObj Q s) :
    stateEval Q j t (((ShiftedDotted.tqftPart ℚ ⋙ GradedObject.eval j).map (n • g)).hom f) =
      n • stateEval Q j t (f ≫ g) := by
  rw [← map_zsmul]
  exact congrArg (stateEval Q j t) (Preadditive.comp_zsmul f g n)

/-- On an edge Khovanov's differential is the signed composition with the cobordism. -/
theorem sum_stateEval_mul_differential {j : ℤ} {s : Q.State} {c : Q.Crossing} (hc : s c = false)
    (g : stateObj Q s ⟶ stateObj Q (Function.update s c true))
    (hg : g.hom = Cob3Dotl.homMk ℚ
      (DottedCobordism.ofCobordism (stateCobordism Q s (Function.update s c true))))
    (f : ShiftedDotted.emptyShifted ℚ j ⟶ stateObj Q s)
    (ℓ' : Q.Circle (Function.update s c true) → Bool) :
    ∑ ℓ, stateEval Q j s f ℓ * ((∑ c' : Q.Crossing, KhovanovB.edgeSign s c' *
        KhovanovB.edgeIncidence KhovanovB.mulCoeff KhovanovB.comulCoeff Q c' ⟨s, ℓ⟩
          ⟨Function.update s c true, ℓ'⟩ : ℤ) : ℚ) =
      (KhovanovB.edgeSign s c • stateEval Q j (Function.update s c true) (f ≫ g)) ℓ' := by
  rw [Pi.smul_apply, stateEval_comp Q hc g hg, zsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Finset.sum_eq_single c]
  · push_cast
    ring
  · intro c' _ hc'
    refine mul_eq_zero_of_right _ (if_neg fun hh => ?_)
    have h1 := congrFun hh.2.1 c'
    have h2 := hh.1
    simp [Function.update_of_ne hc'] at h1
    exact Bool.false_ne_true ((show s c' = false from h2).symm.trans h1)
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The Koszul sign of an edge is the sign of Khovanov's cube. -/
theorem operationSign_eq_edgeSign (s : Q.State) (c : Q.Crossing) (r : Q.Crossing → ℤ)
    (hr : ∀ l, r l = if s l then 1 else 0) : operationSign r c = KhovanovB.edgeSign s c := by
  unfold operationSign KhovanovB.edgeSign
  rw [Finset.sum_congr rfl fun l _ => hr l, Finset.sum_boole, Int.natAbs_natCast,
    Finset.filter_filter]

/-- Changing a crossing to one raises the number of ones by one. -/
theorem card_ones_update {s : Q.State} {c : Q.Crossing} (hc : s c = false) :
    ((Finset.univ.filter fun l => Function.update s c true l = true).card : ℤ) =
      ((Finset.univ.filter fun l => s l = true).card : ℤ) + 1 := by
  have h : (Finset.univ.filter fun l => Function.update s c true l = true) =
      insert c (Finset.univ.filter fun l => s l = true) := by
    ext l
    by_cases hl : l = c
    · subst hl
      simp
    · simp [hl]
  rw [h, Finset.card_insert_of_notMem (by simp [hc])]
  push_cast
  ring

/-- A complex of formal sums whose summands are the smoothings of the states, in the degree of
their numbers of ones, with the signed cobordisms as its entries, has in degree `j` of the field
theory the homology of Khovanov's bracket. -/
theorem nonempty_homology_linearEquiv_of_entries
    (K : CochainComplex (Mat_ (ShiftedDotted ℚ 0)) ℤ)
    (e : ∀ k, {s : Q.State // ((Finset.univ.filter fun c => s c = true).card : ℤ) = k} ≃
      (K.X k).ι)
    (hY : ∀ k s hs, (K.X k).X (e k ⟨s, hs⟩) = stateObj Q s)
    (hzero : ∀ (s t : Q.State) (ht : ((Finset.univ.filter fun c => t c = true).card : ℤ) =
        ((Finset.univ.filter fun c => s c = true).card : ℤ) + 1),
      (∀ c, s c = false → t ≠ Function.update s c true) →
      eqToHom (hY _ s rfl).symm ≫ K.d _ _ (e _ ⟨s, rfl⟩) (e _ ⟨t, ht⟩) ≫
        eqToHom (hY _ t ht) = 0)
    (hedge : ∀ (s : Q.State) (c : Q.Crossing) (hc : s c = false),
      ∃ g : stateObj Q s ⟶ stateObj Q (Function.update s c true),
        g.hom = Cob3Dotl.homMk ℚ
          (DottedCobordism.ofCobordism (stateCobordism Q s (Function.update s c true))) ∧
        eqToHom (hY _ s rfl).symm ≫
          K.d _ _ (e _ ⟨s, rfl⟩) (e _ ⟨_, card_ones_update Q hc⟩) ≫
          eqToHom (hY _ _ (card_ones_update Q hc)) = KhovanovB.edgeSign s c • g)
    (i j : ℤ) :
    Nonempty ((((Mat_.lift (ShiftedDotted.tqftPart ℚ ⋙ GradedObject.eval j)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K).homology i ≃ₗ[ℚ] KhovanovB.bracketHomology ℚ Q i j) := by
  classical
  let G := (ShiftedDotted.tqftPart ℚ ⋙ GradedObject.eval j)
  let S := liftSplitting G K Q.State _ e (stateObj Q) hY
  let ev : ∀ s, S.obj s →ₗ[ℚ] ((Q.Circle s → Bool) → ℚ) := fun s => stateEval Q j s
  let Φ : (∀ s, S.obj s) →ₗ[ℚ] (KhovanovB.EnhancedState Q → ℚ) :=
    LinearMap.pi fun y => (LinearMap.proj y.label).comp
      ((ev y.state).comp (LinearMap.proj y.state))
  have hinj : Function.Injective Φ := fun x x' hxx => funext fun s =>
    stateEval_injective Q j s (funext fun ℓ => congrFun hxx ⟨s, ℓ⟩)
  have himage : ∀ k, (S.piece k).map Φ = KhovanovB.bracketPiece ℚ Q k j := by
    intro k
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩ y hy
      refine ⟨?_, (mem_range_stateEval Q j y.state _).1 ⟨x y.state, rfl⟩ y.label hy⟩
      by_contra hk
      exact hy (show ev y.state (x y.state) y.label = 0 by rw [hx y.state hk, map_zero]; rfl)
    · intro hv
      choose x hx using fun s : Q.State =>
        LinearMap.mem_range.1 ((mem_range_stateEval Q j s fun ℓ => v ⟨s, ℓ⟩).2
          fun ℓ hℓ => (hv _ hℓ).2)
      refine ⟨x, fun s hs => stateEval_injective Q j s ?_, funext fun y => congrFun (hx _) _⟩
      refine (hx s).trans ((funext fun ℓ => ?_).trans (map_zero (ev s)).symm)
      by_contra hne
      exact hs (hv _ hne).1
  have hmat0 : ∀ s t : Q.State, (∀ c, s c = false → t ≠ Function.update s c true) →
      S.mat s t = 0 := by
    intro s t hst
    by_cases ht : S.deg t = S.deg s + 1
    · exact (liftSplitting_mat G K Q.State _ e (stateObj Q) hY s t ht).trans
        ((congrArg G.map (hzero s t ht hst)).trans (G.map_zero _ _))
    · exact S.mat_eq_zero ht
  have hcomm : ∀ x, KhovanovB.differential ℚ Q (Φ x) = Φ (S.total x) := by
    intro x
    funext y
    obtain ⟨t, ℓ'⟩ := y
    show _ = ev t (S.total x t) ℓ'
    rw [Splitting.total_apply, map_sum, Finset.sum_apply]
    show ∑ z, Φ x z * _ = _
    rw [← (KhovanovB.EnhancedState.equivSigma Q).symm.sum_comp, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun s _ => ?_
    show ∑ ℓ, ev s (x s) ℓ * ((∑ c : Q.Crossing, KhovanovB.edgeSign s c *
      KhovanovB.edgeIncidence KhovanovB.mulCoeff KhovanovB.comulCoeff Q c ⟨s, ℓ⟩ ⟨t, ℓ'⟩ : ℤ) : ℚ)
        = _
    by_cases hst : ∃ c, s c = false ∧ t = Function.update s c true
    · obtain ⟨c, hc, rfl⟩ := hst
      obtain ⟨g, hg, hd⟩ := hedge s c hc
      have hmat := (liftSplitting_mat G K Q.State _ e (stateObj Q) hY s _
        (card_ones_update Q hc)).trans (congrArg G.map hd)
      refine (sum_stateEval_mul_differential Q hc g hg (x s) ℓ').trans ?_
      exact congrFun ((stateEval_map_zsmul Q j _ g (x s)).symm.trans
        (congrArg (fun φ => ev (Function.update s c true) (φ.hom (x s))) hmat.symm)) ℓ'
    · simp only [not_exists, not_and] at hst
      rw [hmat0 s t fun c hc => hst c hc]
      have hM : ∀ ℓ, (∑ c : Q.Crossing, KhovanovB.edgeSign s c *
          KhovanovB.edgeIncidence KhovanovB.mulCoeff KhovanovB.comulCoeff Q c ⟨s, ℓ⟩ ⟨t, ℓ'⟩) =
          0 := fun ℓ => Finset.sum_eq_zero fun c _ =>
        mul_eq_zero_of_right _ (if_neg fun hh => hst c hh.1 hh.2.1)
      simp only [hM, Int.cast_zero, mul_zero, Finset.sum_const_zero]
      exact (congrFun (map_zero (ev t)) ℓ').symm
  obtain ⟨φ⟩ := Submodule.nonempty_subquotient_linearEquiv_of_injective
    (KhovanovB.differential ℚ Q) S.total Φ hinj hcomm (S.piece i) (S.piece (i - 1))
  rw [himage, himage] at φ
  exact ⟨(S.homologyEquiv i).trans φ⟩

/-- **Khovanov's bracket from the complexes of the crossings.**  The complexes of the crossings
of a code, composed along its arcs, have in the part of quantum degree `j` of the field theory
the homology of Khovanov's bracket in degree `j`, with rational coefficients. -/
theorem nonempty_homology_boundedAboveOperation_linearEquiv (h : (ofPD Q).IsDrawable)
    (hΩ : ∀ c : Fin Q.numCrossings, boundedAbove (crossingBracket ℚ (Q.oddOver c))) (i j : ℤ) :
    Nonempty ((((Mat_.lift (ShiftedDotted.tqftPart ℚ ⋙ GradedObject.eval j)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (boundedAboveOperation ((ofPD Q).shiftedDotOp h)
          (isSlotAdditive_shiftedDotOp ℚ _ h) (Or.inl rfl)
          (fun c => crossingBracket ℚ (Q.oddOver c)) hΩ)).homology i ≃ₗ[ℚ]
      KhovanovB.bracketHomology ℚ Q i j) := by
  classical
  let F := (ofPD Q).shiftedDotOp (R := ℚ) h
  let Ω : Fin Q.numCrossings → CochainComplex (Mat_ (ShiftedDotted ℚ 4)) ℤ :=
    fun c => crossingBracket ℚ (Q.oddOver c)
  let K := boundedAboveOperation F (isSlotAdditive_shiftedDotOp ℚ _ h) (Or.inl rfl) Ω hΩ
  choose w E hbij hdeg hsaddle hzero using
    fun c : Fin Q.numCrossings => exists_crossingSummands ℚ (Q.oddOver c)
  let ones : Q.State → ℤ := fun s => ((Finset.univ.filter fun c => s c = true).card : ℤ)
  have hones : ∀ s : Q.State, ∑ c, ((w c (s c)).1 : ℤ) = ones s := fun s => by
    rw [Finset.sum_congr rfl fun c _ => hdeg c (s c)]
    exact Finset.sum_boole _ _
  let all : Q.State ≃ ∀ c, ComplexSummand (Ω c) :=
    Equiv.piCongrRight fun c => Equiv.ofBijective (w c) (hbij c)
  let e : ∀ k, {s : Q.State // ones s = k} ≃ (K.X k).ι := fun k =>
    all.subtypeEquiv fun s => by
      rw [← hones s]
      exact Iff.rfl
  have hY : ∀ k s hs, (K.X k).X (e k ⟨s, hs⟩) = stateObj Q s := fun k s hs =>
    congrArg F.obj (funext fun c => E c (s c))
  have hentry : ∀ (s t : Q.State) (ht : ones t = ones s + 1),
      K.d (ones s) (ones s + 1) (e _ ⟨s, rfl⟩) (e _ ⟨t, ht⟩) =
        aboveEntry F Ω (fun c => w c (s c)) (fun c => w c (t c)) := fun s t ht =>
    congrFun (congrFun (show K.d (ones s) (ones s + 1) = aboveD F Ω hΩ (ones s) (ones s + 1) from
      if_pos rfl) _) _
  refine nonempty_homology_linearEquiv_of_entries Q K e hY (fun s t ht hst => ?_)
    (fun s c hc => ?_) i j
  · rw [show K.d _ _ (e _ ⟨s, rfl⟩) (e _ ⟨t, ht⟩) = 0 from
      (hentry s t ht).trans (aboveEntry_eq_zero (ofPD Q) h hbij hzero hst), Limits.zero_comp,
      Limits.comp_zero]
  · obtain ⟨g, hg, hd⟩ := exists_hom_aboveEntry (ofPD Q) h E hbij hsaddle hc rfl
    rw [operationSign_eq_edgeSign Q s c _ fun l => hdeg l (s l)] at hd
    exact ⟨g, hg, (congrArg (fun φ => eqToHom (hY _ s rfl).symm ≫ φ ≫
      eqToHom (hY _ _ (card_ones_update Q hc))) (hentry s _ (card_ones_update Q hc))).trans hd⟩

end ArcDiagram

end

end BarNatan
