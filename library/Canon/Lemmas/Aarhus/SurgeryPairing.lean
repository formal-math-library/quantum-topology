/-
The pairing of a series without struts against wheels and the exponential of the strut.
-/
import Canon.Aarhus.SeriesPairing
import Canon.Lemmas.Jacobi.GaussianParts.InnerGlue
import Canon.Lemmas.Jacobi.GaussianParts.SurgeryGlue
import Canon.Lemmas.Jacobi.GlueLegCount
import Canon.Lemmas.Jacobi.WheelingExp
import Canon.Lemmas.Jacobi.WheelsPairing.Lens

/-!
# The surgery pairing as a gluing through struts

In each degree finitely many terms of a series without struts contribute to its pairing with a
series of wheels and the exponential of the strut. Each of them is glued with the series of wheels
at another colour and with itself through struts.

## Main results

* `Aarhus.component_seriesPairing_strutExponential`: the identity.
* `Aarhus.exists_surgerySeries`: the series of wheels of the surgery pairing.
-/

noncomputable section

namespace Aarhus

open Jacobi Jacobi.GaussianParts GradedCompletion

/-- The class of the strut. -/
theorem cls_strut :
    FullOpenSpace.cls ℂ SmallDiagram.strut.graph = FullOpenSpace.of ℂ 0 2 OpenGraph.strut := by
  have : IsEmpty SmallDiagram.strut.V := inferInstanceAs (IsEmpty Empty)
  rw [FullOpenSpace.cls_eq_of _ (Equiv.equivOfIsEmpty _ (Fin 0))
    (show SmallDiagram.strut.L ≃ Fin 2 from Equiv.refl (Fin 2))]
  congr 1
  apply Diagram.ext
  rintro (⟨v, -⟩ | l)
  · exact v.elim0
  · fin_cases l <;> rfl

/-- The terms of the exponential of a strut. -/
theorem component_strutExponential (c : ℂ) (s : ℕ) :
    component (FullOpenSpace.degreePart ℂ) s (strutExponential c) =
      (c ^ s / (s.factorial : ℂ)) • FullOpenSpace.of ℂ 0 2 OpenGraph.strut ^ s := by
  rw [strutExponential, component_exp_ofHomogeneous_one]
  dsimp only
  rw [cls_strut]
  rw [smul_pow, smul_smul, map_inv₀, map_natCast, inv_mul_eq_div]

/-- The terms with trivalent vertices `2 n` of the inner product of an open diagram without
struts, of degree `e`, with wheels and struts are few. -/
theorem vertexProj_innerProduct_mul_strut_eq_zero {C : TangleDiagram Unit}
    (hC : C.graph.LegsOnVertices) {i : ℕ} {g : OpenSpace ℂ} (hg : g ∈ OpenSpace.wheelsSpan ℂ i)
    {s n : ℕ} (h : 2 * n < i ∨ 4 * n < C.degree ∨ 4 * n < s) :
    Space.vertexProj ℂ Empty (2 * n) (FullOpenSpace.innerProduct ℂ (FullOpenSpace.cls ℂ C.graph)
      (FullOpenSpace.ofOpen ℂ g * FullOpenSpace.of ℂ 0 2 OpenGraph.strut ^ s)) = 0 := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨D, hD, hV, rfl⟩ := hg
    rw [FullOpenSpace.ofOpen_of, ← cls_strutEnds, FullOpenSpace.cls_mul_cls, innerProduct_cls,
      map_sum]
    refine Finset.sum_eq_zero fun φ _ => ?_
    rw [Space.contract_cls, map_smul, Space.relabelLegs_cls, map_smul]
    refine smul_eq_zero_of_right _ (Space.vertexProj_of_mem_ne ℂ ?_
      (Space.cls_mem_trivalentPart ℂ _))
    have hl := Fintype.card_congr φ
    have hle := hC.card_le
    have hdeg : (Fintype.card C.V + Fintype.card C.L) / 2 = C.degree := rfl
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at hl ⊢
    omega
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, add_mul, ha, hb, add_zero]
  | smul r a _ ha => simp only [map_smul, smul_mul_assoc, ha, smul_zero]

/-- A series at one colour, read among all open diagrams. -/
abbrev fullSeries
    (C : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk))) :
    FullOpenSpace.Completed ℂ :=
  GradedCompletion.map (FullOpenSpace.ofOpenAlgHom ℂ)
    (fun _ _ h => FullOpenSpace.ofOpen_mem_degreePart h) C

/-- Open diagrams without struts at a colour are combinations of open diagrams without struts. -/
theorem mem_span_legsOnVertices_of_atColour {e : ℕ} {y : OpenSpace ℂ}
    (hy : y ∈ TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk) e)
    (h : atColour ℂ (0 : Colour 1) y ∈ strutFreePart ℂ 1) :
    y ∈ Submodule.span ℂ {x | ∃ C : TangleDiagram Unit,
      C.graph.LegsOnVertices ∧ C.degree = e ∧ x = TangleSpace.of ℂ _ C} := by
  have hr : Function.IsPartialInv (fun _ : Colour 1 => ())
      (fun _ : Unit => some (0 : Colour 1)) :=
    fun a b => ⟨fun _ => rfl, fun _ => congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩
  set back := TangleSpace.embedSites ℂ (colourKinds 1) (fun _ : Unit => SiteKind.asterisk) hr
    (fun c => (colourKinds_eq 1 c).symm) with hback
  have hid : ∀ z : OpenSpace ℂ, back (atColour ℂ (0 : Colour 1) z) = z := fun z => by
    refine LinearMap.congr_fun (f := back.comp (atColour ℂ (0 : Colour 1)).toLinearMap)
      (g := LinearMap.id) (TangleSpace.hom_ext fun D => ?_) z
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, atColour_eq_embedSites,
      TangleSpace.embedSites_of, hback, TangleSpace.embedSites_of, LinearMap.id_apply]
    refine congrArg (TangleSpace.of ℂ _) (TangleDiagram.mk_legs_congr _ (funext fun u => ?_) ..)
    cases u
    exact TangleDiagram.embedSites_legs_apply D
      (TangleSpace.isPartialInv_const_unit (0 : Colour 1)) ()
  have key : ∀ x ∈ strutlessDegreePart ℂ 1 0 e,
      back x ∈ Submodule.span ℂ {z | ∃ C : TangleDiagram Unit,
        C.graph.LegsOnVertices ∧ C.degree = e ∧ z = TangleSpace.of ℂ _ C} := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨D, hD, -, hd, rfl⟩ := hx
      exact Submodule.subset_span ⟨D.embedSites hr, hD, hd, TangleSpace.embedSites_of ..⟩
    | zero => simp
    | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | smul r u _ hu => rw [map_smul]; exact Submodule.smul_mem _ r hu
  rw [← hid y]
  exact key _ (mem_strutlessDegreePart h (atColour_mem_degreePart 0 _ _ hy))

/-- The terms of a series read among all open diagrams. -/
theorem component_fullSeries
    (C : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk))) (e : ℕ) :
    component (FullOpenSpace.degreePart ℂ) e (fullSeries C) =
      FullOpenSpace.ofOpen ℂ (component _ e C) :=
  GradedCompletion.component_map _ _ e C

variable {C G : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk))}
  (hC : ∀ e, atColour ℂ (0 : Colour 1) (component _ e C) ∈ strutFreePart ℂ 1)
  (hG : ∀ i, component _ i G ∈ OpenSpace.wheelsSpan ℂ i) (c : ℂ) (n : ℕ)

include hC hG in
/-- The terms of the pairing outside a box vanish. -/
theorem vertexProj_innerProduct_component_eq_zero {e i s : ℕ}
    (h : 2 * n < i ∨ 4 * n < e ∨ 4 * n < s) :
    Space.vertexProj ℂ Empty (2 * n) (FullOpenSpace.innerProduct ℂ
      (component (FullOpenSpace.degreePart ℂ) e (fullSeries C))
      (component (FullOpenSpace.degreePart ℂ) i (fullSeries G) *
        component (FullOpenSpace.degreePart ℂ) s (strutExponential c))) = 0 := by
  simp only [component_fullSeries, component_strutExponential, mul_smul_comm, map_smul]
  refine smul_eq_zero_of_right _ ?_
  have := mem_span_legsOnVertices_of_atColour (component_mem e C) (hC e)
  generalize component (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk) e C = y
    at this ⊢
  induction this using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, hd, rfl⟩ := hx
    rw [FullOpenSpace.ofOpen_of]
    exact vertexProj_innerProduct_mul_strut_eq_zero hD (hG i) (by omega)
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, add_zero]
  | smul r a _ ha => simp only [map_smul, LinearMap.smul_apply, ha, smul_zero]

include hC hG in
/-- **The pairing against wheels and the exponential of the strut** glues each term of the first
series with the series of wheels and with itself. -/
theorem component_seriesPairing_strutExponential :
    component (Space.degreePart ℂ) n
        (seriesPairing (fullSeries C) (fullSeries G * strutExponential c)) =
      ∑ e ∈ Finset.range (4 * n + 1), component (Space.degreePart ℂ) n
        (glueSeries (strutPairing (surgeryWeights (-2 * c)))
          (GradedCompletion.map (atColour ℂ (1 : Colour 2)) (atColour_mem_degreePart 1) G)
          (atColour ℂ (0 : Colour 2) (component _ e C))) := by
  set V : ℕ → ℕ × ℕ → Space ℂ Empty := fun e z => Space.vertexProj ℂ Empty (2 * n)
    (FullOpenSpace.innerProduct ℂ (component (FullOpenSpace.degreePart ℂ) e (fullSeries C))
      (component (FullOpenSpace.degreePart ℂ) z.1 (fullSeries G) *
        component (FullOpenSpace.degreePart ℂ) z.2 (strutExponential c))) with hV
  have hV0 : ∀ e z, (2 * n < z.1 ∨ 4 * n < e ∨ 4 * n < z.2) → V e z = 0 := fun e z h =>
    vertexProj_innerProduct_component_eq_zero hC hG c n h
  have hL : component (Space.degreePart ℂ) n
        (seriesPairing (fullSeries C) (fullSeries G * strutExponential c)) =
      ∑ e ∈ Finset.range (4 * n + 1), ∑ i ∈ Finset.range (2 * n + 1),
        ∑ s ∈ Finset.range (4 * n + 1), V e (i, s) := by
    have hterm : ∀ e j, Space.vertexProj ℂ Empty (2 * n) (FullOpenSpace.innerProduct ℂ
        (component (FullOpenSpace.degreePart ℂ) e (fullSeries C))
        (component (FullOpenSpace.degreePart ℂ) j (fullSeries G * strutExponential c))) =
        ∑ z ∈ Finset.antidiagonal j, V e z := fun e j => by
      rw [component_mul, map_sum, map_sum]
    have hs : (Function.support fun d : ℕ × ℕ => Space.vertexProj ℂ Empty (2 * n)
        (FullOpenSpace.innerProduct ℂ (component (FullOpenSpace.degreePart ℂ) d.1 (fullSeries C))
          (component (FullOpenSpace.degreePart ℂ) d.2 (fullSeries G * strutExponential c)))) ⊆
        ((Finset.range (4 * n + 1) ×ˢ Finset.range (6 * n + 1) : Finset (ℕ × ℕ)) :
          Set (ℕ × ℕ)) := by
      intro d hd
      by_contra hout
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio] at hout
      refine hd ((hterm d.1 d.2).trans (Finset.sum_eq_zero fun z hz => hV0 _ _ ?_))
      rw [Finset.mem_antidiagonal] at hz
      omega
    conv_lhs => simp only [seriesPairing, component_apply, PowerSeries.coeff_mk]
    refine (finsum_eq_sum_of_support_subset _ hs).trans ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [hterm]
    rw [GradedCompletion.sum_range_sum_antidiagonal_eq_sum_range_sum_range (6 * n) (V e)
      fun z hz => hV0 _ _ (by omega)]
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_).symm.trans
      (Finset.sum_congr rfl fun i _ =>
        (Finset.sum_subset (Finset.range_mono (by omega)) fun s _ hs' => ?_).symm)
    · exact Finset.sum_eq_zero fun s _ => hV0 _ _ (Or.inl (by
        simp only [Finset.mem_range] at hi; omega))
    · exact hV0 _ _ (Or.inr (Or.inr (by simp only [Finset.mem_range] at hs'; omega)))
  rw [hL]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [component_glueSeries]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [component_map]
  simp only [hV, component_fullSeries, component_strutExponential, mul_smul_comm, map_smul]
  have hspan := mem_span_legsOnVertices_of_atColour (component_mem e C) (hC e)
  generalize component (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk) e C = y
    at hspan ⊢
  induction hspan using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, hd, rfl⟩ := hx
    have hdeg : (Fintype.card D.V + Fintype.card D.L) / 2 = e := hd
    rw [Finset.mem_range] at he
    rw [strutPairing_two_colours (isSymm_surgeryWeights _) rfl rfl (hG i) hD (N := 4 * n + 1)
      (by omega), map_sum, FullOpenSpace.ofOpen_of]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul]
    congr 2
    simp [surgeryWeights]
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [map_add, LinearMap.add_apply, smul_add, Finset.sum_add_distrib, mul_add, ha, hb]
  | smul r a _ ha =>
    simp only [map_smul, LinearMap.smul_apply, smul_comm _ r, ← Finset.smul_sum, mul_smul_comm, ha]

omit C G in
/-- Open diagrams of degree above four times the degree of the value contribute nothing. -/
theorem component_glueSeries_atColour_eq_zero {A : Matrix (Colour 2) (Colour 2) ℂ}
    {H : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds 2))} {S : Set (Colour 2)}
    (hH : ∀ d, component _ d H ∈ strutlessPart ℂ S d) {e a : ℕ} (h : 4 * a < e) {y : OpenSpace ℂ}
    (hy : y ∈ TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk) e)
    (hs : atColour ℂ (0 : Colour 1) y ∈ strutFreePart ℂ 1) :
    component (Space.degreePart ℂ) a
      (glueSeries (strutPairing A) H (atColour ℂ (0 : Colour 2) y)) = 0 := by
  have hspan := mem_span_legsOnVertices_of_atColour hy hs
  clear hy hs
  induction hspan using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, hd, rfl⟩ := hx
    have hdeg : (Fintype.card D.V + Fintype.card D.L) / 2 = e := hd
    have hle := hD.card_le
    rw [component_glueSeries_of_mem A hH
      (atColour_mem_strutlessPart 0 (Submodule.subset_span ⟨D, hD, rfl, rfl⟩)),
      if_neg (by omega)]
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, map_add, map_add, hu, hv, add_zero]
  | smul r u _ hu => rw [map_smul, map_smul, map_smul, hu, smul_zero]

omit C G in
/-- The wheels element scaled by `(-p)⁻¹` is that scaled by `p⁻¹`. -/
theorem scaledWheelsColour_neg {q : ℕ} (s : ℂ) (c : Colour q) :
    scaledWheelsColour (-s) c = scaledWheelsColour s c := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_scaledWheelsColour, component_scaledWheelsColour]
  rcases Nat.even_or_odd d with h | h
  · rw [h.neg_pow]
  · obtain ⟨P, hP, -, -, hPd⟩ := exists_wheelsElement_eq_exp ℂ
    rw [component_wheelsColour, hP, component_exp_eq_zero_of_odd _ (fun m hm => by
      rw [hPd, modifiedBernoulli_of_odd hm, map_zero, zero_smul]) h]
    simp

omit C G in
/-- **The series of wheels of the surgery pairing** at a colour and among all open diagrams. -/
theorem exists_surgerySeries (p : ℕ) (t : ℂ) (ht : t = (p : ℂ)⁻¹ ∨ t = -(p : ℂ)⁻¹) :
    ∃ G : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk)),
      (∀ i, component _ i G ∈ OpenSpace.wheelsSpan ℂ i) ∧
        GradedCompletion.map (atColour ℂ (1 : Colour 2)) (atColour_mem_degreePart 1) G =
          surgeryWheels t ∧
        fullSeries G = GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ) * scaledWheels p := by
  obtain ⟨P, hP, hP0, -, hPd⟩ := exists_wheelsElement_eq_exp ℂ
  set S : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk)) :=
    GradedCompletion.mk _ fun d => ⟨(p : ℂ)⁻¹ ^ d • component _ d (wheelsElement ℂ),
      Submodule.smul_mem _ _ (component_mem d _)⟩
  have hS : ∀ d, component _ d S = (p : ℂ)⁻¹ ^ d • component _ d (wheelsElement ℂ) := fun d =>
    component_mk _ d
  refine ⟨GradedCompletion.exp (-P) * S, fun i => ?_, ?_, ?_⟩
  · rw [component_mul]
    refine Submodule.sum_mem _ fun z hz => ?_
    rw [← Finset.mem_antidiagonal.mp hz]
    refine SetLike.GradedMul.mul_mem (component_exp_mem (𝒮 := OpenSpace.wheelsSpan ℂ) _
      (fun m => ?_) z.1) ?_
    · rw [show component _ m (-P) = -component _ m P from LinearMap.map_neg _ P, hPd]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨wheelDiagram m, wheelDiagram_legsOnVertices m, Fintype.card_fin m, rfl⟩))
    · rw [hS]
      exact Submodule.smul_mem _ _ (OpenSpace.component_wheelsElement_mem_wheelsSpan ℂ z.2)
  · rw [map_mul, surgeryWheels]
    congr 1
    · refine eq_invWheelsColour ?_
      rw [← map_atColour_wheelsElement, ← map_mul, hP, exp_mul_exp_neg hP0, map_one]
    · have : scaledWheelsColour t (1 : Colour 2) = scaledWheelsColour (p : ℂ)⁻¹ 1 := by
        rcases ht with rfl | rfl
        · rfl
        · exact scaledWheelsColour_neg _ _
      rw [this]
      refine GradedCompletion.ext fun d => ?_
      rw [GradedCompletion.component_map, hS, map_smul, component_scaledWheelsColour,
        component_wheelsColour, union_one_eq_atColour]
  · refine (map_mul _ _ _).trans (congrArg₂ (· * ·) ?_ ?_)
    · refine (GradedCompletion.map_exp _ _ _).trans (congrArg GradedCompletion.exp ?_)
      refine GradedCompletion.ext fun d => (GradedCompletion.component_map _ _ _ _).trans ?_
      rw [show component _ d (-P) = -component _ d P from LinearMap.map_neg _ P, hPd, map_neg,
        map_smul, FullOpenSpace.ofOpenAlgHom_apply, FullOpenSpace.ofOpen_wheel,
        ← FullOpenSpace.component_wheelSeries]
      exact (LinearMap.map_neg _ _).symm
    · refine GradedCompletion.ext fun d => (GradedCompletion.component_map _ _ _ _).trans ?_
      rw [hS, map_smul, FullOpenSpace.ofOpenAlgHom_apply,
        FullOpenSpace.ofOpen_component_wheelsElement]
      exact (component_scaledWheels p d).symm

end Aarhus

end
