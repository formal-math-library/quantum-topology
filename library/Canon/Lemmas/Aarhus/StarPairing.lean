import Canon.Lemmas.Aarhus.ForestPairing
import Canon.Lemmas.Aarhus.SeriesPairingValues
import Canon.Lemmas.Aarhus.SurgeryPairing
import Canon.Lemmas.Jacobi.WheelsPairing.RankOne

/-!
# The pairing of a star as a pairing with the exponential of one strut

For weights that are of rank one up to their values on the diagonal, the pairing of the wheels
elements of a star is an exponential of `θ` times the pairing of a product of scaled wheels with
the exponential of one strut.

## Main results

* `Aarhus.seriesPairing_wheels_wheels`: the pairing of two wheels elements.
* `Aarhus.pairingSeries_star`: the pairing of a star.
-/

noncomputable section

namespace Aarhus

open Jacobi Jacobi.GaussianParts GradedCompletion Matrix

/-- **The pairing of `Ω` with itself** is the pairing of two wheels elements with weight one. -/
theorem seriesPairing_wheels_wheels :
    seriesPairing (FullOpenSpace.wheels ℂ) (FullOpenSpace.wheels ℂ) = wheelsPairing ℂ 1 := by
  refine GradedCompletion.ext fun n => ?_
  have hΩ := FullOpenSpace.component_wheels_mem ℂ
  rw [component_seriesPairing hΩ (fun d => wheelsPart_le_leggyPart d (hΩ d)),
    component_wheelsPairing, Finset.sum_eq_single n
      (fun i _ hi => by rw [(innerProduct_wheelsPart (hΩ i) (hΩ n)).1 hi, map_zero])
      (fun h => absurd (Finset.mem_range.mpr (by omega)) h),
    FullOpenSpace.innerProduct_eq_closedPart_diffOp (hΩ n) (hΩ n),
    Space.vertexProj_of_mem ℂ _ (FullOpenSpace.closedPart_diffOp_mem (hΩ n) (hΩ n))]
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_pow, one_pow, one_smul]
    rfl
  · rw [FullOpenSpace.wheelsNorm_of_odd ℂ h, smul_zero, FullOpenSpace.component_wheels_of_odd ℂ h,
      map_zero, map_zero]

/-- The pairing of wheels at one colour is the pairing with the exponential of the strut. -/
theorem pairingSeries_atColour {q : ℕ} (A : Matrix (Colour q) (Colour q) ℂ) (c : Colour q) {t : ℂ}
    (ht : -2 * t = A c c)
    {H : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk))}
    (hH : ∀ d, component _ d H ∈ OpenSpace.wheelsSpan ℂ d) :
    pairingSeries A (GradedCompletion.map (atColour ℂ c) (atColour_mem_degreePart c) H) =
      seriesPairing (fullSeries H) (strutExponential t) := by
  have hmap : ∀ d, component _ d
      (GradedCompletion.map (atColour ℂ c) (atColour_mem_degreePart c) H) ∈
        strutlessPart ℂ {c} d := fun d => by
    rw [component_map]
    exact atColour_mem_strutlessPart c (hH d)
  have hone : ∀ i, component (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk)) i 1 ∈
      OpenSpace.wheelsSpan ℂ i := fun i => by
    rw [component_one]
    split_ifs with h
    · subst h
      exact SetLike.GradedOne.one_mem
    · exact Submodule.zero_mem _
  have hfull : seriesPairing (fullSeries H) (strutExponential t) =
      seriesPairing (fullSeries H) (fullSeries 1 * strutExponential t) := by
    rw [fullSeries, fullSeries, map_one, one_mul]
  have hone' : ∀ d, component (TangleSpace.degreePart ℂ (colourKinds 2)) d 1 ∈
      strutlessPart ℂ {(1 : Colour 2)} d := fun d => by
    rw [component_one]
    split_ifs with h
    · exact h ▸ one_mem_strutlessPart _
    · exact Submodule.zero_mem _
  refine GradedCompletion.ext fun n => ?_
  rw [component_pairingSeries_of_mem A hmap, component_map, hfull,
    component_seriesPairing_strutExponential (fun e => strutlessPart_le_strutFreePart _ _
      (atColour_mem_strutlessPart 0 (hH e))) hone, map_one,
    Finset.sum_eq_single (2 * n) (fun e he hne => ?_)
      (fun h => absurd (Finset.mem_range.mpr (by omega)) h)]
  · rw [component_glueSeries_of_mem _ hone' (atColour_mem_strutlessPart 0 (hH _)),
      if_pos le_rfl, Nat.sub_self, component_zero_one, one_mul, ← recolourHom_atColour
        (fun _ : Colour 1 => c) 0, ← recolourHom_atColour (fun _ : Colour 1 => (0 : Colour 2)) 0,
      strutPairing_recolourHom, strutPairing_recolourHom]
    congr 2
    ext i j
    simp [surgeryWeights, ht]
  · rw [component_glueSeries_of_mem _ hone' (atColour_mem_strutlessPart 0 (hH e))]
    split_ifs with h
    · rw [component_one, if_neg (by omega), zero_mul, map_zero]
    · rfl

/-- **The series of wheels of a Seifert fibred space**, at a colour and among all open
diagrams. -/
theorem exists_seifertSeries {q n : ℕ} (c : Colour q) (p : Fin n → ℕ) :
    ∃ H : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk)),
      (∀ d, component _ d H ∈ OpenSpace.wheelsSpan ℂ d) ∧
        GradedCompletion.map (atColour ℂ c) (atColour_mem_degreePart c) H =
          (List.ofFn fun i => scaledWheelsColour (p i : ℂ)⁻¹ c).prod *
            signedWheels [c, c] (List.replicate n c) ∧
        fullSeries H = GradedCompletion.exp ((2 - (n : ℂ)) • FullOpenSpace.wheelSeries ℂ) *
          ∏ i, scaledWheels (p i) := by
  obtain ⟨P, hP, hP0, -, hPd⟩ := exists_wheelsElement_eq_exp ℂ
  set S : Fin n → GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk)) :=
    fun i => GradedCompletion.mk _ fun d => ⟨(p i : ℂ)⁻¹ ^ d • component _ d (wheelsElement ℂ),
      Submodule.smul_mem _ _ (component_mem d _)⟩
  have hS : ∀ i d, component _ d (S i) = (p i : ℂ)⁻¹ ^ d • component _ d (wheelsElement ℂ) :=
    fun i d => component_mk _ d
  have hE : wheelsElement ℂ * GradedCompletion.exp (-P) = 1 := by
    rw [hP]
    exact exp_mul_exp_neg hP0
  have hPm : ∀ m, component _ m (-P) ∈ OpenSpace.wheelsSpan ℂ m := fun m => by
    rw [show component _ m (-P) = -component _ m P from LinearMap.map_neg _ P, hPd]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨wheelDiagram m, wheelDiagram_legsOnVertices m, Fintype.card_fin m, rfl⟩))
  have hmul : ∀ X Y : GradedCompletion (TangleSpace.degreePart ℂ
      (fun _ : Unit => SiteKind.asterisk)),
      (∀ d, component _ d X ∈ OpenSpace.wheelsSpan ℂ d) →
      (∀ d, component _ d Y ∈ OpenSpace.wheelsSpan ℂ d) →
      ∀ d, component _ d (X * Y) ∈ OpenSpace.wheelsSpan ℂ d := fun X Y hX hY d => by
    rw [component_mul]
    refine Submodule.sum_mem _ fun x hx => ?_
    rw [← Finset.mem_antidiagonal.mp hx]
    exact SetLike.GradedMul.mul_mem (hX x.1) (hY x.2)
  have hlist : ∀ l : List (GradedCompletion (TangleSpace.degreePart ℂ
      (fun _ : Unit => SiteKind.asterisk))),
      (∀ X ∈ l, ∀ d, component _ d X ∈ OpenSpace.wheelsSpan ℂ d) →
      ∀ d, component _ d l.prod ∈ OpenSpace.wheelsSpan ℂ d := fun l hl => by
    induction l with
    | nil =>
      intro d
      rw [List.prod_nil, component_one]
      split_ifs with h
      · subst h
        exact SetLike.GradedOne.one_mem
      · exact Submodule.zero_mem _
    | cons X l ih =>
      rw [List.prod_cons]
      exact hmul _ _ (hl X List.mem_cons_self) (ih fun Y hY => hl Y (List.mem_cons_of_mem X hY))
  refine ⟨(List.ofFn S).prod * ([wheelsElement ℂ, wheelsElement ℂ].prod *
    (List.replicate n (GradedCompletion.exp (-P))).prod), ?_, ?_, ?_⟩
  · refine hmul _ _ (hlist _ fun X hX d => ?_) (hmul _ _ (hlist _ fun X hX d => ?_)
      (hlist _ fun X hX d => ?_))
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hX
      rw [hS]
      exact Submodule.smul_mem _ _ (OpenSpace.component_wheelsElement_mem_wheelsSpan ℂ d)
    · obtain rfl : X = wheelsElement ℂ := by simpa using hX
      exact OpenSpace.component_wheelsElement_mem_wheelsSpan ℂ d
    · rw [List.eq_of_mem_replicate hX]
      exact component_exp_mem (𝒮 := OpenSpace.wheelsSpan ℂ) _ hPm d
  · rw [map_mul, map_mul, map_list_prod, map_list_prod, map_list_prod, List.map_ofFn,
      signedWheels]
    simp only [List.map_cons, List.map_nil, List.map_replicate, map_atColour_wheelsElement]
    congr 3
    · funext i
      refine GradedCompletion.ext fun d => ?_
      rw [Function.comp_apply, component_map, hS, map_smul, component_scaledWheelsColour,
        component_wheelsColour, union_one_eq_atColour]
    · congr 1
      refine eq_invWheelsColour ?_
      rw [← map_atColour_wheelsElement, ← map_mul]
      rw [hE, map_one]
  · have hW0 := FullOpenSpace.component_zero_wheelSeries ℂ
    have hS' : fullSeries (List.ofFn S).prod = ∏ i, scaledWheels (p i) := by
      rw [fullSeries, map_list_prod, List.map_ofFn, List.prod_ofFn]
      refine Finset.prod_congr rfl fun i _ => ?_
      refine GradedCompletion.ext fun d => (component_map _ _ _ _).trans ?_
      rw [hS, map_smul, FullOpenSpace.ofOpenAlgHom_apply,
        FullOpenSpace.ofOpen_component_wheelsElement]
      exact (component_scaledWheels (p i) d).symm
    have hΩ : fullSeries (wheelsElement ℂ) = GradedCompletion.exp (FullOpenSpace.wheelSeries ℂ) :=
      GradedCompletion.ext fun d => by
        rw [component_fullSeries, FullOpenSpace.ofOpen_component_wheelsElement]
        rfl
    have hI : fullSeries (GradedCompletion.exp (-P)) =
        GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ) := by
      have h : fullSeries (wheelsElement ℂ) * fullSeries (GradedCompletion.exp (-P)) = 1 := by
        rw [fullSeries, fullSeries, ← map_mul, hE, map_one]
      rw [hΩ, mul_comm] at h
      exact left_inv_eq_right_inv h (exp_mul_exp_neg hW0)
    rw [fullSeries, map_mul, map_mul, map_list_prod _ [wheelsElement ℂ, wheelsElement ℂ],
      map_list_prod _ (List.replicate n _), List.map_replicate, List.prod_replicate]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    simp only [fullSeries] at hS' hΩ hI
    rw [hS', hΩ, hI, mul_comm]
    congr 1
    have h0n : component (FullOpenSpace.degreePart ℂ) 0 (-FullOpenSpace.wheelSeries ℂ) = 0 := by
      rw [map_neg, hW0, neg_zero]
    rw [← exp_nsmul h0n, ← exp_add hW0 hW0 (Commute.all _ _),
      ← exp_add (by rw [map_add, hW0, add_zero]) (by rw [map_nsmul, h0n, nsmul_zero])
        (Commute.all _ _)]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℂ]
    module

/-- The weights of a star, with the diagonal only at some colours. -/
abbrev starWeights {q : ℕ} (G : ℂ) (w d : Colour q → ℂ) (l : List (Colour q)) :
    Matrix (Colour q) (Colour q) ℂ :=
  G • vecMulVec w w + diagonal fun c => if c ∈ l then d c else 0

/-- The leaves of a star are moved to the centre one by one. -/
theorem pairingSeries_starWeights {q : ℕ} (G : ℂ) (w d : Colour q → ℂ) {c₀ : Colour q}
    (hw : w c₀ = 1) :
    ∀ (l : List (Colour q)), l.Nodup → c₀ ∉ l →
      ∀ C : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds q)),
        (∀ e, component _ e C ∈ strutlessPart ℂ {c₀} e) →
          pairingSeries (starWeights G w d l) ((l.map (wheelsColour ℂ)).prod * C) =
            thetaExp (-(l.map d).sum / 48) * pairingSeries (G • vecMulVec w w)
              ((l.map fun c => scaledWheelsColour (w c) c₀).prod * C) := by
  intro l
  induction l with
  | nil =>
    intro _ _ C _
    have h : starWeights G w d [] = G • vecMulVec w w := by
      ext i j
      simp [starWeights, diagonal]
    simp [h, thetaExp_zero]
  | cons a l ih =>
    intro hnd hc C hC
    obtain ⟨hal, hnd⟩ := List.nodup_cons.mp hnd
    obtain ⟨hca, hcl⟩ : c₀ ≠ a ∧ c₀ ∉ l := by simpa using hc
    set R := (l.map (wheelsColour ℂ)).prod * C
    have hR : ∀ e, component _ e R ∈ strutlessPart ℂ (insert c₀ {c | c ∈ l}) e :=
      component_mul_mem_strutlessPart
        (fun e => strutlessPart_mono (Set.subset_insert _ _) e
          (component_prod_wheelsColour_mem l e))
        (fun e => strutlessPart_mono (by simp) e (hC e))
    have haS : a ∉ (insert c₀ {c | c ∈ l} : Set (Colour q)) := by simp [Ne.symm hca, hal]
    have hsymm : ∀ l', (starWeights G w d l').IsSymm := fun l' =>
      Matrix.IsSymm.ext fun i j => by
        by_cases h : i = j
        · rw [h]
        · simp [starWeights, vecMulVec, diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h),
            mul_comm]
    have hC' : ∀ e, component _ e (scaledWheelsColour (w a) c₀ * C) ∈
        strutlessPart ℂ {c₀} e :=
      component_mul_mem_strutlessPart (component_scaledWheelsColour_mem _ _) hC
    simp only [List.map_cons, List.prod_cons, List.sum_cons, mul_assoc]
    rw [pairingSeries_wheelsColour_mul_self (δ := d a) (hsymm _) (hsymm l) ?_ ?_ haS hR
        (thetaExp (-d a / 48)) (component_thetaExp_neg_div (d a)),
      pairingSeries_wheelsColour_mul_of_row (hsymm l) (w := c₀) (r := w a) ?_ haS hR,
      ← mul_assoc (scaledWheelsColour (w a) c₀), (commute_coloured (scaledWheelsColour (w a) c₀)
        (l.map (wheelsColour ℂ)).prod).eq, mul_assoc, ih hnd hcl _ hC', ← mul_assoc,
      ← thetaExp_add, ← mul_assoc (l.map fun c => scaledWheelsColour (w c) c₀).prod,
      (commute_coloured (l.map fun c => scaledWheelsColour (w c) c₀).prod
        (scaledWheelsColour (w a) c₀)).eq, mul_assoc]
    · congr 2
      ring
    · intro c
      simp [starWeights, vecMulVec, diagonal_apply, hw, hcl, hal]
      ring
    · simp [starWeights, hal]
    · intro c c' h
      by_cases hcc : c = c'
      · subst hcc
        have hca' : c ≠ a := by tauto
        simp [starWeights, hca']
      · simp [starWeights, diagonal_apply_ne _ hcc]

/-- **The pairing of a star**: the diagonal gives an exponential of `θ`, the rank-one part the
pairing of scaled wheels with the exponential of one strut. -/
theorem pairingSeries_star {n m : ℕ} {leaf : Fin n → Colour (m + 1)}
    (hinj : Function.Injective leaf) (hne : ∀ i, leaf i ≠ 0) (e : ℂ)
    {w : Colour (m + 1) → ℂ} (hw : w 0 = 1) {p : Fin n → ℕ}
    (hwp : ∀ i, w (leaf i) ^ 2 = ((p i : ℂ) ^ 2)⁻¹)
    (D : Matrix (Colour (m + 1)) (Colour (m + 1)) ℂ) (h0 : ∀ c, D 0 c = 0) (h0' : ∀ c, D c 0 = 0)
    (hoff : ∀ i j, i ≠ j → D (leaf i) (leaf j) = 0) :
    pairingSeries (e⁻¹ • vecMulVec w w + D)
        (signedWheels (0 :: 0 :: List.ofFn leaf) (List.replicate n 0)) =
      thetaExp (-(∑ i, D (leaf i) (leaf i)) / 48) *
        seriesPairing
          (GradedCompletion.exp ((2 - (n : ℂ)) • FullOpenSpace.wheelSeries ℂ) *
            ∏ i, scaledWheels (p i))
          (strutExponential (-1 / (2 * e))) := by
  set c₀ : Colour (m + 1) := 0
  set l := List.ofFn leaf with hl
  have hcl : c₀ ∉ l := by simpa [hl, List.mem_ofFn] using hne
  have hC : ∀ d, component _ d (signedWheels [c₀, c₀] (List.replicate n c₀)) ∈
      strutlessPart ℂ {c₀} d := fun d =>
    component_signedWheels_mem _ _ (by simp) (fun c h => by simp [List.eq_of_mem_replicate h]) d
  have hsplit : signedWheels (c₀ :: c₀ :: l) (List.replicate n c₀) =
      (l.map (wheelsColour ℂ)).prod * signedWheels [c₀, c₀] (List.replicate n c₀) := by
    simp only [signedWheels, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [← mul_assoc (l.map (wheelsColour ℂ)).prod,
      (commute_coloured (l.map (wheelsColour ℂ)).prod _).eq]
    simp only [mul_assoc]
  rw [hsplit, pairingSeries_congr (A' := starWeights e⁻¹ w (fun c => D c c) l)
      (component_mul_mem_strutlessPart (S := insert c₀ {c | c ∈ l})
        (fun d => strutlessPart_mono (Set.subset_insert _ _) d
          (component_prod_wheelsColour_mem l d))
        (fun d => strutlessPart_mono (by simp) d (hC d))) ?_,
    pairingSeries_starWeights e⁻¹ w _ hw l (List.nodup_ofFn.2 hinj) hcl _ hC]
  · obtain ⟨H, hH, hmap, hfull⟩ := exists_seifertSeries c₀ p
    have hsc : (l.map fun c => scaledWheelsColour (w c) c₀).prod =
        (List.ofFn fun i => scaledWheelsColour (p i : ℂ)⁻¹ c₀).prod := by
      rw [hl, List.map_ofFn]
      congr 2
      funext i
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((hwp i).trans (inv_pow _ _).symm) with h | h
      · simp [h]
      · simp [h, scaledWheelsColour_neg]
    have ht : -2 * (-1 / (2 * e)) = (e⁻¹ • vecMulVec w w) c₀ c₀ := by
      simp [vecMulVec, hw]
      ring
    rw [hsc, ← hmap, pairingSeries_atColour _ c₀ ht hH, hfull]
    congr 3
    simp [hl, List.map_ofFn, List.sum_ofFn]
  · intro c hc c' hc'
    by_cases hcc : c = c'
    · subst hcc
      rcases hc with rfl | hc
      · simp [starWeights, h0, hcl]
      · simp [starWeights, show c ∈ l from hc]
    · have hD : D c c' = 0 := by
        rcases hc with rfl | hc
        · exact h0 _
        rcases hc' with rfl | hc'
        · exact h0' _
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hc'
        exact hoff i j fun h => hcc (congrArg leaf h)
      simp [starWeights, diagonal_apply_ne _ hcc, hD]

end Aarhus

end
