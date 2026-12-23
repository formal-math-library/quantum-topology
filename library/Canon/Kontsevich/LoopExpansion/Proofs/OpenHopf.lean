import Canon.Aarhus.Proofs.RationalSurgery.Insertion
import Canon.Aarhus.Proofs.RationalSurgery.TreeClosure
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.CircleClass
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.OpenCircle
import Canon.Lemmas.SkeinStructure.LoopExpansion.Hopf.WheeledStrut
import Canon.Lemmas.SkeinStructure.LoopExpansion.Hopf.WireKernel

/-!
# A ring around a wire

The value of the Hopf link, with the factor of the unknot taken off the first circle, closes like
the symmetrisation of `exp s_{01} · Ω(1)`: the first circle is a straight wire, the second a ring
around it, and the wheels sit on the ring. This is the value found by Bar-Natan, Le and Thurston.

## Main results

* `SkeinStructure.LoopExpansion.closesLikeSeries_hopfWire`: the series as a wheeled
  symmetrisation.
* `SkeinStructure.LoopExpansion.exists_hopfWire_mem_closurePairs`: the symmetrisation.
* `SkeinStructure.LoopExpansion.openCircle_circleClass_hopfWire`: with the wire open, the series
  is the kernel `Ω(x) · exp X` of the Wheeling theorem with `x` symmetrised onto the ring.
-/

open scoped Manifold

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.GaussianParts Jacobi.TangleSpace Kontsevich Aarhus

variable {H₀ : ChordDiagram.Space.Completed ℂ 2}
  (hH : ∀ d, (wheeledSymmetrization ℂ 2 (doubledColours ℂ (halfStrutPower ℂ d)),
    (ChordDiagram.Space.Completed.connectedSum 0 (framedIntegral.expTheta (1 / 2))
      (ChordDiagram.Space.Completed.connectedSum 1 (framedIntegral.expTheta (1 / 2)) H₀) d :
        ChordDiagram.Space ℂ 2)) ∈ closurePairs 2)

include hH in
/-- The series of a ring around a wire closes like the wheeled symmetrisation of the exponential
of the strut times the inverse of the wheels element at the wire. -/
theorem closesLikeSeries_hopfWire :
    ClosesLikeSeries (quadraticExp (!![0, 1; 1, 0] : Matrix (Colour 2) (Colour 2) ℂ) *
        GradedCompletion.map (atColour ℂ 0) (atColour_mem_degreePart 0)
          (Ring.inverse (wheelsElement ℂ)))
      (ChordDiagram.Space.Completed.connectedSum 0 (Ring.inverse (finalFramedIntegral hump 0))
        H₀) := by
  have hT : ∀ d, (wheeledSymmetrization ℂ 2 (GradedCompletion.component _ d
      (quadraticExp (!![1, 1; 1, 1] : Matrix (Colour 2) (Colour 2) ℂ))),
      (ChordDiagram.Space.Completed.connectedSum 0 (framedIntegral.expTheta (1 / 2))
        (ChordDiagram.Space.Completed.connectedSum 1 (framedIntegral.expTheta (1 / 2)) H₀) d :
          ChordDiagram.Space ℂ 2)) ∈ closurePairs 2 := fun d =>
    doubledColours_halfStrutPower d ▸ hH d
  have h1 := closesLikeSeries_one.graft 0 hT
  rw [graft_one, map_one, mul_one, map_recolourHom_quadraticExp] at h1
  have hzero : (-1 / 2 : ℂ) + 1 / 2 = 0 := by ring
  have h2 := h1.connectedSum 1 (b := strutExp (-1 / 2))
    (x := framedIntegral.expTheta (-1 / 2)) fun e y => connSum_expTheta 1 y _ e
  rw [ChordDiagram.Space.Completed.connectedSum_connectedSum_comm (0 : Fin 2) 1,
    ← ChordDiagram.Space.Completed.connectedSum_mul, ← framedIntegral.expTheta_add, hzero,
    framedIntegral.expTheta_zero, ChordDiagram.Space.Completed.connectedSum_one] at h2
  have h3 := h2.connectedSum 0 (b := strutExp (-1 / 2))
    (x := framedIntegral.expTheta (-1 / 2)) fun e y => connSum_expTheta 0 y _ e
  rw [← ChordDiagram.Space.Completed.connectedSum_mul, ← framedIntegral.expTheta_add, hzero,
    framedIntegral.expTheta_zero, ChordDiagram.Space.Completed.connectedSum_one] at h3
  have h4 := h3.connectedSum 0 (b := Ring.inverse (wheelsElement ℂ))
    (x := Ring.inverse (finalFramedIntegral hump 0))
    fun e y => connSum_inverse_finalFramedIntegral_hump 0 e y
  rw [map_atColour_strutExp, map_atColour_strutExp] at h4
  simp only [← mul_assoc] at h4
  rw [mul_assoc _ (quadraticExp _) (quadraticExp _), ← quadraticExp_add,
    mul_assoc _ _ (quadraticExp _), ← quadraticExp_add, coloured_mul_comm] at h4
  convert h4 using 3
  ext u v
  fin_cases u <;> fin_cases v <;> simp [Fin.sum_univ_two] <;> norm_num

include hH in
/-- **The ring around a wire**: each term of the series is the closure of diagrams on two strands
that close like the symmetrisation of the exponential of the strut times the wheels element at
the ring. -/
theorem exists_hopfWire_mem_closurePairs (d : ℕ) :
    ∃ u, (u, (ChordDiagram.Space.Completed.connectedSum 0
        (Ring.inverse (finalFramedIntegral hump 0)) H₀ d : ChordDiagram.Space ℂ 2)) ∈
        closurePairs 2 ∧
      closeCircles 2 u = closeCircles 2 (symmetrization ℂ (List.finRange 2) (colourKinds 2)
        (fun _ => SiteKind.interval) (List.nodup_finRange 2) (fun _ _ => ⟨rfl, rfl⟩)
        (fun t ht => absurd (List.mem_finRange t) ht)
        (GradedCompletion.component _ d
          (quadraticExp (!![0, 1; 1, 0] : Matrix (Colour 2) (Colour 2) ℂ) *
            wheelsColour ℂ 1))) := by
  obtain ⟨u, hu, hcl⟩ := closesLikeSeries_hopfWire hH d
  refine ⟨u, hu, hcl.trans ?_⟩
  rw [wheeledSymmetrization, LinearMap.comp_apply, wheelingOver_quadraticExp_inverse]

omit hH in
/-- A pair of closures has one class on circles. -/
theorem circleClass_eq_closeCircles {m : ℕ}
    {u : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)} {X : ChordDiagram.Space ℂ m}
    (h : (u, X) ∈ closurePairs m) : circleClass ℂ m X = closeCircles m u := by
  refine closurePairs_induction (P := fun u X => circleClass ℂ m X = closeCircles m u)
    (by simp only [map_zero]) (fun x X y Y hx hy => by simp only [map_add, hx, hy])
    (fun a x X hx => by simp only [map_smul, hx]) (fun D hV c hc => ?_) h
  rw [circleClass_ofWords_map_legs ℂ D c hc (isCode_map_legs D hc), closeStrands_of]

/-- The wire, still open, beside the ring. -/
theorem isOpening_wire : IsOpening (0 : Fin 2) ![SiteKind.interval, SiteKind.circle]
    (fun _ : Fin 2 => SiteKind.circle) where
  strand := rfl
  circle := rfl
  others t ht := by fin_cases t <;> simp_all

variable [Fact (∀ s : Fin 2, (![SiteKind.interval, SiteKind.asterisk] : Fin 2 → SiteKind) s =
  SiteKind.interval ∨ (![SiteKind.interval, SiteKind.asterisk] : Fin 2 → SiteKind) s =
    SiteKind.asterisk)]

include hH in
/-- **The value of a bead**: with the wire open, the series of a ring round it is the kernel
`Ω(x) · exp X`, the colour `x` symmetrised onto the ring. -/
theorem openCircle_circleClass_hopfWire (d : ℕ) :
    openCircle ℂ isOpening_wire (circleClass ℂ 2 (ChordDiagram.Space.Completed.connectedSum 0
        (Ring.inverse (finalFramedIntegral hump 0)) H₀ d : ChordDiagram.Space ℂ 2)) =
      symmetrizationAt ℂ (1 : Fin 2) ![SiteKind.interval, SiteKind.asterisk]
        ![SiteKind.interval, SiteKind.circle] (Or.inr ⟨Or.inl rfl, rfl⟩)
        (fun t ht => by fin_cases t <;> simp_all)
        (GradedCompletion.component _ d
          (kernel ℂ ![SiteKind.interval, SiteKind.asterisk] 0 1 (by decide) rfl)) := by
  have : Fact (∀ s, colourKinds 2 s = SiteKind.interval ∨ colourKinds 2 s = SiteKind.asterisk) :=
    ⟨colourKinds_free 2⟩
  obtain ⟨u, hu, hcl⟩ := exists_hopfWire_mem_closurePairs hH d
  set κm : Fin 2 → SiteKind := ![SiteKind.interval, SiteKind.asterisk]
  have hκm : ∀ t : Fin 2, t ≠ 0 → κm t = colourKinds 2 t := fun t ht => by
    fin_cases t
    · exact absurd rfl ht
    · rfl
  -- closing the ring alone
  have hopen : ∀ v : TangleSpace ℂ (fun _ : Fin 2 => SiteKind.interval),
      openCircle ℂ isOpening_wire (closeCircles 2 v) =
        closeStrands ℂ _ ![SiteKind.interval, SiteKind.circle]
          (fun t => by fin_cases t <;> simp) v := fun v => by
    refine LinearMap.congr_fun (hom_ext (f := openCircle ℂ isOpening_wire ∘ₗ closeCircles 2)
      (g := closeStrands ℂ _ ![SiteKind.interval, SiteKind.circle]
        (fun t => by fin_cases t <;> simp)) fun D => ?_) v
    rw [LinearMap.comp_apply, closeStrands_of, closeStrands_of, openCircle_of]
  have hring : ∀ y : TangleSpace ℂ κm, closeStrands ℂ _ ![SiteKind.interval, SiteKind.circle]
      (fun t => by fin_cases t <;> simp)
      (symmetrization ℂ [(1 : Fin 2)] κm (fun _ => SiteKind.interval) (List.nodup_singleton _)
        (fun t ht => by rw [List.mem_singleton] at ht; subst ht; exact ⟨rfl, rfl⟩)
        (fun t ht => by fin_cases t <;> simp_all [κm]) y) =
      symmetrizationAt ℂ (1 : Fin 2) κm ![SiteKind.interval, SiteKind.circle]
        (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => by fin_cases t <;> simp_all [κm]) y := fun y => by
    induction y using induction_on with
    | h0 => simp only [map_zero]
    | hof D =>
      rw [symmetrization_of, map_smul, map_list_sum, List.map_map]
      refine Eq.trans ?_ (lift_of _ _ _ _ _ _ D).symm
      rw [List.map_singleton, List.prod_singleton, TangleDiagram.reorderings_cons,
        TangleDiagram.reorderings_nil, List.flatMap_singleton, List.map_map]
      refine congrArg _ (congrArg List.sum (List.map_congr_left fun q _ => ?_))
      exact closeStrands_of _ _ _ _ _
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hsmul r a ha => simp only [map_smul, ha]
  rw [circleClass_eq_closeCircles hu, hcl, hopen,
    symmetrization_eq_comp_symmetrizationAt (rest := [(1 : Fin 2)]) (p := 0) (κm := κm)
      (show (List.finRange 2).Perm ([(1 : Fin 2)] ++ [0]) from List.Perm.swap 1 0 []) _ _ _
      (List.nodup_singleton _) rfl rfl hκm
      (fun t ht => by rw [List.mem_singleton] at ht; subst ht; exact ⟨rfl, rfl⟩)
      (fun t ht => by fin_cases t <;> simp_all [κm]), hring]
  refine congrArg _ ?_
  refine Eq.trans ?_ (component_kernel ℂ _ _ _ _ _ d).symm
  rw [coloured_mul_comm, GradedCompletion.component_mul, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [show (!![0, 1; 1, 0] : Matrix (Colour 2) (Colour 2) ℂ) =
      Matrix.single 0 1 1 + Matrix.single 1 0 1 by
        ext a b
        fin_cases a <;> fin_cases b <;> simp,
    component_quadraticExp_strut (show (0 : Colour 2) ≠ 1 by decide), component_wheelsColour,
    ← colourHom_apply (k := ℂ) (κ := colourKinds 2) (x := 1) (hx := rfl), mul_smul_comm,
    map_smul, symmetrizationAt_colourHom_mul_struts (show (0 : Colour 2) ≠ 1 by decide) rfl rfl
      hκm rfl, mul_smul_comm]

end SkeinStructure.LoopExpansion
