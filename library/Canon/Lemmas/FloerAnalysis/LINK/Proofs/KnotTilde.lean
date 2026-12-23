/-
Normalised gradings and tilde grid homology for every doubly pointed diagram of a knot.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.BP.Copies
import Canon.Lemmas.FloerAnalysis.Grid.HomologyTensorV
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.Agreement
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.UnmarkedSquare

/-!
# Knot Floer homology of any diagram from a grid

Let a grid diagram present a knot in the three-sphere.  For every doubly pointed diagram of the
knot and all data with a marked point in every region, a generic path gives a hat complex with a
copy whose tensor product with a power of `V` is the tilde complex of the transposed grid up to
shifts.  Hence for every choice of normalised gradings tilde grid homology is the hat knot Floer
homology tensored with that power of `V` (Manolescu, Ozsváth and Sarkar, Theorem 1.1).

The theorems on counts in nice diagrams, extra basepoints and independence of the data are
hypotheses.

## Main results

* `FloerAnalysis.Link.mem_range_of_equivalent_shiftComplex`: acyclicity along an equivalence.
* `FloerAnalysis.Link.exists_copy_of_areEquivalent`: the copy at a path of any data.
* `FloerAnalysis.Link.holdsForGenericPath_forall_isGrading_tensor`: part one of the theorem.
-/

open Set HeegaardFloer
open GridConcordance (tildeComplex wPower shiftComplex IsHatKnotComplex)
open _root_.Grid (Diagram)
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

/-- Acyclicity off degree zero passes along an equivalence with a shift of levels. -/
theorem mem_range_of_equivalent_shiftComplex {C C' : GridConcordance.FilteredComplex} {a : ℤ}
    (h : C.Equivalent (shiftComplex C' 0 a))
    (hC' : ∀ d : ℤ, d ≠ 0 → ∀ c ∈ C'.grading d, C'.d c = 0 → c ∈ LinearMap.range C'.d) {d : ℤ}
    (hd : d ≠ 0) {c : C.Generator →₀ ZMod 2} (hc : c ∈ C.grading d) (hdc : C.d c = 0) :
    c ∈ LinearMap.range C.d := by
  obtain ⟨-, -, f, g, k, k', f1, -, -, -, -, -, -, -, fd, gd, r, -⟩ := h
  have hfc : f c ∈ C'.grading d := by
    refine (Finsupp.mem_supported _ _).2 fun x hx => ?_
    have h1 : C'.maslov x + 0 = d := (Finsupp.mem_supported _ _).1 (f1 d c hc) hx
    change C'.maslov x = d
    omega
  have hdfc : C'.d (f c) = 0 :=
    (LinearMap.congr_fun fd c).symm.trans (by rw [LinearMap.comp_apply, hdc, map_zero]; rfl)
  obtain ⟨u, hu⟩ := hC' d hd (f c) hfc hdfc
  refine ⟨g u - k c, ?_⟩
  have h1 := LinearMap.congr_fun r c
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, hdc, map_zero,
    add_zero, LinearMap.id_apply] at h1
  have h2 : g (f c) = C.d (g u) := by
    rw [← hu]
    exact LinearMap.congr_fun gd u
  rw [map_sub, h1, h2]
  abel

variable {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {m : ℕ}
  {G : Diagram (m + 1)}

/-- **The copy at a path of any data.**  An equivalence with a complex that has a copy comparable
with a grid diagram gives such a copy, normalised to be acyclic off degree zero. -/
theorem exists_copy_of_areEquivalent (hG : G.Presents K') {D : PointedDiagram}
    {Z : Finset D.Surface} (hvp : D.VanishesOnPeriodic Z) (hj : BP.ClassesJoin D Z)
    {J J' : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (h : AreHatEquivalent D J Z D J' Z) {C' : GridConcordance.FilteredComplex}
    (hC' : IsHatComplex D J' Z C')
    (hdeg : ∀ d : ℤ, d ≠ 0 → ∀ c ∈ C'.grading d, C'.d c = 0 → c ∈ LinearMap.range C'.d) {μ κ : ℤ}
    (he : (tildeComplex G).Equivalent (shiftComplex (C'.tensor (wPower m)) μ κ)) :
    ∃ (C : GridConcordance.FilteredComplex) (μ' κ' : ℤ), IsHatComplex D J Z C ∧
      (∀ d : ℤ, d ≠ 0 → ∀ c ∈ C.grading d, C.d c = 0 → c ∈ LinearMap.range C.d) ∧
      (tildeComplex G).Equivalent (shiftComplex (C.tensor (wPower m)) μ' κ') := by
  obtain ⟨C₀, h₀⟩ := Grid.exists_isHatKnotComplex hG
  have e₀ := Grid.equivalent_shiftComplex_of_tildeComplex hG h₀ he
  obtain rfl := Grid.eq_zero_of_isHatKnotComplex_shift h₀ hdeg e₀
  obtain ⟨v, hv, hdv, hnv⟩ := Grid.exists_cycle_of_equivalent_shiftComplex h₀ e₀
  have hne : ∃ e, ¬ Subsingleton (degreeHomology C' e) :=
    ⟨0, fun hs => hnv (Grid.mem_range_of_subsingleton_degreeHomology hs hv hdv)⟩
  obtain ⟨C, hC⟩ := BP.exists_isHatComplex_of_areEquivalent h hvp hj hj hC' hne
  obtain ⟨c, a, hCC'⟩ := BP.exists_equivalent_shift_of_areEquivalent h hvp hj hj hC hC'
  have hC₁ : (shiftComplex C (-c) 0).Equivalent (shiftComplex C' 0 a) := by
    have h1 := (GridConcordance.equivalent_shiftComplex hCC' (-c) 0).trans
      (Grid.shiftComplex_shiftComplex_equivalent C' c a (-c) 0)
    simpa using h1
  obtain ⟨μ', κ', he'⟩ := Grid.exists_equivalent_shift_tensor he hC₁
  obtain ⟨e, hm, hl, hd⟩ := hC
  refine ⟨shiftComplex C (-c) 0, μ', κ', ⟨e, fun x y k hk => ?_, ?_, hd⟩,
    fun d hd0 v' hv' hdv' => mem_range_of_equivalent_shiftComplex hC₁ hdeg hd0 hv' hdv', he'⟩
  · have := hm x y k hk
    change C.maslov x + -c - (C.maslov y + -c) = k
    omega
  · change D.IsLevel Z fun x => C.level (e.symm x) + 0
    simpa [Function.comp_def] using hl

variable (hindex : ∀ (D : PointedDiagram) (x y : D.Generator)
  (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
    ∃ μ : ℤ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
  (hcmp : ∀ (D : PointedDiagram) (z : Fin D.k → D.Surface), D.k = 1 →
    D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K → D.IsAdmissible →
    ∀ data : AnalyticData D, data.HoldsForGenericPath fun J =>
      ∃ (C : GridConcordance.FilteredComplex) (μ κ : ℤ),
        IsHatComplex D J (Set.finite_range z).toFinset C ∧
        (∀ d : ℤ, d ≠ 0 → ∀ c ∈ C.grading d, C.d c = 0 → c ∈ LinearMap.range C.d) ∧
        (tildeComplex G).Equivalent (shiftComplex (C.tensor (wPower m)) μ κ))
  (hindep : ∀ (D D' : PointedDiagram)
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface), D.IsPointedDiffeomorphism D' e →
    D.IsAdmissible → ∀ (A : AnalyticData D) (A' : AnalyticData D') (z : Finset D.Surface),
    (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∧ p ∉ range (D.upper i)) →
      AreHatEquivalentForGenericPaths A z A' (z.map e.toEquiv.toEmbedding))

include hindex hcmp hindep in
/-- A generic path of any data has a copy of the hat complex comparable with the grid diagram. -/
theorem holdsForGenericPath_exists_copy (hG : G.Presents K') (D : PointedDiagram) (hk : D.k = 1)
    (z : Fin D.k → D.Surface) (hK : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K)
    (A : NearlySymmetricData D) (hA : Disjoint (closure A.nearDiagonal) (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper))) :
    A.HoldsForGenericPath fun J => ∃ (C : GridConcordance.FilteredComplex) (μ κ : ℤ),
      IsHatComplex D J (Set.finite_range z).toFinset C ∧
        (∀ d : ℤ, d ≠ 0 → ∀ c ∈ C.grading d, C.d c = 0 → c ∈ LinearMap.range C.d) ∧
        (tildeComplex G).Equivalent (shiftComplex (C.tensor (wPower m)) μ κ) := by
  classical
  have : Subsingleton (Fin D.k) := hk ▸ inferInstanceAs (Subsingleton (Fin 1))
  set Z := (Set.finite_range z).toFinset
  have hD := Grid.isAdmissible_of_isKnotDiagramOf_sphere hk hK
  have hz := Grid.vanishesOnPeriodic_of_isKnotDiagramOf_sphere hk hK
  have hconn : ∀ x y : D.Generator,
      ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y) (c : ℤ),
        ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ c := fun x y => by
    obtain ⟨φ, f, c, -, hf, -, hc, -⟩ := PointedDiagram.exists_class_of_isKnotDiagramOf hK x y
    exact ⟨φ, c, fun i => (hf (D.w i) (D.w_notMem i) c).2 (hc i).symm⟩
  have hj : BP.ClassesJoin D Z := fun x y => by
    obtain ⟨φ, c, n, hw, hn⟩ :=
      Grid.exists_class_multiplicities hconn (fun p hp => hz.mem_offCurves hp) x y
    obtain ⟨μ, hμ⟩ := hindex D x y φ
    exact ⟨φ, c, n, μ, hw, hn, hμ⟩
  obtain ⟨w', hw'A, hw'⟩ := Grid.exists_marked_mem_region D A
  obtain ⟨A₀⟩ := Diag.nonempty_analyticData D
  obtain ⟨A₃, hA₃, hV₃, -, -⟩ := A.exists_refinement A₀.toNearlySymmetricData
  have hcl₃ : Disjoint (closure A₃.nearDiagonal)
      (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper)) := by
    rw [hV₃, closure_union]
    exact disjoint_union_left.2 ⟨hA, A₀.disjoint_closure⟩
  let D' := Grid.moveBasepoints D w' hw'
  let a : AnalyticData D' :=
    { marked := A.marked
      nearDiagonal := A.nearDiagonal
      metric := A.metric
      isData := A.isData
      meetsEveryRegion := A.meetsEveryRegion
      disjoint_closure := hA
      w_mem := hw'A }
  let a₃ : AnalyticData D' :=
    { marked := A₃.marked
      nearDiagonal := A₃.nearDiagonal
      metric := A₃.metric
      isData := A₃.isData
      meetsEveryRegion := A₃.meetsEveryRegion
      disjoint_closure := hcl₃
      w_mem := fun i => hA₃.symm ▸ Or.inl (hw'A i) }
  let d₃ : AnalyticData D :=
    { A₃ with disjoint_closure := hcl₃, w_mem := fun i => hA₃.symm ▸ Or.inr (A₀.w_mem i) }
  have hid : Z.map (Diffeomorph.refl 𝓘(ℝ, ℂ) D'.Surface ∞).toEquiv.toEmbedding = Z := by
    ext
    simp
  obtain ⟨P, P₃, hP, hP₃, he⟩ := hindep D' D' (Diffeomorph.refl 𝓘(ℝ, ℂ) D'.Surface ∞)
    (BP.isPointedDiffeomorphism_refl D') ((Grid.isAdmissible_moveBasepoints D w' hw').2 hD) a a₃ Z
    fun p hp i => ⟨fun h => hz.mem_offCurves hp (Or.inl (mem_iUnion.2 ⟨i, h⟩)),
      fun h => hz.mem_offCurves hp (Or.inr (mem_iUnion.2 ⟨i, h⟩))⟩
  -- one path of the refined data serves both properties
  have hboth : A₃.HoldsForGenericPath fun J => ∀ b : Bool, bif b then P₃ J else
      ∃ (C : GridConcordance.FilteredComplex) (μ κ : ℤ), IsHatComplex D J Z C ∧
        (∀ d : ℤ, d ≠ 0 → ∀ c ∈ C.grading d, C.d c = 0 → c ∈ LinearMap.range C.d) ∧
        (tildeComplex G).Equivalent (shiftComplex (C.tensor (wPower m)) μ κ) :=
    A₃.holdsForGenericPath_forall fun b => by
      cases b
      · exact hcmp D z hk hK hD d₃
      · exact hP₃
  obtain ⟨J', -, -, hJ'⟩ := A₃.exists_generic_near_complexStructure hboth Filter.univ_mem
  obtain ⟨C, μ, κ, hC, hdeg, e⟩ := hJ' false
  obtain ⟨U, hU, hUd, hUP⟩ := hP
  refine ⟨U, hU, hUd, fun J hJ => ?_⟩
  have h := he _ J' (hUP J hJ) (hJ' true)
  rw [hid] at h
  exact exists_copy_of_areEquivalent hG hz hj
    (Grid.areEquivalent_of_moveBasepoints D w' hw' h) hC hdeg e

include hindex hindep in
/-- **Part one of the theorem**: for a doubly pointed diagram of a knot in the three-sphere and a
generic path of any data, tilde grid homology is, for all normalised gradings, the hat knot Floer
homology tensored with a power of `V`. -/
theorem holdsForGenericPath_forall_isGrading_tensor {G₀ : Diagram (m + 1)}
    (hG₀ : G₀.Presents K)
    (hcmp : ∀ (D : PointedDiagram) (z : Fin D.k → D.Surface), D.k = 1 →
      D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K → D.IsAdmissible →
      ∀ data : AnalyticData D, data.HoldsForGenericPath fun J =>
        ∃ (C : GridConcordance.FilteredComplex) (μ κ : ℤ),
          IsHatComplex D J (Set.finite_range z).toFinset C ∧
          (∀ d : ℤ, d ≠ 0 → ∀ c ∈ C.grading d, C.d c = 0 → c ∈ LinearMap.range C.d) ∧
          (tildeComplex G₀.transpose).Equivalent (shiftComplex (C.tensor (wPower m)) μ κ))
    (D : PointedDiagram) (hk : D.k = 1) (i₀ : Fin D.k) (z : Fin D.k → D.Surface)
    (hK : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K) (A : NearlySymmetricData D)
    (hA : Disjoint (closure A.nearDiagonal) (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper))) :
    A.HoldsForGenericPath fun J =>
      ∀ (M : D.Generator → ℤ) (A' : D.Generator → Fin 1 → ℚ)
        (hMA : IsGrading (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀)
          (fun _ : Fin 1 => z i₀) J id M A'),
        ∀ (start : Fin 1 → Fin (m + 1)) (d : ℤ) (s : G₀.Component → ℚ),
          Nonempty (G₀.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d s ≃ₗ[ZMod 2]
            GradedModule.GradedTensor (ZMod 2)
              (fun q : ℤ × (Fin 1 → ℚ) => hatLinkHomology (range ∘ D.lower) (range ∘ D.upper)
                (fun _ : Fin 1 => D.w i₀) (fun _ : Fin 1 => z i₀) J hMA q.1 q.2)
              (fun q : ℤ × (Fin 1 → ℚ) =>
                HeegaardFloer.vSpacePower (fun _ : Fin 1 => m + 1 - 1) q.1 q.2)
              (d, fun i => s (G₀.comp (start i)))) := by
  classical
  have : Subsingleton (Fin D.k) := hk ▸ inferInstanceAs (Subsingleton (Fin 1))
  have hG := GridConcordance.presents_transpose hG₀
  have hvp := Grid.vanishesOnPeriodic_of_isKnotDiagramOf_sphere hk hK
  have hZ : (Set.finite_range z).toFinset = {z i₀} := Grid.finite_range_toFinset_eq i₀ z
  rw [hZ] at hvp
  have hp := hvp.mem_offCurves (Finset.mem_singleton_self (z i₀))
  have hconn : ∀ x y : D.Generator,
      ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y) (c : ℤ),
        ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ c := fun x y => by
    obtain ⟨φ, f, c, -, hf, -, hc, -⟩ := PointedDiagram.exists_class_of_isKnotDiagramOf hK x y
    exact ⟨φ, c, fun i => (hf (D.w i) (D.w_notMem i) c).2 (hc i).symm⟩
  obtain ⟨U, hU, hUd, hUP⟩ := A.holdsForGenericPath_forall
    (P := fun b : Bool => fun J => bif b then
        ∀ x : D.Generator, ∃ a : ZMod 2,
          minusDifferential (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀) J
            (minusDifferential (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀) J
              (Finsupp.single x 1)) =
            Finsupp.single x (MvPolynomial.C a * MvPolynomial.X 0)
      else ∃ (C : GridConcordance.FilteredComplex) (μ κ : ℤ),
        IsHatComplex D J (Set.finite_range z).toFinset C ∧
          (∀ d : ℤ, d ≠ 0 → ∀ c ∈ C.grading d, C.d c = 0 → c ∈ LinearMap.range C.d) ∧
          (tildeComplex G₀.transpose).Equivalent (shiftComplex (C.tensor (wPower m)) μ κ))
    fun b => by
      cases b
      · exact holdsForGenericPath_exists_copy hindex hcmp hindep hG D hk z hK A hA
      · exact holdsForGenericPath_sq_single_eq i₀ A hA hk hK
  refine ⟨U, hU, hUd, fun J hJ => ?_⟩
  obtain ⟨C, μ, κ, hC, hdeg, e⟩ := hUP J hJ false
  rw [hZ] at hC
  have hsq := hUP J hJ true
  exact fun M A' hMA start d s =>
    Grid.nonempty_gridHomology_equiv_hatLinkHomology_tensor i₀ hG₀ hC hp hdeg e hconn hsq hMA
      start d s

end FloerAnalysis.Link
