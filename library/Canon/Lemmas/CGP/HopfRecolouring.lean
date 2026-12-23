/-
The Hopf link with its components recoloured, and its values with Kirby colours.
-/
import Canon.Lemmas.CGP.RenormalizedGraph
import Canon.Lemmas.RibbonDiagram.Relabel
import Canon.Lemmas.RibbonDiagram.ZeroColour
import Canon.Lemmas.SurgeredRibbon.Encircled

/-!
# The Hopf link and its recolourings

The closure of the open Hopf link draws a link with two components.  When they have two different
colours, the points of each colour have at most two horizontal tangents, so that they lie on one
ribbon, and recolouring the ribbons gives the Hopf link in the new colours.

## Main results

* `RibbonGraphB.Diagram.IsRecolouring.figure_eq_relabel`: the figure of a recoloured diagram, when
  the ribbons that are recoloured have colours of their own.
* `RibbonDiagramB.exists_isRecolouring_hopf`, `RibbonDiagramB.exists_isRecolouring_hopf_loop`: the
  Hopf link with both components recoloured, and with one.
* `CGP.isKirbyColouredValue_hopf`, `CGP.isKirbyColouredValue_hopf_loop`: the values of the
  renormalised invariant when these components carry Kirby colours.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB

noncomputable section

universe v u

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- If each ribbon `κ i` is the only one of its colour, recolouring these ribbons is changing
their colours in the figure. -/
theorem IsRecolouring.figure_eq_relabel {D D' : Diagram A B} {n : ℕ}
    {κ : Fin n → Fin D.graph.ribbons} {V : Fin n → C} (h : D.IsRecolouring κ V D')
    (hκ : ∀ i r, D.colouring.ribbon r = D.colouring.ribbon (κ i) → r = κ i) :
    D'.figure = RibbonDiagramB.relabel (fun Z W => (∃ i, Z = D.colouring.ribbon (κ i) ∧ W = V i) ∨
      (∀ i, Z ≠ D.colouring.ribbon (κ i)) ∧ W = Z) D.figure := by
  refine Prod.ext (h.2.trans (Set.ext fun z => exists_congr fun Z =>
    and_congr_right fun hz => ?_)) h.1
  obtain ⟨r, s, hs, a, -, b, -, c, e⟩ := hz
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, -, -, rfl⟩ := e
  have h' : ∀ i, (∃ s ∈ Icc (0 : ℝ) 1, z.1 = D.strand (κ i) s) ↔
      D.colouring.ribbon r = D.colouring.ribbon (κ i) := fun i =>
    ⟨fun ⟨s', hs', e'⟩ => congrArg _ (D.strand_injective r (κ i) s s' hs hs' (e1.symm.trans e')).1,
      fun hr => ⟨s, hs, hκ i r hr ▸ e1⟩⟩
  have h1 : (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, z.1 ≠ D.strand (κ i) s) ↔
      ∀ i, D.colouring.ribbon r ≠ D.colouring.ribbon (κ i) := by
    refine forall_congr' fun i => ?_
    rw [Ne, ← h' i]
    simp
  have h2 : (∃ i, ∃ s ∈ Icc (0 : ℝ) 1, z.1 = D.strand (κ i) s ∧ z.2.2.2 = V i) ↔
      ∃ i, D.colouring.ribbon r = D.colouring.ribbon (κ i) ∧ z.2.2.2 = V i := by
    refine exists_congr fun i => ?_
    rw [← h' i]
    exact ⟨fun ⟨s, hs, e, e'⟩ => ⟨⟨s, hs, e⟩, e'⟩, fun ⟨⟨s, hs, e⟩, e'⟩ => ⟨s, hs, e, e'⟩⟩
  rw [h1, h2, or_comm]

end RibbonGraphB.Diagram

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R : C → C → Prop} {V V' W W' : C}

/-- The strand of the open Hopf link in another colour. -/
theorem relabel_encircledAxis (hV : ∀ U, R V U ↔ U = V') :
    relabel R (encircledAxis V).figure = (encircledAxis V').figure := by
  simp only [encircledAxis, encircled, figure, boundary,
    ← FreeMonoidalCategory.tensor_eq_tensor, ← FreeMonoidalCategory.unit_eq_unit, places, ends,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil,
    List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
    or_false, iSup_iSup_eq_left, iSup_false, iSup_bot,
    Boundary.braidFigure, Boundary.tubeFigure, Boundary.cylinder_empty, Figure.map_bot,
    bot_sup_eq, sup_bot_eq,
    relabel_sup, relabel_map, relabel_cylinder_point hV]

/-- The closed ribbon of the open Hopf link in another colour. -/
theorem relabel_encirclingLoop (hW : ∀ U, R W U ↔ U = W') :
    relabel R (encirclingLoop W).figure = (encirclingLoop W').figure := by
  rw [figure_encirclingLoop, figure_encirclingLoop]
  simp only [relabel_sup, relabel_map, relabel_cylinder_point hW, relabel_tubeFigure_point hW,
    relabel_arcFigure hW]

/-- The closed ribbon of the open Hopf link is lost when no colour is related to its own. -/
theorem relabel_encirclingLoop_eq_bot (hW : ∀ U, ¬ R W U) :
    relabel R (encirclingLoop W).figure = ⊥ := by
  refine Prod.ext (eq_empty_of_forall_notMem ?_) (figure_encirclingLoop_snd W)
  rintro z ⟨X, hX, hR⟩
  rw [paint_figure_encirclingLoop W W] at hX
  obtain ⟨-, -, h⟩ := hX
  obtain rfl : X = W := h
  exact hW _ hR

/-- The strand of the open Hopf link has no point with a horizontal tangent. -/
theorem horizontal_figure_encircledAxis (V : C) :
    (encircledAxis V).figure.horizontal = ∅ := by
  simp only [encircledAxis, encircled, figure, boundary,
    ← FreeMonoidalCategory.tensor_eq_tensor, ← FreeMonoidalCategory.unit_eq_unit, places, ends,
    List.map_cons, List.map_nil, List.append_nil, List.zip_cons_cons, List.zip_nil_right,
    List.mem_cons, List.not_mem_nil, or_false, iSup_iSup_eq_left, iSup_false, iSup_bot,
    Boundary.braidFigure, Boundary.cylinder_empty,
    (Boundary.tubeFigure_eq_bot_iff (Boundary.empty : Boundary C) _).2 Boundary.empty_pts,
    Figure.map_bot, bot_sup_eq, sup_bot_eq, Figure.horizontal_sup, Figure.horizontal_map_squeeze,
    Figure.horizontal_map_tube_const, Boundary.horizontal_cylinder,
    Boundary.horizontal_tubeFigure _ (contDiff_cross _ _ _),
    Boundary.horizontal_tubeFigure _ (Block.contDiff_slide _ _), image_empty, union_empty]

/-- The Hopf link in other colours. -/
theorem relabel_hopf (hV : ∀ U, R V U ↔ U = V') (hW : ∀ U, R W U ↔ U = W') :
    relabel R (encircledStrand V W).closure.figure = (encircledStrand V' W').closure.figure :=
  relabel_closure hV (by rw [figure_encircledStrand, figure_encircledStrand, relabel_sup,
    relabel_encircledAxis hV, relabel_encirclingLoop hW])

/-- The Hopf link has no coupon. -/
theorem figure_hopf_snd (V W : C) : (encircledStrand V W).closure.figure.2 = ∅ := by
  refine figure_closure_snd _ ?_
  rw [figure_encircledStrand, Prod.snd_sup, figure_encircledAxis_snd, figure_encirclingLoop_snd]
  exact union_empty _

variable {D : Diagram (Boundary.empty : Boundary C) Boundary.empty}

/-- In a diagram of the Hopf link coloured by two colours, the ribbons have different colours. -/
theorem ribbon_eq_of_hopf (hVW : V ≠ W) (hD : D.figure = (encircledStrand V W).closure.figure)
    {r r' : Fin D.graph.ribbons} (h : D.colouring.ribbon r = D.colouring.ribbon r') : r = r' := by
  have h2 : D.figure.2 = ∅ := hD ▸ figure_hopf_snd V W
  have hc : D.colouring.ribbon r' = V ∨ D.colouring.ribbon r' = W := by
    have hm : D.colouring.ribbon r' ∈ range D.colouring.ribbon := ⟨r', rfl⟩
    rw [D.range_colouring_ribbon, hD] at hm
    replace hm := colours_figure_subset_strandColours _ hm
    simp only [closure, nestedCup, nestedCap, dualRow, encircledStrand, encircled, strandColours,
      endColours_tensor, endColours_of, endColours_unit, mem_union, mem_singleton_iff,
      mem_empty_iff_false] at hm
    tauto
  rcases hc with hc | hc
  · refine ribbon_eq_of_colour D h2 (Subset.trans ?_
      (horizontal_figure_closure _ (horizontal_figure_encircledAxis V))) (h.trans hc) hc
    rw [hD, relabel_closure (V' := V) (T' := encircledAxis V) (by simp)]
    rw [figure_encircledStrand, relabel_sup, relabel_encircledAxis (V' := V) (by simp),
      relabel_encirclingLoop_eq_bot (by simp [hVW.symm]), sup_bot_eq]
  · obtain ⟨P, Q, hPQ⟩ : ∃ P Q, (relabel (fun Z U => Z = W ∧ U = W) D.figure).horizontal ⊆
        {P, Q} := by
      rw [hD, horizontal_relabel_closure (by simp [hVW]), figure_encircledStrand, relabel_sup,
        Figure.horizontal_sup]
      exact ⟨_, _, (image_mono (union_subset ((horizontal_relabel_subset _ _).trans
        ((horizontal_figure_encircledAxis V).subset.trans (empty_subset _)))
        ((horizontal_relabel_subset _ _).trans (horizontal_figure_encirclingLoop W)))).trans
          (image_pair _ _ _).subset⟩
    exact ribbon_eq_of_colour D h2 hPQ (h.trans hc) hc

/-- The Hopf link coloured by two colours, with both components recoloured. -/
theorem exists_isRecolouring_hopf (hVW : V ≠ W)
    (hD : D.figure = (encircledStrand V W).closure.figure) {κ : Fin 2 → Fin D.graph.ribbons}
    (h0 : D.colouring.ribbon (κ 0) = V) (h1 : D.colouring.ribbon (κ 1) = W) (X : Fin 2 → C) :
    ∃ D', D.IsRecolouring κ X D' ∧ D'.figure = (encircledStrand (X 0) (X 1)).closure.figure := by
  have hκ : Function.Injective κ := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (h0.symm.trans ((congrArg _ hij).trans h1)) hVW
    · exact absurd (h0.symm.trans ((congrArg _ hij.symm).trans h1)) hVW
    · rfl
  obtain ⟨D', hD'⟩ := D.exists_isRecolouring_of_annular κ hκ
    (fun i => D.annular_of_closed (hD ▸ figure_hopf_snd V W) _) X
  refine ⟨D', hD', ?_⟩
  rw [hD'.figure_eq_relabel fun i r h => ribbon_eq_of_hopf hVW hD h, hD]
  refine relabel_hopf (fun U => ?_) fun U => ?_
  · simp [Fin.exists_fin_two, Fin.forall_fin_two, h0, h1, hVW]
  · simp [Fin.exists_fin_two, Fin.forall_fin_two, h0, h1, hVW.symm]

/-- The Hopf link coloured by two colours, with the component around the strand recoloured. -/
theorem exists_isRecolouring_hopf_loop (hVW : V ≠ W)
    (hD : D.figure = (encircledStrand V W).closure.figure) {ρ : Fin D.graph.ribbons}
    (hρ : D.colouring.ribbon ρ = W) (X : Fin 1 → C) :
    ∃ D', D.IsRecolouring (fun _ => ρ) X D' ∧
      D'.figure = (encircledStrand V (X 0)).closure.figure := by
  obtain ⟨D', hD'⟩ := D.exists_isRecolouring_of_annular (fun _ : Fin 1 => ρ)
    (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ => D.annular_of_closed (hD ▸ figure_hopf_snd V W) _) X
  refine ⟨D', hD', ?_⟩
  rw [hD'.figure_eq_relabel fun i r h => ribbon_eq_of_hopf hVW hD h, hD]
  refine relabel_hopf (fun U => ?_) fun U => ?_
  · simp [hρ, hVW]
  · simp [hρ]

end RibbonDiagramB

namespace CGP

open Finset QuantumGroup UnrolledSl2 WeightModuleB

variable {r : ℕ} [NeZero r]

/-- A sum over the families with two members is a double sum. -/
theorem sum_piFinset_fin_two {M β : Type*} [AddCommMonoid M] (s : Fin 2 → Finset β)
    (f : β → β → M) :
    ∑ V ∈ Fintype.piFinset s, f (V 0) (V 1) = ∑ U ∈ s 0, ∑ W ∈ s 1, f U W := by
  rw [← sum_product']
  refine sum_nbij' (fun V => (V 0, V 1)) (fun p => ![p.1, p.2]) (fun V hV => ?_) (fun p hp => ?_)
    (fun V _ => ?_) (fun p _ => rfl) fun V _ => rfl
  · exact mem_product.2 ⟨Fintype.mem_piFinset.1 hV 0, Fintype.mem_piFinset.1 hV 1⟩
  · exact Fintype.mem_piFinset.2 fun i => by
      fin_cases i
      exacts [(mem_product.1 hp).1, (mem_product.1 hp).2]
  · funext i
    fin_cases i <;> rfl

/-- The value of `F'` on the Hopf link coloured `V_α`, `V_β`, `α` not an integer. -/
theorem isRenormalizedValue_hopf (hr : 2 ≤ r) {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) (β : ℂ)
    {Λ : ClosedDiagram r}
    (hΛ : Λ.figure = (RibbonDiagramB.encircledStrand (typicalModule r α)
      (typicalModule r β)).closure.figure) :
    IsRenormalizedValue r Λ ((-1) ^ (r - 1) * r * qPow r (α * β)) := by
  rw [← modifiedDim_mul_sum_qPow hα]
  exact isRenormalizedValue_of_figure_eq_closure_typical hr (Or.inl hα) hΛ
    (eval_openHopf_typicalModule α β)

variable {V W : WeightModuleB r} {Λ : ClosedDiagram r}

/-- The value of `F'` on the Hopf link whose components carry the Kirby colours `Ω_α`, `Ω_β`. -/
theorem isKirbyColouredValue_hopf (hr : 2 ≤ r) {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) (β : ℂ)
    (hVW : V ≠ W) (hΛ : Λ.figure = (RibbonDiagramB.encircledStrand V W).closure.figure)
    {κ : Fin 2 → Fin Λ.graph.ribbons} (h0 : Λ.colouring.ribbon (κ 0) = V)
    (h1 : Λ.colouring.ribbon (κ 1) = W) :
    IsKirbyColouredValue r Λ κ ![α, β]
      (∑ k ∈ weightSet r, ∑ l ∈ weightSet r, modifiedDim r (α + k) * modifiedDim r (β + l) *
        ((-1) ^ (r - 1) * r * qPow r ((α + k) * (β + l)))) := by
  let g : WeightModuleB r → ℂ := Function.invFun (typicalModule r)
  have hg : ∀ a, g (typicalModule r a) = a :=
    Function.leftInverse_invFun (typicalModule_injective (NeZero.ne r))
  let y : WeightModuleB r → WeightModuleB r → ℂ := fun U U' =>
    (-1) ^ (r - 1) * r * qPow r (g U * g U')
  refine ⟨hr, fun X => y (X 0) (X 1), fun X hX => ?_, ?_⟩
  · obtain ⟨Λ', hΛ', hfig⟩ := RibbonDiagramB.exists_isRecolouring_hopf hVW hΛ h0 h1 X
    refine ⟨Λ', hΛ', ?_⟩
    obtain ⟨k, -, hk⟩ : ∃ k ∈ weightSet r, X 0 = typicalModule r (α + k) :=
      exists_of_mem_support_kirbyColor (Fintype.mem_piFinset.1 hX 0)
    obtain ⟨l, -, hl⟩ : ∃ l ∈ weightSet r, X 1 = typicalModule r (β + l) :=
      exists_of_mem_support_kirbyColor (Fintype.mem_piFinset.1 hX 1)
    rw [hk, hl] at hfig
    simp only [y, hk, hl, hg]
    exact isRenormalizedValue_hopf hr
      (fun n h => hα (n - k) (by push_cast; linear_combination h)) _ hfig
  · simp only [Fin.prod_univ_two]
    rw [sum_piFinset_fin_two _ fun U U' => kirbyColor r (![α, β] 0) U *
      kirbyColor r (![α, β] 1) U' * y U U']
    have e : ∀ U a, ((kirbyColor r β).sum fun U' b => a * b * y U U') =
        ∑ l ∈ weightSet r, a * modifiedDim r (β + l) * y U (typicalModule r (β + l)) := fun U a =>
      kirbyColor_sum β (fun U' b => a * b * y U U') (fun U' => by ring) fun U' b b' => by ring
    have h := kirbyColor_sum (r := r) α (fun U a => ∑ l ∈ weightSet r,
      a * modifiedDim r (β + l) * y U (typicalModule r (β + l))) (fun U => by simp)
      fun U a b => by simp only [add_mul, sum_add_distrib]
    simp only [y, hg] at h e
    exact h.symm.trans (sum_congr rfl fun U _ => (e U _).symm)

/-- The value of `F'` on the Hopf link with a component coloured `V_α`, the other carrying the
Kirby colour `Ω_β`. -/
theorem isKirbyColouredValue_hopf_loop (hr : 2 ≤ r) {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) (β : ℂ)
    (hW : typicalModule r α ≠ W)
    (hΛ : Λ.figure = (RibbonDiagramB.encircledStrand (typicalModule r α) W).closure.figure)
    {ρ : Fin Λ.graph.ribbons} (hρ : Λ.colouring.ribbon ρ = W) :
    IsKirbyColouredValue r Λ (fun _ : Fin 1 => ρ) (fun _ => β)
      (∑ l ∈ weightSet r, modifiedDim r (β + l) *
        ((-1) ^ (r - 1) * r * qPow r (α * (β + l)))) := by
  choose Λ' hΛ' hfig using fun l : ℤ => RibbonDiagramB.exists_isRecolouring_hopf_loop hW hΛ hρ
    fun _ => typicalModule r (β + l)
  exact isKirbyColouredValue_of_values hr ρ Λ' (fun l _ => hΛ' l) _
    fun l _ => isRenormalizedValue_hopf hr hα _ (hfig l)

end CGP

end
