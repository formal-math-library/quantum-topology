/-
Tests for the invariant of coloured links in the 3-sphere.
-/
import Canon.CGP.SphereLinkInvariant
import Canon.CGP.SurgeryInvariant
import Canon.CGP.TypicalInvariant.Sanity
import Canon.Lemmas.CGP.BraidClosureColours
import Canon.Lemmas.CGP.RenormalizedGraph
import Canon.Lemmas.CGP.SpherePresentation
import Canon.Lemmas.FurtherTheory.SphereLinkCut
import Canon.Lemmas.QuantumGroup.TypicalDegree
import Canon.Lemmas.RibbonDiagram.ZeroColour
import Canon.Lemmas.RibbonGraph.FamilyPieces
import Canon.Lemmas.QuantumGroup.UnrolledDimension
import Canon.Lemmas.RibbonDiagram.LinkCode

/-!
# Tests for `CGP.IsSphereLinkValue`

* The link with `CGP.IsSurgeryValue`: a value is a value of the surgery invariant of the triple
  that the diagram draws in the 3-sphere, with every compatible class, whatever the colours of
  the components; for odd `r` the unknot coloured `V_0` with the class `0` is such a triple.
* The link with `CGP.IsRenormalizedInvariant`, and uniqueness up to isotopy.
* Existence: the invariant is a function on the links of the source: every diagram of a link with
  at least one component, all whose colours are typical, has exactly one value, whether or not it
  is written as a closure; in particular the closure of every braid with one colour `V_α`.
* The connected sum along a colour `V_α`: the value is `d(α)⁻¹` times the product of the values.
* The multilinear extension: when a component is coloured by a formal linear combination of
  typical colours, the value `CGP.IsColouredValue` of the renormalised invariant is the same
  combination of the values on the links with one colour on each component.
* Values: `d(α)` on the unknot coloured `V_α`, so `-1` for `r = 2` and `α = 0`;
  `d(α) q^{(α² - (r - 1)²) / 2}` with one positive twist; `(-1)^{r-1} r q^{αβ}` on the Hopf
  link coloured `V_α`, `V_β`.
* The axioms of the source for coloured links that can be seen on these diagrams: split links
  have the value `0`, and the framing `-1` gives the inverse power of `q` to the framing `1`.
* A colouring by different typical colours, one generic and one in `rℤ`: the Hopf link coloured
  `V_α`, `V_0` has the value `(-1)^{r-1} r`.
* For `r = 4` the unknot has its value too; the surgery invariant needs `4 ∤ r`.
* Non-examples: any diagram for `r = 1`; the empty link; a diagram with a strand, such as the Hopf
  link with a component, coloured `V_n`, `n` an integer that is no multiple of `r`, or coloured by
  the trivial module; a circle with a coupon, which is no link.
-/

namespace CGP

open CategoryTheory MonoidalCategory QuantumGroup UnrolledSl2 WeightModuleB RibbonDiagramB

variable {r : ℕ} [NeZero r]

/-! ### The links with the other notions -/

/-- A value of the invariant of a coloured link of the 3-sphere is a value of `F'` on the link. -/
theorem IsSphereLinkValue.isRenormalizedInvariant
    {D : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    {x : ℂ} (h : IsSphereLinkValue r D x) : IsRenormalizedInvariant r D x :=
  h.2.2

/-- All colours of a link with a value have the dimension `r`, as the typical modules have. -/
theorem finrank_of_mem_strandColours
    {D : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    {x : ℂ} (h : IsSphereLinkValue r D x) :
    ∀ V ∈ strandColours D, Module.finrank ℂ V.obj.V = r := fun V hV => by
  obtain ⟨α, -, rfl⟩ := h.2.1 V hV
  exact Module.finrank_fin_fun ℂ

/-- On isotopic diagrams of coloured links the invariant has at most one value. -/
theorem IsSphereLinkValue.unique
    {D D' : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    {x x' : ℂ} (h : IsSphereLinkValue r D x) (h' : IsSphereLinkValue r D' x')
    (hD : IsotopicB D D') : x = x' :=
  h.isRenormalizedInvariant.unique h'.isRenormalizedInvariant hD

/-- The invariant is carried along isotopies: a diagram that draws a link in the same colours and
is isotopic to one with the value `x` has the value `x`, whether or not it is written as the
closure of a diagram with two ends. -/
theorem IsSphereLinkValue.of_isotopic
    {D D' : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    {x : ℂ} (h : IsSphereLinkValue r D x) (hD : IsotopicB D D')
    (hlink : LinkPicture.NoCoupon D') (hcol : strandColours D' ⊆ strandColours D) :
    IsSphereLinkValue r D' x :=
  ⟨LinkPicture.linkCode_isSome_of_noCoupon _ hlink,
    fun V hV => h.2.1 V (hcol hV), h.isRenormalizedInvariant.of_isotopic hD⟩

/-- **The link with the surgery invariant.**  Let the ribbon diagram `Λ` of the cube draw the
link that is the closure of `T`, its components coloured as in it, and let the class `w` of the
complement of the graph that `Λ` draws in the 3-sphere be compatible with the colours.  Then a
value of the invariant of the coloured link is a value of `N(S³, T, w)`. -/
theorem IsSphereLinkValue.isSurgeryValue (h4 : ¬ 4 ∣ r) {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r)
    {T : RibbonDiagramB (WeightModuleB r) (FreeMonoidalCategory.of (typicalModule r α, true))
      (FreeMonoidalCategory.of (typicalModule r α, true))} {x : ℂ}
    (h : IsSphereLinkValue r T.closure x)
    (Λ : RibbonGraphB.Diagram
      (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
      RibbonGraphB.Boundary.empty)
    (hΛ : Λ.figure = T.closure.figure)
    (w : AlgebraicTopology.singularCohomologyB ℤ ↥((RibbonGraphB.sphereGraph Λ).support)ᶜ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (hw : IsCompatible r (RibbonGraphB.sphereGraph Λ) w) :
    IsSurgeryValue r (RibbonGraphB.sphereGraph Λ) w x := by
  obtain ⟨-, hS, hF⟩ := h
  have hr : 2 ≤ r := hF.1
  obtain ⟨c, hc⟩ := (typicalModule_smul_id_bijective (NeZero.pos r) α).2
    (RibbonDiagramB.eval (WeightModuleB.twist r) T)
  have h0 : IsRenormalizedInvariant r T.closure (modifiedDim r α * c) :=
    ⟨hr, α, hα, T, c, IsotopicB.refl _, hc.symm, rfl⟩
  obtain rfl := hF.unique h0 (IsotopicB.refl _)
  obtain ⟨ρ⟩ := RibbonDiagramB.nonempty_ribbons_of_figure_eq_closure _ Λ hΛ
  choose g hgt hg using fun ρ => hS (Λ.colouring.ribbon ρ)
    (RibbonDiagramB.colours_figure_subset_strandColours _
      (hΛ ▸ (RibbonGraphB.Diagram.colours_figure Λ).symm ▸ ⟨ρ, rfl⟩))
  exact isSurgeryValue_sphereGraph_of_isCompatible h4 Λ hw
    (fun ρ => ((g ρ + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (fun ρ a ha => (hasDegree_typicalModule_iff r (g ρ) a).1 (hg ρ ▸ ha))
    ⟨ρ, hg ρ ▸ WeightModuleB.projective_typicalModule (hgt ρ)⟩ (fun i : Fin 0 => i.elim0)
    (isRenormalizedValue_of_figure_eq_closure_typical hr hα hΛ hc.symm)

/-! ### Existence -/

/-- Real examples: for `r ≥ 2`, the closure of every braid coloured by a
module `V_α`, `α ∈ (ℂ ∖ ℤ) ∪ rℤ`, has exactly one value. -/
theorem existsUnique_isSphereLinkValue_braidClosure (hr : 2 ≤ r) {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) {m : ℕ}
    (w : List (Fin (m + 1 - 1) × Bool)) :
    ∃! x : ℂ, IsSphereLinkValue r (braidClosure (typicalModule r α) w) x := by
  obtain ⟨x, hx⟩ := exists_isRenormalizedInvariant_closure hr hα
    (braidTangle (typicalModule r α) w)
  exact ⟨x, ⟨linkCode_braidClosure_isSome _ w,
      fun V hV => ⟨α, hα, strandColours_braidClosure_subset _ w hV⟩, hx⟩,
    fun y hy => hy.isRenormalizedInvariant.unique hx (IsotopicB.refl _)⟩

/-- Real examples with several colours: for `r ≥ 2`, a link whose components
are coloured by modules `V_β` with typical `β`, possibly different ones, cut at a strand coloured
`V_α`, has exactly one value. -/
theorem existsUnique_isSphereLinkValue_closure (hr : 2 ≤ r) {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r)
    (T : RibbonDiagramB (WeightModuleB r) (FreeMonoidalCategory.of (typicalModule r α, true))
      (FreeMonoidalCategory.of (typicalModule r α, true)))
    (hlink : LinkPicture.NoCoupon T.closure)
    (hcol : ∀ V ∈ strandColours T.closure,
      ∃ β : ℂ, ((∀ n : ℤ, β ≠ n) ∨ ∃ n : ℤ, β = n * r) ∧ V = typicalModule r β) :
    ∃! x : ℂ, IsSphereLinkValue r T.closure x := by
  obtain ⟨x, hx⟩ := exists_isRenormalizedInvariant_closure hr hα T
  exact ⟨x, ⟨LinkPicture.linkCode_isSome_of_noCoupon _ hlink, hcol, hx⟩,
    fun y hy => hy.isRenormalizedInvariant.unique hx (IsotopicB.refl _)⟩

/-- The value depends only on the coloured link: isotopic diagrams without coupons have the same
values, the colours of the strands being carried along the isotopy. -/
theorem isSphereLinkValue_iff_of_isotopicB
    {D D' : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hD : IsotopicB D D') (hlink : LinkPicture.NoCoupon D) (hlink' : LinkPicture.NoCoupon D')
    (x : ℂ) : IsSphereLinkValue r D x ↔ IsSphereLinkValue r D' x :=
  ⟨fun h => h.of_isotopic hD hlink' hD.strandColours_eq.symm.subset,
    fun h => h.of_isotopic hD.symm hlink hD.strandColours_eq.subset⟩

/-- **The invariant is a function on the links of the source.**  For `r ≥ 2`, every diagram of a
framed oriented link of the 3-sphere with at least one strand, whose colours are modules `V_β`
with `β` in `(ℂ ∖ ℤ) ∪ rℤ`, has exactly one value, whether or not it is written as a closure. -/
theorem existsUnique_isSphereLinkValue (hr : 2 ≤ r)
    (D : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (hlink : LinkPicture.NoCoupon D) (hne : (strandColours D).Nonempty)
    (hcol : ∀ V ∈ strandColours D,
      ∃ β : ℂ, ((∀ n : ℤ, β ≠ n) ∨ ∃ n : ℤ, β = n * r) ∧ V = typicalModule r β) :
    ∃! x : ℂ, IsSphereLinkValue r D x := by
  obtain ⟨W, hW⟩ := hne
  obtain ⟨V, ⟨β, hβ, rfl⟩, T, hT⟩ := FurtherTheory.exists_closure_isotopic_of_mem_strandColours
    (I := fun V => ∃ β : ℂ, ((∀ n : ℤ, β ≠ n) ∨ ∃ n : ℤ, β = n * r) ∧ V = typicalModule r β)
    D hW (hcol W hW)
  obtain ⟨x, hx⟩ := exists_isRenormalizedInvariant_closure hr hβ T
  exact ⟨x, ⟨LinkPicture.linkCode_isSome_of_noCoupon _ hlink, hcol, hx.of_isotopic hT⟩,
    fun y hy => hy.isRenormalizedInvariant.unique hx hT.symm⟩

/-- **Connected sum.**  Two links cut on components of the same colour `V_α` and joined there
have the value `d(α)⁻¹ x₁ x₂`, where `x₁` and `x₂` are their values. -/
theorem IsSphereLinkValue.connectedSum {α : ℂ} (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r)
    {T₁ T₂ : RibbonDiagramB (WeightModuleB r) (FreeMonoidalCategory.of (typicalModule r α, true))
      (FreeMonoidalCategory.of (typicalModule r α, true))} {x₁ x₂ : ℂ}
    (h₁ : IsSphereLinkValue r T₁.closure x₁) (h₂ : IsSphereLinkValue r T₂.closure x₂) :
    IsSphereLinkValue r (T₁.comp T₂).closure ((modifiedDim r α)⁻¹ * x₁ * x₂) := by
  have hr : 2 ≤ r := h₁.2.2.1
  have hd : modifiedDim r α ≠ 0 := ModifiedDim.ne_zero (NeZero.ne r) hα
  obtain ⟨c₁, hc₁⟩ := (typicalModule_smul_id_bijective (NeZero.pos r) α).2
    (RibbonDiagramB.eval (WeightModuleB.twist r) T₁)
  obtain ⟨c₂, hc₂⟩ := (typicalModule_smul_id_bijective (NeZero.pos r) α).2
    (RibbonDiagramB.eval (WeightModuleB.twist r) T₂)
  obtain rfl := h₁.isRenormalizedInvariant.unique
    (⟨hr, α, hα, T₁, c₁, IsotopicB.refl _, hc₁.symm, rfl⟩ :
      IsRenormalizedInvariant r T₁.closure _) (IsotopicB.refl _)
  obtain rfl := h₂.isRenormalizedInvariant.unique
    (⟨hr, α, hα, T₂, c₂, IsotopicB.refl _, hc₂.symm, rfl⟩ :
      IsRenormalizedInvariant r T₂.closure _) (IsotopicB.refl _)
  obtain ⟨-, ⟨⟨n₁, -⟩, -⟩, -, -⟩ := LinkPicture.noCoupon_of_linkCode_isSome _ h₁.1
  obtain ⟨-, ⟨⟨n₂, -⟩, -⟩, -, -⟩ := LinkPicture.noCoupon_of_linkCode_isSome _ h₂.1
  refine ⟨LinkPicture.linkCode_isSome_of_noCoupon _
    ⟨trivial, ⟨⟨⟨n₁, n₂⟩, trivial⟩, trivial⟩, trivial, trivial⟩, fun V hV => ?_, hr, α, hα,
    T₁.comp T₂, c₁ * c₂, IsotopicB.refl _, ?_, ?_⟩
  · have hV' : V ∈ strandColours T₁.closure ∨ V ∈ strandColours T₂.closure := by
      simp only [RibbonDiagramB.closure, RibbonDiagramB.nestedCup, RibbonDiagramB.nestedCap,
        RibbonDiagramB.dualRow, strandColours, Set.mem_union] at hV ⊢
      tauto
    exact hV'.elim (h₁.2.1 V) (h₂.2.1 V)
  · rw [RibbonDiagramB.eval_comp, ← hc₁, ← hc₂]
    erw [Linear.smul_comp, Category.id_comp, smul_smul]
    rfl
  · field_simp

/-- **The link with the multilinear extension.**  The renormalised invariant is extended to
formal linear combinations of colours by `CGP.IsColouredValue`.  Let the diagrams `T U` differ
only by the colour `U` of their strand, let `c` be a formal combination of typical colours, and
let `y U` be the value of the link drawn by the closure of `T U`.  Then the knot coloured by `c`
has the value `∑_U c(U) y(U)`. -/
theorem isColouredValue_sum_isSphereLinkValue (hr : 2 ≤ r)
    (T : ∀ U : WeightModuleB r, RibbonDiagramB (WeightModuleB r) (FreeMonoidalCategory.of (U, true))
      (FreeMonoidalCategory.of (U, true)))
    (hT2 : ∀ U, (T U).figure.2 = ∅) (hTh : ∀ U, RibbonGraphB.Figure.horizontal (T U).figure = ∅)
    (hTp : ∀ U X, (T U).figure = RibbonGraphB.Figure.paint U (T X).figure)
    (hTd : ∀ U, (T U).IsDrawn) {X : WeightModuleB r} {Λ : ClosedDiagram r}
    (hΛ : Λ.figure = (T X).closure.figure) (κ : Fin 1 → Fin Λ.graph.ribbons)
    (c : WeightModuleB r →₀ ℂ) (y : WeightModuleB r → ℂ)
    (hc : ∀ U ∈ c.support, ∃ α : ℂ, ((∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) ∧
      U = typicalModule r α)
    (hy : ∀ U ∈ c.support, IsSphereLinkValue r (T U).closure (y U)) :
    IsColouredValue r Λ κ (fun _ => c) (c.sum fun U a => a * y U) := by
  obtain ⟨t, ht⟩ := exists_isModifiedTrace r
  refine isColouredValue_closure_family hr T hT2 hTh hTp hTd hΛ κ c ht y fun U hU => ?_
  obtain ⟨α, hα, rfl⟩ := hc U hU
  have hP : isProjective (WeightModuleB r) (typicalModule r α) := projective_typicalModule hα
  exact ⟨hP, ((RibbonDiagramB.isRenormalizedValue_closure_iff ht.1 ⟨_, hP⟩ _ _).1
    ((hy _ hU).isRenormalizedInvariant.isRenormalizedValue ht)).symm⟩

/-! ### Values -/

/-- The strands of the unknot coloured `V_α` have the colour `V_α`. -/
theorem strandColours_unknot_subset (V : WeightModuleB r) :
    strandColours (closure (RibbonDiagramB.id (FreeMonoidalCategory.of (V, true)))) ⊆
      ({V} : Set (WeightModuleB r)) := by
  simp only [RibbonDiagramB.closure, RibbonDiagramB.nestedCup, RibbonDiagramB.nestedCap,
    RibbonDiagramB.dualRow, strandColours, endColours_of, Set.union_subset_iff, Set.Subset.rfl,
    and_self]

/-- For `r ≥ 2` the unknot coloured `V_α` has exactly one value, `d(α)`. -/
theorem isSphereLinkValue_unknot_iff (hr : 2 ≤ r) {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) (x : ℂ) :
    IsSphereLinkValue r
        (closure (RibbonDiagramB.id (FreeMonoidalCategory.of (typicalModule r α, true)))) x ↔
      x = modifiedDim r α := by
  refine ⟨fun h => (isRenormalizedInvariant_unknot_iff hr hα x).1 h.isRenormalizedInvariant,
    fun h => ⟨LinkPicture.linkCode_isSome_of_noCoupon _ ?_, fun V hV => ⟨α, hα,
      strandColours_unknot_subset _ hV⟩, (isRenormalizedInvariant_unknot_iff hr hα x).2 h⟩⟩
  exact ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩, trivial, trivial⟩

/-- For `r = 2` the unknot coloured `V_0` has the value `-1`. -/
theorem isSphereLinkValue_two_unknot_zero :
    IsSphereLinkValue 2
      (closure (RibbonDiagramB.id (FreeMonoidalCategory.of (typicalModule 2 0, true)))) (-1) := by
  refine (isSphereLinkValue_unknot_iff le_rfl (Or.inr ⟨0, by simp⟩) _).2 ?_
  rw [modifiedDim_zero_right]
  norm_num

/-- For `r = 4` the unknot coloured `V_0` has a value, `d(0)`: in the sphere no congruence on the
level is asked. -/
theorem isSphereLinkValue_four_unknot_zero :
    IsSphereLinkValue 4
      (closure (RibbonDiagramB.id (FreeMonoidalCategory.of (typicalModule 4 0, true))))
      (modifiedDim 4 0) :=
  (isSphereLinkValue_unknot_iff (by norm_num) (Or.inr ⟨0, by simp⟩) _).2 rfl

/-- For `r ≥ 2` the unknot with one positive twist coloured `V_α` has
exactly one value, `d(α) q^{(α² - (r - 1)²) / 2}`: the framing is seen. -/
theorem isSphereLinkValue_closure_twist_iff (hr : 2 ≤ r) {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) (x : ℂ) :
    IsSphereLinkValue r
        (closure (RibbonDiagramB.twist (FreeMonoidalCategory.of (typicalModule r α, true)))) x ↔
      x = modifiedDim r α * qPow r ((α ^ 2 - ((r : ℂ) - 1) ^ 2) / 2) := by
  refine ⟨fun h => (isRenormalizedInvariant_closure_twist_iff hr hα x).1 h.isRenormalizedInvariant,
    fun h => ⟨LinkPicture.linkCode_isSome_of_noCoupon _ ?_, fun V hV => ⟨α, hα, ?_⟩,
      (isRenormalizedInvariant_closure_twist_iff hr hα x).2 h⟩⟩
  · exact ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩, trivial, trivial⟩
  · simp only [RibbonDiagramB.closure, RibbonDiagramB.nestedCup, RibbonDiagramB.nestedCap,
      RibbonDiagramB.dualRow, strandColours, endColours_of, Set.union_self] at hV
    exact hV

/-- For `r ≥ 2` the Hopf link coloured `V_α`, `V_β` has exactly one value,
`(-1)^{r-1} r q^{αβ}`. -/
theorem isSphereLinkValue_hopf_iff (hr : 2 ≤ r) {α β : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r)
    (hβ : (∀ n : ℤ, β ≠ n) ∨ ∃ n : ℤ, β = n * r) (x : ℂ) :
    IsSphereLinkValue r (Links.hopf (typicalModule r α) (typicalModule r β)) x ↔
      x = (-1) ^ (r - 1) * r * qPow r (α * β) := by
  refine ⟨fun h => (isRenormalizedInvariant_hopf_iff hr hα β x).1 h.isRenormalizedInvariant,
    fun h => ⟨LinkPicture.linkCode_isSome_of_noCoupon _ ?_, fun V hV => ?_,
      (isRenormalizedInvariant_hopf_iff hr hα β x).2 h⟩⟩
  · simp only [Links.hopf, Links.closeSecond, Links.capRight, Links.pos, RibbonDiagramB.closure,
      RibbonDiagramB.nestedCup, RibbonDiagramB.nestedCap, LinkPicture.NoCoupon, and_self]
  · have hV' : V ∈ ({typicalModule r α, typicalModule r β} : Set (WeightModuleB r)) := by
      simp only [Links.hopf, Links.closeSecond, Links.capRight, Links.pos, Links.neg,
        RibbonDiagramB.closure, RibbonDiagramB.nestedCup, RibbonDiagramB.nestedCap,
        RibbonDiagramB.dualRow, strandColours, endColours_tensor, endColours_of, endColours_unit,
        Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hV
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rcases hV' with rfl | rfl
    · exact ⟨α, hα, rfl⟩
    · exact ⟨β, hβ, rfl⟩

/-- The multilinear extension on a real example: the unknot with the framing `0` coloured by the
Kirby colour `Ω_α = ∑_k d(α + k) [α + k]`, `α` not an integer, has the value
`∑_k d(α + k) N_r(u_{α + k})`, that is `∑_k d(α + k)²`. -/
theorem isKirbyColouredValue_unknot_sum (hr : 2 ≤ r) {α : ℂ} (hα : ∀ n : ℤ, α ≠ n)
    (X : WeightModuleB r) {Λ : ClosedDiagram r}
    (hΛ : Λ.figure = (RibbonDiagramB.id (FreeMonoidalCategory.of (X, true))).closure.figure)
    (κ : Fin 1 → Fin Λ.graph.ribbons) :
    IsKirbyColouredValue r Λ κ (fun _ => α)
      (∑ k ∈ weightSet r, modifiedDim r (α + k) * modifiedDim r (α + k)) := by
  classical
  have hα' : ∀ k : ℤ, (∀ n : ℤ, α + k ≠ n) ∨ ∃ n : ℤ, α + k = n * r := fun k =>
    Or.inl fun n hn => hα (n - k) (by push_cast; linear_combination hn)
  have hy : ∀ U : WeightModuleB r, ∃ y : ℂ, ∀ k : ℤ, U = typicalModule r (α + k) →
      y = modifiedDim r (α + k) := fun U => by
    by_cases h : ∃ k : ℤ, U = typicalModule r (α + k)
    · obtain ⟨k, rfl⟩ := h
      refine ⟨modifiedDim r (α + k), fun j hj => ?_⟩
      rw [typicalModule_injective (NeZero.ne r) hj]
    · exact ⟨0, fun k hk => absurd ⟨k, hk⟩ h⟩
  choose y hy using hy
  have h := isColouredValue_sum_isSphereLinkValue hr
    (fun U => RibbonDiagramB.id (FreeMonoidalCategory.of (U, true)))
    (fun _ => RibbonDiagramB.figure_id_snd _) (fun _ => RibbonDiagramB.horizontal_figure_id _)
    (fun U X => RibbonDiagramB.paint_figure_id U X true) (fun _ => RibbonDiagramB.isDrawn_id _)
    hΛ κ (kirbyColor r α) y (fun U hU => by
      obtain ⟨k, -, rfl⟩ := exists_of_mem_support_kirbyColor hU
      exact ⟨α + k, hα' k, rfl⟩) fun U hU => by
      obtain ⟨k, -, rfl⟩ := exists_of_mem_support_kirbyColor hU
      exact (isSphereLinkValue_unknot_iff hr (hα' k) _).2 (hy _ k rfl)
  have hsum : ((kirbyColor r α).sum fun U a => a * y U) =
      ∑ k ∈ weightSet r, modifiedDim r (α + k) * modifiedDim r (α + k) := by
    rw [kirbyColor, ← Finsupp.sum_finsetSum_index (fun U => zero_mul (y U))
      (fun U a b => add_mul a b (y U))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finsupp.sum_single_index (zero_mul _), hy _ k rfl]
  rwa [hsum] at h

/-- The Hopf link with one generic colour and the colour of Kashaev, `V_α` and `V_0`, has the
value `(-1)^{r-1} r`, whatever `α` is. -/
theorem isSphereLinkValue_hopf_zero_right (hr : 2 ≤ r) {α : ℂ}
    (hα : ∀ n : ℤ, α ≠ n) :
    IsSphereLinkValue r (Links.hopf (typicalModule r α) (typicalModule r 0))
      ((-1) ^ (r - 1) * r) := by
  refine (isSphereLinkValue_hopf_iff hr (Or.inl hα) (Or.inr ⟨0, by simp⟩) _).2 ?_
  simp [qPow]

/-- The diagram of two unlinked circles coloured `V` and `W`: two vertical strands, the second
closed on its right and then the first. -/
theorem noCoupon_closeSecond_id (V W : WeightModuleB r) :
    LinkPicture.NoCoupon (closure (Links.closeSecond
      (RibbonDiagramB.id ((Links.pos V).tensor (Links.pos W))))) := by
  simp only [Links.closeSecond, Links.capRight, RibbonDiagramB.closure,
    RibbonDiagramB.nestedCup, RibbonDiagramB.nestedCap, LinkPicture.NoCoupon, and_self]

/-- **Split links.**  Two unlinked circles coloured `V_α` and `V_β` have exactly one value, `0`:
the quantum dimension of `V_β` vanishes, and `F'` of a link is not the product of the modified
dimensions of its components. -/
theorem isSphereLinkValue_split_iff (hr : 2 ≤ r) {α β : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r)
    (hβ : (∀ n : ℤ, β ≠ n) ∨ ∃ n : ℤ, β = n * r) (x : ℂ) :
    IsSphereLinkValue r (closure (Links.closeSecond
        (RibbonDiagramB.id ((Links.pos (typicalModule r α)).tensor
          (Links.pos (typicalModule r β)))))) x ↔ x = 0 := by
  have hF : IsRenormalizedInvariant r (closure (Links.closeSecond
      (RibbonDiagramB.id ((Links.pos (typicalModule r α)).tensor
        (Links.pos (typicalModule r β)))))) 0 := by
    refine ⟨hr, α, hα, _, 0, IsotopicB.refl _, ?_, (mul_zero _).symm⟩
    rw [Links.eval_closeSecond, zero_smul]
    exact rightPartialTrace_id_typicalModule _ ribbonSum_twist hr _ β
  refine ⟨fun h => h.isRenormalizedInvariant.unique hF (IsotopicB.refl _),
    fun h => ⟨LinkPicture.linkCode_isSome_of_noCoupon _ (noCoupon_closeSecond_id _ _),
      fun V hV => ?_, h ▸ hF⟩⟩
  have hV' : V ∈ ({typicalModule r α, typicalModule r β} : Set (WeightModuleB r)) := by
    simp only [Links.closeSecond, Links.capRight, Links.pos, Links.neg, RibbonDiagramB.closure,
      RibbonDiagramB.nestedCup, RibbonDiagramB.nestedCap, RibbonDiagramB.dualRow, strandColours,
      endColours_tensor, endColours_of, endColours_unit, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_empty_iff_false] at hV
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rcases hV' with rfl | rfl
  · exact ⟨α, hα, rfl⟩
  · exact ⟨β, hβ, rfl⟩

/-- The unknot with one negative twist coloured `V_α` has exactly one value,
`d(α) q^{-(α² - (r - 1)²) / 2}`: the mirror image of the value with the framing `1`. -/
theorem isSphereLinkValue_closure_twistInv_iff (hr : 2 ≤ r) {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) (x : ℂ) :
    IsSphereLinkValue r
        (closure (RibbonDiagramB.twistInv (FreeMonoidalCategory.of (typicalModule r α, true)))) x ↔
      x = modifiedDim r α * qPow r (-((α ^ 2 - ((r : ℂ) - 1) ^ 2) / 2)) := by
  set a : ℂ := (α ^ 2 - ((r : ℂ) - 1) ^ 2) / 2
  have hinv : (WeightModuleB.twist r).inv.app (typicalModule r α) =
      qPow r (-a) • 𝟙 (typicalModule r α) := by
    have h1 : (WeightModuleB.twist r).inv.app (typicalModule r α) ≫
        (qPow r a • 𝟙 (typicalModule r α)) = 𝟙 (typicalModule r α) := by
      rw [← twist_hom_app_typicalModule_eq_smul]
      exact (WeightModuleB.twist r).inv_hom_id_app (typicalModule r α)
    erw [Linear.comp_smul, Category.comp_id] at h1
    conv_rhs => rw [← h1]
    rw [smul_smul, ← QPow.add, neg_add_cancel]
    simp [qPow]
  have hF : IsRenormalizedInvariant r
      (closure (RibbonDiagramB.twistInv (FreeMonoidalCategory.of (typicalModule r α, true))))
      (modifiedDim r α * qPow r (-a)) :=
    ⟨hr, α, hα, RibbonDiagramB.twistInv _, _, IsotopicB.refl _, hinv, rfl⟩
  refine ⟨fun h => h.isRenormalizedInvariant.unique hF (IsotopicB.refl _),
    fun h => ⟨LinkPicture.linkCode_isSome_of_noCoupon _ ?_, fun V hV => ⟨α, hα, ?_⟩,
      h ▸ hF⟩⟩
  · exact ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩, trivial, trivial⟩
  · simp only [RibbonDiagramB.closure, RibbonDiagramB.nestedCup, RibbonDiagramB.nestedCap,
      RibbonDiagramB.dualRow, strandColours, endColours_of, Set.union_self] at hV
    exact hV

/-! ### Non-examples -/

/-- For `r = 1` no link has a value. -/
theorem not_isSphereLinkValue_one
    (D : RibbonDiagramB (WeightModuleB 1) FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (x : ℂ) : ¬ IsSphereLinkValue 1 D x :=
  fun h => not_isRenormalizedInvariant_one D x h.isRenormalizedInvariant

/-- A diagram with a strand coloured `V_n`, `n` an integer that is no multiple of `r`, has no
value: `N_r` asks every colour of the link to be one of the typical colours. -/
theorem not_isSphereLinkValue_of_intCast_mem {n : ℤ} (hn : ¬ (r : ℤ) ∣ n)
    (D : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (hD : typicalModule r (n : ℂ) ∈ strandColours D) (x : ℂ) : ¬ IsSphereLinkValue r D x := by
  intro h
  obtain ⟨γ, hγ, hV⟩ := h.2.1 _ hD
  have hγn : γ = n := typicalModule_injective (NeZero.ne r) hV.symm
  rcases hγ with hγ | ⟨m, hm⟩
  · exact hγ n hγn
  · rw [hγn] at hm
    have h1 : n = m * r := by exact_mod_cast hm
    exact hn ⟨m, by rw [h1]; ring⟩

/-- So the Hopf link with one component coloured `V_n` has no value, although cutting the other
component gives a number. -/
theorem not_isSphereLinkValue_hopf_intCast (α : ℂ) {n : ℤ} (hn : ¬ (r : ℤ) ∣ n) (x : ℂ) :
    ¬ IsSphereLinkValue r (Links.hopf (typicalModule r α) (typicalModule r (n : ℂ))) x :=
  not_isSphereLinkValue_of_intCast_mem hn _ (by
    simp only [Links.hopf, Links.closeSecond, Links.pos, Links.neg, RibbonDiagramB.closure,
      strandColours, Set.mem_union, Set.mem_singleton_iff, true_or, or_true]) x

/-- Every component is coloured by some `V_β`, of dimension `r`: a diagram with a strand coloured by
the trivial module, of dimension one, has no value. -/
theorem not_isSphereLinkValue_of_unit_mem (hr : 2 ≤ r)
    (D : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (hD : 𝟙_ (WeightModuleB r) ∈ strandColours D) (x : ℂ) : ¬ IsSphereLinkValue r D x := by
  intro h
  have h1 : 1 = r := (Module.finrank_self ℂ).symm.trans (finrank_of_mem_strandColours h _ hD)
  omega

/-- So the Hopf link with one component coloured by the trivial module has no value, although
cutting the other component gives a number. -/
theorem not_isSphereLinkValue_hopf_unit (hr : 2 ≤ r) (α x : ℂ) :
    ¬ IsSphereLinkValue r (Links.hopf (typicalModule r α) (𝟙_ (WeightModuleB r))) x :=
  not_isSphereLinkValue_of_unit_mem hr _ (by
    simp only [Links.hopf, Links.closeSecond, Links.pos, Links.neg, RibbonDiagramB.closure,
      strandColours, Set.mem_union, Set.mem_singleton_iff, true_or, or_true]) x

/-- The empty link has no value: it has no component to cut. -/
theorem not_isSphereLinkValue_empty (x : ℂ) :
    ¬ IsSphereLinkValue r
      (RibbonDiagramB.id (FreeMonoidalCategory.unit :
        FreeMonoidalCategory (WeightModuleB r × Bool))) x := by
  rintro ⟨-, -, -, α, -, T, -, hT, -, -⟩
  have h := mem_strandColours_closure T
  rw [hT.strandColours_eq] at h
  simp only [strandColours, endColours_unit, Set.mem_empty_iff_false] at h

/-- For odd `r` the link with the surgery invariant has an instance: the unknot coloured `V_0`
with the class `0` is a compatible triple, and its value is `d(0)`. -/
theorem exists_isSurgeryValue_unknot_zero (hodd : Odd r) (hr : 2 ≤ r) :
    ∃ Λ : RibbonGraphB.Diagram
      (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
      RibbonGraphB.Boundary.empty,
      Λ.figure =
        (RibbonDiagramB.id (FreeMonoidalCategory.of (typicalModule r 0, true))).closure.figure ∧
      IsSurgeryValue r (RibbonGraphB.sphereGraph Λ) 0 (modifiedDim r 0) := by
  have h0 : (∀ n : ℤ, (0 : ℂ) ≠ n) ∨ ∃ n : ℤ, (0 : ℂ) = n * r := Or.inr ⟨0, by simp⟩
  obtain ⟨Λ, hΛ⟩ :=
    (RibbonDiagramB.isDrawn_id (FreeMonoidalCategory.of (typicalModule r 0, true))).closure
  have h4 : ¬ 4 ∣ r := by
    obtain ⟨k, hk⟩ := hodd
    omega
  refine ⟨Λ, hΛ, ((isSphereLinkValue_unknot_iff hr h0 _).2 rfl).isSurgeryValue h4 h0 Λ hΛ 0
    (isCompatible_zero (RibbonGraphB.sphereDrawing Λ) fun ρ => ?_)⟩
  have hmem := colours_figure_closure_id_subset (typicalModule r 0)
    (hΛ ▸ (RibbonGraphB.Diagram.colours_figure Λ).symm ▸ ⟨ρ, rfl⟩ :
      Λ.colouring.ribbon ρ ∈ _)
  rw [show (RibbonGraphB.sphereDrawing Λ).diagram.colouring.ribbon ρ = typicalModule r 0 from hmem]
  exact hasDegree_zero_typicalModule_zero hodd

/-- A circle with a coupon is not a link and has no value. -/
theorem not_isSphereLinkValue_closure_coupon (α : ℂ)
    (f : typicalModule r α ⟶ typicalModule r α) (x : ℂ) :
    ¬ IsSphereLinkValue r (closure (RibbonDiagramB.coupon
      (FreeMonoidalCategory.of (typicalModule r α, true))
      (FreeMonoidalCategory.of (typicalModule r α, true)) f)) x := by
  intro h
  obtain ⟨-, ⟨⟨hf, -⟩, -⟩, -⟩ := LinkPicture.noCoupon_of_linkCode_isSome _ h.1
  exact hf

end CGP
