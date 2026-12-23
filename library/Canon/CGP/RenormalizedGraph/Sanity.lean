/-
Tests for the renormalised invariant of ribbon graphs of the cube coloured by weight modules.
-/
import Canon.CGP.RenormalizedGraph
import Canon.Lemmas.CGP.HopfRecolouring
import Canon.Lemmas.CGP.RenormalizedGraph
import Canon.Lemmas.CGP.RenormalizedUnique
import Canon.Lemmas.CGP.RoundAnnulusValue
import Canon.Lemmas.RibbonGraph.DumbbellSlide
import Canon.Lemmas.RibbonGraph.TurnedAnnulus

/-!
# Tests for `CGP.IsRenormalizedValue` and `CGP.IsKirbyColouredValue`

* The modified trace exists and is unique; its values on the scalars and on the twist of `V_α`;
  on a retract of `V_α ⊗ W` it is computed through `V_α`; twice the modified trace is not the
  modified trace.
* Recolouring: no ribbon recoloured means the same figure; the unknot coloured `X` recoloured by
  `V` is the unknot coloured `V`; the Hopf link coloured `V`, `W` recoloured by `X`, `Y` is the
  Hopf link coloured `X`, `Y`, in this order; one ribbon cannot be recoloured by two colours;
  closed ribbons can always be recoloured.
* Real graphs: the closure of every expression in strands, crossings, twists, cups and caps is
  drawn by a ribbon diagram of the cube; the unknot is a closed ribbon diagram with one ribbon;
  the Hopf link is a closed ribbon diagram.
* Values, each on a ribbon graph of the cube that is exhibited: the closure of an expression
  `T` cut on an edge coloured `V_α` has the value `d(α) ⟨T⟩`; the unknot coloured `V_α` with
  framing `0` has the value `d(α)`, with one full twist the modified trace of the twist, which
  is `d(α) θ_α`; the Hopf link coloured `V_α`, `V_β` has the value `(-1)^(r - 1) r q^(α β)`.
* Kirby colours: with no component the values are those of `F'`; for one component `K` they
  are the numbers `∑_k d(α + k) F'(K_{α + k})`; the unknot coloured by `Ω_α` has the value
  `∑_k d(α + k)²`, whatever its colour was before, also for a colour on which `F'` has no value.
* Two components: the Hopf link coloured `V_α`, `Ω_β` has the value
  `(-1)^(r - 1) r ∑_l d(β + l) q^(α (β + l))`, where the sign of `β` is seen, and coloured `Ω_α`,
  `Ω_β` it has the value `(-1)^(r - 1) r ∑_k ∑_l d(α + k) d(β + l) q^((α + k)(β + l))`: each
  component runs through the weights of its own Kirby colour.
* No value: for `r = 1`; for a graph without a projective colour, as the unknot coloured by a
  non-projective `V_β`; for a ribbon listed twice with two colours; for colourings one of whose
  graphs has no projective colour.
* Structure: the values are those of the expressions presenting the graph; one expression has at
  most one value, whatever the modified trace and the cut; colouring by formal linear
  combinations is the linear combination of the values; graphs deformable into each other, in
  particular isomorphic graphs and graphs with the same figure, have the same values; every
  graph has at most one value of `F'` and of its extension to Kirby colours, whatever the
  presentation, the cut edge and the trace: `d(α)` and `(-1)^(r - 1) r q^(α β)` are the only
  values of the round annulus and of the Hopf link, and deformable graphs have one value.
* Isotopy lets ribbons slide along coupons: two coupons joined by a ribbon that is attached at
  `1/6` of their bases are presented by the composite of two coupons, whose ribbon is attached at
  the middles, although the two graphs are not isomorphic.
* Isotopy carries the framing: the closure of a strand presents the flat round annulus, whose
  value is `d(α)` when coloured `V_α`, and does not present the round annulus with one full turn
  of the framing, which has the same points and colour; the two are told apart by the
  self-linking number.
-/

namespace CGP

open Complex Finset QuantumGroup UnrolledSl2 WeightModuleB CategoryTheory MonoidalCategory
  RibbonGraphB

variable {r : ℕ} [NeZero r]

/-! ### The modified trace -/

/-- The modified trace on the projective weight modules exists. -/
theorem exists_modifiedTrace (r : ℕ) [NeZero r] : ∃ t, IsModifiedTrace r t :=
  exists_isModifiedTrace r

/-- The modified trace on the projective weight modules is unique. -/
theorem modifiedTrace_unique
    {t t' : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : IsModifiedTrace r t) (ht' : IsModifiedTrace r t') : t = t' :=
  ht.eq ht'

/-- The modified trace of the scalar `a` on `V_α` is `a d(α)`. -/
theorem modifiedTrace_smul_id
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : IsModifiedTrace r t) {α : ℂ} (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) (a : ℂ) :
    t ⟨typicalModule r α, projective_typicalModule hα⟩ (a • 𝟙 (typicalModule r α)) =
      a * modifiedDim r α := by
  rw [map_smul, ht.2 α _ hα, smul_eq_mul]

/-- The modified trace of the twist of `V_α` is `q^((α² - (r - 1)²) / 2) d(α)`. -/
theorem modifiedTrace_twist
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : IsModifiedTrace r t) {α : ℂ} (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) :
    t ⟨typicalModule r α, projective_typicalModule hα⟩
        ((WeightModuleB.twist r).hom.app (typicalModule r α)) =
      qPow r ((α ^ 2 - ((r : ℂ) - 1) ^ 2) / 2) * modifiedDim r α := by
  rw [hom_app_typicalModule_eq_smul _ ribbonSum_twist, modifiedTrace_smul_id ht hα]

/-- The modified trace on a projective module `P` is computed through `V_α`: if `P` is a
retract of `V_α ⊗ W`, by `f : P ⟶ V_α ⊗ W` and `g : V_α ⊗ W ⟶ P` with `g ∘ f = id`, then the
modified trace of an endomorphism `h` of `P` is `d(α)` times the scalar of the right partial
trace over `W` of `f ∘ h ∘ g`. -/
theorem modifiedTrace_of_retract
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : IsModifiedTrace r t) {α : ℂ} (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r)
    {P W : WeightModuleB r} (hP : isProjective (WeightModuleB r) P)
    (f : P ⟶ typicalModule r α ⊗ W) (g : typicalModule r α ⊗ W ⟶ P) (hfg : f ≫ g = 𝟙 P)
    (h : P ⟶ P) {a : ℂ}
    (ha : ModifiedTrace.rightPartialTrace (WeightModuleB.twist r) W (g ≫ h ≫ f) =
      a • 𝟙 (typicalModule r α)) :
    t ⟨P, hP⟩ h = a * modifiedDim r α := by
  have hVW : isProjective (WeightModuleB r) (typicalModule r α ⊗ W) :=
    (ht.1.2.1.2 _ W (projective_typicalModule hα)).1
  have h1 : t ⟨P, hP⟩ h = t ⟨P, hP⟩ ((h ≫ f) ≫ g) := by
    rw [Category.assoc, hfg, Category.comp_id]
  rw [h1, ht.1.2.2.1 ⟨P, hP⟩ ⟨_, hVW⟩ (h ≫ f) g,
    ht.1.2.2.2 ⟨_, projective_typicalModule hα⟩ W hVW, ha, modifiedTrace_smul_id ht hα]

/-- Twice the modified trace is not the modified trace: the normalisation on `V_0` fails. -/
theorem not_isModifiedTrace_two_smul
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : IsModifiedTrace r t) : ¬ IsModifiedTrace r ((2 : ℂ) • t) := by
  intro h
  have h0 : (∀ n : ℤ, (0 : ℂ) ≠ n) ∨ ∃ n : ℤ, (0 : ℂ) = n * r := Or.inr ⟨0, by simp⟩
  have h1 := h.2 0 (projective_typicalModule h0) h0
  rw [Pi.smul_apply, LinearMap.smul_apply, ht.2 0 _ h0, smul_eq_mul] at h1
  have h2 : modifiedDim r 0 ≠ 0 := ModifiedDim.ne_zero (NeZero.ne r) h0
  have h3 : modifiedDim r 0 = 0 := by linear_combination h1
  exact h2 h3

/-! ### Recolouring -/

/-- Recolouring no ribbon: exactly the diagrams with the same figure. -/
theorem isRecolouring_zero_iff {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] {A B : Boundary C} (Λ Λ' : Diagram A B)
    (κ : Fin 0 → Fin Λ.graph.ribbons) (V : Fin 0 → C) :
    Λ.IsRecolouring κ V Λ' ↔ Λ'.figure = Λ.figure :=
  Diagram.isRecolouring_zero_iff Λ Λ' κ V

/-- The unknot coloured `X`, recoloured by `V` on its ribbon, is the unknot coloured `V`. -/
theorem isRecolouring_unknot {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] (X V : C)
    {Λ Λ' : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hΛ : Λ.figure = (RibbonDiagramB.id (FreeMonoidalCategory.of (X, true))).closure.figure)
    (hΛ' : Λ'.figure = (RibbonDiagramB.id (FreeMonoidalCategory.of (V, true))).closure.figure)
    (κ : Fin 1 → Fin Λ.graph.ribbons) : Λ.IsRecolouring κ (fun _ => V) Λ' := by
  have := RibbonDiagramB.subsingleton_ribbons_of_figure_eq_closure _
    (RibbonDiagramB.figure_id_snd _) (RibbonDiagramB.horizontal_figure_id _) Λ hΛ
  apply Diagram.isRecolouring_of_paint
  rw [hΛ', hΛ]
  exact RibbonDiagramB.paint_figure_closure _ _ (RibbonDiagramB.paint_figure_id V X true)

/-- Two recolourings of a diagram by the same colours have the same figure. -/
theorem IsRecolouring.figure_eq {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] {A B : Boundary C} {n : ℕ} {Λ Λ₁ Λ₂ : Diagram A B}
    {κ : Fin n → Fin Λ.graph.ribbons} {V : Fin n → C} (h₁ : Λ.IsRecolouring κ V Λ₁)
    (h₂ : Λ.IsRecolouring κ V Λ₂) : Λ₁.figure = Λ₂.figure :=
  Prod.ext (h₁.2.trans h₂.2.symm) (h₁.1.trans h₂.1.symm)

/-- A ribbon cannot be recoloured by two different colours at once. -/
theorem not_isRecolouring_of_ne {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] {A B : Boundary C} {n : ℕ} {Λ Λ' : Diagram A B}
    {κ : Fin n → Fin Λ.graph.ribbons} {V : Fin n → C} {i j : Fin n} (hκ : κ i = κ j)
    (hV : V i ≠ V j) : ¬ Λ.IsRecolouring κ V Λ' := by
  intro h
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
  have hz : ∀ l : Fin n, κ l = κ i →
      (Λ.strand (κ i) 0, (1 * outward (Λ.graph.dir (κ i))) • deriv (Λ.strand (κ i)) 0,
        (1 : ℝ) • Λ.framing (κ i) 0 + (0 : ℝ) • deriv (Λ.strand (κ i)) 0, V l) ∈ Λ'.figure.1 := by
    intro l hl
    rw [h.2]
    exact ⟨Λ.colouring.ribbon (κ i), ⟨κ i, 0, h0, 1, one_pos, 1, one_pos, 0, rfl⟩,
      Or.inr ⟨l, 0, h0, by rw [hl], rfl⟩⟩
  obtain ⟨ρ, s, hs, a, -, b, -, c, e⟩ := hz i rfl
  obtain ⟨ρ', s', hs', a', -, b', -, c', e'⟩ := hz j hκ.symm
  simp only [Prod.mk.injEq] at e e'
  have hρ : ρ = ρ' := (Λ'.strand_injective ρ ρ' s s' hs hs' (e.1.symm.trans e'.1)).1
  apply hV
  rw [e.2.2.2, e'.2.2.2, hρ]

/-- The Hopf link in two colours is drawn by a closed ribbon diagram of the cube, with a ribbon of
each of the two colours. -/
theorem exists_hopfLink_ribbons (V W : WeightModuleB r) :
    ∃ (Λ : ClosedDiagram r) (κ : Fin 2 → Fin Λ.graph.ribbons),
      Λ.figure = (RibbonDiagramB.encircledStrand V W).closure.figure ∧
        Λ.colouring.ribbon (κ 0) = V ∧ Λ.colouring.ribbon (κ 1) = W :=
  RibbonDiagramB.exists_ribbons_closure_encircledStrand V W

/-- Both components recoloured: when the ribbons coloured `V` and `W` of the Hopf link take the
colours `X 0` and `X 1`, the diagrams that arise are those of the Hopf link coloured `X 0`,
`X 1`. -/
theorem isRecolouring_hopfLink_iff {V W : WeightModuleB r} (hVW : V ≠ W) {Λ Λ' : ClosedDiagram r}
    (hΛ : Λ.figure = (RibbonDiagramB.encircledStrand V W).closure.figure)
    {κ : Fin 2 → Fin Λ.graph.ribbons} (h0 : Λ.colouring.ribbon (κ 0) = V)
    (h1 : Λ.colouring.ribbon (κ 1) = W) (X : Fin 2 → WeightModuleB r) :
    Λ.IsRecolouring κ X Λ' ↔
      Λ'.figure = (RibbonDiagramB.encircledStrand (X 0) (X 1)).closure.figure := by
  obtain ⟨D, h, hD⟩ := RibbonDiagramB.exists_isRecolouring_hopf hVW hΛ h0 h1 X
  refine ⟨fun h' => (IsRecolouring.figure_eq h' h).trans hD, fun h' => ?_⟩
  rw [← hD] at h'
  exact ⟨(congrArg Prod.snd h').trans h.1, (congrArg Prod.fst h').trans h.2⟩

/-- Closed ribbons can always be recoloured: for distinct closed ribbons `κ i` of a diagram, as
the components of a link, and objects `V i`, there is a diagram which is the given one with
each ribbon `κ i` recoloured by `V i`. -/
theorem exists_isRecolouring_of_annular {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] {A B : Boundary C} {n : ℕ} (Λ : Diagram A B)
    (κ : Fin n → Fin Λ.graph.ribbons) (hκ : Function.Injective κ)
    (hann : ∀ i, Λ.graph.annular (κ i) = true) (V : Fin n → C) :
    ∃ Λ' : Diagram A B, Λ.IsRecolouring κ V Λ' :=
  Diagram.exists_isRecolouring_of_annular Λ κ hκ hann V

/-! ### Real graphs -/

/-- The closure of an expression drawn in the cube is drawn by a closed ribbon diagram of the
cube: the renormalised invariant has graphs to be evaluated on. -/
theorem exists_diagram_closure {V : WeightModuleB r}
    {T : RibbonDiagramB (WeightModuleB r) (FreeMonoidalCategory.of (V, true))
      (FreeMonoidalCategory.of (V, true))} (hT : T.IsDrawn) :
    ∃ Λ : ClosedDiagram r, Λ.figure = T.closure.figure :=
  hT.closure

/-- The unknot with framing `0` and colour `X` is a closed ribbon diagram of the cube, with
exactly one ribbon, which is closed. -/
theorem exists_unknot (X : WeightModuleB r) :
    ∃ Λ : ClosedDiagram r,
      Λ.figure = (RibbonDiagramB.id (FreeMonoidalCategory.of (X, true))).closure.figure ∧
        Nat.card (Fin Λ.graph.ribbons) = 1 ∧ ∀ ρ, Λ.graph.annular ρ = true := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ClosedDiagram r,
      Λ.figure = (RibbonDiagramB.id (FreeMonoidalCategory.of (X, true))).closure.figure :=
    (RibbonDiagramB.isDrawn_id _).closure
  have h1 := RibbonDiagramB.subsingleton_ribbons_of_figure_eq_closure _
    (RibbonDiagramB.figure_id_snd _) (RibbonDiagramB.horizontal_figure_id _) Λ hΛ
  have h2 := RibbonDiagramB.nonempty_ribbons_of_figure_eq_closure _ Λ hΛ
  refine ⟨Λ, hΛ, Nat.card_unique, fun ρ => Λ.annular_of_closed ?_ ρ⟩
  rw [hΛ]
  exact RibbonDiagramB.figure_closure_snd _ (RibbonDiagramB.figure_id_snd _)

/-- The Hopf link with components coloured `V` and `W` is a closed ribbon diagram of the cube:
the closure of a strand coloured `V` encircled by a closed ribbon coloured `W`. -/
theorem exists_hopfLink (V W : WeightModuleB r) :
    ∃ Λ : ClosedDiagram r, Λ.figure = (RibbonDiagramB.openHopf V W).closure.figure :=
  (RibbonDiagramB.isDrawn_openHopf V W).closure

/-! ### Values -/

/-- The sources take `r ≥ 2`: for `r = 1` no number is a value of `F'`, nor of its extension to
Kirby colours. -/
theorem not_isRenormalizedValue_of_lt_two (hr : r < 2) {n : ℕ} (Λ : ClosedDiagram r)
    (κ : Fin n → Fin Λ.graph.ribbons) (α : Fin n → ℂ) (x : ℂ) :
    ¬ IsRenormalizedValue r Λ x ∧ ¬ IsKirbyColouredValue r Λ κ α x :=
  ⟨fun h => absurd h.1 (not_le.2 hr), fun h => absurd h.1 (not_le.2 hr)⟩

/-- A ribbon coloured by the zero combination gives the value `0`, and only this value. -/
theorem isColouredValue_iff_eq_zero (hr : 2 ≤ r) {n : ℕ} (Λ : ClosedDiagram r)
    (κ : Fin n → Fin Λ.graph.ribbons) (c : Fin n → WeightModuleB r →₀ ℂ) (i : Fin n)
    (hi : c i = 0) (x : ℂ) : IsColouredValue r Λ κ c x ↔ x = 0 := by
  have he : (Fintype.piFinset fun i => (c i).support) = ∅ :=
    Fintype.piFinset_eq_empty.2 ⟨i, by simp [hi]⟩
  constructor
  · rintro ⟨-, v, -, rfl⟩
    rw [he, sum_empty]
  · rintro rfl
    refine ⟨hr, 0, ?_, ?_⟩
    · rw [he]
      intro V hV
      exact absurd hV (notMem_empty V)
    · rw [he, sum_empty]

/-- A ribbon cannot carry two colours: a graph with one ribbon listed twice, with two different
modules as colours, has no value. -/
theorem not_isColouredValue_of_ne {Λ : ClosedDiagram r} (ρ : Fin Λ.graph.ribbons)
    {U W : WeightModuleB r} (hUW : U ≠ W) (x : ℂ) :
    ¬ IsColouredValue r Λ (fun _ : Fin 2 => ρ)
      ![Finsupp.single U 1, Finsupp.single W 1] x := by
  rintro ⟨-, v, hv, -⟩
  obtain ⟨Λ', hrec, -⟩ := hv ![U, W] (Fintype.mem_piFinset.2 fun i => by
    fin_cases i <;> simp)
  exact not_isRecolouring_of_ne (i := (0 : Fin 2)) (j := 1) rfl hUW hrec

/-- `F'` is defined only on graphs with a ribbon of projective colour: a graph none of whose
ribbons has a projective colour has no value. -/
theorem not_isRenormalizedValue_of_not_isProjective {Λ : ClosedDiagram r}
    (h : ∀ z ∈ Λ.figure.1, ¬ isProjective (WeightModuleB r) z.2.2.2) (x : ℂ) :
    ¬ IsRenormalizedValue r Λ x :=
  not_isRenormalizedValue_of_forall_not_isProjective
    (by rintro V ⟨z, hz, rfl⟩; exact h z hz) x

/-- Every recoloured graph needs a ribbon of projective colour: if for some modules `V i` of
the combinations `c i` the graph recoloured by `V` has no ribbon of projective colour, there is
no value. -/
theorem not_isColouredValue_of_isRecolouring {n : ℕ} {Λ Λ' : ClosedDiagram r}
    {κ : Fin n → Fin Λ.graph.ribbons} {c : Fin n → WeightModuleB r →₀ ℂ}
    {V : Fin n → WeightModuleB r} (hV : ∀ i, c i (V i) ≠ 0) (hrec : Λ.IsRecolouring κ V Λ')
    (h : ∀ z ∈ Λ'.figure.1, ¬ isProjective (WeightModuleB r) z.2.2.2) (x : ℂ) :
    ¬ IsColouredValue r Λ κ c x := by
  rintro ⟨-, y, hy, -⟩
  obtain ⟨Λ₂, hrec₂, hval⟩ :=
    hy V (Fintype.mem_piFinset.2 fun i => Finsupp.mem_support_iff.2 (hV i))
  have hfig : Λ₂.figure = Λ'.figure := IsRecolouring.figure_eq hrec₂ hrec
  exact not_isRenormalizedValue_of_forall_not_isProjective
    (by rintro W ⟨z, hz, rfl⟩; exact h z (hfig ▸ hz)) _ hval

/-- The unknot coloured by the module `V_β` of an integer `β` that `r` does not divide, which
is not projective, is a ribbon graph of the cube on which `F'` has no value. -/
theorem not_isRenormalizedValue_unknot {β : ℤ} (hβ : ¬ (r : ℤ) ∣ β) :
    ∃ Λ : ClosedDiagram r,
      Λ.figure =
        (RibbonDiagramB.id (FreeMonoidalCategory.of (typicalModule r β, true))).closure.figure ∧
      ∀ x : ℂ,
        ¬ IsRenormalizedValue r Λ x := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ClosedDiagram r, Λ.figure =
      (RibbonDiagramB.id (FreeMonoidalCategory.of (typicalModule r β, true))).closure.figure :=
    (RibbonDiagramB.isDrawn_id _).closure
  refine ⟨Λ, hΛ, fun x => not_isRenormalizedValue_of_forall_not_isProjective (fun V hV => ?_) x⟩
  rw [hΛ] at hV
  rw [RibbonDiagramB.colours_figure_closure_id_subset _ hV]
  exact not_isProjective_typicalModule hβ

/-- The values of `F'` on `Λ` are the values of the renormalised invariant of the modified trace
on the expressions in elementary graphs that present `Λ`. -/
theorem isRenormalizedValue_iff_presentation (hr : 2 ≤ r) {Λ : ClosedDiagram r} (x : ℂ) :
    IsRenormalizedValue r Λ x ↔ ∃ t, IsModifiedTrace r t ∧
      ∃ (E : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
        (D : ClosedDiagram r), D.figure = E.figure ∧ D.IsDeformableTo Λ ∧
          RibbonDiagramB.IsRenormalizedValue (WeightModuleB.twist r)
            (isProjective (WeightModuleB r)) t E x :=
  CGP.isRenormalizedValue_iff_deformable hr x

/-- The link with the renormalised invariant of expressions in elementary graphs: the
renormalised invariant of an expression has one value at most, whatever the modified trace, the
edge that is cut and the point of the cut; and it is a value of `F'` on every ribbon diagram of
the cube that the expression draws. -/
theorem isRenormalizedValue_of_figure_eq (hr : 2 ≤ r) {Λ : ClosedDiagram r}
    {E : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hΛ : Λ.figure = E.figure)
    {t t' : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : IsModifiedTrace r t) (ht' : IsModifiedTrace r t') {x x' : ℂ}
    (hx : RibbonDiagramB.IsRenormalizedValue (WeightModuleB.twist r)
      (isProjective (WeightModuleB r)) t E x)
    (hx' : RibbonDiagramB.IsRenormalizedValue (WeightModuleB.twist r)
      (isProjective (WeightModuleB r)) t' E x') :
    x = x' ∧
      IsRenormalizedValue r Λ x :=
  ⟨eq_of_isRenormalizedValue_of_isotopic ht ht' (RibbonDiagramB.IsotopicB.refl E) hx hx',
    (CGP.isRenormalizedValue_iff_deformable hr _).2 ⟨t, ht, E, Λ, hΛ, Relation.EqvGen.refl _, hx⟩⟩

/-- Graphs deformable into each other have the same values of `F'`. -/
theorem isRenormalizedValue_of_isDeformableTo {Λ Λ₂ : ClosedDiagram r}
    (h : Λ.IsDeformableTo Λ₂) {x : ℂ}
    (hx : IsRenormalizedValue r Λ x) :
    IsRenormalizedValue r Λ₂ x :=
  hx.of_isDeformableTo h

/-- Isomorphic graphs have the same values of `F'`. -/
theorem isRenormalizedValue_of_isomorphic {Λ Λ₂ : ClosedDiagram r} (h : Λ.Isomorphic Λ₂)
    {x : ℂ} (hx : IsRenormalizedValue r Λ x) :
    IsRenormalizedValue r Λ₂ x :=
  isRenormalizedValue_of_isDeformableTo
    (h.isDeformableTo Boundary.isCentred_empty Boundary.isCentred_empty) hx

/-- The values of `F'` depend only on the figure of the graph: two ribbon diagrams of the cube
with the same figure have the same values. -/
theorem isRenormalizedValue_iff_of_figure_eq {Λ Λ₂ : ClosedDiagram r}
    (h : Λ₂.figure = Λ.figure) (x : ℂ) :
    IsRenormalizedValue r Λ x ↔
      IsRenormalizedValue r Λ₂ x :=
  ⟨isRenormalizedValue_of_isomorphic
      (Relation.EqvGen.rel _ _ (Diagram.isotopic_of_figure_eq h)),
    isRenormalizedValue_of_isomorphic
      (Relation.EqvGen.rel _ _ (Diagram.isotopic_of_figure_eq h.symm))⟩

/-- Isotopy lets ribbons slide along coupons.  No deformation of space carries two coupons coloured
by `f` and `g` and joined by a ribbon of colour `V` that is attached at `1/6` of their bases to the
same coupons with the ribbon at the middles.  But they are presented, up to deformation, by the
expression `g ∘ f`, and have the values of the graph with the ribbon at the middles. -/
theorem presentation_dumbbellSlide {V : WeightModuleB r} (f : 𝟙_ (WeightModuleB r) ⟶ V)
    (g : V ⟶ 𝟙_ (WeightModuleB r)) :
    let Λ₁ : ClosedDiagram r :=
      Diagram.dumbbell rfl rfl true (Diagram.dumbbellColouring f g)
    let Λ₂ : ClosedDiagram r :=
      Diagram.dumbbellSlide rfl rfl true (Diagram.dumbbellColouring f g) (1 / 6) (by norm_num)
    ¬ Relation.EqvGen (fun F G => ∃ H, F.IsIsotopy H G) Λ₁ Λ₂ ∧
      (∃ D : ClosedDiagram r, D.figure =
        ((RibbonDiagramB.coupon FreeMonoidalCategory.unit (FreeMonoidalCategory.of (V, true)) f).comp
          (RibbonDiagramB.coupon (FreeMonoidalCategory.of (V, true)) FreeMonoidalCategory.unit
            g)).figure ∧ D.IsDeformableTo Λ₂) ∧
      ∀ x : ℂ, IsRenormalizedValue r Λ₁ x ↔
        IsRenormalizedValue r Λ₂ x := by
  intro Λ₁ Λ₂
  have h : Λ₁.IsDeformableTo Λ₂ := Diagram.isDeformableTo_dumbbellSlide rfl rfl true _
  exact ⟨Diagram.not_eqvGen_isIsotopy_dumbbellSlide rfl rfl true _,
    ⟨Λ₁, Diagram.figure_comp_coupon_coupon f g, h⟩,
    fun x => ⟨isRenormalizedValue_of_isDeformableTo h,
      isRenormalizedValue_of_isDeformableTo h.symm⟩⟩

/-- Isotopy carries the framing and is continuous: the closure of a strand coloured `X` presents
the flat round annulus, and does not present the round annulus with the same core and colour
whose framing makes one full turn, because the self-linking number is kept by deformations. -/
theorem isPresentedBy_roundAnnulus (X : WeightModuleB r) :
    (Diagram.roundAnnulus X true).IsPresentedBy
        (RibbonDiagramB.id (FreeMonoidalCategory.of (X, true))).closure ∧
      ¬ (Diagram.turnedAnnulus X).IsPresentedBy
        (RibbonDiagramB.id (FreeMonoidalCategory.of (X, true))).closure := by
  obtain ⟨D, hD, hiso⟩ := RibbonDiagramB.UnknotLoop.exists_isomorphic_roundAnnulus X
  refine ⟨⟨D, hD, hiso.isDeformableTo Boundary.isCentred_empty Boundary.isCentred_empty⟩, ?_⟩
  rintro ⟨D', hD', h⟩
  exact Diagram.not_isDeformableTo_turnedAnnulus X
    (((RibbonDiagramB.UnknotLoop.isomorphic_roundAnnulus D' hD').isDeformableTo
      Boundary.isCentred_empty Boundary.isCentred_empty).symm.trans h)

/-- The round annulus with its flat framing, coloured `V_α`, has the value `d(α)`. -/
theorem isRenormalizedValue_roundAnnulus (hr : 2 ≤ r) {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) :
    IsRenormalizedValue r (Diagram.roundAnnulus (typicalModule r α) true) (modifiedDim r α) :=
  isRenormalizedValue_roundAnnulus_typical hr hα

/-- The value `d(α)` belongs to the flat framing: it is the value of the flat round annulus
coloured `V_α`, and the annulus with a full turn of the framing is not presented by the closure
of the strand from which that value is computed. -/
theorem isRenormalizedValue_roundAnnulus_and_framing (hr : 2 ≤ r) {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) :
    IsRenormalizedValue r (Diagram.roundAnnulus (typicalModule r α) true) (modifiedDim r α) ∧
      ¬ (Diagram.turnedAnnulus (typicalModule r α)).IsPresentedBy
        (RibbonDiagramB.id (FreeMonoidalCategory.of (typicalModule r α, true))).closure :=
  ⟨isRenormalizedValue_roundAnnulus hr hα, (isPresentedBy_roundAnnulus (typicalModule r α)).2⟩

/-- The deformations of `F'` are the smooth families of diagrams: one step of deformation is a
family `RibbonGraphB.Diagram.Family` over `[0, 1]` with the two diagrams at its ends. -/
theorem isDeformationStep_iff_family {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] {A B : Boundary C} (E E' : Diagram A B) :
    E.IsDeformationStep E' ↔ ∃ F : Diagram.Family A B (Set.Icc (0 : ℝ) 1),
      E.shape = F.shapeAt 0 ∧ E'.shape = F.shapeAt 1 :=
  Diagram.isDeformationStep_iff_exists_family

/-- `F'(Λ)` is well defined: a graph has at most one value, whatever expression presents it,
whichever edge of projective colour is cut and whichever modified trace is used. -/
theorem isRenormalizedValue_unique {Λ : ClosedDiagram r} {x x' : ℂ}
    (hx : IsRenormalizedValue r Λ x) (hx' : IsRenormalizedValue r Λ x') : x = x' :=
  hx.unique hx'

/-- `F'` is an invariant of isotopy: graphs deformable into each other have equal values. -/
theorem isRenormalizedValue_eq_of_isDeformableTo {Λ Λ' : ClosedDiagram r}
    (h : Λ.IsDeformableTo Λ') {x x' : ℂ}
    (hx : IsRenormalizedValue r Λ x) (hx' : IsRenormalizedValue r Λ' x') : x = x' :=
  hx.eq_of_isDeformableTo h hx'

/-- The number `F'(Λ)` is also well defined with Kirby colours on components of a link. -/
theorem isKirbyColouredValue_unique {n : ℕ} {Λ : ClosedDiagram r}
    {κ : Fin n → Fin Λ.graph.ribbons} {α : Fin n → ℂ} {x x' : ℂ}
    (hx : IsKirbyColouredValue r Λ κ α x) (hx' : IsKirbyColouredValue r Λ κ α x') : x = x' :=
  IsColouredValue.unique hx hx'

/-- Colouring ribbons by formal linear combinations is taking the linear combination of the
values of the recoloured graphs, with the products of the coefficients. -/
theorem isColouredValue_iff_linear_combination (hr : 2 ≤ r) {n : ℕ} {Λ : ClosedDiagram r}
    (κ : Fin n → Fin Λ.graph.ribbons) (c : Fin n → WeightModuleB r →₀ ℂ) (x : ℂ) :
    IsColouredValue r Λ κ c x ↔ ∃ y : (Fin n → WeightModuleB r) → ℂ,
      (∀ V ∈ Fintype.piFinset fun i => (c i).support, ∃ Λ' : ClosedDiagram r,
        Λ.IsRecolouring κ V Λ' ∧ IsRenormalizedValue r Λ' (y V)) ∧
      x = ∑ V ∈ Fintype.piFinset fun i => (c i).support, (∏ i, c i (V i)) * y V :=
  and_iff_right hr

/-- The value of `F'` on a graph cut on an edge coloured `V_α`, `α ∈ (ℂ ∖ ℤ) ∪ rℤ`: if the
expression `T` with both ends coloured `V_α` is drawn in the cube and `F(T) = ⟨T⟩ id`, its
closure is a ribbon graph of the cube on which `F'` has the value `d(α) ⟨T⟩`. -/
theorem isRenormalizedValue_cut (hr : 2 ≤ r) {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r)
    {T : RibbonDiagramB (WeightModuleB r) (FreeMonoidalCategory.of (typicalModule r α, true))
      (FreeMonoidalCategory.of (typicalModule r α, true))} (hT : T.IsDrawn) {a : ℂ}
    (ha : RibbonDiagramB.eval (WeightModuleB.twist r) T = a • 𝟙 (typicalModule r α)) :
    ∃ Λ : ClosedDiagram r, Λ.figure = T.closure.figure ∧
      IsRenormalizedValue r Λ
        (modifiedDim r α * a) := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ClosedDiagram r, Λ.figure = T.closure.figure := hT.closure
  exact ⟨Λ, hΛ, isRenormalizedValue_of_figure_eq_closure_typical hr hα hΛ ha⟩

/-- The unknot with framing `0` coloured `V_α` is a ribbon graph of the cube on which `F'` has
the value `d(α)`. -/
theorem isRenormalizedValue_unknot (hr : 2 ≤ r) {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) :
    ∃ Λ : ClosedDiagram r,
      Λ.figure =
        (RibbonDiagramB.id (FreeMonoidalCategory.of (typicalModule r α, true))).closure.figure ∧
      IsRenormalizedValue r Λ
        (modifiedDim r α) := by
  obtain ⟨Λ, hΛ, h⟩ := isRenormalizedValue_cut hr hα (RibbonDiagramB.isDrawn_id _) (a := 1)
    (by rw [one_smul]; rfl)
  exact ⟨Λ, hΛ, by rwa [mul_one] at h⟩

/-- The unknot coloured `V_α` with one full twist is a ribbon graph of the cube on which `F'`
has a value that is the modified trace of the twist of `V_α` and is equal to
`d(α) q^((α² - (r - 1)²) / 2)`. -/
theorem isRenormalizedValue_twisted_unknot (hr : 2 ≤ r)
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : IsModifiedTrace r t) {α : ℂ} (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) :
    ∃ (Λ : ClosedDiagram r) (x : ℂ),
      Λ.figure = (RibbonDiagramB.twist
        (FreeMonoidalCategory.of (typicalModule r α, true))).closure.figure ∧
      IsRenormalizedValue r Λ x ∧
      x = t ⟨typicalModule r α, projective_typicalModule hα⟩
        ((WeightModuleB.twist r).hom.app (typicalModule r α)) ∧
      x = modifiedDim r α * qPow r ((α ^ 2 - ((r : ℂ) - 1) ^ 2) / 2) := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ClosedDiagram r, Λ.figure = (RibbonDiagramB.twist
      (FreeMonoidalCategory.of (typicalModule r α, true))).closure.figure :=
    (RibbonDiagramB.isDrawn_twist _).closure
  exact ⟨Λ, t ⟨typicalModule r α, projective_typicalModule hα⟩
      ((WeightModuleB.twist r).hom.app (typicalModule r α)), hΛ,
    isRenormalizedValue_of_figure_eq_closure hr (projective_typicalModule hα) hΛ ht, rfl,
    by rw [modifiedTrace_twist ht hα, mul_comm]⟩

/-- The Hopf link with components coloured `V_α`, `α` not an integer, and `V_β` is a ribbon
graph of the cube on which `F'` has the value `(-1)^(r - 1) r q^(α β)`. -/
theorem isRenormalizedValue_hopfLink (hr : 2 ≤ r) {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) (β : ℂ) :
    ∃ Λ : ClosedDiagram r,
      Λ.figure =
        (RibbonDiagramB.openHopf (typicalModule r α) (typicalModule r β)).closure.figure ∧
      IsRenormalizedValue r Λ
        ((-1) ^ (r - 1) * r * qPow r (α * β)) := by
  obtain ⟨Λ, hΛ, h⟩ := isRenormalizedValue_cut hr (Or.inl hα)
    (RibbonDiagramB.isDrawn_openHopf (typicalModule r α) (typicalModule r β))
    (eval_openHopf_typicalModule α β)
  exact ⟨Λ, hΛ, by rwa [modifiedDim_mul_sum_qPow hα β] at h⟩

/-- Colouring a ribbon by the combination `1 · V_α` is recolouring it by `V_α`: the unknot with
framing `0`, whatever its colour `X`, has the value `d(α)` when its ribbon is coloured by
`1 · V_α`. -/
theorem isColouredValue_single_unknot (hr : 2 ≤ r) {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) (X : WeightModuleB r) :
    ∃ (Λ : ClosedDiagram r) (κ : Fin 1 → Fin Λ.graph.ribbons),
      Λ.figure = (RibbonDiagramB.id (FreeMonoidalCategory.of (X, true))).closure.figure ∧
      IsColouredValue r Λ κ (fun _ => Finsupp.single (typicalModule r α) 1)
        (modifiedDim r α) := by
  classical
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ClosedDiagram r,
      Λ.figure = (RibbonDiagramB.id (FreeMonoidalCategory.of (X, true))).closure.figure :=
    (RibbonDiagramB.isDrawn_id _).closure
  obtain ⟨ρ⟩ := RibbonDiagramB.nonempty_ribbons_of_figure_eq_closure _ Λ hΛ
  obtain ⟨t, ht⟩ := exists_isModifiedTrace r
  have h := isColouredValue_closure_family hr
    (fun U => RibbonDiagramB.id (FreeMonoidalCategory.of (U, true)))
    (fun U => RibbonDiagramB.figure_id_snd _) (fun U => RibbonDiagramB.horizontal_figure_id _)
    (fun U X => RibbonDiagramB.paint_figure_id U X true) (fun U => RibbonDiagramB.isDrawn_id _)
    hΛ (fun _ => ρ) (Finsupp.single (typicalModule r α) 1) ht (fun _ => modifiedDim r α) (by
      intro U hU
      rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hU
      subst hU
      exact ⟨projective_typicalModule hα, ht.2 α _ hα⟩)
  refine ⟨Λ, fun _ => ρ, hΛ, ?_⟩
  rwa [Finsupp.sum_single_index (by rw [zero_mul]), one_mul] at h

/-- Colouring a closed ribbon `K` of a graph by the Kirby colour `Ω_α`:
`F'(K(Ω_α)) = ∑_{k ∈ H_r} d(α + k) F'(K_{α + k})`, where `K_{α + k}` is the graph with the
ribbon `K` recoloured by `V_{α + k}`. -/
theorem isKirbyColouredValue_knot (hr : 2 ≤ r) {α : ℂ} {Λ : ClosedDiagram r}
    (ρ : Fin Λ.graph.ribbons) (Λ' : ℤ → ClosedDiagram r)
    (hΛ' : ∀ k ∈ weightSet r,
      Λ.IsRecolouring (fun _ : Fin 1 => ρ) (fun _ => typicalModule r (α + k)) (Λ' k))
    (y : ℤ → ℂ)
    (hy : ∀ k ∈ weightSet r, IsRenormalizedValue r (Λ' k) (y k)) :
    IsKirbyColouredValue r Λ (fun _ : Fin 1 => ρ) (fun _ => α)
      (∑ k ∈ weightSet r, modifiedDim r (α + k) * y k) :=
  isKirbyColouredValue_of_values hr ρ Λ' hΛ' y hy

/-- With no component coloured by a Kirby colour the values are those of `F'` on the graph. -/
theorem isKirbyColouredValue_zero_iff {Λ : ClosedDiagram r} (κ : Fin 0 → Fin Λ.graph.ribbons)
    (α : Fin 0 → ℂ) (x : ℂ) :
    IsKirbyColouredValue r Λ κ α x ↔ IsRenormalizedValue r Λ x :=
  isColouredValue_zero_iff κ _ x

/-- The values on a graph whose component `K` has the colour `Ω_α`, `α` not an integer, are
exactly the numbers `∑_{k ∈ H_r} d(α + k) y_k` for values `y_k` of `F'` on the graphs in which
`K` has the colour `V_{α + k}`: every such graph must have a value. -/
theorem isKirbyColouredValue_knot_iff (hr : 2 ≤ r) {α : ℂ} (hα : ∀ n : ℤ, α ≠ n)
    {Λ : ClosedDiagram r} (ρ : Fin Λ.graph.ribbons) (x : ℂ) :
    IsKirbyColouredValue r Λ (fun _ : Fin 1 => ρ) (fun _ => α) x ↔ ∃ y : ℤ → ℂ,
      (∀ k ∈ weightSet r, ∃ Λ' : ClosedDiagram r,
        Λ.IsRecolouring (fun _ : Fin 1 => ρ) (fun _ => typicalModule r (α + k)) Λ' ∧
          IsRenormalizedValue r Λ' (y k)) ∧
      x = ∑ k ∈ weightSet r, modifiedDim r (α + k) * y k := by
  constructor
  · rintro ⟨-, v, hv, rfl⟩
    refine ⟨fun k => v fun _ => typicalModule r (α + k), fun k hk => ?_, ?_⟩
    · refine hv _ (Fintype.mem_piFinset.2 fun _ => ?_)
      rw [Finsupp.mem_support_iff, kirbyColor_apply_typicalModule_add α hk]
      exact ModifiedDim.ne_zero (NeZero.ne r)
        (Or.inl fun m e => hα (m - k) (by push_cast; linear_combination e))
    · have h := kirbyColor_sum (r := r) α (fun U a => a * v fun _ : Fin 1 => U)
        (fun U => zero_mul _) (fun U c₁ c₂ => add_mul _ _ _)
      rw [← h, sum_piFinset_fin_one]
      simp [Finsupp.sum]
  · rintro ⟨y, hy, rfl⟩
    have : Nonempty (ClosedDiagram r) := ⟨Λ⟩
    choose! Λ' hΛ' hval using hy
    exact isKirbyColouredValue_of_values hr ρ Λ' hΛ' y hval

/-- The unknot with framing `0` coloured by the Kirby colour `Ω_α`, `α` not an integer, has the
value `∑_{k ∈ H_r} d(α + k)²`, whatever the colour `X` of the unknot was before. -/
theorem isKirbyColouredValue_unknot (hr : 2 ≤ r) {α : ℂ} (hα : ∀ n : ℤ, α ≠ n)
    (X : WeightModuleB r) :
    ∃ (Λ : ClosedDiagram r) (κ : Fin 1 → Fin Λ.graph.ribbons),
      Λ.figure = (RibbonDiagramB.id (FreeMonoidalCategory.of (X, true))).closure.figure ∧
      IsKirbyColouredValue r Λ κ (fun _ => α)
        (∑ k ∈ weightSet r, modifiedDim r (α + k) ^ 2) := by
  classical
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ClosedDiagram r,
      Λ.figure = (RibbonDiagramB.id (FreeMonoidalCategory.of (X, true))).closure.figure :=
    (RibbonDiagramB.isDrawn_id _).closure
  obtain ⟨ρ⟩ := RibbonDiagramB.nonempty_ribbons_of_figure_eq_closure _ Λ hΛ
  obtain ⟨t, ht⟩ := exists_isModifiedTrace r
  have hαk : ∀ k : ℤ, (∀ n : ℤ, α + k ≠ n) ∨ ∃ n : ℤ, α + k = n * r := fun k =>
    Or.inl fun n h => hα (n - k) (by push_cast; linear_combination h)
  have h := isColouredValue_closure_family hr
    (fun U => RibbonDiagramB.id (FreeMonoidalCategory.of (U, true)))
    (fun U => RibbonDiagramB.figure_id_snd _) (fun U => RibbonDiagramB.horizontal_figure_id _)
    (fun U X => RibbonDiagramB.paint_figure_id U X true) (fun U => RibbonDiagramB.isDrawn_id _)
    hΛ (fun _ => ρ) (kirbyColor r α) ht
    (fun U => if hP : isProjective (WeightModuleB r) U then t ⟨U, hP⟩ (𝟙 U) else 0) (by
      intro U hU
      obtain ⟨k, -, rfl⟩ := exists_of_mem_support_kirbyColor hU
      exact ⟨projective_typicalModule (hαk k), by
        rw [dif_pos (projective_typicalModule (hαk k))]
        rfl⟩)
  rw [kirbyColor_sum (r := r) α (fun U a => a *
    if hP : isProjective (WeightModuleB r) U then t ⟨U, hP⟩ (𝟙 U) else 0)
    (fun U => zero_mul _) (fun U c₁ c₂ => add_mul _ _ _)] at h
  refine ⟨Λ, fun _ => ρ, hΛ, ?_⟩
  unfold IsKirbyColouredValue
  convert h using 1
  refine sum_congr rfl fun k _ => ?_
  rw [dif_pos (projective_typicalModule (hαk k)), ht.2 _ _ (hαk k), sq]

/-- A Kirby colour replaces the colour of the component: the round annulus coloured by the
module `V_β` of an integer `β` that `r` does not divide has no value of `F'`, and has the value
`∑_{k ∈ H_r} d(α + k)²` when coloured by `Ω_α`, `α` not an integer. -/
theorem isKirbyColouredValue_roundAnnulus_nonprojective (hr : 2 ≤ r) {α : ℂ}
    (hα : ∀ n : ℤ, α ≠ n) {β : ℤ} (hβ : ¬ (r : ℤ) ∣ β) :
    (∀ x : ℂ, ¬ IsRenormalizedValue r (Diagram.roundAnnulus (typicalModule r β) true) x) ∧
      ∃ κ : Fin 1 → Fin (Diagram.roundAnnulus (typicalModule r β) true).graph.ribbons,
        IsKirbyColouredValue r (Diagram.roundAnnulus (typicalModule r β) true) κ (fun _ => α)
          (∑ k ∈ weightSet r, modifiedDim r (α + k) ^ 2) := by
  refine ⟨not_isRenormalizedValue_of_forall_not_isProjective fun V hV => ?_,
    fun _ => (0 : Fin 1), isKirbyColouredValue_roundAnnulus hr hα _ _⟩
  obtain ⟨z, ⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩ := hV
  exact not_isProjective_typicalModule hβ

/-- The flat round annulus coloured `V_α` has the value `d(α)` and no other. -/
theorem isRenormalizedValue_roundAnnulus_iff (hr : 2 ≤ r) {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) (x : ℂ) :
    IsRenormalizedValue r (Diagram.roundAnnulus (typicalModule r α) true) x ↔
      x = modifiedDim r α :=
  ⟨fun h => h.unique (isRenormalizedValue_roundAnnulus hr hα),
    fun h => h ▸ isRenormalizedValue_roundAnnulus hr hα⟩

/-- The Hopf link coloured `V_α`, `V_β`, `α` not an integer, has the value `(-1)^(r - 1) r q^(α β)`
and no other, on every diagram that is deformable into it. -/
theorem isRenormalizedValue_hopfLink_iff (hr : 2 ≤ r) {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) (β : ℂ)
    {D Λ : ClosedDiagram r}
    (hD : D.figure =
      (RibbonDiagramB.openHopf (typicalModule r α) (typicalModule r β)).closure.figure)
    (h : D.IsDeformableTo Λ) (x : ℂ) :
    IsRenormalizedValue r Λ x ↔ x = (-1) ^ (r - 1) * r * qPow r (α * β) := by
  have h0 : IsRenormalizedValue r Λ ((-1) ^ (r - 1) * r * qPow r (α * β)) := by
    rw [← modifiedDim_mul_sum_qPow hα β]
    exact (isRenormalizedValue_of_figure_eq_closure_typical hr (Or.inl hα) hD
      (eval_openHopf_typicalModule α β)).of_isDeformableTo h
  exact ⟨fun hx => hx.unique h0, fun hx => hx ▸ h0⟩

/-- The Hopf link with one component coloured `V_α` and the other by the Kirby colour `Ω_β`, in
the place of its own colour `W`, has the value `(-1)^(r - 1) r ∑_l d(β + l) q^(α (β + l))` and no
other. -/
theorem isKirbyColouredValue_hopfLink_loop_iff (hr : 2 ≤ r) {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) (β : ℂ)
    {W : WeightModuleB r} (hW : typicalModule r α ≠ W) {Λ : ClosedDiagram r}
    (hΛ : Λ.figure = (RibbonDiagramB.encircledStrand (typicalModule r α) W).closure.figure)
    {ρ : Fin Λ.graph.ribbons} (hρ : Λ.colouring.ribbon ρ = W) (x : ℂ) :
    IsKirbyColouredValue r Λ (fun _ : Fin 1 => ρ) (fun _ => β) x ↔
      x = ∑ l ∈ weightSet r, modifiedDim r (β + l) *
        ((-1) ^ (r - 1) * r * qPow r (α * (β + l))) :=
  have h := isKirbyColouredValue_hopf_loop hr hα β hW hΛ hρ
  ⟨fun hx => isKirbyColouredValue_unique hx h, fun hx => hx ▸ h⟩

/-- The Hopf link whose components, of the colours `V` and `W`, take the Kirby colours `Ω_α` and
`Ω_β` has the value `(-1)^(r - 1) r ∑_k ∑_l d(α + k) d(β + l) q^((α + k)(β + l))` and no other. -/
theorem isKirbyColouredValue_hopfLink_iff (hr : 2 ≤ r) {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) (β : ℂ)
    {V W : WeightModuleB r} (hVW : V ≠ W) {Λ : ClosedDiagram r}
    (hΛ : Λ.figure = (RibbonDiagramB.encircledStrand V W).closure.figure)
    {κ : Fin 2 → Fin Λ.graph.ribbons} (h0 : Λ.colouring.ribbon (κ 0) = V)
    (h1 : Λ.colouring.ribbon (κ 1) = W) (x : ℂ) :
    IsKirbyColouredValue r Λ κ ![α, β] x ↔
      x = ∑ k ∈ weightSet r, ∑ l ∈ weightSet r, modifiedDim r (α + k) * modifiedDim r (β + l) *
        ((-1) ^ (r - 1) * r * qPow r ((α + k) * (β + l))) :=
  have h := isKirbyColouredValue_hopf hr hα β hVW hΛ h0 h1
  ⟨fun hx => isKirbyColouredValue_unique hx h, fun hx => hx ▸ h⟩

/-- The round annulus coloured by a Kirby colour `Ω_α` has the value `∑_{k ∈ H_r} d(α + k)²` and
no other. -/
theorem isKirbyColouredValue_roundAnnulus_iff (hr : 2 ≤ r) {α : ℂ} (hα : ∀ n : ℤ, α ≠ n)
    (X : WeightModuleB r) (ρ : Fin (Diagram.roundAnnulus X true).graph.ribbons) (x : ℂ) :
    IsKirbyColouredValue r (Diagram.roundAnnulus X true) (fun _ : Fin 1 => ρ) (fun _ => α) x ↔
      x = ∑ k ∈ weightSet r, modifiedDim r (α + k) ^ 2 :=
  ⟨fun h => IsColouredValue.unique h (isKirbyColouredValue_roundAnnulus hr hα X ρ),
    fun h => h ▸ isKirbyColouredValue_roundAnnulus hr hα X ρ⟩

end CGP
