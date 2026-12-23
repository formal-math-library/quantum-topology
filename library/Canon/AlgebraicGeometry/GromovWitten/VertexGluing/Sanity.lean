/-
Tests for the gluing of topological vertices.
-/
import Canon.AlgebraicGeometry.GromovWitten.ToricThreefold.Sanity
import Canon.AlgebraicGeometry.GromovWitten.VertexGluing
import Canon.Lemmas.FurtherTheory.VertexGluingSymmetry
import Canon.SymmetricFunction.TopologicalVertex.Crystal.Sanity

/-!
# Tests for the glued vertices, the exponential and the substitution `q = e^{iu}`

* a choice of sources exists, the glued vertices do not depend on it, only finitely many
  labellings have a given class, and the coefficient of `Q^0` is `1`;
* the resolved conifold in degree one gives `(2 sin (u/2))^(-2)`, and `O ⊕ O(-2)` over `ℙ¹`, whose
  framing integer is `-1`, the opposite sign in degree one and its two terms in degree two;
* two adjacent curves of the resolution of an `A₂` singularity times a line, in the class
  `2 C₁ + C₂`: the product of the single curves and one term of the class `C₁ + C₂`, which fixes the
  sign of the framing power against the variable of the vertex;
* local `ℙ²` in every degree, in the variable `1/q`, is the formula of Aganagic, Klemm, Mariño and
  Vafa for it, in their vertex;
* for every threefold the glued vertices are unchanged by inversion of `q`, hence they are the
  gluing rule of Aganagic, Klemm, Mariño and Vafa in their vertex and their orientation of the
  plane; with the other sign of the integers the chain of two curves has another coefficient;
* the exponential in degrees zero to three.
-/

noncomputable section

namespace GromovWitten.VertexGluingSanity

open ToricThreefoldSanity TopologicalVertex YoungDiagram
open ToricTriangulation hiding source_ne_target framing_swap curveClass_swap exists_degree_pos

/-- There are finitely many interior sides. -/
theorem finite_interiorSide (X : ToricTriangulation) : Finite X.InteriorSide :=
  Finite.of_injective (fun e : X.InteriorSide => e.1) Subtype.val_injective

/-- A choice of sources exists: from the lower to the higher numbered triangle. -/
theorem nonempty_sourceChoice (X : ToricTriangulation) : Nonempty X.SourceChoice :=
  ⟨⟨{e | e.source.1 < e.target.1}, fun e => by
    have h : e.source.1.val ≠ e.target.1.val := fun h' => source_ne_target X e (Fin.ext h')
    change e.source.1.val < e.target.1.val ↔ ¬e.target.1.val < e.source.1.val
    omega⟩⟩

/-- The partition at the target is the transpose of that at the source, of the same size. -/
theorem labelling_swap {X : ToricTriangulation} {L : Fin X.numTriangles × Fin 3 → YoungDiagram}
    (hL : X.IsGluingLabelling L) (e : X.InteriorSide) :
    L e.swap.source = (L e.source).transpose ∧ (L e.swap.source).card = (L e.source).card := by
  have h : L e.swap.source = (L e.source).transpose := hL.2 _ _ e.2
  refine ⟨h, ?_⟩
  rw [h]
  exact Finset.card_map _

/-- The factor of a side does not depend on its orientation. -/
theorem sideFactor_swap {X : ToricTriangulation} {L : Fin X.numTriangles × Fin 3 → YoungDiagram}
    (hL : X.IsGluingLabelling L) (e : X.InteriorSide) : sideFactor L e.swap = sideFactor L e := by
  obtain ⟨h, hc⟩ := labelling_swap hL e
  unfold sideFactor
  rw [framing_swap, hc, h, KappaSanity.kappa_transpose]
  congr 1
  · rw [show (e.framing + 1) * ((L e.source).card : ℤ) =
        (-e.framing + 1) * ((L e.source).card : ℤ) + 2 * (e.framing * (L e.source).card) by ring,
      zpow_add₀ (by norm_num), zpow_mul _ (2 : ℤ)]
    norm_num
  · congr 1
    ring

/-- A sum over the chosen orientations of a function of the unoriented sides does not depend on
the choice. -/
theorem finsum_sides_eq {M : Type*} [AddCommMonoid M] {X : ToricTriangulation}
    (S S' : X.SourceChoice) (f : X.InteriorSide → M) (hf : ∀ e, f e.swap = f e) :
    ∑ᶠ e ∈ S.sides, f e = ∑ᶠ e ∈ S'.sides, f e := by
  classical
  refine finsum_mem_eq_of_bijOn (fun e => if e ∈ S'.sides then e else e.swap)
    ⟨fun e _ => ?_, fun a ha b hb h => ?_, fun e he => ?_⟩ fun e _ => ?_
  · simp only
    split_ifs with h
    · exact h
    · exact Classical.byContradiction fun h' => h ((S'.mem_iff_swap_notMem e).2 h')
  · simp only at h
    split_ifs at h
    · exact h
    · exact absurd ha (fun ha => (S.mem_iff_swap_notMem b).1 hb (h ▸ ha))
    · exact absurd hb (fun hb => (S.mem_iff_swap_notMem a).1 ha (h.symm ▸ hb))
    · exact congrArg InteriorSide.swap h
  · by_cases hs : e ∈ S.sides
    · exact ⟨e, hs, if_pos he⟩
    · refine ⟨e.swap, Classical.byContradiction fun h' => hs ((S.mem_iff_swap_notMem e).2 h'), ?_⟩
      exact if_neg ((S'.mem_iff_swap_notMem e).1 he)
  · split_ifs
    · rfl
    · exact (hf e).symm

/-- The same for products. -/
theorem finprod_sides_eq {M : Type*} [CommMonoid M] {X : ToricTriangulation}
    (S S' : X.SourceChoice) (f : X.InteriorSide → M) (hf : ∀ e, f e.swap = f e) :
    ∏ᶠ e ∈ S.sides, f e = ∏ᶠ e ∈ S'.sides, f e := by
  classical
  refine finprod_mem_eq_of_bijOn (fun e => if e ∈ S'.sides then e else e.swap)
    ⟨fun e _ => ?_, fun a ha b hb h => ?_, fun e he => ?_⟩ fun e _ => ?_
  · simp only
    split_ifs with h
    · exact h
    · exact Classical.byContradiction fun h' => h ((S'.mem_iff_swap_notMem e).2 h')
  · simp only at h
    split_ifs at h
    · exact h
    · exact absurd ha (fun ha => (S.mem_iff_swap_notMem b).1 hb (h ▸ ha))
    · exact absurd hb (fun hb => (S.mem_iff_swap_notMem a).1 ha (h.symm ▸ hb))
    · exact congrArg InteriorSide.swap h
  · by_cases hs : e ∈ S.sides
    · exact ⟨e, hs, if_pos he⟩
    · refine ⟨e.swap, Classical.byContradiction fun h' => hs ((S.mem_iff_swap_notMem e).2 h'), ?_⟩
      exact if_neg ((S'.mem_iff_swap_notMem e).1 he)
  · split_ifs
    · rfl
    · exact (hf e).symm

/-- The glued vertices do not depend on the choice of sources. -/
theorem gluingCoeff_sourceChoice (X : ToricTriangulation) (S S' : X.SourceChoice)
    (β : ℤ × ℤ →₀ ℤ) : X.gluingCoeff S β = X.gluingCoeff S' β := by
  have hc : ∀ L, X.IsGluingLabelling L → labellingClass S L = labellingClass S' L := fun L hL =>
    finsum_sides_eq S S' _ fun e => by rw [(labelling_swap hL e).2, curveClass_swap]
  have hset : {L | X.IsGluingLabelling L ∧ labellingClass S L = β} =
      {L | X.IsGluingLabelling L ∧ labellingClass S' L = β} :=
    Set.ext fun L => and_congr_right fun hL => by rw [hc L hL]
  unfold gluingCoeff
  rw [hset]
  refine finsum_mem_congr rfl fun L hL => ?_
  rw [finprod_sides_eq S S' _ (sideFactor_swap hL.1)]

/-- The diagrams of bounded size are finitely many. -/
theorem finite_card_le (n : ℕ) : {μ : YoungDiagram | μ.card ≤ n}.Finite := by
  refine Set.Finite.subset (Set.Finite.preimage (f := YoungDiagram.cells)
    (fun a _ b _ h => YoungDiagram.ext h)
    (Finset.range n ×ˢ Finset.range n).powerset.finite_toSet) fun μ hμ => ?_
  simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_powerset]
  intro c hc
  have hsub : (Finset.range (c.1 + 1) ×ˢ {c.2}) ∪ ({c.1} ×ˢ Finset.range (c.2 + 1)) ⊆ μ.cells := by
    intro d hd
    refine μ.isLowerSet (show d ≤ c from ?_) hc
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_singleton] at hd
    exact Prod.le_def.2 (by omega)
  have h1 := Finset.card_le_card (Finset.union_subset_left hsub)
  have h2 := Finset.card_le_card (Finset.union_subset_right hsub)
  simp only [Finset.card_product, Finset.card_range, Finset.card_singleton, mul_one, one_mul]
    at h1 h2
  simp only [Set.mem_ofPred_eq, YoungDiagram.card] at hμ
  simp only [Finset.mem_product, Finset.mem_range]
  omega

/-- Only finitely many labellings have a given class. -/
theorem finite_labellings (X : ToricTriangulation) (S : X.SourceChoice) (β : ℤ × ℤ →₀ ℤ) :
    {L | X.IsGluingLabelling L ∧ labellingClass S L = β}.Finite := by
  classical
  obtain ⟨h, hpos⟩ := exists_degree_pos X
  have := finite_interiorSide X
  set D := (Finsupp.linearCombination ℤ h β).toNat
  refine Set.Finite.subset (Set.Finite.pi fun _ : Fin X.numTriangles × Fin 3 => finite_card_le D)
    fun L hL a _ => ?_
  obtain ⟨hlab, hcl⟩ := hL
  by_cases ha : ∃ b, X.Adjacent a b
  · obtain ⟨b, hab⟩ := ha
    obtain ⟨e, he, hcard⟩ : ∃ e ∈ S.sides, (L e.source).card = (L a).card := by
      let e₀ : X.InteriorSide := ⟨(a, b), hab⟩
      by_cases h0 : e₀ ∈ S.sides
      · exact ⟨e₀, h0, rfl⟩
      · exact ⟨e₀.swap, Classical.byContradiction fun h' => h0 ((S.mem_iff_swap_notMem e₀).2 h'),
          (labelling_swap hlab e₀).2⟩
    have hfin : S.sides.Finite := Set.toFinite _
    rw [labellingClass, finsum_mem_eq_finite_toFinset_sum _ hfin] at hcl
    have hdeg := congrArg (Finsupp.linearCombination ℤ h) hcl
    rw [map_sum] at hdeg
    have hle := Finset.single_le_sum (f := fun e : X.InteriorSide =>
      Finsupp.linearCombination ℤ h ((L e.source).card • curveClass e))
      (fun e _ => by rw [map_nsmul]; exact nsmul_nonneg (hpos e).le _) (hfin.mem_toFinset.2 he)
    rw [hdeg, map_nsmul, nsmul_eq_mul, hcard] at hle
    show (L a).card ≤ D
    have := hpos e
    have hmul : ((L a).card : ℤ) ≤ Finsupp.linearCombination ℤ h β := by nlinarith
    omega
  · push Not at ha
    show (L a).card ≤ D
    rw [hlab.1 a ha]
    exact Nat.zero_le _

/-- The empty diagram is the only one of size zero. -/
theorem eq_bot_of_card_eq_zero {μ : YoungDiagram} (h : μ.card = 0) : μ = ⊥ :=
  YoungDiagram.ext (Finset.card_eq_zero.1 h)

/-- The coefficient of `Q^0` is `1`. -/
theorem gluingCoeff_zero (X : ToricTriangulation) (S : X.SourceChoice) :
    X.gluingCoeff S 0 = 1 := by
  classical
  have := finite_interiorSide X
  obtain ⟨h, hpos⟩ := exists_degree_pos X
  have hset : {L | X.IsGluingLabelling L ∧ labellingClass S L = 0} = {fun _ => ⊥} := by
    ext L
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hlab, hcl⟩
      funext a
      by_cases ha : ∃ b, X.Adjacent a b
      · obtain ⟨b, hab⟩ := ha
        have hfin : S.sides.Finite := Set.toFinite _
        rw [labellingClass, finsum_mem_eq_finite_toFinset_sum _ hfin] at hcl
        have hdeg := congrArg (Finsupp.linearCombination ℤ h) hcl
        rw [map_sum, map_zero, Finset.sum_eq_zero_iff_of_nonneg fun e _ => by
          rw [map_nsmul]; exact nsmul_nonneg (hpos e).le _] at hdeg
        have key : ∀ e ∈ S.sides, (L e.source).card = 0 := fun e he => by
          have := hdeg e (hfin.mem_toFinset.2 he)
          rw [map_nsmul, nsmul_eq_mul, mul_eq_zero] at this
          exact_mod_cast this.resolve_right (hpos e).ne'
        let e₀ : X.InteriorSide := ⟨(a, b), hab⟩
        by_cases h0 : e₀ ∈ S.sides
        · exact eq_bot_of_card_eq_zero (key e₀ h0)
        · refine eq_bot_of_card_eq_zero ((labelling_swap hlab e₀).2.symm.trans (key _ ?_))
          exact Classical.byContradiction fun h' => h0 ((S.mem_iff_swap_notMem e₀).2 h')
      · push Not at ha
        exact hlab.1 a ha
    · rintro rfl
      refine ⟨⟨fun _ _ => rfl, fun _ _ _ => Sanity.transpose_bot.symm⟩, ?_⟩
      simp [labellingClass, YoungDiagram.card]
  rw [gluingCoeff, hset, finsum_mem_singleton, finprod_mem_eq_one_of_forall_eq_one fun e _ => by
    simp [sideFactor, YoungDiagram.card, KappaSanity.kappa_values.1], one_mul]
  exact Finset.prod_eq_one fun σ _ => CrystalSanity.crystalVertex_bot

/-- The labelling with one partition on one side. -/
def singleLabelling {X : ToricTriangulation} (e₀ : X.InteriorSide) (μ : YoungDiagram)
    (a : Fin X.numTriangles × Fin 3) : YoungDiagram :=
  if a = e₀.source then μ else if a = e₀.target then μ.transpose else ⊥

/-- With one interior side the coefficient in degree `n` is the sum over the diagrams of size
`n`. -/
theorem gluingCoeff_single {X : ToricTriangulation} (S : X.SourceChoice) (e₀ : X.InteriorSide)
    (hS : S.sides = {e₀}) (hadj : ∀ e : X.InteriorSide, e = e₀ ∨ e = e₀.swap)
    (h0 : curveClass e₀ ≠ 0) (n : ℕ) :
    X.gluingCoeff S (n • curveClass e₀) =
      ∑ᶠ μ ∈ {μ : YoungDiagram | μ.card = n}, sideFactor (singleLabelling e₀ μ) e₀ *
        ∏ σ, crystalVertex (singleLabelling e₀ μ (σ, 0)) (singleLabelling e₀ μ (σ, 1))
          (singleLabelling e₀ μ (σ, 2)) := by
  classical
  have hst : e₀.target ≠ e₀.source := fun h =>
    source_ne_target X e₀ (congrArg Prod.fst h).symm
  have hcl : ∀ L, labellingClass S L = (L e₀.source).card • curveClass e₀ := fun L => by
    rw [labellingClass, hS, finsum_mem_singleton]
  have hlab : ∀ μ, X.IsGluingLabelling (singleLabelling e₀ μ) := fun μ => by
    refine ⟨fun a ha => ?_, fun a b hab => ?_⟩
    · rw [singleLabelling, if_neg, if_neg]
      · rintro rfl; exact ha _ e₀.swap.2
      · rintro rfl; exact ha _ e₀.2
    · rcases hadj ⟨(a, b), hab⟩ with h | h <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Subtype.ext_iff.1 h)
      · change singleLabelling e₀ μ e₀.target = (singleLabelling e₀ μ e₀.source).transpose
        rw [singleLabelling, singleLabelling, if_neg hst, if_pos rfl, if_pos rfl]
      · change singleLabelling e₀ μ e₀.source = (singleLabelling e₀ μ e₀.target).transpose
        rw [singleLabelling, singleLabelling, if_pos rfl, if_neg hst, if_pos rfl,
          YoungDiagram.transpose_transpose]
  rw [gluingCoeff]
  refine (finsum_mem_eq_of_bijOn (singleLabelling e₀) ?_ fun μ _ => ?_).symm
  on_goal 1 => refine ⟨fun μ hμ => ⟨hlab μ, ?_⟩, fun μ _ ν _ h => ?_, fun L hL => ?_⟩
  · simp only [Set.mem_ofPred_eq] at hμ
    rw [hcl, singleLabelling, if_pos rfl, hμ]
  · simpa [singleLabelling] using congrFun h e₀.source
  · obtain ⟨hL, hc⟩ := hL
    rw [hcl] at hc
    refine ⟨L e₀.source, ?_, funext fun a => ?_⟩
    · simp only [Set.mem_ofPred_eq]
      obtain ⟨p, hp⟩ := Finsupp.ne_iff.1 h0
      have := DFunLike.congr_fun hc p
      simp only [Finsupp.smul_apply, nsmul_eq_mul] at this
      exact_mod_cast mul_right_cancel₀ (by simpa using hp) this
    · unfold singleLabelling
      split_ifs with h1 h2
      · rw [h1]
      · rw [h2]; exact (hL.2 _ _ e₀.2).symm
      · refine (hL.1 a fun b hab => ?_).symm
        rcases hadj ⟨(a, b), hab⟩ with h | h
        · exact h1 (congrArg (fun e : X.InteriorSide => e.source) h)
        · exact h2 (congrArg (fun e : X.InteriorSide => e.source) h)
  · rw [hS, finprod_mem_singleton]
    rfl

/-- The diagrams of size one and two. -/
theorem card_one_two :
    {μ : YoungDiagram | μ.card = 1} = {ofRowLens [1] (by decide)} ∧
      {μ : YoungDiagram | μ.card = 2} =
        {ofRowLens [2] (by decide), ofRowLens [1, 1] (by decide)} := by
  have corner : ∀ (μ : YoungDiagram), μ.card ≠ 0 → ((0, 0) : ℕ × ℕ) ∈ μ.cells := fun μ h => by
    obtain ⟨c, hc⟩ := Finset.card_ne_zero.1 h
    exact μ.isLowerSet ⟨Nat.zero_le _, Nat.zero_le _⟩ hc
  constructor <;> ext μ <;> simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_insert_iff]
  · refine ⟨fun h => YoungDiagram.ext ?_, fun h => by rw [h]; decide⟩
    obtain ⟨c, hc⟩ := Finset.card_eq_one.1 h
    have := corner μ (by omega)
    rw [hc, Finset.mem_singleton] at this
    rw [hc, ← this]
    decide
  · refine ⟨fun h => ?_, fun h => by rcases h with rfl | rfl <;> decide⟩
    have h00 := corner μ (by omega)
    obtain ⟨c, hc⟩ : ∃ c, μ.cells.erase (0, 0) = {c} :=
      Finset.card_eq_one.1 (by
        rw [Finset.card_erase_of_mem h00]
        simp only [YoungDiagram.card] at h
        omega)
    have hcells : μ.cells = {((0, 0) : ℕ × ℕ), c} := by
      rw [← Finset.insert_erase h00, hc]
    have hne : c ≠ (0, 0) := fun h' => by
      have : c ∈ μ.cells.erase (0, 0) := by rw [hc]; exact Finset.mem_singleton_self c
      exact (Finset.mem_erase.1 this).1 h'
    have hlow : ∀ d : ℕ × ℕ, d ≤ c → d = (0, 0) ∨ d = c := fun d hd => by
      have := μ.isLowerSet hd (show c ∈ μ.cells by rw [hcells]; simp)
      rw [hcells] at this
      simpa using this
    obtain ⟨i, j⟩ := c
    rcases i with _ | i <;> rcases j with _ | j
    · exact absurd rfl hne
    · left
      rcases hlow (0, 1) (by simp) with h' | h'
      · simp at h'
      · refine YoungDiagram.ext ?_
        rw [hcells, ← h']
        decide
    · right
      rcases hlow (1, 0) (by simp) with h' | h'
      · simp at h'
      · refine YoungDiagram.ext ?_
        rw [hcells, ← h']
        decide
    · rcases hlow (0, j + 1) (by simp) with h' | h' <;> simp at h'

/-- `O ⊕ O(-2)` over `ℙ¹`. -/
def lineTimesSurface : ToricTriangulation where
  numTriangles := 2
  numTriangles_pos := by decide
  vertex := ![![(0, 0), (1, 0), (0, 1)], ![(2, 0), (0, 1), (1, 0)]]
  det_eq_one := by decide
  range_injective σ τ h := triangle_injective _ (by decide) σ τ h
  exists_height := ⟨fun p => if p = (0, 0) ∨ p = (2, 0) then 1 else 0, fun σ => by
    fin_cases σ
    · exact ⟨-1, -1, 1, by decide, by simp [Fin.forall_fin_succ]⟩
    · exact ⟨1, 1, -1, by decide, by simp [Fin.forall_fin_succ]⟩⟩

/-- Its compact curve, from the first triangle to the second. -/
def surfaceCurve : lineTimesSurface.InteriorSide :=
  ⟨((⟨0, by decide⟩, 1), (⟨1, by decide⟩, 1)), by unfold Adjacent; decide⟩

/-- Its framing integer is `-1`. -/
theorem surfaceCurve_framing : surfaceCurve.framing = -1 := by decide

/-- The choice of the first triangle as source, on a threefold with two of them. -/
theorem mem_sides_iff (X : ToricTriangulation) (hX : X.numTriangles = 2) (e : X.InteriorSide) :
    e.source.1.val = 0 ↔ ¬e.swap.source.1.val = 0 := by
  have h := source_ne_target X e
  have h1 := e.source.1.isLt
  have h2 := e.target.1.isLt
  have h3 : e.source.1.val ≠ e.target.1.val := fun h' => h (Fin.ext h')
  change _ ↔ ¬e.target.1.val = 0
  omega

/-- The conifold with its first triangle as source. -/
def conifoldSource : conifold.SourceChoice :=
  ⟨{e | e.source.1.val = 0}, mem_sides_iff _ rfl⟩

/-- `O ⊕ O(-2)` with its first triangle as source. -/
def surfaceSource : lineTimesSurface.SourceChoice :=
  ⟨{e | e.source.1.val = 0}, mem_sides_iff _ rfl⟩

theorem interiorSide_conifold :
    conifoldSource.sides = {conifoldCurve} ∧
      ∀ e : conifold.InteriorSide, e = conifoldCurve ∨ e = conifoldCurve.swap := by
  have key : ∀ a b : Fin 2 × Fin 3, conifold.Adjacent a b →
      (a = (0, 1) ∧ b = (1, 1)) ∨ (a = (1, 1) ∧ b = (0, 1)) := by
    unfold Adjacent
    decide
  have hall : ∀ e : conifold.InteriorSide, e = conifoldCurve ∨ e = conifoldCurve.swap :=
    fun ⟨⟨a, b⟩, hab⟩ => (key a b hab).imp (fun h => Subtype.ext (Prod.ext h.1 h.2))
      (fun h => Subtype.ext (Prod.ext h.1 h.2))
  refine ⟨Set.ext fun e => ?_, hall⟩
  rcases hall e with rfl | rfl
  · exact iff_of_true rfl rfl
  · refine iff_of_false (fun h => Nat.one_ne_zero h) fun h => ?_
    exact absurd (congrArg (fun e : conifold.InteriorSide => e.1.1.1.val) h) (by decide)

theorem interiorSide_surface :
    surfaceSource.sides = {surfaceCurve} ∧
      ∀ e : lineTimesSurface.InteriorSide, e = surfaceCurve ∨ e = surfaceCurve.swap := by
  have key : ∀ a b : Fin 2 × Fin 3, lineTimesSurface.Adjacent a b →
      (a = (0, 1) ∧ b = (1, 1)) ∨ (a = (1, 1) ∧ b = (0, 1)) := by
    unfold Adjacent
    decide
  have hall : ∀ e : lineTimesSurface.InteriorSide, e = surfaceCurve ∨ e = surfaceCurve.swap :=
    fun ⟨⟨a, b⟩, hab⟩ => (key a b hab).imp (fun h => Subtype.ext (Prod.ext h.1 h.2))
      (fun h => Subtype.ext (Prod.ext h.1 h.2))
  refine ⟨Set.ext fun e => ?_, hall⟩
  rcases hall e with rfl | rfl
  · exact iff_of_true rfl rfl
  · refine iff_of_false (fun h => Nat.one_ne_zero h) fun h => ?_
    exact absurd (congrArg (fun e : lineTimesSurface.InteriorSide => e.1.1.1.val) h) (by decide)

theorem curveClass_ne_zero (X : ToricTriangulation) (e : X.InteriorSide) :
    curveClass e ≠ 0 := fun h0 => by
  obtain ⟨h, hpos⟩ := exists_degree_pos X
  simpa [h0] using hpos e

/-- A row on the curve of the conifold at the first triangle and a column at the second. -/
def conifoldLabelling (a : Fin conifold.numTriangles × Fin 3) : YoungDiagram :=
  if a.2 = 1 then
    if a.1.val = 0 then ofRowLens [2] (by decide) else ofRowLens [1, 1] (by decide)
  else ⊥

/-- It is a labelling, of twice the class of the curve; a box on every side is none. -/
theorem labelling_conifold :
    conifold.IsGluingLabelling conifoldLabelling ∧
      labellingClass conifoldSource conifoldLabelling = 2 • curveClass conifoldCurve ∧
        ¬conifold.IsGluingLabelling fun _ => ofRowLens [1] (by decide) := by
  have key : ∀ a : Fin 2 × Fin 3, a.2 = 1 → ∃ b, conifold.Adjacent a b := by
    unfold Adjacent
    decide
  refine ⟨⟨fun a ha => if_neg fun h => (key a h).elim ha, fun a b hab => ?_⟩, ?_, fun h => ?_⟩
  · rcases interiorSide_conifold.2 ⟨(a, b), hab⟩ with h | h <;>
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Subtype.ext_iff.1 h)
    · exact Sanity.transpose_row_two.symm
    · exact ((congrArg YoungDiagram.transpose Sanity.transpose_row_two).symm.trans
        (YoungDiagram.transpose_transpose _)).symm
  · rw [labellingClass, interiorSide_conifold.1, finsum_mem_singleton]
    rfl
  · have := congrArg YoungDiagram.cells (h.1 (⟨0, by decide⟩, 0) (by unfold Adjacent; decide))
    revert this
    decide

/-- The resolved conifold in degree one: `-q/(1 - q)²`. -/
theorem gluingCoeff_conifold :
    conifold.gluingCoeff conifoldSource (curveClass conifoldCurve) =
      -(RatFunc.X / (1 - RatFunc.X ^ 2)) ^ 2 := by
  have h := gluingCoeff_single conifoldSource conifoldCurve interiorSide_conifold.1
    interiorSide_conifold.2 (curveClass_ne_zero _ _) 1
  rw [one_nsmul] at h
  have hprod : ∀ μ, ∏ σ, crystalVertex (singleLabelling conifoldCurve μ (σ, 0))
      (singleLabelling conifoldCurve μ (σ, 1)) (singleLabelling conifoldCurve μ (σ, 2)) =
      crystalVertex ⊥ μ ⊥ * crystalVertex ⊥ μ.transpose ⊥ :=
    fun μ => (Fin.prod_univ_two _).trans rfl
  rw [h, card_one_two.1, finsum_mem_singleton, hprod, Sanity.transpose_box,
    CrystalSanity.crystalVertex_box.2.1, sideFactor, conifold_framing.1,
    show singleLabelling conifoldCurve (ofRowLens [1] (by decide)) conifoldCurve.source =
      ofRowLens [1] (by decide) from if_pos rfl, KappaSanity.kappa_values.2.1]
  simp [show (ofRowLens [1] (by decide)).card = 1 from rfl, pow_two]

/-- `O ⊕ O(-2)` over `ℙ¹` in degree one: `q/(1 - q)²`, and in degree two the row and the column
give `(q⁴ + q²)/((1 - q)(1 - q²))²`. -/
theorem gluingCoeff_surface :
    lineTimesSurface.gluingCoeff surfaceSource (curveClass surfaceCurve) =
        (RatFunc.X / (1 - RatFunc.X ^ 2)) ^ 2 ∧
      lineTimesSurface.gluingCoeff surfaceSource (2 • curveClass surfaceCurve) =
        (RatFunc.X ^ 8 + RatFunc.X ^ 4) / ((1 - RatFunc.X ^ 2) * (1 - RatFunc.X ^ 4)) ^ 2 := by
  have h := gluingCoeff_single surfaceSource surfaceCurve interiorSide_surface.1
    interiorSide_surface.2 (curveClass_ne_zero _ _)
  have hterm : ∀ μ : YoungDiagram,
      sideFactor (singleLabelling surfaceCurve μ) surfaceCurve *
        ∏ σ, crystalVertex (singleLabelling surfaceCurve μ (σ, 0))
          (singleLabelling surfaceCurve μ (σ, 1)) (singleLabelling surfaceCurve μ (σ, 2)) =
      RatFunc.X ^ μ.kappa * (crystalVertex ⊥ μ ⊥ * crystalVertex ⊥ μ.transpose ⊥) := fun μ => by
    have hprod : ∏ σ, crystalVertex (singleLabelling surfaceCurve μ (σ, 0))
        (singleLabelling surfaceCurve μ (σ, 1)) (singleLabelling surfaceCurve μ (σ, 2)) =
        crystalVertex ⊥ μ ⊥ * crystalVertex ⊥ μ.transpose ⊥ := (Fin.prod_univ_two _).trans rfl
    rw [hprod, sideFactor, surfaceCurve_framing,
      show singleLabelling surfaceCurve μ surfaceCurve.source = μ from if_pos rfl]
    simp
  refine ⟨?_, ?_⟩
  · have h1 := h 1
    rw [one_nsmul] at h1
    rw [h1, card_one_two.1, finsum_mem_singleton, hterm, Sanity.transpose_box,
      KappaSanity.kappa_values.2.1, CrystalSanity.crystalVertex_box.2.1, zpow_zero, one_mul]
    ring
  · have hne : ofRowLens [2] (by decide) ≠ ofRowLens [1, 1] (by decide) := fun e => by
      have := congrArg (fun d : YoungDiagram => d.cells) e
      revert this
      decide
    have hr : (ofRowLens [2] (by decide)).kappa = 2 := by
      rw [KappaSanity.kappa_eq_two_mul_contentSum]; decide
    have hc : (ofRowLens [1, 1] (by decide)).kappa = -2 := by
      rw [KappaSanity.kappa_eq_two_mul_contentSum]; decide
    have ht : (ofRowLens [1, 1] (by decide)).transpose = ofRowLens [2] (by decide) := by
      rw [← Sanity.transpose_row_two, YoungDiagram.transpose_transpose]
    rw [h 2, card_one_two.2, finsum_mem_pair hne, hterm, hterm, Sanity.transpose_row_two, ht,
      hr, hc, CrystalSanity.crystalVertex_two_boxes.1,
      CrystalSanity.crystalVertex_cyclic ⊥ (ofRowLens [1, 1] (by decide)) ⊥,
      CrystalSanity.crystalVertex_cyclic (ofRowLens [1, 1] (by decide)) ⊥ ⊥,
      CrystalSanity.crystalVertex_two_boxes.2.2, zpow_neg, zpow_ofNat]
    field_simp [RatFunc.X_ne_zero]

/-- The conifold with the first triangle listed from another vertex. -/
def conifoldRelisted : ToricTriangulation where
  numTriangles := 2
  numTriangles_pos := by decide
  vertex := ![![(0, 1), (0, 0), (1, 0)], ![(1, 1), (0, 1), (1, 0)]]
  det_eq_one := by decide
  range_injective σ τ h := triangle_injective _ (by decide) σ τ h
  exists_height := ⟨fun p => if p = (0, 0) ∨ p = (1, 1) then 1 else 0, fun σ => by
    fin_cases σ
    · exact ⟨-1, -1, 1, by decide, by simp [Fin.forall_fin_succ]⟩
    · exact ⟨1, 1, -1, by decide, by simp [Fin.forall_fin_succ]⟩⟩

/-- Its curve, from the last side of the first triangle. -/
def relistedCurve : conifoldRelisted.InteriorSide :=
  ⟨((⟨0, by decide⟩, 2), (⟨1, by decide⟩, 1)), by unfold Adjacent; decide⟩

/-- The relisted conifold with its first triangle as source. -/
def relistedSource : conifoldRelisted.SourceChoice :=
  ⟨{e | e.source.1.val = 0}, mem_sides_iff _ rfl⟩

/-- The first vertex of a triangle plays no part: the relisted conifold in degree one gives the
same as the conifold. -/
theorem gluingCoeff_conifoldRelisted :
    conifoldRelisted.gluingCoeff relistedSource (curveClass relistedCurve) =
      -(RatFunc.X / (1 - RatFunc.X ^ 2)) ^ 2 := by
  have key : ∀ a b : Fin 2 × Fin 3, conifoldRelisted.Adjacent a b →
      (a = (0, 2) ∧ b = (1, 1)) ∨ (a = (1, 1) ∧ b = (0, 2)) := by
    unfold Adjacent
    decide
  have hall : ∀ e : conifoldRelisted.InteriorSide, e = relistedCurve ∨ e = relistedCurve.swap :=
    fun ⟨⟨a, b⟩, hab⟩ => (key a b hab).imp (fun h => Subtype.ext (Prod.ext h.1 h.2))
      (fun h => Subtype.ext (Prod.ext h.1 h.2))
  have hsides : relistedSource.sides = {relistedCurve} := by
    refine Set.ext fun e => ?_
    rcases hall e with rfl | rfl
    · exact iff_of_true rfl rfl
    · refine iff_of_false (fun h => Nat.one_ne_zero h) fun h => ?_
      exact absurd (congrArg (fun e : conifoldRelisted.InteriorSide => e.1.1.1.val) h) (by decide)
  have h := gluingCoeff_single relistedSource relistedCurve hsides hall (curveClass_ne_zero _ _) 1
  rw [one_nsmul] at h
  have hprod : ∀ μ, ∏ σ, crystalVertex (singleLabelling relistedCurve μ (σ, 0))
      (singleLabelling relistedCurve μ (σ, 1)) (singleLabelling relistedCurve μ (σ, 2)) =
      crystalVertex ⊥ ⊥ μ * crystalVertex ⊥ μ.transpose ⊥ :=
    fun μ => (Fin.prod_univ_two _).trans rfl
  rw [h, card_one_two.1, finsum_mem_singleton, hprod, Sanity.transpose_box,
    CrystalSanity.crystalVertex_box.2.1, CrystalSanity.crystalVertex_box.2.2, sideFactor,
    show relistedCurve.framing = 0 by decide,
    show singleLabelling relistedCurve (ofRowLens [1] (by decide)) relistedCurve.source =
      ofRowLens [1] (by decide) from if_pos rfl, KappaSanity.kappa_values.2.1]
  simp [show (ofRowLens [1] (by decide)).card = 1 from rfl, pow_two]

/-- A box on the curve of the conifold has the factor `-1`; on the curve of `O ⊕ O(-2)`, with
framing `-1`, a box has `1` and a row of two boxes `q`. -/
theorem sideFactor_values :
    sideFactor (fun _ => ofRowLens [1] (by decide)) conifoldCurve = -1 ∧
      sideFactor (fun _ => ofRowLens [1] (by decide)) surfaceCurve = 1 ∧
      sideFactor (fun _ => ofRowLens [2] (by decide)) surfaceCurve = RatFunc.X ^ 2 := by
  have hk : (ofRowLens [2] (by decide)).kappa = 2 := by
    rw [KappaSanity.kappa_eq_two_mul_contentSum]; decide
  simp [sideFactor, conifold_framing.1, surfaceCurve_framing, KappaSanity.kappa_values.2.1, hk,
    show (ofRowLens [1] (by decide)).card = 1 from rfl,
    show (ofRowLens [2] (by decide)).card = 2 from rfl]

/-- A box and a row on the second and third sides give
`q/((1 - q)(1 - q²))` times the box at `q^(-(1,1)-ρ)`. -/
theorem triangleFactor_box_row (σ : Fin lineTimesSurface.numTriangles) :
    triangleFactor
        (fun a : Fin lineTimesSurface.numTriangles × Fin 3 =>
          if a.2 = 0 then ⊥ else if a.2 = 1 then ofRowLens [1] (by decide)
          else ofRowLens [2] (by decide)) σ =
      RatFunc.X ^ 2 / ((1 - RatFunc.X ^ 2) * (1 - RatFunc.X ^ 4)) *
        ((RatFunc.X / (1 - RatFunc.X ^ 2)) + RatFunc.X⁻¹ - RatFunc.X ^ 3) := by
  have hX := RatFunc.X_ne_zero (K := ℚ)
  show crystalVertex ⊥ (ofRowLens [1] (by decide)) (ofRowLens [2] (by decide)) = _
  rw [crystalVertex, Sanity.vertex_box_row_value]
  simp only [map_mul, map_div₀, map_sub, map_add, map_one, map_pow, map_inv₀,
    CrystalSanity.invertVariable_X, inv_pow, inv_inv]
  field_simp

/-- The resolution of an `A₂` singularity times a line: a triangle cut into three from its apex. -/
def surfaceChain : ToricTriangulation where
  numTriangles := 3
  numTriangles_pos := by decide
  vertex := ![![(0, 0), (1, 0), (0, 1)], ![(1, 0), (2, 0), (0, 1)], ![(2, 0), (3, 0), (0, 1)]]
  det_eq_one := by decide
  range_injective σ τ h := triangle_injective _ (by decide) σ τ h
  exists_height := ⟨fun p => p.1 * p.1, fun σ => by
    fin_cases σ
    · exact ⟨1, 0, 0, by decide, by simp [Fin.forall_fin_succ]⟩
    · exact ⟨3, 2, -2, by decide, by simp [Fin.forall_fin_succ]⟩
    · exact ⟨5, 6, -6, by decide, by simp [Fin.forall_fin_succ]⟩⟩

/-- Its first curve, from the first triangle to the second. -/
def chainFirst : surfaceChain.InteriorSide :=
  ⟨((⟨0, by decide⟩, 1), (⟨1, by decide⟩, 2)), by unfold Adjacent; decide⟩

/-- Its second curve, from the second triangle to the third. -/
def chainSecond : surfaceChain.InteriorSide :=
  ⟨((⟨1, by decide⟩, 1), (⟨2, by decide⟩, 2)), by unfold Adjacent; decide⟩

/-- The chain with the lower numbered triangle as source. -/
def chainSource : surfaceChain.SourceChoice :=
  ⟨{e | e.source.1.val < e.target.1.val}, fun e => by
    have h : e.source.1.val ≠ e.target.1.val := fun h' => source_ne_target _ e (Fin.ext h')
    change e.source.1.val < e.target.1.val ↔ ¬e.target.1.val < e.source.1.val
    omega⟩

theorem interiorSide_chain :
    chainSource.sides = {chainFirst, chainSecond} ∧
      ∀ e : surfaceChain.InteriorSide,
        e = chainFirst ∨ e = chainFirst.swap ∨ e = chainSecond ∨ e = chainSecond.swap := by
  have key : ∀ a b : Fin 3 × Fin 3, surfaceChain.Adjacent a b →
      (a = (0, 1) ∧ b = (1, 2)) ∨ (a = (1, 2) ∧ b = (0, 1)) ∨
        (a = (1, 1) ∧ b = (2, 2)) ∨ (a = (2, 2) ∧ b = (1, 1)) := by
    unfold Adjacent
    decide
  have hall : ∀ e : surfaceChain.InteriorSide,
      e = chainFirst ∨ e = chainFirst.swap ∨ e = chainSecond ∨ e = chainSecond.swap :=
    fun ⟨⟨a, b⟩, hab⟩ => (key a b hab).imp (fun h => Subtype.ext (Prod.ext h.1 h.2))
      (Or.imp (fun h => Subtype.ext (Prod.ext h.1 h.2))
        (Or.imp (fun h => Subtype.ext (Prod.ext h.1 h.2))
          (fun h => Subtype.ext (Prod.ext h.1 h.2))))
  refine ⟨Set.ext fun e => ?_, hall⟩
  change e.1.1.1.val < e.1.2.1.val ↔ e = chainFirst ∨ e = chainSecond
  rcases hall e with rfl | rfl | rfl | rfl
  · exact iff_of_true (by decide) (Or.inl rfl)
  · refine iff_of_false (by decide) fun h => ?_
    rcases h with h | h <;>
      exact absurd (congrArg (fun e : surfaceChain.InteriorSide => e.1.1) h) (by decide)
  · exact iff_of_true (by decide) (Or.inr rfl)
  · refine iff_of_false (by decide) fun h => ?_
    rcases h with h | h <;>
      exact absurd (congrArg (fun e : surfaceChain.InteriorSide => e.1.1) h) (by decide)

/-- The labelling of the chain with the partition `μ` on the first curve and a box on the second. -/
def chainLabelling (μ : YoungDiagram) (a : Fin surfaceChain.numTriangles × Fin 3) : YoungDiagram :=
  if a = chainFirst.source then μ else if a = chainFirst.target then μ.transpose
  else if a = chainSecond.source ∨ a = chainSecond.target then ofRowLens [1] (by decide) else ⊥

/-- The labellings of the class `2 C₁ + C₂` of the chain: a row or a column on the first curve
and a box on the second. -/
theorem labelling_chain :
    {L | surfaceChain.IsGluingLabelling L ∧ labellingClass chainSource L =
        2 • curveClass chainFirst + curveClass chainSecond} =
      chainLabelling '' {μ | μ.card = 2} := by
  obtain ⟨hsides, hall⟩ := interiorSide_chain
  have hne : chainFirst ≠ chainSecond := fun h =>
    absurd (congrArg (fun e : surfaceChain.InteriorSide => e.1.1) h) (by decide)
  have hcl : ∀ L, labellingClass chainSource L =
      (L chainFirst.source).card • curveClass chainFirst +
        (L chainSecond.source).card • curveClass chainSecond := fun L => by
    rw [labellingClass, hsides, finsum_mem_pair hne]
  have h1 : curveClass chainFirst (0, 0) = 1 ∧ curveClass chainSecond (0, 0) = 0 ∧
      curveClass chainFirst (3, 0) = 0 ∧ curveClass chainSecond (3, 0) = 1 := by
    simp [curveClass, chainFirst, chainSecond, surfaceChain, InteriorSide.source,
      InteriorSide.target, InteriorSide.start, InteriorSide.finish, InteriorSide.normalDegree,
      InteriorSide.framing, apex, planeDet]
  ext L
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨hL, hc⟩
    rw [hcl] at hc
    have e1 := DFunLike.congr_fun hc ((0 : ℤ), (0 : ℤ))
    have e2 := DFunLike.congr_fun hc ((3 : ℤ), (0 : ℤ))
    simp [Finsupp.add_apply, Finsupp.smul_apply, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2] at e1 e2
    have c2 : L chainSecond.source = ofRowLens [1] (by decide) := by
      simpa using card_one_two.1.subset
        (show (L chainSecond.source).card = 1 by exact_mod_cast e2)
    refine ⟨L chainFirst.source, by exact_mod_cast e1, funext fun a => ?_⟩
    unfold chainLabelling
    split_ifs with ha hb hc'
    · rw [ha]
    · rw [hb]; exact (hL.2 _ _ chainFirst.2).symm
    · rcases hc' with rfl | rfl
      · exact c2.symm
      · rw [show L chainSecond.target = (L chainSecond.source).transpose from
          hL.2 _ _ chainSecond.2, c2, Sanity.transpose_box]
    · refine (hL.1 a fun b hab => ?_).symm
      rcases hall ⟨(a, b), hab⟩ with h | h | h | h <;>
        have h' := congrArg (fun e : surfaceChain.InteriorSide => e.source) h
      · exact ha h'
      · exact hb h'
      · exact hc' (Or.inl h')
      · exact hc' (Or.inr h')
  · rintro ⟨μ, hμ, rfl⟩
    refine ⟨⟨fun a ha => ?_, fun a b hab => ?_⟩, ?_⟩
    · unfold chainLabelling
      split_ifs with h2 h3 h4
      · subst h2; exact absurd chainFirst.2 (ha _)
      · subst h3; exact absurd chainFirst.swap.2 (ha _)
      · rcases h4 with rfl | rfl
        · exact absurd chainSecond.2 (ha _)
        · exact absurd chainSecond.swap.2 (ha _)
      · rfl
    · rcases hall ⟨(a, b), hab⟩ with h | h | h | h <;>
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Subtype.ext_iff.1 h)
      · rfl
      · exact (YoungDiagram.transpose_transpose μ).symm
      · exact Sanity.transpose_box.symm
      · exact Sanity.transpose_box.symm
    · rw [hcl, show chainLabelling μ chainFirst.source = μ from rfl,
        show chainLabelling μ chainSecond.source = ofRowLens [1] (by decide) from rfl, hμ,
        show (ofRowLens [1] (by decide)).card = 1 from rfl, one_nsmul]

/-- The class `2 C₁ + C₂` of the chain: the coefficient of `2 C₁` times that of `C₂`, and the
fourth power of `q^(1/2)/(1 - q)`, from `C₁` and `C₁ + C₂`. The invariants live on the multiples
of `C₁`, `C₂` and `C₁ + C₂` only, each the same series. -/
theorem gluingCoeff_chain :
    surfaceChain.gluingCoeff chainSource (2 • curveClass chainFirst + curveClass chainSecond) =
      (RatFunc.X ^ 8 + RatFunc.X ^ 4) / ((1 - RatFunc.X ^ 2) * (1 - RatFunc.X ^ 4)) ^ 2 *
          (RatFunc.X / (1 - RatFunc.X ^ 2)) ^ 2 +
        (RatFunc.X / (1 - RatFunc.X ^ 2)) ^ 4 := by
  have hne : ofRowLens [2] (by decide) ≠ ofRowLens [1, 1] (by decide) := fun e => by
    have := congrArg (fun d : YoungDiagram => d.cells) e
    revert this
    decide
  have hne' : chainLabelling (ofRowLens [2] (by decide)) ≠
      chainLabelling (ofRowLens [1, 1] (by decide)) := fun e => hne (congrFun e chainFirst.source)
  have hterm : ∀ μ : YoungDiagram,
      (∏ᶠ e ∈ chainSource.sides, sideFactor (chainLabelling μ) e) *
          ∏ σ, triangleFactor (chainLabelling μ) σ =
        RatFunc.X ^ μ.kappa * (crystalVertex ⊥ μ ⊥ *
          crystalVertex ⊥ (ofRowLens [1] (by decide)) μ.transpose *
          crystalVertex ⊥ ⊥ (ofRowLens [1] (by decide))) := fun μ => by
    rw [interiorSide_chain.1, finprod_mem_pair fun h =>
      absurd (congrArg (fun e : surfaceChain.InteriorSide => e.1.1) h) (by decide)]
    congr 1
    · simp [sideFactor, show chainFirst.framing = -1 by decide,
        show chainSecond.framing = -1 by decide,
        show chainLabelling μ chainFirst.source = μ from rfl,
        show chainLabelling μ chainSecond.source = ofRowLens [1] (by decide) from rfl,
        KappaSanity.kappa_values.2.1]
    · exact (Fin.prod_univ_three _).trans rfl
  have hcol : crystalVertex ⊥ (ofRowLens [1] (by decide)) (ofRowLens [1, 1] (by decide)) =
      RatFunc.X ^ 4 / ((1 - RatFunc.X ^ 2) * (1 - RatFunc.X ^ 4)) *
        (RatFunc.X / (1 - RatFunc.X ^ 2) + (RatFunc.X ^ 3)⁻¹ - RatFunc.X) := by
    have hX := RatFunc.X_ne_zero (K := ℚ)
    rw [crystalVertex, (Sanity.vertex_two_legs ⊥ _ _).1,
      SymmetricFunction.TwoBoxes.transpose_values.2, Sanity.hopfLinkW_row_two_box.1,
      Sanity.unknotW_two_boxes.1, SymmetricFunction.TwoBoxes.column_values.2.2.2]
    simp only [map_mul, map_div₀, map_sub, map_add, map_one, map_pow, map_inv₀,
      CrystalSanity.invertVariable_X, inv_pow, inv_inv, zpow_neg, zpow_ofNat]
    field_simp
  rw [gluingCoeff, labelling_chain, card_one_two.2, Set.image_pair, finsum_mem_pair hne', hterm,
    hterm, Sanity.transpose_row_two, SymmetricFunction.TwoBoxes.transpose_values.2,
    SymmetricFunction.TwoBoxes.row_values.2.2, SymmetricFunction.TwoBoxes.column_values.2.2.2,
    hcol, CrystalSanity.crystalVertex_box_row, CrystalSanity.crystalVertex_two_boxes.1,
    CrystalSanity.crystalVertex_cyclic ⊥ (ofRowLens [1, 1] (by decide)) ⊥,
    CrystalSanity.crystalVertex_cyclic (ofRowLens [1, 1] (by decide)) ⊥ ⊥,
    CrystalSanity.crystalVertex_two_boxes.2.2, CrystalSanity.crystalVertex_box.2.2,
    zpow_neg, zpow_ofNat]
  have d2 : (1 : RatFunc ℚ) - RatFunc.X ^ 2 ≠ 0 := fun h =>
    SymmetricFunction.TwoBoxes.ratFunc_pow_sub_one_ne_zero 2 two_pos (by linear_combination -h)
  have d4 : (1 : RatFunc ℚ) - RatFunc.X ^ 4 ≠ 0 := fun h =>
    SymmetricFunction.TwoBoxes.ratFunc_pow_sub_one_ne_zero 4 (by norm_num)
      (by linear_combination -h)
  have hX := RatFunc.X_ne_zero (K := ℚ)
  field_simp
  ring

/-- The three lines in the plane of local `ℙ²`, each from the side `2` of a triangle to the side
`0` of the next. -/
def planeSide (i : Fin 3) : localPlane.InteriorSide :=
  ⟨(((i : Fin 3), 2), ((show Fin 3 from i + 1), 0)), by
    unfold Adjacent
    revert i
    decide⟩

theorem sides_plane : ∀ e : localPlane.InteriorSide,
    ∃ i, e = planeSide i ∨ e = (planeSide i).swap := by
  have key : ∀ a b : Fin 3 × Fin 3, localPlane.Adjacent a b →
      ∃ i : Fin 3, (a = (i, 2) ∧ b = (i + 1, 0)) ∨ (a = (i + 1, 0) ∧ b = (i, 2)) := by
    unfold Adjacent
    decide
  rintro ⟨⟨a, b⟩, hab⟩
  obtain ⟨i, h⟩ := key a b hab
  exact ⟨i, h.imp (fun h => Subtype.ext (Prod.ext h.1 h.2))
    (fun h => Subtype.ext (Prod.ext h.1 h.2))⟩

/-- Local `ℙ²` with the side `2` as source of every line. -/
def planeSource : localPlane.SourceChoice :=
  ⟨{e | e.source.2 = 2}, fun e => by
    obtain ⟨i, rfl | rfl⟩ := sides_plane e
    · exact iff_of_true rfl fun h => Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 2) h
    · exact iff_of_false (fun h => Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 2) h) fun h => h rfl⟩

/-- The labelling of local `ℙ²` with `R i` on the line from the triangle `2 - i`. -/
def planeLabelling (R : Fin 3 → YoungDiagram) (a : Fin localPlane.numTriangles × Fin 3) :
    YoungDiagram :=
  if a.2 = 2 then R (2 - show Fin 3 from a.1)
  else if a.2 = 0 then (R (2 - ((show Fin 3 from a.1) - 1))).transpose else ⊥

/-- Local `ℙ²` in every degree: with `q` inverted the glued vertices are the sum over three
partitions of `(-1)^(∑|R_i|) q^(∑κ_(R_i))` times `C(∅,R₂,R₃ᵗ) C(∅,R₁,R₂ᵗ) C(∅,R₃,R₁ᵗ)`, the vertex
in the variable of Chern–Simons theory. So `q^(-n κ/2)` has its sign in the crystal variable. -/
theorem gluingCoeff_localPlane (d : ℕ) :
    invertVariable (localPlane.gluingCoeff planeSource (d • curveClass planeLine)) =
      ∑ᶠ R ∈ {R : Fin 3 → YoungDiagram | ∑ i, (R i).card = d},
        (-1) ^ d * RatFunc.X ^ (2 * ∑ i, (R i).kappa) *
          (vertex ⊥ (R 1) (R 2).transpose * vertex ⊥ (R 0) (R 1).transpose *
            vertex ⊥ (R 2) (R 0).transpose) := by
  classical
  have hsides : planeSource.sides = Set.range planeSide := by
    ext e
    constructor
    · intro he
      obtain ⟨i, rfl | rfl⟩ := sides_plane e
      · exact ⟨i, rfl⟩
      · exact absurd (show (0 : Fin 3) = 2 from he) (by decide)
    · rintro ⟨i, rfl⟩
      rfl
  have hinj : Function.Injective planeSide := fun i j h =>
    congrArg (fun e : localPlane.InteriorSide => e.source.1) h
  have hclass : ∀ i, curveClass (planeSide i) = curveClass planeLine := fun i => by
    fin_cases i <;>
      simp [curveClass, planeSide, planeLine, localPlane, InteriorSide.source, InteriorSide.target,
        InteriorSide.start, InteriorSide.finish, InteriorSide.normalDegree, InteriorSide.framing,
        apex, planeDet] <;> abel
  have hframing : ∀ i, (planeSide i).framing = 2 := fun i => by fin_cases i <;> decide
  have hsource : ∀ R i, planeLabelling R (planeSide i).source = R (2 - i) := fun R i => if_pos rfl
  have hsum : ∀ f : Fin 3 → ℕ, ∑ i, f (2 - i) = ∑ i, f i := fun f =>
    Equiv.sum_comp (Equiv.subLeft (2 : Fin 3)) f
  have hcl : ∀ L, labellingClass planeSource L =
      (∑ i, (L (planeSide i).source).card) • curveClass planeLine := fun L => by
    rw [labellingClass, hsides, finsum_mem_range hinj, finsum_eq_sum_of_fintype, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [hclass]
  have hprev : ∀ σ : Fin 3,
      localPlane.Adjacent ((show Fin 3 from σ), 0) ((show Fin 3 from σ - 1), 2) := by
    unfold Adjacent
    decide
  have hnext : ∀ σ : Fin 3,
      localPlane.Adjacent ((show Fin 3 from σ), 2) ((show Fin 3 from σ + 1), 0) :=
    fun σ => (planeSide σ).2
  have hmaps : ∀ R : Fin 3 → YoungDiagram, ∑ i, (R i).card = d →
      localPlane.IsGluingLabelling (planeLabelling R) ∧
        labellingClass planeSource (planeLabelling R) = d • curveClass planeLine := fun R hR => by
    refine ⟨⟨fun a ha => ?_, fun a b hab => ?_⟩, ?_⟩
    · obtain ⟨σ, j⟩ := a
      unfold planeLabelling
      split_ifs with h2 h0
      · obtain rfl : j = 2 := h2
        exact absurd (planeSide σ).2 (ha _)
      · obtain rfl : j = 0 := h0
        exact absurd (hprev σ) (ha _)
      · rfl
    · obtain ⟨i, h | h⟩ := sides_plane ⟨(a, b), hab⟩ <;>
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Subtype.ext_iff.1 h)
      · simp [planeLabelling, planeSide]
      · simp [planeLabelling, planeSide, InteriorSide.swap]
    · rw [hcl]
      simp only [hsource]
      rw [hsum fun i => (R i).card, hR]
  have hfin := finite_labellings localPlane planeSource (d • curveClass planeLine)
  rw [gluingCoeff, finsum_mem_eq_finite_toFinset_sum _ hfin, map_sum,
    ← finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine (finsum_mem_eq_of_bijOn planeLabelling ?_ fun R hR => ?_).symm
  on_goal 1 => refine ⟨fun R hR => hmaps R hR, fun R _ R' _ h => ?_, fun L hL => ?_⟩
  · funext i
    simpa [planeLabelling] using congrFun h ((show Fin 3 from 2 - i), 2)
  · obtain ⟨hL, hc⟩ := hL
    rw [hcl] at hc
    refine ⟨fun i => L ((show Fin 3 from 2 - i), 2), ?_, funext fun a => ?_⟩
    · simp only [Set.mem_ofPred_eq]
      rw [hsum fun i => (L ((show Fin 3 from i), 2)).card]
      obtain ⟨p, hp⟩ := Finsupp.ne_iff.1 (curveClass_ne_zero _ planeLine)
      have := DFunLike.congr_fun hc p
      simp only [Finsupp.smul_apply, nsmul_eq_mul] at this
      exact_mod_cast mul_right_cancel₀ (by simpa using hp) this
    · obtain ⟨σ, j⟩ := a
      unfold planeLabelling
      split_ifs with h2 h0
      · obtain rfl : j = 2 := h2
        exact congrArg (fun τ : Fin 3 => L ((show Fin 3 from τ), 2)) (sub_sub_cancel 2 (show Fin 3 from σ))
      · obtain rfl : j = 0 := h0
        refine (congrArg (fun τ : Fin 3 => (L ((show Fin 3 from τ), 2)).transpose)
          (sub_sub_cancel 2 ((show Fin 3 from σ) - 1))).trans ?_
        exact ((hL.2 _ _ (hprev σ)).symm ▸ YoungDiagram.transpose_transpose _ :
          (L ((show Fin 3 from (show Fin 3 from σ) - 1), 2)).transpose = L (σ, 0))
      · refine (hL.1 _ fun b hab => ?_).symm
        obtain ⟨i, h | h⟩ := sides_plane ⟨((σ, j), b), hab⟩ <;>
          have h' := congrArg (fun e : localPlane.InteriorSide => e.source.2) h
        · exact h2 h'
        · exact h0 h'
  · rw [map_mul, hsides, finprod_mem_range hinj, finprod_eq_prod_of_fintype, map_prod, map_prod]
    congr 1
    · simp only [sideFactor, hframing, hsource, map_mul, map_zpow₀, map_neg, map_one,
        CrystalSanity.invertVariable_X]
      rw [Finset.prod_mul_distrib]
      congr 1
      · rw [← hR, ← hsum fun i => (R i).card, ← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_congr rfl fun i _ => by
          rw [show ((2 : ℤ) + 1) * ((R (2 - i)).card : ℤ) =
            ((3 * (R (2 - i)).card : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_mul]
          norm_num
      · rw [Fin.prod_univ_three, Fin.sum_univ_three,
          show (2 : Fin 3) - 0 = 2 from rfl, show (2 : Fin 3) - 1 = 1 from rfl,
          show (2 : Fin 3) - 2 = 0 from rfl]
        simp only [inv_zpow', ← zpow_add₀ (RatFunc.X_ne_zero (K := ℚ))]
        congr 1
        ring
    · change _ = ∏ σ : Fin 3, invertVariable (triangleFactor (planeLabelling R) σ)
      rw [Fin.prod_univ_three]
      simp only [triangleFactor, crystalVertex, CrystalSanity.invertVariable_invertVariable]
      change vertex ⊥ (R 1) (R 2).transpose * vertex ⊥ (R 0) (R 1).transpose *
          vertex ⊥ (R 2) (R 0).transpose =
        vertex (R 0).transpose ⊥ (R 2) * vertex (R 2).transpose ⊥ (R 1) *
          vertex (R 1).transpose ⊥ (R 0)
      rw [(Sanity.vertex_cyclic (R 0).transpose ⊥ (R 2)).1,
        (Sanity.vertex_cyclic (R 2).transpose ⊥ (R 1)).1,
        (Sanity.vertex_cyclic (R 1).transpose ⊥ (R 0)).1]
      ring

/-- A choice of sources for the conifold is one of the two orientations of its curve. -/
theorem sourceChoice_conifold (S : conifold.SourceChoice) :
    S.sides = {conifoldCurve} ∨ S.sides = {conifoldCurve.swap} := by
  have hall := interiorSide_conifold.2
  have hne : conifoldCurve.swap ≠ conifoldCurve := fun h =>
    absurd (congrArg (fun e : conifold.InteriorSide => e.1.1.1.val) h) (by decide)
  by_cases h : conifoldCurve ∈ S.sides
  · refine Or.inl (Set.ext fun e => ?_)
    rcases hall e with rfl | rfl
    · simp [h]
    · simp [hne, (S.mem_iff_swap_notMem _).1 h]
  · refine Or.inr (Set.ext fun e => ?_)
    rcases hall e with rfl | rfl
    · simp [h, hne.symm]
    · simp only [Set.mem_singleton_iff, iff_true]
      exact (S.mem_iff_swap_notMem _).2 h

/-- `q^(1/2)` becomes `e^(iu/2)`. -/
theorem phaseExpansion_X :
    phaseExpansion RatFunc.X = HahnSeries.ofPowerSeries ℤ ℂ halfPhase := by
  have h : phaseExpansion (algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X) =
      HahnSeries.ofPowerSeries ℤ ℂ halfPhase := by
    rw [phaseExpansion, RatFunc.liftRingHom_apply]
    simp
  rwa [RatFunc.algebraMap_X] at h

/-- `q^(1/2) = 1 + iu/2 - u²/8 + ⋯`. -/
theorem coeff_phaseExpansion_X :
    (phaseExpansion RatFunc.X).coeff 0 = 1 ∧ (phaseExpansion RatFunc.X).coeff 1 = Complex.I / 2 ∧
      (phaseExpansion RatFunc.X).coeff 2 = -1 / 8 := by
  simp only [phaseExpansion_X, halfPhase]
  refine ⟨?_, ?_, ?_⟩
  · rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff]
    simp [PowerSeries.coeff_exp]
  · rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff]
    simp [PowerSeries.coeff_exp]
  · rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff]
    simp [PowerSeries.coeff_exp, div_pow, Complex.I_sq]
    norm_num

/-- `q^(1/2) - q^(-1/2) = 2 i sin (u/2)`. -/
theorem phaseExpansion_sub_inv :
    phaseExpansion RatFunc.X - (phaseExpansion RatFunc.X)⁻¹ =
      HahnSeries.C Complex.I * HahnSeries.map (twoSinHalf 1) (algebraMap ℚ ℂ) := by
  have hinv : (phaseExpansion RatFunc.X)⁻¹ = HahnSeries.ofPowerSeries ℤ ℂ
      (PowerSeries.rescale (-(Complex.I / 2)) (PowerSeries.exp ℂ)) := by
    refine inv_eq_of_mul_eq_one_left ?_
    rw [phaseExpansion_X, ← map_mul, halfPhase, PowerSeries.exp_mul_exp_eq_exp_add, neg_add_cancel,
      PowerSeries.rescale_zero_apply]
    simp
  rw [hinv, phaseExpansion_X, ← map_sub, twoSinHalf, HahnSeries.C_mul_eq_smul]
  ext m
  rw [HahnSeries.coeff_smul, HahnSeries.map_coeff]
  rcases Int.lt_or_le m 0 with hm | hm
  · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.ofPowerSeries_apply,
      HahnSeries.embDomain_of_notMem_range, HahnSeries.embDomain_of_notMem_range]
    · simp
    · rintro ⟨n, rfl⟩; exact absurd hm (not_lt.2 (Int.natCast_nonneg n))
    · rintro ⟨n, rfl⟩; exact absurd hm (not_lt.2 (Int.natCast_nonneg n))
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff]
    simp only [halfPhase, map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      PowerSeries.coeff_C_mul, PowerSeries.sin, PowerSeries.coeff_mk, Nat.cast_one, smul_eq_mul]
    rcases Nat.even_or_odd n with hn | hn
    · rw [if_pos hn, neg_pow, hn.neg_one_pow]
      simp
    · rw [if_neg (Nat.not_even_iff_odd.2 hn), neg_pow, hn.neg_one_pow]
      obtain ⟨k, rfl⟩ := hn
      have hk : (2 * k + 1) / 2 = k := by omega
      rw [hk, div_pow, pow_succ Complex.I, pow_mul, Complex.I_sq]
      simp [div_eq_mul_inv]
      ring

/-- The conifold in degree one is `(2 sin (u/2))^(-2)`. -/
theorem phaseExpansion_gluingCoeff_conifold :
    phaseExpansion (conifold.gluingCoeff conifoldSource (curveClass conifoldCurve)) =
      (HahnSeries.map (twoSinHalf 1) (algebraMap ℚ ℂ))⁻¹ ^ 2 := by
  have hX := RatFunc.X_ne_zero (K := ℚ)
  have hq : (RatFunc.X : RatFunc ℚ) / (1 - RatFunc.X ^ 2) =
      -(RatFunc.X - RatFunc.X⁻¹)⁻¹ := by
    rw [← inv_neg, ← inv_div]
    congr 1
    field_simp
    ring
  rw [gluingCoeff_conifold, hq, map_neg, map_pow, map_neg, map_inv₀, map_sub, map_inv₀,
    phaseExpansion_sub_inv, mul_inv, ← map_inv₀ HahnSeries.C,
    show ∀ a b : LaurentSeries ℂ, -(-(a * b)) ^ 2 = -a ^ 2 * b ^ 2 from fun a b => by ring,
    ← map_pow]
  simp [Complex.I_sq]

/-- In degree zero the exponential is one. -/
theorem exponentialCoeff_zero (N : ℕ → ℕ → ℚ) : exponentialCoeff N 0 = 1 := by
  have hset : {l : List ℕ | (0 : ℕ) ∉ l ∧ l.sum = 0} = {[]} := by
    ext l
    rcases l with _ | ⟨a, l⟩
    · simp
    · simp only [Set.mem_ofPred_eq, List.mem_cons, List.sum_cons, Set.mem_singleton_iff]
      exact iff_of_false (fun h => h.1 (Or.inl (by omega))) (by simp)
  rw [exponentialCoeff, hset, finsum_mem_singleton]
  simp

/-- In degrees one to three: `e₁`, `e₂ + e₁²/2` and `e₃ + e₁ e₂ + e₁³/6`. -/
theorem exponentialCoeff_low (N : ℕ → ℕ → ℚ) :
    exponentialCoeff N 1 = genusSeries (N · 1) ∧
      exponentialCoeff N 2 =
        genusSeries (N · 2) + HahnSeries.C (1 / 2) * genusSeries (N · 1) ^ 2 ∧
      exponentialCoeff N 3 = genusSeries (N · 3) + genusSeries (N · 1) * genusSeries (N · 2) +
        HahnSeries.C (1 / 6) * genusSeries (N · 1) ^ 3 := by
  have hlen : ∀ l : List ℕ, (0 : ℕ) ∉ l → l.length ≤ l.sum := fun l h =>
    l.length_le_sum_of_one_le fun a ha => Nat.one_le_iff_ne_zero.2 fun h' => h (h' ▸ ha)
  have h1 : {l : List ℕ | (0 : ℕ) ∉ l ∧ l.sum = 1} = ({[1]} : Finset (List ℕ)) := by
    ext l
    simp only [Set.mem_ofPred_eq, Finset.coe_singleton, Set.mem_singleton_iff]
    refine ⟨fun ⟨h, hs⟩ => ?_, fun h => by subst h; simp⟩
    have := hlen l h
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp_all
  have h2 : {l : List ℕ | (0 : ℕ) ∉ l ∧ l.sum = 2} = ({[2], [1, 1]} : Finset (List ℕ)) := by
    ext l
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨h, hs⟩ => ?_, fun h => by rcases h with rfl | rfl <;> simp⟩
    have := hlen l h
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp_all
    omega
  have h3 : {l : List ℕ | (0 : ℕ) ∉ l ∧ l.sum = 3} =
      ({[3], [1, 2], [2, 1], [1, 1, 1]} : Finset (List ℕ)) := by
    ext l
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨h, hs⟩ => ?_, fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
    have := hlen l h
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;> simp_all <;> omega
  have hC : (HahnSeries.C (1 / 2 : ℚ) : LaurentSeries ℚ) = 2⁻¹ := by
    rw [one_div, map_inv₀, map_ofNat]
  have hhalf : (2 : LaurentSeries ℚ)⁻¹ + 2⁻¹ = 1 := by
    rw [← hC, ← map_add]; norm_num
  unfold exponentialCoeff
  rw [h1, h2, h3, finsum_mem_coe_finset, finsum_mem_coe_finset, finsum_mem_coe_finset]
  refine ⟨by simp, ?_, ?_⟩
  · rw [Finset.sum_pair (by decide)]
    simp [pow_two]
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.length_cons,
      List.length_nil]
    norm_num [Nat.factorial]
    linear_combination (genusSeries (N · 1) * genusSeries (N · 2)) * hhalf

/-- The outward leg of a side in the plane of the graph: the edge turned clockwise by a quarter. -/
def leg (X : ToricTriangulation) (σ : Fin X.numTriangles) (i : Fin 3) : ℤ × ℤ :=
  ((X.vertex σ (i + 1) - X.vertex σ i).2, -(X.vertex σ (i + 1) - X.vertex σ i).1)

/-- The product `∧` of the legs, with its arguments in the order of the determinant reversed. -/
def legWedge (v w : ℤ × ℤ) : ℤ :=
  planeDet w v

/-- Around a vertex, counterclockwise, the legs add up to zero and each next one has product one
with the one before: `v₂ ∧ v₁ = v₃ ∧ v₂ = v₁ ∧ v₃ = 1`, which fixes the sign of `∧`. -/
theorem legWedge_leg (X : ToricTriangulation) (σ : Fin X.numTriangles) :
    leg X σ 0 + leg X σ 1 + leg X σ 2 = 0 ∧
      ∀ i, legWedge (leg X σ (i + 1)) (leg X σ i) = 1 := by
  refine ⟨?_, fun i => ?_⟩
  · ext <;> simp [leg, show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl]
  · have h := X.det_rotate σ i
    rw [leg, leg, legWedge, show i + 1 + 1 = i + 2 by rw [add_assoc]; rfl]
    simp only [planeDet, Prod.fst_sub, Prod.snd_sub] at h ⊢
    linear_combination h

/-- The integer of the gluing rule, `v'_k ∧ v_k` for the legs `v_k` and `v'_k` that precede the
glued one at the source and at the target. -/
def ruleInteger {X : ToricTriangulation} (e : X.InteriorSide) : ℤ :=
  legWedge (leg X e.target.1 (e.target.2 + 2)) (leg X e.source.1 (e.source.2 + 2))

/-- That integer is the opposite of the framing integer. -/
theorem ruleInteger_eq {X : ToricTriangulation} (e : X.InteriorSide) :
    ruleInteger e = -e.framing := by
  have h3 : ∀ i : Fin 3, i + 2 + 1 = i := by decide
  have hf : e.finish = X.vertex e.target.1 e.target.2 := e.2.2
  simp only [ruleInteger, leg, legWedge, InteriorSide.framing, InteriorSide.start, hf, apex, h3,
    planeDet, Prod.fst_sub, Prod.snd_sub]
  ring

/-- **The gluing rule in the Chern–Simons variable.** For every threefold the glued vertices are
the sum of `(-1)^((n+1)|R|) q^(-n κ_R/2)` times the vertices `C(q)` at the legs in counterclockwise
order, `R` on a side at its source and `Rᵗ` at its target, with `n = v'_k ∧ v_k`. -/
theorem gluingCoeff_eq_rule (X : ToricTriangulation) (S : X.SourceChoice) (β : ℤ × ℤ →₀ ℤ) :
    X.gluingCoeff S β = ∑ᶠ L ∈ {L | X.IsGluingLabelling L ∧ labellingClass S L = β},
      (∏ᶠ e ∈ S.sides, (-1) ^ ((ruleInteger e + 1) * (L e.source).card) *
        RatFunc.X ^ (-ruleInteger e * (L e.source).kappa)) *
      ∏ σ, vertex (L (σ, 0)) (L (σ, 1)) (L (σ, 2)) := by
  have := finite_interiorSide X
  have hfin := finite_labellings X S β
  have hS : S.sides.Finite := Set.toFinite _
  conv_lhs => rw [← FurtherTheory.invertVariable_gluingCoeff]
  rw [gluingCoeff, finsum_mem_eq_finite_toFinset_sum _ hfin, map_sum,
    finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [map_mul, map_prod, finprod_mem_eq_finite_toFinset_prod _ hS, map_prod,
    finprod_mem_eq_finite_toFinset_prod _ hS]
  congr 1
  · refine Finset.prod_congr rfl fun e _ => ?_
    rw [ruleInteger_eq, sideFactor, map_mul, map_zpow₀, map_zpow₀, map_neg, map_one,
      CrystalSanity.invertVariable_X, inv_zpow']
    congr 1
    · rw [show (e.framing + 1) * ((L e.source).card : ℤ) =
          (-e.framing + 1) * ((L e.source).card : ℤ) + 2 * (e.framing * (L e.source).card) by ring,
        zpow_add₀ (by norm_num), zpow_mul _ (2 : ℤ)]
      norm_num
    · congr 1
      ring
  · exact Finset.prod_congr rfl fun σ _ =>
      CrystalSanity.invertVariable_invertVariable _

/-- Local `ℙ²` in every degree, in `q` itself, is the formula of Aganagic, Klemm, Mariño and Vafa
for it, with `q^(∑κ)` and their vertex. -/
theorem gluingCoeff_localPlane_direct (d : ℕ) :
    localPlane.gluingCoeff planeSource (d • curveClass planeLine) =
      ∑ᶠ R ∈ {R : Fin 3 → YoungDiagram | ∑ i, (R i).card = d},
        (-1) ^ d * RatFunc.X ^ (2 * ∑ i, (R i).kappa) *
          (vertex ⊥ (R 1) (R 2).transpose * vertex ⊥ (R 0) (R 1).transpose *
            vertex ⊥ (R 2) (R 0).transpose) :=
  (FurtherTheory.invertVariable_gluingCoeff _ _ _).symm.trans (gluingCoeff_localPlane d)

/-- With the framing integer itself in the place of `v'_k ∧ v_k`, that is with the other sign of
the plane, the rule in `C(q)` gives another coefficient of the chain in the class `2 C₁ + C₂`. -/
theorem gluingCoeff_chain_ne_other_sign :
    surfaceChain.gluingCoeff chainSource (2 • curveClass chainFirst + curveClass chainSecond) ≠
      ∑ᶠ L ∈ {L | surfaceChain.IsGluingLabelling L ∧ labellingClass chainSource L =
          2 • curveClass chainFirst + curveClass chainSecond},
        (∏ᶠ e ∈ chainSource.sides, (-1) ^ ((e.framing + 1) * (L e.source).card) *
          RatFunc.X ^ (-e.framing * (L e.source).kappa)) *
        ∏ σ, vertex (L (σ, 0)) (L (σ, 1)) (L (σ, 2)) := by
  intro hval
  have hval' := congrArg invertVariable hval
  rw [FurtherTheory.invertVariable_gluingCoeff, gluingCoeff_chain, labelling_chain] at hval'
  have hne : ofRowLens [2] (by decide) ≠ ofRowLens [1, 1] (by decide) := fun e => by
    have := congrArg (fun d : YoungDiagram => d.cells) e
    revert this
    decide
  have hne' : chainLabelling (ofRowLens [2] (by decide)) ≠
      chainLabelling (ofRowLens [1, 1] (by decide)) := fun e => hne (congrFun e chainFirst.source)
  have hterm : ∀ μ : YoungDiagram,
      invertVariable ((∏ᶠ e ∈ chainSource.sides,
          (-1) ^ ((e.framing + 1) * (chainLabelling μ e.source).card) *
            RatFunc.X ^ (-e.framing * (chainLabelling μ e.source).kappa)) *
        ∏ σ, vertex (chainLabelling μ (σ, 0)) (chainLabelling μ (σ, 1))
          (chainLabelling μ (σ, 2))) =
        RatFunc.X ^ (-μ.kappa) * (crystalVertex ⊥ μ ⊥ *
          crystalVertex ⊥ (ofRowLens [1] (by decide)) μ.transpose *
          crystalVertex ⊥ ⊥ (ofRowLens [1] (by decide))) := fun μ => by
    rw [interiorSide_chain.1, finprod_mem_pair fun h =>
      absurd (congrArg (fun e : surfaceChain.InteriorSide => e.1.1) h) (by decide), map_mul,
      map_prod]
    congr 1
    · simp [show chainFirst.framing = -1 by decide,
        show chainSecond.framing = -1 by decide,
        show chainLabelling μ chainFirst.source = μ from rfl,
        show chainLabelling μ chainSecond.source = ofRowLens [1] (by decide) from rfl,
        KappaSanity.kappa_values.2.1, CrystalSanity.invertVariable_X, inv_zpow']
    · exact (Fin.prod_univ_three _).trans rfl
  have hcol : crystalVertex ⊥ (ofRowLens [1] (by decide)) (ofRowLens [1, 1] (by decide)) =
      RatFunc.X ^ 4 / ((1 - RatFunc.X ^ 2) * (1 - RatFunc.X ^ 4)) *
        (RatFunc.X / (1 - RatFunc.X ^ 2) + (RatFunc.X ^ 3)⁻¹ - RatFunc.X) := by
    have hX := RatFunc.X_ne_zero (K := ℚ)
    rw [crystalVertex, (Sanity.vertex_two_legs ⊥ _ _).1,
      SymmetricFunction.TwoBoxes.transpose_values.2, Sanity.hopfLinkW_row_two_box.1,
      Sanity.unknotW_two_boxes.1, SymmetricFunction.TwoBoxes.column_values.2.2.2]
    simp only [map_mul, map_div₀, map_sub, map_add, map_one, map_pow, map_inv₀,
      CrystalSanity.invertVariable_X, inv_pow, inv_inv, zpow_neg, zpow_ofNat]
    field_simp
  rw [card_one_two.2, Set.image_pair, finsum_mem_pair hne', map_add, hterm, hterm,
    Sanity.transpose_row_two, SymmetricFunction.TwoBoxes.transpose_values.2,
    SymmetricFunction.TwoBoxes.row_values.2.2, SymmetricFunction.TwoBoxes.column_values.2.2.2,
    hcol, CrystalSanity.crystalVertex_box_row, CrystalSanity.crystalVertex_two_boxes.1,
    CrystalSanity.crystalVertex_cyclic ⊥ (ofRowLens [1, 1] (by decide)) ⊥,
    CrystalSanity.crystalVertex_cyclic (ofRowLens [1, 1] (by decide)) ⊥ ⊥,
    CrystalSanity.crystalVertex_two_boxes.2.2, CrystalSanity.crystalVertex_box.2.2,
    neg_neg, zpow_neg, zpow_ofNat] at hval'
  have d2 : (1 : RatFunc ℚ) - RatFunc.X ^ 2 ≠ 0 := fun h =>
    SymmetricFunction.TwoBoxes.ratFunc_pow_sub_one_ne_zero 2 two_pos (by linear_combination -h)
  have d4 : (1 : RatFunc ℚ) - RatFunc.X ^ 4 ≠ 0 := fun h =>
    SymmetricFunction.TwoBoxes.ratFunc_pow_sub_one_ne_zero 4 (by norm_num)
      (by linear_combination -h)
  have hX := RatFunc.X_ne_zero (K := ℚ)
  field_simp at hval'
  simp only [← RatFunc.algebraMap_X, ← map_pow, ← map_mul, ← map_add, ← map_sub,
    ← map_one (algebraMap (Polynomial ℚ) (RatFunc ℚ))] at hval'
  have h := congrArg (Polynomial.eval 2) (RatFunc.algebraMap_injective ℚ hval')
  norm_num at h

end GromovWitten.VertexGluingSanity

end
