/-
Weighted balls of moves move glued systems.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Stage
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.GluedExchange
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.FreeFaces
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.GluedReplace
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.InteriorImage

/-!
# Moves of glued systems with weights

A glued system with a weighting has the map of its coloured system times the weights of its
vertices as value.  The copy of a ball lies off the boundary, so free faces do not hinder.  Where the first side of a pattern with weighted balls occurs, or its second,
the exponents can be balanced within their classes, so the exchanged system has the same value.

## Main definitions

* `FieldTheoryResults.Orbifold.IsGluedValue D Z n T f`: the value of a glued system.
* `FieldTheoryResults.Orbifold.HasBalancedBall D hθ σ P`: balls for given totals on the first side.

## Main results

* `FieldTheoryResults.Orbifold.hasBalancedBall_compl`: the opposite pattern.
* `FieldTheoryResults.Orbifold.hasMove_of_hasBalancedBall`: the moves.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set
open DefectTQFT DefectTQFT.TetraSystem
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

/-! ### Balls for given totals -/

section Balls

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  (D : SpecialOrbifoldDatum k θ) (hθ : TensorCat.IsRibbon θ)

/-- **A pattern has balanced balls**: exponents on the first side with total `2` at its inner
edges have the totals of balanced ones with drawings of one value. -/
def HasBalancedBall (σ : Bool) (P : Finset (Fin 5)) : Prop :=
  ∀ m₀ : Fin 5 → Fin 4 → Fin 4 → ℕ,
    (∀ x y, x < y → Pᶜ ⊆ {x, y} → sideShare m₀ P x y = 2) →
    ∃ m, (∀ x y, x < y → sideShare m P x y = sideShare m₀ P x y) ∧ IsBalanced P m ∧
      HasColouredBall hθ D.T σ P (fun l => datumCoupon D (cellPositive σ P l) (m l)) (1 : k) 1

variable {D hθ}

/-- Weighted balls are balanced balls. -/
theorem HasWeightedBall.hasBalancedBall {σ : Bool} {P : Finset (Fin 5)}
    (h : HasWeightedBall D hθ σ P) : HasBalancedBall D hθ σ P := fun m₀ _ => by
  obtain ⟨m, hm, hbal, hball⟩ := h m₀
  exact ⟨m, fun x y _ => Finset.sum_congr rfl fun l hl => by rw [hm l hl], hbal, hball⟩

/-- **The opposite pattern** of one with weighted balls has balanced balls. -/
theorem hasBalancedBall_compl {P : Finset (Fin 5)}
    (h : ∀ σ, HasWeightedBall D hθ σ P) (σ : Bool) : HasBalancedBall D hθ σ Pᶜ := by
  intro m₀ hm₀
  simp only [compl_compl] at hm₀
  obtain ⟨m₁, hm₁⟩ := exists_sideShare_eq P
    (fun x y => sideShare m₀ Pᶜ x y + innerWeight Pᶜ x y - innerWeight P x y)
    fun x y hxy hsub => by
      rw [hm₀ x y hxy hsub, innerWeight_eq_zero_of_subset hsub, innerWeight, if_pos hsub]
  obtain ⟨m, hm, hbal, hball⟩ := h (!σ) m₁
  refine ⟨m, fun x y hxy => ?_, hbal.compl, ?_⟩
  · have e₁ := hbal x y hxy
    rw [show sideShare m P x y = sideShare m₁ P x y from
      Finset.sum_congr rfl fun l hl => by rw [hm l hl], hm₁ x y hxy] at e₁
    by_cases hsub : P ⊆ {x, y}
    · rw [hm₀ x y hxy hsub, innerWeight_eq_zero_of_subset hsub, innerWeight, if_pos hsub] at e₁
      rw [hm₀ x y hxy hsub]
      omega
    · rw [show innerWeight P x y = 0 from if_neg hsub] at e₁
      omega
  · have hb := hball.compl
    rw [Bool.not_not] at hb
    have key : ∀ l, cellPositive σ Pᶜ l = cellPositive (!σ) P l := fun l => by
      unfold cellPositive
      by_cases hl : l ∈ P <;> cases σ <;>
        simp [hl, ← Nat.not_even_iff_odd]
    simp only [key]
    exact hb

end Balls

/-! ### Moves -/

section Copy

variable {W : Type} [TopologicalSpace W] {B : Set W} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] {l : ℕ} {M : ModelBall C Bool l}
  {miss : ∀ i, Fin (M.system i).card ↪ Fin 5} (hM : M.FiveCoordinates miss)
  {P : Finset (Fin 5)} (h₀ : range (miss false) = (P : Set (Fin 5)))

include hM h₀ in
/-- The five facets have coordinates in the ball of a move. -/
theorem exists_ballCoordinates (h₁ : range (miss true) = (P : Set (Fin 5))ᶜ) :
    ∃ c : Fin 5 → stdSimplex ℝ (Fin 4) → M.space,
      (∀ i t y, c (miss i t) y = (M.system i).cell t y) ∧
        ∀ p q y y', ModelBall.point p y = ModelBall.point q y' → c p y = c q y' := by
  have hall : ∀ p, ∃ (i : Bool) (t : Fin (M.system i).card), miss i t = p := fun p => by
    by_cases hp : p ∈ P
    · exact ⟨false, h₀.symm.subset hp⟩
    · exact ⟨true, h₁.symm.subset hp⟩
  have hd : ∀ {i i' : Bool}, i ≠ i' → Disjoint (range (miss i)) (range (miss i')) :=
    fun {i i'} hi => by
      cases i <;> cases i' <;> simp only [ne_eq, not_true_eq_false] at hi <;> rw [h₀, h₁]
      · exact disjoint_compl_right
      · exact disjoint_compl_left
  choose sd tet htet using hall
  let c : Fin 5 → stdSimplex ℝ (Fin 4) → M.space := fun p y => (M.system (sd p)).cell (tet p) y
  have hc : ∀ i t y, c (miss i t) y = (M.system i).cell t y := by
    intro i t y
    have hi : sd (miss i t) = i := by
      by_contra hne
      exact disjoint_left.1 (hd hne) ⟨_, htet (miss i t)⟩ ⟨t, rfl⟩
    have key : ∀ (j : Bool) (s : Fin (M.system j).card), j = i → miss j s = miss i t →
        (M.system j).cell s y = (M.system i).cell t y := by
      rintro j s rfl e
      rw [(miss j).injective e]
    exact key _ _ hi (htet _)
  refine ⟨c, hc, fun p q y y' e => ?_⟩
  obtain ⟨i, t, rfl⟩ : ∃ i t, miss i t = p := ⟨_, _, htet p⟩
  obtain ⟨i', t', rfl⟩ : ∃ i t, miss i t = q := ⟨_, _, htet q⟩
  rw [hc, hc]
  rcases eq_or_ne i i' with rfl | hi
  · exact (hM.cell_eq_iff i t t' y y').2 e
  · exact hM.cell_eq_cell_of_point_eq (hd hi) e

include hM h₀ in
/-- **A copy of the first system of a ball** is a side of five facets. -/
theorem isPlainSide_of_copy {c : Fin 5 → stdSimplex ℝ (Fin 4) → M.space}
    (hc : ∀ i t y, c (miss i t) y = (M.system i).cell t y)
    (hc' : ∀ p q y y', ModelBall.point p y = ModelBall.point q y' → c p y = c q y')
    {T : TetraSystem W B} {old : Fin 5 → Fin T.card} {E : C(M.space, W)}
    (hE : ∀ t y, T.cell (old (miss false t)) y = E ((M.system false).cell t y))
    (hint : ∀ x y : M.space, (x : ℝ × ℝ × ℝ) ∈ interior M.space → E x = E y → x = y)
    (hoff : ∀ x : M.space, (x : ℝ × ℝ × ℝ) ∈ interior M.space →
      ∀ t, t ∉ old '' ↑P → ∀ y, T.cell t y ≠ E x) :
    IsPlainSide c E {x : M.space | (x : ℝ × ℝ × ℝ) ∈ interior M.space} T P old := by
  refine ⟨fun p hp y => ?_, fun _ _ _ _ _ _ => rfl, hc', fun p hp q hq y y' e => ?_,
    fun p hp a b ha hb hab => ?_, hint, hoff⟩
  · obtain ⟨t, rfl⟩ := h₀.symm.subset hp
    rw [hc, hE]
  · obtain ⟨t, rfl⟩ := h₀.symm.subset hp
    obtain ⟨t', rfl⟩ := h₀.symm.subset hq
    rw [hc, hc] at e
    exact (hM.cell_eq_iff false t t' y y').1 e
  · obtain ⟨t, rfl⟩ := h₀.symm.subset hp
    rw [hc]
    exact hM.middle_mem_interior_iff h₀ t ha hb hab

end Copy

section Move

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D₀ : k}
  (D : SpecialOrbifoldDatum k θ) (Z : RTTheory k θ D₀)
  {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface}

/-- **`g` is the value of a glued oriented system**: the map of its coloured system for a
weighting, times the weights of its vertices. -/
def IsGluedValue (n : ℤ) (T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier))
    (g : Z.obj S ⟶ Z.obj S') : Prop :=
  T.IsOriented V.orientation ∧ T.IsGlued ∧ ∃ w, IsCentreWeighting T w ∧
    HasSmoothEnds (datumData D T w) ∧
      ∃ f, (datumData D T w).IsGraphMap Z.map n f ∧ g = systemFactor D T • f

variable {D}

/-- **A pattern with balanced balls moves glued systems** and keeps their free faces. -/
theorem hasMove_of_hasBalancedBall (hθ : TensorCat.IsModular k θ)
    (hD : D₀ ^ 2 = TensorCat.premodularDim k θ) {P : Finset (Fin 5)} (hP : 2 ≤ P.card)
    (hPc : 2 ≤ Pᶜ.card) (hball : ∀ σ, HasBalancedBall D hθ.1.2 σ P) (n : ℤ)
    (g₀ : Z.obj S ⟶ Z.obj S') (Fr : Set (stdSimplex ℝ (Fin 3) → V.carrier)) :
    HasMove (fun T => IsGluedValue (V := V) D Z n T g₀ ∧ freeFaces T = Fr) P := by
  classical
  rintro T old hpat ⟨⟨hor, hglue, w, hw, hd, f, hf, hg₀⟩, hFr⟩
  have hPn : P.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨r, hr⟩ : Pᶜ.Nonempty := Finset.card_pos.1 (by omega)
  rw [Finset.mem_compl] at hr
  obtain ⟨σ, hσ⟩ := hpat.exists_sign hPn
  have hinner : ∀ x y, x < y → Pᶜ ⊆ {x, y} → sideShare (fun p => w (old p)) P x y = 2 := by
    obtain ⟨m₀, hm₀⟩ := exists_sideShare_eq P (fun x y => innerWeight Pᶜ x y)
      fun x y _ hsub => innerWeight_eq_zero_of_subset hsub
    obtain ⟨m, -, -, l, M, miss, hM, h₀, h₁, -⟩ := hball σ m₀ fun x y hxy hsub => by
      rw [hm₀ x y hxy, innerWeight, if_pos hsub]
    obtain ⟨c, hc, hc'⟩ := exists_ballCoordinates hM h₀ h₁
    obtain ⟨E, hE, hint, hoff⟩ := ModelBall.exists_copy hM h₀ hpat hglue
    exact fun x y hxy hsub => (isPlainSide_of_copy hM h₀ hc hc' hE hint hoff).sideShare_eq
      hpat.injOn (fun z hz => notMem_boundary_of_injOn_interior (by simp) E
        (fun a b ha _ => hint a b ha) hz) hw hxy hsub
  obtain ⟨m, hmside, hbal, l, M, miss, hM, h₀, h₁, hpos, hdata, hrel⟩ :=
    hball σ (fun p => w (old p)) hinner
  have hmem : ∀ t, miss false t ∈ P := fun t => h₀.subset (mem_range_self t)
  have hmem' : ∀ t, miss true t ∉ P := fun t => h₁.subset (mem_range_self t)
  have hcoup₀ : ∀ t, cellPositive σ P (miss false t) = (M.system false).positive t := fun t => by
    rw [hpos false t, cellPositive, if_pos (hmem t)]
    rfl
  have hcoup₁ : ∀ t, cellPositive σ P (miss true t) = (M.system true).positive t := fun t => by
    rw [hpos true t, cellPositive, if_neg (hmem' t)]
    rfl
  have hpos₀ : ∀ t, T.positive (old (miss false t)) = (M.system false).positive t := fun t => by
    rw [hσ _ (hmem t), hpos false t]
    rfl
  obtain ⟨E, hE, hint, hoff⟩ := ModelBall.exists_copy hM h₀ hpat hglue
  have := hM.contractibleSpace false (a := r) (by rw [h₀]; exact hr)
  have hboundary : ∀ x : M.space, (x : ℝ × ℝ × ℝ) ∈ interior M.space →
      E x ∉ (𝓡∂ (2 + 1)).boundary V.carrier := fun _ hx =>
    notMem_boundary_of_injOn_interior (by simp) E (fun a b ha _ => hint a b ha) hx
  let inner₀ : Fin (M.system false).card ↪ Fin T.card :=
    ⟨fun t => old (miss false t), fun t t' e => (miss false).injective
      (hpat.injOn (hmem t) (hmem t') e)⟩
  have hrange : range inner₀ = old '' ↑P := by
    rw [← h₀, ← range_comp]
    rfl
  let num := (Fintype.equivFin {t : Fin T.card // t ∉ old '' ↑P}).symm
  let outside₀ : Fin (Fintype.card {t : Fin T.card // t ∉ old '' ↑P}) ↪ Fin T.card :=
    num.toEmbedding.trans (Embedding.subtype _)
  have hout₀ : range outside₀ = (old '' ↑P)ᶜ := by
    ext t
    refine ⟨?_, fun ht => ⟨num.symm ⟨t, ht⟩, by simp [outside₀]⟩⟩
    rintro ⟨o, rfl⟩
    exact (num o).2
  obtain ⟨T', inner, outside', hr', hci, hpi, hco, hpo, hor', hm'⟩ :=
    exists_replace_constData Z hθ hD M hdata hrel hor E inner₀ outside₀
      (by rw [hrange]; exact hout₀) hE hpos₀ hint
      (fun x hx o y => hoff x hx _ (num o).2 y) hboundary
  obtain ⟨coord, new, outside, hrep, hnew, houtside, hcoord⟩ :=
    ModelBall.exists_isReplacement_of_cells hM h₀ h₁ hE hout₀ hr' hci hco hPn
  have hglue' : T'.IsGlued := hrep.isGlued hpat hglue
  have hcells' : ∀ t, t ∉ new '' ↑Pᶜ → ∃ o, outside' o = t := fun t ht => by
    obtain ⟨t₀, ht₀, rfl⟩ := hrep.bijOn_outside.surjOn ht
    obtain ⟨o, rfl⟩ := hout₀.symm.subset ht₀
    exact ⟨o, (houtside o).symm⟩
  set inner' : Set M.space := {x | (x : ℝ × ℝ × ℝ) ∈ interior M.space}
  have hside : IsPlainSide coord E inner' T P old :=
    isPlainSide_of_copy hM h₀ hcoord hrep.coord_eq hE hint hoff
  have hside' : IsPlainSide coord E inner' T' Pᶜ new := by
    refine ⟨fun q hq => hrep.cell_new q (Finset.mem_compl.1 hq), fun _ _ _ _ _ _ => rfl,
      hrep.coord_eq,
      fun p hp q hq => hrep.point_eq p (Finset.mem_compl.1 hp) q (Finset.mem_compl.1 hq),
      fun p hp a b ha hb hab => ?_, hint, fun x hx t ht y => ?_⟩
    · obtain ⟨t, rfl⟩ := h₁.symm.subset (show p ∈ (P : Set (Fin 5))ᶜ by simpa using hp)
      rw [hcoord]
      exact hM.middle_mem_interior_iff (by rw [Finset.coe_compl]; exact h₁) t ha hb hab
    obtain ⟨o, rfl⟩ := hcells' t ht
    rw [hco]
    exact hoff x hx _ (num o).2 y
  -- balanced exponents in the old system and in the new one
  let w₀ : Fin T.card → Fin 4 → Fin 4 → ℕ := fun t =>
    if ht : t ∈ old '' ↑P then m ht.choose else w t
  have hw₀o : ∀ p ∈ P, w₀ (old p) = m p := fun p hp => by
    have ht : old p ∈ old '' ↑P := ⟨p, hp, rfl⟩
    simp only [w₀, dif_pos ht]
    rw [hpat.injOn ht.choose_spec.1 hp ht.choose_spec.2]
  have hw₀x : ∀ t, t ∉ old '' ↑P → w₀ t = w t := fun t ht => dif_neg ht
  have hsame : ∀ x, centreShare T w x = centreShare T w₀ x := fun x => by
    rw [hside.centreShare_eq hpat.injOn, hside.centreShare_eq hpat.injOn]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun t ht => ?_)
      (sidePointShare_congr (fun a b hab => ?_) x)
    · rw [hw₀x t (Finset.mem_filter.1 ht).2]
    · rw [← hmside a b hab]
      exact Finset.sum_congr rfl fun p hp => congrArg (fun e => cellShare e p a b) (hw₀o p hp).symm
  have hwt₀ : IsCentreWeighting T w₀ := fun x hx => (hsame x).symm.trans (hw x hx)
  let w' : Fin T'.card → Fin 4 → Fin 4 → ℕ := fun t =>
    if ht : t ∈ new '' ↑Pᶜ then m ht.choose else w (hrep.bijOn_outside.surjOn ht).choose
  have hw'n : ∀ q ∉ P, w' (new q) = m q := fun q hq => by
    have ht : new q ∈ new '' ↑Pᶜ := ⟨q, by simpa using hq, rfl⟩
    simp only [w', dif_pos ht]
    rw [hrep.injOn_new ht.choose_spec.1 (by simpa using hq) ht.choose_spec.2]
  have hw'o : ∀ t, t ∉ old '' ↑P → w' (outside t) = w₀ t := fun t ht => by
    have ht' := hrep.bijOn_outside.mapsTo ht
    simp only [w', dif_neg (show outside t ∉ new '' ↑Pᶜ from ht')]
    have hs := (hrep.bijOn_outside.surjOn ht').choose_spec
    rw [hrep.bijOn_outside.injOn hs.1 ht hs.2, hw₀x t ht]
  have hwt' : IsCentreWeighting T' w' := isCentreWeighting_exchange hrep hside hside' hpat.injOn
    hboundary hbal hwt₀ hw₀o hw'n hw'o
  -- the maps
  have hf₀ := isGraphMap_datumData_of_centreShare_eq D hθ hD Z hglue hsame hf
  obtain ⟨hd', hmaps⟩ := hm' (fun t => datumCoupon D (T.positive t) (w₀ t))
    (fun t => datumCoupon D (T'.positive t) (w' t))
    (fun t => by
      show datumCoupon D (T.positive (old (miss false t))) (w₀ (old (miss false t))) = _
      rw [hw₀o _ (hmem t), hpos₀, ← hcoup₀])
    (fun t => by
      rw [hpi, ← hcoup₁, ← hnew, hw'n _ (hmem' t)])
    (fun o => by rw [hpo, ← houtside, hw'o _ (hout₀.subset ⟨o, rfl⟩)])
  obtain ⟨f₁, f', hf₁, hf', hff⟩ := hmaps hd.constData_congr n
  refine ⟨T', new, outside, hrep.exchange, ⟨hor', hglue', w', hwt', hd'.2 hd.constData_congr, f',
    hf', ?_⟩, (freeFaces_replacement hrep hpat).trans hFr⟩
  rw [one_smul, one_smul] at hff
  rw [hff, hf₁.eq Z.isGraphTQFT.1 hf₀, hg₀, systemFactor, systemFactor,
    vertexPoints_exchange hrep hP hPc]

end Move

end FieldTheoryResults.Orbifold

end
