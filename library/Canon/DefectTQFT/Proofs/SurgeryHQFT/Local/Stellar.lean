/-
A pillow and a ball of a move make the stellar subdivision of a tetrahedron.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.FiveCoordinates
import Canon.Lemmas.AlgebraicTopology.KanRealization.LiftSimplex

/-!
# The stellar subdivision from a pillow

A pillow puts two tetrahedra on the face opposite the second vertex of a tetrahedron; their fourth
vertex is new.  The tetrahedron and the lower one of the two are then the first side of a ball of
a move on five vertices, the new one last, and the other side of the ball with the upper tetrahedron
is, up to a map of the tetrahedron fixed on its boundary, its subdivision at the centre.

## Main definitions

* `DefectTQFT.ModelBall.toCentre`: the coordinates that send the fifth vertex to the centre.
* `DefectTQFT.ModelBall.pillowMissing`: the places missed by the cells of a pillow.
* `DefectTQFT.ModelBall.PillowCoordinates`: model balls of pillows.

## Main results

* `DefectTQFT.ModelBall.PillowCoordinates.exists_stellar`: the subdivision.
-/

open Set Function CategoryTheory MonoidalCategory Topology

noncomputable section

universe v u

namespace DefectTQFT.ModelBall

/-- The map of the simplex on five vertices to that on the first four that sends the last vertex
to the centre. -/
def toCentre : C(stdSimplex ℝ (Fin 5), stdSimplex ℝ (Fin 4)) :=
  ⟨fun x => ⟨fun i => x i.castSucc + x (Fin.last 4) / 4,
    fun i => add_nonneg (x.2.1 _) (div_nonneg (x.2.1 _) (by norm_num)), by
      have h : ∑ i : Fin 4, x i.castSucc + x (Fin.last 4) = 1 :=
        (Fin.sum_univ_castSucc _).symm.trans x.2.2
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]
      linarith⟩, Continuous.subtype_mk (continuous_pi fun i =>
        ((continuous_apply i.castSucc).comp continuous_subtype_val).add
          (((continuous_apply (Fin.last 4)).comp continuous_subtype_val).div_const 4)) _⟩

theorem toCentre_apply (x : stdSimplex ℝ (Fin 5)) (i : Fin 4) :
    toCentre x i = x i.castSucc + x (Fin.last 4) / 4 := rfl

/-- The places missed by the cells of a pillow. -/
def pillowMissing : Fin 3 → Fin 5 :=
  ![4, 1, 1]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {n l : ℕ}

/-- **The model ball of a pillow**: the first system is one tetrahedron; the second is that with a
lower and an upper tetrahedron on the face opposite its second vertex, whose coordinates at the
five vertices identify them; the upper one meets the others only where one of the coordinates of
the face is zero. -/
structure PillowCoordinates (M : ModelBall C Bool n) (plain : Fin (M.system false).card)
    (split : Fin 3 ≃ Fin (M.system true).card) : Prop where
  eq_plain : ∀ t, t = plain
  plain_injective : Function.Injective ((M.system false).cell plain)
  mem_frontier_plain : ∀ y, ((M.system false).cell plain y : ℝ × ℝ × ℝ) ∈ frontier M.space ↔
    ∃ j, y j = 0
  cell_eq_iff : ∀ t t' y y',
    (M.system true).cell (split t) y = (M.system true).cell (split t') y' ↔
      point (pillowMissing t) y = point (pillowMissing t') y' ∧
        (t = t' ∨ (t ≠ 2 ∧ t' ≠ 2) ∨
          ∃ j ∈ ({0, 2, 3} : Finset (Fin 5)), point (pillowMissing t) y j = 0)
  mem_frontier_split : ∀ t y,
    ((M.system true).cell (split t) y : ℝ × ℝ × ℝ) ∈ frontier M.space ↔
      point (pillowMissing t) y 4 = 0 ∧
        (t = 2 ∨ ∃ j ∈ ({0, 2, 3} : Finset (Fin 5)), point (pillowMissing t) y j = 0)
  point_eq_of_frontier : ∀ t y y',
    (M.system true).cell (split t) y = (M.system false).cell plain y' →
      ((M.system true).cell (split t) y : ℝ × ℝ × ℝ) ∈ frontier M.space →
        point (pillowMissing t) y = point 4 y'

theorem point_apply_self (i : Fin 5) (y : stdSimplex ℝ (Fin 4)) : point i y i = 0 :=
  stdSimplex.map_succAbove_apply_self i y

theorem point_apply (i : Fin 5) (y : stdSimplex ℝ (Fin 4)) (j : Fin 4) :
    point i y (i.succAbove j) = y j :=
  stdSimplex.map_succAbove_apply i y j

theorem point_injective (i : Fin 5) : Function.Injective (point i) := fun y y' h =>
  Subtype.ext <| funext fun j =>
    (point_apply i y j).symm.trans ((congrArg (fun z : stdSimplex ℝ (Fin 5) => z (i.succAbove j))
      h).trans (point_apply i y' j))

/-- The last vertex goes to the centre and the others stay. -/
theorem toCentre_point_last (y : stdSimplex ℝ (Fin 4)) : toCentre (point 4 y) = y :=
  Subtype.ext <| funext fun j => by
    refine (toCentre_apply (point 4 y) j).trans ?_
    rw [show (Fin.last 4 : Fin 5) = 4 from rfl, point_apply_self, zero_div, add_zero,
      ← Fin.succAbove_last_apply, show (Fin.last 4 : Fin 5) = 4 from rfl, point_apply]
    rfl

/-- The subdivided simplex lies over the simplex once. -/
theorem toCentre_injective_of_eq_zero {x x' : stdSimplex ℝ (Fin 5)}
    (hx : ∃ j : Fin 4, x j.castSucc = 0) (hx' : ∃ j : Fin 4, x' j.castSucc = 0)
    (h : toCentre x = toCentre x') : x = x' := by
  have he : ∀ i : Fin 4, x i.castSucc + x (Fin.last 4) / 4 =
      x' i.castSucc + x' (Fin.last 4) / 4 := fun i =>
    (toCentre_apply x i).symm.trans
      ((congrArg (fun z : stdSimplex ℝ (Fin 4) => z i) h).trans (toCentre_apply x' i))
  obtain ⟨j, hj⟩ := hx
  obtain ⟨j', hj'⟩ := hx'
  have h1 := he j
  have h2 := he j'
  have : 0 ≤ x' j.castSucc := x'.2.1 _
  have : 0 ≤ x j'.castSucc := x.2.1 _
  rw [hj] at h1
  rw [hj'] at h2
  have hl : x (Fin.last 4) = x' (Fin.last 4) := by linarith
  refine Subtype.ext (funext fun i => ?_)
  induction i using Fin.lastCases with
  | last => exact hl
  | cast i =>
    show x i.castSucc = x' i.castSucc
    linarith [he i]

/-- Every point of the simplex lies under the subdivided simplex. -/
theorem exists_point_toCentre (y : stdSimplex ℝ (Fin 4)) :
    ∃ (j : Fin 4) (z : stdSimplex ℝ (Fin 4)), toCentre (point j.castSucc z) = y := by
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ (fun i => y i) Finset.univ_nonempty
  let f : Fin 5 → ℝ := Fin.lastCases (4 * y j) fun i => y i - y j
  have hfl : f (Fin.last 4) = 4 * y j := Fin.lastCases_last ..
  have hfc : ∀ i : Fin 4, f i.castSucc = y i - y j := fun i => Fin.lastCases_castSucc ..
  have h0 : 0 ≤ y j := y.2.1 j
  let x : stdSimplex ℝ (Fin 5) := ⟨f, fun i => by
    induction i using Fin.lastCases with
    | last => linarith [hfl]
    | cast i => linarith [hfc i, hj i (Finset.mem_univ _)], by
    have h : ∑ i : Fin 4, y i = 1 := y.2.2
    rw [Fin.sum_univ_castSucc, hfl]
    simp only [hfc, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    linarith⟩
  have hx : toCentre x = y := Subtype.ext <| funext fun i => by
    refine (toCentre_apply x i).trans ?_
    show f i.castSucc + f (Fin.last 4) / 4 = y i
    rw [hfc, hfl]
    ring
  obtain ⟨z, hz⟩ := stdSimplex.exists_map_succAbove_eq j.castSucc x
    ((hfc j).trans (sub_self _))
  exact ⟨j, z, by rw [point, hz, hx]⟩

namespace PillowCoordinates

variable {M : ModelBall C Bool n} {plain : Fin (M.system false).card}
  {split : Fin 3 ≃ Fin (M.system true).card} (h : M.PillowCoordinates plain split)
include h

/-- The inverse of the cell of the tetrahedron. -/
theorem exists_inverse : ∃ ψ : C(M.space, stdSimplex ℝ (Fin 4)),
    (∀ y, ψ ((M.system false).cell plain y) = y) ∧
      ∀ x, (M.system false).cell plain (ψ x) = x := by
  have hK : CompactSpace (stdSimplex ℝ (Fin 4)) := isCompact_iff_compactSpace.1
    (isCompact_stdSimplex ℝ (Fin 4))
  let f := (M.system false).cell plain
  have hsurj : Function.Surjective f := fun x => by
    obtain ⟨t, y, hy⟩ := (M.system false).cell_surjective x
    rw [h.eq_plain t] at hy
    exact ⟨y, hy⟩
  let e := f.continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f ⟨h.plain_injective, hsurj⟩)
  exact ⟨(e.symm : C(M.space, stdSimplex ℝ (Fin 4))), fun y => e.symm_apply_apply y,
    fun x => e.apply_symm_apply x⟩

/-- A point of the frontier of the pillow has a coordinate zero in the tetrahedron. -/
theorem mem_frontier_iff_inverse {ψ : C(M.space, stdSimplex ℝ (Fin 4))}
    (hψ : ∀ x, (M.system false).cell plain (ψ x) = x) (x : M.space) :
    (x : ℝ × ℝ × ℝ) ∈ frontier M.space ↔ ∃ j, ψ x j = 0 := by
  rw [← h.mem_frontier_plain, hψ]

variable {B : ModelBall C Bool l} {miss : ∀ i, Fin (B.system i).card ↪ Fin 5}
  (hB : B.FiveCoordinates miss) (h₀ : range (miss false) = {1, 4})
  (h₁ : range (miss true) = {0, 2, 3})

/-- The cell of the pillow over a tetrahedron of the first side of the ball. -/
def lowerCell (i : Fin 5) : Fin 3 :=
  if i = 4 then 0 else 1

omit h in
/-- The cell over a tetrahedron misses the same place and is not the upper one. -/
theorem pillowMissing_lowerCell {i : Fin 5} (hi : i ∈ ({1, 4} : Set (Fin 5))) :
    pillowMissing (lowerCell i) = i ∧ lowerCell i ≠ 2 := by
  rcases hi with rfl | rfl <;> simp [lowerCell, pillowMissing]

omit h in
/-- The lower cells are those over the first side of the ball. -/
theorem exists_lowerCell {j : Fin 3} (hj : j ≠ 2) :
    ∃ i ∈ ({1, 4} : Set (Fin 5)), lowerCell i = j := by
  fin_cases j <;> simp [lowerCell] at hj ⊢

omit h in
include hB h₀ in
/-- The frontier of the ball, read on its first side. -/
theorem mem_frontier_first (t : Fin (B.system false).card) (y : stdSimplex ℝ (Fin 4)) :
    ((B.system false).cell t y : ℝ × ℝ × ℝ) ∈ frontier B.space ↔
      ∃ j ∈ ({0, 2, 3} : Finset (Fin 5)), point (miss false t) y j = 0 := by
  rw [hB.mem_frontier_iff, h₀]
  refine exists_congr fun j => and_congr_left fun hj => ?_
  constructor <;> intro hne <;> fin_cases j <;> simp at hne ⊢

include hB h₀ in
/-- **The copy of the first side of the ball** in the pillow. -/
theorem exists_lower : ∃ κ : C(B.space, M.space), Function.Injective κ ∧
    (∀ t y, κ ((B.system false).cell t y) =
      (M.system true).cell (split (lowerCell (miss false t))) y) ∧
    ∀ x : B.space, (x : ℝ × ℝ × ℝ) ∈ interior B.space →
      (κ x : ℝ × ℝ × ℝ) ∈ interior M.space ∧
        ∀ y, κ x ≠ (M.system true).cell (split 2) y := by
  have hidx := fun t => pillowMissing_lowerCell (h₀.subset (mem_range_self t))
  obtain ⟨κ, hκi, hκ⟩ := hB.exists_embedding false
    (fun t => (M.system true).cell (split (lowerCell (miss false t)))) fun t t' y y' => by
      rw [h.cell_eq_iff, (hidx t).1, (hidx t').1]
      exact ⟨fun e => e.1, fun e => ⟨e, Or.inr (Or.inl ⟨(hidx t).2, (hidx t').2⟩)⟩⟩
  refine ⟨κ, hκi, hκ, fun x hx => ?_⟩
  obtain ⟨t, y, rfl⟩ := (B.system false).cell_surjective x
  have hno : ¬∃ j ∈ ({0, 2, 3} : Finset (Fin 5)), point (miss false t) y j = 0 :=
    fun hj => ((mem_frontier_first hB h₀ t y).2 hj).2 hx
  rw [hκ]
  refine ⟨?_, fun y' e => ?_⟩
  · rw [← self_sdiff_frontier]
    refine ⟨Subtype.prop _, fun hf => hno ?_⟩
    have := ((h.mem_frontier_split _ _).1 hf).2
    rw [(hidx t).1] at this
    exact this.resolve_left (hidx t).2
  · have := ((h.cell_eq_iff _ _ _ _).1 e).2
    rw [(hidx t).1] at this
    exact hno ((this.resolve_left (hidx t).2).resolve_left fun h => h.2 rfl)

variable {κ : C(B.space, M.space)}

include hB h₀ h₁ in
/-- The upper cell meets the copy of the second side where the five coordinates agree. -/
theorem upper_eq_iff (hκ : ∀ t y, κ ((B.system false).cell t y) =
      (M.system true).cell (split (lowerCell (miss false t))) y)
    (t : Fin (B.system true).card) (y y' : stdSimplex ℝ (Fin 4)) :
    (M.system true).cell (split 2) y' = κ ((B.system true).cell t y) ↔
      point 1 y' = point (miss true t) y := by
  obtain ⟨t₀, y₀, e₀⟩ := (B.system false).cell_surjective ((B.system true).cell t y)
  have hidx := pillowMissing_lowerCell (h₀.subset (mem_range_self t₀))
  constructor
  · intro e
    rw [← e₀, hκ, h.cell_eq_iff] at e
    have hj : ∃ j ∈ ({0, 2, 3} : Finset (Fin 5)), point (miss false t₀) y₀ j = 0 := by
      rw [← hidx.1, ← e.1]
      exact (e.2.resolve_left fun h => hidx.2 h.symm).resolve_left fun h => h.1 rfl
    have hp := hB.point_eq_of_frontier false true t₀ t y₀ y e₀
      ((mem_frontier_first hB h₀ t₀ y₀).2 hj)
    rw [← hp, ← hidx.1]
    exact e.1
  · intro e
    have hf : ((B.system true).cell t y : ℝ × ℝ × ℝ) ∈ frontier B.space := by
      rw [hB.mem_frontier_iff, h₁]
      exact ⟨1, by simp, by rw [← e]; exact point_apply_self 1 y'⟩
    have hp := hB.point_eq_of_frontier false true t₀ t y₀ y e₀ (e₀ ▸ hf)
    rw [← e₀, hκ, h.cell_eq_iff, hidx.1]
    refine ⟨e.trans hp.symm, Or.inr (Or.inr ?_)⟩
    rw [show pillowMissing 2 = 1 from rfl, e, ← hp]
    exact (mem_frontier_first hB h₀ t₀ y₀).1 (e₀ ▸ hf)

include hB h₀ h₁ in
/-- The upper cell with the copy of the second side: four cells at the new vertex. -/
theorem exists_fan (hκi : Function.Injective κ) (hκ : ∀ t y, κ ((B.system false).cell t y) =
      (M.system true).cell (split (lowerCell (miss false t))) y) :
    ∃ ξ : Fin 4 → C(stdSimplex ℝ (Fin 4), M.space),
      (∀ y, ξ 1 y = (M.system true).cell (split 2) y) ∧
      (∀ t i, miss true t = i.castSucc → ∀ y, ξ i y = κ ((B.system true).cell t y)) ∧
      (∀ i i' y y', ξ i y = ξ i' y' ↔ point i.castSucc y = point i'.castSucc y') ∧
      ∀ x, ∃ i y, ξ i y = x := by
  classical
  have htrue : ∀ t, miss true t = 0 ∨ miss true t = 2 ∨ miss true t = 3 := fun t => by
    simpa using h₁.subset ⟨t, rfl⟩
  have hex : ∀ i : Fin 4, i ≠ 1 → ∃ t, miss true t = i.castSucc := fun i hi => by
    have : i.castSucc ∈ range (miss true) := by
      rw [h₁]
      fin_cases i <;> simp at hi ⊢
    exact this
  let ξ : Fin 4 → C(stdSimplex ℝ (Fin 4), M.space) := fun i =>
    if hi : i = 1 then (M.system true).cell (split 2)
    else κ.comp ((B.system true).cell (hex i hi).choose)
  have hξ1 : ∀ y, ξ 1 y = (M.system true).cell (split 2) y := fun y => by simp [ξ]
  have hξt : ∀ t i, miss true t = i.castSucc → ∀ y, ξ i y = κ ((B.system true).cell t y) :=
    fun t i e y => by
      have hi : i ≠ 1 := by
        rintro rfl
        rcases htrue t with e' | e' | e' <;> rw [e'] at e <;> exact absurd e (by decide)
      simp only [ξ, dif_neg hi, ContinuousMap.comp_apply]
      rw [show (hex i hi).choose = t from
        (miss true).injective ((hex i hi).choose_spec.trans e.symm)]
  refine ⟨ξ, hξ1, hξt, fun i i' y y' => ?_, fun x => ?_⟩
  · by_cases hi : i = 1 <;> by_cases hi' : i' = 1
    · subst hi hi'
      rw [hξ1, hξ1, h.cell_eq_iff]
      exact ⟨fun e => e.1, fun e => ⟨e, Or.inl rfl⟩⟩
    · subst hi
      obtain ⟨t, ht⟩ := hex i' hi'
      rw [hξt t i' ht, ← ht, hξ1]
      exact h.upper_eq_iff hB h₀ h₁ hκ t y' y
    · subst hi'
      obtain ⟨t, ht⟩ := hex i hi
      rw [hξt t i ht, ← ht, hξ1, eq_comm, h.upper_eq_iff hB h₀ h₁ hκ t y y', eq_comm]
      exact Iff.rfl
    · obtain ⟨t, ht⟩ := hex i hi
      obtain ⟨t', ht'⟩ := hex i' hi'
      rw [hξt t i ht, hξt t' i' ht', hκi.eq_iff, hB.cell_eq_iff, ht, ht']
  · obtain ⟨t, y, rfl⟩ := (M.system true).cell_surjective x
    obtain ⟨j, rfl⟩ := split.surjective t
    by_cases hj : j = 2
    · subst hj
      exact ⟨1, y, hξ1 y⟩
    obtain ⟨a, ha, rfl⟩ := exists_lowerCell hj
    obtain ⟨t₀, rfl⟩ := h₀.symm.subset ha
    obtain ⟨t', y', e⟩ := (B.system true).cell_surjective ((B.system false).cell t₀ y)
    obtain ⟨i, hi⟩ : ∃ i : Fin 4, miss true t' = i.castSucc := by
      rcases htrue t' with e | e | e <;> [exact ⟨0, e⟩; exact ⟨2, e⟩; exact ⟨3, e⟩]
    exact ⟨i, y', by rw [hξt t' i hi, e, hκ]⟩

omit h in
/-- Four maps of the simplex that agree as the four pieces around a fifth vertex do give the map of
the space they cover to the subdivided simplex. -/
theorem exists_centred {ξ : Fin 4 → C(stdSimplex ℝ (Fin 4), M.space)}
    (hξ : ∀ i i' y y', ξ i y = ξ i' y' ↔ point i.castSucc y = point i'.castSucc y')
    (hsurj : ∀ x, ∃ i y, ξ i y = x) : ∃ η₀ : C(M.space, stdSimplex ℝ (Fin 4)),
      ∀ i y, η₀ (ξ i y) = toCentre (point i.castSucc y) := by
  have hK : CompactSpace M.space := isCompact_iff_compactSpace.1 M.isCompact_space
  have hΔ : CompactSpace (stdSimplex ℝ (Fin 4)) := isCompact_iff_compactSpace.1
    (isCompact_stdSimplex ℝ (Fin 4))
  let q : C(Fin 4 × stdSimplex ℝ (Fin 4), M.space) :=
    ⟨fun z => ξ z.1 z.2, continuous_prod_of_discrete_left.2 fun i => (ξ i).continuous⟩
  have hq : IsQuotientMap q := IsQuotientMap.of_surjective_continuous (fun x => by
    obtain ⟨i, y, e⟩ := hsurj x
    exact ⟨(i, y), e⟩) q.continuous
  have hcont : Continuous fun z : Fin 4 × stdSimplex ℝ (Fin 4) => point z.1.castSucc z.2 :=
    continuous_prod_of_discrete_left.2 fun i => continuous_point i.castSucc
  let F : C(Fin 4 × stdSimplex ℝ (Fin 4), stdSimplex ℝ (Fin 4)) :=
    toCentre.comp ⟨_, hcont⟩
  have hF : FactorsThrough F q := fun z z' e => congrArg toCentre ((hξ _ _ _ _).1 e)
  exact ⟨hq.lift F hF, fun i y => DFunLike.congr_fun (hq.lift_comp F hF) (i, y)⟩

omit h in
/-- Such a map, read in the tetrahedron, is bijective. -/
theorem bijective_centred {ξ : Fin 4 → C(stdSimplex ℝ (Fin 4), M.space)}
    (hξ : ∀ i i' y y', ξ i y = ξ i' y' ↔ point i.castSucc y = point i'.castSucc y')
    (hsurj : ∀ x, ∃ i y, ξ i y = x) {η₀ : C(M.space, stdSimplex ℝ (Fin 4))}
    (hη₀ : ∀ i y, η₀ (ξ i y) = toCentre (point i.castSucc y))
    (hinj : Function.Injective ((M.system false).cell plain))
    (hplain : Function.Surjective ((M.system false).cell plain)) :
    Function.Bijective (η₀.comp ((M.system false).cell plain)) := by
  refine ⟨fun y y' e => hinj ?_, fun z => ?_⟩
  · obtain ⟨i, a, ha⟩ := hsurj ((M.system false).cell plain y)
    obtain ⟨i', a', ha'⟩ := hsurj ((M.system false).cell plain y')
    simp only [ContinuousMap.comp_apply] at e
    rw [← ha, ← ha', hη₀, hη₀] at e
    rw [← ha, ← ha']
    exact (hξ i i' a a').2 (toCentre_injective_of_eq_zero
      ⟨i, point_apply_self _ _⟩ ⟨i', point_apply_self _ _⟩ e)
  · obtain ⟨j, a, ha⟩ := exists_point_toCentre z
    obtain ⟨y, hy⟩ := hplain (ξ j a)
    exact ⟨y, (congrArg η₀ hy).trans ((hη₀ j a).trans ha)⟩

include hB h₀ h₁ in
/-- Such a map, read in the tetrahedron, fixes its boundary. -/
theorem centred_eq_self (hκ : ∀ t y, κ ((B.system false).cell t y) =
      (M.system true).cell (split (lowerCell (miss false t))) y)
    {ξ : Fin 4 → C(stdSimplex ℝ (Fin 4), M.space)}
    (hξ1 : ∀ y, ξ 1 y = (M.system true).cell (split 2) y)
    (hξt : ∀ t i, miss true t = i.castSucc → ∀ y, ξ i y = κ ((B.system true).cell t y))
    {η₀ : C(M.space, stdSimplex ℝ (Fin 4))}
    (hη₀ : ∀ i y, η₀ (ξ i y) = toCentre (point i.castSucc y))
    (y : stdSimplex ℝ (Fin 4)) (hy : ∃ j, y j = 0) :
    η₀ ((M.system false).cell plain y) = y := by
  obtain ⟨t, a, ha⟩ := (M.system true).cell_surjective ((M.system false).cell plain y)
  obtain ⟨j, rfl⟩ := split.surjective t
  have hf := (h.mem_frontier_plain y).2 hy
  have hp := h.point_eq_of_frontier j a y ha (ha ▸ hf)
  rw [← ha]
  by_cases hj : j = 2
  · subst hj
    rw [← hξ1, hη₀, show (1 : Fin 4).castSucc = pillowMissing 2 from rfl, hp, toCentre_point_last]
  · obtain ⟨b, hb, rfl⟩ := exists_lowerCell hj
    obtain ⟨t₀, rfl⟩ := h₀.symm.subset hb
    have hidx := pillowMissing_lowerCell hb
    have hbf : ((B.system false).cell t₀ a : ℝ × ℝ × ℝ) ∈ frontier B.space := by
      have := ((h.mem_frontier_split _ _).1 (ha ▸ hf)).2.resolve_left hidx.2
      rw [hidx.1] at this
      exact (mem_frontier_first hB h₀ _ _).2 this
    obtain ⟨t', a', e⟩ := (B.system true).cell_surjective ((B.system false).cell t₀ a)
    obtain ⟨i, hi⟩ : ∃ i : Fin 4, miss true t' = i.castSucc := by
      rcases h₁.subset ⟨t', rfl⟩ with e | e | e <;> [exact ⟨0, e⟩; exact ⟨2, e⟩; exact ⟨3, e⟩]
    rw [← hκ, ← e, ← hξt t' i hi, hη₀, ← hi,
      ← hB.point_eq_of_frontier false true t₀ t' a a' e.symm hbf, ← hidx.1, hp,
      toCentre_point_last]

include hB h₀ h₁ in
/-- **The subdivision at the centre.**  The tetrahedron and the lower one are a copy `κ` of the
first side of the ball, and a bijective map of the tetrahedron, fixed on its boundary, carries the
upper one and the second side of the ball to the four pieces around the centre. -/
theorem exists_stellar : ∃ (ψ : C(M.space, stdSimplex ℝ (Fin 4))) (κ : C(B.space, M.space))
    (η : C(stdSimplex ℝ (Fin 4), stdSimplex ℝ (Fin 4))),
    (∀ x, (M.system false).cell plain (ψ x) = x) ∧ Function.Injective κ ∧
    (∀ t y, κ ((B.system false).cell t y) =
      (M.system true).cell (split (lowerCell (miss false t))) y) ∧
    (∀ x : B.space, (x : ℝ × ℝ × ℝ) ∈ interior B.space →
      (κ x : ℝ × ℝ × ℝ) ∈ interior M.space ∧ ∀ y, κ x ≠ (M.system true).cell (split 2) y) ∧
    Function.Bijective η ∧ (∀ y : stdSimplex ℝ (Fin 4), (∃ j, y j = 0) → η y = y) ∧
    (∀ y, η (ψ ((M.system true).cell (split 2) y)) = toCentre (point 1 y)) ∧
    ∀ t y, η (ψ (κ ((B.system true).cell t y))) = toCentre (point (miss true t) y) := by
  obtain ⟨ψ, hψ', hψ⟩ := h.exists_inverse
  obtain ⟨κ, hκi, hκ, hint⟩ := h.exists_lower hB h₀
  obtain ⟨ξ, hξ1, hξt, hξ, hsurj⟩ := h.exists_fan hB h₀ h₁ hκi hκ
  obtain ⟨η₀, hη₀⟩ := exists_centred hξ hsurj
  refine ⟨ψ, κ, η₀.comp ((M.system false).cell plain), hψ, hκi, hκ, hint,
    bijective_centred hξ hsurj hη₀ h.plain_injective fun x => ⟨ψ x, hψ x⟩,
    h.centred_eq_self hB h₀ h₁ hκ hξ1 hξt hη₀, fun y => ?_, fun t y => ?_⟩
  · rw [ContinuousMap.comp_apply, hψ, ← hξ1, hη₀]
    rfl
  · obtain ⟨i, hi⟩ : ∃ i : Fin 4, miss true t = i.castSucc := by
      rcases h₁.subset ⟨t, rfl⟩ with e | e | e <;> [exact ⟨0, e⟩; exact ⟨2, e⟩; exact ⟨3, e⟩]
    rw [ContinuousMap.comp_apply, hψ, ← hξt t i hi, hη₀, hi]

end PillowCoordinates

end DefectTQFT.ModelBall

end
