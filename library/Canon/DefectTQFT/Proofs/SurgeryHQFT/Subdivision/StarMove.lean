/-
The subdivision of a tetrahedron moves glued systems.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Move
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.StarValue

/-!
# Stars of tetrahedra in glued systems

The five facets around the centre of a tetrahedron are read in the tetrahedron by sending the
fifth vertex to the centre, so the subdivision is a replacement, and it moves glued systems.

## Main results

* `DefectTQFT.SurgeryHQFT.exists_starMove`: the subdivision with its tetrahedra and signs.
* `DefectTQFT.SurgeryHQFT.hasSystemMove_singleton`: the move of one tetrahedron.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set
open scoped Manifold ContDiff

universe w' v

noncomputable section

namespace DefectTQFT.SurgeryHQFT

open TetraSystem
open ModelBall (point toCentre)

variable {k : Type v} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {A : Type (v + 1)}
  [Category.{v} A] [Preadditive A] [MonoidalCategory A] [MonoidalPreadditive A]
  [RightRigidCategory A] [PivotalCategoryB A] [Linear k A] [MonoidalLinear k A] {γ : Grading G A}
  [BraidedCategory (γ.component 1).FullSubcategory]
  [RigidCategory (γ.component 1).FullSubcategory]
  {c : ∀ g, (γ.component g).FullSubcategory} {N : NeutralBraiding A}
  {hN : ∀ {Y : A}, γ.component 1 Y → N.mem Y}
  {S S' : DecoratedSurface (γ.component 1).FullSubcategory}
  {V : BordismB S.surface S'.surface}
  {θ : 𝟭 (γ.component 1).FullSubcategory ≅ 𝟭 _} {hθ : TensorCat.IsModular k θ} {D₀ : k}

/-- The middle of an edge goes to the inside of the tetrahedron exactly when it ends at the
fifth vertex. -/
theorem toCentre_edgeMiddle_pos_iff {a b : Fin 5} (hab : a ≠ b) :
    (∀ j, toCentre (edgeMiddle a b) j ≠ 0) ↔ a = 4 ∨ b = 4 := by
  have hval : ∀ j : Fin 4, toCentre (edgeMiddle a b) j =
      (if j.castSucc = a ∨ j.castSucc = b then 1 / 2 else 0) +
        (if (4 : Fin 5) = a ∨ (4 : Fin 5) = b then 1 / 2 else 0) / 4 := fun j => by
    rw [ModelBall.toCentre_apply, edgeMiddle_apply hab, edgeMiddle_apply hab]
    rfl
  constructor
  · intro h
    by_contra hn
    simp only [not_or] at hn
    have hfree : ∀ a b : Fin 5, a ≠ 4 → b ≠ 4 → ∃ j : Fin 4, j.castSucc ≠ a ∧ j.castSucc ≠ b := by
      decide
    obtain ⟨j, hja, hjb⟩ := hfree a b hn.1 hn.2
    exact h j (by simp [hval, hja, hjb, Ne.symm hn.1, Ne.symm hn.2])
  · intro h j
    rw [hval, if_pos (h.imp Eq.symm Eq.symm)]
    split_ifs <;> norm_num

/-- The edges on the fifth vertex. -/
theorem prod_edgesOn_singleton {K : Type*} [CommMonoid K] (e : Fin 5 → Fin 5 → K) :
    ∏ x ∈ edgesOn ({4} : Finset (Fin 5)), e x.1 x.2 = ∏ i : Fin 4, e i.castSucc 4 := by
  rw [show edgesOn ({4} : Finset (Fin 5)) = Finset.univ.map
    ⟨fun i : Fin 4 => (i.castSucc, (4 : Fin 5)), fun i i' h => Fin.castSucc_injective _
      (congrArg Prod.fst h)⟩ by decide, Finset.prod_map]
  rfl

/-- **The subdivision of a tetrahedron keeps the value of a glued system**, with its
tetrahedra and signs. -/
theorem exists_starMove (Z : RTTheory k θ D₀)
    (hD₀ : D₀ ^ 2 = TensorCat.premodularDim k θ) (hdim : ∀ g, colourDim (k := k) c g ≠ 0)
    (hpillow : ∀ (σ : Bool) (g : Fin 5 → Fin 5 → G) hg, HasPillowBall k c N hN hθ σ g hg)
    (hball : ∀ (σ : Bool) (g : Fin 5 → Fin 5 → G) hg, HasMoveBall k c N hN hθ σ {1, 4} g hg)
    {n : ℤ} {ρ : PathDegree V.carrier G}
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} (old : Fin 5 → Fin T.card)
    {g₀ : Z.obj S ⟶ Z.obj S'} (hT : IsSystemValue c N hN Z.map n ρ T g₀) :
    ∃ (T' : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)) (new : Fin 5 → Fin T'.card)
      (outside : Fin T.card → Fin T'.card),
      IsReplacement (fun p y => toCentre (point p y)) (T.cell (old 4)) T T' {4} old new outside ∧
      (∀ i : Fin 4, T'.positive (new i.castSucc) =
        xor (T.positive (old 4)) (decide (Even (i : ℕ)))) ∧
      (∀ t, t ≠ old 4 → T'.positive (outside t) = T.positive t) ∧
      IsSystemValue c N hN Z.map n ρ T' g₀ := by
  classical
  obtain ⟨hor, hglue, hv, f, hf, hg₀⟩ := hT
  set t₀ := old 4 with ht₀
  have : ContractibleSpace (stdSimplex ℝ (Fin 4)) :=
    (convex_stdSimplex ℝ (Fin 4)).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  -- potentials in the tetrahedron
  let Φ : stdSimplex ℝ (Fin 4) → G := fun z => ρ.deg ((PathConnectedSpace.somePath
    (stdSimplex.vertex (S := ℝ) (0 : Fin 4)) z).map (T.cell t₀).continuous)
  have hΦ : ∀ {z z'} (p : Path z z'), ρ.deg (p.map (T.cell t₀).continuous) = (Φ z)⁻¹ * Φ z' := by
    intro z z' p
    rw [eq_inv_mul_iff_mul_eq, ← ρ.deg_trans, ← Path.map_trans]
    exact ρ.deg_congr ((SimplyConnectedSpace.paths_homotopic _ _).map
      ⟨T.cell t₀, (T.cell t₀).continuous⟩)
  let u : Fin 5 → G := fun q => Φ (toCentre (stdSimplex.vertex q))
  let g : Fin 5 → Fin 5 → G := fun a b => (u a)⁻¹ * u b
  have hg : ∀ a b d, a < b → b < d → g a d = g a b * g b d := fun a b d _ _ => by
    simp [g, mul_assoc]
  have hvertex : ∀ q a, toCentre (point q (stdSimplex.vertex a)) =
      toCentre (stdSimplex.vertex (q.succAbove a)) := fun q a => by
    rw [ModelBall.point, stdSimplex.map_vertex]
  -- the edges of the five facets in the tetrahedron
  have hedge : ∀ (T'' : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)) (q : Fin 5)
      (s : Fin T''.card), (∀ y, T''.cell s y = T.cell t₀ (toCentre (point q y))) →
      ∀ a b, ρ.deg (T''.edge s a b) = g (q.succAbove a) (q.succAbove b) := by
    intro T'' q s hs a b
    rw [ρ.deg_eq_of_apply_eq (T''.edge s a b)
      (((edgeCurve a b).map (toCentre.continuous.comp (ModelBall.continuous_point q))).map
        (T.cell t₀).continuous) (fun r => hs _), hΦ]
    simp only [g, u, comp_apply, hvertex]
  have hlast : ∀ y, T.cell t₀ y = T.cell t₀ (toCentre (point 4 y)) := fun y => by
    rw [ModelBall.toCentre_point_last]
  obtain ⟨T', L', star, other, hcover, hdisj, hcs, hps, hco, hpo, hds, hdo, hor', hv', hm'⟩ :=
    exists_starTetra Z hD₀ hpillow hball hor (ρ.labelling T) t₀ g hg
      fun a b _ => by
        show ρ.deg (T.edge t₀ a b) = _
        rw [hedge T 4 t₀ hlast a b, show (4 : Fin 5) = Fin.last 4 from rfl,
          Fin.succAbove_last_apply, Fin.succAbove_last_apply]
  let new : Fin 5 → Fin T'.card := fun q => star (Fin.lastCases (0 : Fin 4) id q)
  have hnew : ∀ i : Fin 4, new i.castSucc = star i := fun i => by simp [new]
  let outside : Fin T.card → Fin T'.card := fun t => if h : t = t₀ then star 0 else other ⟨t, h⟩
  have hout : ∀ t (h : t ≠ t₀), outside t = other ⟨t, h⟩ := fun t h => by simp [outside, h]
  have himg : old '' ↑({4} : Finset (Fin 5)) = {t₀} := by simp [ht₀]
  have hcast : ∀ q : Fin 5, q ≠ 4 → ∃ i : Fin 4, i.castSucc = q := by decide
  have himg' : new '' ↑({4} : Finset (Fin 5))ᶜ = range star := by
    ext t
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨i, rfl⟩ := hcast q (by simpa using hq)
      exact ⟨i, (hnew i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.castSucc, by simpa using Fin.castSucc_ne_last i, hnew i⟩
  have hotherT : ∀ t, t ∉ new '' ↑({4} : Finset (Fin 5))ᶜ → ∃ s, other s = t := fun t ht =>
    (hcover t).resolve_left (himg' ▸ ht)
  let coord : Fin 5 → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4) := fun p y => toCentre (point p y)
  have hcoord : ∀ p q y y', point p y = point q y' → coord p y = coord q y' :=
    fun p q y y' e => congrArg toCentre e
  have hnewcell : ∀ q ∉ ({4} : Finset (Fin 5)), ∀ y,
      T'.cell (new q) y = T.cell t₀ (coord q y) := fun q hq y => by
    obtain ⟨i, rfl⟩ := hcast q (by simpa using hq)
    rw [hnew, hcs]
  have hpt : ∀ p ∉ ({4} : Finset (Fin 5)), ∀ q ∉ ({4} : Finset (Fin 5)), ∀ y y',
      coord p y = coord q y' → point p y = point q y' := fun p hp q hq y y' e => by
    obtain ⟨i, rfl⟩ := hcast p (by simpa using hp)
    obtain ⟨j, rfl⟩ := hcast q (by simpa using hq)
    exact ModelBall.toCentre_injective_of_eq_zero ⟨i, ModelBall.point_apply_self _ _⟩
      ⟨j, ModelBall.point_apply_self _ _⟩ e
  have hrep : IsReplacement coord (T.cell t₀) T T' {4} old new outside := by
    refine ⟨fun p hp y => ?_, hnewcell, hcoord, hpt, fun p hp y => ?_, fun q hq y => ?_,
      fun t ht => ?_, ?_, ?_⟩
    · obtain rfl := Finset.mem_singleton.1 hp
      exact hlast y
    · obtain rfl := Finset.mem_singleton.1 hp
      obtain ⟨j, z, hz⟩ := ModelBall.exists_point_toCentre y
      exact ⟨j.castSucc, by simpa using Fin.castSucc_ne_last j, z,
        hz.trans (ModelBall.toCentre_point_last y).symm⟩
    · exact ⟨4, Finset.mem_singleton_self 4, coord q y, ModelBall.toCentre_point_last _⟩
    · rw [himg, Set.mem_singleton_iff] at ht
      rw [hout t ht, hco]
    · intro q hq q' hq' e
      obtain ⟨i, rfl⟩ := hcast q (by simpa using hq)
      obtain ⟨j, rfl⟩ := hcast q' (by simpa using hq')
      rw [hnew, hnew] at e
      rw [star.injective e]
    · rw [himg, himg']
      refine ⟨fun t ht ⟨i, hi⟩ => ?_, fun t ht t' ht' e => ?_, fun t ht => ?_⟩
      · rw [hout t ht] at hi
        exact hdisj i _ hi
      · rw [hout t ht, hout t' ht'] at e
        exact congrArg Subtype.val (other.injective e)
      · obtain ⟨s, rfl⟩ := (hcover t).resolve_left ht
        exact ⟨s.1, s.2, hout s.1 s.2⟩
  have hglue' : T'.IsGlued := hrep.isGlued ⟨by simp, fun p hp q hq hpq =>
    absurd ((Finset.mem_singleton.1 hp).trans (Finset.mem_singleton.1 hq).symm) hpq⟩ hglue
  have hL : ∀ t a b, a < b → L'.deg t a b = (ρ.labelling T').deg t a b := fun t a b hab => by
    rcases hcover t with ⟨i, rfl⟩ | ⟨s, rfl⟩
    · rw [hds i a b hab]
      exact (hedge T' i.castSucc (star i) (hcs i) a b).symm
    · rw [hdo]
      exact ρ.deg_eq_of_apply_eq _ _ fun r => by rw [edge_apply, edge_apply, hco]
  obtain ⟨f₁, hf₁, hf'⟩ := hm' hv n
  rw [hf₁.eq Z.isGraphTQFT.1 hf] at hf'
  refine ⟨T', new, outside, hrep, fun i => by rw [hnew]; exact hps i,
    fun t ht => by rw [hout t ht]; exact hpo _, hor', hglue',
    Labelling.isValueData_congr hL (hv'.2 hv),
    _, Labelling.isGraphMap_congr hL hf', ?_⟩
  -- the products over the classes of edges
  have hopen : ∀ z : stdSimplex ℝ (Fin 4), (∀ j, z j ≠ 0) → ∀ {t y}, T.cell t y = T.cell t₀ z →
      t₀ = t ∧ z = y := fun z hz t y e => by
    rcases T.cell_injective t₀ t z y (by simp [Finset.filter_eq_empty_iff.2 fun j _ => hz j])
      e.symm with h | ⟨j, -, -, hj, -⟩
    · exact h
    · exact absurd hj (hz j)
  have hmid : ∀ p a b, a ≠ p → b ≠ p → a ≠ b →
      (coord p (edgeMiddle (place p a) (place p b)) ∈ {z : stdSimplex ℝ (Fin 4) | ∀ j, z j ≠ 0} ↔
        a = 4 ∨ b = 4) := fun p a b ha hb hab => by
    rw [Set.mem_ofPred_eq, show coord p (edgeMiddle (place p a) (place p b)) =
      toCentre (edgeMiddle a b) from congrArg toCentre (ModelBall.point_edgeMiddle ha hb),
      toCentre_edgeMiddle_pos_iff hab]
  have hside : IsSide ρ coord (T.cell t₀) {z | ∀ j, z j ≠ 0} g T {4} old := by
    refine ⟨hrep.cell_old, fun p hp a b ha hb => ?_, hcoord, fun p hp q hq y y' e => ?_,
      fun p hp a b ha hb hab => ?_, fun z z' hz e => (hopen z hz e.symm).2,
      fun z hz t ht y e => ht ⟨4, by simp, (hopen z hz e).1⟩⟩
    · obtain rfl := Finset.mem_singleton.1 hp
      rw [hedge T 4 t₀ hlast, succAbove_place ha, succAbove_place hb]
    · obtain rfl := Finset.mem_singleton.1 hp
      obtain rfl := Finset.mem_singleton.1 hq
      simp only [coord, ModelBall.toCentre_point_last] at e
      rw [e]
    · obtain rfl := Finset.mem_singleton.1 hp
      rw [hmid 4 a b ha hb hab]
      refine iff_of_false (by tauto) fun hsub => ?_
      exact absurd ((Finset.card_le_card hsub).trans Finset.card_le_two) (by decide)
  have hside' : IsSide ρ coord (T.cell t₀) {z | ∀ j, z j ≠ 0} g T' {4}ᶜ new := by
    refine ⟨fun q hq => hnewcell q (Finset.mem_compl.1 hq), fun p hp a b ha hb => ?_, hcoord,
      fun p hp q hq => hpt p (Finset.mem_compl.1 hp) q (Finset.mem_compl.1 hq),
      fun p hp a b ha hb hab => ?_, fun z z' hz e => (hopen z hz e.symm).2,
      fun z hz t ht y e => ?_⟩
    · rw [hedge T' p (new p) (hnewcell p (Finset.mem_compl.1 hp)), succAbove_place ha,
        succAbove_place hb]
    · rw [hmid p a b ha hb hab, compl_compl, Finset.singleton_subset_iff]
      simp [eq_comm]
    · obtain ⟨s, rfl⟩ := hotherT t ht
      rw [hco] at e
      exact s.2 (hopen z hz e).1.symm
  have hprod := hside.classProduct_mul (colourDim (k := k) c) hside'
    (fun t ht => by
      rw [himg, Set.mem_singleton_iff] at ht
      exact ⟨other ⟨t, ht⟩, hco _⟩)
    (fun t ht => by
      obtain ⟨s, rfl⟩ := hotherT t ht
      exact ⟨s.1, (hco s).symm⟩) hglue hglue'
  rw [show edgesOn ({4} : Finset (Fin 5))ᶜ = ∅ by decide, Finset.prod_empty, mul_one,
    prod_edgesOn_singleton (fun a b => colourDim (k := k) c (g a b))] at hprod
  rw [hg₀, hprod, smul_smul, mul_inv, mul_assoc,
    inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun i _ => hdim _), mul_one]

/-- **The subdivision of a tetrahedron moves glued systems.** -/
theorem hasSystemMove_singleton (Z : RTTheory k θ D₀)
    (hD₀ : D₀ ^ 2 = TensorCat.premodularDim k θ) (hdim : ∀ g, colourDim (k := k) c g ≠ 0)
    (hpillow : ∀ (σ : Bool) (g : Fin 5 → Fin 5 → G) hg, HasPillowBall k c N hN hθ σ g hg)
    (hball : ∀ (σ : Bool) (g : Fin 5 → Fin 5 → G) hg, HasMoveBall k c N hN hθ σ {1, 4} g hg)
    (n : ℤ) (ρ : PathDegree V.carrier G) :
    HasSystemMove (S := S) (S' := S') c N hN Z.map n ρ ({4} : Finset (Fin 5)) := by
  intro T old g₀ _ hT
  obtain ⟨T', new, outside, hrep, -, -, hval⟩ :=
    exists_starMove Z hD₀ hdim hpillow hball old hT
  exact ⟨T', new, outside, hrep.exchange, hval⟩

end DefectTQFT.SurgeryHQFT

end
