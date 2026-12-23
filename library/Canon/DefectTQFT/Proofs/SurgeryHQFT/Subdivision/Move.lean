/-
Balls of moves move glued systems.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.ClassProduct
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.SystemMove
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.ReplaceValue
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.ValueCongr

/-!
# Moves of glued systems

The ball of a bistellar move moves glued systems labelled by a degree of paths wherever its first
side occurs: the exchanged system is glued and oriented and has the same map divided by the
product over the classes of edges.

## Main results

* `DefectTQFT.SurgeryHQFT.Labelling.isGraphMap_congr`,
  `DefectTQFT.SurgeryHQFT.Labelling.isValueData_congr`: only the degrees of increasing pairs
  matter.
* `DefectTQFT.TetraSystem.IsReplacement.deg_new`: the degrees of the new edges.
* `DefectTQFT.SurgeryHQFT.hasSystemMove_of_hasMoveBall`: the moves.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set
open scoped Manifold ContDiff

universe w' v

noncomputable section

namespace DefectTQFT

open TetraSystem SurgeryHQFT
open ModelBall (point)

/-- An edge named by its places has the degree of the edge named by their vertices. -/
theorem SurgeryHQFT.PathDegree.deg_edge_place {W : Type} [TopologicalSpace W] {G : Type*} [Group G]
    (ρ : PathDegree W G) {B : Set W} {T : TetraSystem W B} (t : Fin T.card) (p : Fin 5)
    (a b : Fin 4) : ρ.deg (T.edge t (place p (p.succAbove a)) (place p (p.succAbove b))) =
      ρ.deg (T.edge t a b) := by
  have h : ∀ a' b', a' = a → b' = b → ρ.deg (T.edge t a' b') = ρ.deg (T.edge t a b) := by
    rintro _ _ rfl rfl
    rfl
  exact h _ _ (place_succAbove p a) (place_succAbove p b)

/-- The new edges of an exchange have the degrees of the potentials. -/
theorem TetraSystem.IsReplacement.deg_new {Z : Type} {coord : Fin 5 → stdSimplex ℝ (Fin 4) → Z}
    {P : Finset (Fin 5)} {W : Type} [TopologicalSpace W] {B : Set W} {T T' : TetraSystem W B}
    {old : Fin 5 → Fin T.card} {new : Fin 5 → Fin T'.card} {outside : Fin T.card → Fin T'.card}
    {F : Z → W} (h : IsReplacement coord F T T' P old new outside)
    {G : Type*} [Group G] (ρ : PathDegree W G) {u : Fin 5 → G}
    (hu : ∀ p ∈ P, ∀ a b, a ≠ p → b ≠ p →
      ρ.deg (T.edge (old p) (place p a) (place p b)) = (u a)⁻¹ * u b)
    (hP : 2 ≤ P.card) (hPc : 2 ≤ Pᶜ.card) {q : Fin 5} (hq : q ∈ Pᶜ) {a b : Fin 5} (ha : a ≠ q)
    (hb : b ≠ q) : ρ.deg (T'.edge (new q) (place q a) (place q b)) = (u a)⁻¹ * u b := by
  have hq' : q ∉ P := Finset.mem_compl.1 hq
  have direct : ∀ p ∈ P, ∀ a b, a ≠ q → b ≠ q → a ≠ p → b ≠ p →
      ρ.deg (T'.edge (new q) (place q a) (place q b)) = (u a)⁻¹ * u b := by
    intro p hp a b ha hb hap hbp
    rw [← hu p hp a b hap hbp]
    refine ρ.deg_eq_of_apply_eq _ _ fun s => h.cell_new_eq_old hp hq' ?_
    rw [ModelBall.point_edgeCurve ha hb, ModelBall.point_edgeCurve hap hbp]
  by_cases hex : ∃ p ∈ P, a ≠ p ∧ b ≠ p
  · obtain ⟨p, hp, hap, hbp⟩ := hex
    exact direct p hp a b ha hb hap hbp
  -- the two ends are the two places of the pattern
  have hsub : P ⊆ {a, b} := fun p hp => by
    by_contra hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact hex ⟨p, hp, Ne.symm hn.1, Ne.symm hn.2⟩
  have hab : a ≠ b := by
    rintro rfl
    have := Finset.card_le_card hsub
    simp at this
    omega
  have hPab : P = {a, b} := Finset.eq_of_subset_of_card_le hsub (by simp [hab]; omega)
  obtain ⟨r, hr, hrq⟩ := Finset.exists_mem_ne hPc q
  rw [hPab, Finset.mem_compl] at hr
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
  rw [ρ.deg_edge_trans T' (new q) (place q a) (place q r) (place q b),
    direct b (by simp [hPab]) a r ha hrq hab hr.2,
    direct a (by simp [hPab]) r b hrq hb hr.1 hab.symm, mul_assoc, mul_inv_cancel_left]

namespace SurgeryHQFT

variable {k : Type v} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {A : Type (v + 1)}
  [Category.{v} A] [Preadditive A] [MonoidalCategory A] [MonoidalPreadditive A]
  [RightRigidCategory A] [PivotalCategoryB A] [Linear k A] [MonoidalLinear k A] {γ : Grading G A}
  [BraidedCategory (γ.component 1).FullSubcategory]
  [RigidCategory (γ.component 1).FullSubcategory]
  {c : ∀ g, (γ.component g).FullSubcategory} {N : NeutralBraiding A}
  {hN : ∀ {Y : A}, γ.component 1 Y → N.mem Y}
  {S S' : DecoratedSurface (γ.component 1).FullSubcategory}
  {V : BordismB S.surface S'.surface}

section Congr

variable {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} {L L' : Labelling G T}
  (h : ∀ t a b, a < b → L.deg t a b = L'.deg t a b)

omit [IsAlgClosed k] [Linear k A] [MonoidalLinear k A]
  [BraidedCategory (γ.component 1).FullSubcategory] in
include h in
/-- Only the degrees of increasing pairs matter to the map. -/
theorem Labelling.isGraphMap_congr {K : Type*} [Category K]
    {obj : DecoratedSurface (γ.component 1).FullSubcategory → K}
    {map : ∀ {S T : DecoratedSurface (γ.component 1).FullSubcategory},
      DecoratedCobordism S T → (obj S ⟶ obj T)} {n : ℤ} {f : obj S ⟶ obj S'}
    (hf : (L.data c N hN).IsGraphMap map n f) : (L'.data c N hN).IsGraphMap map n f :=
  IsReindex.isGraphMap (σ := Equiv.refl _) (fun _ => ⟨rfl, rfl⟩)
    (fun a => faceColour_congr c (L'.trans a.1) (L.trans a.1) (fun x y hxy => (h a.1 x y hxy).symm) a.2)
    (fun t => tetraCoupon_congr c N hN (L'.trans t) (L.trans t) rfl
      fun x y hxy => (h t x y hxy).symm) hf

omit [IsAlgClosed k] [Linear k A] [MonoidalLinear k A]
  [BraidedCategory (γ.component 1).FullSubcategory]
  [RigidCategory (γ.component 1).FullSubcategory] in
include h in
/-- Only the degrees of increasing pairs matter to having a value. -/
theorem Labelling.isValueData_congr (hv : IsValueData V (L.data c N hN)) :
    IsValueData V (L'.data c N hN) :=
  ⟨hv.free_smooth, IsReindex.marksMatch (d := L.data c N hN) (d' := L'.data c N hN)
    (σ := Equiv.refl _) (fun _ => ⟨rfl, rfl⟩)
    (fun a => faceColour_congr c (L'.trans a.1) (L.trans a.1)
      (fun x y hxy => (h a.1 x y hxy).symm) a.2) hv.marksMatch⟩

end Congr

variable {θ : 𝟭 (γ.component 1).FullSubcategory ≅ 𝟭 _} {hθ : TensorCat.IsModular k θ} {D₀ : k}

/-- **A pattern that has balls moves glued systems.** -/
theorem hasSystemMove_of_hasMoveBall (Z : RTTheory k θ D₀)
    (hD₀ : D₀ ^ 2 = TensorCat.premodularDim k θ) (hdim : ∀ g, colourDim (k := k) c g ≠ 0)
    (hclosed : (𝓡∂ (2 + 1)).boundary V.carrier = ∅) {P : Finset (Fin 5)} (hP : 2 ≤ P.card)
    (hPc : 2 ≤ Pᶜ.card)
    (hball : ∀ (σ : Bool) (g : Fin 5 → Fin 5 → G) hg, HasMoveBall k c N hN hθ σ P g hg)
    (n : ℤ) (ρ : PathDegree V.carrier G) :
    HasSystemMove (S := S) (S' := S') c N hN Z.map n ρ P := by
  classical
  intro T old g₀ hpat ⟨hor, hglue, hv, f, hf, hg₀⟩
  have hPn : P.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨r, hr⟩ : Pᶜ.Nonempty := Finset.card_pos.1 (by omega)
  rw [Finset.mem_compl] at hr
  obtain ⟨u, hu⟩ := ρ.exists_potential hpat hP hr
  obtain ⟨σ, hσ⟩ := hpat.exists_sign hPn
  set g : Fin 5 → Fin 5 → G := fun a b => (u a)⁻¹ * u b with hgdef
  have hg : ∀ a b d, a < b → b < d → g a d = g a b * g b d := fun a b d _ _ => by
    simp [hgdef, mul_assoc]
  obtain ⟨l, M, miss, hM, h₀, h₁, hpos, hobj, hcoupon, hrel⟩ := hball σ g hg
  have hmem : ∀ t, miss false t ∈ P := fun t => h₀.subset (mem_range_self t)
  have hpos₀ : ∀ t, T.positive (old (miss false t)) = (M.system false).positive t := fun t => by
    rw [hσ _ (hmem t), hpos false t]
    rfl
  obtain ⟨E, hE, hint, hoff⟩ := ModelBall.exists_copy hM h₀ hpat hglue
  have := hM.contractibleSpace false (a := r) (by rw [h₀]; exact hr)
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
  have hold : ∀ p ∈ P, ∀ a b, a ≠ p → b ≠ p →
      ρ.deg (T.edge (old p) (place p a) (place p b)) = g a b := hu
  obtain ⟨T', L', inner, outside', hr', hci, hpi, hco, hpo, hdi, hdo, hor', hv', hm'⟩ :=
    M.exists_replace_labelled c N hN Z hθ hD₀ hM.vertexReading hg hobj hcoupon hrel hor
      (ρ.labelling T) E inner₀ outside₀ (by rw [hrange]; exact hout₀) hE hpos₀ hint
      (fun x hx o y => hoff x hx _ (num o).2 y) (fun x _ hx => notMem_empty _ (hclosed.subset hx))
      (fun t a b _ => by
        have := hold _ (hmem t) ((miss false t).succAbove a) ((miss false t).succAbove b)
          (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _)
        rwa [ρ.deg_edge_place] at this)
  obtain ⟨coord, new, outside, hrep, hnew, houtside, hcoord⟩ :=
    ModelBall.exists_isReplacement_of_cells hM h₀ h₁ hE hout₀ hr' hci hco hPn
  have hglue' : T'.IsGlued := hrep.isGlued hpat hglue
  have hdeg : ∀ q ∈ Pᶜ, ∀ a b, a ≠ q → b ≠ q →
      ρ.deg (T'.edge (new q) (place q a) (place q b)) = g a b :=
    fun q hq a b ha hb => hrep.deg_new ρ hu hP hPc hq ha hb
  have hcells' : ∀ t, t ∉ new '' ↑Pᶜ → ∃ o, outside' o = t := fun t ht => by
    obtain ⟨t₀, ht₀, rfl⟩ := hrep.bijOn_outside.surjOn ht
    obtain ⟨o, rfl⟩ := hout₀.symm.subset ht₀
    exact ⟨o, (houtside o).symm⟩
  -- the two labellings of the new system agree
  have hL : ∀ t a b, a < b → L'.deg t a b = (ρ.labelling T').deg t a b := by
    intro t a b hab
    by_cases ht : t ∈ new '' ↑Pᶜ
    · obtain ⟨q, hq, rfl⟩ := ht
      obtain ⟨s, rfl⟩ := h₁.symm.subset (show q ∈ (P : Set (Fin 5))ᶜ by simpa using hq)
      rw [hnew, hdi s a b hab]
      have := hdeg _ hq ((miss true s).succAbove a) ((miss true s).succAbove b)
        (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _)
      rw [ρ.deg_edge_place, hnew] at this
      exact this.symm
    · obtain ⟨o, rfl⟩ := hcells' t ht
      rw [hdo]
      exact ρ.deg_eq_of_apply_eq _ _ fun s => by rw [edge_apply, edge_apply, hco]
  obtain ⟨f₁, f', hf₁, hf', hff⟩ := hm' hv n
  rw [hf₁.eq Z.isGraphTQFT.1 hf] at hff
  refine ⟨T', new, outside, hrep.exchange, hor', hglue',
    Labelling.isValueData_congr hL (hv'.2 hv), f', Labelling.isGraphMap_congr hL hf', ?_⟩
  -- the products over the classes of edges
  set inner' : Set M.space := {x | (x : ℝ × ℝ × ℝ) ∈ interior M.space}
  have hside : IsSide ρ coord E inner' g T P old := by
    refine ⟨hrep.cell_old, hold, hrep.coord_eq, fun p hp q hq y y' e => ?_,
      fun p hp a b ha hb hab => ?_, hint, hoff⟩
    · obtain ⟨t, rfl⟩ := h₀.symm.subset hp
      obtain ⟨t', rfl⟩ := h₀.symm.subset hq
      rw [hcoord, hcoord] at e
      exact (hM.cell_eq_iff false t t' y y').1 e
    · obtain ⟨t, rfl⟩ := h₀.symm.subset hp
      rw [hcoord]
      exact hM.middle_mem_interior_iff h₀ t ha hb hab
  have hside' : IsSide ρ coord E inner' g T' Pᶜ new := by
    refine ⟨fun q hq => hrep.cell_new q (Finset.mem_compl.1 hq), hdeg, hrep.coord_eq,
      fun p hp q hq => hrep.point_eq p (Finset.mem_compl.1 hp) q (Finset.mem_compl.1 hq),
      fun p hp a b ha hb hab => ?_, hint, fun x hx t ht y => ?_⟩
    · obtain ⟨t, rfl⟩ := h₁.symm.subset (show p ∈ (P : Set (Fin 5))ᶜ by simpa using hp)
      rw [hcoord]
      exact hM.middle_mem_interior_iff (by rw [Finset.coe_compl]; exact h₁) t ha hb hab
    obtain ⟨o, rfl⟩ := hcells' t ht
    rw [hco]
    exact hoff x hx _ (num o).2 y
  have hprod := hside.classProduct_mul (colourDim (k := k) c) hside'
    (fun t ht => ⟨outside t, hrep.cell_outside t ht⟩)
    (fun t ht => by
      obtain ⟨o, rfl⟩ := hcells' t ht
      exact ⟨outside₀ o, (hco o).symm⟩) hglue hglue'
  have hne : ∀ R, (∏ x ∈ edgesOn R, colourDim (k := k) c (g x.1 x.2)) ≠ 0 := fun R =>
    Finset.prod_ne_zero_iff.2 fun x _ => hdim _
  rw [hg₀, ← inv_smul_smul₀ (hne Pᶜ) f', hff, smul_smul, smul_smul, ← mul_inv, hprod, mul_inv,
    mul_assoc, inv_mul_cancel₀ (hne P), mul_one]

end SurgeryHQFT

end DefectTQFT

end
