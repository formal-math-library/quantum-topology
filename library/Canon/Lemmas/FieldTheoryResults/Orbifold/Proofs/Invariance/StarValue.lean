/-
The subdivision of one tetrahedron of a coloured system at its centre.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.CellHomeomorph
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.Stellar
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.VertexReading
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Replace
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.WeightedBall

/-!
# The subdivision of a tetrahedron of a coloured system

A pillow puts two tetrahedra on a face of a tetrahedron and the ball of the pattern `{1, 4}`
exchanges the lower of them and the tetrahedron for three.  With weighted balls the exponents of
the four tetrahedra at the centre balance that of the tetrahedron, and the map of the system is
multiplied by `φ⁻²`.

## Main results

* `FieldTheoryResults.Orbifold.isBalanced_star`: the exponents of a pillow and of a ball of `{1, 4}`.
* `FieldTheoryResults.Orbifold.exists_starTetra`: the subdivision and its map.
-/

open Function Set
open CategoryTheory MonoidalCategory DefectTQFT TensorCat DGGPR
open DefectTQFT.ModelBall (point pillowMissing pillowPlaces toCentre)
open DefectTQFT.ModelBall.PillowCoordinates (lowerCell)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

/-- Exponents of a pillow on the tetrahedron that misses `1` and balanced exponents of the
pattern `{1, 4}` balance the four new tetrahedra against the old one. -/
theorem isBalanced_star {m : Fin 5 → Fin 4 → Fin 4 → ℕ} {m₂ : Fin 4 → Fin 4 → ℕ}
    (hm : IsBalanced {1, 4} m)
    (hsum : ∀ a b, a < b → m 1 a b + m₂ a b = if b = 3 then 2 else 0) :
    IsBalanced {4} (Function.update m 1 m₂) := by
  intro x y hxy
  have h := hm x y hxy
  have e₁ : ({1, 4} : Finset (Fin 5))ᶜ = {0, 2, 3} := by decide
  have e₂ : ({4} : Finset (Fin 5))ᶜ = {0, 1, 2, 3} := by decide
  have hnew : ∀ x y : Fin 5, x < y → (∑ c : Fin 4 × Fin 4,
      if c.1 < c.2 ∧ (1 : Fin 5).succAbove c.1 = x ∧ (1 : Fin 5).succAbove c.2 = y
      then (if c.2 = 3 then 2 else 0) else 0) + innerWeight {1, 4} x y = innerWeight {4} x y := by
    unfold innerWeight
    decide
  have hzero : ∀ x y : Fin 5, x < y →
      innerWeight {0, 2, 3} x y = 0 ∧ innerWeight {0, 1, 2, 3} x y = 0 := by
    unfold innerWeight
    decide
  have hadd : cellShare (m 1) 1 x y + cellShare m₂ 1 x y = ∑ c : Fin 4 × Fin 4,
      if c.1 < c.2 ∧ (1 : Fin 5).succAbove c.1 = x ∧ (1 : Fin 5).succAbove c.2 = y
      then (if c.2 = 3 then 2 else 0) else 0 := by
    rw [cellShare, cellShare, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with hc
    all_goals first
      | exact hsum _ _ hc.1
      | rfl
      | simp_all
  rw [e₁] at h
  rw [e₂, (hzero x y hxy).2]
  rw [(hzero x y hxy).1] at h
  simp only [sideShare, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.sum_singleton, Fin.reduceEq, or_self, not_false_eq_true, Function.update_self,
    Function.update_of_ne, ne_eq] at h ⊢
  have := hnew x y hxy
  omega

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  {D : SpecialOrbifoldDatum k θ} {hθ : TensorCat.IsModular k θ}
  {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface}

/-- **The subdivision of a tetrahedron of a coloured system at its centre.** -/
theorem exists_starTetra (Z : RTTheory k θ r) (hr : r ^ 2 = TensorCat.premodularDim k θ)
    (hpillow : ∀ σ, HasWeightedPillow D hθ.1.2 σ) (hball : ∀ σ, HasWeightedBall D hθ.1.2 σ {1, 4})
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
    (hT : T.IsOriented V.orientation) (w : Fin T.card → Fin 4 → Fin 4 → ℕ) (t₀ : Fin T.card) :
    ∃ (T' : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier))
      (f' : Fin T'.card → (D.T ⊗ D.T ⟶ D.T ⊗ D.T))
      (star : Fin 4 ↪ Fin T'.card) (other : {t : Fin T.card // t ≠ t₀} ↪ Fin T'.card)
      (m : Fin 5 → Fin 4 → Fin 4 → ℕ),
      (∀ t, t ∈ range star ∨ t ∈ range other) ∧ (∀ i t, star i ≠ other t) ∧
      (∀ i y, T'.cell (star i) y = T.cell t₀ (toCentre (point i.castSucc y))) ∧
      (∀ i : Fin 4, T'.positive (star i) = xor (T.positive t₀) (decide (Even (i : ℕ)))) ∧
      (∀ t, T'.cell (other t) = T.cell t) ∧ (∀ t, T'.positive (other t) = T.positive t) ∧
      m 4 = w t₀ ∧ IsBalanced {4} m ∧
      (∀ i, f' (star i) = datumCoupon D (T'.positive (star i)) (m i.castSucc)) ∧
      (∀ t, f' (other t) = datumCoupon D (T.positive t) (w t)) ∧ T'.IsOriented V.orientation ∧
      (HasSmoothEnds (constData (T := T') D.T f') ↔ HasSmoothEnds (datumData D T w)) ∧
      (HasSmoothEnds (datumData D T w) → ∀ n, ∃ a, (datumData D T w).IsGraphMap Z.map n a ∧
        (constData (T := T') D.T f').IsGraphMap Z.map n (((D.phi ^ 2)⁻¹ : kˣ) • a)) := by
  classical
  obtain ⟨m₁, m₂, hsum, l, M, plain, split, hP, hpl, hps, hd₀, hd₁, hrel⟩ :=
    hpillow (T.positive t₀) (datumCoupon D (T.positive t₀) (w t₀))
  let gM : ∀ i, Fin (M.system i).card → (D.T ⊗ D.T ⟶ D.T ⊗ D.T) := fun i => match i with
    | false => fun _ => datumCoupon D (T.positive t₀) (w t₀)
    | true => fun t => ![datumCoupon D (T.positive t₀) (w t₀),
        datumCoupon D (!T.positive t₀) m₁, datumCoupon D (T.positive t₀) m₂] (split.symm t)
  have hdata : ∀ i, M.data i = constData D.T (gM i) := by
    rintro (_ | _)
    exacts [hd₀, hd₁]
  obtain ⟨m, hm₀, hbal, l', B, miss, hB, h₀, h₁, hpos, hdataB, hrelB⟩ :=
    hball (!T.positive t₀) fun i => if i = 1 then m₁ else w t₀
  have hm1 : m 1 = m₁ := (hm₀ 1 (by simp)).trans (if_pos rfl)
  have hm4 : m 4 = w t₀ := (hm₀ 4 (by simp)).trans (if_neg (by decide))
  rw [Finset.coe_insert, Finset.coe_singleton] at h₀
  have h₁' : range (miss true) = ({0, 2, 3} : Set (Fin 5)) := by
    rw [h₁]
    ext i
    fin_cases i <;> simp
  have hcM := hP.contractibleSpace
  have hcB := hB.contractibleSpace false (a := 0) (by rw [h₀]; simp)
  obtain ⟨ψ, κ, η, hψ, hκi, hκ, hκint, hη, hfix, hηu, hηt⟩ := hP.exists_stellar hB h₀ h₁'
  have hψp : ∀ y, ψ ((M.system false).cell plain y) = y := fun y => hP.plain_injective (hψ _)
  obtain ⟨e, H, het₀, hett, heB', heH⟩ := T.exists_homeomorph_of_cell t₀ η hη hfix
  -- the pillow in the tetrahedron
  set E : C(M.space, V.carrier) := (T.cell t₀).comp ψ with hE
  have hno : ∀ x : M.space, (x : ℝ × ℝ × ℝ) ∈ interior M.space → ∀ j, ψ x j ≠ 0 :=
    fun x hx j hj => ((hP.mem_frontier_iff_inverse hψ x).2 ⟨j, hj⟩).2 hx
  have hcard : ∀ x : M.space, (x : ℝ × ℝ × ℝ) ∈ interior M.space →
      (Finset.univ.filter fun j => ψ x j = 0).card ≤ 1 := fun x hx => by
    simp [Finset.filter_eq_empty_iff.2 fun j _ => hno x hx j]
  have hint : ∀ x y : M.space, (x : ℝ × ℝ × ℝ) ∈ interior M.space → E x = E y → x = y :=
    fun x y hx he => by
      rcases T.cell_injective _ _ _ _ (hcard x hx) he with ⟨-, h⟩ | ⟨j, -, -, hj, -⟩
      · rw [← hψ x, ← hψ y, h]
      · exact absurd hj (hno x hx j)
  let num : Fin (Fintype.card {t : Fin T.card // t ≠ t₀}) ≃ {t : Fin T.card // t ≠ t₀} :=
    (Fintype.equivFin _).symm
  obtain ⟨T₁, f₁, in₁, out₁, hr₁, hci₁, hpi₁, hco₁, hpo₁, hfi₁, hfo₁, hor₁, hv₁, hm₁⟩ :=
    exists_replace_const Z hθ hr M gM hdata (r₁ := 1) ((one_smul k _).trans hrel) hT
      (fun t => datumCoupon D (T.positive t) (w t)) E
      ⟨fun _ => t₀, fun t t' _ => (hP.eq_plain t).trans (hP.eq_plain t').symm⟩
      (num.toEmbedding.trans (Embedding.subtype _))
      (by
        ext t
        constructor
        · rintro ⟨o, rfl⟩ ⟨s, hs⟩
          exact (num o).2 hs.symm
        · intro ht
          exact ⟨num.symm ⟨t, fun h => ht ⟨plain, h.symm⟩⟩, by simp⟩)
      (fun t y => by
        show T.cell t₀ y = _
        rw [hP.eq_plain t, hE, ContinuousMap.comp_apply, hψp])
      (fun t => by rw [hP.eq_plain t, hpl]; rfl)
      hint
      (fun x hx o y he => by
        rcases T.cell_injective _ _ _ _ (hcard x hx) he.symm with ⟨h, -⟩ | ⟨j, -, -, hj, -⟩
        · exact (num o).2 h.symm
        · exact hno x hx j hj)
      (fun x hx hb => by
        obtain ⟨j, hj, -⟩ := (T.mem_boundary _ _ (hcard x hx)).1 hb
        exact hno x hx j hj)
      fun t => rfl
  have hout₁ : ∀ o, T₁.cell (out₁ o) = T.cell (num o) := hco₁
  -- the lower pair is the first side of the ball
  have hlow := fun t => ModelBall.PillowCoordinates.pillowMissing_lowerCell
    (h₀.subset (mem_range_self (f := miss false) t))
  let low : Fin (B.system false).card ↪ Fin T₁.card :=
    ⟨fun t => in₁ (split (lowerCell (miss false t))), fun t t' h => (miss false).injective (by
      have := congrArg pillowMissing (split.injective (in₁.injective h))
      rwa [(hlow t).1, (hlow t').1] at this)⟩
  let num₂ : Fin (Fintype.card {t : Fin T₁.card // t ∉ range low}) ≃
      {t : Fin T₁.card // t ∉ range low} := (Fintype.equivFin _).symm
  have hrest : ∀ t : Fin T₁.card, t ∉ range low →
      t = in₁ (split 2) ∨ ∃ o, t = out₁ o := by
    intro t ht
    by_cases h : t ∈ range in₁
    · obtain ⟨s, rfl⟩ := h
      obtain ⟨j, rfl⟩ := split.surjective s
      by_cases hj : j = 2
      · exact Or.inl (hj ▸ rfl)
      obtain ⟨a, ha, rfl⟩ := ModelBall.PillowCoordinates.exists_lowerCell hj
      obtain ⟨t, rfl⟩ := h₀.symm.subset ha
      exact absurd ⟨t, rfl⟩ ht
    · obtain ⟨o, rfl⟩ := hr₁.symm.subset h
      exact Or.inr ⟨o, rfl⟩
  have hcpos : ∀ i t, (B.system i).positive t =
      cellPositive (!T.positive t₀) {1, 4} (miss i t) := fun i t => by
    rw [hpos, cellPositive]
    cases i
    · rw [if_pos (show miss false t ∈ ({1, 4} : Finset (Fin 5)) by
        simpa using h₀.subset (mem_range_self t))]
      rfl
    · rw [if_neg (show miss true t ∉ ({1, 4} : Finset (Fin 5)) by
        have := h₁.subset (mem_range_self t)
        simpa using this)]
      rfl
  obtain ⟨T₂, f₂, in₂, out₂, hr₂, hci₂, hpi₂, hco₂, hpo₂, hfi₂, hfo₂, hor₂, hv₂, hm₂⟩ :=
    exists_replace_const Z hθ hr B
      (fun i t => datumCoupon D (cellPositive (!T.positive t₀) {1, 4} (miss i t)) (m (miss i t)))
      hdataB hrelB hor₁ f₁ (E.comp κ) low (num₂.toEmbedding.trans (Embedding.subtype _))
      (by
        ext t
        constructor
        · rintro ⟨o, rfl⟩
          exact (num₂ o).2
        · intro ht
          exact ⟨num₂.symm ⟨t, ht⟩, by simp⟩)
      (fun t y => (hci₁ _ y).trans (congrArg E (hκ t y).symm))
      (fun t => by
        refine (hpi₁ _).trans ?_
        rw [hps, hcpos]
        rcases h₀.subset (mem_range_self (f := miss false) t) with h | h <;>
          rw [h] <;> cases T.positive t₀ <;> decide)
      (fun x y hx he => hκi (hint _ _ (hκint x hx).1 he))
      (fun x hx o y he => by
        rcases hrest _ (num₂ o).2 with h | ⟨o', h⟩
        · refine (hκint x hx).2 y (hint _ _ (hκint x hx).1 ?_)
          rw [← hci₁]
          exact he.symm.trans (by rw [← h]; rfl)
        · have he' : T.cell (num o') y = T.cell t₀ (ψ (κ x)) := by
            rw [← hout₁, ← h]
            exact he
          rcases T.cell_injective _ _ _ _ (hcard _ (hκint x hx).1) he'.symm with
            ⟨h', -⟩ | ⟨j, -, -, hj, -⟩
          · exact (num o').2 h'.symm
          · exact hno _ (hκint x hx).1 j hj)
      (fun x hx hb => by
        obtain ⟨j, hj, -⟩ := (T.mem_boundary _ _ (hcard _ (hκint x hx).1)).1 hb
        exact hno _ (hκint x hx).1 j hj)
      (fun t => by
        refine (hfi₁ _).trans ?_
        show ![_, _, _] (split.symm (split (lowerCell (miss false t)))) = _
        rw [Equiv.symm_apply_apply]
        rcases h₀.subset (mem_range_self (f := miss false) t) with h | h <;> rw [h]
        · rw [hm1]
          cases T.positive t₀ <;> rfl
        · rw [hm4]
          cases T.positive t₀ <;> rfl)
  -- the tetrahedra of the star
  have hup : in₁ (split 2) ∉ range low := fun ⟨t, ht⟩ =>
    (hlow t).2 (split.injective (in₁.injective ht))
  have hfar : ∀ t : {t : Fin T.card // t ≠ t₀}, out₁ (num.symm t) ∉ range low := fun t ⟨s, hs⟩ =>
    hr₁.subset ⟨_, rfl⟩ ⟨_, hs⟩
  let up := out₂ (num₂.symm ⟨_, hup⟩)
  have hne₂ : ∀ t o, in₂ t ≠ out₂ o := fun t o h => hr₂.subset ⟨o, rfl⟩ ⟨t, h⟩
  have hstar : ∀ i : Fin 4, ∃ s, (i = 1 ∧ s = up) ∨
      ∃ t, miss true t = i.castSucc ∧ s = in₂ t := fun i => by
    by_cases hi : i = 1
    · exact ⟨up, Or.inl ⟨hi, rfl⟩⟩
    · obtain ⟨t, ht⟩ : i.castSucc ∈ range (miss true) := by
        rw [h₁']
        fin_cases i <;> simp at hi ⊢
      exact ⟨in₂ t, Or.inr ⟨t, ht, rfl⟩⟩
  choose star hstar using hstar
  let starE : Fin 4 ↪ Fin T₂.card := ⟨star, fun i i' h => by
    rcases hstar i with ⟨rfl, e₁⟩ | ⟨t, ht, e₁⟩ <;>
      rcases hstar i' with ⟨rfl, e₂⟩ | ⟨t', ht', e₂⟩ <;>
        replace h := e₁.symm.trans (h.trans e₂)
    · rfl
    · exact absurd h.symm (hne₂ _ _)
    · exact absurd h (hne₂ _ _)
    · exact Fin.castSucc_injective _ (by rw [← ht, ← ht', in₂.injective h])⟩
  let other : {t : Fin T.card // t ≠ t₀} ↪ Fin T₂.card :=
    ⟨fun t => out₂ (num₂.symm ⟨_, hfar t⟩), fun t t' h => by
      simpa using out₁.injective (congrArg Subtype.val (num₂.symm.injective (out₂.injective h)))⟩
  have hupv : (num₂ (num₂.symm ⟨_, hup⟩) : Fin T₁.card) = in₁ (split 2) := by simp
  have hfv : ∀ t, (num₂ (num₂.symm ⟨_, hfar t⟩) : Fin T₁.card) = out₁ (num.symm t) := fun t => by
    simp
  have heB : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier :=
    (image_congr heB').trans (image_id' _)
  refine ⟨T₂.map e heB, f₂, starE, other, Function.update m 1 m₂, fun t => ?_, fun i t => ?_,
    fun i y => ?_, fun i => ?_, fun t => ?_, fun t => ?_,
    (Function.update_of_ne (by decide) _ _).trans hm4,
    isBalanced_star hbal fun a b hab => hm1.symm ▸ hsum a b hab, fun i => ?_, fun t => ?_,
    hor₂.map_of_homotopy e heB H fun s x hx => (heH x hx s).symm ▸ hx, ?_, fun hv n => ?_⟩
  · by_cases h : t ∈ range in₂
    · obtain ⟨s, rfl⟩ := h
      obtain ⟨i, hi⟩ : ∃ i : Fin 4, miss true s = i.castSucc := by
        rcases h₁'.subset ⟨s, rfl⟩ with h | h | h <;>
          [exact ⟨0, h⟩; exact ⟨2, h⟩; exact ⟨3, h⟩]
      refine Or.inl ⟨i, ?_⟩
      rcases hstar i with ⟨rfl, -⟩ | ⟨s', hs', h'⟩
      · exact absurd (h₁'.subset ⟨s, rfl⟩) (by rw [hi]; decide)
      · exact h'.trans (congrArg in₂ ((miss true).injective (hs'.trans hi.symm)))
    · obtain ⟨o, rfl⟩ := hr₂.symm.subset h
      rcases hrest _ (num₂ o).2 with h | ⟨o', h⟩
      · refine Or.inl ⟨1, ?_⟩
        rcases hstar 1 with ⟨-, h'⟩ | ⟨s', hs', -⟩
        · refine h'.trans (congrArg out₂ ?_)
          rw [num₂.symm_apply_eq]
          exact Subtype.ext h.symm
        · exact absurd (h₁'.subset ⟨s', rfl⟩) (by rw [hs']; decide)
      · refine Or.inr ⟨num o', congrArg out₂ ?_⟩
        rw [num₂.symm_apply_eq]
        exact Subtype.ext (by simp [h])
  · rcases hstar i with ⟨-, h⟩ | ⟨s, -, h⟩
    · refine fun he => hr₁.subset ⟨num.symm t, rfl⟩ ⟨split 2, ?_⟩
      exact congrArg Subtype.val (num₂.symm.injective (out₂.injective (h.symm.trans he)))
    · exact fun he => hne₂ _ _ (h.symm.trans he)
  · show e (T₂.cell (star i) y) = _
    rcases hstar i with ⟨rfl, h⟩ | ⟨s, hs, h⟩
    · rw [h, hco₂]
      refine (congrArg e ?_).trans ((het₀ _).trans (congrArg (T.cell t₀) (hηu y)))
      show T₁.cell (num₂ (num₂.symm ⟨_, hup⟩)).1 y = _
      rw [hupv, hci₁]
      rfl
    · rw [h, hci₂, ← hs]
      exact (het₀ _).trans (congrArg (T.cell t₀) (hηt s y))
  · show T₂.positive (star i) = _
    rcases hstar i with ⟨rfl, h⟩ | ⟨s, hs, h⟩
    · rw [h, hpo₂]
      show T₁.positive (num₂ (num₂.symm ⟨_, hup⟩)).1 = _
      rw [hupv, hpi₁, hps]
      cases T.positive t₀ <;> decide
    · rw [h, hpi₂, hpos, hs]
      fin_cases i <;> cases T.positive t₀ <;> decide
  · refine ContinuousMap.ext fun y => ?_
    show e (T₂.cell (other t) y) = _
    rw [show T₂.cell (other t) = T₁.cell (num₂ (num₂.symm ⟨_, hfar t⟩)).1 from hco₂ _, hfv, hout₁,
      Equiv.apply_symm_apply]
    exact hett _ t.2 y
  · show T₂.positive (other t) = _
    rw [show T₂.positive (other t) = T₁.positive (num₂ (num₂.symm ⟨_, hfar t⟩)).1 from hpo₂ _,
      hfv, hpo₁]
    simp
  · show f₂ (star i) = datumCoupon D (T₂.positive (star i)) _
    rcases hstar i with ⟨rfl, h⟩ | ⟨s, hs, h⟩
    · rw [h, hfo₂, hpo₂]
      show f₁ (num₂ (num₂.symm ⟨_, hup⟩)).1 =
        datumCoupon D (T₁.positive (num₂ (num₂.symm ⟨_, hup⟩)).1) _
      rw [hupv, hfi₁, hpi₁, hps]
      show ![_, _, _] (split.symm (split 2)) = _
      rw [Equiv.symm_apply_apply, show (1 : Fin 4).castSucc = (1 : Fin 5) from rfl,
        Function.update_self]
      cases T.positive t₀ <;> rfl
    · have hi1 : i.castSucc ≠ 1 := fun h' => by
        have := h₁'.subset (mem_range_self (f := miss true) s)
        rw [hs, h'] at this
        simp at this
      rw [h, hfi₂, hpi₂, hcpos, hs, Function.update_of_ne hi1]
  · show f₂ (other t) = _
    rw [show f₂ (other t) = f₁ (num₂ (num₂.symm ⟨_, hfar t⟩)).1 from hfo₂ _, hfv, hfo₁]
    simp
  · exact (hasSmoothEnds_map_iff (constData (T := T₂) D.T f₂) e heB heB').trans (hv₂.trans hv₁)
  · obtain ⟨a, a₁, ha, ha₁, h₁a⟩ := hm₁ hv n
    obtain ⟨a₁', a₂, ha₁', ha₂, h₂a⟩ := hm₂ (hv₁.2 hv) n
    refine ⟨a, ha, (TetraSystem.DualData.isGraphMap_map_iff (d := constData (T := T₂) D.T f₂) e heB
      (fun y => heB' _ (BordismB.inEnd_mem_boundary V y))
      (fun y => heB' _ (BordismB.outEnd_mem_boundary V y)) _).2 ?_⟩
    convert ha₂ using 1
    rw [one_smul, one_smul] at h₂a
    rw [one_smul] at h₁a
    rw [h₂a, ha₁'.eq Z.isGraphTQFT.1 ha₁, h₁a, Units.smul_def]

end FieldTheoryResults.Orbifold

end
