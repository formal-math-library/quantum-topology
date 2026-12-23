/-
The subdivision of one tetrahedron of a labelled system at its centre.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.CellHomeomorph
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.MoveBall
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.ReplaceValue

/-!
# Stars of tetrahedra in labelled systems

A pillow ball puts two tetrahedra on a face of a tetrahedron and the ball of a move exchanges the
lower of them and the tetrahedron for three; a homeomorphism supported in the tetrahedron makes
the result its subdivision at the centre.  Its map is that of the system times the dimensions of
the colours of the four new edges.

## Main definitions

* `DefectTQFT.SurgeryHQFT.HasPillowBall`: the existence of the ball of a pillow.
* `DefectTQFT.SurgeryHQFT.Labelling.carryAlong`: a labelling carried by a homeomorphism.

## Main results

* `DefectTQFT.SurgeryHQFT.exists_starTetra`: the subdivision and its map.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set
open DefectTQFT.ModelBall (point pillowMissing pillowPlaces toCentre)
open DefectTQFT.ModelBall.PillowCoordinates (lowerCell)
open scoped Manifold ContDiff

universe w' v

noncomputable section

namespace DefectTQFT.SurgeryHQFT

/-- A homeomorphism carries the degrees of a system to its image. -/
def Labelling.carryAlong {G : Type w'} [Group G] {W W' : Type} [TopologicalSpace W]
    [TopologicalSpace W']
    {B : Set W} {B' : Set W'} {T : TetraSystem W B} (L : Labelling G T) (e : W ≃ₜ W')
    (hB : e '' B = B') : Labelling G (T.map e hB) :=
  ⟨L.deg, L.trans, L.agree⟩

variable {k : Type v} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {A : Type (v + 1)}
  [Category.{v} A] [Preadditive A] [MonoidalCategory A] [MonoidalPreadditive A]
  [RightRigidCategory A] [PivotalCategoryB A] [Linear k A] [MonoidalLinear k A] {γ : Grading G A}
  [BraidedCategory (γ.component 1).FullSubcategory]
  [RigidCategory (γ.component 1).FullSubcategory]
  (c : ∀ g, (γ.component g).FullSubcategory) (N : NeutralBraiding A)
  (hN : ∀ {Y : A}, γ.component 1 Y → N.mem Y)
  {θ : 𝟭 (γ.component 1).FullSubcategory ≅ 𝟭 _} (hθ : TensorCat.IsModular k θ)

variable (k) in
/-- **A tetrahedron has a pillow ball**: it is positive as `σ` says, in the pillow the lower
one of the two new tetrahedra has the other sign; colours and coupons are those of the degrees
`g` on five places; the drawing of the pillow is that of the tetrahedron times the dimensions of
the colours of the edges from the three vertices of the pillow to the new one. -/
def HasPillowBall (σ : Bool) (g : Fin 5 → Fin 5 → G)
    (hg : ∀ a b d, a < b → b < d → g a d = g a b * g b d) : Prop :=
  ∃ (l : ℕ) (M : ModelBall (γ.component 1).FullSubcategory Bool l)
    (plain : Fin (M.system false).card) (split : Fin 3 ≃ Fin (M.system true).card),
    M.PillowCoordinates plain split ∧ (M.system false).positive plain = σ ∧
    (∀ t, (M.system true).positive (split t) = xor σ (decide (t = 1))) ∧
    (∀ i t j, (M.data i).obj (t, j) = faceColour c
      (fun a b => g ((pillowPlaces split i t).succAbove a) ((pillowPlaces split i t).succAbove b))
      (fun _ _ _ hab hbd => hg _ _ _ (Fin.strictMono_succAbove _ hab)
        (Fin.strictMono_succAbove _ hbd)) j) ∧
    (∀ i t, Arrow.mk ((M.data i).coupon t) = Arrow.mk (tetraCoupon c N hN
      (fun a b => g ((pillowPlaces split i t).succAbove a) ((pillowPlaces split i t).succAbove b))
      (fun _ _ _ hab hbd => hg _ _ _ (Fin.strictMono_succAbove _ hab)
        (Fin.strictMono_succAbove _ hbd)) ((M.system i).positive t))) ∧
    (M.drawing true).presentedVal hθ.1.2 M.isCentred_bottom M.isCentred_top =
      (colourDim (k := k) c (g 0 4) * colourDim (k := k) c (g 2 4) *
          colourDim (k := k) c (g 3 4)) •
        (M.drawing false).presentedVal hθ.1.2 M.isCentred_bottom M.isCentred_top

variable {c N hN hθ}
  {S S' : DecoratedSurface (γ.component 1).FullSubcategory}
  {V : BordismB S.surface S'.surface} {D₀ : k}

/-- **The subdivision of a tetrahedron of a labelled system at its centre.** -/
theorem exists_starTetra (Z : RTTheory k θ D₀) (hD₀ : D₀ ^ 2 = TensorCat.premodularDim k θ)
    (hpillow : ∀ (σ : Bool) (g : Fin 5 → Fin 5 → G) hg, HasPillowBall k c N hN hθ σ g hg)
    (hball : ∀ (σ : Bool) (g : Fin 5 → Fin 5 → G) hg, HasMoveBall k c N hN hθ σ {1, 4} g hg)
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
    (hT : T.IsOriented V.orientation) (L : Labelling G T) (t₀ : Fin T.card)
    (g : Fin 5 → Fin 5 → G) (hg : ∀ a b d, a < b → b < d → g a d = g a b * g b d)
    (hL : ∀ a b, a < b → L.deg t₀ a b = g a.castSucc b.castSucc) :
    ∃ (T' : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)) (L' : Labelling G T')
      (star : Fin 4 ↪ Fin T'.card) (other : {t : Fin T.card // t ≠ t₀} ↪ Fin T'.card),
      (∀ t, t ∈ range star ∨ t ∈ range other) ∧ (∀ i t, star i ≠ other t) ∧
      (∀ i y, T'.cell (star i) y = T.cell t₀ (toCentre (point i.castSucc y))) ∧
      (∀ i : Fin 4, T'.positive (star i) = xor (T.positive t₀) (decide (Even (i : ℕ)))) ∧
      (∀ t, T'.cell (other t) = T.cell t) ∧ (∀ t, T'.positive (other t) = T.positive t) ∧
      (∀ (i : Fin 4) a b, a < b → L'.deg (star i) a b =
        g (i.castSucc.succAbove a) (i.castSucc.succAbove b)) ∧
      (∀ t, L'.deg (other t) = L.deg t) ∧ T'.IsOriented V.orientation ∧
      (IsValueData V (L'.data c N hN) ↔ IsValueData V (L.data c N hN)) ∧
      (IsValueData V (L.data c N hN) → ∀ n, ∃ f, (L.data c N hN).IsGraphMap Z.map n f ∧
        (L'.data c N hN).IsGraphMap Z.map n
          ((∏ i : Fin 4, colourDim (k := k) c (g i.castSucc 4)) • f)) := by
  classical
  obtain ⟨l, M, plain, split, hP, hpl, hps, hobj, hcoupon, hrel⟩ := hpillow (T.positive t₀) g hg
  obtain ⟨l', B, miss, hB, h₀, h₁, hpos, hobjB, hcouponB, hrelB⟩ := hball (!(T.positive t₀)) g hg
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
  have hE₁ : ∀ t y, T.cell t₀ y = E ((M.system false).cell t y) := fun t y => by
    rw [hP.eq_plain t, hE, ContinuousMap.comp_apply, hψp]
  let num : Fin (Fintype.card {t : Fin T.card // t ≠ t₀}) ≃ {t : Fin T.card // t ≠ t₀} :=
    (Fintype.equivFin _).symm
  obtain ⟨T₁, L₁, in₁, out₁, hr₁, hci₁, hpi₁, hco₁, hpo₁, hdi₁, hdo₁, hor₁, hv₁, hm₁⟩ :=
    M.exists_replace_labelled c N hN Z hθ hD₀ hP.vertexReading hg hobj hcoupon (r₁ := 1)
      ((one_smul k _).trans hrel) hT L E
      ⟨fun _ => t₀, fun t t' _ => (hP.eq_plain t).trans (hP.eq_plain t').symm⟩
      (num.toEmbedding.trans (Embedding.subtype _))
      (by
        ext t
        constructor
        · rintro ⟨o, rfl⟩ ⟨s, hs⟩
          exact (num o).2 hs.symm
        · intro ht
          exact ⟨num.symm ⟨t, fun h => ht ⟨plain, h.symm⟩⟩, by simp⟩)
      hE₁ (fun t => by rw [hP.eq_plain t, hpl]; rfl)
      (fun x y hx he => by
        rcases T.cell_injective _ _ _ _ (hcard x hx) he with ⟨-, h⟩ | ⟨j, -, -, hj, -⟩
        · rw [← hψ x, ← hψ y, h]
        · exact absurd hj (hno x hx j))
      (fun x hx o y he => by
        rcases T.cell_injective _ _ _ _ (hcard x hx) he.symm with ⟨h, -⟩ | ⟨j, -, -, hj, -⟩
        · exact (num o).2 h.symm
        · exact hno x hx j hj)
      (fun x hx hb => by
        obtain ⟨j, hj, -⟩ := (T.mem_boundary _ _ (hcard x hx)).1 hb
        exact hno x hx j hj)
      (fun t a b hab => by
        refine (hL a b hab).trans ?_
        show g _ _ = g ((4 : Fin 5).succAbove a) ((4 : Fin 5).succAbove b)
        rw [show (4 : Fin 5) = Fin.last 4 from rfl, Fin.succAbove_last_apply,
          Fin.succAbove_last_apply])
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
  have hint : ∀ x y : M.space, (x : ℝ × ℝ × ℝ) ∈ interior M.space → E x = E y → x = y :=
    fun x y hx he => by
      rcases T.cell_injective _ _ _ _ (hcard x hx) he with ⟨-, h⟩ | ⟨j, -, -, hj, -⟩
      · rw [← hψ x, ← hψ y, h]
      · exact absurd hj (hno x hx j)
  obtain ⟨T₂, L₂, in₂, out₂, hr₂, hci₂, hpi₂, hco₂, hpo₂, hdi₂, hdo₂, hor₂, hv₂, hm₂⟩ :=
    B.exists_replace_labelled c N hN Z hθ hD₀ hB.vertexReading hg hobjB hcouponB
      hrelB hor₁ L₁ (E.comp κ) low (num₂.toEmbedding.trans (Embedding.subtype _))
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
        rw [hps, hpos]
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
      (fun t a b hab => by
        refine (hdi₁ _ a b hab).trans ?_
        simp only [pillowPlaces, Function.comp_apply, Equiv.symm_apply_apply, (hlow t).1])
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
  refine ⟨T₂.map e heB, L₂.carryAlong e heB, starE, other, fun t => ?_, fun i t => ?_,
    fun i y => ?_,
    fun i => ?_, fun t => ?_, fun t => ?_, fun i a b hab => ?_, fun t => ?_,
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
  · show L₂.deg (star i) a b = _
    rcases hstar i with ⟨rfl, h⟩ | ⟨s, hs, h⟩
    · rw [h, hdo₂]
      show L₁.deg (num₂ (num₂.symm ⟨_, hup⟩)).1 a b = _
      rw [hupv, hdi₁ _ a b hab]
      simp [pillowPlaces, pillowMissing]
    · rw [h, hdi₂ _ a b hab, hs]
  · show L₂.deg (other t) = _
    rw [show L₂.deg (other t) = L₁.deg (num₂ (num₂.symm ⟨_, hfar t⟩)).1 from hdo₂ _, hfv, hdo₁]
    simp
  · exact (isValueData_map_iff V (L₂.data c N hN) e heB heB').trans (hv₂.trans hv₁)
  · obtain ⟨f, f₁, hf, hf₁, h₁f⟩ := hm₁ hv n
    obtain ⟨f₁', f₂, hf₁', hf₂, h₂f⟩ := hm₂ (hv₁.2 hv) n
    rw [one_smul] at h₁f
    rw [hf₁'.eq Z.isGraphTQFT.1 hf₁, h₁f, smul_smul] at h₂f
    rw [show edgesOn ({1, 4} : Finset (Fin 5))ᶜ = ∅ by decide, Finset.prod_empty, one_smul,
      show edgesOn ({1, 4} : Finset (Fin 5)) = {(1, 4)} by decide, Finset.prod_singleton] at h₂f
    refine ⟨f, hf, (TetraSystem.DualData.isGraphMap_map_iff (d := L₂.data c N hN) e heB
      (fun y => heB' _ (BordismB.inEnd_mem_boundary V y))
      (fun y => heB' _ (BordismB.outEnd_mem_boundary V y)) _).2 ?_⟩
    convert hf₂ using 1
    rw [h₂f, Fin.prod_univ_four]
    show (_ : k) • f = _ • f
    congr 1
    simp only [Fin.castSucc_zero, Fin.reduceCastSucc]
    ring

end DefectTQFT.SurgeryHQFT

end
