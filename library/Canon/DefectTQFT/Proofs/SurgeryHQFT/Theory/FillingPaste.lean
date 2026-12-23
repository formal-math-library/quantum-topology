/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.PasteCover
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.LabellingPaste
import Canon.Lemmas.Triangulation.Amalgam

/-!
# The systems of amalgamated fillings

The system of a filling amalgamated from two fillings is the pasting of their systems, counted in
another order, and its labelling is the pasted labelling.

## Main results

* `DefectTQFT.SurgeryHQFT.Labelling.agreeAcross_of_isReindex`: labellings of the pieces of a
  labelled system agree across the seam.
* `DefectTQFT.SurgeryHQFT.Labelling.figure_data_eq`: equal degrees give equal figures.
* `DefectTQFT.SurgeryHQFT.exists_paste_fillingSystem`: amalgamated fillings paste.
-/

open CategoryTheory MonoidalCategory TensorCat AlgebraicTopology HQFT HQFT.StateSum DGGPR
open Set Function
open scoped Manifold ContDiff

universe w' v u v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {G : Type w'} [Group G]

section Labels

variable {W W₁ W₂ : Type} [TopologicalSpace W] [TopologicalSpace W₁] [TopologicalSpace W₂]
  {B : Set W} {B₁ : Set W₁} {B₂ : Set W₂} {T : TetraSystem W B} {T₁ : TetraSystem W₁ B₁}
  {T₂ : TetraSystem W₂ B₂} {j₁ : C(W₁, W)} {j₂ : C(W₂, W)}

/-- Labellings of the pieces of a labelled system agree across the seam. -/
theorem Labelling.agreeAcross_of_isReindex (h : TetraSystem.CanPaste T₁ T₂ j₁ j₂ B)
    {σ : Fin h.paste.card ≃ Fin T.card} (hσ : TetraSystem.IsReindex h.paste T σ)
    (L : Labelling G T) (L₁ : Labelling G T₁) (L₂ : Labelling G T₂)
    (e₁ : ∀ t, L.deg (σ (Fin.castAdd T₂.card t)) = L₁.deg t)
    (e₂ : ∀ t, L.deg (σ (Fin.natAdd T₁.card t)) = L₂.deg t) : L₁.AgreeAcross L₂ j₁ j₂ :=
  fun a b hab i l hil => by
    have hm : h.paste.mate (TetraSystem.CanPaste.left T₁ T₂ a) =
        some (TetraSystem.CanPaste.right T₁ T₂ b) :=
      (h.pasteMate_left a _).2 (Or.inr ⟨b, hab, rfl⟩)
    have hT := (hσ.mate_map _).trans (congrArg (Option.map fun c => (σ c.1, c.2)) hm)
    have key := L.agree _ _ hT i l hil
    rw [← e₁, ← e₂]
    exact key

variable {L₁ : Labelling G T₁} {L₂ : Labelling G T₂}

/-- The degrees of a labelled system made of two labelled pieces are the pasted degrees. -/
theorem Labelling.deg_reindex_paste (h : TetraSystem.CanPaste T₁ T₂ j₁ j₂ B)
    {σ : Fin h.paste.card ≃ Fin T.card} (L : Labelling G T) (hL : L₁.AgreeAcross L₂ j₁ j₂)
    (e₁ : ∀ t, L.deg (σ (Fin.castAdd T₂.card t)) = L₁.deg t)
    (e₂ : ∀ t, L.deg (σ (Fin.natAdd T₁.card t)) = L₂.deg t) (t : Fin h.paste.card) :
    L.deg (σ t) = (L₁.paste h L₂ hL).deg t := by
  induction t using Fin.addCases with
  | left t => exact (e₁ t).trans (Fin.addCases_left (motive := fun _ => Fin 4 → Fin 4 → G) t).symm
  | right t =>
    exact (e₂ t).trans (Fin.addCases_right (motive := fun _ => Fin 4 → Fin 4 → G) t).symm

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] {γ : Grading G C}
  (c : ∀ g, (γ.component g).FullSubcategory) [PivotalCategoryB C] (N : NeutralBraiding C)
  (hN : ∀ {Y : C}, γ.component 1 Y → N.mem Y)

/-- Labellings with the same degrees colour the faces of reindexed systems alike. -/
theorem Labelling.obj_data_eq {T' : TetraSystem W B} {σ : Fin T.card ≃ Fin T'.card}
    {L : Labelling G T} {L' : Labelling G T'} (e : ∀ t, L'.deg (σ t) = L.deg t)
    (a : Fin T.card × Fin 4) : (L'.data c N hN).obj (σ a.1, a.2) = (L.data c N hN).obj a := by
  simp only [Labelling.data, faceColour]
  exact triangleColour_congr c (by rw [e]) (by rw [e]) (by rw [e]) _ _

/-- Labellings with the same degrees have the same coupons on reindexed systems. -/
theorem Labelling.coupon_data_eq {T' : TetraSystem W B} {σ : Fin T.card ≃ Fin T'.card}
    (hσ : TetraSystem.IsReindex T T' σ) {L : Labelling G T} {L' : Labelling G T'}
    (e : ∀ t, L'.deg (σ t) = L.deg t) (t : Fin T.card) :
    Arrow.mk ((L'.data c N hN).coupon (σ t)) = Arrow.mk ((L.data c N hN).coupon t) :=
  arrow_tetraCoupon_congr c N hN (hg := L'.trans _) (hg' := L.trans t) (e t) (hσ t).2

end Labels

section Figure

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] {γ : Grading G C}
  (c : ∀ g, (γ.component g).FullSubcategory) [PivotalCategoryB C] (N : NeutralBraiding C)
  (hN : ∀ {Y : C}, γ.component 1 Y → N.mem Y) [RightRigidCategory (γ.component 1).FullSubcategory]
  {S S' : DecoratedSurface (γ.component 1).FullSubcategory}
  {V : BordismB S.surface S'.surface}
  {T T' : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
  {σ : Fin T.card ≃ Fin T'.card}

/-- **Equal degrees give equal figures** on systems counted in different orders. -/
theorem Labelling.figure_data_eq (hσ : TetraSystem.IsReindex T T' σ) {L : Labelling G T}
    {L' : Labelling G T'} (e : ∀ t, L'.deg (σ t) = L.deg t) (hT : T.IsRegular)
    (hd : (L.data c N hN).MarksMatch) :
    ((L'.data c N hN).ribbons (hσ.isRegular hT)
        (hσ.marksMatch (Labelling.obj_data_eq c N hN e) hd)).figure =
      ((L.data c N hN).ribbons hT hd).figure :=
  hσ.figure_eq (Labelling.obj_data_eq c N hN e) (Labelling.coupon_data_eq c N hN hσ e) _ _ _ _

end Figure

section Filling

variable {X : Type v'} [TopologicalSpace X] {x : X} (φ : FundamentalGroup.Concat X x ≃* G)
  {W₀ W₁ W : XCobordism.{0} X x 2} {a : Mark x W₀.xBase₀} {b : Mark x W₀.xBase₁}
  {c : Mark x W₁.xBase₀} {d : Mark x W₁.xBase₁} {a' : Mark x W.xBase₀} {d' : Mark x W.xBase₁}
  {M : ℕ}

/-- The image of a tetrahedron under a monotone map of the vertices. -/
theorem exists_image_tetrahedron {A A' : Type*} [TopologicalSpace A] [TopologicalSpace A']
    {T : TriangulationB A} {T' : TriangulationB A'} {g : Fin T.numVertices → Fin T'.numVertices}
    (hg : StrictMono g) (hmem : ∀ s ∈ T.faces, s.image g ∈ T'.faces) (s : T.Simplex 3) :
    ∃ s' : T'.Simplex 3, s'.1 = s.1.image g ∧ ∀ l, s'.vertex l = g (s.vertex l) := by
  refine ⟨⟨s.1.image g, hmem _ s.2.1,
    by rw [Finset.card_image_of_injective _ hg.injective, s.2.2]⟩, rfl, fun l => ?_⟩
  exact (congrFun (Finset.orderEmbOfFin_unique _
    (fun l => Finset.mem_image_of_mem g (Finset.orderEmbOfFin_mem _ _ l))
    (hg.comp s.vertex.strictMono)) l).symm

/-- **Amalgamated fillings paste.**  The system of an amalgamated filling with the signs and
degrees of its pieces is their pasted system, counted in another order, with the pasted
degrees. -/
theorem exists_paste_fillingSystem {F₀ : Filling W₀ a b} {F₁ : Filling W₁ c d}
    {F : Filling W a' d'} {i : Fin M → Fin F₀.T.numVertices} {k : Fin M → Fin F₁.T.numVertices}
    {g₀ : Fin F₀.T.numVertices → Fin F.T.numVertices}
    {g₁ : Fin F₁.T.numVertices → Fin F.T.numVertices} (j₀ : C(W₀.W, W.W)) (j₁ : C(W₁.W, W.W))
    (hA : TriangulationB.IsAmalgam F.T j₀ j₁ i k g₀ g₁) (hj₀ : Injective j₀) (hj₁ : Injective j₁)
    (meet : ∀ p q, j₀ p = j₁ q → p ∈ (𝓡∂ 3).boundary W₀.W ∧ q ∈ (𝓡∂ 3).boundary W₁.W ∧
      j₀ p ∉ (𝓡∂ 3).boundary W.W)
    (mem₀ : ∀ p, j₀ p ∈ (𝓡∂ 3).boundary W.W → p ∈ (𝓡∂ 3).boundary W₀.W)
    (mem₁ : ∀ q, j₁ q ∈ (𝓡∂ 3).boundary W.W → q ∈ (𝓡∂ 3).boundary W₁.W)
    (hs₀ : ∀ s s', (s' : F.T.Simplex 3).1 = (s : F₀.T.Simplex 3).1.image g₀ →
      F.sign s' = F₀.sign s)
    (hs₁ : ∀ s s', (s' : F.T.Simplex 3).1 = (s : F₁.T.Simplex 3).1.image g₁ →
      F.sign s' = F₁.sign s)
    (hd₀ : ∀ u v, {u, v} ∈ F₀.T.faces → F.deg φ (g₀ u) (g₀ v) = F₀.deg φ u v)
    (hd₁ : ∀ u v, {u, v} ∈ F₁.T.faces → F.deg φ (g₁ u) (g₁ v) = F₁.deg φ u v) :
    ∃ (h : TetraSystem.CanPaste (fillingSystem F₀) (fillingSystem F₁) j₀ j₁
        ((𝓡∂ 3).boundary W.W))
      (hL : (fillingLabelling φ F₀).AgreeAcross (fillingLabelling φ F₁) j₀ j₁)
      (σ : Fin h.paste.card ≃ Fin (fillingSystem F).card),
      TetraSystem.IsReindex h.paste (fillingSystem F) σ ∧ ∀ t, (fillingLabelling φ F).deg (σ t) =
        ((fillingLabelling φ F₀).paste h (fillingLabelling φ F₁) hL).deg t := by
  choose im₀ him₀ hv₀ using exists_image_tetrahedron hA.strictMono₀ hA.mem₀
  choose im₁ him₁ hv₁ using exists_image_tetrahedron hA.strictMono₁ hA.mem₁
  let m : Fin (fillingSystem F₀).card ⊕ Fin (fillingSystem F₁).card → F.T.Simplex 3 :=
    Sum.elim (fun t => im₀ (fillingTet F₀ t)) fun t => im₁ (fillingTet F₁ t)
  have hc₀ : ∀ t, (m (.inl t)).toSingular = j₀.comp ((fillingSystem F₀).cell t) := fun t =>
    ContinuousMap.ext (TriangulationB.toSingular_eq_comp hA.strictMono₀ hA.apply₀ _ _ (him₀ _))
  have hc₁ : ∀ t, (m (.inr t)).toSingular = j₁.comp ((fillingSystem F₁).cell t) := fun t =>
    ContinuousMap.ext (TriangulationB.toSingular_eq_comp hA.strictMono₁ hA.apply₁ _ _ (him₁ _))
  have hcross : ∀ t t', m (.inl t) ≠ m (.inr t') := fun t t' e => by
    have hy : (Finset.univ.filter fun l => TetraSystem.centre l = 0).card ≤ 1 :=
      Finset.card_le_one.2 fun l hl =>
        absurd (show ((1 : ℝ) / 4) = 0 from (Finset.mem_filter.1 hl).2) (by norm_num)
    have hp : j₀ ((fillingSystem F₀).cell t TetraSystem.centre) =
        j₁ ((fillingSystem F₁).cell t' TetraSystem.centre) := by
      rw [← ContinuousMap.comp_apply, ← hc₀, e, hc₁, ContinuousMap.comp_apply]
    obtain ⟨l, hl, -⟩ := ((fillingSystem F₀).mem_boundary t _ hy).1 (meet _ _ hp).1
    exact absurd (show ((1 : ℝ) / 4) = 0 from hl) (by norm_num)
  have hm : Bijective m := by
    refine ⟨?_, fun s => ?_⟩
    · rintro (t | t) (t' | t') e
      · exact congrArg _ ((Fintype.equivFin _).symm.injective (Subtype.ext
          (Finset.image_injective hA.strictMono₀.injective
            ((him₀ _).symm.trans ((congrArg Subtype.val e).trans (him₀ _))))))
      · exact absurd e (hcross t t')
      · exact absurd e.symm (hcross t' t)
      · exact congrArg _ ((Fintype.equivFin _).symm.injective (Subtype.ext
          (Finset.image_injective hA.strictMono₁.injective
            ((him₁ _).symm.trans ((congrArg Subtype.val e).trans (him₁ _))))))
    · rcases hA.exists_mem _ s.2.1 with ⟨r, hr, e⟩ | ⟨r, hr, e⟩
      · have hr4 : r.card = 3 + 1 := by
          rw [← Finset.card_image_of_injective _ hA.strictMono₀.injective, e, s.2.2]
        refine ⟨.inl (Fintype.equivFin _ ⟨r, hr, hr4⟩), Subtype.ext ?_⟩
        refine ((him₀ _).trans ?_)
        refine (congrArg (fun z : F₀.T.Simplex 3 => z.1.image g₀)
          ((Fintype.equivFin (F₀.T.Simplex 3)).symm_apply_apply ⟨r, hr, hr4⟩)).trans e
      · have hr4 : r.card = 3 + 1 := by
          rw [← Finset.card_image_of_injective _ hA.strictMono₁.injective, e, s.2.2]
        refine ⟨.inr (Fintype.equivFin _ ⟨r, hr, hr4⟩), Subtype.ext ?_⟩
        refine ((him₁ _).trans ?_)
        refine (congrArg (fun z : F₁.T.Simplex 3 => z.1.image g₁)
          ((Fintype.equivFin (F₁.T.Simplex 3)).symm_apply_apply ⟨r, hr, hr4⟩)).trans e
  let τ : Fin (fillingSystem F₀).card ⊕ Fin (fillingSystem F₁).card ≃
      Fin (fillingSystem F).card :=
    (Equiv.ofBijective m hm).trans (Fintype.equivFin (F.T.Simplex 3))
  have hτ : ∀ z, fillingTet F (τ z) = m z := fun z =>
    (Fintype.equivFin (F.T.Simplex 3)).symm_apply_apply _
  obtain ⟨h, hσ⟩ := TetraSystem.exists_canPaste_isReindex (T := fillingSystem F)
    (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)) hj₀ hj₁ meet mem₀ mem₁ τ
    (fun t => by rw [fillingSystem_cell, hτ, hc₀]) (fun t => by rw [fillingSystem_cell, hτ, hc₁])
    (fun t => by
      rw [fillingSystem_positive, fillingSystem_positive, hτ]
      exact congrArg (· == -1) (hs₀ _ _ (him₀ _)))
    (fun t => by
      rw [fillingSystem_positive, fillingSystem_positive, hτ]
      exact congrArg (· == -1) (hs₁ _ _ (him₁ _)))
  have e₀ : ∀ t, (fillingLabelling φ F).deg
      ((finSumFinEquiv.symm.trans τ) (Fin.castAdd _ t)) = (fillingLabelling φ F₀).deg t :=
    fun t => funext fun l => funext fun l' => by
      show F.deg φ _ _ = F₀.deg φ _ _
      rw [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, hτ]
      show F.deg φ ((im₀ _).vertex l') ((im₀ _).vertex l) = _
      rw [hv₀, hv₀, hd₀ _ _ (pair_vertex_mem_faces F₀ _ _ _)]
  have e₁ : ∀ t, (fillingLabelling φ F).deg
      ((finSumFinEquiv.symm.trans τ) (Fin.natAdd _ t)) = (fillingLabelling φ F₁).deg t :=
    fun t => funext fun l => funext fun l' => by
      show F.deg φ _ _ = F₁.deg φ _ _
      rw [Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, hτ]
      show F.deg φ ((im₁ _).vertex l') ((im₁ _).vertex l) = _
      rw [hv₁, hv₁, hd₁ _ _ (pair_vertex_mem_faces F₁ _ _ _)]
  have hL := Labelling.agreeAcross_of_isReindex h hσ _ _ _ e₀ e₁
  exact ⟨h, hL, _, hσ, Labelling.deg_reindex_paste h _ hL e₀ e₁⟩

end Filling

end DefectTQFT.SurgeryHQFT

end
