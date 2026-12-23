/-
Invariance of the value under bistellar moves from model balls on five ordered vertices.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.Invariance
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.MoveEdges
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.MoveValue

/-!
# Balls of bistellar moves

A ball of a move has on its two sides the faces of the simplex on five ordered vertices opposite a
set of places and opposite the other places, signs that alternate and are opposite on the two
sides, the data of flat degrees on the five vertices, and drawings in the ratio of the products
over the edges of the two stars.  A move whose pattern has such balls keeps the value.

## Main definitions

* `DefectTQFT.SurgeryHQFT.edgesOn`: the edges that contain a set of places.
* `DefectTQFT.SurgeryHQFT.HasMoveBall`: the existence of the ball of a pattern.

## Main results

* `DefectTQFT.SurgeryHQFT.HasMoveBall.compl`: the ball read backwards.
* `DefectTQFT.SurgeryHQFT.triangulationValue_move_of_hasMoveBall`: the invariance.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set
open StateSum (IsFlatOn)
open DefectTQFT.Away (Agree)
open Canon.Stellar (push)
open scoped Manifold ContDiff

universe w' v

noncomputable section

namespace DefectTQFT

namespace ModelBall

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] {ι κ : Type} {n : ℕ}

/-- A ball with its systems counted by another family. -/
def reindex (M : ModelBall C ι n) (f : κ → ι) : ModelBall C κ n where
  space := M.space
  isCompact_space := M.isCompact_space
  system i := M.system (f i)
  outer i := M.outer (f i)
  outer_injective i := M.outer_injective (f i)
  mate_eq_none_iff i := M.mate_eq_none_iff (f i)
  cell_outer i i' := M.cell_outer (f i) (f i')
  germ_outer i i' := M.germ_outer (f i) (f i')
  outgoing_outer i i' := M.outgoing_outer (f i) (f i')
  isInnerRegular i := M.isInnerRegular (f i)
  data i := M.data (f i)
  obj_outer i i' := M.obj_outer (f i) (f i')
  bottom := M.bottom
  top := M.top
  isCentred_bottom := M.isCentred_bottom
  isCentred_top := M.isCentred_top
  drawing i := M.drawing (f i)
  drawing_upright i := M.drawing_upright (f i)
  chart := M.chart
  domain := M.domain
  isSpaceChart := M.isSpaceChart
  column_subset := M.column_subset
  mapsTo_chart := M.mapsTo_chart
  rest := M.rest
  rest_strands := M.rest_strands
  rest_coupons := M.rest_coupons
  figure_eq i := M.figure_eq (f i)

/-- Five coordinates of a ball are coordinates of it counted by another family. -/
theorem FiveCoordinates.reindex {M : ModelBall C ι n}
    {missing : ∀ i, Fin (M.system i).card ↪ Fin 5} (h : M.FiveCoordinates missing) (f : κ → ι) :
    (M.reindex f).FiveCoordinates fun i => missing (f i) :=
  ⟨fun i => h.cell_eq_iff (f i), fun i i' => h.point_eq_of_frontier (f i) (f i'),
    fun i => h.mem_frontier_iff (f i)⟩

end ModelBall

namespace SurgeryHQFT

/-- The edges of the simplex on five places that contain all places of `P`. -/
def edgesOn (P : Finset (Fin 5)) : Finset (Fin 5 × Fin 5) :=
  Finset.univ.filter fun x => x.1 < x.2 ∧ P ⊆ {x.1, x.2}

variable {k : Type v} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {A : Type (v + 1)}
  [Category.{v} A] [Preadditive A] [MonoidalCategory A] [MonoidalPreadditive A]
  [RightRigidCategory A] [PivotalCategoryB A] [Linear k A] [MonoidalLinear k A] {γ : Grading G A}
  [BraidedCategory (γ.component 1).FullSubcategory]
  [RigidCategory (γ.component 1).FullSubcategory]
  (c : ∀ g, (γ.component g).FullSubcategory) (N : NeutralBraiding A)
  (hN : ∀ {Y : A}, γ.component 1 Y → N.mem Y)
  {θ : 𝟭 (γ.component 1).FullSubcategory ≅ 𝟭 _} (hθ : TensorCat.IsModular k θ)

variable (k) in
/-- **A pattern of a move has a ball**: in the first system the tetrahedra miss the places in
`P`, in the second the others; the signs alternate with the missing place, beginning with `σ`;
colours and coupons are those of the degrees `g`; the drawings are in the ratio of the products
over the edges that contain `P` and over those that contain the others. -/
def HasMoveBall (σ : Bool) (P : Finset (Fin 5)) (g : Fin 5 → Fin 5 → G)
    (hg : ∀ a b d, a < b → b < d → g a d = g a b * g b d) : Prop :=
  ∃ (l : ℕ) (B : ModelBall (γ.component 1).FullSubcategory Bool l)
    (miss : ∀ i, Fin (B.system i).card ↪ Fin 5),
    B.FiveCoordinates miss ∧ range (miss false) = (P : Set (Fin 5)) ∧
    range (miss true) = (P : Set (Fin 5))ᶜ ∧
    (∀ i t, (B.system i).positive t =
      xor σ (bif i then decide (Odd (miss i t : ℕ)) else decide (Even (miss i t : ℕ)))) ∧
    (∀ i t j, (B.data i).obj (t, j) = faceColour c
      (fun a b => g ((miss i t).succAbove a) ((miss i t).succAbove b))
      (fun _ _ _ hab hbd => hg _ _ _ (Fin.strictMono_succAbove _ hab)
        (Fin.strictMono_succAbove _ hbd)) j) ∧
    (∀ i t, Arrow.mk ((B.data i).coupon t) = Arrow.mk (tetraCoupon c N hN
      (fun a b => g ((miss i t).succAbove a) ((miss i t).succAbove b))
      (fun _ _ _ hab hbd => hg _ _ _ (Fin.strictMono_succAbove _ hab)
        (Fin.strictMono_succAbove _ hbd)) ((B.system i).positive t))) ∧
    (∏ x ∈ edgesOn Pᶜ, colourDim (k := k) c (g x.1 x.2)) •
        (B.drawing true).presentedVal hθ.1.2 B.isCentred_bottom B.isCentred_top =
      (∏ x ∈ edgesOn P, colourDim (k := k) c (g x.1 x.2)) •
        (B.drawing false).presentedVal hθ.1.2 B.isCentred_bottom B.isCentred_top

variable {c N hN hθ}

omit [IsAlgClosed k] [MonoidalLinear k A] in
/-- **The ball of a move read backwards** is that of the opposite pattern. -/
theorem HasMoveBall.compl {σ : Bool} {P : Finset (Fin 5)} {g : Fin 5 → Fin 5 → G} {hg}
    (h : HasMoveBall k c N hN hθ σ P g hg) : HasMoveBall k c N hN hθ (!σ) Pᶜ g hg := by
  obtain ⟨l, B, miss, hB, h₀, h₁, hpos, hobj, hcoupon, hrel⟩ := h
  refine ⟨l, B.reindex not, fun i => miss (!i), hB.reindex not, ?_, ?_, fun i t => ?_,
    fun i t => hobj (!i) t, fun i t => hcoupon (!i) t, ?_⟩
  · simp only [Finset.coe_compl]
    exact h₁
  · simp only [Finset.coe_compl, compl_compl]
    exact h₀
  · refine (hpos (!i) t).trans ?_
    cases i <;> cases σ <;> simp [← Nat.not_even_iff_odd] <;> rfl
  · rw [compl_compl]
    exact hrel.symm

variable {S S' : DecoratedSurface (γ.component 1).FullSubcategory}
  {V : BordismB S.surface S'.surface}

/-- **A move whose pattern has balls keeps the value.**  The five vertices are listed by `v` in
their order in both triangulations. -/
theorem triangulationValue_move_of_hasMoveBall {D₀ : k} (Z : RTTheory k θ D₀)
    (hD₀ : D₀ ^ 2 = TensorCat.premodularDim k θ) (hdim : ∀ g, colourDim (k := k) c g ≠ 0)
    {p q : NamedTriangulation V.carrier ℕ} {A₀ Q : Finset ℕ}
    {v : Fin 5 ↪ ℕ} (hv : A₀ ∪ Q = Finset.univ.map v)
    (hop : ∀ i j a b, p.name i = v a → p.name j = v b → a < b → i < j)
    (hoq : ∀ i j a b, q.name i = v a → q.name j = v b → a < b → i < j)
    (hball : ∀ (σ : Bool) (g : Fin 5 → Fin 5 → G) hg (P : Finset (Fin 5)), P.map v = Q →
      HasMoveBall k c N hN hθ σ P g hg)
    {ε : p.T.Simplex 3 → ℤˣ} {ε' : q.T.Simplex 3 → ℤˣ} {D D' : ℕ → ℕ → G}
    (hex : p.IsExchangeOf q A₀ Q) (hadm : Pachner.IsAdmissible (some 4) p.faces A₀ Q)
    (hbd : ∀ z, (∀ a ∈ A₀, p.coord z a ≠ 0) →
      p.T.toHomeomorph z ∉ (𝓡∂ (2 + 1)).boundary V.carrier)
    (hε : Manifold.IsFundamentalCycle V.orientation (p.T.signedChain ε))
    (hε' : Manifold.IsFundamentalCycle V.orientation (q.T.signedChain ε'))
    (hag : Agree A₀ Q (push p.name (signedTuples p.T ε)) (push q.name (signedTuples q.T ε')))
    (hD : ∀ s ∈ p.faces, IsFlatOn D (s : Set ℕ)) (hD' : ∀ s ∈ q.faces, IsFlatOn D' (s : Set ℕ))
    (hage : ∀ a b, {a, b} ∈ p.faces → {a, b} ∈ q.faces → D' a b = D a b) (n : ℤ) :
    triangulationValue c N hN V Z.map n q.T ε' (q.degrees D') =
      triangulationValue c N hN V Z.map n p.T ε (p.degrees D) := by
  classical
  obtain ⟨σ, hsp, hsq⟩ := hex.exists_star_signs hadm hbd hε hε' hv
  have hK := p.isFiniteComplex_faces
  have hcard := (hadm 4 rfl).1
  -- small sets of vertices of the move are faces of one side
  have hsmall : ∀ t : Finset ℕ, t ⊆ A₀ ∪ Q → t.card ≤ 3 → t ∈ p.faces ∨ t ∈ q.faces := by
    intro t ht ht3
    by_cases hA : A₀ ⊆ t
    · refine Or.inl ?_
      rw [← Finset.union_sdiff_of_subset hA]
      refine hex.exchange.union_mem _ Finset.disjoint_sdiff (fun hQ => ?_) ?_
      · have h2 := Finset.card_le_card hQ
        rw [Finset.card_sdiff_of_subset hA] at h2
        have := Finset.card_le_card hA
        omega
      · rw [Finset.union_eq_left.2 fun x hx => ?_]
        · exact hex.exchange.mem
        · exact (Finset.mem_union.1 (ht (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hx).1).1)).resolve_right
            (Finset.mem_sdiff.1 hx).2
    · refine Or.inr ?_
      rw [hex.faces_eq]
      refine ⟨hA, Or.inr ?_⟩
      rw [Finset.union_eq_left.2 fun x hx =>
        (Finset.mem_union.1 (ht (Finset.mem_sdiff.1 hx).1)).resolve_right (Finset.mem_sdiff.1 hx).2]
      exact hex.exchange.mem
  let g : Fin 5 → Fin 5 → G := fun a b =>
    if ({v b, v a} : Finset ℕ) ∈ p.faces then D (v b) (v a) else D' (v b) (v a)
  have hgq' : ∀ a b, ({v b, v a} : Finset ℕ) ∈ q.faces → g a b = D' (v b) (v a) := fun a b h => by
    by_cases h' : ({v b, v a} : Finset ℕ) ∈ p.faces
    · simp only [g, if_pos h', hage _ _ h' h]
    · simp only [g, if_neg h']
  have hg : ∀ a b d, a < b → b < d → g a d = g a b * g b d := fun a b d _ _ => by
    have hpair : ∀ {K : Set (Finset ℕ)} {x y}, Pachner.IsFiniteComplex K →
        ({v a, v b, v d} : Finset ℕ) ∈ K → x ∈ ({v a, v b, v d} : Finset ℕ) →
        y ∈ ({v a, v b, v d} : Finset ℕ) → ({x, y} : Finset ℕ) ∈ K := fun hK hm hx hy =>
      hK.mem_of_subset hm (Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy))
    rcases hsmall {v a, v b, v d} (by rw [hv]; simp [Finset.insert_subset_iff]) Finset.card_le_three
      with hm | hm
    · have := hD _ hm (v d) (by simp) (v b) (by simp) (v a) (by simp)
      simpa only [g, if_pos (hpair hK hm (x := v d) (y := v a) (by simp) (by simp)),
        if_pos (hpair hK hm (x := v b) (y := v a) (by simp) (by simp)),
        if_pos (hpair hK hm (x := v d) (y := v b) (by simp) (by simp))] using this
    · have := hD' _ hm (v d) (by simp) (v b) (by simp) (v a) (by simp)
      rw [hgq' _ _ (hpair q.isFiniteComplex_faces hm (x := v d) (y := v a) (by simp) (by simp)),
        hgq' _ _ (hpair q.isFiniteComplex_faces hm (x := v b) (y := v a) (by simp) (by simp)),
        hgq' _ _ (hpair q.isFiniteComplex_faces hm (x := v d) (y := v b) (by simp) (by simp))]
      exact this
  set P := Finset.univ.filter fun i => v i ∈ Q with hPdef
  have hPc : ∀ i, i ∈ Pᶜ ↔ v i ∈ A₀ := fun i => by
    have hi : v i ∈ A₀ ∪ Q := hv ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _)
    simp only [Finset.mem_compl, hPdef, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(Finset.mem_union.1 hi).resolve_right, fun h h' =>
      Finset.disjoint_left.1 hex.exchange.disjoint h h'⟩
  have hPmap : P.map v = Q := by
    ext x
    simp only [Finset.mem_map, hPdef, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hx => ?_⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 (hv ▸ Finset.mem_union_right A₀ hx)
    exact ⟨i, hx, rfl⟩
  obtain ⟨l, B, miss, hB, h₀, h₁, hpos, hobj, hcoupon, hrel⟩ :=
    hball σ g hg P hPmap
  have hQ : ∀ i, i ∈ range (miss false) ↔ v i ∈ Q := fun i => by
    rw [h₀]
    simp [hPdef]
  have hA : ∀ i, i ∈ range (miss true) ↔ v i ∈ A₀ := fun i => by
    rw [h₁, ← Finset.coe_compl]
    exact hPc i
  have hedges : ∀ {R : Finset ℕ} {P' : Finset (Fin 5)}, P'.map v = R →
      pairsOn v R = edgesOn P' := fun {R P'} hR => by
    refine Finset.filter_congr fun x _ => and_congr_right fun _ => ?_
    rw [← hR, show ({v x.1, v x.2} : Finset ℕ) = ({x.1, x.2} : Finset (Fin 5)).map v by simp,
      Finset.map_subset_map]
  have hAmap : Pᶜ.map v = A₀ := by
    ext x
    simp only [Finset.mem_map]
    refine ⟨fun ⟨i, hi, h⟩ => h ▸ (hPc i).1 hi, fun hx => ?_⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 (hv ▸ Finset.mem_union_left Q hx)
    exact ⟨i, (hPc i).2 hx, rfl⟩
  have hgp : ∀ i j a b, p.name i = v a → p.name j = v b → {i, j} ∈ p.T.faces → a < b →
      p.degrees D j i = g a b := fun i j a b hi hj hm _ => by
    have : ({v b, v a} : Finset ℕ) ∈ p.faces :=
      ⟨{i, j}, Or.inr hm, by simp [Finset.pair_comm, hi, hj]⟩
    simp only [g, if_pos this, NamedTriangulation.degrees, hi, hj]
  have hgq : ∀ i j a b, q.name i = v a → q.name j = v b → {i, j} ∈ q.T.faces → a < b →
      q.degrees D' j i = g a b := fun i j a b hi hj hm _ => by
    rw [hgq' a b ⟨{i, j}, Or.inr hm, by simp [Finset.pair_comm, hi, hj]⟩,
      NamedTriangulation.degrees, hi, hj]
  have hflat : ∀ (u : NamedTriangulation V.carrier ℕ) (E : ℕ → ℕ → G),
      (∀ s ∈ u.faces, IsFlatOn E (s : Set ℕ)) →
      ∀ s ∈ u.T.faces, IsFlatOn (u.degrees E) (s : Set _) := fun u E hE s hs a ha b hb d hd =>
    hE (s.image u.name) ⟨s, Or.inr hs, rfl⟩ _ (Finset.mem_image_of_mem _ ha) _
      (Finset.mem_image_of_mem _ hb) _ (Finset.mem_image_of_mem _ hd)
  have hcommon : ∀ i j i' j', p.name i = q.name i' → p.name j = q.name j' →
      {i, j} ∈ p.T.faces → {i', j'} ∈ q.T.faces → q.degrees D' i' j' = p.degrees D i j :=
    fun i j i' j' hi hj hm hm' => by
      simp only [NamedTriangulation.degrees, hi, hj]
      exact hage _ _ ⟨{i, j}, Or.inr hm, by simp [hi, hj]⟩ ⟨{i', j'}, Or.inr hm', by simp⟩
  have hne : ∀ R, (∏ x ∈ edgesOn R, colourDim (k := k) c (g x.1 x.2)) ≠ 0 := fun R =>
    Finset.prod_ne_zero_iff.2 fun x _ => hdim _
  have hedge := edgeProduct_exchange (colourDim (k := k) c) hex hadm hcommon hv hop hoq hgp hgq
  rw [hedges hAmap, hedges hPmap] at hedge
  refine triangulationValue_move c N hN hB Z hθ hD₀ hex hadm hbd hε hε' (hflat p D hD)
    (hflat q D' hD') hcommon hag hv hQ hA hop hoq
    (fun s t hs => (hsp s _ hs).trans (hpos false t).symm)
    (fun s t hs => (hsq s _ hs).trans (hpos true t).symm) hgp hgq
    (fun i t _ _ _ hab hbd => hg _ _ _ (Fin.strictMono_succAbove _ hab)
      (Fin.strictMono_succAbove _ hbd)) hobj hcoupon
    (mul_ne_zero (inv_ne_zero (hne Pᶜ)) (hne P))
    (by rw [← smul_smul, ← hrel, smul_smul, inv_mul_cancel₀ (hne Pᶜ), one_smul]) ?_ n
  rw [mul_assoc, mul_comm (∏ x ∈ edgesOn P, colourDim (k := k) c (g x.1 x.2)), ← hedge,
    mul_comm (edgeProduct _ q.T _), ← mul_assoc, inv_mul_cancel₀ (hne Pᶜ), one_mul]

end SurgeryHQFT

end DefectTQFT

end
