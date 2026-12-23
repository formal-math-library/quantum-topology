import Canon.Bridge.Proofs.HigherBord.Embedded.PulledClass

/-!
# Bordisms embedded onto the slab between the midpoints of the intervals of an element

A bordism is embedded onto the part of an element between the midpoints of its two intervals, its
ends being manifolds embedded there. If the two midpoints agree the bordism is empty, and its class
is that of the element.

## Main definitions

* `Canon.Bordism.IsSlabEmbedding`: such embeddings.

## Main results

* `Canon.Bordism.IsSlabEmbedding.bordismFunctor_map_comp_midIso_of_eq`: equal midpoints.
-/

open CategoryTheory Simplicial Opposite Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

open Canon.Manifold (halfLineCoord halfLineMk halfLineCoord_mk halfLineCoord_zero)
open SimplicialSpace.HomotopyCategory (imageEdge)

attribute [local instance] kanComplex_segalSpaces_pBordOfDim

variable {d : ℕ} {M N : ClosedManifold d} {W : UnorientedBordism M N}
  {v : BordismFamilyOfDim (d + 1) 1 1 (stepIndex ⦋1⦌) (⦋0⦌ : SimplexCategory).len}
  {e₀ : M.carrier → ℕ → ℝ} {e₁ : N.carrier → ℕ → ℝ} {ι : W.carrier → (ℕ → ℝ) × ℝ}

variable (v W e₀ e₁ ι) in
/-- `ι` embeds the bordism `W` onto the part of the element `v` between the midpoints of its two
intervals, with the ends embedded by `e₀` and `e₁` at these times. -/
structure IsSlabEmbedding : Prop where
  /-- It lies in some `ℝ^R × ℝ`, smoothly and with injective differential. -/
  exists_immersed : ∃ R, IsImmersedIn W R ι
  /-- It is injective. -/
  injective : Injective ι
  /-- Its image is the slab. -/
  range_eq : range ι = {q | q.2 ∈ Icc (midOf v 0) (midOf v 1) ∧
    ((q.1, fun _ ↦ q.2), stdSimplex.vertex 0) ∈ v.part 0}
  /-- The incoming end. -/
  apply_in : ∀ x, ι (W.inCollar (x, 0)) = (e₀ x, midOf v 0)
  /-- The outgoing end. -/
  apply_out : ∀ y, ι (W.outCollar (y, 0)) = (e₁ y, midOf v 1)

/-- The first midpoint is not after the second. -/
theorem midOf_zero_le_one : midOf v 0 ≤ midOf v 1 := by
  have h₀ := (v.intervals 0).monotone_lo (stdSimplex.vertex 0) (Fin.zero_le (1 : Fin 2))
  have h₁ := (v.intervals 0).monotone_hi (stdSimplex.vertex 0) (Fin.zero_le (1 : Fin 2))
  unfold midOf
  linarith

/-- The slice of a vertex at the midpoint is that of the element. -/
theorem IsMidSlice.range_eq_midOf {X : ClosedManifold d} {i : Fin 2} {e : X.carrier → ℕ → ℝ}
    (h : IsMidSlice (((segalSpaceOne d).vertexMap ⦋1⦌ i).app (op ⦋0⦌) v) X e) :
    range e = {a | ((a, fun _ ↦ midOf v i), stdSimplex.vertex 0) ∈ v.part 0} := by
  rw [h.2, midTime_vertexMap]
  refine Set.ext fun a ↦ ?_
  have hm := midOf_mem v i
  constructor
  · rintro ⟨-, β, -, hp⟩
    simpa [Subsingleton.elim β 0, TopologicalSimplex.map_id] using hp
  · refine fun hp ↦ ⟨fun a ↦ ?_, 0, rfl, by simpa [TopologicalSimplex.map_id] using hp⟩
    obtain rfl : a = 0 := Subsingleton.elim _ _
    show midOf v i ∈ Ioo ((v.intervals 0).lo i (TopologicalSimplex.map (𝟙 ⦋0⦌) _))
      ((v.intervals 0).hi i (TopologicalSimplex.map (𝟙 ⦋0⦌) _))
    simpa [TopologicalSimplex.map_id, timeParam] using hm

/-- Between equal midpoints only the empty bordism is embedded. -/
theorem IsSlabEmbedding.isEmpty_of_eq (hι : IsSlabEmbedding W v e₀ e₁ ι)
    (h₀ : range e₀ = {a | ((a, fun _ ↦ midOf v 0), stdSimplex.vertex 0) ∈ v.part 0})
    (hc : midOf v 0 = midOf v 1) : IsEmpty M.carrier ∧ IsEmpty W.carrier ∧ IsEmpty N.carrier := by
  have hsur : ∀ w, ∃ x, W.inCollar (x, 0) = w := fun w ↦ by
    obtain ⟨ht, hp⟩ := hι.range_eq.le ⟨w, rfl⟩
    have ht' : (ι w).2 = midOf v 0 := le_antisymm (ht.2.trans_eq hc.symm) ht.1
    rw [ht'] at hp
    obtain ⟨x, hx⟩ := h₀.ge hp
    exact ⟨x, hι.injective ((hι.apply_in x).trans (Prod.ext hx ht'.symm))⟩
  have hM : IsEmpty M.carrier := ⟨fun x ↦ by
    obtain ⟨x', hx⟩ := hsur (W.inCollar (x, halfLineMk 1))
    have := congrArg (fun p : M.Collar ↦ halfLineCoord p.2)
      (W.isOpenEmbedding_inCollar.injective hx)
    simp [halfLineCoord_mk, halfLineCoord_zero] at this⟩
  have hW : IsEmpty W.carrier := ⟨fun w ↦ hM.false (hsur w).choose⟩
  exact ⟨hM, hW, ⟨fun y ↦ hW.false (W.outCollar (y, 0))⟩⟩

variable (hP : (PBordOfDim (d + 1) 1).IsSymmetricMonoidalNFoldSegalSpace)

/-- When the midpoints agree, the class of the bordism is that of the element. -/
theorem IsSlabEmbedding.bordismFunctor_map_comp_midIso_of_eq {M N : UnorientedBord d}
    {W : UnorientedBordism M.manifold N.manifold} {v : ((segalSpaceOne d) _⦋1⦌) _⦋0⦌}
    {e₀ : M.manifold.carrier → ℕ → ℝ} {e₁ : N.manifold.carrier → ℕ → ℝ}
    {ι : W.carrier → (ℕ → ℝ) × ℝ} (hι : IsSlabEmbedding W v e₀ e₁ ι)
    (h₀ : IsMidSlice (((segalSpaceOne d).vertexMap ⦋1⦌ 0).app (op ⦋0⦌) v) M.manifold e₀)
    (h₁ : IsMidSlice (((segalSpaceOne d).vertexMap ⦋1⦌ 1).app (op ⦋0⦌) v) N.manifold e₁)
    (hc : midOf (d := d) v 0 = midOf (d := d) v 1) :
    (bordismFunctor hP).map (UnorientedBord.homMk W) ≫ (midIso hP N _ e₁ h₁).hom =
      (midIso hP M _ e₀ h₀).hom ≫
        imageEdge (hP.isSegalSpace_segalSpaces (SegalGamma.mk 1)) (segalSpaceOneId d) v := by
  let x : BordismFamilyOfDim (d + 1) 1 1 (stepIndex ⦋1⦌) (⦋0⦌ : SimplexCategory).len := v
  obtain ⟨hM, hW, hN⟩ := hι.isEmpty_of_eq h₀.range_eq_midOf hc
  set c := midOf x 0 with hc₀
  set l := (x.intervals 0).lo 0 (stdSimplex.vertex 0)
  set r := (x.intervals 0).hi 0 (stdSimplex.vertex 0)
  have hlr : l < r := (x.intervals 0).lo_lt_hi 0 _
  have hl : l ≤ (x.intervals 0).lo 1 (stdSimplex.vertex 0) :=
    (x.intervals 0).monotone_lo _ (Fin.zero_le (1 : Fin 2))
  have hr : r ≤ (x.intervals 0).hi 1 (stdSimplex.vertex 0) :=
    (x.intervals 0).monotone_hi _ (Fin.zero_le (1 : Fin 2))
  have hc' : c = (l + r) / 2 := rfl
  have hc₁ : c = ((x.intervals 0).lo 1 (stdSimplex.vertex 0) +
      (x.intervals 0).hi 1 (stdSimplex.vertex 0)) / 2 := hc
  set q := (r - l) / 4 with hq
  have hq0 : 0 < q / 2 := by linarith
  have hmono : Monotone ![c - q, c + q] := Fin.monotone_iff_le_succ.2 fun i ↦ by
    fin_cases i
    show c - q ≤ c + q
    linarith
  let J := centredGrid ⦋1⦌ ![c - q, c + q] hmono hq0 (⦋0⦌ : SimplexCategory).len
  have hJ : IsInEnds (c - q) (c + q) q J := fun s ↦
    ⟨show c - q + q / 2 < _ by linarith, show _ < c + q - q / 2 by linarith⟩
  have hG : IsPull x (fun t ↦ c - t) J :=
    { smooth := contDiff_const.sub contDiff_id
      within := fun a j s ↦ by
        obtain rfl : a = 0 := Subsingleton.elim _ _
        rw [eq_vertex_zero s]
        revert j
        refine show ∀ j : Fin 2, _ from Fin.forall_fin_two.2 ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · show l ≤ c - q - q / 2
          linarith
        · show c - q + q / 2 ≤ r
          linarith
        · show (x.intervals 0).lo 1 (stdSimplex.vertex 0) ≤ c + q - q / 2
          linarith
        · show c + q + q / 2 ≤ (x.intervals 0).hi 1 (stdSimplex.vertex 0)
          linarith
      drawn := Fin.forall_fin_two.2 ⟨fun t _ ↦ rfl, fun t _ ↦ congrArg (· - t) hc⟩
      moved := fun t ht ↦ by
        refine .inl ⟨0, ⟨ht.1, ht.2.trans_le ?_⟩, ?_⟩
        · show (x.intervals 0).hi 1 (stdSimplex.vertex 0) ≤ r
          linarith
        · rw [add_sub_cancel]
          exact midOf_mem x 0 }
  let f : W.carrier → (ℕ → ℝ) × ℝ := isEmptyElim
  have hf : IsProductEnded W e₀ e₁ (c - q) (c + q) q f :=
    { exists_immersed := ⟨0, fun w ↦ isEmptyElim w, fun w ↦ isEmptyElim w, fun w ↦ isEmptyElim w⟩
      injective := fun w ↦ isEmptyElim w
      pos := by linarith
      separated := by linarith
      apply_in := fun x ↦ isEmptyElim x
      apply_out := fun y ↦ isEmptyElim y
      time_mem := fun w ↦ isEmptyElim w
      product_in := fun x ↦ isEmptyElim x
      product_out := fun y ↦ isEmptyElim y
      slice_in := fun w ↦ isEmptyElim w
      slice_out := fun w ↦ isEmptyElim w }
  refine hG.bordismFunctor_map_comp_midIso hP h₀ h₁ hf hJ
    (BordismFamilyOfDim.ext ?_ (funext fun β ↦ Set.ext fun p ↦ ?_))
  · exact IntervalGrid.combine_of_one _ _ (fun _ ↦ rfl) |>.trans
      ((congrArg (IntervalGrid.reindex (b := ⦋0⦌) J _) (SimplexCategory.hom_zero_zero _)).trans
        (IntervalGrid.reindex_id (a := ⦋0⦌) J))
  · obtain rfl : β = 0 := Subsingleton.elim _ _
    rw [IsPull.mem_pulledEnd]
    refine ⟨fun ⟨_, hp⟩ ↦ ?_, fun hp ↦ ?_⟩
    · rw [add_sub_cancel] at hp
      obtain ⟨a, -⟩ := h₀.range_eq_midOf.ge hp
      exact isEmptyElim a
    · rcases hp.2 with (⟨w, -⟩ | ⟨⟨a, -⟩, -⟩) | ⟨⟨a, -⟩, -⟩
      exacts [isEmptyElim w, isEmptyElim a, isEmptyElim a]

end Canon.Bordism
