/-
Renamings that rebracket and exchange disjoint unions.
-/
import Canon.Lemmas.DefectTQFT.Bord.TensorLaws

/-!
# Structure maps of disjoint union

The renamings that rebracket, exchange and drop summands carry one disjoint union to the other,
for objects and for prebordisms; the renumbering cylinders of such renamings are natural.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

/-- Two maps on the two summands as one map on the vertices of the disjoint union. -/
def pairMap (g h : ℕ → ℕ) (v : ℕ) : ℕ := if v % 2 = 0 then 2 * g (v / 2) else 2 * h (v / 2) + 1

@[simp]
theorem pairMap_two_mul (g h : ℕ → ℕ) (a : ℕ) : pairMap g h (2 * a) = 2 * g a := by
  simp [pairMap]

@[simp]
theorem pairMap_two_mul_add_one (g h : ℕ → ℕ) (a : ℕ) :
    pairMap g h (2 * a + 1) = 2 * h a + 1 := by
  simp [pairMap, Nat.mul_add_div]

@[simp]
theorem assocRename_four_mul (a : ℕ) : assocRename (2 * (2 * a)) = 2 * a := by
  simp only [assocRename]; split_ifs <;> omega

@[simp]
theorem assocRename_four_mul_add_two (a : ℕ) :
    assocRename (2 * (2 * a + 1)) = 2 * (2 * a) + 1 := by
  simp only [assocRename]; split_ifs <;> omega

@[simp]
theorem assocRename_two_mul_add_one (a : ℕ) :
    assocRename (2 * a + 1) = 2 * (2 * a + 1) + 1 := by
  simp only [assocRename]; split_ifs <;> omega

theorem assocRenameInv_assocRename (x : ℕ) : assocRenameInv (assocRename x) = x := by
  simp only [assocRename, assocRenameInv]; split_ifs <;> omega

theorem injective_assocRename : Function.Injective assocRename :=
  Function.LeftInverse.injective assocRenameInv_assocRename

@[simp]
theorem assocRenameInv_two_mul (a : ℕ) : assocRenameInv (2 * a) = 2 * (2 * a) := by
  simp [assocRenameInv]

@[simp]
theorem assocRenameInv_four_mul_add_one (a : ℕ) :
    assocRenameInv (2 * (2 * a) + 1) = 2 * (2 * a + 1) := by
  simp only [assocRenameInv]; split_ifs <;> omega

@[simp]
theorem assocRenameInv_four_mul_add_three (a : ℕ) :
    assocRenameInv (2 * (2 * a + 1) + 1) = 2 * a + 1 := by
  simp only [assocRenameInv]; split_ifs <;> omega

@[simp]
theorem swapRename_two_mul (a : ℕ) : swapRename (2 * a) = 2 * a + 1 := by
  simp [swapRename]

@[simp]
theorem swapRename_two_mul_add_one (a : ℕ) : swapRename (2 * a + 1) = 2 * a := by
  simp [swapRename]

theorem swapRename_swapRename (x : ℕ) : swapRename (swapRename x) = x := by
  simp only [swapRename]; split_ifs <;> omega

theorem injective_swapRename : Function.Injective swapRename :=
  Function.LeftInverse.injective swapRename_swapRename

/-- Every vertex of a twice iterated disjoint union has one of three forms. -/
theorem exists_eq_four_mul_or (x : ℕ) :
    (∃ a, x = 2 * (2 * a)) ∨ (∃ a, x = 2 * (2 * a + 1)) ∨ ∃ a, x = 2 * a + 1 := by
  rcases (show x % 4 = 0 ∨ x % 4 = 2 ∨ x % 2 = 1 by omega) with h | h | h
  · exact Or.inl ⟨x / 4, by omega⟩
  · exact Or.inr (Or.inl ⟨x / 4, by omega⟩)
  · exact Or.inr (Or.inr ⟨x / 2, by omega⟩)

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

theorem union_comm_of_disjoint {P Q : StratifiedComplex L c}
    (h : Disjoint P.vertices Q.vertices) : P.union Q = Q.union P :=
  union_comm (fun _ h₁ h₂ => absurd h₂ (not_mem_faces_of_disjoint h h₁))
    fun _ h₁ h₂ => absurd h₂.mem_faces (not_mem_faces_of_disjoint h h₁.mem_faces)

theorem map_two_union {r : ℕ → ℕ} {A B : StratifiedComplex L c}
    (hr : Set.InjOn r ((A.map (2 * ·)).vertices ∪ (B.map (2 * · + 1)).vertices)) :
    ((A.map (2 * ·)).union (B.map (2 * · + 1))).map r =
      (A.map (r ∘ (2 * ·))).union (B.map (r ∘ (2 * · + 1))) := by
  have hA := hr.mono Set.subset_union_left
  have hB := hr.mono Set.subset_union_right
  rw [vertices_map (injOn_two_mul _)] at hA
  rw [vertices_map (injOn_two_mul_add_one _)] at hB
  rw [map_union hr, map_map (injOn_two_mul _) hA, map_map (injOn_two_mul_add_one _) hB]

theorem vertices_empty : (StratifiedComplex.empty L c).vertices = ∅ := by
  simp [StratifiedComplex.vertices, StratifiedComplex.faces, StratifiedComplex.empty]

theorem map_empty (f : ℕ → ℕ) :
    (StratifiedComplex.empty L c).map f = StratifiedComplex.empty L c := by
  have hnone : ∀ s, s ∉ ((StratifiedComplex.empty L c).map f).faces := fun s hs => by
    obtain ⟨t, ht, -⟩ := exists_of_mem_faces_map hs
    exact absurd (mem_faces.1 ht) (by simp [StratifiedComplex.empty])
  refine ext_of_isTop (fun s => ?_) fun s hs => absurd hs.mem_faces (hnone s)
  cases h : ((StratifiedComplex.empty L c).map f).label s with
  | none => rfl
  | some x => exact absurd (mem_faces.2 (by rw [h]; rfl)) (hnone s)

/-- Rebracketing three summands. -/
theorem map_assocRename (A B C : StratifiedComplex L c) :
    ((((A.map (2 * ·)).union (B.map (2 * · + 1))).map (2 * ·)).union
      (C.map (2 * · + 1))).map assocRename =
    (A.map (2 * ·)).union
      (((B.map (2 * ·)).union (C.map (2 * · + 1))).map (2 * · + 1)) := by
  rw [map_two_union injective_assocRename.injOn,
    map_two_union (fun a _ b _ h => by
      have := injective_assocRename h; simp only at this; omega),
    map_two_union (injOn_two_mul_add_one _), union_assoc]
  refine congrArg₂ _ (congrArg _ (funext fun a => ?_))
    (congrArg₂ _ (congrArg _ (funext fun a => ?_)) (congrArg _ (funext fun a => ?_))) <;> simp

/-- Exchanging two summands. -/
theorem map_swapRename (A B : StratifiedComplex L c) :
    ((A.map (2 * ·)).union (B.map (2 * · + 1))).map swapRename =
      (B.map (2 * ·)).union (A.map (2 * · + 1)) := by
  rw [map_two_union injective_swapRename.injOn,
    show swapRename ∘ (2 * ·) = (2 * · + 1) from funext swapRename_two_mul,
    show swapRename ∘ (2 * · + 1) = (2 * ·) from funext swapRename_two_mul_add_one,
    union_comm_of_disjoint (disjoint_map_two B A).symm]

theorem injOn_half_left (B : StratifiedComplex L c) : Set.InjOn (· / 2)
    (((StratifiedComplex.empty L c).map (2 * ·)).union (B.map (2 * · + 1))).vertices := by
  intro a ha b hb h
  rw [map_empty, empty_union, vertices_map (injOn_two_mul_add_one _)] at ha hb
  obtain ⟨a, -, rfl⟩ := ha
  obtain ⟨b, -, rfl⟩ := hb
  simp only at h ⊢
  omega

theorem injOn_half_right (A : StratifiedComplex L c) : Set.InjOn (· / 2)
    ((A.map (2 * ·)).union ((StratifiedComplex.empty L c).map (2 * · + 1))).vertices := by
  intro a ha b hb h
  rw [map_empty, union_empty, vertices_map (injOn_two_mul _)] at ha hb
  obtain ⟨a, -, rfl⟩ := ha
  obtain ⟨b, -, rfl⟩ := hb
  simp only at h ⊢
  omega

/-- Dropping an empty first summand. -/
theorem map_half_left (B : StratifiedComplex L c) :
    (((StratifiedComplex.empty L c).map (2 * ·)).union (B.map (2 * · + 1))).map (· / 2) = B := by
  have h := injOn_half_left B
  rw [map_empty, empty_union, vertices_map (injOn_two_mul_add_one _)] at h
  rw [map_empty, empty_union, map_map (injOn_two_mul_add_one _) h,
    show (· / 2) ∘ (2 * · + 1) = id from funext fun a => by
      show (2 * a + 1) / 2 = a; omega, map_id]

/-- Dropping an empty second summand. -/
theorem map_half_right (A : StratifiedComplex L c) :
    ((A.map (2 * ·)).union ((StratifiedComplex.empty L c).map (2 * · + 1))).map (· / 2) = A := by
  have h := injOn_half_right A
  rw [map_empty, union_empty, vertices_map (injOn_two_mul _)] at h
  rw [map_empty, union_empty, map_map (injOn_two_mul _) h,
    show (· / 2) ∘ (2 * ·) = id from funext fun a => by show 2 * a / 2 = a; omega, map_id]

end StratifiedComplex

open StratifiedComplex

variable {n : ℕ} {D : DefectData.{u} n} {M M' M'' N N' N'' P : DefectObj D}

namespace DefectObj

theorem vertices_empty_eq : (DefectObj.empty D).complex.vertices = ∅ :=
  StratifiedComplex.vertices_empty

theorem complex_assoc (M N P : DefectObj D) :
    (M.tensor (N.tensor P)).complex = ((M.tensor N).tensor P).complex.map assocRename :=
  (map_assocRename M.complex N.complex P.complex).symm

theorem complex_assocInv (M N P : DefectObj D) :
    ((M.tensor N).tensor P).complex = (M.tensor (N.tensor P)).complex.map assocRenameInv := by
  have hinv : assocRenameInv ∘ assocRename = id := funext assocRenameInv_assocRename
  rw [complex_assoc, map_map injective_assocRename.injOn (fun a ⟨x, _, hx⟩ b ⟨y, _, hy⟩ h => by
    rw [← hx, ← hy, assocRenameInv_assocRename, assocRenameInv_assocRename] at h
    rw [← hx, ← hy, h]), hinv, StratifiedComplex.map_id]

theorem complex_swap (M N : DefectObj D) :
    (N.tensor M).complex = (M.tensor N).complex.map swapRename :=
  (map_swapRename M.complex N.complex).symm

end DefectObj

namespace Prebordism

theorem tensor_inMap (W : Prebordism M N) (V : Prebordism M' N') :
    (W.tensor V).inMap = pairMap W.inMap V.inMap :=
  rfl

theorem tensor_outMap (W : Prebordism M N) (V : Prebordism M' N') :
    (W.tensor V).outMap = pairMap W.outMap V.outMap :=
  rfl

theorem prism_empty : prism (DefectObj.empty D).complex = StratifiedComplex.empty D.Label 0 := by
  have hnone : ∀ s, (prism (DefectObj.empty D).complex).label s = none := fun s => by
    rw [label_prism_def, prismLabel]
    split_ifs <;> rfl
  refine ext_of_isTop hnone fun s hs => ?_
  obtain ⟨x, hx, -⟩ := hs
  rw [hnone] at hx
  cases hx

/-- A square of two prebordisms and two renamings of their ends commutes up to the relation when
a renaming of the one complex gives the other. -/
theorem comp_renumber_collarEquiv_renumber_comp {A A' B B' : DefectObj D} {W : Prebordism A B}
    {W' : Prebordism A' B'} (hW : W.HasEnds) (hW' : W'.HasEnds) {σ τ r : ℕ → ℕ}
    (hσ : Set.InjOn σ A.complex.vertices) (hA : A'.complex = A.complex.map σ)
    (hτ : Set.InjOn τ B.complex.vertices) (hB : B'.complex = B.complex.map τ)
    (hr : Set.InjOn r W.complex.vertices) (hc : W'.complex = W.complex.map r)
    (hi : ∀ v ∈ A.complex.vertices, W'.inMap (σ v) = r (W.inMap v))
    (ho : ∀ v ∈ B.complex.vertices, W'.outMap (τ v) = r (W.outMap v)) :
    (W.comp (renumber B B' τ)).CollarEquiv ((renumber A A' σ).comp W') := by
  refine (comp_renumber_collarEquiv hW hτ hB).trans ((CollarEquiv.of_iso (hW.twistOut hτ hB)
    (hW'.twistIn hσ hA) (isoRelEnds_of_map (hW.twistOut hτ hB) hr hc hi fun w hw => ?_)).trans
    (renumber_comp_collarEquiv hW' hσ hA).symm)
  obtain ⟨v, hv, rfl⟩ := exists_eq_of_mem_vertices hτ hB hw
  simp only [twistOut, hτ.leftInvOn_invFunOn hv, Prebordism.outMap_mk]
  exact ho v hv

/-- Rebracketing is natural. -/
theorem tensor_comp_renumber_assoc_collarEquiv {W : Prebordism M N} {V : Prebordism M' N'}
    {U : Prebordism M'' N''} (hW : W.HasEnds) (hV : V.HasEnds) (hU : U.HasEnds) :
    (((W.tensor V).tensor U).comp
      (renumber ((N.tensor N').tensor N'') (N.tensor (N'.tensor N'')) assocRename)).CollarEquiv
    ((renumber ((M.tensor M').tensor M'') (M.tensor (M'.tensor M'')) assocRename).comp
      (W.tensor (V.tensor U))) := by
  refine comp_renumber_collarEquiv_renumber_comp ((hW.tensor hV).tensor hU)
    (hW.tensor (hV.tensor hU)) injective_assocRename.injOn (DefectObj.complex_assoc _ _ _)
    injective_assocRename.injOn (DefectObj.complex_assoc _ _ _) injective_assocRename.injOn
    (map_assocRename W.complex V.complex U.complex).symm (fun v _ => ?_) fun v _ => ?_
  all_goals rcases exists_eq_four_mul_or v with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    simp [tensor_inMap, tensor_outMap]

/-- Exchanging the summands is natural. -/
theorem tensor_comp_renumber_swap_collarEquiv {W : Prebordism M N} {V : Prebordism M' N'}
    (hW : W.HasEnds) (hV : V.HasEnds) :
    ((W.tensor V).comp (renumber (N.tensor N') (N'.tensor N) swapRename)).CollarEquiv
      ((renumber (M.tensor M') (M'.tensor M) swapRename).comp (V.tensor W)) := by
  refine comp_renumber_collarEquiv_renumber_comp (hW.tensor hV) (hV.tensor hW)
    injective_swapRename.injOn (DefectObj.complex_swap _ _) injective_swapRename.injOn
    (DefectObj.complex_swap _ _) injective_swapRename.injOn
    (map_swapRename W.complex V.complex).symm (fun v _ => ?_) fun v _ => ?_
  all_goals rcases (⟨v / 2, by omega⟩ : ∃ a, v = 2 * a ∨ v = 2 * a + 1) with ⟨a, rfl | rfl⟩ <;>
    simp [tensor_inMap, tensor_outMap]

/-- Dropping an empty first summand is natural. -/
theorem cylinder_tensor_comp_renumber_collarEquiv {W : Prebordism M N} (hW : W.HasEnds) :
    (((cylinder (DefectObj.empty D)).tensor W).comp
      (renumber ((DefectObj.empty D).tensor N) N (· / 2))).CollarEquiv
    ((renumber ((DefectObj.empty D).tensor M) M (· / 2)).comp W) := by
  have hT := (hasEnds_cylinder (DefectObj.empty D)).tensor hW
  have hc : ((cylinder (DefectObj.empty D)).tensor W).complex =
      ((StratifiedComplex.empty D.Label 0).map (2 * ·)).union (W.complex.map (2 * · + 1)) := by
    rw [tensor_complex]
    exact congrArg (fun K => StratifiedComplex.union (K.map (2 * ·)) _) prism_empty
  have hr := hc ▸ injOn_half_left W.complex
  refine comp_renumber_collarEquiv_renumber_comp hT hW (injOn_half_left M.complex)
    (map_half_left M.complex).symm (injOn_half_left N.complex) (map_half_left N.complex).symm hr
    (by rw [hc, map_half_left]) (fun v hv => ?_) fun v hv => ?_
  all_goals rcases mem_vertices_tensor _ _ v hv with ⟨a, ha, rfl⟩ | ⟨a, -, rfl⟩
  · exact absurd ha (by rw [DefectObj.vertices_empty_eq]; exact id)
  · simp [tensor_inMap, Nat.mul_add_div]
  · exact absurd ha (by rw [DefectObj.vertices_empty_eq]; exact id)
  · simp [tensor_outMap, Nat.mul_add_div]

/-- Dropping an empty second summand is natural. -/
theorem tensor_cylinder_comp_renumber_collarEquiv {W : Prebordism M N} (hW : W.HasEnds) :
    ((W.tensor (cylinder (DefectObj.empty D))).comp
      (renumber (N.tensor (DefectObj.empty D)) N (· / 2))).CollarEquiv
    ((renumber (M.tensor (DefectObj.empty D)) M (· / 2)).comp W) := by
  have hT := hW.tensor (hasEnds_cylinder (DefectObj.empty D))
  have hc : (W.tensor (cylinder (DefectObj.empty D))).complex =
      (W.complex.map (2 * ·)).union ((StratifiedComplex.empty D.Label 0).map (2 * · + 1)) := by
    rw [tensor_complex]
    exact congrArg (fun K => StratifiedComplex.union _ (K.map (2 * · + 1))) prism_empty
  have hr := hc ▸ injOn_half_right W.complex
  refine comp_renumber_collarEquiv_renumber_comp hT hW (injOn_half_right M.complex)
    (map_half_right M.complex).symm (injOn_half_right N.complex) (map_half_right N.complex).symm hr
    (by rw [hc, map_half_right]) (fun v hv => ?_) fun v hv => ?_
  all_goals rcases mem_vertices_tensor _ _ v hv with ⟨a, -, rfl⟩ | ⟨a, ha, rfl⟩
  · simp [tensor_inMap]
  · exact absurd ha (by rw [DefectObj.vertices_empty_eq]; exact id)
  · simp [tensor_outMap]
  · exact absurd ha (by rw [DefectObj.vertices_empty_eq]; exact id)

/-- Renumbering cylinders of renamings that agree on the vertices are related. -/
theorem renumber_collarEquiv_renumber {f g : ℕ → ℕ} (hf : Set.InjOn f M.complex.vertices)
    (hN : N.complex = M.complex.map f) (hfg : Set.EqOn f g M.complex.vertices) :
    (renumber M N f).CollarEquiv (renumber M N g) := by
  have hg : Set.InjOn g M.complex.vertices := hf.congr hfg
  have hN' : N.complex = M.complex.map g := hN.trans (map_congr hfg hf)
  refine CollarEquiv.of_iso (HasEnds.renumber hf hN) (HasEnds.renumber hg hN')
    (isoRelEnds_of_eqOn (HasEnds.renumber hf hN) rfl (fun _ _ => rfl) fun w hw => ?_)
  obtain ⟨v, hv, rfl⟩ := exists_eq_of_mem_vertices hf hN hw
  simp only [renumber, hf.leftInvOn_invFunOn hv, Prebordism.outMap_mk]
  rw [hfg hv, hg.leftInvOn_invFunOn hv]

end Prebordism

end DefectTQFT

end
