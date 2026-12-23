import Canon.CobordismGeneral.Values.Proofs.CapBoundary.SidesMap
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.SphereHalves
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapSidesPath

/-!
# The cut sphere at the index of a cut edge times the cube

The cut sphere is a vertex at the index of a cut edge times the cube of the sliced bordisms, read in
one direction more.  Its reindexings are those of the sphere.  It is empty at the ends: where a
direction of the cube, or the row outside the middle, is at one vertex.

## Main definitions

* `CobordismGeneral.Values.cutSphere`: the vertex.
* `CobordismGeneral.Values.cutMaps`: the vertices of a map out of its index, on the sphere.

## Main results

* `CobordismGeneral.Values.map_cutSphere`: its reindexings.
* `CobordismGeneral.Values.isEmptyAtEnds_cutSphere`: it is empty at the ends.
* `CobordismGeneral.Values.sphereValue_mem_halfTimes`: the half in which a value of the sphere lies.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat Matrix
open CobordismLow (Local.Index Local.Face)
open CobordismLow.Local (face vertexMap)
open CobordismLow.Opens (fieldBord value)
open CobordismGeneral.Slices (forgetLast slicedType LastTimes)
open CobordismGeneral.Generation (cubePairIndex)

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ}

/-- The lengths of a cut edge times the cube are those of the collar. -/
theorem len_cubeCutIndex (n : ℕ) (i : Fin (n + 2)) :
    (cubeCutIndex n i).len = collarLen n i := by
  induction n with
  | zero => fin_cases i <;> rfl
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      change 1 = collarLen (n + 1) (0 : Fin (n + 1 + 1)).castSucc
      rw [show (0 : Fin (n + 1 + 1)) = (0 : Fin (n + 1)).castSucc from rfl]
      simp only [collarLen, Fin.lastCases_castSucc]
    | succ i =>
      refine (ih i).trans ?_
      induction i using Fin.lastCases with
      | last => simp [collarLen, Fin.succ_last]
      | cast i =>
        induction i using Fin.lastCases with
        | last =>
          rw [show (Fin.last n).castSucc.succ = (Fin.last (n + 1)).castSucc from rfl]
          simp [collarLen]
        | cast i =>
          rw [show i.castSucc.castSucc.succ = i.succ.castSucc.castSucc from rfl]
          simp only [collarLen, Fin.lastCases_castSucc]

/-- The vertices of a cut edge times the cube as those of the collar. -/
def cutCast (n : ℕ) (i : Fin (n + 2)) :
    Fin ((cubeCutIndex n i).len + 1) →o Fin (collarLen n i + 1) :=
  ⟨Fin.cast (congrArg (· + 1) (len_cubeCutIndex n i)), fun _ _ h ↦ h⟩

/-- **The cut sphere at the index of a cut edge times the cube.** -/
def cutSphere (n : ℕ) :
    ((forgetLast (n + 1) ⋙ fieldBord (slicedType (n + 1))).obj
      (Local.Index.mk 1 (cubeCutIndex n))) _⦋0⦌ :=
  (sphereEdge n).reindex some (fun r ↦ cutCast n r.castSucc) (𝟙 _)

variable {d : Local.Index (n + 2)}

/-- The vertices of a map out of the index, on the sphere. -/
def cutMaps (f : Local.Index.mk 1 (cubeCutIndex n) ⟶ d) (r : Fin (n + 1)) :
    Fin ((d.2.unop r.castSucc).len + 1) →o Fin (collarLen n r.castSucc + 1) :=
  (cutCast n r.castSucc).comp (vertexMap f r.castSucc)

/-- **The reindexings of the cut sphere.** -/
theorem map_cutSphere (f : Local.Index.mk 1 (cubeCutIndex n) ⟶ d) :
    ((forgetLast (n + 1) ⋙ fieldBord (slicedType (n + 1))).map f).app _ (cutSphere n) =
      (sphereEdge n).reindex (Bridge.toCanonGamma.map f.1).toFun (cutMaps f) (𝟙 _) := by
  refine (CobordismLow.Opens.fieldBord_map_apply ((forgetLast (n + 1)).map f) _).trans
    ((StructuredFamily.reindex_reindex (sphereEdge n) _ _ _ _ _ _).trans ?_)
  rw [Category.id_comp]
  rfl

/-- The vertices of a map read from the top of the configuration. -/
theorem cutMaps_cubeClip (z : Local.Index.mk 1 (cubePairIndex n) ⟶ d) (r : Fin (n + 1))
    (x : Fin ((d.2.unop r.castSucc).len + 1)) :
    (cutMaps (cubeClip n ≫ z) r x : ℕ) =
      (prefixMap (fun i ↦ CobordismLow.Slices.clipTop.2.unop i) n r.castSucc).toOrderHom
        (vertexMap z r.castSucc x) :=
  rfl

/-- At an end, some direction is at one vertex, off the middle if it is the row. -/
theorem IsEndFace.exists_clip {n : ℕ} {G : Local.Face 1 (cubePairIndex n)}
    (h : IsEndFace n G) : ∃ (i : Fin (n + 1)) (c : ℕ), (i = Fin.last n → c ≠ 1) ∧
      ∀ x ∈ G.1 i.castSucc,
        ((prefixMap (fun i ↦ CobordismLow.Slices.clipTop.2.unop i) n i.castSucc).toOrderHom x :
          ℕ) = c := by
  induction n with
  | zero =>
    rcases h with h | h
    · refine ⟨0, 0, fun _ ↦ zero_ne_one, fun x hx ↦ ?_⟩
      cases Finset.mem_singleton.1 (h hx)
      rfl
    · refine ⟨0, 2, fun _ ↦ by norm_num, fun x hx ↦ ?_⟩
      cases Finset.mem_singleton.1 (h hx)
      rfl
  | succ n ih =>
    rcases h with h | h | h
    · refine ⟨0, 0, fun e ↦ absurd (congrArg Fin.val e) (Nat.succ_ne_zero n).symm, fun x hx ↦ ?_⟩
      cases Finset.mem_singleton.1 (h hx)
      rfl
    · refine ⟨0, 1, fun e ↦ absurd (congrArg Fin.val e) (Nat.succ_ne_zero n).symm, fun x hx ↦ ?_⟩
      cases Finset.mem_singleton.1 (h hx)
      rfl
    · obtain ⟨i, c, hc, hx⟩ := ih h
      exact ⟨i.succ, c, fun e ↦ hc (Fin.succ_injective _ (e.trans (Fin.succ_last n).symm)), hx⟩

/-- **No point of the cut sphere is left at an end.** -/
theorem total_map_cutSphere_eq_empty {z : Local.Index.mk 1 (cubePairIndex n) ⟶ d}
    (h : IsEndFace n (face z)) {m : ℕ} (φ : Fin 1 → Option (Fin m)) :
    ((sphereEdge n).reindex φ (cutMaps (cubeClip n ≫ z)) (𝟙 _)).family.total = ∅ := by
  obtain ⟨i, c, hc, hx⟩ := h.exists_clip
  have key : ∀ x, (cutMaps (cubeClip n ≫ z) i x : ℕ) = c := fun x ↦
    (cutMaps_cubeClip z i x).trans (hx _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
  have he : cutMaps (cubeClip n ≫ z) i 0 = cutMaps (cubeClip n ≫ z) i (Fin.last _) :=
    Fin.ext ((key 0).trans (key _).symm)
  induction i using Fin.lastCases with
  | last => exact total_reindex_sphereEdge_row φ _ _ he (key 0 ▸ hc rfl)
  | cast i => exact total_reindex_sphereEdge_cube φ _ _ i he

/-- **The cut sphere is empty at the ends.** -/
theorem isEmptyAtEnds_cutSphere :
    IsEmptyAtEnds (F := forgetLast (n + 1) ⋙ fieldBord (slicedType (n + 1)))
      (SSet.const (cutSphere n) : (Δ[0] : SSet.{0}) ⟶ _) := fun d z hz ↦ by
  rw [SSet.const_comp, SSet.const_comp, map_cutSphere, map_cutSphere]
  have hvert : cutMaps (cubeClip n ≫ unlabel _ ≫ z) = cutMaps (cubeClip n ≫ z) := rfl
  rw [hvert]
  refine congrArg SSet.const (CobordismLow.Slices.eq_of_forall_notMem_total rfl ?_ ?_) <;>
    exact fun p ↦ (total_map_cutSphere_eq_empty hz _).symm ▸ notMem_empty p

/-- Unit vectors with last entry less than one are off the upper ray, those with last entry more
than minus one off the lower. -/
theorem sphereValue_mem_halfTimes {b : Fin (n + 1 + 1) → ℝ} (hb : b ⬝ᵥ b = 1) {ε : ℝ}
    (hε : ε * ε = 1) (h : -1 < ε * b (Fin.last (n + 1))) :
    (sphereValue b hb).2 ∈ halfTimes n ε := by
  by_cases hoff : ∃ j : Fin (n + 1), b j.castSucc ≠ 0
  · exact Or.inr hoff
  refine Or.inl (show 0 < ε * b (Fin.last (n + 1)) from ?_)
  push Not at hoff
  rw [dotProduct, Fin.sum_univ_castSucc] at hb
  simp only [hoff, mul_zero, Finset.sum_const_zero, zero_add] at hb
  have hsq : (ε * b (Fin.last (n + 1))) * (ε * b (Fin.last (n + 1))) = 1 := by
    rw [mul_mul_mul_comm, hε, one_mul, hb]
  rcases mul_self_eq_one_iff.1 hsq with h' | h' <;> linarith

end CobordismGeneral.Values
