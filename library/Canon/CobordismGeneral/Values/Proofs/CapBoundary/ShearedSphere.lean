import Canon.CobordismGeneral.Values.Proofs.CapBoundary.CutSphere
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.ShearedMembers

/-!
# The sheared cut sphere

The time before the last is zero on the cut sphere, so a multiple, less than one in size, of the
first position may be written there over the same intervals.  The sheared sphere is again empty at
the ends, its values lie in the halves as those of the sphere do, and above and below the middle of
the row it is the sheared start of the hemispheres.

## Main definitions

* `CobordismGeneral.Values.shearedSphere c hc`: the sheared sphere over a simplex of factors.
* `CobordismGeneral.Values.shearedCut c hc`: it at the index of a cut edge times the cube.

## Main results

* `CobordismGeneral.Values.shearedSphere_reindex_id`, `shearedCut_zero`: naturality and the
  unsheared sphere.
* `CobordismGeneral.Values.isEmptyAtEnds_shearedCut`: it is empty at the ends.
* `CobordismGeneral.Values.value_map_shearedCut_mem_lower`: its values left of the middle.
* `CobordismGeneral.Values.shearedSphere_reindex_upperMaps`, `shearedSphere_reindex_lowerMaps`:
  its halves.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat Matrix
open Canon (TopologicalSimplex)
open CobordismLow (Local.Index)
open CobordismLow.Local (face)
open CobordismLow.Opens (fieldBord value)
open CobordismGeneral.Slices (forgetLast slicedType)
open CobordismGeneral.Generation (cubePairIndex)

noncomputable section

namespace CobordismGeneral.Values

variable {j : ℕ} {a b : SimplexCategory}

/-- The cut sphere, constant over a simplex. -/
abbrev sphereOver (j : ℕ) (a : SimplexCategory) : StructuredFamily
    (fieldStructure (slicedType (j + 2))) 1 (fun i : Fin (j + 2) ↦ collarLen (j + 1) i.castSucc)
    a :=
  (sphereEdge (j + 1)).reindex some (fun _ ↦ OrderHom.id)
    (SimplexCategory.const a (SimplexCategory.mk 0) 0)

/-- A point of the cut sphere over a simplex. -/
theorem exists_of_mem_total_sphereOver {p : Point (j + 2) a.len}
    (hp : p ∈ (sphereOver j a).family.total) :
    ∃ b : Fin (j + 1 + 1 + 1) → ℝ, b ⬝ᵥ b = 1 ∧ p.1 = sphereIncl (j + 1) b :=
  let ⟨b, hb, he, _⟩ := exists_of_mem_total_reindex_sphereEdge hp
  ⟨b, hb, he⟩

/-- The first position of a point of the sphere is at most one in size. -/
theorem abs_sphereIncl_fst_zero {b : Fin (j + 1 + 1 + 1) → ℝ} (hb : b ⬝ᵥ b = 1) :
    |(sphereIncl (j + 1) b).1 0| ≤ 1 := by
  have : (sphereIncl (j + 1) b).1 0 = b 0 := by simp [sphereIncl_apply, inclLinear]
  rw [this, abs_le]
  exact mem_Icc_of_mem_sphere hb 0

/-- The times of the sphere before the last are zero. -/
theorem sphereIncl_snd_castSucc (b : Fin (j + 1 + 1 + 1) → ℝ) (i : Fin (j + 1)) :
    (sphereIncl (j + 1) b).2 i.castSucc = 0 := by
  simp [sphereIncl_apply, inclLinear]

/-- A time of size below one lies between the intervals of the sphere before the last. -/
theorem collar_gap (i : Fin (j + 1)) {t : ℝ} (ht : |t| < 1) :
    t ∈ Ioo (collarLo 1 i.castSucc.castSucc 0) (collarHi 1 i.castSucc.castSucc 1) ∧
      ∀ v : ℕ, t ∉ Icc (collarLo 1 i.castSucc.castSucc v) (collarHi 1 i.castSucc.castSucc v) := by
  obtain ⟨h₁, h₂⟩ := _root_.abs_lt.1 ht
  simp only [collarLo, collarHi, Fin.lastCases_castSucc]
  refine ⟨⟨?_, ?_⟩, fun v h ↦ ?_⟩
  · norm_num; linarith
  · norm_num; linarith
  · obtain ⟨h₃, h₄⟩ := h
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · norm_num at h₄; linarith
    · have : (1 : ℝ) ≤ v := by exact_mod_cast hv
      linarith

/-- A factor below one in size gives times below one. -/
theorem abs_factor_mul_lt {c x : ℝ} (hc : |c| < 1) (hx : |x| ≤ 1) : |c * x| < 1 := by
  rw [abs_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg c) hx) hc

variable {c : C(TopologicalSimplex a.len, ℝ)}

/-- **The cut sphere may be sheared over its own intervals.** -/
theorem isLiftable_sphereOver (hc : ∀ s, |c s| < 1) :
    IsLiftable (cutDir j) (sphereOver j a).family (sphereOver j a).family.intervals c := by
  refine IsLiftable.self one_pos (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    (fun s t ht ↦ ⟨?_, fun v ↦ (collar_gap (Fin.last j) ht).2 v⟩) fun i hi p hp v ↦ ?_
  · obtain ⟨b, -, he⟩ := exists_of_mem_total_sphereOver hp
    rw [he]
    exact sphereIncl_snd_castSucc b _
  · obtain ⟨b, hb, he⟩ := exists_of_mem_total_sphereOver hp
    exact abs_factor_mul_lt (hc p.2) (he ▸ abs_sphereIncl_fst_zero hb)
  · change t ∈ Ioo (collarLo 1 (cutDir j).castSucc 0) (collarHi 1 (cutDir j).castSucc
      (Fin.last (collarLen (j + 1) (cutDir j).castSucc)).val)
    rw [Fin.val_last, show collarLen (j + 1) (cutDir j).castSucc = 1 by simp [collarLen, cutDir]]
    exact (collar_gap (Fin.last j) ht).1
  · obtain ⟨b, -, he⟩ := exists_of_mem_total_sphereOver hp
    obtain ⟨i', rfl⟩ : ∃ i' : Fin (j + 1), i = i'.castSucc :=
      ⟨⟨i, Nat.lt_succ_of_le (show (i : ℕ) ≤ j from hi.le)⟩, rfl⟩
    rw [he, sphereIncl_snd_castSucc]
    exact (collar_gap i' (by simp)).2 v

variable (c) in
/-- **The sheared cut sphere.** -/
def shearedSphere (hc : ∀ s, |c s| < 1) : StructuredFamily (fieldStructure (slicedType (j + 2))) 1
    (fun i : Fin (j + 2) ↦ collarLen (j + 1) i.castSucc) a :=
  liftStructured (sphereOver j a) (isLiftable_sphereOver hc)

/-- Factors pulled back stay below one in size. -/
theorem abs_comp_lt (hc : ∀ s, |c s| < 1) (f : b ⟶ a) (s : TopologicalSimplex b.len) :
    |c.comp (TopologicalSimplex.map f) s| < 1 :=
  hc _

/-- **The sheared spheres are natural in the parameters.** -/
theorem shearedSphere_reindex_id (hc : ∀ s, |c s| < 1) (f : b ⟶ a) :
    (shearedSphere (j := j) c hc).reindex some (fun _ ↦ OrderHom.id) f =
      shearedSphere (c.comp (TopologicalSimplex.map f)) (abs_comp_lt hc f) := by
  have e : (sphereOver j a).reindex some (fun _ ↦ OrderHom.id) f = sphereOver j b := by
    rw [sphereOver, sphereOver, StructuredFamily.reindex_reindex]
    congr 1
  have h := isLiftable_sphereOver (j := j) (c := c.comp (TopologicalSimplex.map f))
    (abs_comp_lt hc f)
  exact (liftStructured_reindex _ (isLiftable_sphereOver hc) some _ (fun _ ↦ OrderHom.id) f
    (by rw [e]; exact h)).trans (liftStructured_congr e rfl rfl _ h)

/-- The shears with factor zero change nothing. -/
theorem shearedSphere_zero (hc : ∀ s, |(0 : C(TopologicalSimplex 0, ℝ)) s| < 1) :
    shearedSphere (j := j) (a := SimplexCategory.mk 0) 0 hc = sphereEdge (j + 1) := by
  have hpt : ∀ p : Point (j + 2) 0, liftPoint (cutDir j) (-0) p = p := fun p ↦
    Prod.ext (by simp [liftPoint]) rfl
  have e : sphereOver j (SimplexCategory.mk 0) = sphereEdge (j + 1) := by
    rw [sphereOver, Subsingleton.elim (SimplexCategory.const (SimplexCategory.mk 0)
      (SimplexCategory.mk 0) 0) (𝟙 _)]
    exact StructuredFamily.reindex_id _
  refine Eq.trans ?_ e
  refine StructuredFamily.eq_of_value_eq
    (BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_)) fun p hp hp' ↦ ?_
  · change liftPoint (cutDir j) (-0) p ∈ (sphereOver j _).family.part β ∧ _ ↔ _
    rw [hpt]
    exact and_iff_left_of_imp fun hp ↦
      ((sphereOver j _).family.isBordismFamily β).mem_box p hp
  · refine Eq.trans ?_ ((slicedType (j + 2)).map_id _)
    refine congrArg₂ (slicedType (j + 2)).map ?_ ?_
    · exact LinearMap.ext fun e ↦ liftTime_zero _ e
    · exact ((sphereOver j _).str : TangentField _ _).value_congr (hpt p) _ _

section Reindex

variable {m : ℕ} {k' : Fin (j + 2) → ℕ} (hc : ∀ s, |c s| < 1) {φ : Fin 1 → Option (Fin m)}
  {γ : ∀ r, Fin (k' r + 1) →o Fin (collarLen (j + 1) r.castSucc + 1)} {f : b ⟶ a}

include hc in
/-- A point of a reindexing of the sheared sphere is a sheared point of the sphere over the box. -/
theorem exists_of_mem_total_reindex_shearedSphere
    (p : ((shearedSphere c hc).reindex φ γ f).family.total) :
    ∃ (b : Fin (j + 1 + 1 + 1) → ℝ) (hb : b ⬝ᵥ b = 1) (t : ℝ), |t| < 1 ∧
      p.1.1.2 = (sphereIncl (j + 1) b).2 + Pi.single (cutDir j) t ∧
      (value ((shearedSphere c hc).reindex φ γ f) p).2 = (sphereValue b hb).2 ∧
      timeParam p.1 ∈ (((shearedSphere c hc).reindex φ γ f).family.intervals).box := by
  obtain ⟨β, hbox, δ, -, hq⟩ := mem_iUnion.1 p.2
  set q := CobordismLow.Opens.basePoint (shearedSphere c hc) φ γ f p
  have hq' := ((mem_total_liftFamily (isLiftable_sphereOver (j := j) hc)).1 q.2).1
  obtain ⟨b, hb, he⟩ := exists_of_mem_total_sphereOver hq'
  have he' : p.1.1 = liftTime (cutDir j) (c q.1.2) (sphereIncl (j + 1) b) := by
    rw [← he]
    exact (liftTime_neg' (cutDir j) (c q.1.2) p.1.1).symm
  refine ⟨b, hb, c q.1.2 * (sphereIncl (j + 1) b).1 0,
    abs_factor_mul_lt (hc _) (abs_sphereIncl_fst_zero hb), ?_, ?_, hbox⟩
  · rw [he', liftTime_snd]
  · change (value (sphereOver j a) ⟨_, hq'⟩).2 = _
    exact congrArg Prod.snd (value_sphereEdge
      (CobordismLow.Opens.basePoint (sphereEdge (j + 1)) _ _ _ ⟨_, hq'⟩) hb he)

include hc in
/-- **At a vertex of a direction of the cube no point is left.** -/
theorem total_reindex_shearedSphere_cube (r : Fin (j + 1))
    (hr : γ r.castSucc 0 = γ r.castSucc (Fin.last _)) :
    ((shearedSphere c hc).reindex φ γ f).family.total = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp ↦ ?_
  obtain ⟨b, -, t, ht, hs, -, hbox⟩ := exists_of_mem_total_reindex_shearedSphere hc ⟨p, hp⟩
  have htime : |p.1.2 r.castSucc| < 1 := by
    rw [show p.1.2 = _ from hs, Pi.add_apply, sphereIncl_snd_castSucc, zero_add, Pi.single_apply]
    split_ifs
    · exact ht
    · simp
  obtain ⟨h₁, h₂⟩ := hbox r.castSucc
  change collarLo 1 r.castSucc.castSucc (γ r.castSucc 0) < p.1.2 r.castSucc at h₁
  change p.1.2 r.castSucc < collarHi 1 r.castSucc.castSucc (γ r.castSucc (Fin.last _)) at h₂
  rw [← hr] at h₂
  exact (collar_gap r htime).2 _ ⟨h₁.le, h₂.le⟩

include hc in
/-- The last time is that of the sphere. -/
theorem exists_last_of_mem_total_reindex_shearedSphere
    (p : ((shearedSphere c hc).reindex φ γ f).family.total) :
    ∃ (b : Fin (j + 1 + 1 + 1) → ℝ) (hb : b ⬝ᵥ b = 1),
      (value ((shearedSphere c hc).reindex φ γ f) p).2 = (sphereValue b hb).2 ∧
      collarLo 1 (cutDir (j + 1)) (γ (Fin.last (j + 1)) 0) < b (Fin.last (j + 1 + 1)) ∧
      b (Fin.last (j + 1 + 1)) <
        collarHi 1 (cutDir (j + 1)) (γ (Fin.last (j + 1)) (Fin.last _)) := by
  obtain ⟨b, hb, t, -, hs, hv, hbox⟩ := exists_of_mem_total_reindex_shearedSphere hc p
  obtain ⟨h₁, h₂⟩ := hbox (Fin.last (j + 1))
  change collarLo 1 (cutDir (j + 1)) (γ (Fin.last (j + 1)) 0) <
    p.1.1.2 (Fin.last (j + 1)) at h₁
  change p.1.1.2 (Fin.last (j + 1)) <
    collarHi 1 (cutDir (j + 1)) (γ (Fin.last (j + 1)) (Fin.last _)) at h₂
  rw [hs, Pi.add_apply, Pi.single_eq_of_ne cutDir_ne_levelDir.symm, add_zero,
    sphereIncl_snd_last] at h₁ h₂
  exact ⟨b, hb, hv, h₁, h₂⟩

include hc in
/-- **At an outer vertex of the row no point is left.** -/
theorem total_reindex_shearedSphere_row
    (hr : γ (Fin.last (j + 1)) 0 = γ (Fin.last (j + 1)) (Fin.last _))
    (h : (γ (Fin.last (j + 1)) 0 : ℕ) ≠ 1) :
    ((shearedSphere c hc).reindex φ γ f).family.total = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp ↦ ?_
  obtain ⟨b, hb, -, h₁, h₂⟩ := exists_last_of_mem_total_reindex_shearedSphere hc ⟨p, hp⟩
  rw [← hr] at h₂
  obtain ⟨i, hi⟩ : ∃ i : ℕ, ((γ (Fin.last (j + 1)) 0 : Fin _) : ℕ) = i := ⟨_, rfl⟩
  rw [hi] at h h₁ h₂
  simp only [collarLo, collarHi, cutDir, Fin.lastCases_castSucc, Fin.lastCases_last] at h₁ h₂
  obtain ⟨hb₁, hb₂⟩ := mem_Icc_of_mem_sphere hb (Fin.last (j + 1 + 1))
  rcases Nat.eq_zero_or_pos i with rfl | h'
  · norm_num at h₂
    linarith
  · have : (2 : ℝ) ≤ i := by exact_mod_cast (show 2 ≤ i by omega)
    norm_num at h₁
    linarith

include hc in
/-- **Left of the middle the values lie in the lower half.** -/
theorem value_reindex_shearedSphere_mem_lower
    (h : ∀ x, (γ (Fin.last (j + 1)) x : ℕ) ≤ 1)
    (p : ((shearedSphere c hc).reindex φ γ f).family.total) :
    (value ((shearedSphere c hc).reindex φ γ f) p).2 ∈ halfTimes (j + 1) (-1) := by
  obtain ⟨b, hb, hv, -, h₂⟩ := exists_last_of_mem_total_reindex_shearedSphere hc p
  rw [hv]
  refine sphereValue_mem_halfTimes hb (by norm_num) ?_
  obtain ⟨i, hi, e⟩ : ∃ i : ℕ, i ≤ 1 ∧
      ((γ (Fin.last (j + 1)) (Fin.last _) : Fin _) : ℕ) = i := ⟨_, h _, rfl⟩
  rw [e] at h₂
  interval_cases i <;> norm_num [collarHi, cutDir] at h₂ <;> linarith

end Reindex

section Vertex

variable (c) in
/-- **The sheared sphere at the index of a cut edge times the cube.** -/
def shearedCut (hc : ∀ s, |c s| < 1) :
    ((forgetLast (j + 2) ⋙ fieldBord (slicedType (j + 2))).obj
      (Local.Index.mk 1 (cubeCutIndex (j + 1)))).obj (op a) :=
  (shearedSphere c hc).reindex some (fun r ↦ cutCast (j + 1) r.castSucc) (𝟙 _)

variable {d : Local.Index (j + 3)} (hc : ∀ s, |c s| < 1)

/-- **The reindexings of the sheared sphere.** -/
theorem map_shearedCut (f : Local.Index.mk 1 (cubeCutIndex (j + 1)) ⟶ d) :
    ((forgetLast (j + 2) ⋙ fieldBord (slicedType (j + 2))).map f).app _ (shearedCut c hc) =
      (shearedSphere c hc).reindex (Bridge.toCanonGamma.map f.1).toFun (cutMaps f) (𝟙 _) := by
  refine (CobordismLow.Opens.fieldBord_map_apply ((forgetLast (j + 2)).map f) _).trans
    ((StructuredFamily.reindex_reindex (shearedSphere c hc) _ _ _ _ _ _).trans ?_)
  rw [Category.id_comp]
  rfl

/-- Faces of the sheared sphere. -/
theorem map_param_shearedCut (f : b ⟶ a) :
    ((forgetLast (j + 2) ⋙ fieldBord (slicedType (j + 2))).obj
      (Local.Index.mk 1 (cubeCutIndex (j + 1)))).map f.op (shearedCut c hc) =
      shearedCut (c.comp (TopologicalSimplex.map f)) (abs_comp_lt hc f) := by
  rw [shearedCut, shearedCut, ← shearedSphere_reindex_id hc f]
  refine (StructuredFamily.reindex_reindex (shearedSphere c hc) _ _ _ _ _ _).trans
    (Eq.trans ?_ (StructuredFamily.reindex_reindex (shearedSphere c hc) _ _ _ _ _ _).symm)
  congr 1

/-- With factor zero it is the cut sphere. -/
theorem shearedCut_zero (hc : ∀ s, |(0 : C(TopologicalSimplex 0, ℝ)) s| < 1) :
    shearedCut (j := j) (a := SimplexCategory.mk 0) 0 hc = cutSphere (j + 1) := by
  rw [shearedCut, shearedSphere_zero]
  rfl

include hc in
/-- **No point of the sheared sphere is left at an end.** -/
theorem total_map_shearedCut_eq_empty {z : Local.Index.mk 1 (cubePairIndex (j + 1)) ⟶ d}
    (h : IsEndFace (j + 1) (face z)) {m : ℕ} (φ : Fin 1 → Option (Fin m)) :
    ((shearedSphere c hc).reindex φ (cutMaps (cubeClip (j + 1) ≫ z)) (𝟙 _)).family.total = ∅ := by
  obtain ⟨i, v, hv, hx⟩ := h.exists_clip
  have key : ∀ x, (cutMaps (cubeClip (j + 1) ≫ z) i x : ℕ) = v := fun x ↦
    (cutMaps_cubeClip z i x).trans (hx _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
  have he : cutMaps (cubeClip (j + 1) ≫ z) i 0 = cutMaps (cubeClip (j + 1) ≫ z) i (Fin.last _) :=
    Fin.ext ((key 0).trans (key _).symm)
  induction i using Fin.lastCases with
  | last => exact total_reindex_shearedSphere_row hc he (key 0 ▸ hv rfl)
  | cast i => exact total_reindex_shearedSphere_cube hc i he

include hc in
/-- **The sheared sphere is empty at the ends.** -/
theorem isEmptyAtEnds_shearedCut :
    IsEmptyAtEnds (F := forgetLast (j + 2) ⋙ fieldBord (slicedType (j + 2)))
      (SSet.yonedaEquiv.symm (shearedCut c hc)) := fun d z hz ↦ by
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, map_shearedCut, map_shearedCut]
  have hvert : cutMaps (cubeClip (j + 1) ≫ unlabel _ ≫ z) = cutMaps (cubeClip (j + 1) ≫ z) := rfl
  rw [hvert]
  refine congrArg SSet.yonedaEquiv.symm (CobordismLow.Slices.eq_of_forall_notMem_total rfl ?_ ?_)
    <;> exact fun p ↦ (total_map_shearedCut_eq_empty hc hz _).symm ▸ notMem_empty p

include hc in
/-- **Left of the middle it lies in the lower half.** -/
theorem value_map_shearedCut_mem_lower (f : Local.Index.mk 1 (cubeCutIndex (j + 1)) ⟶ d)
    (h : ∀ x, (cutMaps f (Fin.last (j + 1)) x : ℕ) ≤ 1) :
    (halfSub (j + 1) (-1)).Mem
      (((forgetLast (j + 2) ⋙ fieldBord (slicedType (j + 2))).map f).app _ (shearedCut c hc)) := by
  rw [map_shearedCut]
  exact value_reindex_shearedSphere_mem_lower hc h

end Vertex

section Halves

/-- The times of the hemisphere before the last are zero and its first position is small. -/
theorem isLiftable_hemisphereMember (hc : ∀ s, |c s| < 1)
    (g : C(TopologicalSimplex a.len, unitInterval)) :
    IsLiftable (cutDir j) (hemisphereMember (n := j + 1) g).family
      (hemisphereMember (n := j + 1) g).family.intervals c := by
  refine IsLiftable.self one_pos (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    (fun s t ht ↦ ⟨(capLo_gap (Fin.last j) ht).1, fun v ↦ (capLo_gap (Fin.last j) ht).2 v⟩)
    fun i hi p hp v ↦ ?_
  · exact (isCapLike_hemisphereMember g).time_eq_zero p hp _
  · obtain ⟨b, hb, -, he⟩ := (mem_total_hemisphereMember g p).1 hp
    exact abs_factor_mul_lt (hc p.2) (he ▸ abs_sphereIncl_fst_zero hb)
  · obtain ⟨i', rfl⟩ := exists_castSucc_of_lt hi.le
    rw [(isCapLike_hemisphereMember g).time_eq_zero p hp i']
    exact (capLo_gap i' (by simp)).2 v

/-- So are those of the upper hemisphere. -/
theorem isLiftable_upperMember (hc : ∀ s, |c s| < 1)
    (g : C(TopologicalSimplex a.len, unitInterval)) :
    IsLiftable (cutDir j) (upperMember (n := j + 1) g).family
      (upperMember (n := j + 1) g).family.intervals c := by
  have hI : ∀ i : Fin (j + 1), (upperMember (n := j + 1) g).family.intervals i.castSucc =
      (capGrid (j + 1)).grid g i.castSucc := fun i ↦
    reverseGrid_of_ne _ _ (Fin.castSucc_ne_last i)
  refine IsLiftable.self one_pos (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun s t ht ↦ ?_)
    fun i hi p hp v ↦ ?_
  · obtain ⟨b, -, -, he⟩ := (mem_total_upperMember g p).1 hp
    rw [he]
    exact sphereIncl_snd_castSucc b _
  · obtain ⟨b, hb, -, he⟩ := (mem_total_upperMember g p).1 hp
    exact abs_factor_mul_lt (hc p.2) (he ▸ abs_sphereIncl_fst_zero hb)
  · rw [show cutDir j = (Fin.last j).castSucc from rfl, hI]
    exact ⟨(capLo_gap (Fin.last j) ht).1, fun v ↦ (capLo_gap (Fin.last j) ht).2 v⟩
  · obtain ⟨b, -, -, he⟩ := (mem_total_upperMember g p).1 hp
    obtain ⟨i', rfl⟩ := exists_castSucc_of_lt hi.le
    rw [he, sphereIncl_snd_castSucc, hI]
    exact (capLo_gap i' (by simp)).2 v

variable {c : C(TopologicalSimplex 0, ℝ)} (hc : ∀ s, |c s| < 1)
  {γ : ∀ r, Fin (boxLen (j + 1) r + 1) →o Fin (collarLen (j + 1) r.castSucc + 1)}

include hc in
/-- A part of the sheared sphere is the sheared part. -/
theorem shearedSphere_reindex_box
    {τ : StructuredFamily (fieldStructure (slicedType (j + 2))) 1 (boxLen (j + 1))
      (SimplexCategory.mk 0)}
    (e : (sphereEdge (j + 1)).reindex some γ (𝟙 _) = τ)
    (h : IsLiftable (cutDir j) τ.family τ.family.intervals c) :
    (shearedSphere c hc).reindex some γ (𝟙 _) = liftStructured τ h := by
  have e' : (sphereOver j (SimplexCategory.mk 0)).reindex some γ (𝟙 _) = τ := by
    rw [← e, sphereOver, StructuredFamily.reindex_reindex]
    congr 1
    exact Subsingleton.elim _ _
  have hJ : (sphereOver j (SimplexCategory.mk 0)).family.intervals.reindex γ (𝟙 _) =
      τ.family.intervals :=
    congrArg (fun σ ↦ σ.family.intervals) e'
  have hcc : c.comp (TopologicalSimplex.map (𝟙 (SimplexCategory.mk 0))) = c :=
    ContinuousMap.ext fun s ↦ congrArg c (by rw [TopologicalSimplex.map_id]; rfl)
  have h' : IsLiftable (cutDir j)
      ((sphereOver j (SimplexCategory.mk 0)).reindex some γ (𝟙 _)).family
      ((sphereOver j (SimplexCategory.mk 0)).family.intervals.reindex γ (𝟙 _))
      (c.comp (TopologicalSimplex.map (𝟙 (SimplexCategory.mk 0)))) := by
    rw [hJ, hcc, e']
    exact h
  exact (liftStructured_reindex _ (isLiftable_sphereOver hc) some γ γ (𝟙 _) h').trans
    (liftStructured_congr e' hJ hcc h' h)

include hc in
/-- **Below the middle of the row it is the sheared start of the lower hemisphere.** -/
theorem shearedSphere_reindex_lowerMaps :
    (shearedSphere c hc).reindex some (lowerMaps (j + 1)) (𝟙 _) =
      liftStructured (hemisphereMember (ContinuousMap.const _ 0))
        (isLiftable_hemisphereMember hc (ContinuousMap.const _ 0)) :=
  shearedSphere_reindex_box hc reindex_lowerMaps_sphereEdge _

include hc in
/-- **Above the middle of the row it is the sheared start of the upper hemisphere.** -/
theorem shearedSphere_reindex_upperMaps :
    (shearedSphere c hc).reindex some (upperMaps (j + 1)) (𝟙 _) =
      liftStructured (upperMember (ContinuousMap.const _ 0))
        (isLiftable_upperMember hc (ContinuousMap.const _ 0)) :=
  shearedSphere_reindex_box hc reindex_upperMaps_sphereEdge _

include hc in
/-- **The sheared start of the upper hemisphere lies in the upper half.** -/
theorem value_liftStructured_upperMember_mem
    (p : (liftStructured (upperMember (ContinuousMap.const _ 0))
      (isLiftable_upperMember (j := j) hc (ContinuousMap.const _ 0))).family.total) :
    (value (liftStructured (upperMember (ContinuousMap.const _ 0))
      (isLiftable_upperMember (j := j) hc (ContinuousMap.const _ 0))) p).2 ∈ halfTimes (j + 1) 1 :=
  value_upperMember_mem (ContinuousMap.const _ 0) ⟨_, ((mem_total_liftFamily
    (isLiftable_upperMember (j := j) hc (ContinuousMap.const _ 0))).1 p.2).1⟩

end Halves

end CobordismGeneral.Values
