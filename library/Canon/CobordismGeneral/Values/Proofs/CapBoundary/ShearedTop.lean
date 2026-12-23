import Canon.CobordismGeneral.Values.Proofs.CapBoundary.ShearedCorner
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.SphereHalves
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.UpperShear

/-!
# The common top of the sheared caps at the start

Over a face of the corner whose last time runs through the middle interval only, the lower and the
upper hemisphere at the start are the same band of the sphere, also after the shear.  So there the
sheared start of the lower hemisphere is its own upper image.

## Main results

* `CobordismGeneral.Values.mem_hemisphereMember_reversePoint_iff`,
  `flipLast_value_hemisphereMember_zero`: the band is symmetric.
* `CobordismGeneral.Values.upperImageMap_shearedFamily_eq_self`: **the common top.**
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow (Local.Index)
open CobordismLow.Local (Index.mk vertexMap)
open CobordismLow.Opens (value)
open CobordismGeneral.Slices (slicedType)
open CobordismGeneral.Generation (cubePairIndex cubeCorner lastFace)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Values

variable {j n : ℕ} {a : SimplexCategory}

/-- Within one half of the middle the lower hemisphere is symmetric. -/
theorem mem_hemisphereMember_reversePoint_iff (g : C(TopologicalSimplex a.len, I))
    {p : Point (n + 1) a.len} (h : |p.1.2 (Fin.last n)| < 1 / 2) :
    reversePoint (Fin.last n) p ∈ (hemisphereMember (n := n) g).family.total ↔
      p ∈ (hemisphereMember (n := n) g).family.total := by
  obtain ⟨h₁, h₂⟩ := _root_.abs_lt.1 h
  have key : reversePoint (Fin.last n) p ∈ (hemisphereMember (n := n) g).family.total ↔
      p ∈ (upperMember (n := n) g).family.total :=
    (mem_total_reverseFamily (Fin.last n)).symm
  rw [key, mem_total_upperMember, mem_total_hemisphereMember]
  constructor <;> rintro ⟨b, hb, -, he⟩ <;> refine ⟨b, hb, ?_, he⟩ <;>
    rw [← sphereIncl_snd_last b, ← he] <;> assumption

/-- At the start the reflected value of the lower hemisphere is its value. -/
theorem flipLast_value_hemisphereMember_zero {p : Point (n + 1) 0}
    (hp : p ∈ (hemisphereMember (n := n) (a := ⦋0⦌) (ContinuousMap.const _ 0)).family.total)
    (hp' : reversePoint (Fin.last n) p ∈
      (hemisphereMember (n := n) (a := ⦋0⦌) (ContinuousMap.const _ 0)).family.total) :
    flipLast ((slicedType (n + 1)).map
        (reflectTimes (Fin.last n) : Ambient (n + 1) →ₗ[ℝ] Ambient (n + 1))
        (value (hemisphereMember (n := n) (a := ⦋0⦌) (ContinuousMap.const _ 0)) ⟨_, hp'⟩)) =
      value (hemisphereMember (n := n) (a := ⦋0⦌) (ContinuousMap.const _ 0)) ⟨p, hp⟩ := by
  obtain ⟨k₁, k₂⟩ := value_hemisphereMember_zero (n := n) (a := ⦋0⦌) (ContinuousMap.const _ 0)
    ⟨p, hp⟩ rfl
  have hu : p ∈ (upperMember (n := n) (a := ⦋0⦌) (ContinuousMap.const _ 0)).family.total :=
    (mem_total_reverseFamily (Fin.last n)).2 hp'
  have e := reindex_upperMaps_sphereEdge (n := n)
  have hs : p ∈ ((sphereEdge n).reindex some (upperMaps n)
      (𝟙 (SimplexCategory.mk 0))).family.total := by
    rw [e]
    exact hu
  obtain ⟨h₁, h₂⟩ := value_sphereEdge_coords
    (CobordismLow.Opens.basePoint (sphereEdge n) some (upperMaps n)
      (𝟙 (SimplexCategory.mk 0)) ⟨p, hs⟩)
  refine Eq.trans (show _ = value (upperMember (n := n) (ContinuousMap.const _ 0)) ⟨p, hu⟩ from
    rfl) ?_
  exact (StructuredFamily.value_congr e hs hu).symm.trans
    (Prod.ext (h₁.trans k₁.symm) (Subtype.ext (h₂.trans k₂.symm)))

variable {d : Local.Index (j + 2)} {z : Index.mk 1 (cubePairIndex j) ⟶ d}

/-- Over such a face the intervals are symmetric in the last time. -/
theorem reverseGrid_cutFaceGrid (hz : CobordismLow.Local.face z ∈ cubeCorner j)
    (h1 : (lastFace j (CobordismLow.Local.face z)).1 1 ⊆ {1}) (a : SimplexCategory) :
    reverseGrid (Fin.last (j + 1)) (cutFaceGrid z a) = cutFaceGrid z a := by
  obtain ⟨-, φ₁, -, -, -, hφ₁, -, -, e₁⟩ := exists_cornerVertices hz
  have hm : ∀ y, φ₁ y = 1 := fun y ↦ Finset.mem_singleton.1 (h1 (hφ₁ y))
  refine funext fun i ↦ ?_
  rcases eq_or_ne i (Fin.last (j + 1)) with rfl | hi
  · rw [reverseGrid_self]
    refine IntervalFamily.ext (funext fun y ↦ funext fun s ↦ ?_)
      (funext fun y ↦ funext fun s ↦ ?_)
    · change -(cutFaceGrid z a (Fin.last (j + 1))).hi y.rev s = _
      rw [(e₁ a _ s).2, (e₁ a _ s).1, hm, hm]
      rfl
    · change -(cutFaceGrid z a (Fin.last (j + 1))).lo y.rev s = _
      rw [(e₁ a _ s).1, (e₁ a _ s).2, hm, hm]
      simp
  · rw [reverseGrid_of_ne _ _ hi]

/-- The last time of a point over such a face is less than one half in size. -/
theorem abs_last_lt_of_mem_box (hz : CobordismLow.Local.face z ∈ cubeCorner j)
    (h1 : (lastFace j (CobordismLow.Local.face z)).1 1 ⊆ {1}) {p : Point (j + 2) a.len}
    (hp : timeParam p ∈ (cutFaceGrid z a).box) : |p.1.2 (Fin.last (j + 1))| < 1 / 2 := by
  obtain ⟨-, φ₁, -, -, -, hφ₁, -, -, e₁⟩ := exists_cornerVertices hz
  have hm : ∀ y, φ₁ y = 1 := fun y ↦ Finset.mem_singleton.1 (h1 (hφ₁ y))
  obtain ⟨h₁, h₂⟩ := hp (Fin.last (j + 1))
  change _ < p.1.2 (Fin.last (j + 1)) at h₁
  change p.1.2 (Fin.last (j + 1)) < _ at h₂
  rw [(e₁ _ _ _).1, hm] at h₁
  rw [(e₁ _ _ _).2, hm] at h₂
  exact _root_.abs_lt.2 ⟨by simpa using h₁, by simpa using h₂⟩

/-- The parts of a reindexing along all of the boxes. -/
theorem mem_part_reindex_id {N m m' : ℕ} {k : Fin N → ℕ}
    (τ : BordismFamily N m k a.len) (φ : Fin m → Option (Fin m')) {β : Fin m'}
    {p : Point N a.len} :
    p ∈ (τ.reindex φ (fun _ ↦ OrderHom.id) (𝟙 a)).part β ↔
      ∃ γ, φ γ = some β ∧ p ∈ τ.part γ := by
  refine ⟨fun ⟨_, γ, hγ, h⟩ ↦ ⟨γ, hγ, by simpa using h⟩,
    fun ⟨γ, hγ, h⟩ ↦ ⟨?_, γ, hγ, by simpa using h⟩⟩
  rw [IntervalGrid.reindex_id]
  exact (τ.isBordismFamily γ).mem_box p h

/-- **The common top.**  Over a face whose last time runs through the middle interval only, the
sheared start of the lower hemisphere is its own upper image. -/
theorem upperImageMap_shearedFamily_eq_self (hz : CobordismLow.Local.face z ∈ cubeCorner j)
    (h1 : (lastFace j (CobordismLow.Local.face z)).1 1 ⊆ {1}) :
    ((upperImageMap (j + 1)).app d).app (op ⦋0⦌)
        (shearedFamily z hz (hemisphereMember (a := ⦋0⦌) (ContinuousMap.const _ 0))
          (isCapLike_hemisphereMember _)) =
      shearedFamily z hz (hemisphereMember (a := ⦋0⦌) (ContinuousMap.const _ 0))
        (isCapLike_hemisphereMember _) := by
  have hne : cutDir j ≠ Fin.last (j + 1) := cutDir_ne_levelDir
  refine StructuredFamily.eq_of_value_eq (k := fun i ↦ (d.2.unop i).len)
    (BordismFamily.ext (reverseGrid_cutFaceGrid hz h1 _) (funext fun β ↦ Set.ext fun p ↦ ?_))
    fun p hp hp' ↦ ?_
  · let τ := ((hemisphereMember (n := j + 1) (a := ⦋0⦌) (ContinuousMap.const _ 0)).family.reindex
      (Bridge.toCanonGamma.map z.1).toFun (fun _ ↦ OrderHom.id) (𝟙 _))
    change (liftPoint (cutDir j) (-halfShear 0) (reversePoint (Fin.last (j + 1)) p) ∈ τ.part β ∧
        timeParam (reversePoint (Fin.last (j + 1)) p) ∈ (cutFaceGrid z ⦋0⦌).box) ↔
      liftPoint (cutDir j) (-halfShear 0) p ∈ τ.part β ∧ timeParam p ∈ (cutFaceGrid z ⦋0⦌).box
    rw [liftPoint_reversePoint hne, ← timeParam_mem_box_reverseGrid,
      reverseGrid_cutFaceGrid hz h1]
    refine and_congr_left fun hb ↦ ?_
    refine (mem_part_reindex_id (a := ⦋0⦌) _ _).trans (Iff.trans ?_
      (mem_part_reindex_id (a := ⦋0⦌) _ _).symm)
    have hl : |(liftPoint (cutDir j) (-halfShear 0) p).1.2 (Fin.last (j + 1))| < 1 / 2 := by
      rw [show (liftPoint (cutDir j) (-halfShear 0) p).1.2 (Fin.last (j + 1)) =
        p.1.2 (Fin.last (j + 1)) from liftTime_snd_of_ne _ _ _ hne.symm]
      exact abs_last_lt_of_mem_box hz h1 hb
    refine exists_congr fun γ ↦ and_congr_right fun _ ↦ ?_
    obtain rfl : γ = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [← mem_total_iff_mem_part, ← mem_total_iff_mem_part]
    exact mem_hemisphereMember_reversePoint_iff _ hl
  · refine (congrArg flipLast (map_reflectTimes_map_liftTime hne _ _)).trans
      ((flipLast_map _ _).trans (congrArg ((slicedType (j + 2)).map _) ?_))
    obtain ⟨hr, -, -⟩ := mem_total_shearedFamily hz _ _ ((mem_total_reverseFamily _).1 hp)
    obtain ⟨hq, -, -⟩ := mem_total_shearedFamily hz _ _ hp'
    rw [liftPoint_reversePoint hne] at hr
    refine Eq.trans ?_ (flipLast_value_hemisphereMember_zero hq hr)
    refine congrArg (fun x ↦ flipLast ((slicedType (j + 2)).map _ x)) ?_
    have e : ((liftPoint (cutDir j) (-halfShear 0) (reversePoint (Fin.last (j + 1)) p)).1,
        TopologicalSimplex.map (𝟙 ⦋0⦌)
          (liftPoint (cutDir j) (-halfShear 0) (reversePoint (Fin.last (j + 1)) p)).2) =
        reversePoint (Fin.last (j + 1)) (liftPoint (cutDir j) (-halfShear 0) p) :=
      Eq.trans (b := liftPoint (cutDir j) (-halfShear 0) (reversePoint (Fin.last (j + 1)) p))
        (Prod.ext rfl (Subsingleton.elim _ _)) (liftPoint_reversePoint hne (-halfShear 0) p)
    exact congrArg ((hemisphereMember (n := j + 1) (a := ⦋0⦌) (ContinuousMap.const _ 0)).str :
      TangentField (slicedType (j + 2)) _).value (Subtype.ext e)

end CobordismGeneral.Values
