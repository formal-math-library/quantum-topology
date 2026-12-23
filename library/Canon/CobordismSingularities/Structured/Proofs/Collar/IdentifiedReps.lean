import Canon.CobordismSingularities.Proofs.Excision.BandMove
import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassDoubles
import Canon.CobordismSingularities.Structured.Proofs.Collar.ShadowUnique
import Canon.CobordismSingularities.Structured.Proofs.Excision.CollarSegment
import Canon.CobordismSingularities.Structured.Proofs.Excision.ConfigPush
import Canon.CobordismSingularities.Structured.Proofs.Excision.Walls

/-!
# The moved representatives of an identification

The moved points of a class configuration use only the coordinates of the collar, and over one of
them the representatives differ by rotations, as do their identifications; so one class of a
representative lies over each point, and points of different parts are different.  A folded point
in the product of such a representative with its link lies over the point of the collar of it.

## Main results

* `CobordismSingularities.Collar.IsIdentification.exists_smul_eq`: one class over each point.
* `CobordismSingularities.Collar.eq_collarPoint_of_mem_productSet`: the point of the collar.
* `CobordismSingularities.Collar.IsIdentification.isCollarRep`: the representatives of collars.
-/

open Set Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (IsPointSupported collarCoords coordPart fold)
open CobordismSingularities.Structured.Excision (ConfigShape ConfigValue StratumRep IsWalls
  IsCollarRep IsRegularWalls foldedPoint productSet)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

/-- Moving keeps the first vectors of a frame together, so it commutes with rotations. -/
theorem moveFrame_pointRotate {n k : ℕ} (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)
    (v : Excision.ConfigValue (pointShape n k)) :
    moveFrame k (pointRotate g v).2 = Structured.Excision.padSMul g (moveFrame k v.2) := by
  show _ = Structured.Excision.padSMul g (fun d ↦ moveVector n k (v.2 d))
  rw [Structured.Excision.padSMul_map]
  funext d
  show moveVector n k ((pointRotate g v).2 d) = moveVector n k (Structured.Excision.padSMul g v.2 d)
  rw [pointRotate_snd_apply]
  rfl

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {ω : Point n a.len → X.Frame (Fin.last k).succ → Structured.Excision.Walls n}
  {β β' : Fin m} {c : ℕ} {z z' : Point n a.len × StratumRep X (Fin.last k).succ}

/-- A moved point with a representative, identified. -/
theorem mem_identifiedReps_iff :
    z ∈ identifiedReps σ ω β c ↔
      (z.1, (z.2.vec, z.2.frame)) ∈ movedLift σ β c ∧ z.2.walls = ω z.1 z.2.frame := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨hw, rfl⟩
  · rintro ⟨h, hw⟩
    exact ⟨(z.1, (z.2.vec, z.2.frame)), h,
      Prod.ext rfl (Structured.Excision.Rep.ext rfl rfl hw.symm)⟩

/-- Any representative of a moved class may be taken. -/
theorem smul_mem_movedLift
    {w : Point n a.len × ((Fin n → Ambient n) × X.Frame (Fin.last k).succ)}
    (hw : w ∈ movedLift σ β c) (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) :
    (w.1, (Structured.Excision.padSMul g w.2.1, g • w.2.2)) ∈ movedLift σ β c := by
  obtain ⟨zS, ⟨p, hp, hv, he⟩, hc, h₁, h₂⟩ := hw
  refine ⟨(zS.1, (pointRotate g zS.2.1, g • zS.2.2)),
    ⟨p, hp, hv.trans (classMk_pointRotate g _ _).symm, he⟩, hc, h₁, ?_⟩
  rw [h₂, moveFrame_pointRotate]

/-- Any representative of an identified class may be taken. -/
theorem IsIdentification.smul_mem (hω : IsIdentification σ ω) (hz : z ∈ identifiedReps σ ω β c)
    (g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ) :
    (z.1, g • z.2) ∈ identifiedReps σ ω β c := by
  obtain ⟨h, hw⟩ := mem_identifiedReps_iff.1 hz
  refine mem_identifiedReps_iff.2 ⟨smul_mem_movedLift h g, ?_⟩
  show Structured.Excision.rotWalls g z.2.walls = ω z.1 (g • z.2.frame)
  rw [hw]
  exact (hω.smul β c _ h g).symm

/-- A moved point over a lift of a class configuration is one moved point of a supported lift. -/
theorem IsClassConfigPart.exists_mem_of_identifiedReps (hk : k < n) (h : IsClassConfigPart σ β)
    (hz : z ∈ identifiedReps σ ω β c) :
    ∃ zS ∈ liftStrata σ β, IsPointSupported (zS.1, zS.2.1) ∧ Excision.codim zS.2.1 = c ∧
      z.1 = ((collarMove k zS.1.1.1, zS.1.1.2), zS.1.2) ∧ z.2.vec = moveFrame k zS.2.1.2 ∧
      z.2.frame = zS.2.2 := by
  obtain ⟨⟨zS, hS, hc, h₁, h₂⟩, -⟩ := mem_identifiedReps_iff.1 hz
  exact ⟨zS, hS, h.isPointSupported hk hS, hc, h₁, congrArg Prod.fst h₂, congrArg Prod.snd h₂⟩

/-- The codimension of a moved point is one of the two. -/
theorem eq_or_eq_of_mem_identifiedReps (hz : z ∈ identifiedReps σ ω β c) :
    c = k ∨ c = k + 1 := by
  obtain ⟨⟨zS, -, hc, -⟩, -⟩ := mem_identifiedReps_iff.1 hz
  exact hc ▸ codim_pointShape zS.2.1

/-- A moved point uses only the coordinates of the collar. -/
theorem apply_eq_zero_of_mem_identifiedReps (hz : z ∈ identifiedReps σ ω β c) {p : ℕ}
    (hp : p ∉ collarCoords k) : z.1.1.1 p = 0 := by
  obtain ⟨⟨zS, -, -, h₁, -⟩, -⟩ := mem_identifiedReps_iff.1 hz
  rw [h₁]
  exact collarMove_eq_zero _ hp

/-- The radial coordinate of a moved point is not negative. -/
theorem IsClassConfigPart.nonneg_of_mem_identifiedReps (hk : k < n) (h : IsClassConfigPart σ β)
    (hz : z ∈ identifiedReps σ ω β c) : 0 ≤ z.1.1.1 0 := by
  obtain ⟨zS, hS, hs, hc, h₁, -⟩ := h.exists_mem_of_identifiedReps hk hz
  rw [h₁]
  show 0 ≤ collarMove k zS.1.1.1 0
  rw [Excision.collarMove_apply_zero]
  rcases eq_or_eq_of_mem_identifiedReps hz with rfl | rfl
  · exact (h.mem_classDouble_of_mem_liftStrata hk.le hS hc).2 0 (by omega)
  · rw [h.classDouble_support (h.mem_classDouble_of_mem_liftStrata (by omega) hS hc).1
      (fun h' ↦ h'.elim (fun h ↦ by omega) fun h ↦ by omega)]

/-- A moved point of the deepest stratum uses only the coordinates of that stratum. -/
theorem IsClassConfigPart.apply_eq_zero_top (hk : k < n) (h : IsClassConfigPart σ β)
    (hz : z ∈ identifiedReps σ ω β (k + 1)) {p : ℕ} (hp : p ∉ stratumCoords (k + 1) (k + 1)) :
    z.1.1.1 p = 0 := by
  obtain ⟨zS, hS, -, hc, h₁, -⟩ := h.exists_mem_of_identifiedReps hk hz
  rw [h₁]
  exact collarMove_eq_zero_of_notMem_top
    (h.classDouble_support (h.mem_classDouble_of_mem_liftStrata (by omega) hS hc).1
      (fun h' ↦ h'.elim (fun h ↦ by omega) fun h ↦ by omega)) hp

/-- Moved points of one codimension over one point come from one point of the stratum. -/
theorem IsClassConfig.exists_eq_of_fst_eq (hk : k < n) (hσ : IsClassConfig σ)
    (hz : z ∈ identifiedReps σ ω β c) (hz' : z' ∈ identifiedReps σ ω β' c) (he : z.1 = z'.1) :
    ∃ w : Point n a.len, ∃ hw : w ∈ classDouble σ β c, ∃ hw' : w ∈ classDouble σ β' c, ∃ v v' u u',
      value σ ⟨_, σ.family.mem_total_of_mem_part hw⟩ = classMk v u ∧
      value σ ⟨_, σ.family.mem_total_of_mem_part hw'⟩ = classMk v' u' ∧
      z.2.vec = moveFrame k v.2 ∧ z.2.frame = u ∧ z'.2.vec = moveFrame k v'.2 ∧
      z'.2.frame = u' := by
  obtain ⟨zS, hS, hs, hc, h₁, h₂, h₃⟩ := (hσ β).exists_mem_of_identifiedReps hk hz
  obtain ⟨zS', hS', hs', hc', h₁', h₂', h₃'⟩ := (hσ β').exists_mem_of_identifiedReps hk hz'
  have hcn : c ≤ n := by rcases eq_or_eq_of_mem_identifiedReps hz with rfl | rfl <;> omega
  obtain ⟨hw, hv⟩ := (hσ β).exists_place_of_mem_liftStrata hcn hS hc
  obtain ⟨hw', hv'⟩ := (hσ β').exists_place_of_mem_liftStrata hcn hS' hc'
  obtain ⟨wS', vS'⟩ := zS'
  obtain rfl : wS' = zS.1 := by
    rw [h₁, h₁'] at he
    simp only [Prod.ext_iff] at he
    exact Prod.ext (Prod.ext (collarMove_injOn hs'.1 hs.1 he.1.1.symm) he.1.2.symm) he.2.symm
  exact ⟨_, hw, hw', _, _, _, _, hv, hv', h₂, h₃, h₂', h₃'⟩

/-- **Points of different parts are different.** -/
theorem IsClassConfig.eq_of_fst_eq (hk : k < n) (hσ : IsClassConfig σ)
    (hz : z ∈ identifiedReps σ ω β c) (hz' : z' ∈ identifiedReps σ ω β' c) (he : z.1 = z'.1) :
    β = β' := by
  obtain ⟨w, hw, hw', -⟩ := hσ.exists_eq_of_fst_eq hk hz hz' he
  by_contra hne
  exact Set.disjoint_left.1 (σ.family.disjoint hne) hw hw'

/-- **One class over each point.** The representatives over one point differ by rotations. -/
theorem IsIdentification.exists_smul_eq (hk : k < n) (hσ : IsClassConfig σ)
    (hω : IsIdentification σ ω) (hz : z ∈ identifiedReps σ ω β c)
    (hz' : z' ∈ identifiedReps σ ω β' c) (he : z.1 = z'.1) :
    ∃ g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ, g • z.2 = z'.2 := by
  obtain ⟨w, hw, hw', v, v', u, u', hv, hv', h₂, h₃, h₂', h₃'⟩ :=
    hσ.exists_eq_of_fst_eq hk hz hz' he
  obtain ⟨g, hg, hgu⟩ : ∃ g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ,
      pointRotate g v = v' ∧ g • u = u' := classMk_eq_classMk_iff.1 (hv.symm.trans hv')
  refine ⟨g, Structured.Excision.Rep.ext (by rw [← hgu, ← h₃] at h₃'; exact h₃'.symm) ?_ ?_⟩
  · show Structured.Excision.padSMul g z.2.vec = z'.2.vec
    rw [h₂, h₂', ← hg, moveFrame_pointRotate]
  · rw [(mem_identifiedReps_iff.1 hz').2, ← he,
      show (g • z.2).walls = _ from (mem_identifiedReps_iff.1 (hω.smul_mem hz g)).2]
    show ω z.1 (g • z.2.frame) = _
    rw [h₃', h₃]
    exact congrArg (ω z.1) hgu

/-- The vectors of an identified representative of codimension `c` lie in the collar, and are
`n - c` independent vectors. -/
theorem IsClassConfigPart.vec_of_mem_identifiedReps (hk : k < n) (h : IsClassConfigPart σ β)
    (hz : z ∈ identifiedReps σ ω β c) :
    LinearIndependent ℝ (fun d : Fin (n - c) ↦ z.2.vec (d.castLE (Nat.sub_le _ _))) ∧
      ∀ q : Fin n, (∀ p ∉ collarCoords k, (z.2.vec q).1 p = 0) ∧ (n - c ≤ q → z.2.vec q = 0) := by
  obtain ⟨zS, hS, hs, hc, -, h₂, -⟩ := h.exists_mem_of_identifiedReps hk hz
  have hcn : c ≤ n := by rcases eq_or_eq_of_mem_identifiedReps hz with rfl | rfl <;> omega
  obtain ⟨hli, hd⟩ := h.frame_mem_liftStrata hcn hS hc
  rw [h₂]
  refine ⟨?_, fun q ↦ ⟨fun p hp ↦ collarMove_eq_zero _ hp, fun hq ↦ ?_⟩⟩
  · -- moving is injective on the coordinates of the double
    show LinearIndependent ℝ ((moveVector n k) ∘ fun d : Fin (n - c) ↦
      zS.2.1.2 (d.castLE (Nat.sub_le _ _)))
    refine hli.map ?_
    let S : Submodule ℝ (Ambient n) :=
      { carrier := {e | ∀ p ∉ stratumCoords (k + 1) k, e.1 p = 0}
        add_mem' := fun h h' p hp ↦ by simp [h p hp, h' p hp]
        zero_mem' := fun _ _ ↦ rfl
        smul_mem' := fun b e h p hp ↦ by simp [h p hp] }
    refine Submodule.disjoint_def.2 fun e he h0 ↦ ?_
    have heS : e ∈ S := Submodule.span_le.2
      (by rintro _ ⟨d, rfl⟩; exact hs.2 (d.castLE (Nat.sub_le _ _))) he
    refine Prod.ext (collarMove_injOn heS (fun _ _ ↦ rfl) ?_)
      (congrArg (fun e : Ambient n ↦ e.2) (LinearMap.mem_ker.1 h0) :)
    refine (congrArg (fun e : Ambient n ↦ e.1) (LinearMap.mem_ker.1 h0) :).trans ?_
    exact (push_zero (wallCoord_injective k)).symm
  · show moveVector n k (zS.2.1.2 q) = 0
    rw [(hd q).2 hq, map_zero]

/-- **The representatives of the collar.** -/
theorem IsIdentification.isCollarRep (hk : k < n) (h : IsClassConfigPart σ β)
    (hω : IsIdentification σ ω) (hz : z ∈ identifiedReps σ ω β k) : IsCollarRep z.2 := by
  obtain ⟨hli, hv⟩ := h.vec_of_mem_identifiedReps hk hz
  refine ⟨hli, hv, fun j ↦ IsRegularWalls.comap (hω.regular j) (φ := fun _ : Unit ↦ z.1)
    continuous_const
    fun w hw ↦ ⟨β, k, z, hz, rfl, hw.1.symm, hw.2⟩⟩

/-! ### Products of representatives of the collar with links -/

/-- The coordinates of the collar are missed by the link. -/
theorem notMem_range_linkCoord_of_mem_collarCoords {p : ℕ} (hp : p ∈ collarCoords k) :
    p ∉ range (linkCoord (k + 1) k) :=
  Set.disjoint_left.1 (disjoint_range_wallCoord k) (range_wallCoord k ▸ hp)

/-- **The point of the collar.** A folded point in the product of a representative over a point of
the collar with its link lies over this point. -/
theorem eq_collarPoint_of_mem_productSet {l : ℕ} {w : Point n l}
    {r : StratumRep X (Fin.last k).succ} {p : Point n l} {v : ConfigValue X}
    (hr : IsWalls (Fin.last k) r) (hw : ∀ q ∉ collarCoords k, w.1.1 q = 0)
    (hp : foldedPoint p v ∈ productSet (Fin.last k) {(w, r)}) : Excision.collarPoint k p = w := by
  have hc : Structured.Excision.codim v ≤ k := Structured.Excision.codim_le_of_mem_productSet hp
  obtain ⟨_, rfl, j, e, r₁, -, pt, r', hover, h₁, -⟩ := hp
  have he : fold (k + 1 - Structured.Excision.codim v) (coordPart n p.1.1) = pt + w.1.1 :=
    (congrArg (fun q : Point n l ↦ q.1.1) h₁ :)
  refine Prod.ext (Prod.ext (funext fun q ↦ ?_) (congrArg (fun q : Point n l ↦ q.1.2) h₁ :))
    (congrArg Prod.snd h₁ :)
  show (collarCoords k).indicator (fold 1 (coordPart n p.1.1)) q = w.1.1 q
  by_cases hq : q ∈ collarCoords k
  · rw [indicator_of_mem hq, ← Excision.fold_eq_fold_one (c := k + 1 - Structured.Excision.codim v)
        (by omega) (Nat.sub_le _ _) hq, he,
      Pi.add_apply, hr.offset_eq_zero rfl hover (notMem_range_linkCoord_of_mem_collarCoords hq),
      zero_add]
  · rw [indicator_of_notMem hq, hw q hq]

end CobordismSingularities.Collar
