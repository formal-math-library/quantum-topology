import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.Frames
import Canon.CobordismSingularities.Proofs.Excision.StandInFamily
import Canon.CobordismSingularities.Proofs.Excision.TopCompressed
import Canon.CobordismSingularities.Proofs.Excision.WallBack

/-!
# The family of the point datum in a collar part

A family all of whose parts are collar parts at a label with a point of the link, with compressed
top strata, gives a family of the point datum: over each part the doubles of the collar factor and
of the wall read back, with stand-ins, and at each point the frames read back from the values.

## Main definitions

* `CobordismSingularities.Excision.decodePart`: the points.
* `CobordismSingularities.Excision.decodeValue`: their values.

## Main results

* `CobordismSingularities.Excision.isBordismFamily_decodePart`: they form families.
* `CobordismSingularities.Excision.continuous_decodeValue`: the values are continuous.
-/

open Set Filter Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Collar (pointShape collarBack collarMove wallCoord wallCoord_injective)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

variable {n k l : ℕ} {X : SingularityShape n (k + 1)} {m : ℕ} {K : Fin n → ℕ}
  {a : SimplexCategory}

/-- A point of the wall of the point datum, moved to the top stratum. -/
def moveWall (k : ℕ) (u : Point n l) : Point n l :=
  ((collarMove k u.1.1, u.1.2), u.2)

/-- A frame near the top stratum read back as one of the wall of the point datum. -/
def backFrame (k : ℕ) (f : Fin n → Ambient n) : Fin n → Ambient n :=
  fun q ↦ (collarBack k (f q).1, (f q).2)

/-- The frame of a value at a point of a double, and zero outside. -/
def doubleFrame (τ : StructuredFamily (fieldStructure (configType X)) m K a) (i : ℕ)
    (q : Point n a.len) : Fin n → Ambient n :=
  @dite _ (placePoint i q ∈ τ.family.total) (Classical.propDecidable _)
    (fun h ↦ (doubleValue τ i ⟨q, h⟩).2) fun _ ↦ 0

/-- At a point of a double the frame is that of its value. -/
theorem doubleFrame_eq {τ : StructuredFamily (fieldStructure (configType X)) m K a} {i : ℕ}
    {β : Fin m} {q : Point n a.len} (h : q ∈ doublePart τ β i) :
    doubleFrame τ i q = (doubleValue τ i ⟨q, τ.family.mem_total_of_mem_part h⟩).2 :=
  dif_pos (τ.family.mem_total_of_mem_part h)

variable (τ : StructuredFamily (fieldStructure (configType X)) m K a) (j : Fin (k + 1))
  (e : ℕ → ℝ)
  (C : EuclideanSpace ℝ (Fin (n - (k + 1) + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n - (j : ℕ))))

/-- The doubles of the configuration of the point datum in a part: the collar factor above the
position `e` and the wall read back. -/
def decodeDouble (β : Fin m) : Fin 2 → Set (Point n a.len) :=
  ![factorDouble k e (doublePart τ β j), wallBack k (doublePart τ β (k + 1))]

/-- The points of the configuration of the point datum in a part. -/
def decodePart (β : Fin m) : Set (Point n a.len) :=
  ⋃ i : Fin 2, standInPoints n (k + i) (decodeDouble τ j e β i)

/-- The value at a point of the configuration of the point datum. -/
def decodeValue (p : Point n a.len) : ConfigValue (pointShape n k) :=
  if p.1.1 0 = k then
    (WithTopology.toTopology ⊥ ⟨(Fin.last k).castSucc, ⟨le_rfl⟩⟩,
      factorFrame k C (doubleFrame τ j (overLink k e (dropPoint p))))
  else
    (WithTopology.toTopology ⊥ ⟨(Fin.last k).succ, ⟨k.le_succ⟩⟩,
      backFrame k (doubleFrame τ (k + 1) (moveWall k (dropPoint p))))

variable {τ j e C}

/-- The points by their codimensions. -/
theorem mem_decodePart_iff {β : Fin m} {p : Point n a.len} :
    p ∈ decodePart τ j e β ↔
      (IsStandIn n k p.1.1 ∧ dropPoint p ∈ factorDouble k e (doublePart τ β j)) ∨
      (IsStandIn n (k + 1) p.1.1 ∧ dropPoint p ∈ wallBack k (doublePart τ β (k + 1))) := by
  simp [decodePart, decodeDouble, mem_iUnion, Fin.exists_fin_two, standInPoints]

/-- The values of the points of codimension `k`. -/
theorem decodeValue_of_factor {p : Point n a.len} (h : IsStandIn n k p.1.1) :
    decodeValue τ j e C p = (WithTopology.toTopology ⊥ ⟨(Fin.last k).castSucc, ⟨le_rfl⟩⟩,
      factorFrame k C (doubleFrame τ j (overLink k e (dropPoint p)))) :=
  if_pos h.tag

/-- The values of the points of the wall. -/
theorem decodeValue_of_wall {p : Point n a.len} (h : IsStandIn n (k + 1) p.1.1) :
    decodeValue τ j e C p = (WithTopology.toTopology ⊥ ⟨(Fin.last k).succ, ⟨k.le_succ⟩⟩,
      backFrame k (doubleFrame τ (k + 1) (moveWall k (dropPoint p)))) :=
  if_neg fun h' ↦ by
    have := Nat.cast_injective (R := ℝ) (h.tag.symm.trans h')
    omega

/-- Moving a point above a position is continuous. -/
theorem continuous_overLink (k : ℕ) (e : ℕ → ℝ) :
    Continuous (overLink (n := n) (l := l) k e) :=
  (((((Collar.continuous_moveCoord (wallCoord_injective k) (Collar.bulkCoord k)).comp
    (continuous_fst.comp continuous_fst))).add continuous_const).prodMk
      (continuous_snd.comp continuous_fst)).prodMk continuous_snd

/-- Moving a point of the wall is continuous. -/
theorem continuous_moveWall (k : ℕ) : Continuous (moveWall (n := n) (l := l) k) :=
  (((Collar.continuous_moveCoord (wallCoord_injective k) (Collar.bulkCoord k)).comp
    (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_fst)).prodMk continuous_snd

/-- The frames of values on doubles are continuous along maps into them. -/
theorem continuous_doubleFrame_comp {Q : Type*} [TopologicalSpace Q] {i : ℕ}
    {g : Q → Point n a.len} (hg : Continuous g) (h : ∀ q, placePoint i (g q) ∈ τ.family.total) :
    Continuous fun q ↦ doubleFrame τ i (g q) :=
  (continuous_snd.comp (continuous_doubleValue.comp (hg.subtype_mk h))).congr
    fun q ↦ by simp [doubleFrame, dif_pos (h q)]

/-- Reading back a frame is continuous. -/
theorem continuous_backFrame (k : ℕ) : Continuous (backFrame (n := n) k) :=
  continuous_pi fun q ↦
    (((Collar.continuous_moveCoord (Collar.bulkCoord_injective k) (wallCoord k)).comp
      (continuous_fst.comp (continuous_apply q)))).prodMk (continuous_snd.comp (continuous_apply q))

/-- The frame of a factor is continuous in the vectors. -/
theorem continuous_factorFrame : Continuous (factorFrame k C) := by
  refine continuous_pi fun q ↦ ?_
  unfold factorFrame
  by_cases hq : (q : ℕ) < n - (k + 1) + 1
  · simp only [dif_pos hq]
    have h : Continuous fun v : Fin n → Ambient n ↦
        ∑ d, C (EuclideanSpace.single ⟨q, hq⟩ (1 : ℝ)) d • v (d.castLE (Nat.sub_le n j)) :=
      continuous_finsetSum _ fun d _ ↦ by fun_prop
    exact ((Collar.continuous_moveCoord (Collar.bulkCoord_injective k) (wallCoord k)).comp
      (continuous_fst.comp h)).prodMk (continuous_snd.comp h)
  · simp only [dif_neg hq]
    exact continuous_const

variable {x : X.Label (Fin.last k).succ} (hk : k < n) (hx : X.IsLink (Fin.last k) x)
  (hτ : IsConfig τ) (hprod : ∀ β, IsProductPart x τ β) (hodd : IsTopCompressed τ)

include hτ hodd in
/-- The double of the top stratum and its tangent vectors use only its even coordinates. -/
theorem doublePart_top_support {β : Fin m} {p : Point n a.len}
    (hp : p ∈ doublePart τ β (k + 1)) {q : ℕ}
    (hq : q ∉ stratumCoords (k + 1) (k + 1) ∨ q ∈ oddCollarCoords k) :
    p.1.1 q = 0 ∧ ∀ v ∈ verticalTangent (doublePart τ β (k + 1)) p, v.1 q = 0 := by
  have h : ∀ u ∈ doublePart τ β (k + 1), u.1.1 q = 0 := fun u hu ↦ by
    rcases hq with hq | hq
    · exact (hτ β).doublePart_support hu hq
    · have := hodd ⟨_, τ.family.mem_total_of_mem_part hu⟩ ((hτ β).codim_place hu) q hq
      simpa [placePoint, coordPart_placeCoord] using this
  exact ⟨h p hp, fun v hv ↦ verticalTangent_apply_eq_zero h hp hv⟩

include hk hx hτ hprod hodd

variable {zE₀ : StratumGraph n j (X.Label (j.castLE (Nat.succ_le_succ (Fin.last k).isLt.le))) 0}
  (hE : zE₀ ∈ X.link (Fin.last k) x j)

include hE

/-- The doubles are families. -/
theorem isBordismFamilyOfDim_decodeDouble (β : Fin m) (i : Fin 2) :
    IsBordismFamilyOfDim (n - (k + i)) τ.family.intervals
      (decodeDouble τ j zE₀.1.1.1 β i) := by
  obtain ⟨-, W, hW, hiff⟩ := hprod β
  fin_cases i
  · exact isBordismFamilyOfDim_factorDouble hk hx (hτ β) hW hiff hE
  · exact isBordismFamilyOfDim_wallBack
      (fun p hp q hq ↦ (doublePart_top_support hτ hodd hp hq).1)
      ((hτ β).isBordismFamilyOfDim_doublePart (by omega))

/-- **The parts are families of bordisms.** -/
theorem isBordismFamily_decodePart (β : Fin m) :
    IsBordismFamily τ.family.intervals (decodePart τ j zE₀.1.1.1 β) :=
  isBordismFamily_iUnion_standInPoints (fun i i' h ↦ Fin.ext (by simpa using h))
    (fun i ↦ by omega) (isBordismFamilyOfDim_decodeDouble hk hx hτ hprod hodd hE β)

/-- The tangent vectors of a double lift to tangent vectors of the part. -/
theorem liftVector_mem_verticalTangent_decodePart {β : Fin m} {i : Fin 2} {p : Point n a.len}
    (hp : p ∈ standInPoints n (k + i) (decodeDouble τ j zE₀.1.1.1 β i)) {v : Ambient n}
    (hv : v ∈ verticalTangent (decodeDouble τ j zE₀.1.1.1 β i) (dropPoint p)) :
    liftVector v ∈ verticalTangent (decodePart τ j zE₀.1.1.1 β) p := by
  refine Submodule.span_mono (tangentConeAt_mono fun q hq ↦ ?_)
    (liftVector_mem_verticalTangent_standInPoints (by omega)
      (isBordismFamilyOfDim_decodeDouble hk hx hτ hprod hodd hE β i) hp hv)
  exact mem_iUnion.2 ⟨i, hq⟩

omit hk hx hτ hprod hodd hE in
/-- Different parts are disjoint. -/
theorem disjoint_decodePart {β γ : Fin m} (h : β ≠ γ) :
    Disjoint (decodePart τ j e β) (decodePart τ j e γ) := by
  refine disjoint_left.2 fun p hβ hγ ↦ ?_
  have hdisj := τ.family.disjoint h
  rcases mem_decodePart_iff.1 hβ with ⟨hs, -, hd⟩ | ⟨hs, -, hd⟩ <;>
    rcases mem_decodePart_iff.1 hγ with ⟨hs', -, hd'⟩ | ⟨hs', -, hd'⟩
  · exact disjoint_left.1 hdisj hd hd'
  · have := Nat.cast_injective (R := ℝ) (hs.tag.symm.trans hs'.tag)
    omega
  · have := Nat.cast_injective (R := ℝ) (hs.tag.symm.trans hs'.tag)
    omega
  · exact disjoint_left.1 hdisj hd hd'

/-- The points of all parts as a family of bordisms. -/
def decodeBordism : BordismFamily n m K a.len where
  intervals := τ.family.intervals
  part := decodePart τ j zE₀.1.1.1
  isBordismFamily := isBordismFamily_decodePart hk hx hτ hprod hodd hE
  disjoint _ _ h := disjoint_decodePart h

/-- **The values are continuous.** -/
theorem continuous_decodeValue :
    Continuous fun p : (decodeBordism hk hx hτ hprod hodd hE).total ↦
      decodeValue τ j zE₀.1.1.1 C p.1 := by
  let T := (decodeBordism hk hx hτ hprod hodd hE).total
  have htag : Continuous fun p : T ↦ p.1.1.1 0 :=
    (continuous_apply 0).comp
      (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))
  have hcases : ∀ p : T, ∃ β,
      (IsStandIn n k p.1.1.1 ∧
        dropPoint p.1 ∈ factorDouble k zE₀.1.1.1 (doublePart τ β j)) ∨
      (IsStandIn n (k + 1) p.1.1.1 ∧
        dropPoint p.1 ∈ wallBack k (doublePart τ β (k + 1))) := fun p ↦
    let ⟨β, hβ⟩ := mem_iUnion.1 p.2
    ⟨β, mem_decodePart_iff.1 hβ⟩
  let A : Set T := {p | p.1.1.1 0 < k + 1 / 2}
  let B : Set T := {p | (k : ℝ) + 1 / 2 < p.1.1.1 0}
  have hA : ∀ p : A, placePoint j (overLink k zE₀.1.1.1 (dropPoint p.1.1)) ∈ τ.family.total ∧
      IsStandIn n k p.1.1.1.1 := fun ⟨p, hp⟩ ↦ by
    obtain ⟨β, ⟨hs, hd⟩ | ⟨hs, -⟩⟩ := hcases p
    · exact ⟨τ.family.mem_total_of_mem_part hd.2, hs⟩
    · have h : p.1.1.1 0 < k + 1 / 2 := hp
      rw [hs.tag] at h
      push_cast at h
      linarith
  have hB : ∀ p : B, placePoint (k + 1) (moveWall k (dropPoint p.1.1)) ∈ τ.family.total ∧
      IsStandIn n (k + 1) p.1.1.1.1 := fun ⟨p, hp⟩ ↦ by
    obtain ⟨β, ⟨hs, -⟩ | ⟨hs, hd⟩⟩ := hcases p
    · have h : (k : ℝ) + 1 / 2 < p.1.1.1 0 := hp
      rw [hs.tag] at h
      linarith
    · exact ⟨τ.family.mem_total_of_mem_part hd.2, hs⟩
  have hdrop : ∀ S : Set T, Continuous fun p : S ↦ dropPoint p.1.1 := fun _ ↦
    continuous_dropPoint.comp (continuous_subtype_val.comp continuous_subtype_val)
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  obtain ⟨β, ⟨hs, -⟩ | ⟨hs, -⟩⟩ := hcases p
  · refine (continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt
      ((isOpen_lt htag continuous_const).mem_nhds
        (show p.1.1.1 0 < k + 1 / 2 by rw [hs.tag]; norm_num))
    refine Continuous.congr ?_ fun q ↦ (decodeValue_of_factor (hA q).2).symm
    exact continuous_const.prodMk (continuous_factorFrame.comp
      (continuous_doubleFrame_comp ((continuous_overLink k _).comp (hdrop A)) fun q ↦ (hA q).1))
  · refine (continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt
      ((isOpen_lt continuous_const htag).mem_nhds
        (show (k : ℝ) + 1 / 2 < p.1.1.1 0 by rw [hs.tag]; push_cast; linarith))
    refine Continuous.congr ?_ fun q ↦ (decodeValue_of_wall (hB q).2).symm
    exact continuous_const.prodMk ((continuous_backFrame k).comp
      (continuous_doubleFrame_comp ((continuous_moveWall k).comp (hdrop B)) fun q ↦ (hB q).1))

/-- **The configuration of the point datum in a family of collar parts**, with its values. -/
def decodeFamily
    (C : EuclideanSpace ℝ (Fin (n - (k + 1) + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n - (j : ℕ)))) :
    StructuredFamily (fieldStructure (configType (pointShape n k))) m K a :=
  ⟨decodeBordism hk hx hτ hprod hodd hE, ({
    value := fun p ↦ decodeValue τ j zE₀.1.1.1 C p.1
    continuous_value := continuous_decodeValue hk hx hτ hprod hodd hE
    isAdmissible := fun _ ↦ trivial } : TangentField (configType (pointShape n k)) _)⟩

end CobordismSingularities.Excision
