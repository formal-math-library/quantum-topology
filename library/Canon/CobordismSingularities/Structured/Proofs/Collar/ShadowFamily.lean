import Canon.CobordismSingularities.Proofs.Excision.CollarDecodeFamily
import Canon.CobordismSingularities.Structured.Proofs.Collar.CollarOpen
import Canon.CobordismSingularities.Structured.Proofs.Collar.Shadow
import Canon.CobordismSingularities.Structured.Proofs.Collar.TopCompressed

/-!
# The family of classes under a collar family

The doubles over the collar, projected to it, and the wall read back, with stand-ins, form a
family of bordisms.  At a point it carries the class of the frame and the vectors recorded over
its point of the collar, or of the value at its point of the wall; these vary continuously as the
projection is proper.

## Main definitions

* `CobordismSingularities.Collar.shadowClass c`: the class read from a class of the collar.
* `CobordismSingularities.Collar.shadowPart τ β`: the points.
* `CobordismSingularities.Collar.shadowFamily`: the family of classes.

## Main results

* `CobordismSingularities.Collar.isBordismFamily_shadowPart`: the points form families.
* `CobordismSingularities.Collar.shadowFamily_value_eq`: the classes carried.
-/

open Set Filter Function Module Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (IsStandIn backFrame collarCoords continuous_backFrame
  continuous_dropPoint continuous_moveWall coordPart coordPart_placeCoord dropPoint fold moveWall
  placeCoord placePoint standInPoints wallBack oddCollarCoords isBordismFamilyOfDim_wallBack
  isBordismFamily_iUnion_standInPoints liftVector liftVector_mem_verticalTangent_standInPoints)
open CobordismSingularities.Structured.Excision (ConfigShape StratumRep StratumValue Rep IsLinkData
  IsCollarFamily IsConfig collarType doublePart doubleValue forgetCollar mkValue padSMul_map)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k : ℕ} {X : ConfigShape n (k + 1)}

/-- The label of the point datum of codimension `c`. -/
def shadowLabel (n : ℕ) {k : ℕ} (c : Fin (k + 1 + 1)) (hc : k ≤ (c : ℕ)) :
    WithDiscreteTopology (Σ j, (pointShape n k).Label j) :=
  WithTopology.toTopology ⊥ ⟨c, ⟨hc⟩⟩

/-- Rotating the vectors read back is reading back the rotated ones. -/
theorem pointRotate_backFrame (c : Fin (k + 1 + 1)) (hc : k ≤ (c : ℕ))
    (g : Matrix.orthogonalGroup (Fin (n - ((Fin.last k).succ : ℕ))) ℝ)
    (r : StratumRep X (Fin.last k).succ) :
    pointRotate (X := pointShape n k) g (shadowLabel n c hc, backFrame k r.vec) =
      (shadowLabel n c hc, backFrame k (g • r).vec) :=
  Prod.ext rfl (funext fun q ↦ (pointRotate_snd_apply g _ q).trans
    (congrFun (padSMul_map (readVector n k).toLinearMap g r.vec) q))

/-- The class of the frame and the vectors read back of a class at the deepest stratum, at the
label of codimension `c`. -/
def shadowClass (c : Fin (k + 1 + 1)) (hc : k ≤ (c : ℕ)) :
    StratumValue X (Fin.last k).succ →
      (classType (pointShape n k) (X.Frame (Fin.last k).succ)).Value :=
  Quotient.lift (fun r ↦ classMk (shadowLabel n c hc, backFrame k r.vec) r.frame)
    (by
      rintro _ r' ⟨g, rfl⟩
      refine Eq.trans ?_ (classMk_pointRotate (X := pointShape n k) g
        (shadowLabel n c hc, backFrame k r'.vec) r'.frame)
      exact congrArg (classMk · _) (pointRotate_backFrame c hc g r').symm)

/-- The class read from a representative. -/
theorem shadowClass_mk (c : Fin (k + 1 + 1)) (hc : k ≤ (c : ℕ))
    (r : StratumRep X (Fin.last k).succ) :
    shadowClass c hc (Quotient.mk _ r) =
      classMk (shadowLabel n c hc, backFrame k r.vec) r.frame :=
  rfl

/-- The representatives of a class read are the representatives read. -/
theorem exists_of_shadowClass_eq {c : Fin (k + 1 + 1)} {hc : k ≤ (c : ℕ)}
    {r₀ : StratumRep X (Fin.last k).succ} {v : Excision.ConfigValue (pointShape n k)}
    {u : X.Frame (Fin.last k).succ} (h : shadowClass c hc (Quotient.mk _ r₀) = classMk v u) :
    ∃ r : StratumRep X (Fin.last k).succ,
      (Quotient.mk _ r : StratumValue X (Fin.last k).succ) = Quotient.mk _ r₀ ∧
      v = (shadowLabel n c hc, backFrame k r.vec) ∧ u = r.frame := by
  obtain ⟨g, h₁, h₂⟩ : ∃ g : Matrix.orthogonalGroup (Fin (n - ((Fin.last k).succ : ℕ))) ℝ,
      pointRotate (X := pointShape n k) g (shadowLabel n c hc, backFrame k r₀.vec) = v ∧
        g • r₀.frame = u := classMk_eq_classMk_iff.1 h
  rw [pointRotate_backFrame] at h₁
  exact ⟨g • r₀, Quotient.sound ⟨g, rfl⟩, h₁.symm, h₂.symm⟩

/-- Reading classes is continuous. -/
theorem continuous_shadowClass (c : Fin (k + 1 + 1)) (hc : k ≤ (c : ℕ)) :
    Continuous (shadowClass (X := X) c hc) :=
  (continuous_classMk.comp ((continuous_const.prodMk ((continuous_backFrame k).comp
    Rep.continuous_frame_vec.snd)).prodMk Rep.continuous_frame_vec.fst)).quotient_lift _

variable {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
  (τ : StructuredFamily (fieldStructure (collarType X)) m K a)

/-- The doubles of the shadow in a part. -/
def shadowLayer (β : Fin m) : Fin 2 → Set (Point n a.len) :=
  ![shadowDouble τ β, wallBack k (doublePart (forgetCollar τ) β (k + 1))]

/-- The points of the shadow in a part. -/
def shadowPart (β : Fin m) : Set (Point n a.len) :=
  ⋃ i : Fin 2, standInPoints n (k + i) (shadowLayer τ β i)

/-- The class `v` is one that the shadow carries at `p`: recorded over its point of the collar
or the value at its point of the wall. -/
def IsShadowValue (β : Fin m) (p : Point n a.len)
    (v : (classType (pointShape n k) (X.Frame (Fin.last k).succ)).Value) : Prop :=
  (IsStandIn n k p.1.1 ∧ ∃ (q : τ.family.total) (c : StratumValue X (Fin.last k).succ),
    q.1 ∈ τ.family.part β ∧ (value τ q).2.get = some c ∧
      Excision.collarPoint k q.1 = shadowPoint k (dropPoint p) ∧
        v = shadowClass (Fin.last k).castSucc le_rfl c) ∨
  (IsStandIn n (k + 1) p.1.1 ∧
    ∃ (hd : moveWall k (dropPoint p) ∈ doublePart (forgetCollar τ) β (k + 1))
      (c : StratumValue X (Fin.last k).succ),
      doubleValue (forgetCollar τ) (k + 1) ⟨_, τ.family.mem_total_of_mem_part hd⟩ =
          ⟨(Fin.last k).succ, c⟩ ∧
        v = shadowClass (Fin.last k).succ k.le_succ c)

variable {τ}

/-- The points by their codimensions. -/
theorem mem_shadowPart_iff {β : Fin m} {p : Point n a.len} :
    p ∈ shadowPart τ β ↔ (IsStandIn n k p.1.1 ∧ dropPoint p ∈ shadowDouble τ β) ∨
      (IsStandIn n (k + 1) p.1.1 ∧
        dropPoint p ∈ wallBack k (doublePart (forgetCollar τ) β (k + 1))) := by
  simp [shadowPart, shadowLayer, mem_iUnion, Fin.exists_fin_two, standInPoints]

/-- Stand-ins have one codimension. -/
theorem not_isStandIn_succ {y : ℕ → ℝ} (h : IsStandIn n k y) : ¬ IsStandIn n (k + 1) y :=
  fun h' ↦ by
    have := Nat.cast_injective (R := ℝ) (h.tag.symm.trans h'.tag)
    omega

variable (hk : k < n) (hX : IsLinkData X) (hσ : IsConfig (forgetCollar τ)) (hτ : IsCollarFamily τ)
  (hodd : IsTopCompressed (forgetCollar τ))

include hσ hodd

/-- The double of the deepest stratum avoids the odd coordinates. -/
theorem doublePart_top_eq_zero {β : Fin m} {p : Point n a.len}
    (hp : p ∈ doublePart (forgetCollar τ) β (k + 1)) {q : ℕ}
    (hq : q ∉ stratumCoords (k + 1) (k + 1) ∨ q ∈ oddCollarCoords k) : p.1.1 q = 0 := by
  rcases hq with hq | hq
  · exact (hσ β).doublePart_support hp hq
  · have := hodd ⟨_, τ.family.mem_total_of_mem_part hp⟩ ((hσ β).codim_place hp) q hq
    simpa [placePoint, coordPart_placeCoord] using this

include hk hX hτ

omit hodd in
/-- The projected doubles over the collar form a family of dimension `n - k`. -/
theorem isBordismFamilyOfDim_shadowDouble (β : Fin m) :
    IsBordismFamilyOfDim (n - k) τ.family.intervals (shadowDouble τ β) := by
  have hD : ∀ i : Fin (k + 1), IsBordismFamilyOfDim (n - (i : ℕ)) τ.family.intervals
      (doublePart (forgetCollar τ) β i) := fun i ↦
    (hσ β).isBordismFamilyOfDim_doublePart ((Nat.lt_succ_iff.1 i.isLt).trans hk.le)
  have hle : ∀ (i : Fin (k + 1)), ∀ p ∈ doublePart (forgetCollar τ) β i,
      finrank ℝ ((verticalTangent (doublePart (forgetCollar τ) β i) p).map
        (readVector n k).toLinearMap) ≤ n - k := fun i p hp ↦
    (finrank_map_readVector hk hX hσ hτ hp).le
  show IsBordismFamilyOfDim _ _ (⋃ i : Fin (k + 1), readCollar k '' doublePart (forgetCollar τ) β i)
  exact isBordismFamilyOfDim_projPoint (bulkCoord_injective k) (wallCoord_injective k) hD hle
    fun g hg ↦ by
      obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hg
      exact ⟨i, p, hp, rfl, finrank_map_readVector hk hX hσ hτ hp,
        fun U hU ↦ image_readCollar_mem_nhdsWithin hk hX hσ hτ hp hU⟩

/-- The layers are families. -/
theorem isBordismFamilyOfDim_shadowLayer (β : Fin m) (i : Fin 2) :
    IsBordismFamilyOfDim (n - (k + i)) τ.family.intervals (shadowLayer τ β i) := by
  fin_cases i
  · exact isBordismFamilyOfDim_shadowDouble hk hX hσ hτ β
  · exact isBordismFamilyOfDim_wallBack (fun p hp q hq ↦ doublePart_top_eq_zero hσ hodd hp hq)
      ((hσ β).isBordismFamilyOfDim_doublePart hk)

/-- **The points form families of bordisms.** -/
theorem isBordismFamily_shadowPart (β : Fin m) :
    IsBordismFamily τ.family.intervals (shadowPart τ β) :=
  isBordismFamily_iUnion_standInPoints (fun i i' h ↦ Fin.ext (by simpa using h))
    (fun i ↦ by omega) (isBordismFamilyOfDim_shadowLayer hk hX hσ hτ hodd β)

/-- The tangent vectors of a layer lift to tangent vectors of the part. -/
theorem liftVector_mem_verticalTangent_shadowPart {β : Fin m} {i : Fin 2} {p : Point n a.len}
    (hp : p ∈ standInPoints n (k + i) (shadowLayer τ β i)) {v : Ambient n}
    (hv : v ∈ verticalTangent (shadowLayer τ β i) (dropPoint p)) :
    liftVector v ∈ verticalTangent (shadowPart τ β) p := by
  have h := liftVector_mem_verticalTangent_standInPoints (n := n) (j := k + (i : ℕ))
    (I := τ.family.intervals) (D := shadowLayer τ β i) (by omega)
    (isBordismFamilyOfDim_shadowLayer hk hX hσ hτ hodd β i) hp hv
  refine Submodule.span_mono (tangentConeAt_mono ?_) h
  exact fun q hq ↦ mem_iUnion.2 ⟨i, hq⟩

omit hk hX hodd

/-- A projected point lies under points of the family recording one class. -/
theorem exists_get_of_mem_shadowDouble {β : Fin m} {u : Point n a.len}
    (hu : u ∈ shadowDouble τ β) :
    ∃ (q : τ.family.total) (c : StratumValue X (Fin.last k).succ), q.1 ∈ τ.family.part β ∧
      (value τ q).2.get = some c ∧ Excision.collarPoint k q.1 = shadowPoint k u := by
  obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hu
  obtain ⟨r, -, -, hr⟩ := exists_collarRep hτ ⟨placePoint i x, τ.family.mem_total_of_mem_part hx⟩
    (((hσ β).codim_place hx).trans_le (Nat.lt_succ_iff.1 i.isLt))
  exact ⟨⟨placePoint i x, τ.family.mem_total_of_mem_part hx⟩, _, hx, hr,
    collarPoint_placePoint k i x⟩

/-- Classes are carried at all points. -/
theorem exists_isShadowValue {β : Fin m} {p : Point n a.len} (hp : p ∈ shadowPart τ β) :
    ∃ v, IsShadowValue τ β p v := by
  rcases mem_shadowPart_iff.1 hp with ⟨hs, hd⟩ | ⟨hs, -, hd⟩
  · obtain ⟨q, c, hq, hc, he⟩ := exists_get_of_mem_shadowDouble hσ hτ hd
    exact ⟨_, Or.inl ⟨hs, q, c, hq, hc, he, rfl⟩⟩
  · obtain ⟨j, r, hr⟩ := Structured.Excision.exists_mkValue (doubleValue (forgetCollar τ) (k + 1)
      ⟨_, τ.family.mem_total_of_mem_part hd⟩)
    obtain rfl : j = (Fin.last k).succ :=
      Fin.ext ((congrArg Structured.Excision.codim hr).trans ((hσ β).codim_place hd))
    exact ⟨_, Or.inr ⟨hs, hd, Quotient.mk _ r, hr.symm, rfl⟩⟩

omit hσ in
/-- One class is carried at a point. -/
theorem IsShadowValue.eq {β γ : Fin m} {p : Point n a.len}
    {v w : (classType (pointShape n k) (X.Frame (Fin.last k).succ)).Value}
    (hv : IsShadowValue τ β p v) (hw : IsShadowValue τ γ p w) : v = w := by
  rcases hv with ⟨hs, q, c, -, hc, he, rfl⟩ | ⟨hs, hd, c, hc, rfl⟩ <;>
    rcases hw with ⟨hs', q', c', -, hc', he', rfl⟩ | ⟨hs', hd', c', hc', rfl⟩
  · obtain ⟨r, rfl⟩ := Quotient.exists_rep c
    obtain ⟨r', rfl⟩ := Quotient.exists_rep c'
    rw [get_eq_of_collarPoint_eq hτ (codim_le_of_get hτ hc') (codim_le_of_get hτ hc)
      (he.trans he'.symm), hc'] at hc
    rw [Option.some.inj hc]
  · exact absurd hs' (not_isStandIn_succ hs)
  · exact absurd hs (not_isStandIn_succ hs')
  · rw [hc] at hc'
    rw [eq_of_heq (Sigma.mk.inj_iff.1 hc').2]

omit hσ in
/-- Different parts are disjoint. -/
theorem disjoint_shadowPart (hσ : IsConfig (forgetCollar τ)) {β γ : Fin m} (h : β ≠ γ) :
    Disjoint (shadowPart τ β) (shadowPart τ γ) := by
  refine disjoint_left.2 fun p hβ hγ ↦ ?_
  rcases mem_shadowPart_iff.1 hβ with ⟨hs, hd⟩ | ⟨hs, -, hd⟩ <;>
    rcases mem_shadowPart_iff.1 hγ with ⟨hs', hd'⟩ | ⟨hs', -, hd'⟩
  · obtain ⟨q, c, hq, hc, he⟩ := exists_get_of_mem_shadowDouble hσ hτ hd
    obtain ⟨q', c', hq', hc', he'⟩ := exists_get_of_mem_shadowDouble hσ hτ hd'
    obtain ⟨r, rfl⟩ := Quotient.exists_rep c
    obtain ⟨r', rfl⟩ := Quotient.exists_rep c'
    exact disjoint_left.1 (τ.family.disjoint h) hq
      (hτ.part q' q (codim_le_of_get hτ hc') (codim_le_of_get hτ hc) (mem_univ _)
        (he.trans he'.symm) γ hq')
  · exact not_isStandIn_succ hs hs'
  · exact not_isStandIn_succ hs' hs
  · exact disjoint_left.1 (τ.family.disjoint h) hd hd'

include hk hX hodd

/-- The points of all parts as a family of bordisms. -/
def shadowBordism : BordismFamily n m K a.len where
  intervals := τ.family.intervals
  part := shadowPart τ
  isBordismFamily := isBordismFamily_shadowPart hk hX hσ hτ hodd
  disjoint _ _ h := disjoint_shadowPart hτ hσ h

/-- Classes are carried at all points of all parts. -/
theorem exists_shadowValue (p : (shadowBordism hk hX hσ hτ hodd).total) :
    ∃ v, ∃ β, IsShadowValue τ β p.1 v :=
  let ⟨β, hβ⟩ := mem_iUnion.1 p.2
  let ⟨v, hv⟩ := exists_isShadowValue hσ hτ hβ
  ⟨v, β, hv⟩

/-- The class carried at a point. -/
def shadowValue (p : (shadowBordism hk hX hσ hτ hodd).total) :
    (classType (pointShape n k) (X.Frame (Fin.last k).succ)).Value :=
  (exists_shadowValue hk hX hσ hτ hodd p).choose

/-- It is the one carried in the part of the point. -/
theorem shadowValue_eq {β : Fin m} {p : (shadowBordism hk hX hσ hτ hodd).total}
    {v : (classType (pointShape n k) (X.Frame (Fin.last k).succ)).Value}
    (hv : IsShadowValue τ β p.1 v) : shadowValue hk hX hσ hτ hodd p = v :=
  (exists_shadowValue hk hX hσ hτ hodd p).choose_spec.elim fun _ h ↦ h.eq hτ hv

/-- **The classes carried vary continuously.** -/
theorem continuous_shadowValue : Continuous (shadowValue hk hX hσ hτ hodd) := by
  let B := shadowBordism hk hX hσ hτ hodd
  refine continuous_iff_continuousAt.2 fun p₀ ↦ ?_
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p₀.2
  have hpart : ∀ᶠ p : B.total in 𝓝 p₀, p.1 ∈ B.part β := by
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      ((B.isOpenPullback_part β) _ hβ).2] with p hp
    simp only [Canon.TopologicalSimplex.map_id] at hp
    exact hp.2 p.2
  have htag : Continuous fun p : B.total ↦ p.1.1.1 0 :=
    (continuous_apply 0).comp
      (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))
  refine tendsto_def.2 fun V hV ↦ ?_
  rcases mem_shadowPart_iff.1 hβ with ⟨hs, hd⟩ | ⟨hs, -, hd⟩
  · -- the recorded classes near the fibre
    have hfib : ∀ᶠ u in 𝓝[shadowDouble τ β] dropPoint p₀.1,
        ∀ (q : τ.family.total) (c : StratumValue X (Fin.last k).succ),
          (value τ q).2.get = some c → Excision.collarPoint k q.1 = shadowPoint k u →
            shadowClass (Fin.last k).castSucc le_rfl c ∈ V := by
      refine eventually_image_of_fibres (continuous_projPoint _ _) (fun _ ↦ rfl)
        τ.family.intervals.isOpen_box
        (fun i : Fin (k + 1) ↦ ((hσ β).isBordismFamilyOfDim_doublePart
          ((Nat.lt_succ_iff.1 i.isLt).trans hk.le)).proper)
        ((isBordismFamilyOfDim_shadowDouble hk hX hσ hτ β).mem_box _ hd) fun i x hx hxu ↦ ?_
      obtain ⟨r, -, -, hr⟩ := exists_collarRep hτ
        ⟨placePoint i x, τ.family.mem_total_of_mem_part hx⟩
        (((hσ β).codim_place hx).trans_le (Nat.lt_succ_iff.1 i.isLt))
      have hval : shadowValue hk hX hσ hτ hodd p₀ =
          shadowClass (Fin.last k).castSucc le_rfl (Quotient.mk _ r) :=
        shadowValue_eq hk hX hσ hτ hodd (Or.inl ⟨hs, ⟨_, τ.family.mem_total_of_mem_part hx⟩, _,
          hx, hr, (collarPoint_placePoint k i x).trans (congrArg (shadowPoint k) hxu), rfl⟩)
      refine (eventually_get_mem hσ hτ hx hr
        ((continuous_shadowClass _ _).continuousAt.preimage_mem_nhds (hval ▸ hV))).mono
        fun y ⟨hy, c, hc, hget⟩ q c' hq he ↦ ?_
      obtain ⟨r₁, rfl⟩ := Quotient.exists_rep c
      obtain ⟨r', rfl⟩ := Quotient.exists_rep c'
      rw [get_eq_of_collarPoint_eq hτ (codim_le_of_get hτ hget) (codim_le_of_get hτ hq)
        (he.trans (collarPoint_placePoint k i y).symm), hget] at hq
      rwa [← Option.some.inj hq]
    obtain ⟨M, hM, hMV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hfib
    filter_upwards [hpart,
      (isOpen_lt htag continuous_const).mem_nhds
        (show p₀.1.1.1 0 < k + 1 / 2 by rw [hs.tag]; norm_num),
      ((continuous_dropPoint.comp continuous_subtype_val).continuousAt (x := p₀)).preimage_mem_nhds
        hM] with p hp hlt hpM
    rcases mem_shadowPart_iff.1 hp with ⟨hs', hd'⟩ | ⟨hs', -⟩
    · obtain ⟨q, c, hq, hc, he⟩ := exists_get_of_mem_shadowDouble hσ hτ hd'
      rw [mem_preimage, shadowValue_eq hk hX hσ hτ hodd (Or.inl ⟨hs', q, c, hq, hc, he, rfl⟩)]
      exact hMV ⟨hpM, hd'⟩ q c hc he
    · have h : p.1.1.1 0 < k + 1 / 2 := hlt
      rw [hs'.tag] at h
      push_cast at h
      linarith
  · -- the values on the wall
    let T : Set B.total := {p | p.1 ∈ B.part β ∧ (k : ℝ) + 1 / 2 < p.1.1.1 0}
    have hT : T ∈ 𝓝 p₀ := Filter.inter_mem hpart ((isOpen_lt continuous_const htag).mem_nhds
      (show (k : ℝ) + 1 / 2 < p₀.1.1.1 0 by rw [hs.tag]; push_cast; linarith))
    have hmem : ∀ p : T, IsStandIn n (k + 1) p.1.1.1.1 ∧
        moveWall k (dropPoint p.1.1) ∈ doublePart (forgetCollar τ) β (k + 1) :=
      fun ⟨p, hp, hlt⟩ ↦ by
      rcases mem_shadowPart_iff.1 hp with ⟨hs', -⟩ | ⟨hs', -, hd'⟩
      · rw [hs'.tag] at hlt
        linarith
      · exact ⟨hs', hd'⟩
    have hv : ∀ p : T, ∃ c : StratumValue X (Fin.last k).succ,
        doubleValue (forgetCollar τ) (k + 1) ⟨_, τ.family.mem_total_of_mem_part (hmem p).2⟩ =
          ⟨(Fin.last k).succ, c⟩ := fun p ↦ by
      obtain ⟨j, r, hr⟩ := Structured.Excision.exists_mkValue (doubleValue (forgetCollar τ) (k + 1)
        ⟨_, τ.family.mem_total_of_mem_part (hmem p).2⟩)
      obtain rfl : j = (Fin.last k).succ :=
        Fin.ext ((congrArg Structured.Excision.codim hr).trans ((hσ β).codim_place (hmem p).2))
      exact ⟨_, hr.symm⟩
    choose c hc using hv
    have hcc : Continuous c := by
      rw [(Topology.IsOpenEmbedding.sigmaMk
        (i := (Fin.last k).succ)).toIsEmbedding.continuous_iff]
      exact (Structured.Excision.continuous_doubleValue.comp
        (((continuous_moveWall k).comp (continuous_dropPoint.comp (continuous_subtype_val.comp
          continuous_subtype_val))).subtype_mk _)).congr hc
    have hon : ContinuousOn (shadowValue hk hX hσ hτ hodd) T :=
      continuousOn_iff_continuous_domRestrict.2 (((continuous_shadowClass _ _).comp hcc).congr
        fun p ↦ (shadowValue_eq hk hX hσ hτ hodd
          (Or.inr ⟨(hmem p).1, (hmem p).2, c p, hc p, rfl⟩)).symm)
    exact (hon.continuousAt hT).preimage_mem_nhds hV

/-- **The family of classes under a collar family.** -/
def shadowFamily : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a :=
  ⟨shadowBordism hk hX hσ hτ hodd, ({
    value := shadowValue hk hX hσ hτ hodd
    continuous_value := continuous_shadowValue hk hX hσ hτ hodd
    isAdmissible := fun _ ↦ trivial } :
      TangentField (classType (pointShape n k) (X.Frame (Fin.last k).succ)) _)⟩

/-- Its value is the class carried. -/
theorem shadowFamily_value_eq {β : Fin m} {p : (shadowFamily hk hX hσ hτ hodd).family.total}
    {v : (classType (pointShape n k) (X.Frame (Fin.last k).succ)).Value}
    (hv : IsShadowValue τ β p.1 v) : value (shadowFamily hk hX hσ hτ hodd) p = v :=
  shadowValue_eq hk hX hσ hτ hodd hv

end CobordismSingularities.Collar
