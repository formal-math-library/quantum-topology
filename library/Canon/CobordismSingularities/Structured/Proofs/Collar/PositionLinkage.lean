import Canon.CobordismSingularities.Proofs.Excision.LinkedClasses

/-!
# The linkage of strata read from positions

The linkage of configurations only sees positions: it joins the copies of one point of a stratum,
and a point on the wall of a stratum with the point of the stratum below it.  For fields whose
values have a codimension, which is the tag of the positions, a point linked with a point of a part
lies in that part, and a locally constant colouring respecting the linkage gives a point of a
collar the colour of the point of the stratum below it.

## Main definitions

* `CobordismSingularities.Collar.positionLinkage D k`: the linkage.
* `CobordismSingularities.Collar.IsTaggedPart tag k σ β`: tags, stand-ins, copies and supports.
* `CobordismSingularities.Collar.LiesBelow tag k σ β`: a point on a wall has a point below it.

## Main results

* `CobordismSingularities.Collar.isClosed_positionLinkage`.
* `CobordismSingularities.Collar.IsTaggedPart.mem_part_of_linked`.
* `CobordismSingularities.Collar.IsTaggedPart.colour_eq_of_segment`.
-/

open CategoryTheory Set Filter Canon.Bordism
open CobordismLow.Opens (fieldBord value)
open CobordismSingularities.Excision
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n : ℕ} (D : FieldType n) (k : ℕ)

/-- The linkage of strata: the first point has tag `j ≤ i`, the second `i`, the first lies on the
wall of codimension `i` if `j < i`, and both agree up to signs in the coordinates of the stratum
`i`. -/
def positionLinkage : Linkage D :=
  {w | ∃ j i : Fin (k + 1), j ≤ i ∧ w.1.1.1 0 = (j : ℕ) ∧ w.2.1.1 0 = (i : ℕ) ∧
    (j < i → coordPart n w.1.1.1 (k - i) = 0) ∧
    ∀ q ∈ stratumCoords k i,
      fold (k - i) (coordPart n w.1.1.1) q = fold (k - i) (coordPart n w.2.1.1) q}

/-- On the values of configurations it is the linkage of configurations. -/
theorem positionLinkage_configType {X : SingularityShape n k} :
    positionLinkage (configType X) k = coneLinkage X :=
  rfl

/-- The linkage is closed. -/
theorem isClosed_positionLinkage : IsClosed (positionLinkage D k) := by
  have hfold : ∀ c q, Continuous fun y : ℕ → ℝ ↦ fold c (coordPart n y) q := fun c q ↦ by
    by_cases h : q < c
    · simp only [fold, coordPart, if_pos h]
      exact (continuous_apply _).abs
    · simp only [fold, coordPart, if_neg h]
      exact continuous_apply _
  have h₁ : Continuous fun w : (Ambient n × D.Value) × (Ambient n × D.Value) ↦ w.1.1.1 :=
    continuous_fst.comp (continuous_fst.comp continuous_fst)
  have h₂ : Continuous fun w : (Ambient n × D.Value) × (Ambient n × D.Value) ↦ w.2.1.1 :=
    continuous_fst.comp (continuous_fst.comp continuous_snd)
  simp only [positionLinkage, ofPred_exists]
  refine isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun i ↦ ?_
  by_cases hji : j ≤ i
  · simp only [hji, true_and, ofPred_and, ofPred_forall]
    refine (isClosed_eq ((continuous_apply 0).comp h₁) continuous_const).inter
      ((isClosed_eq ((continuous_apply 0).comp h₂) continuous_const).inter
        ((isClosed_iInter fun _ ↦ isClosed_eq ((continuous_apply _).comp h₁) continuous_const).inter
          (isClosed_iInter fun q ↦ isClosed_iInter fun _ ↦
            isClosed_eq ((hfold _ q).comp h₁) ((hfold _ q).comp h₂))))
  · simp [hji]

variable {D k}

/-- **Coordinates over the stratum below.** If a point of tag at most `i` folds to the sum of a
radial part, a point of a link and a folded point of tag `i + 1`, then both agree up to signs in
the coordinates of the stratum `i + 1`. -/
theorem fold_eq_of_cone (i : Fin k) {c : ℕ} (hc : c ≤ i) {y yS v : ℕ → ℝ} {r : ℝ}
    (h : fold (k - c) y = Pi.single (radialCoord k i) r + linkEmb k i v +
      fold (k - ((i : ℕ) + 1)) yS) {q : ℕ} (hq : q ∈ stratumCoords k ((i : ℕ) + 1)) :
    fold (k - ((i : ℕ) + 1)) y q = fold (k - ((i : ℕ) + 1)) yS q := by
  have hne : q ≠ radialCoord k i := fun e ↦ radialCoord_notMem i (e ▸ hq)
  have e := congrFun h q
  simp only [Pi.add_apply, linkEmb_eq_zero i _ hq, Pi.single_eq_of_ne hne, zero_add] at e
  rw [← e]
  have := i.isLt
  rcases hq with hq | ⟨hq, -⟩
  · have : q < k - c := by omega
    simp [fold, hq, this]
  · have h₃ : ¬q < k - c := by omega
    have h₄ : ¬q < k - ((i : ℕ) + 1) := by omega
    simp [fold, h₃, h₄]

variable (tag : D.Value → ℕ) (k)
variable {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
  (σ : StructuredFamily (fieldStructure D) m K a) (β : Fin m)

/-- The points of a part stand in for strata: the first coordinates are the tag and a point of the
sphere, copies have the same value, and each stratum uses only its coordinates. -/
structure IsTaggedPart : Prop where
  standIn : ∀ p : σ.family.total, p.1 ∈ σ.family.part β → IsStandIn n (tag (value σ p)) p.1.1.1
  invariant : ∀ p : σ.family.total, p.1 ∈ σ.family.part β → ∀ y : ℕ → ℝ,
    IsStandIn n (tag (value σ p)) y →
      fold (k - tag (value σ p)) (coordPart n y) =
        fold (k - tag (value σ p)) (coordPart n p.1.1.1) →
      ∃ h : ((y, p.1.1.2), p.1.2) ∈ σ.family.part β,
        value σ ⟨_, σ.family.mem_total_of_mem_part h⟩ = value σ p
  support : ∀ p : σ.family.total, p.1 ∈ σ.family.part β →
    ∀ q ∉ stratumCoords k (tag (value σ p)), coordPart n p.1.1.1 q = 0

/-- A point of a part on the wall of a stratum above its own has a point of that stratum below it
in the part. -/
def LiesBelow : Prop :=
  ∀ p : σ.family.total, p.1 ∈ σ.family.part β → ∀ i : Fin k, tag (value σ p) ≤ i →
    coordPart n p.1.1.1 (radialCoord k i) = 0 →
      ∃ p' : σ.family.total, p'.1 ∈ σ.family.part β ∧ tag (value σ p') = (i : ℕ) + 1 ∧
        p'.1.2 = p.1.2 ∧ p'.1.1.2 = p.1.1.2 ∧
          ∀ q ∈ stratumCoords k ((i : ℕ) + 1),
            fold (k - ((i : ℕ) + 1)) (coordPart n p'.1.1.1) q =
              fold (k - ((i : ℕ) + 1)) (coordPart n p.1.1.1) q

variable {tag k σ β}

/-- The tag of a point of a part is the codimension of its value. -/
theorem IsTaggedPart.tag_eq (h : IsTaggedPart k tag σ β) {p : σ.family.total}
    (hp : p.1 ∈ σ.family.part β) {j : ℕ} (hj : p.1.1.1 0 = j) : tag (value σ p) = j := by
  have h' := (h.standIn p hp).tag
  rw [hj] at h'
  exact_mod_cast h'.symm

/-- **A point on a wall lies over one of the stratum.** A point linked with a point of a part
lies in that part. -/
theorem IsTaggedPart.mem_part_of_linked (h : ∀ γ, IsTaggedPart k tag σ γ)
    (hbelow : LiesBelow k tag σ β) {p q : σ.family.total}
    (hs : p.1.2 = q.1.2) (ht : p.1.1.2 = q.1.1.2)
    (hR : (pointValue σ p, pointValue σ q) ∈ positionLinkage D k)
    (hp : p.1 ∈ σ.family.part β) : q.1 ∈ σ.family.part β := by
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 q.2
  obtain ⟨j, i, hji, hpj, hqi, hwall, hcoord⟩ := hR
  change p.1.1.1 0 = ((j : ℕ) : ℝ) at hpj
  change q.1.1.1 0 = ((i : ℕ) : ℝ) at hqi
  have hcq := (h γ).tag_eq hγ hqi
  have hsq := (h γ).standIn q hγ
  have hcp := (h β).tag_eq hp hpj
  obtain ⟨p', hp', hcp', hs', ht', hfold⟩ : ∃ p' : σ.family.total, p'.1 ∈ σ.family.part β ∧
      tag (value σ p') = i ∧ p'.1.2 = p.1.2 ∧ p'.1.1.2 = p.1.1.2 ∧
        ∀ r ∈ stratumCoords k i, fold (k - i) (coordPart n p'.1.1.1) r =
          fold (k - i) (coordPart n p.1.1.1) r := by
    rcases hji.eq_or_lt with rfl | hlt
    · exact ⟨p, hp, hcp, rfl, rfl, fun _ _ ↦ rfl⟩
    obtain ⟨i', rfl⟩ : ∃ i' : Fin k, i = i'.succ :=
      ⟨i.pred (Fin.ne_zero_of_lt hlt), (Fin.succ_pred _ _).symm⟩
    have hji' : (j : ℕ) ≤ i' := by
      have := Fin.lt_def.1 hlt
      simp only [Fin.val_succ] at this
      omega
    have h0 : coordPart n p.1.1.1 (radialCoord k i') = 0 := hwall hlt
    obtain ⟨p', hp', hc', h₁, h₂, h₃⟩ := hbelow p hp i' (hcp.trans_le hji') h0
    exact ⟨p', hp', hc'.trans (Fin.val_succ i').symm, h₁, h₂, by rwa [Fin.val_succ]⟩
  obtain ⟨hmem, -⟩ := (h β).invariant p' hp' q.1.1.1 (by rwa [hcp', ← hcq]) (by
    funext r
    rw [hcp']
    by_cases hr : r ∈ stratumCoords k i
    · exact ((hfold r hr).trans (hcoord r hr)).symm
    · have h₁ := (h β).support p' hp' r (by rwa [hcp'])
      have h₂ := (h γ).support q hγ r (by rwa [hcq])
      simp only [fold, h₁, h₂])
  have e : ((q.1.1.1, p'.1.1.2), p'.1.2) = q.1 :=
    Prod.ext (Prod.ext rfl (ht'.trans ht)) (hs'.trans hs)
  rwa [e] at hmem

/-- Being in one part respects the linkage. -/
theorem IsTaggedPart.isLinkedConst_labelAt (h : ∀ γ, IsTaggedPart k tag σ γ)
    (hbelow : ∀ γ, LiesBelow k tag σ γ) :
    IsLinkedConst (positionLinkage D k) σ (Tower.labelAt σ.family) := fun p _ hs ht hR ↦
  (Tower.labelAt_eq (IsTaggedPart.mem_part_of_linked h (hbelow _) hs ht hR
    (Tower.mem_part_labelAt σ.family p))).symm

/-- **The colour along a cone.** Let a point `p` of a part lie over a point `pS` of the stratum
`i + 1` in the part and let the radial segment from it to the wall stay in the part.  Then a
locally constant colouring respecting the linkage gives both one colour. -/
theorem IsTaggedPart.colour_eq_of_segment (hk : k ≤ n) (h : IsTaggedPart k tag σ β)
    {ι : Type*} {χ : σ.family.total → ι} (hχ : IsLocallyConstant χ)
    (hlink : IsLinkedConst (positionLinkage D k) σ χ) {i : Fin k} {p pS : σ.family.total}
    (hp : p.1 ∈ σ.family.part β) (hpS : pS.1 ∈ σ.family.part β)
    (hj : tag (value σ p) ≤ i) (hiS : tag (value σ pS) = (i : ℕ) + 1)
    (hs : p.1.2 = pS.1.2) (ht : p.1.1.2 = pS.1.1.2) {r : ℝ} {v : ℕ → ℝ}
    (hcone : fold (k - tag (value σ p)) (coordPart n p.1.1.1) =
      Pi.single (radialCoord k i) r + linkEmb k i v +
        fold (k - ((i : ℕ) + 1)) (coordPart n pS.1.1.1))
    (hseg : ∀ t : unitInterval, ∃ q : σ.family.total, q.1 ∈ σ.family.part β ∧
      q.1.2 = p.1.2 ∧ q.1.1.2 = p.1.1.2 ∧ value σ q = value σ p ∧
        fold (k - tag (value σ p)) (coordPart n q.1.1.1) =
          Pi.single (radialCoord k i) ((t : ℝ) * r) + linkEmb k i v +
            fold (k - ((i : ℕ) + 1)) (coordPart n pS.1.1.1)) :
    χ p = χ pS := by
  have hik := i.isLt
  let j := tag (value σ p)
  have hrk : radialCoord k i < k - j := by simp only [radialCoord, j]; omega
  let pos := n + 2 + radialCoord k i
  have hsupp : fold (k - ((i : ℕ) + 1)) (coordPart n pS.1.1.1) (radialCoord k i) = 0 := by
    have h := h.support pS hpS (radialCoord k i) (by rw [hiS]; exact radialCoord_notMem i)
    simp only [fold, h, abs_zero, ite_self]
  have hra : r = |p.1.1.1 pos| := by
    have e := congrFun hcone (radialCoord k i)
    simp only [Pi.add_apply, linkEmb_radialCoord, hsupp, Pi.single_eq_same, add_zero] at e
    rw [← e]
    simp [fold, hrk, coordPart, pos, j]
  let y : unitInterval → ℕ → ℝ := fun t ↦ Function.update p.1.1.1 pos (t * p.1.1.1 pos)
  have hfold : ∀ t, fold (k - j) (coordPart n (y t)) = Pi.single (radialCoord k i) ((t : ℝ) * r) +
      linkEmb k i v + fold (k - ((i : ℕ) + 1)) (coordPart n pS.1.1.1) := fun t ↦ by
    funext q
    by_cases hq : q = radialCoord k i
    · subst hq
      simp only [Pi.add_apply, linkEmb_radialCoord, hsupp, Pi.single_eq_same, add_zero]
      simp [fold, hrk, coordPart, y, pos, hra, abs_mul, abs_of_nonneg t.2.1]
    · have e := congrFun hcone q
      have hne : n + 2 + q ≠ pos := by simp only [pos]; omega
      simp only [Pi.add_apply, Pi.single_eq_of_ne hq] at e ⊢
      rw [← e]
      simp only [fold, coordPart, y, j, Function.update_of_ne hne]
  have e : ∀ t, ∀ s, s < n + 2 → y t s = p.1.1.1 s := fun t s hs ↦
    Function.update_of_ne (by simp only [pos]; omega) _ _
  have hmem : ∀ t, ∃ h' : ((y t, p.1.1.2), p.1.2) ∈ σ.family.part β,
      value σ ⟨_, σ.family.mem_total_of_mem_part h'⟩ = value σ p := fun t ↦ by
    obtain ⟨q, hq, hq₁, hq₂, hv, hfq⟩ := hseg t
    have hstand : IsStandIn n (tag (value σ q)) (y t) := by
      have h' := h.standIn p hp
      rw [hv]
      refine ⟨(e t 0 (by omega)).trans h'.tag, ?_,
        fun s hs hs' ↦ (e t s hs').trans (h'.rest s hs hs')⟩
      rw [Finset.sum_congr rfl fun s hs ↦ by rw [e t (s + 1) (by
        have := Finset.mem_range.1 hs
        omega)]]
      exact h'.sphere
    obtain ⟨h', hv'⟩ := h.invariant q hq (y t) hstand (by
      rw [hv]
      exact (hfold t).trans hfq.symm)
    have e' : ((y t, q.1.1.2), q.1.2) = ((y t, p.1.1.2), p.1.2) := by rw [hq₁, hq₂]
    refine ⟨e' ▸ h', ?_⟩
    rw [← hv]
    refine (congrArg (value σ) (Subtype.ext ?_)).trans hv'
    exact e'.symm
  choose hyp hyv using hmem
  let g : unitInterval → σ.family.total := fun t ↦ ⟨_, σ.family.mem_total_of_mem_part (hyp t)⟩
  have hy : Continuous y :=
    continuous_const.update pos (continuous_subtype_val.mul continuous_const)
  have hg : Continuous g :=
    (((hy.prodMk continuous_const).prodMk continuous_const)).subtype_mk _
  have h10 := (hχ.comp_continuous hg).apply_eq_of_isPreconnected isPreconnected_univ
    (mem_univ (1 : unitInterval)) (mem_univ (0 : unitInterval))
  have hg1 : g 1 = p := Subtype.ext (Prod.ext (Prod.ext (by simp [g, y]) rfl) rfl)
  change χ (g 1) = χ (g 0) at h10
  rw [hg1] at h10
  refine h10.trans (hlink (g 0) pS hs ht
    ⟨⟨j, by omega⟩, i.succ, Fin.le_def.2 (by simp only [Fin.val_succ]; omega), ?_, ?_, ?_, ?_⟩)
  · show y 0 0 = _
    rw [e 0 0 (by omega), (h.standIn p hp).tag]
  · show pS.1.1.1 0 = _
    rw [(h.standIn pS hpS).tag, hiS]
    simp
  · intro _
    show y 0 (n + 2 + (k - _)) = 0
    simp [y, pos, radialCoord]
  · intro q hq
    rw [Fin.val_succ] at hq ⊢
    exact fold_eq_of_cone i hj (hfold 0) hq

end CobordismSingularities.Collar
