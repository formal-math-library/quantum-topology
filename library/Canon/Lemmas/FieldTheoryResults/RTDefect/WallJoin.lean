/-
The join around a point of a wall in linear coordinates.
-/
import Canon.DefectTQFT.Bord.Spheres
import Canon.Lemmas.DefectTQFT.Bord.IsoComp
import Canon.Lemmas.FieldTheoryResults.RTDefect.SideSign
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Order.Fin.Tuple

/-!
# The join around a point of a wall in linear coordinates

The link of a vertex of a surface stratum is the join of the boundary of a simplex with the two
points of its transverse sphere.  One linear map carries this join bijectively onto the rays of a
Euclidean space, its first coordinate telling the side.

## Main results

* `FieldTheoryResults.RTDefect.exists_twoPoints`: a complex of the class of two points is two points.
* `FieldTheoryResults.RTDefect.planeCoord`, `FieldTheoryResults.RTDefect.planeInv`: the coordinates and their inverse.
* `FieldTheoryResults.RTDefect.sideSign_join`: the sign of a side in the join.
-/

open Finset

noncomputable section

universe u

namespace FieldTheoryResults.RTDefect

open DefectTQFT DefectTQFT.StratifiedComplex

/-- The complex is a negative point `qn` with label `la` and a positive point `qp` with label
`lb`. -/
structure IsTwoPoints {L : Fin 4 → Type u} (S : StratifiedComplex L 3) (qn qp : ℕ) (la lb : L 3) :
    Prop where
  /-- The points differ. -/
  ne : qn ≠ qp
  /-- There are no other simplices. -/
  faces : ∀ s ∈ S.faces, s = {qn} ∨ s = {qp}
  /-- The label of the negative point. -/
  label_neg : S.label {qn} = some ⟨3, la⟩
  /-- The label of the positive point. -/
  label_pos : S.label {qp} = some ⟨3, lb⟩
  /-- Its sign. -/
  orient_neg : S.orient {qn} = -1
  /-- The other sign. -/
  orient_pos : S.orient {qp} = 1

variable {L : Fin 4 → Type u}

/-- A complex isomorphic to the sphere of two points consists of two such points. -/
theorem exists_twoPoints {S : StratifiedComplex L 3} {la lb : L 3}
    (h : StratifiedComplex.Equivalent (twoPointSphere la lb) S) :
    ∃ qn qp, IsTwoPoints S qn qp la lb := by
  classical
  obtain ⟨e⟩ := h
  have hl0 : (twoPointSphere la lb).label {0} = some ⟨3, la⟩ := by simp [twoPointSphere]
  have hl1 : (twoPointSphere la lb).label {1} = some ⟨3, lb⟩ := by simp [twoPointSphere]
  obtain ⟨φ, hto, -, -, hor⟩ := e.exists_point_map (x := (⟨3, la⟩ : Σ i, L i)) rfl
  obtain ⟨φ', hto', -, -, hor'⟩ := e.exists_point_map (x := (⟨3, lb⟩ : Σ i, L i)) rfl
  have hn : S.orient {φ 0} = -1 := (hor 0 hl0).trans (by simp [twoPointSphere])
  have hp : S.orient {φ' 1} = 1 := (hor' 1 hl1).trans (by simp [twoPointSphere])
  have hne : φ 0 ≠ φ' 1 := fun h => by
    rw [h, hp] at hn
    exact absurd hn (by decide)
  refine ⟨φ 0, φ' 1, hne, fun s hs => ?_, hto 0 hl0, hto' 1 hl1, hn, hp⟩
  have hpt : ∀ x : (twoPointSphere la lb).Space,
      x.1 = Pi.single 0 1 ∨ x.1 = Pi.single 1 1 := fun x => by
    have hx : (if (twoPointSphere la lb).support x.1 = {0} then some _ else
        if (twoPointSphere la lb).support x.1 = {1} then some _ else none :
          Option (Σ i, L i)).isSome := x.2.2.2.1
    split_ifs at hx with h0 h1
    · exact .inl (eq_single_of_support_subset_singleton x h0.le)
    · exact .inr (eq_single_of_support_subset_singleton x h1.le)
    · simp at hx
  have hsub : ∀ p q r : S.Space, p = q ∨ p = r ∨ q = r := fun p q r => by
    rcases hpt (e.toHomeomorph.symm p) with h | h <;>
      rcases hpt (e.toHomeomorph.symm q) with h' | h' <;>
      rcases hpt (e.toHomeomorph.symm r) with h'' | h'' <;>
      first
        | exact .inl (e.toHomeomorph.symm.injective (Subtype.ext (h.trans h'.symm)))
        | exact .inr (.inl (e.toHomeomorph.symm.injective (Subtype.ext (h.trans h''.symm))))
        | exact .inr (.inr (e.toHomeomorph.symm.injective (Subtype.ext (h'.trans h''.symm))))
  obtain ⟨p, hp'⟩ := exists_support_eq hs
  obtain ⟨q, hq⟩ := exists_support_eq (P := S) (s := {φ 0}) (mem_faces.2 (by rw [hto 0 hl0]; rfl))
  obtain ⟨r, hr⟩ := exists_support_eq (P := S) (s := {φ' 1}) (mem_faces.2 (by rw [hto' 1 hl1]; rfl))
  rcases hsub p q r with h | h | h
  · exact .inl (by rw [← hp', h, hq])
  · exact .inr (by rw [← hp', h, hr])
  · rw [h, hr] at hq
    exact absurd (singleton_injective hq).symm hne

section Coordinates

variable (a qn qp : ℕ)

/-- The coordinates of the join: the difference of the weights of the two points first, then the
differences of the weights of the vertices of the simplex with the last one. -/
def planeCoord (w : ℕ → ℝ) : EuclideanSpace ℝ (Fin (a + 1)) :=
  WithLp.toLp 2 (Fin.cons (w (2 * qp + 1) - w (2 * qn + 1))
    fun j : Fin a => w (2 * (j : ℕ)) - w (2 * a))

/-- The least of the coordinates along the wall and zero. -/
def planeLow (v : EuclideanSpace ℝ (Fin (a + 1))) : ℝ :=
  univ.inf' univ_nonempty (Fin.snoc (α := fun _ => ℝ) (fun j : Fin a => v j.succ) 0)

/-- The weights that give the coordinates `v`, not normalised. -/
def planeInv (v : EuclideanSpace ℝ (Fin (a + 1))) (p : ℕ) : ℝ :=
  if p = 2 * qp + 1 then max (v 0) 0
  else if p = 2 * qn + 1 then max (-v 0) 0
  else if h : p % 2 = 0 ∧ p / 2 < a + 1 then
    Fin.snoc (α := fun _ => ℝ) (fun j : Fin a => v j.succ) 0 ⟨p / 2, h.2⟩ - planeLow a v
  else 0

variable {a qn qp}

theorem planeCoord_zero (w : ℕ → ℝ) :
    planeCoord a qn qp w 0 = w (2 * qp + 1) - w (2 * qn + 1) :=
  rfl

/-- The coordinates are linear. -/
theorem planeCoord_smul (s : ℝ) (w : ℕ → ℝ) :
    planeCoord a qn qp (s • w) = s • planeCoord a qn qp w := by
  ext i
  refine i.cases ?_ fun j => ?_ <;> simp [planeCoord, mul_sub]

theorem continuous_planeCoord : Continuous (planeCoord a qn qp) :=
  (PiLp.continuous_toLp 2 fun _ : Fin (a + 1) => ℝ).comp
    (continuous_pi fun i => by refine i.cases ?_ fun j => ?_ <;> simp <;> fun_prop)

theorem continuous_planeInv (p : ℕ) : Continuous fun v => planeInv a qn qp v p := by
  have hsn : ∀ i, Continuous fun v : EuclideanSpace ℝ (Fin (a + 1)) =>
      Fin.snoc (α := fun _ => ℝ) (fun j : Fin a => v j.succ) 0 i := fun i => by
    refine i.lastCases ?_ fun j => ?_ <;> simp <;> fun_prop
  simp only [planeInv]
  split_ifs
  · fun_prop
  · fun_prop
  · exact (hsn _).sub (Continuous.finset_inf'_apply _ fun i _ => hsn i)
  · exact continuous_const

/-- Weights as in a join are found again from their coordinates. -/
theorem planeInv_planeCoord {z : ℕ → ℝ} (h0 : ∀ p, 0 ≤ z p)
    (hz : ∀ p, z p ≠ 0 → (∃ j ≤ a, p = 2 * j) ∨ p = 2 * qn + 1 ∨ p = 2 * qp + 1)
    (hmiss : ∃ j ≤ a, z (2 * j) = 0) (hpn : z (2 * qp + 1) = 0 ∨ z (2 * qn + 1) = 0) :
    planeInv a qn qp (planeCoord a qn qp z) = z := by
  have hsn : ∀ j : Fin (a + 1), Fin.snoc (α := fun _ => ℝ)
      (fun j : Fin a => planeCoord a qn qp z j.succ) 0 j = z (2 * (j : ℕ)) - z (2 * a) := by
    intro j
    refine j.lastCases ?_ fun i => ?_
    · simp
    · simp [planeCoord]
  have hlow : planeLow a (planeCoord a qn qp z) = -z (2 * a) := by
    refine le_antisymm ?_ ((le_inf'_iff _ _).2 fun j _ => ?_)
    · obtain ⟨j, hj, hj0⟩ := hmiss
      refine (inf'_le _ (mem_univ (⟨j, by omega⟩ : Fin (a + 1)))).trans ?_
      rw [hsn]
      simp [hj0]
    · rw [hsn]
      linarith [h0 (2 * (j : ℕ))]
  funext p
  rw [planeInv]
  split_ifs with h1 h2 h3
  · subst h1
    rw [planeCoord_zero]
    rcases hpn with h | h <;> rw [h]
    · rw [zero_sub, max_eq_right (by linarith [h0 (2 * qn + 1)])]
    · rw [sub_zero, max_eq_left (h0 _)]
  · subst h2
    rw [planeCoord_zero, neg_sub]
    rcases hpn with h | h <;> rw [h]
    · rw [sub_zero, max_eq_left (h0 _)]
    · rw [zero_sub, max_eq_right (by linarith [h0 (2 * qp + 1)])]
  · rw [hsn, hlow, sub_neg_eq_add, sub_add_cancel, show 2 * (p / 2) = p by omega]
  · by_contra h
    rcases hz p (Ne.symm h) with ⟨j, hj, rfl⟩ | h' | h'
    · exact h3 ⟨by omega, by omega⟩
    · exact h2 h'
    · exact h1 h'

/-- The weights of coordinates have these coordinates. -/
theorem planeCoord_planeInv (hne : qn ≠ qp) (v : EuclideanSpace ℝ (Fin (a + 1))) :
    planeCoord a qn qp (planeInv a qn qp v) = v := by
  have he : ∀ j, j ≤ a → planeInv a qn qp v (2 * j) =
      Fin.snoc (α := fun _ => ℝ) (fun i : Fin a => v i.succ) 0 ⟨min j a, by omega⟩ -
        planeLow a v := fun j hj => by
    rw [planeInv, if_neg (by omega), if_neg (by omega), dif_pos ⟨by omega, by omega⟩]
    congr 3
    omega
  ext i
  refine i.cases ?_ fun j => ?_
  · rw [planeCoord_zero, planeInv, planeInv, if_pos rfl, if_neg (by omega), if_pos rfl]
    rcases le_total 0 (v 0) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]
  · simp only [planeCoord, WithLp.ofLp_toLp, Fin.cons_succ, he j j.2.le, he a le_rfl]
    rw [show (⟨min (j : ℕ) a, by omega⟩ : Fin (a + 1)) = j.castSucc from
        Fin.ext (by simp [j.2.le]),
      show (⟨min a a, by omega⟩ : Fin (a + 1)) = Fin.last a from Fin.ext (by simp),
      Fin.snoc_castSucc, Fin.snoc_last]
    ring

/-- The weights grow linearly along rays. -/
theorem planeInv_smul {s : ℝ} (hs : 0 ≤ s) (v : EuclideanSpace ℝ (Fin (a + 1))) :
    planeInv a qn qp (s • v) = s • planeInv a qn qp v := by
  have hsn : Fin.snoc (α := fun _ => ℝ) (fun j : Fin a => (s • v) j.succ) 0 =
      fun i => s * Fin.snoc (α := fun _ => ℝ) (fun j : Fin a => v j.succ) 0 i := by
    funext i
    refine i.lastCases ?_ fun j => ?_ <;> simp
  have hlow : planeLow a (s • v) = s * planeLow a v := by
    rw [planeLow, planeLow, hsn]
    exact (apply_inf'_eq_inf'_comp univ_nonempty _ fun x y => mul_min_of_nonneg x y hs).symm
  funext p
  simp only [planeInv, Pi.smul_apply, smul_eq_mul, PiLp.smul_apply]
  split_ifs
  · rw [mul_max_of_nonneg _ _ hs, mul_zero]
  · rw [mul_max_of_nonneg _ _ hs, mul_zero, mul_neg]
  · have := congrFun hsn
    simp only [PiLp.smul_apply, smul_eq_mul] at this
    rw [this, hlow, mul_sub]
  · rw [mul_zero]

end Coordinates

section Join

variable {c a : ℕ} {y : L 2} {o : ℤˣ} {S : StratifiedComplex L 3} {qn qp : ℕ} {la lb : L 3}

/-- The simplices of the join around a point of a wall. -/
theorem mem_faces_join (hca : c + a = 2) (hS : IsTwoPoints S qn qp la lb) {u : Finset ℕ} :
    u ∈ (joinSphere (c + 1) (⟨2, y⟩ : Σ i, L i) o S).faces ↔
      u.Nonempty ∧ evenPart u ⊂ range (a + 1) ∧
        (oddPart u = ∅ ∨ oddPart u = {qn} ∨ oddPart u = {qp}) := by
  have hr : ((2 : Fin 4) : ℕ) + 1 - (c + 1) + 1 = a + 1 := by simp; omega
  rw [mem_faces]
  refine ⟨fun h => ?_, fun ⟨hne, hE, hO⟩ => ?_⟩
  · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨hne, hE, -, hO⟩ := label_joinSphere_eq hz
    refine ⟨nonempty_iff_ne_empty.2 hne, ?_, ?_⟩
    · exact hr ▸ hE
    · rcases hO with ⟨hO, -⟩ | ⟨-, hO⟩
      · exact .inl hO
      · exact .inr (hS.faces _ (mem_faces.2 (by rw [hO]; rfl)))
  · have hE' : evenPart u ⊂ range (((2 : Fin 4) : ℕ) + 1 - (c + 1) + 1) := hr.symm ▸ hE
    have hc : c + 1 ≤ ((2 : Fin 4) : ℕ) + 1 := by simp; omega
    rcases hO with hO | hO | hO
    · rw [label_joinSphere_of hne.ne_empty hE' hc (.inl ⟨hO, rfl⟩)]; rfl
    · rw [label_joinSphere_of hne.ne_empty hE' hc
        (.inr ⟨by simp [hO], hO ▸ hS.label_neg⟩)]; rfl
    · rw [label_joinSphere_of hne.ne_empty hE' hc
        (.inr ⟨by simp [hO], hO ▸ hS.label_pos⟩)]; rfl

/-- The points of the join satisfy the conditions under which coordinates determine weights. -/
theorem planeInv_join (hca : c + a = 2) (hS : IsTwoPoints S qn qp la lb)
    (z : (joinSphere (c + 1) (⟨2, y⟩ : Σ i, L i) o S).Space) :
    planeInv a qn qp (planeCoord a qn qp z.1) = z.1 := by
  classical
  obtain ⟨-, hE, hO⟩ := (mem_faces_join hca hS).1 z.2.2.2.1
  set s := (joinSphere (c + 1) (⟨2, y⟩ : Σ i, L i) o S).support z.1
  have hmem : ∀ p, z.1 p ≠ 0 ↔ p ∈ s := ne_zero_iff_mem_support z
  have hodd : ∀ q, 2 * q + 1 ∈ s → q ∈ oddPart s := fun q hq =>
    mem_image.2 ⟨_, mem_filter.2 ⟨hq, by omega⟩, by omega⟩
  refine planeInv_planeCoord z.2.1 (fun p hp => ?_) ?_ ?_
  · rcases Nat.mod_two_eq_zero_or_one p with h | h
    · refine .inl ⟨p / 2, ?_, by omega⟩
      have := hE.1 (mem_image.2 ⟨p, mem_filter.2 ⟨(hmem p).1 hp, h⟩, rfl⟩)
      simp only [mem_range] at this
      omega
    · have := hodd (p / 2) (by rw [show 2 * (p / 2) + 1 = p by omega]; exact (hmem p).1 hp)
      rcases hO with h' | h' | h' <;> simp only [h', notMem_empty, mem_singleton] at this
      · exact .inr (.inl (by omega))
      · exact .inr (.inr (by omega))
  · obtain ⟨j, hj, hj'⟩ := exists_of_ssubset hE
    refine ⟨j, by simp only [mem_range] at hj; omega, by_contra fun h => hj' ?_⟩
    exact mem_image.2 ⟨2 * j, mem_filter.2 ⟨(hmem _).1 h, by omega⟩, by omega⟩
  · by_contra h
    push Not at h
    have h1 := hodd qp ((hmem _).1 h.1)
    have h2 := hodd qn ((hmem _).1 h.2)
    rcases hO with h' | h' | h' <;> simp only [h', notMem_empty, mem_singleton] at h1 h2
    · exact hS.ne h1.symm
    · exact hS.ne h2

/-- Every ray of the coordinate space meets the join. -/
theorem exists_join_point (hca : c + a = 2) (hS : IsTwoPoints S qn qp la lb)
    {v : EuclideanSpace ℝ (Fin (a + 1))} (hv : v ≠ 0) :
    ∃ (z : (joinSphere (c + 1) (⟨2, y⟩ : Σ i, L i) o S).Space) (t : ℝ), 0 < t ∧
      v = t • planeCoord a qn qp z.1 := by
  classical
  set q := planeInv a qn qp v with hq
  set V : Finset ℕ := insert (2 * qn + 1) (insert (2 * qp + 1) ((range (a + 1)).image (2 * ·)))
  have hlowle : ∀ i, planeLow a v ≤
      Fin.snoc (α := fun _ => ℝ) (fun j : Fin a => v j.succ) 0 i := fun i => inf'_le _ (mem_univ i)
  have hnn : ∀ p, 0 ≤ q p := fun p => by
    rw [hq, planeInv]
    split_ifs
    exacts [le_max_right _ _, le_max_right _ _, sub_nonneg.2 (hlowle _), le_rfl]
  have hout : ∀ p ∉ V, q p = 0 := fun p hp => by
    simp only [V, mem_insert, mem_image, mem_range, not_or] at hp
    rw [hq, planeInv, if_neg hp.2.1, if_neg hp.1, dif_neg]
    exact fun h => hp.2.2 ⟨p / 2, h.2, by omega⟩
  set σ := V.filter fun p => q p ≠ 0 with hσ
  have hσq : ∀ p ∉ σ, q p = 0 := fun p hp => by
    by_cases hpV : p ∈ V
    · exact not_not.1 fun h => hp (mem_filter.2 ⟨hpV, h⟩)
    · exact hout p hpV
  set t := ∑ p ∈ σ, q p with ht
  have hσne : σ.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have h0 : q = (0 : ℝ) • q := funext fun p => by simp [hσq p (by simp [h])]
    apply hv
    rw [← planeCoord_planeInv hS.ne v, ← hq, h0, planeCoord_smul, zero_smul]
  have htpos : 0 < t := sum_pos (fun p hp => (hnn p).lt_of_ne' (mem_filter.1 hp).2) hσne
  obtain ⟨i₀, -, hi₀⟩ := exists_mem_eq_inf' (univ_nonempty (α := Fin (a + 1)))
    (Fin.snoc (α := fun _ => ℝ) (fun j : Fin a => v j.succ) 0)
  have hi₀q : q (2 * (i₀ : ℕ)) = 0 := by
    rw [hq, planeInv, if_neg (by omega), if_neg (by omega),
      dif_pos ⟨by omega, by have := i₀.2; omega⟩, sub_eq_zero, planeLow, hi₀]
    congr 2
    omega
  have hEv : evenPart σ ⊂ range (a + 1) := by
    refine ssubset_iff_of_subset (fun j hj => ?_) |>.2 ⟨i₀, mem_range.2 i₀.2, fun hmem => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hj
      obtain ⟨hp, hp2⟩ := mem_filter.1 hp
      simp only [hσ, V, mem_filter, mem_insert, mem_image, mem_range] at hp
      rcases hp.1 with h | h | ⟨j, hj, h⟩
      · omega
      · omega
      · exact mem_range.2 (by omega)
    · obtain ⟨p, hp, hp'⟩ := mem_image.1 hmem
      obtain ⟨hp, hp2⟩ := mem_filter.1 hp
      exact (mem_filter.1 hp).2 (by rw [show p = 2 * (i₀ : ℕ) by omega, hi₀q])
  have hOd : ∀ q' ∈ oddPart σ, (q' = qn ∧ v 0 < 0) ∨ (q' = qp ∧ 0 < v 0) := fun q' hq' => by
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hq'
    obtain ⟨hp, hp2⟩ := mem_filter.1 hp
    simp only [hσ, V, mem_filter, mem_insert, mem_image, mem_range] at hp
    rcases hp.1 with h | h | ⟨j, hj, h⟩
    · refine .inl ⟨by omega, not_le.1 fun hle => hp.2 ?_⟩
      rw [hq, planeInv, if_neg (by have := hS.ne; omega), if_pos h,
        max_eq_right (neg_nonpos.2 hle)]
    · refine .inr ⟨by omega, not_le.1 fun hle => hp.2 ?_⟩
      rw [hq, planeInv, if_pos h, max_eq_right hle]
    · omega
  have hface : σ ∈ (joinSphere (c + 1) (⟨2, y⟩ : Σ i, L i) o S).faces := by
    refine (mem_faces_join hca hS).2 ⟨hσne, hEv, ?_⟩
    rcases (oddPart σ).eq_empty_or_nonempty with h | ⟨q', hq'⟩
    · exact .inl h
    rcases hOd q' hq' with ⟨rfl, hlt⟩ | ⟨rfl, hgt⟩
    · refine .inr (.inl (eq_singleton_iff_unique_mem.2 ⟨hq', fun r hr => ?_⟩))
      exact ((hOd r hr).resolve_right fun h => lt_asymm hlt h.2).1
    · refine .inr (.inr (eq_singleton_iff_unique_mem.2 ⟨hq', fun r hr => ?_⟩))
      exact ((hOd r hr).resolve_left fun h => lt_asymm hgt h.2).1
  refine ⟨⟨t⁻¹ • q, mem_points_of_mem_faces hface
    (fun p => mul_nonneg (inv_nonneg.2 htpos.le) (hnn p)) (fun p hp => by simp [hσq p hp])
    (by simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, ← ht, inv_mul_cancel₀ htpos.ne'])⟩,
    t, htpos, ?_⟩
  rw [planeCoord_smul, hq, planeCoord_planeInv hS.ne, smul_smul, mul_inv_cancel₀ htpos.ne',
    one_smul]

/-- The side coordinate of a point of the join tells its stratum. -/
theorem labelAt_join (hca : c + a = 2) (hS : IsTwoPoints S qn qp la lb)
    (z : (joinSphere (c + 1) (⟨2, y⟩ : Σ i, L i) o S).Space) :
    (planeCoord a qn qp z.1 0 = 0 ∧
        (joinSphere (c + 1) (⟨2, y⟩ : Σ i, L i) o S).labelAt z = some ⟨2, y⟩) ∨
      (planeCoord a qn qp z.1 0 < 0 ∧
        (joinSphere (c + 1) (⟨2, y⟩ : Σ i, L i) o S).labelAt z = some ⟨3, la⟩) ∨
      (0 < planeCoord a qn qp z.1 0 ∧
        (joinSphere (c + 1) (⟨2, y⟩ : Σ i, L i) o S).labelAt z = some ⟨3, lb⟩) := by
  classical
  obtain ⟨hne, hE, hO⟩ := (mem_faces_join hca hS).1 z.2.2.2.1
  set s := (joinSphere (c + 1) (⟨2, y⟩ : Σ i, L i) o S).support z.1
  have hmem : ∀ q, z.1 (2 * q + 1) ≠ 0 ↔ q ∈ oddPart s := fun q => by
    rw [ne_zero_iff_mem_support z]
    refine ⟨fun h => mem_image.2 ⟨_, mem_filter.2 ⟨h, by omega⟩, by omega⟩, fun h => ?_⟩
    obtain ⟨p, hp, hp'⟩ := mem_image.1 h
    obtain ⟨hp, hp2⟩ := mem_filter.1 hp
    rwa [show 2 * q + 1 = p by omega]
  have hE' : evenPart s ⊂ range (((2 : Fin 4) : ℕ) + 1 - (c + 1) + 1) := by
    have hr : ((2 : Fin 4) : ℕ) + 1 - (c + 1) + 1 = a + 1 := by simp; omega
    exact hr.symm ▸ hE
  have hc : c + 1 ≤ ((2 : Fin 4) : ℕ) + 1 := by simp; omega
  have key : ∀ q, q ∉ oddPart s → z.1 (2 * q + 1) = 0 := fun q hq =>
    not_not.1 fun h => hq ((hmem q).1 h)
  rw [planeCoord_zero]
  rcases hO with h | h | h
  · refine .inl ⟨by rw [key _ (by simp [h]), key _ (by simp [h]), sub_zero], ?_⟩
    exact label_joinSphere_of hne.ne_empty hE' hc (.inl ⟨h, rfl⟩)
  · refine .inr (.inl ⟨?_, ?_⟩)
    · rw [key qp (by simp [h, hS.ne.symm]), zero_sub, neg_lt_zero]
      exact (z.2.1 _).lt_of_ne' ((hmem qn).2 (by simp [h]))
    · exact label_joinSphere_of hne.ne_empty hE' hc (.inr ⟨h.symm ▸ singleton_ne_empty _, h.symm ▸ hS.label_neg⟩)
  · refine .inr (.inr ⟨?_, ?_⟩)
    · rw [key qn (by simp [h, hS.ne]), sub_zero]
      exact (z.2.1 _).lt_of_ne' ((hmem qp).2 (by simp [h]))
    · exact label_joinSphere_of hne.ne_empty hE' hc (.inr ⟨h.symm ▸ singleton_ne_empty _, h.symm ▸ hS.label_pos⟩)

/-- The sign of a side in the join is that of its point, up to the parity of the wall. -/
theorem sideSign_join (hca : c + a = 2) (hS : IsTwoPoints S qn qp la lb) {u : Finset ℕ} {b : ℕ}
    {w : L 3} (hu : (joinSphere (c + 1) (⟨2, y⟩ : Σ i, L i) o S).label u = some ⟨2, y⟩)
    (huc : u.card + (c + 1) = 3) (hb : b ∉ u)
    (hw : (joinSphere (c + 1) (⟨2, y⟩ : Σ i, L i) o S).label (insert b u) = some ⟨3, w⟩) :
    ∃ q, b = 2 * q + 1 ∧ (q = qn ∨ q = qp) ∧ S.label {q} = some ⟨3, w⟩ ∧
      sideSign (joinSphere (c + 1) (⟨2, y⟩ : Σ i, L i) o S) u b =
        -(S.orient {q} * (-1) ^ a) := by
  classical
  set J := joinSphere (c + 1) (⟨2, y⟩ : Σ i, L i) o S
  obtain ⟨-, -, -, hO⟩ := label_joinSphere_eq hu
  have hOu : oddPart u = ∅ := by
    rcases hO with h | ⟨-, h⟩
    · exact h.1
    · rcases hS.faces _ (mem_faces.2 (by rw [h]; rfl)) with e | e <;> rw [e] at h
      · rw [hS.label_neg] at h; simp at h
      · rw [hS.label_pos] at h; simp at h
  obtain ⟨-, -, -, hO'⟩ := label_joinSphere_eq hw
  rcases hO' with ⟨-, h⟩ | ⟨hne', hl⟩
  · simp at h
  have hbodd : b % 2 = 1 := by
    by_contra h
    apply hne'
    rw [← hOu, oddPart, oddPart, filter_insert, if_neg h]
  have hO2 : oddPart (insert b u) = {b / 2} := by
    rw [oddPart, filter_insert, if_pos hbodd, image_insert, ← oddPart, hOu]
    rfl
  have hE2 : evenPart (insert b u) = evenPart u := by
    rw [evenPart, evenPart, filter_insert, if_neg (by omega)]
  rw [hO2] at hl
  refine ⟨b / 2, by omega, ?_, hl, ?_⟩
  · rcases hS.faces _ (mem_faces.2 (by rw [hl]; rfl)) with e | e
    exacts [.inl (singleton_injective e), .inr (singleton_injective e)]
  have h1 := orient_joinSphere (c := c + 1) (x := (⟨2, y⟩ : Σ i, L i)) (o := o) (S := S) (u := u)
    ⟨_, hu, huc⟩
  have h2 := orient_joinSphere (c := c + 1) (x := (⟨2, y⟩ : Σ i, L i)) (o := o) (S := S)
    (u := insert b u) ⟨_, hw, by rw [card_insert_of_notMem hb]; simp; omega⟩
  rw [hO2, hE2, if_neg (singleton_ne_empty _)] at h2
  rw [hOu, if_pos rfl, image_empty] at h1
  have hu' : (evenPart u).image (2 * ·) = u := by
    conv_rhs => rw [eq_union_parts u, hOu, image_empty, Finset.union_empty]
  have hb' : ({b / 2} : Finset ℕ).image (2 * · + 1) = {b} := by
    simp only [image_singleton, singleton_inj]
    omega
  rw [hu', show shuffleSign ∅ u = 1 from by simp [shuffleSign], mul_one, mul_one] at h1
  rw [hu', hb'] at h2
  have hsw := shuffleSign_swap u hb
  rw [show u.card = a by omega] at hsw
  rw [sideSign_eq, h1, h2, ← hsw]
  generalize (-1 : ℤˣ) ^ ((range (((2 : Fin 4) : ℕ) + 1 - (c + 1) + 1) \ evenPart u).sum id) = e,
    S.orient {b / 2} = q', shuffleSign u {b} = s₁, shuffleSign {b} u = s₂
  rcases Int.units_eq_one_or o with rfl | rfl <;> rcases Int.units_eq_one_or e with rfl | rfl <;>
    simp [mul_comm, mul_left_comm]

end Join

end FieldTheoryResults.RTDefect
