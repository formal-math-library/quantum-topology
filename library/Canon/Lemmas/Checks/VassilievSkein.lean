/-
The extension of an invariant of string links by the Vassiliev skein relation.
-/
import Canon.Lemmas.Tangle.KinkSingular
import Canon.Lemmas.Tangle.ResolutionIsotopy
import Canon.Tangle.FiniteType

/-!
# The extension of an invariant by the Vassiliev skein relation

Chmutov, Duzhin and Mostovoy extend an invariant of knots to knots with double points by the
Vassiliev skein relation, which replaces one double point after the other by a positive crossing
minus a negative one, and find that the value is the alternating sum over the complete resolution,
for every order of the double points.  For string links this is proved here.

## Main definitions

* `Checks.VassilievSkein.IsCrossing`: one double point is replaced by a crossing.
* `Checks.VassilievSkein.IsExtension`: a function on singular string links extends an invariant by
  the skein relation.

## Main results

* `Checks.VassilievSkein.IsExtension.eq_sum`: an extension is given by the alternating sums.
* `Checks.VassilievSkein.existsUnique_isExtension`: every invariant has exactly one extension.
* `Checks.VassilievSkein.isVassilievStringLinkInvariant_iff`: an invariant is of order at most `d`
  if and only if its extension vanishes on singular string links with more than `d` double points.
-/

open Set TangleB
open scoped ContDiff

namespace Checks.VassilievSkein

variable {n k : ℕ} {p : Fin n → ℝ} {A : Type*} [AddCommGroup A]

/-- The singular string link `K'` arises from `K` when the `j`-th double point is replaced by a
crossing, a positive one if `b` is true and a negative one otherwise: the two branches are moved
apart, and the other double points remain. -/
def IsCrossing (K : SingularStringLink p (k + 1)) (j : Fin (k + 1)) (b : Bool)
    (K' : SingularStringLink p k) : Prop :=
  K'.height = K.height ∧ (∀ i c, K'.branch i c = K.branch (j.succAbove i) c) ∧
    ∃ F, K.IsUnfolding F ∧ ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      K'.strand i t = F (j.insertNth (if b then 1 else -1) 0) i t

/-- **The Vassiliev skein relation.**  The function `w` on singular string links extends the
function `v` on string links: on a string link it has the value of `v`, and the value on a singular
string link is the difference of the values after any one of its double points has been replaced by
a positive and by a negative crossing. -/
structure IsExtension (v : TangleB n 0 → A) (w : ∀ k, SingularStringLink p k → A) : Prop where
  apply_zero (K : SingularStringLink p 0) (T : TangleB n 0) (hT : T.IsStringLink p)
    (hh : T.height = K.height) (harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T.arc i t = K.strand i t) :
    w 0 K = v T
  skein (k : ℕ) (K : SingularStringLink p (k + 1)) (j : Fin (k + 1))
    (K₁ K₂ : SingularStringLink p k) (h₁ : IsCrossing K j true K₁) (h₂ : IsCrossing K j false K₂) :
    w (k + 1) K = w k K₁ - w k K₂

/-- When one coordinate of an unfolding is fixed at a value other than `0`, the points that coincide
are the branches of the other double points. -/
theorem eq_iff_insertNth {K : SingularStringLink p (k + 1)}
    {F : (Fin (k + 1) → ℝ) → Fin n → ℝ → ℝ × ℝ × ℝ} (hF : K.IsUnfolding F) (j : Fin (k + 1))
    {s : ℝ} (hs : s ≠ 0) (u : Fin k → ℝ) (q q' : Fin n × ℝ) (hq : q.2 ∈ Icc (0 : ℝ) 1)
    (hq' : q'.2 ∈ Icc (0 : ℝ) 1) :
    F (j.insertNth s u) q.1 q.2 = F (j.insertNth s u) q'.1 q'.2 ↔
      q = q' ∨ ∃ i b, u i = 0 ∧ q = K.branch (j.succAbove i) b ∧
        q' = K.branch (j.succAbove i) !b := by
  rw [hF.2.2.2.2.2.1 _ q q' hq hq', Fin.exists_iff_succAbove j]
  simp [hs]

/-- **One double point is resolved.**  If a family of curves unfolds `K`, then its members with a
fixed value other than `0` of the `j`-th coordinate unfold the singular string link in which the
`j`-th double point has been replaced by a crossing. -/
theorem isUnfolding_insertNth {K : SingularStringLink p (k + 1)}
    {F : (Fin (k + 1) → ℝ) → Fin n → ℝ → ℝ × ℝ × ℝ} (hF : K.IsUnfolding F) (j : Fin (k + 1))
    {s : ℝ} (hs : s ≠ 0) {K' : SingularStringLink p k} (hh : K'.height = K.height)
    (hb : ∀ i c, K'.branch i c = K.branch (j.succAbove i) c)
    (hK' : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, K'.strand i t = F (j.insertNth s 0) i t) :
    K'.IsUnfolding fun u => F (j.insertNth s u) := by
  have hj : ContDiff ℝ ∞ fun u : Fin k → ℝ => (j.insertNth s u : Fin (k + 1) → ℝ) := by
    refine contDiff_pi.2 fun l => ?_
    induction l using j.succAboveCases with
    | x => simpa using contDiff_const
    | p i => simpa using contDiff_apply ℝ ℝ i
  obtain ⟨h₁, -, h₂, h₃, h₄, -, h₅⟩ := id hF
  refine ⟨fun i => (h₁ i).comp ((hj.comp contDiff_fst).prodMk contDiff_snd),
    fun i t ht => (hK' i t ht).symm, fun u => h₂ _, fun u i => by rw [hh]; exact h₃ _ i,
    fun u i t ht => by rw [hh]; exact h₄ _ i t ht, fun u q q' hq hq' => ?_, fun u i hu => ?_⟩
  · simp only [hb]
    exact eq_iff_insertNth hF j hs u q q' hq hq'
  · simp only [hb, Fin.insertNth_update]
    exact h₅ _ _ (by simpa using hu)

/-- The first two of three vectors with positive triple product are linearly independent. -/
theorem linearIndependent_of_tripleProduct {a b c : ℝ × ℝ × ℝ} (h : 0 < tripleProduct a b c) :
    LinearIndependent ℝ ![a, b] := by
  rw [tripleProduct_eq_dotL_cross, dotL_apply, cross] at h
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have e₁ : s * a.1 + t * b.1 = 0 := congrArg Prod.fst hst
  have e₂ : s * a.2.1 + t * b.2.1 = 0 := congrArg (fun x => x.2.1) hst
  have e₃ : s * a.2.2 + t * b.2.2 = 0 := congrArg (fun x => x.2.2) hst
  constructor <;> refine (mul_eq_zero.1 ?_).resolve_right h.ne'
  · linear_combination (b.2.1 * c.2.2 - b.2.2 * c.2.1) * e₁ - (b.1 * c.2.2 - b.2.2 * c.1) * e₂ +
      (b.1 * c.2.1 - b.2.1 * c.1) * e₃
  · linear_combination -(a.2.1 * c.2.2 - a.2.2 * c.2.1) * e₁ + (a.1 * c.2.2 - a.2.2 * c.1) * e₂ -
      (a.1 * c.2.1 - a.2.1 * c.1) * e₃

/-- Every double point can be replaced by a crossing of either sign, within any given unfolding. -/
theorem exists_isCrossing {K : SingularStringLink p (k + 1)}
    {F : (Fin (k + 1) → ℝ) → Fin n → ℝ → ℝ × ℝ × ℝ} (hF : K.IsUnfolding F) (j : Fin (k + 1))
    {s : ℝ} (hs : s ≠ 0) :
    ∃ K' : SingularStringLink p k, K'.height = K.height ∧
      (∀ i c, K'.branch i c = K.branch (j.succAbove i) c) ∧
      ∀ i t, K'.strand i t = F (j.insertNth s 0) i t := by
  obtain ⟨h₁, -, h₂, h₃, h₄, -, h₅⟩ := id hF
  exact ⟨{
    height := K.height
    strand := F (j.insertNth s 0)
    branch i := K.branch (j.succAbove i)
    height_pos := K.height_pos
    strand_zero i := (h₃ _ i).1
    strand_one i := (h₃ _ i).2
    point_mem := K.point_mem
    strand_contDiff i := (h₁ i).comp (contDiff_const.prodMk contDiff_id)
    strand_deriv_ne_zero := h₂ _
    strand_mem_openBox := h₄ _
    branch_mem i := K.branch_mem _
    strand_eq_iff q q' hq hq' := by simpa using eq_iff_insertNth hF j hs 0 q q' hq hq'
    branch_injective i c i' c' h := by simpa using K.branch_injective _ _ _ _ h
    transversal i := linearIndependent_of_tripleProduct
      (h₅ (j.insertNth s 0) (j.succAbove i) (by simp)) }, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The alternating sum of the values of a function over the members of a complete resolution: the
sign is that of the number of negative crossings. -/
def alternatingSum (v : TangleB n 0 → A) (T : (Fin k → Bool) → TangleB n 0) : A :=
  ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T ε)

/-- The alternating sum over a complete resolution is the difference of the sums over its two
halves, for each of the double points. -/
theorem alternatingSum_succ (v : TangleB n 0 → A) (T : (Fin (k + 1) → Bool) → TangleB n 0)
    (j : Fin (k + 1)) :
    alternatingSum v T = alternatingSum v (fun ε => T (j.insertNth true ε)) -
      alternatingSum v (fun ε => T (j.insertNth false ε)) := by
  have hcard (ε : Fin k → Bool) (b : Bool) :
      (Finset.univ.filter fun l => (j.insertNth b ε : Fin (k + 1) → Bool) l = false).card =
        (Finset.univ.filter fun l => ε l = false).card + if b = false then 1 else 0 := by
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succAbove _ j, add_comm]
    simp
  have e (b : Bool) (ε : Fin k → Bool) :
      (Fin.insertNthEquiv (fun _ => Bool) j) (b, ε) = j.insertNth b ε := rfl
  rw [alternatingSum, ← (Fin.insertNthEquiv (fun _ => Bool) j).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  simp only [e, hcard, alternatingSum, reduceCtorEq, if_false, if_true, add_zero, pow_succ, mul_neg,
    mul_one, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- The corners of an unfolding with a fixed coordinate are one half of the complete resolution. -/
theorem isResolution_insertNth {K : SingularStringLink p (k + 1)}
    {F : (Fin (k + 1) → ℝ) → Fin n → ℝ → ℝ × ℝ × ℝ} {T : (Fin (k + 1) → Bool) → TangleB n 0}
    (hF : K.IsUnfolding F) (hT : ∀ ε, (T ε).IsStringLink p ∧ (T ε).height = K.height ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T ε).arc i t = F (fun j => if ε j then 1 else -1) i t)
    (j : Fin (k + 1)) (b : Bool) {K' : SingularStringLink p k} (hh : K'.height = K.height)
    (hb : ∀ i c, K'.branch i c = K.branch (j.succAbove i) c)
    (hK' : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      K'.strand i t = F (j.insertNth (if b then 1 else -1) 0) i t) :
    K'.IsResolution fun ε => T (j.insertNth b ε) := by
  refine ⟨_, isUnfolding_insertNth hF j (by cases b <;> simp) hh hb hK', fun ε => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hT (j.insertNth b ε)
  refine ⟨h₁, h₂.trans hh.symm, fun i t ht => (h₃ i t ht).trans ?_⟩
  congr 1
  funext l
  induction l using j.succAboveCases <;> simp

/-- The members of a complete resolution are string links of the same height. -/
theorem isStringLink {K : SingularStringLink p k} {T : (Fin k → Bool) → TangleB n 0}
    (hT : K.IsResolution T) (ε : Fin k → Bool) :
    (T ε).IsStringLink p ∧ (T ε).height = K.height := by
  obtain ⟨F, -, hF⟩ := hT
  exact ⟨(hF ε).1, (hF ε).2.1⟩

/-- **The extension is an alternating sum.**  If `w` extends `v` by the Vassiliev skein relation,
then the value of `w` on a singular string link is the alternating sum of the values of `v` over
any of its complete resolutions. -/
theorem IsExtension.eq_sum {v : TangleB n 0 → A} {w : ∀ k, SingularStringLink p k → A}
    (hw : IsExtension v w) {K : SingularStringLink p k} {T : (Fin k → Bool) → TangleB n 0}
    (hT : K.IsResolution T) : w k K = alternatingSum v T := by
  induction k with
  | zero =>
    obtain ⟨F, hF, hTF⟩ := hT
    obtain ⟨h₁, h₂, h₃⟩ := hTF fun _ => false
    rw [hw.apply_zero K _ h₁ h₂ fun i t ht => ?_, alternatingSum,
      Fintype.sum_subsingleton _ fun _ => false]
    · simp
    · rw [h₃ i t ht, ← hF.2.1 i t ht, Subsingleton.elim (0 : Fin 0 → ℝ)]
  | succ k ih =>
    obtain ⟨F, hF, hTF⟩ := hT
    obtain ⟨K₁, h₁, hb₁, hs₁⟩ := exists_isCrossing hF 0 (s := 1) one_ne_zero
    obtain ⟨K₂, h₂, hb₂, hs₂⟩ := exists_isCrossing hF 0 (s := -1) (neg_ne_zero.2 one_ne_zero)
    rw [hw.skein k K 0 K₁ K₂ ⟨h₁, hb₁, F, hF, fun i t _ => hs₁ i t⟩
      ⟨h₂, hb₂, F, hF, fun i t _ => hs₂ i t⟩, alternatingSum_succ v T 0,
      ih (isResolution_insertNth hF hTF 0 true h₁ hb₁ fun i t _ => hs₁ i t),
      ih (isResolution_insertNth hF hTF 0 false h₂ hb₂ fun i t _ => hs₂ i t)]

/-- **Every invariant has exactly one extension.**  A function on string links that has the same
value on isotopic ones extends to singular string links by the Vassiliev skein relation, and the
order in which double points are resolved does not matter. -/
theorem existsUnique_isExtension {v : TangleB n 0 → A}
    (hv : ∀ L L' : TangleB n 0, L.IsStringLink p → L'.IsStringLink p → L.FixedEndIsotopic L' →
      v L = v L') :
    ∃! w : ∀ k, SingularStringLink p k → A, IsExtension v w := by
  have hiso {k : ℕ} {K : SingularStringLink p k} {T T' : (Fin k → Bool) → TangleB n 0}
      (hT : K.IsResolution T) (hT' : K.IsResolution T') (ε : Fin k → Bool) : v (T ε) = v (T' ε) :=
    hv _ _ (isStringLink hT ε).1 (isStringLink hT' ε).1 (hT.fixedEndIsotopic hT' ε)
  have hsum {k : ℕ} {K : SingularStringLink p k} {T T' : (Fin k → Bool) → TangleB n 0}
      (hT : K.IsResolution T) (hT' : K.IsResolution T') :
      alternatingSum v T = alternatingSum v T' :=
    Finset.sum_congr rfl fun ε _ => by rw [hiso hT hT']
  refine ⟨fun k K => alternatingSum v K.exists_isResolution.choose, ⟨fun K T hT hh harc => ?_,
    fun k K j K₁ K₂ h₁ h₂ => ?_⟩, fun w hw => ?_⟩
  · have h : K.IsResolution fun _ => T := K.isResolution_of_zero _ fun _ => ⟨hT, hh, harc⟩
    rw [hsum K.exists_isResolution.choose_spec h, alternatingSum,
      Fintype.sum_subsingleton _ fun _ => false]
    simp
  · obtain ⟨hh₁, hb₁, F, hF, hs₁⟩ := h₁
    obtain ⟨hh₂, hb₂, G, hG, hs₂⟩ := h₂
    obtain ⟨T, hT, ha⟩ := hF.exists_isResolution
    obtain ⟨T', hT', ha'⟩ := hG.exists_isResolution
    have hT₁ := isResolution_insertNth hF (fun ε => ⟨(isStringLink hT ε).1, (isStringLink hT ε).2,
      fun i t _ => by rw [ha]⟩) j true hh₁ hb₁ hs₁
    have hT₂ := isResolution_insertNth hG (fun ε => ⟨(isStringLink hT' ε).1,
      (isStringLink hT' ε).2, fun i t _ => by rw [ha']⟩) j false hh₂ hb₂ hs₂
    rw [hsum K.exists_isResolution.choose_spec hT, hsum K₁.exists_isResolution.choose_spec hT₁,
      hsum K₂.exists_isResolution.choose_spec hT₂, alternatingSum_succ v T j]
    exact congrArg _ (Finset.sum_congr rfl fun ε _ => by rw [hiso hT hT'])
  · funext k K
    exact hw.eq_sum K.exists_isResolution.choose_spec

/-- **Vassiliev invariants.**  An invariant `v` of string links is of order at most `d` if and only
if its extension by the Vassiliev skein relation vanishes on all singular string links with more
than `d` double points. -/
theorem isVassilievStringLinkInvariant_iff {v : TangleB n 0 → A}
    (hv : ∀ L L' : TangleB n 0, L.IsStringLink p → L'.IsStringLink p → L.FixedEndIsotopic L' →
      v L = v L') {h : ℝ} {d : ℕ} :
    IsVassilievStringLinkInvariant p h d v ↔
      ∃ w : ∀ k, SingularStringLink p k → A, IsExtension v w ∧
        ∀ (k : ℕ) (K : SingularStringLink p k), d < k → K.height = h → w k K = 0 := by
  constructor
  · intro hd
    obtain ⟨w, hw, -⟩ := existsUnique_isExtension hv
    refine ⟨w, hw, fun k K hk hK => ?_⟩
    obtain ⟨T, hT⟩ := K.exists_isResolution
    rw [hw.eq_sum hT]
    exact hd.2 k K T hk hK hT
  · rintro ⟨w, hw, h0⟩
    refine ⟨fun L L' hL hL' _ => hv L L' hL hL', fun k K T hk hK hT => ?_⟩
    rw [← h0 k K hk hK, hw.eq_sum hT, alternatingSum]

end Checks.VassilievSkein
