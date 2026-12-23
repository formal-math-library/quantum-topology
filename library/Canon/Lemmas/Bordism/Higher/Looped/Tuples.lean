import Canon.Lemmas.Bordism.Higher.Looped.FamilyImage
import Canon.Lemmas.Bordism.Higher.Looped.Fold
import Canon.Lemmas.Bordism.Higher.Looped.Slab
import Canon.Lemmas.Bordism.Higher.ClosedManifoldLoop

/-!
# Folded tuples of bordisms

Tuples of bordisms that lie over no interval in the first `k` of `1 + k` directions are folded
to tuples cut along one direction, held at height `0` in `k` new directions they come back, and
interpolation between the identity and this composite gives families of such tuples.

## Main definitions and results

* `HigherBord.IntSimplex.weight`: the scaling of a direction that keeps folded families bounded.
* `HigherBord.AvoidsLower`: no point lies over an interval in one of the first `k` directions.
* `HigherBord.IsPBordTuple.fold`, `HigherBord.IsPBordTuple.height`,
  `HigherBord.IsPBordTuple.mix`: the three kinds of image.
-/

open Bornology
open scoped ContDiff

namespace HigherBord

variable {r n k l m : ℕ}

/-- The intervals of one multi-index read at an equal one. -/
def castHom {a b : ℕ} (h : a = b) : Fin (a + 1) →o Fin (b + 1) :=
  ⟨Fin.cast (by rw [h]), fun _ _ h => h⟩

/-- Reading at an equal multi-index keeps the first interval. -/
@[simp]
theorem castHom_zero {a b : ℕ} (h : a = b) : castHom h 0 = 0 :=
  Fin.ext rfl

/-- Reading at an equal multi-index keeps the last interval. -/
@[simp]
theorem castHom_last {a b : ℕ} (h : a = b) : castHom h (Fin.last a) = Fin.last b :=
  Fin.ext h

/-- A weight that carries the box of a family of intervals into `[-1, 1]`. -/
noncomputable def IntSimplex.weight {a : ℕ} (I : IntSimplex a l) (s : ExtSimplex l) : ℝ :=
  (1 + I.a 0 s ^ 2 + I.b (Fin.last a) s ^ 2)⁻¹

/-- The weight is positive. -/
theorem IntSimplex.weight_pos {a : ℕ} (I : IntSimplex a l) (s : ExtSimplex l) : 0 < I.weight s :=
  inv_pos.2 (by positivity)

/-- The weight is smooth. -/
theorem IntSimplex.exists_contDiff_weight {a : ℕ} (I : IntSimplex a l) :
    ∃ W : (Fin (l + 1) → ℝ) → ℝ, ContDiff ℝ ∞ W ∧ (∀ y, W y ≠ 0) ∧
      (fun s => W s.1) = I.weight := by
  obtain ⟨A, hA, hA'⟩ := I.smooth_a 0
  obtain ⟨B, hB, hB'⟩ := I.smooth_b (Fin.last a)
  refine ⟨fun y => (1 + A y ^ 2 + B y ^ 2)⁻¹,
    ((contDiff_const.add (hA.pow 2)).add (hB.pow 2)).inv fun y => by positivity,
    fun y => by positivity, funext fun s => ?_⟩
  simp only [IntSimplex.weight, hA', hB']

/-- Weighted coordinates in the box lie in `[-1, 1]`. -/
theorem IntSimplex.abs_weight_mul_le {a : ℕ} (I : IntSimplex a l) {s : ExtSimplex l} {t : ℝ}
    (h1 : I.a 0 s < t) (h2 : t < I.b (Fin.last a) s) : |I.weight s * t| ≤ 1 := by
  rw [abs_mul, abs_of_pos (I.weight_pos s), IntSimplex.weight, inv_mul_le_one₀ (by positivity)]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (I.a 0 s + 1), sq_nonneg (I.b (Fin.last a) s - 1),
    sq_nonneg (I.a 0 s), sq_nonneg (I.b (Fin.last a) s)]

/-- No point lies over an interval in one of the first `k` directions. -/
def AvoidsLower {K : Fin (1 + k) → ℕ} (I : ∀ i, IntSimplex (K i) l)
    (X : Set (TotalInf (1 + k) l)) : Prop :=
  ∀ x ∈ X, ∀ i : Fin (1 + k), (i : ℕ) < k → ∀ j,
    ¬((I i).a j x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (I i).b j x.2.2)

/-- A vector extended by zero is bounded by its norm. -/
theorem abs_extendZero_le (v : Fin r → ℝ) (a : ℕ) : |extendZero r v a| ≤ ‖v‖ := by
  unfold extendZero
  split_ifs with h
  · exact norm_le_pi_norm v ⟨a, h⟩
  · simp

/-- A point between the first and the last interval. -/
theorem between_of_avoidsLower {K : Fin (1 + k) → ℕ} {I : ∀ i, IntSimplex (K i) l}
    {X : Set (TotalInf (1 + k) l)} (hX : AvoidsLower I X) {x : TotalInf (1 + k) l} (hx : x ∈ X)
    (hbox : x.2 ∈ boxFamily I) {i : Fin (1 + k)} (hi : (i : ℕ) < k) :
    (I i).b 0 x.2.2 < x.2.1 i ∧ x.2.1 i < (I i).a (Fin.last (K i)) x.2.2 :=
  ⟨not_le.1 fun h => hX x hx i hi 0 ⟨(hbox i).1.le, h⟩,
    not_le.1 fun h => hX x hx i hi (Fin.last (K i)) ⟨h, (hbox i).2.le⟩⟩

/-- The points of the boxes whose last coordinate and parameter come from a compact set and
that lie between the first and the last interval in the other directions form a compact set. -/
theorem exists_isCompact_of_last {d : ℕ} {K : Fin (1 + k) → ℕ} {K' : Fin d → ℕ}
    (I : ∀ i, IntSimplex (K i) l) (I' : ∀ i, IntSimplex (K' i) l) {i₀ : Fin d}
    (h : K' i₀ = K (lastDir k)) (hI : I' i₀ = (I (lastDir k)).reindex (castHom h))
    {C : Set ((Fin d → ℝ) × ExtSimplex l)} (hC : C ⊆ boxFamily I') (hCc : IsCompact C) :
    ∃ C₀ ⊆ boxFamily I, IsCompact C₀ ∧ ∀ (q : (Fin (1 + k) → ℝ) × ExtSimplex l) (t : Fin d → ℝ),
      (t, q.2) ∈ C → t i₀ = q.1 (lastDir k) →
      (∀ i : Fin (1 + k), (i : ℕ) < k →
        (I i).b 0 q.2 ≤ q.1 i ∧ q.1 i ≤ (I i).a (Fin.last (K i)) q.2) → q ∈ C₀ := by
  let π : (Fin d → ℝ) × ExtSimplex l →
      ({a : Fin (1 + k) // lastDir k ≤ a} → ℝ) × ExtSimplex l :=
    fun p => (fun _ => p.1 i₀, p.2)
  have hQ : π '' C ⊆ upperBox I (lastDir k) := by
    rintro _ ⟨p, hp, rfl⟩ ⟨a, ha⟩
    obtain rfl := eq_lastDir_of_le ha
    have hb := hC hp i₀
    rw [hI, IntSimplex.reindex_a, IntSimplex.reindex_b, castHom_zero, castHom_last] at hb
    exact hb
  obtain ⟨C₀, hC₀, hC₀c, hmem⟩ := exists_isCompact_of_between I (lastDir k) hQ
    (hCc.image ((continuous_pi fun _ => (continuous_apply i₀).comp continuous_fst).prodMk
      continuous_snd))
  refine ⟨C₀, hC₀, hC₀c, fun q t hq hlast hb => hmem q ⟨(t, q.2), hq, ?_⟩ fun a ha => hb a ?_⟩
  · refine Prod.ext (funext fun a => ?_) rfl
    show t i₀ = q.1 a.1
    rw [eq_lastDir_of_le a.2]
    exact hlast
  · exact lt_of_lt_of_le (Fin.lt_def.1 ha) (by simp)

namespace IsPBordTuple

variable {d d' : ℕ} {K : Fin d → ℕ} {K' : Fin d' → ℕ}

/-- A tuple is carried by an injective map to a tuple if each of its entries is carried to the
manifold of a simplex with the new intervals. -/
theorem image {I : ∀ i, IntSimplex (K i) l} {M : Fin m → Set (TotalInf d l)}
    (h : IsPBordTuple n I M) {I' : ∀ i, IntSimplex (K' i) l} {F : TotalInf d l → TotalInf d' l}
    (hF : Function.Injective F) (e : ℕ → ℕ)
    (H : ∀ r β (σ : PBordSimplex r n d K l), σ.I = I → Total.toInf '' σ.M = M β →
      ∃ τ : PBordSimplex (e r) n d' K' l, τ.I = I' ∧ Total.toInf '' τ.M = F '' M β) :
    IsPBordTuple n I' fun β => F '' M β := by
  obtain ⟨⟨r, hr⟩, hd⟩ := h
  refine ⟨⟨e r, fun β => ?_⟩, fun β β' hne => Set.disjoint_image_of_injective hF (hd hne)⟩
  obtain ⟨σ, hI, hM⟩ := hr β
  exact H r β σ hI hM

/-- A tuple without points over open intervals in the first `k` directions has none over closed
ones. -/
theorem avoidsLower {K : Fin (1 + k) → ℕ} {I : ∀ i, IntSimplex (K i) l}
    {M : Fin m → Set (TotalInf (1 + k) l)} (h : IsPBordTuple n I M)
    (hopen : ∀ i : Fin (1 + k), (i : ℕ) < k → ∀ j β, ∀ x ∈ M β,
      ¬((I i).a j x.2.2 < x.2.1 i ∧ x.2.1 i < (I i).b j x.2.2)) (β : Fin m) :
    AvoidsLower I (M β) := by
  intro x hx i hi j hj
  obtain ⟨⟨r, hr⟩, -⟩ := h
  obtain ⟨σ, hI, hM⟩ := hr β
  obtain ⟨y, hy, rfl⟩ := hM.symm.subset hx
  obtain ⟨z, hz, hzs, hza, hzb⟩ := σ.exists_strictly_between i j hy
    (by rw [hI]; exact hj.1) (by rw [hI]; exact hj.2)
  rw [hI, ← hzs] at hza hzb
  exact hopen i hi j β (Total.toInf z) (hM.subset (Set.mem_image_of_mem _ hz)) ⟨hza, hzb⟩

/-- A tuple cut along one direction, held at height `0` between the intervals of `k` new
directions. -/
theorem height {K : Fin 1 → ℕ} {I : ∀ i, IntSimplex (K i) l} {M : Fin m → Set (TotalInf 1 l)}
    (h : IsPBordTuple n I M) {K' : Fin (1 + k) → ℕ} {I' : ∀ i, IntSimplex (K' i) l}
    (hK : K' (lastDir k) = K 0) (hlast : I' (lastDir k) = (I 0).reindex (castHom hK))
    (hbox : ∀ i : Fin (1 + k), (i : ℕ) < k → ∀ s,
      (I' i).a 0 s < 0 ∧ 0 < (I' i).b (Fin.last (K' i)) s)
    (havoid : ∀ i : Fin (1 + k), (i : ℕ) < k → ∀ j s, ¬((I' i).a j s ≤ 0 ∧ 0 ≤ (I' i).b j s)) :
    IsPBordTuple n I' fun β => heightInf k '' M β := by
  refine h.image heightInf_injective id fun r β σ hI hM => ?_
  let L : (Fin (l + 1) → ℝ) →
      ((Fin r → ℝ) × (Fin 1 → ℝ)) →L[ℝ] (Fin r → ℝ) × (Fin (1 + k) → ℝ) := fun _ => heightMap r k
  have happ : ∀ x, Total.toInf (Total.applyFamily L x) = heightInf k x.toInf := toInf_heightMap
  have hlastApp : ∀ x : Total r 1 l,
      (Total.applyFamily L x).2.1 (lastDir k) = x.2.1 0 := fun x => by
    have := congrFun (congrArg (fun y => y.2.1) (happ x)) (lastDir k)
    simp only [heightInf, if_neg (lastDir_not_lt k)] at this
    exact this
  have hlowApp : ∀ (x : Total r 1 l) (i : Fin (1 + k)), (i : ℕ) < k →
      (Total.applyFamily L x).2.1 i = 0 := fun x i hi => by
    have := congrFun (congrArg (fun y => y.2.1) (happ x)) i
    simp only [heightInf, if_pos hi] at this
    exact this
  refine (σ.exists_image_family I' (L := L) contDiff_const
    (fun _ => heightMap_injective r k)
    (fun x hx i => ?_) ?_ (fun C hC hCc => ?_) (fun i' j' x hx h1 h2 => ?_)).imp
    fun τ hτ => ⟨hτ.1, ?_⟩
  · show (I' i).a 0 x.2.2 < (Total.applyFamily L x).2.1 i ∧
      (Total.applyFamily L x).2.1 i < (I' i).b _ x.2.2
    by_cases hi : (i : ℕ) < k
    · rw [hlowApp x i hi]
      exact hbox i hi x.2.2
    · obtain rfl := eq_lastDir_of_not_lt hi
      rw [hlastApp, hlast, IntSimplex.reindex_a, IntSimplex.reindex_b, castHom_zero, castHom_last,
        ← hI]
      exact σ.subset_box x hx 0
  · convert σ.isBounded using 1
    rw [Set.image_image]
    rfl
  · refine ⟨(fun q => (fun _ => q.1 (lastDir k), q.2)) '' C, ?_,
      hCc.image ((continuous_pi fun _ => (continuous_apply (lastDir k)).comp
        continuous_fst).prodMk continuous_snd), fun x _ hxC => ⟨_, hxC, ?_⟩⟩
    · rintro _ ⟨q, hq, rfl⟩ a
      obtain rfl : a = 0 := Subsingleton.elim a 0
      have hb := hC hq (lastDir k)
      rw [hlast, IntSimplex.reindex_a, IntSimplex.reindex_b, castHom_zero, castHom_last] at hb
      rw [hI]
      exact hb
    · refine Prod.ext (funext fun a => ?_) rfl
      rw [Subsingleton.elim a 0]
      exact hlastApp x
  · by_cases hi : (i' : ℕ) < k
    · rw [hlowApp x i' hi] at h1 h2
      exact absurd ⟨h1, h2⟩ (havoid i' hi j' x.2.2)
    · obtain rfl := eq_lastDir_of_not_lt hi
      refine ⟨0, fun _ => ⟨0, le_rfl⟩, fun a b _ => Subtype.ext ((eq_lastDir_of_le a.2).trans
        (eq_lastDir_of_le b.2).symm), fun s z a => ?_, castHom hK j', ?_⟩
      · show (heightMap r k z).2 a.1 = z.2 0
        simp [heightMap, eq_lastDir_of_le a.2]
      · rw [hlastApp, hlast, ← hI] at h1 h2
        exact ⟨h1, h2⟩
  · rw [hτ.2, ← hM, Set.image_image, Set.image_image]
    simp only [happ]

/-- A tuple that lies over no interval in the first `k` directions, folded. -/
theorem fold {K : Fin (1 + k) → ℕ} {I : ∀ i, IntSimplex (K i) l}
    {M : Fin m → Set (TotalInf (1 + k) l)} (h : IsPBordTuple n I M)
    (hM : ∀ β, AvoidsLower I (M β)) {K' : Fin 1 → ℕ} {I' : ∀ i, IntSimplex (K' i) l}
    (hK : K' 0 = K (lastDir k)) (hI' : I' 0 = (I (lastDir k)).reindex (castHom hK)) :
    IsPBordTuple n I' fun β => foldInf (fun a => (I (lowerDir a)).weight) '' M β := by
  choose W hW hW0 hWeq using fun a : Fin k => (I (lowerDir a)).exists_contDiff_weight
  have hWe : (fun a => (I (lowerDir a)).weight) = fun (a : Fin k) (s : ExtSimplex l) => W a s.1 :=
    funext fun a => (hWeq a).symm
  refine h.image (foldInf_injective fun a s => ((I (lowerDir a)).weight_pos s).ne')
    (fun r => k + r) fun r β σ hI hσM => ?_
  let L := foldFamily r W
  have happ : ∀ x, Total.toInf (Total.applyFamily L x) =
      foldInf (fun a => (I (lowerDir a)).weight) x.toInf := fun x => by
    rw [hWe]
    exact toInf_foldFamily W x
  have hlastApp : ∀ x : Total r (1 + k) l,
      (Total.applyFamily L x).2.1 0 = x.2.1 (lastDir k) := fun _ => rfl
  have hmem : ∀ x ∈ σ.M, Total.toInf x ∈ M β ∧ x.2 ∈ boxFamily I := fun x hx =>
    ⟨hσM.subset (Set.mem_image_of_mem _ hx), hI ▸ σ.subset_box x hx⟩
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
  refine (σ.exists_image_family I' (L := L) (contDiff_foldFamily hW)
    (fun S => foldFamily_injective fun a => hW0 a S)
    (fun x hx a => ?_) (isBounded_iff_forall_norm_le.2 ⟨1 + |C|, ?_⟩) (fun C' hC' hCc => ?_)
    (fun i' j' x hx h1 h2 => ?_)).imp
    fun τ hτ => ⟨hτ.1, ?_⟩
  · show (I' a).a 0 x.2.2 < _ ∧ _ < (I' a).b _ x.2.2
    obtain rfl : a = 0 := Subsingleton.elim a 0
    rw [hlastApp, hI', IntSimplex.reindex_a, IntSimplex.reindex_b, castHom_zero, castHom_last]
    exact (hmem x hx).2 (lastDir k)
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    have hv := congrFun (congrArg (fun y : TotalInf 1 l => y.1) (happ x)) (a : ℕ)
    simp only [Total.toInf, extendZero, dif_pos a.isLt, Fin.eta, foldInf] at hv
    rw [Real.norm_eq_abs, hv]
    unfold foldVec
    split_ifs with hak
    · exact (IntSimplex.abs_weight_mul_le _ ((hmem x hx).2 _).1 ((hmem x hx).2 _).2).trans
        (le_add_of_nonneg_right (abs_nonneg C))
    · exact ((abs_extendZero_le x.1 _).trans ((hC x.1 ⟨x, hx, rfl⟩).trans (le_abs_self C))).trans
        (le_add_of_nonneg_left zero_le_one)
  · obtain ⟨C₀, hC₀, hC₀c, hC₀m⟩ := exists_isCompact_of_last I I' hK hI' hC' hCc
    refine ⟨C₀, hI ▸ hC₀, hC₀c, fun x hx hxC => hC₀m x.2 _ hxC (hlastApp x) fun i hi => ?_⟩
    obtain ⟨hb, ha⟩ := between_of_avoidsLower (hM β) (hmem x hx).1 (hmem x hx).2 hi
    exact ⟨hb.le, ha.le⟩
  · obtain rfl : i' = 0 := Subsingleton.elim i' 0
    refine ⟨lastDir k, fun _ => ⟨lastDir k, le_rfl⟩,
      fun a b _ => Subtype.ext (Subsingleton.elim a.1 b.1), fun s z a => rfl, castHom hK j', ?_⟩
    rw [hlastApp, hI', ← hI] at h1 h2
    exact ⟨h1, h2⟩
  · rw [hτ.2, ← hσM, Set.image_image, Set.image_image]
    simp only [happ]

/-- Convex combinations keep strict inequalities. -/
theorem lt_of_convex {μ x y t u : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (hx : x < t) (hy : y < u) :
    (1 - μ) * x + μ * y < (1 - μ) * t + μ * u := by
  rcases h0.eq_or_lt with rfl | h
  · simpa using hx
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.le (sub_nonneg.2 h1))
      (mul_lt_mul_of_pos_left hy h)

/-- A coordinate between the first and the last of two intervals, moved towards `0`, lies in none
of the intervals moved towards those on either side of `0`. -/
theorem not_mem_conv_gap {a : ℕ} {J : IntSimplex a l} (c : Fin (l + 1) → ℝ) (ha1 : a = 1)
    {s : ExtSimplex l} {t : ℝ} (ht : J.b 0 s < t ∧ t < J.a (Fin.last a) s) (j : Fin (a + 1)) :
    ¬((IntSimplex.conv c J (IntSimplex.gap a l)).a j s ≤
        (1 - Real.smoothTransition (ExtSimplex.affine c s)) * t ∧
      (1 - Real.smoothTransition (ExtSimplex.affine c s)) * t ≤
        (IntSimplex.conv c J (IntSimplex.gap a l)).b j s) := by
  rintro ⟨e1, e2⟩
  have h0 := Real.smoothTransition.nonneg (ExtSimplex.affine c s)
  have h1 := Real.smoothTransition.le_one (ExtSimplex.affine c s)
  by_cases hj : j = 0
  · subst hj
    have hg : (IntSimplex.gap a l).b 0 s < 0 := by simp [IntSimplex.gap]
    exact absurd ((lt_of_convex h0 h1 ht.1 hg).trans_le
      (le_of_eq (by rw [mul_zero, add_zero]))) (not_lt.2 e2)
  · have hj' : j = Fin.last a := Fin.ext (by
      have := j.isLt
      have h2 : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
      simp only [Fin.val_last]
      omega)
    subst hj'
    have hg : 0 < (IntSimplex.gap a l).a (Fin.last a) s := by simp [IntSimplex.gap, hj]
    exact absurd (lt_of_le_of_lt (le_of_eq (by rw [mul_zero, add_zero]))
      (lt_of_convex h0 h1 ht.2 hg)) (not_lt.2 e1)

/-- A tuple that lies over no interval in the first `k` directions, interpolated with its folded
copy at height `0`, the intervals being moved towards those on either side of `0`. -/
theorem mix {K : Fin (1 + k) → ℕ} {I : ∀ i, IntSimplex (K i) l}
    {M : Fin m → Set (TotalInf (1 + k) l)} (h : IsPBordTuple n I M)
    (hK : ∀ i : Fin (1 + k), (i : ℕ) < k → K i = 1)
    (hM : ∀ β, AvoidsLower I (M β)) (c : Fin (l + 1) → ℝ) :
    IsPBordTuple n
      (fun i => if (i : ℕ) < k then IntSimplex.conv c (I i) (IntSimplex.gap (K i) l) else I i)
      fun β => mixInf (fun s => Real.smoothTransition (ExtSimplex.affine c s))
        (fun a => (I (lowerDir a)).weight) '' M β := by
  choose W hW hW0 hWeq using fun a : Fin k => (I (lowerDir a)).exists_contDiff_weight
  have hWe : (fun a => (I (lowerDir a)).weight) = fun (a : Fin k) (s : ExtSimplex l) => W a s.1 :=
    funext fun a => (hWeq a).symm
  let I' : ∀ i, IntSimplex (K i) l := fun i =>
    if (i : ℕ) < k then IntSimplex.conv c (I i) (IntSimplex.gap (K i) l) else I i
  have hI'low : ∀ i : Fin (1 + k), (i : ℕ) < k →
      I' i = IntSimplex.conv c (I i) (IntSimplex.gap (K i) l) := fun i hi => if_pos hi
  have hI'last : I' (lastDir k) = (I (lastDir k)).reindex (castHom rfl) :=
    if_neg (lastDir_not_lt k)
  let μ : (Fin (l + 1) → ℝ) → ℝ := fun y => Real.smoothTransition (∑ a, y a * c a)
  have hμ : ContDiff ℝ ∞ μ := Real.smoothTransition.contDiff.comp
    (ContDiff.sum fun a _ => (contDiff_apply ℝ ℝ a).mul contDiff_const)
  have h0 : ∀ y, 0 ≤ μ y := fun _ => Real.smoothTransition.nonneg _
  have h1 : ∀ y, μ y ≤ 1 := fun _ => Real.smoothTransition.le_one _
  refine h.image (mixInf_injective _ fun a s => ((I (lowerDir a)).weight_pos s).ne')
    (fun r => k + r) fun r β σ hI hσM => ?_
  let L := mixFamily r μ W
  have happ : ∀ x, Total.toInf (Total.applyFamily L x) =
      mixInf (fun s => Real.smoothTransition (ExtSimplex.affine c s))
        (fun a => (I (lowerDir a)).weight) x.toInf := fun x => by
    rw [hWe]
    exact toInf_mixFamily μ W x
  have happ2 : ∀ (x : Total r (1 + k) l) (i : Fin (1 + k)), (Total.applyFamily L x).2.1 i =
      if (i : ℕ) < k then (1 - μ x.2.2.1) * x.2.1 i else x.2.1 i := fun x i =>
    congrFun (congrArg (fun y : TotalInf (1 + k) l => y.2.1) (happ x)) i
  have hlastApp : ∀ x : Total r (1 + k) l,
      (Total.applyFamily L x).2.1 (lastDir k) = x.2.1 (lastDir k) := fun x =>
    (happ2 x _).trans (if_neg (lastDir_not_lt k))
  have hmem : ∀ x ∈ σ.M, Total.toInf x ∈ M β ∧ x.2 ∈ boxFamily I := fun x hx =>
    ⟨hσM.subset (Set.mem_image_of_mem _ hx), hI ▸ σ.subset_box x hx⟩
  have hbetween : ∀ x ∈ σ.M, ∀ i : Fin (1 + k), (i : ℕ) < k →
      (I i).b 0 x.2.2 < x.2.1 i ∧ x.2.1 i < (I i).a (Fin.last (K i)) x.2.2 := fun x hx i hi =>
    between_of_avoidsLower (hM β) (hmem x hx).1 (hmem x hx).2 hi
  have hne : ∀ i : Fin (1 + k), (i : ℕ) < k → Fin.last (K i) ≠ 0 := fun i hi he => by
    have := congrArg Fin.val he
    simp [hK i hi] at this
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
  refine (σ.exists_image_family I' (L := L) (contDiff_mixFamily hμ hW)
    (fun S => mixFamily_injective μ fun a => hW0 a S)
    (fun x hx i => ?_) (isBounded_iff_forall_norm_le.2 ⟨1 + |C|, ?_⟩) (fun C' hC' hCc => ?_)
    (fun i' j' x hx e1 e2 => ?_)).imp fun τ hτ => ⟨hτ.1, ?_⟩
  · show (I' i).a 0 x.2.2 < (Total.applyFamily L x).2.1 i ∧
      (Total.applyFamily L x).2.1 i < (I' i).b _ x.2.2
    rw [happ2]
    by_cases hi : (i : ℕ) < k
    · rw [if_pos hi, hI'low i hi]
      obtain ⟨hb, ha⟩ := (hmem x hx).2 i
      have hg : ((IntSimplex.gap (K i) l).a 0 x.2.2 < 0) ∧
          0 < (IntSimplex.gap (K i) l).b (Fin.last (K i)) x.2.2 := by
        simp [IntSimplex.gap, hne i hi]
      exact ⟨(lt_of_convex (h0 _) (h1 _) hb hg.1).trans_le (le_of_eq (by rw [mul_zero, add_zero])),
        lt_of_le_of_lt (le_of_eq (by rw [mul_zero, add_zero]; rfl))
            (lt_of_convex (h0 _) (h1 _) ha hg.2)⟩
    · obtain rfl := eq_lastDir_of_not_lt hi
      rw [if_neg (lastDir_not_lt k), hI'last]
      exact (hmem x hx).2 (lastDir k)
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    have hv := congrFun (congrArg (fun y : TotalInf (1 + k) l => y.1) (happ x)) (a : ℕ)
    simp only [Total.toInf, extendZero, dif_pos a.isLt, Fin.eta, mixInf] at hv
    rw [Real.norm_eq_abs, hv]
    have hx1 : ∀ b, |extendZero r x.1 b| ≤ 1 + |C| := fun b =>
      ((abs_extendZero_le x.1 b).trans ((hC x.1 ⟨x, hx, rfl⟩).trans (le_abs_self C))).trans
        (le_add_of_nonneg_left zero_le_one)
    have hx2 : |(foldInf (fun b => (I (lowerDir b)).weight) x.toInf).1 (a : ℕ)| ≤ 1 + |C| := by
      simp only [foldInf, foldVec]
      split_ifs with hak
      · exact (IntSimplex.abs_weight_mul_le _ ((hmem x hx).2 _).1 ((hmem x hx).2 _).2).trans
          (le_add_of_nonneg_right (abs_nonneg C))
      · exact hx1 _
    obtain ⟨p1, p2⟩ := abs_le.1 (hx1 (a : ℕ))
    obtain ⟨q1, q2⟩ := abs_le.1 hx2
    have m0 : 0 ≤ μ x.2.2.1 := h0 _
    have m1 : μ x.2.2.1 ≤ 1 := h1 _
    change |(1 - μ x.2.2.1) * extendZero r x.1 (a : ℕ) + μ x.2.2.1 *
      (foldInf (fun b => (I (lowerDir b)).weight) x.toInf).1 (a : ℕ)| ≤ _
    exact abs_le.2
      ⟨by nlinarith [mul_le_mul_of_nonneg_left p1 (sub_nonneg.2 m1),
          mul_le_mul_of_nonneg_left q1 m0],
        by nlinarith [mul_le_mul_of_nonneg_left p2 (sub_nonneg.2 m1),
          mul_le_mul_of_nonneg_left q2 m0]⟩
  · obtain ⟨C₀, hC₀, hC₀c, hC₀m⟩ :=
      exists_isCompact_of_last I I' (i₀ := lastDir k) rfl hI'last hC' hCc
    exact ⟨C₀, hI ▸ hC₀, hC₀c, fun x hx hxC => hC₀m x.2 _ hxC (hlastApp x) fun i hi =>
      ⟨(hbetween x hx i hi).1.le, (hbetween x hx i hi).2.le⟩⟩
  · by_cases hi : (i' : ℕ) < k
    · rw [happ2, if_pos hi, hI'low i' hi] at e1 e2
      exact absurd ⟨e1, e2⟩ (not_mem_conv_gap c (hK i' hi) (hbetween x hx i' hi) j')
    · obtain rfl := eq_lastDir_of_not_lt hi
      refine ⟨lastDir k, id, Function.injective_id, fun s z a => ?_, j', ?_⟩
      · obtain rfl : a = ⟨lastDir k, le_rfl⟩ := Subtype.ext (eq_lastDir_of_le a.2)
        simp [L, mixFamily]
      · rw [hlastApp, hI'last, ← hI] at e1 e2
        exact ⟨e1, e2⟩
  · rw [hτ.2, ← hσM, Set.image_image, Set.image_image]
    simp only [happ]

end IsPBordTuple

end HigherBord
