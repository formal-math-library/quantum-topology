/-
Surfaces near a vertex of a complex.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.OpenPart
import Canon.Lemmas.DefectTQFT.SmoothBord.OpenSimplex
import Canon.Lemmas.DefectTQFT.SmoothBord.RayCharts
import Canon.Lemmas.DefectTQFT.SmoothSphere.Proofs.ConeGerm

/-!
# Surfaces near a vertex

A surface with strata that is an open part of a complex is near a vertex a cone over the link of the
vertex: the barycentric coordinates of the other vertices are coordinates of the cone.

## Main results

* `DefectTQFT.StratifiedComplex.IsOpenPart.hasTopCoordinates_link`
* `DefectTQFT.StratifiedComplex.IsOpenPart.isConeOn_link`
-/

open Set Filter Topology SignedModel OrientedStratified

universe u v

namespace DefectTQFT.StratifiedComplex

/-- The determinant of the unit matrix without one row, below another row. -/
theorem det_cons_single {j : ℕ} (b : Fin (j + 1)) (ρ : Fin (j + 1) → ℝ) :
    (Matrix.of (Fin.cons ρ fun i : Fin j => Pi.single (b.succAbove i) 1) :
      Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ).det = (-1) ^ (b : ℕ) * ρ b := by
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single b]
  · have h1 : (Matrix.of (Fin.cons ρ fun i : Fin j => Pi.single (b.succAbove i) 1) :
        Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ).submatrix Fin.succ b.succAbove = 1 := by
      ext i l
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [h1]
    simp
  · intro l _ hl
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hl
    rw [Matrix.det_eq_zero_of_row_eq_zero i fun l' => ?_, mul_zero]
    simp [Fin.succAbove_ne]
  · simp

/-- The coordinates of the vertices other than `v` from those of the vertices other than the
least. -/
theorem exists_affine_face {k : ℕ} {s u : Finset ℕ} (hs : s.card = k + 1) {v : ℕ} (hv : v ∈ s)
    (hsu : s.erase v = u) (hu : u.card = k) : ∃ A : (Fin k → ℝ) → Fin k → ℝ,
      (∀ x, HasLocalDegree ((-1) ^ k * shuffleSign u {v}) A x) ∧
        ∀ w : ℕ → ℝ, ∑ i ∈ s, w i = 1 →
          (fun i => w (u.orderEmbOfFin hu i)) = A (simplexCoords hs w) := by
  subst hsu
  obtain ⟨b, rfl⟩ : ∃ b, s.orderEmbOfFin hs b = v := Set.mem_range.1 (by simpa using hv)
  rw [shuffleSign_erase hs b]
  have hU := orderEmbOfFin_erase hs b hu
  simp only [hU]
  rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b, rfl⟩
  · refine ⟨id, fun x => ?_, fun w _ => funext fun i => by simp [simplexCoords]⟩
    convert hasLocalDegree_id x using 1
    simp [← mul_pow]
  · obtain _ | k := k
    · exact b.elim0
    refine ⟨_, fun x => hasLocalDegree_affine (M := Matrix.of (Fin.cons (fun _ => -1)
      fun i : Fin k => Pi.single (b.succAbove i) 1)) ?_ (Pi.single 0 1) x, fun w hw => ?_⟩
    · have h : k + 1 + (k + 1 - (b.succ : ℕ)) + b + 1 = 2 * (k + 1) := by simp; omega
      rw [det_cons_single, sign]
      push_cast
      rw [← mul_assoc, ← pow_add, ← pow_add, mul_neg_one, ← neg_one_mul, ← pow_succ', h, pow_mul]
      norm_num
    · rw [← Finset.sum_orderEmbOfFin hs, Fin.sum_univ_succ] at hw
      refine funext (Fin.cases ?_ fun i => ?_)
      · simp [Matrix.mulVec, dotProduct, simplexCoords]
        linarith
      · simp [Matrix.mulVec, dotProduct, simplexCoords, Pi.single_apply]

/-- The coordinates of the other vertices near the vertex `v`. -/
theorem support_link {n c : ℕ} {L : Fin (n + 1) → Type v} {K : StratifiedComplex L c}
    {p : K.Space} {v : ℕ} (hp : 0 < p.1 v) :
    (K.link v).support (fun w => if w = v then 0 else p.1 w) = (K.support p.1).erase v := by
  have hv := (ne_zero_iff_mem_support p v).1 hp.ne'
  ext w
  rw [mem_support, Finset.mem_erase, ← ne_zero_iff_mem_support]
  refine ⟨fun h => ?_, fun h => ⟨mem_vertexFinset.2 (mem_faces_link.2 ⟨by simpa using h.1.symm,
    Finset.singleton_nonempty w, K.isSome_of_subset p.2.2.2.1 ?_ (Finset.insert_nonempty _ _)⟩),
    by simp [h.1, h.2]⟩⟩
  · by_cases hw : w = v
    · simp [hw] at h
    · exact ⟨hw, by simpa [hw] using h.2⟩
  · exact Finset.insert_subset hv (Finset.singleton_subset_iff.2
      ((ne_zero_iff_mem_support p w).1 h.2))

namespace IsOpenPart

section
variable {n c d j : ℕ} {L : Fin (n + 1) → Type v} {X : Type u} [TopologicalSpace X]
  {P : StratifiedComplex L c} {S : Stratification fullSpace d X} {l : X → Σ i, L i}
  {f : X → P.Space}

/-- Inside a top simplex of its stratum the barycentric coordinates are coordinates of the
stratum. -/
theorem hasTopCoordinates (H : P.IsOpenPart S l f) {s : Finset ℕ} (hs : s.card = j + 1)
    (hT : P.IsTop s) {x : X} (hx : P.support (f x).1 = s) :
    S.HasTopCoordinates j (P.orient s) (fun y => simplexCoords hs (f y).1) x := by
  obtain ⟨y, hy, hc⟩ := id hT
  have hxj : x ∈ S.stratum j := H.mem_stratum_iff.2 ⟨y, by rw [labelAt, hx, hy], by omega⟩
  obtain ⟨e, he, hxe⟩ := (S.strataAtlas j).exists_mem_source ⟨x, hxj⟩
  exact ⟨hxj, e, he, hxe, H.isOriented_stratum he hs hT _ hxe hx
    (by simp [fullSpace])⟩

/-- Inside a top simplex at the vertex `v` the barycentric coordinates of the other vertices are
coordinates of the stratum, with the sign of the simplex of the link, up to a sign that depends on
the dimension. -/
theorem hasTopCoordinates_link (H : P.IsOpenPart S l f) {v : ℕ} {u : Finset ℕ} (hu : u.card = j)
    (hT : (P.link v).IsTop u) {x : X} (hx : P.support (f x).1 = insert v u) :
    S.HasTopCoordinates j ((-1) ^ j * (P.link v).orient u)
      (fun y i => (f y).1 (u.orderEmbOfFin hu i)) x := by
  have hvu : v ∉ u := (mem_faces_link.1 hT.mem_faces).1
  have hs : (insert v u).card = j + 1 := by rw [Finset.card_insert_of_notMem hvu, hu]
  have hTs := (isTop_link hT.mem_faces).1 hT
  obtain ⟨A, hA, hAw⟩ := exists_affine_face hs (Finset.mem_insert_self v u)
    (Finset.erase_insert hvu) hu
  have h0 := H.hasTopCoordinates hs hTs hx
  have h1 := h0.change (hA _) (q' := fun y i => (f y).1 (u.orderEmbOfFin hu i)) (by
      have h2 := (H.isPart j).eventually_support_eq (z := ⟨x, h0.1⟩) (by exact hx.symm ▸ hTs)
      have h3 := eventually_nhdsWithin_iff.1 ((eventually_nhds_subtype_iff _ ⟨x, h0.1⟩
        fun y => P.support (f y).1 = P.support (f x).1).1 h2)
      filter_upwards [h3] with y hy hyj
      exact hAw _ (sum_eq_one P _ (subset_vertexFinset hTs.mem_faces) ((hy hyj).trans hx).le))
  rwa [mul_left_comm, ← orient_link hT] at h1

/-- Inside a simplex of the greatest dimension these are coordinates of the manifold. -/
theorem hasSign_link (H : P.IsOpenPart S l f) {v : ℕ} {u : Finset ℕ} (hu : u.card = d)
    (hT : (P.link v).IsTop u) {x : X} (hx : P.support (f x).1 = insert v u) (hd : d + c = n) :
    S.orientation.HasSign ((-1) ^ d * (P.link v).orient u)
      (fun y i => (f y).1 (u.orderEmbOfFin hu i)) x := by
  have hvu : v ∉ u := (mem_faces_link.1 hT.mem_faces).1
  have hs : (insert v u).card = d + 1 := by rw [Finset.card_insert_of_notMem hvu, hu]
  have hTs := (isTop_link hT.mem_faces).1 hT
  obtain ⟨A, hA, hAw⟩ := exists_affine_face hs (Finset.mem_insert_self v u)
    (Finset.erase_insert hvu) hu
  obtain ⟨e, he, hxe⟩ := S.orientation.exists_mem_source x
  have h1 : S.orientation.HasSign (P.orient (insert v u))
      (fun y => simplexCoords hs (f y).1) x :=
    ⟨e, he, hxe, H.isOriented he hs hTs x hxe hx (by simp [fullSpace])⟩
  have h2 := (h1.comp (hA _)).congr (q' := fun y i => (f y).1 (u.orderEmbOfFin hu i)) (by
    filter_upwards [H.isOpenEmbedding.continuous.continuousAt.eventually
      (eventually_support_subset (f x))] with y hy
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (mem_faces.1 (f y).2.2.2.1)
    have h2 := P.card_le hz
    have h3 := z.1.is_le
    refine hAw _ (sum_eq_one P _ (subset_vertexFinset hTs.mem_faces)
      (Finset.eq_of_subset_of_card_le (hx ▸ hy) (by omega)).ge))
  rwa [mul_left_comm, ← orient_link hT] at h2

end

/-- Near a vertex a surface is a cone over the link of the vertex. -/
theorem isConeOn_link {L : Fin 4 → Type v} {P : StratifiedComplex L 1} {X : Type u}
    [TopologicalSpace X] {S : Stratification fullSpace 2 X} {l : X → Σ i, L i} {f : X → P.Space}
    (H : P.IsOpenPart S l f) {x : X} {v : ℕ} (hx : (f x).1 = Pi.single v 1) :
    IsConeOn S l (P.link v) (fun y w => if w = v then 0 else (f y).1 w) x {y | 0 < (f y).1 v} := by
  have hp : Continuous fun y => (f y).1 :=
    continuous_subtype_val.comp H.isOpenEmbedding.continuous
  have hmem {y : X} (hy : 0 < (f y).1 v) : v ∈ P.support (f y).1 :=
    (ne_zero_iff_mem_support _ v).1 hy.ne'
  have hzero {y : X} (hy : 0 < (f y).1 v) {w : ℕ} (hw : w ∉ (P.support (f y).1).erase v) :
      (if w = v then 0 else (f y).1 w) = 0 := by
    split_ifs with hwv
    · rfl
    · exact not_not.1 fun h0 => hw (Finset.mem_erase.2 ⟨hwv, (ne_zero_iff_mem_support _ w).1 h0⟩)
  have hface {y : X} (hne : ((P.support (f y).1).erase v).Nonempty) (hy : 0 < (f y).1 v) :
      (P.support (f y).1).erase v ∈ (P.link v).faces :=
    mem_faces_link.2 ⟨Finset.notMem_erase v _, hne, by
      rw [Finset.insert_erase (hmem hy)]
      exact (f y).2.2.2.1⟩
  have htop {y : X} (hy : 0 < (f y).1 v) {k : ℕ} {u : Finset ℕ} (hu : u.card = k)
      (hyu : (P.link v).support (fun w => if w = v then 0 else (f y).1 w) = u)
      (hTu : (P.link v).IsTop u) : S.HasTopCoordinates k ((-1) ^ k * (P.link v).orient u)
        (fun z i => if u.orderEmbOfFin hu i = v then 0 else (f z).1 (u.orderEmbOfFin hu i)) y := by
    rw [support_link hy] at hyu
    have h1 := H.hasTopCoordinates_link hu hTu (x := y)
      (by rw [← hyu, Finset.insert_erase (hmem hy)])
    have hne (i) : u.orderEmbOfFin hu i ≠ v := fun h0 =>
      Finset.notMem_erase v (P.support (f y).1) (hyu ▸ h0 ▸ u.orderEmbOfFin_mem hu i)
    simpa only [if_neg (hne _)] using h1
  have hxv : 0 < (f x).1 v := by simp [hx]
  constructor
  · exact isOpen_lt continuous_const ((continuous_apply v).comp hp)
  · exact hxv
  · refine (continuous_pi fun w => ?_).continuousOn
    split_ifs
    · exact continuous_const
    · exact (continuous_apply w).comp hp
  · intro y hy y' hy' e
    have e1 : ∀ w ≠ v, (f y).1 w = (f y').1 w := fun w hw => by simpa [hw] using congrFun e w
    refine H.isOpenEmbedding.injective (Subtype.ext (funext fun w => ?_))
    by_cases hw : w = v
    · have hvP := subset_vertexFinset (f y).2.2.2.1 (hmem hy)
      have h1 := (Finset.add_sum_erase _ _ hvP).trans ((f y).2.2.2.2.trans
        ((Finset.add_sum_erase _ _ hvP).trans (f y').2.2.2.2).symm)
      rw [Finset.sum_congr rfl fun u hu => e1 u (Finset.ne_of_mem_erase hu)] at h1
      exact hw ▸ add_right_cancel h1
    · exact e1 w hw
  · funext w
    by_cases hw : w = v <;> simp [hx, hw]
  · intro y hy
    refine ⟨fun w => ?_, fun w hw => hzero hy fun h0 => hw ?_, ?_⟩
    · dsimp only
      split_ifs
      exacts [le_rfl, (f y).2.1 w]
    · exact (mem_support.1 ((support_link hy).symm ▸ h0)).1
    · rw [support_link hy]
      rcases ((P.support (f y).1).erase v).eq_empty_or_nonempty with h0 | h0
      · exact .inl (funext fun w => hzero hy (by simp [h0]))
      · exact .inr (hface h0 hy)
  · intro y hy hyx
    have hne : ((P.support (f y).1).erase v).Nonempty := by
      refine Finset.nonempty_iff_ne_empty.2 fun h0 => hyx (H.isOpenEmbedding.injective
        (Subtype.ext ?_))
      rw [hx, eq_single_of_support_subset_singleton (f y) (Finset.erase_eq_empty_iff _ _ |>.1 h0
        |>.elim (fun h => by simp [h]) fun h => h.le)]
    rw [support_link hy, label_link_of_mem (hface hne hy), Finset.insert_erase (hmem hy)]
    exact H.labelAt_eq y
  · intro y hy a ha hTa
    have h1 := htop hy (Finset.card_singleton a) ha hTa
    simp_rw [pow_one, neg_one_mul, Finset.orderEmbOfFin_singleton] at h1
    refine (congrArg (S.HasTopCoordinates 1 _ · y) (funext fun z => funext fun i => ?_)).mp h1
    rw [Matrix.cons_val_fin_one]
  · intro y hy a c hac hs
    have hu := (support_link hy).symm.trans hs
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (hface (by simp [hu]) hy)
    rw [hu] at hz
    have h0 := (P.link v).card_le hz
    rw [Finset.card_pair hac.ne] at h0
    have hT : (P.link v).IsTop {a, c} := ⟨z, hz, by
      rw [Finset.card_pair hac.ne]
      have := z.1.is_le
      omega⟩
    have h2 : ⇑(({a, c} : Finset ℕ).orderEmbOfFin (Finset.card_pair hac.ne)) = ![a, c] :=
      (Finset.orderEmbOfFin_unique _ (fun i => by fin_cases i <;> simp) (by simp [hac])).symm
    have h1 := H.hasSign_link (Finset.card_pair hac.ne) hT (x := y)
      (by rw [← hu, Finset.insert_erase (hmem hy)]) rfl
    simp_rw [neg_one_sq, one_mul, h2] at h1
    refine h1.congr (.of_forall fun z => funext fun i => ?_)
    have hva : a ≠ v := fun h => Finset.notMem_erase v (P.support (f y).1) (by simp [hu, h])
    have hvc : c ≠ v := fun h => Finset.notMem_erase v (P.support (f y).1) (by simp [hu, h])
    fin_cases i <;> simp [hva, hvc]

end IsOpenPart

end DefectTQFT.StratifiedComplex
