/-
Potentials of cycles of lifted triangles round one vertex.
-/
import Canon.Bridge.Proofs.TorusTheorem.Homology.Boundary
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Potentials round a vertex

A chain of lifted triangles without boundary at the edges is, at the triangles round one vertex,
the boundary of a chain of tetrahedra there: a functional that kills those boundaries is a cocycle
on the link of the vertex below, which is the difference of a function, so it kills the cycle.
Triangles in a set that is connected round the vertex may be left out, with the edges on them: the
function is then constant on their vertices.

## Main definitions

* `TorusTheorem.cellCofaces`: the cells round a cell.

## Main results

* `TorusTheorem.exists_vertexChain`: the chain of tetrahedra.
-/

open Set Topology Geometry
open Canon (topFaces mem_topFaces linkTriangles mem_linkTriangles)
open scoped Manifold Classical

noncomputable section

namespace TorusTheorem

attribute [local instance] pointOrder

open Canon.SphereTheorem (IsCoveredPolyhedron liftedFaces)

variable {M T E : Type*} [TopologicalSpace M] [TopologicalSpace T] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [ChartedSpace (EuclideanHalfSpace 3) M]
  {p : T → M} {K : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E} {k : ℕ}

variable (h : IsCoveredPolyhedron p K K ρ coord)

/-- The cells round a cell. -/
def cellCofaces (k : ℕ) (y : LiftedCell p K ρ k) : Finset (LiftedCell p K ρ (k + 1)) :=
  (finite_setOf_cell_superset h y).toFinset

/-- The cells round a cell are the larger ones. -/
theorem mem_cellCofaces {y : LiftedCell p K ρ k} {x : LiftedCell p K ρ (k + 1)} :
    x ∈ cellCofaces h k y ↔ y.1 ⊆ x.1 := by
  simp [cellCofaces]

omit h [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- A sum against the signed faces of one cell, by the opposite vertices. -/
theorem sum_cellFace_mul (S : Finset (LiftedCell p K ρ k)) (F : LiftedCell p K ρ k → ℚ)
    (x : LiftedCell p K ρ (k + 1)) :
    ∑ y ∈ S, cellFace p K ρ coord k x y * F y =
      ∑ u ∈ x.1, vertexSign (coord ∘ p) x.1 u * ∑ y ∈ S, if y.1 = x.1.erase u then F y else 0 := by
  rw [← Finset.sum_attach x.1]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [cellFace, Finsupp.finsetSum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finsupp.single_apply]
  by_cases e : y.1 = x.1.erase u
  · rw [if_pos (Subtype.ext e.symm : cellErase x u.2 = y), if_pos e]
  · rw [if_neg fun e' => e (congrArg Subtype.val e').symm, if_neg e, mul_zero, zero_mul]

include h

/-- Finitely many cells of each dimension hold a point. -/
theorem finite_setOf_mem (v : T) : {x : LiftedCell p K ρ k | v ∈ x.1}.Finite := by
  refine Set.Finite.of_finite_image (f := fun x => x.1.image (coord ∘ p))
    (h.finite_K.subset (image_subset_iff.2 fun x _ => (h.image_coord_mem x.2.1 : _)))
    fun x hx x' hx' e => Subtype.ext ?_
  exact (h.exists_unique_above (IsCoveredPolyhedron.down_closed x.2.1
    (Finset.singleton_subset_iff.2 hx) (Finset.singleton_nonempty v)) (h.image_coord_mem x'.2.1)
    (Finset.image_subset_image (Finset.singleton_subset_iff.2 hx'))).unique
    ⟨x.2.1, Finset.singleton_subset_iff.2 hx, e⟩ ⟨x'.2.1, Finset.singleton_subset_iff.2 hx', rfl⟩

variable [FiniteDimensional ℝ E] [T2Space M]

/-- A chain of lifted triangles that is a cycle at the edges off a set of triangles which is
connected round a vertex is the boundary of tetrahedra at the other triangles round the vertex. -/
theorem exists_vertexChain (hfull : ρ '' K.space = univ) {z : LiftedCell p K ρ 2 → ℚ} (v : T)
    (X : Set (LiftedCell p K ρ 2))
    (hX : ∀ t ∈ X, ∀ t' ∈ X, v ∈ t.1 → v ∈ t'.1 → Relation.ReflTransGen
      (fun s s' => s ∈ X ∧ s' ∈ X ∧ v ∈ s.1 ∧ v ∈ s'.1 ∧ ∃ w, w ≠ v ∧ w ∈ s.1 ∧ w ∈ s'.1) t t')
    (hz : ∀ e : LiftedCell p K ρ 1, v ∈ e.1 → (∀ t ∈ X, ¬ e.1 ⊆ t.1) →
      ∑ t ∈ cellCofaces h 1 e, z t * cellFace p K ρ coord 1 t e = 0) :
    ∃ m : LiftedCell p K ρ 3 → ℚ, ∀ t : LiftedCell p K ρ 2, v ∈ t.1 → t ∉ X →
      ∑ q ∈ cellCofaces h 2 t, m q * cellFace p K ρ coord 2 q t = z t := by
  set c := coord ∘ p with hc
  let Tv := (finite_setOf_mem h v (k := 2)).toFinset.filter (· ∉ X)
  let Qv := (finite_setOf_mem h v (k := 3)).toFinset
  let Ev := (finite_setOf_mem h v (k := 1)).toFinset
  have hTv : ∀ {t}, t ∈ Tv ↔ v ∈ t.1 ∧ t ∉ X := fun {t} => by simp [Tv]
  have hQv : ∀ {q}, q ∈ Qv ↔ v ∈ q.1 := fun {q} => by simp [Qv]
  have hEv : ∀ {e}, e ∈ Ev ↔ v ∈ e.1 := fun {e} => by simp [Ev]
  let A : Matrix Tv Qv ℚ := fun t q => cellFace p K ρ coord 2 q.1 t.1
  by_cases hmem : (fun t : Tv => z t.1) ∈ LinearMap.range A.mulVecLin
  · obtain ⟨m, hm⟩ := hmem
    refine ⟨fun q => if hq : q ∈ Qv then m ⟨q, hq⟩ else 0, fun t ht htX => ?_⟩
    have hm' : ∑ q : Qv, cellFace p K ρ coord 2 q.1 t * m q = z t := congrFun hm ⟨t, hTv.2 ⟨ht, htX⟩⟩
    calc _ = ∑ q ∈ Qv, (if hq : q ∈ Qv then m ⟨q, hq⟩ else 0) * cellFace p K ρ coord 2 q t :=
          Finset.sum_subset (fun q hq => hQv.2 ((mem_cellCofaces h).1 hq ht)) fun q _ hq => by
            rw [mem_cellCofaces] at hq
            rw [not_not.1 fun e => hq (cellFace_ne_zero_iff.1 e), mul_zero]
      _ = z t := by
          rw [← Finset.sum_coe_sort Qv, ← hm']
          exact Finset.sum_congr rfl fun q _ => by rw [dif_pos q.2, mul_comm]
  exfalso
  obtain ⟨f, hfz, hker⟩ := Submodule.exists_le_ker_of_notMem hmem
  let φ : LiftedCell p K ρ 2 → ℚ := fun t =>
    if ht : t ∈ Tv then f (fun s => if (⟨t, ht⟩ : Tv) = s then 1 else 0) else 0
  have hf : ∀ y : LiftedCell p K ρ 2 → ℚ, f (fun t : Tv => y t.1) = ∑ t ∈ Tv, y t * φ t := by
    intro y
    rw [f.pi_apply_eq_sum_univ, ← Finset.sum_coe_sort Tv]
    exact Finset.sum_congr rfl fun t _ => by simp only [φ, dif_pos t.2, smul_eq_mul]
  let Φ : Finset T → ℚ := fun s => ∑ t ∈ Tv, if t.1 = s then φ t else 0
  have hΦ : ∀ {t : LiftedCell p K ρ 2}, v ∈ t.1 → Φ t.1 = φ t := fun {t} ht => by
    simp only [Φ]
    rw [Finset.sum_eq_single t (fun t' _ hne => if_neg fun e => hne (Subtype.ext e))
      fun hn => by rw [if_pos rfl]; exact dif_neg hn, if_pos rfl]
  have hrel : ∀ q : LiftedCell p K ρ 3, v ∈ q.1 →
      ∑ u ∈ q.1, vertexSign c q.1 u * Φ (q.1.erase u) = 0 := by
    intro q hq
    have h0 := hker ⟨fun q' => if (⟨q, hQv.2 hq⟩ : Qv) = q' then 1 else 0, rfl⟩
    rw [LinearMap.mem_ker] at h0
    simp only [Matrix.mulVecLin_apply] at h0
    rw [← sum_cellFace_mul, ← hf]
    refine Eq.trans (congrArg f (funext fun t => ?_)) h0
    simp [Matrix.mulVec, dotProduct, A]
  -- the cocycle on the link
  set y := c v with hy
  let ε : E → E → ℚ := fun a b => if b < a then -1 else 1
  let g : E → E → ℚ := fun a b => ε a b *
    ∑ t ∈ Tv, if t.1.image c = {y, a, b} then vertexSign c t.1 v * φ t else 0
  have hg : ∀ {t : LiftedCell p K ρ 2} {a b : E}, v ∈ t.1 → t.1.image c = {y, a, b} →
      g a b = ε a b * (vertexSign c t.1 v * φ t) := by
    intro t a b ht e
    simp only [g]
    rw [Finset.sum_eq_single t (fun t' ht' hne => if_neg fun e' => hne (Subtype.ext ?_))
      fun hn => by rw [if_pos e, show φ t = 0 from dif_neg hn, mul_zero], if_pos e]
    exact (h.exists_unique_above (IsCoveredPolyhedron.down_closed t.2.1
      (Finset.singleton_subset_iff.2 ht) (Finset.singleton_nonempty v)) (h.image_coord_mem t.2.1)
      (Finset.image_subset_image (Finset.singleton_subset_iff.2 ht))).unique
      ⟨t'.2.1, Finset.singleton_subset_iff.2 (hTv.1 ht').1, e'.trans e.symm⟩
      ⟨t.2.1, Finset.singleton_subset_iff.2 ht, rfl⟩
  have gself : ∀ a, g a a = 0 := fun a => by
    simp only [g]
    rw [Finset.sum_eq_zero fun t ht => if_neg fun e => ?_, mul_zero]
    have := Finset.card_le_two (a := y) (b := a)
    rw [show ({y, a, a} : Finset E) = {y, a} by simp] at e
    rw [← e, Finset.card_image_of_injOn (h.injOn_coord t.2.1), t.2.2] at this
    omega
  have gswap : ∀ a b, g b a = -g a b := fun a b => by
    rcases eq_or_ne a b with rfl | hne
    · simp [gself]
    simp only [g, ε, Finset.pair_comm b a]
    rcases lt_or_gt_of_ne hne with hlt | hlt <;> simp [hlt, hlt.not_gt]
  have hlink : ∀ {r : Finset E} {a b d : E}, r ∈ linkTriangles h.finite_K y → a ∈ r → b ∈ r →
      d ∈ r → a ≠ b → b ≠ d → a ≠ d → ({v} : Finset T) ∈ liftedFaces p K ρ →
      g a b + g b d = g a d := by
    intro r a b d hr ha hb hd hab hbd had hvl
    obtain ⟨hyr, hrK, hrc⟩ := (mem_linkTriangles h.finite_K).1 hr
    obtain ⟨q, hq, hvq, hqi⟩ := (h.exists_unique_above hvl hrK (by simp [hy, hc])).exists
    have hqi' : q.image c = insert y r := hqi
    rw [Finset.singleton_subset_iff] at hvq
    have hqc : q.card = 4 := by
      rw [← Finset.card_image_of_injOn (h.injOn_coord hq), hqi', Finset.card_insert_of_notMem hyr,
        hrc]
    let q' : LiftedCell p K ρ 3 := ⟨q, hq, hqc⟩
    have hpre : ∀ e ∈ r, ∃ X ∈ q, c X = e := fun e he =>
      Finset.mem_image.1 (hqi'.symm ▸ Finset.mem_insert_of_mem he)
    obtain ⟨X, hX, rfl⟩ := hpre a ha
    obtain ⟨Y, hY, rfl⟩ := hpre b hb
    obtain ⟨Z, hZ, rfl⟩ := hpre d hd
    have hXY : X ≠ Y := fun e => hab (e ▸ rfl)
    have hYZ : Y ≠ Z := fun e => hbd (e ▸ rfl)
    have hXZ : X ≠ Z := fun e => had (e ▸ rfl)
    have hvne : ∀ {U : T}, c U ∈ r → U ≠ v := fun hU e => hyr (by subst e; exact hU)
    have hXv := hvne ha
    have hYv := hvne hb
    have hZv := hvne hd
    have hqe : q = {v, X, Y, Z} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · simp [Finset.insert_subset_iff, hvq, hX, hY, hZ]
      · rw [hqc]
        simp [hXY, hYZ, hXZ, hXv.symm, hYv.symm, hZv.symm]
    have hterm : ∀ U ∈ q, U ≠ v → ∀ {A B : T}, q.erase U = {v, A, B} →
        vertexSign c q U * Φ (q.erase U) =
          -(vertexSign c q v * (vertexSign c (q.erase v) U * (ε (c A) (c B) * g (c A) (c B)))) := by
      intro U hU hUv A B he
      let t : LiftedCell p K ρ 2 := cellErase q' hU
      have hvt : v ∈ t.1 := Finset.mem_erase.2 ⟨hUv.symm, hvq⟩
      have hswap := vertexSign_mul_erase (c := c) (h.injOn_coord hq) hU hvq hUv
      have hgt := hg hvt (a := c A) (b := c B)
        (by show (q.erase U).image c = _; rw [he]; simp [hy])
      have hε : ε (c A) (c B) * ε (c A) (c B) = 1 := by simp only [ε]; split_ifs <;> norm_num
      rw [show q.erase U = t.1 from rfl, hΦ hvt, hgt]
      rw [show t.1 = q.erase U from rfl] at *
      linear_combination (vertexSign c (q.erase U) v * φ t) * hswap -
        (vertexSign c q U * φ t) * vertexSign_mul_self c (q.erase U) v +
        (vertexSign c q v * vertexSign c (q.erase v) U * vertexSign c (q.erase U) v * φ t) * hε
    have hsum := hrel q' hvq
    change ∑ u ∈ q, vertexSign c q u * Φ (q.erase u) = 0 at hsum
    rw [← Finset.add_sum_erase _ _ hvq, show Φ (q.erase v) = 0 from Finset.sum_eq_zero fun t ht =>
      if_neg fun (e : t.1 = q.erase v) => Finset.notMem_erase v q (e ▸ (hTv.1 ht).1),
      mul_zero, zero_add,
      show q.erase v = {X, Y, Z} by
        rw [hqe, Finset.erase_insert (by simp [hXv.symm, hYv.symm, hZv.symm])],
      Finset.sum_insert (by simp [hXY, hXZ]), Finset.sum_pair hYZ] at hsum
    have hev : q.erase v = {X, Y, Z} := by
      rw [hqe, Finset.erase_insert (by simp [hXv.symm, hYv.symm, hZv.symm])]
    have hers : ∀ {U A B : T}, ({v, U, A, B} : Finset T) = q → U ∉ ({v, A, B} : Finset T) →
        q.erase U = {v, A, B} := fun {U A B} e hn => by
      rw [← e, Finset.insert_comm v U, Finset.erase_insert hn]
    rw [hterm X hX hXv (hers (A := Y) (B := Z) hqe.symm (by simp [hXv, hXY, hXZ])),
      hterm Y hY hYv (hers (A := X) (B := Z)
        (by rw [hqe]; ext; simp; tauto) (by simp [hYv, hXY.symm, hYZ])),
      hterm Z hZ hZv (hers (A := X) (B := Y)
        (by rw [hqe]; ext; simp; tauto) (by simp [hZv, hXZ.symm, hYZ.symm])), hev] at hsum
    have hs1 : ∀ {U A B : T}, ({U, A, B} : Finset T) = {X, Y, Z} → U ≠ A → U ≠ B → A ≠ B →
        vertexSign c {X, Y, Z} U = ε (c U) (c A) * ε (c U) (c B) := by
      intro U A B e hUA hUB hAB
      rw [← e, show ({U, A, B} : Finset T) = insert A (insert B {U}) by ext; simp; tauto,
        vertexSign_insert (by simp [hAB, hUA.symm]), vertexSign_insert (by simp [hUB.symm]),
        vertexSign_singleton, mul_one]
    rw [hs1 rfl hXY hXZ hYZ, hs1 (U := Y) (A := X) (B := Z) (Finset.insert_comm _ _ _) hXY.symm
      hYZ hXZ, hs1 (U := Z) (A := X) (B := Y) (by ext; simp; tauto) hXZ.symm hYZ.symm hXY] at hsum
    have hsum' : ε (c X) (c Y) * ε (c X) (c Z) * (ε (c Y) (c Z) * g (c Y) (c Z)) +
        ε (c Y) (c X) * ε (c Y) (c Z) * (ε (c X) (c Z) * g (c X) (c Z)) +
        ε (c Z) (c X) * ε (c Z) (c Y) * (ε (c X) (c Y) * g (c X) (c Y)) = 0 := by
      refine (mul_eq_zero.1 (?_ : -vertexSign c q v * _ = 0)).resolve_left
        (neg_ne_zero.2 (vertexSign_ne_zero c q v))
      linear_combination hsum
    clear hsum
    simp only [ε] at hsum'
    rcases lt_or_gt_of_ne hab with h₁ | h₁ <;> rcases lt_or_gt_of_ne hbd with h₂ | h₂ <;>
      rcases lt_or_gt_of_ne had with h₃ | h₃ <;>
      simp [h₁, h₁.not_gt, h₂, h₂.not_gt, h₃, h₃.not_gt] at hsum' <;>
      linarith
  by_cases hempty : Tv = ∅
  · exact hfz (by rw [hf, hempty, Finset.sum_empty])
  obtain ⟨t₀, ht₀⟩ := Finset.nonempty_iff_ne_empty.2 hempty
  have hvl : ({v} : Finset T) ∈ liftedFaces p K ρ := IsCoveredPolyhedron.down_closed t₀.2.1
    (Finset.singleton_subset_iff.2 (hTv.1 ht₀).1) (Finset.singleton_nonempty v)
  have hyK : ({y} : Finset E) ∈ K.faces := by simpa [hy, hc] using h.image_coord_mem hvl
  obtain ⟨ψ₀, hψ₀⟩ := Canon.exists_potential_linkTriangles h.finite_K
    (isManifoldVertex_coord h hfull y) hyK g fun r hr a ha b hb d hd => by
      rcases eq_or_ne a b with rfl | hab
      · rw [gself, zero_add]
      rcases eq_or_ne b d with rfl | hbd
      · rw [gself, add_zero]
      rcases eq_or_ne a d with rfl | had
      · rw [gself, gswap, neg_add_cancel]
      exact hlink hr ha hb hd hab hbd had hvl
  -- the value at a triangle round the vertex
  have hval : ∀ (t : LiftedCell p K ρ 2) (a b : T), v ∈ t.1 → a ∈ t.1 → b ∈ t.1 → a ≠ v → b ≠ v →
      t.1 = {v, a, b} →
      ε (c a) (c b) * (vertexSign c t.1 v * φ t) = ψ₀ (c b) - ψ₀ (c a) := by
    intro t a b hvt ha hb hav hbv hte
    obtain ⟨q, hqK, htq⟩ := h.exists_mem_tetrahedra t.2.1
    have hqyl : (q.image c).erase y ∈ linkTriangles h.finite_K y := by
      have hyq : y ∈ q.image c := Finset.mem_image_of_mem c (htq hvt)
      refine (mem_linkTriangles h.finite_K).2 ⟨Finset.notMem_erase _ _, ?_, ?_⟩
      · rw [Finset.insert_erase hyq]
        exact h.image_coord_mem hqK.1
      · rw [Finset.card_erase_of_mem hyq, Finset.card_image_of_injOn (h.injOn_coord hqK.1),
          hqK.2]
    have hin : ∀ {U}, U ∈ t.1 → U ≠ v → c U ∈ (q.image c).erase y := fun hU hne =>
      Finset.mem_erase.2 ⟨fun e => hne (h.injOn_coord t.2.1 hU hvt e),
        Finset.mem_image_of_mem c (htq hU)⟩
    rw [← hg hvt (a := c a) (b := c b) (by rw [hte]; simp [hy]),
      hψ₀ _ hqyl _ (hin ha hav) _ (hin hb hbv)]
  -- moved to zero on the triangles left out
  obtain ⟨ψ, hψ, hψ0⟩ : ∃ ψ : E → ℚ, (∀ a b, ψ₀ b - ψ₀ a = ψ b - ψ a) ∧
      ∀ t ∈ X, v ∈ t.1 → ∀ a ∈ t.1, a ≠ v → ψ (c a) = 0 := by
    have hsame : ∀ t ∈ X, v ∈ t.1 → ∀ a ∈ t.1, ∀ b ∈ t.1, a ≠ v → b ≠ v →
        ψ₀ (c a) = ψ₀ (c b) := by
      intro t ht hvt a ha b hb hav hbv
      rcases eq_or_ne a b with rfl | hab
      · rfl
      have hte : t.1 = {v, a, b} := (Finset.eq_of_subset_of_card_le
        (by simp [Finset.insert_subset_iff, hvt, ha, hb])
        (by rw [t.2.2]; simp [hab, hav.symm, hbv.symm])).symm
      have h0 := hval t a b hvt ha hb hav hbv hte
      rw [show φ t = 0 from dif_neg fun hh => (hTv.1 hh).2 ht, mul_zero, mul_zero] at h0
      exact (sub_eq_zero.1 h0.symm).symm
    by_cases hne : ∃ t ∈ X, v ∈ t.1
    · obtain ⟨t₁, ht₁, hvt₁⟩ := hne
      obtain ⟨a₁, ha₁, hav₁⟩ := Finset.exists_mem_ne (show 1 < t₁.1.card by rw [t₁.2.2]; omega) v
      refine ⟨fun u => ψ₀ u - ψ₀ (c a₁), fun a b => by ring, fun t ht hvt a ha hav => ?_⟩
      refine sub_eq_zero.2 ?_
      induction hX t₁ ht₁ t ht hvt₁ hvt generalizing a with
      | refl => exact hsame t₁ ht₁ hvt₁ a ha a₁ ha₁ hav hav₁
      | tail _ hr ih =>
        obtain ⟨hs, hs', hvs, hvs', w, hwv, hw, hw'⟩ := hr
        rw [hsame _ hs' hvs' a ha w hw' hav hwv]
        exact ih hs hvs w hw hwv
    · exact ⟨ψ₀, fun _ _ => rfl, fun t ht hvt => (hne ⟨t, ht, hvt⟩).elim⟩
  let Ψ : Finset T → ℚ := fun e => -vertexSign c e v * ∑ w ∈ e.erase v, ψ (c w)
  have hφ : ∀ t ∈ Tv, φ t = ∑ e ∈ Ev, cellFace p K ρ coord 1 t e * Ψ e.1 := by
    intro t ht
    have hvt := (hTv.1 ht).1
    have htc := h.injOn_coord t.2.1
    obtain ⟨P, Y, hXY, hXYe⟩ := Finset.card_eq_two.1
      (show (t.1.erase v).card = 2 by rw [Finset.card_erase_of_mem hvt, t.2.2])
    have hPt : P ∈ t.1.erase v := by simp [hXYe]
    have hYt : Y ∈ t.1.erase v := by simp [hXYe]
    obtain ⟨hPv, hP⟩ := Finset.mem_erase.1 hPt
    obtain ⟨hYv, hY⟩ := Finset.mem_erase.1 hYt
    have hte : t.1 = {v, P, Y} := by rw [← Finset.insert_erase hvt, hXYe]
    have hgg := (hval t P Y hvt hP hY hPv hYv hte).symm
    rw [hψ] at hgg
    have hcoord : ∀ u ∈ t.1, u ≠ v →
        ∑ e ∈ Ev, (if e.1 = t.1.erase u then Ψ e.1 else 0) = Ψ (t.1.erase u) := by
      intro u hu hne
      exact (Finset.sum_eq_single (cellErase t hu)
        (fun e _ hne' => if_neg fun e' => hne' (Subtype.ext e'))
        fun hn => absurd (hEv.2 (show v ∈ t.1.erase u from Finset.mem_erase.2 ⟨hne.symm, hvt⟩))
          hn).trans (if_pos rfl)
    rw [sum_cellFace_mul, ← Finset.add_sum_erase _ _ hvt, Finset.sum_eq_zero fun e he =>
      if_neg fun (e' : e.1 = t.1.erase v) => Finset.notMem_erase v t.1 (e' ▸ hEv.1 he), mul_zero, zero_add, hXYe,
      Finset.sum_pair hXY, hcoord P hP hPv, hcoord Y hY hYv]
    have sX := vertexSign_mul_erase (c := c) htc hP hvt hPv
    have sY := vertexSign_mul_erase (c := c) htc hY hvt hYv
    rw [hXYe] at sX sY
    have eX : (t.1.erase P).erase v = {Y} := by
      rw [Finset.erase_right_comm, hXYe, Finset.erase_insert (by simpa using hXY)]
    have eY : (t.1.erase Y).erase v = {P} := by
      rw [Finset.erase_right_comm, hXYe, Finset.pair_comm, Finset.erase_insert
        (by simpa using hXY.symm)]
    simp only [Ψ, eX, eY, Finset.sum_singleton]
    have hsX : vertexSign c {P, Y} P = ε (c P) (c Y) := by
      rw [Finset.pair_comm, vertexSign_insert (by simpa using hXY.symm), vertexSign_singleton,
        mul_one]
    have hsY : vertexSign c {P, Y} Y = ε (c Y) (c P) := by
      rw [vertexSign_insert (by simpa using hXY), vertexSign_singleton, mul_one]
    have hεswap : ε (c Y) (c P) = -ε (c P) (c Y) := by
      rcases lt_or_gt_of_ne (fun e => hXY (htc hP hY e) : c P ≠ c Y) with hlt | hlt <;>
        simp [ε, hlt, hlt.not_gt]
    rw [hsX] at sX
    rw [hsY, hεswap] at sY
    have hε : ε (c P) (c Y) * ε (c P) (c Y) = 1 := by simp only [ε]; split_ifs <;> norm_num
    linear_combination ψ (c Y) * sX + ψ (c P) * sY -
      (ε (c P) (c Y) * vertexSign c t.1 v) * hgg -
      φ t * vertexSign_mul_self c t.1 v - (φ t * vertexSign c t.1 v ^ 2) * hε
  refine hfz ?_
  rw [hf, Finset.sum_congr rfl fun t ht => by rw [hφ t ht, Finset.mul_sum], Finset.sum_comm]
  refine Finset.sum_eq_zero fun e he => ?_
  rw [Finset.sum_congr rfl fun t _ => (mul_assoc _ _ _).symm, ← Finset.sum_mul]
  by_cases hout : ∃ t ∈ X, e.1 ⊆ t.1
  · obtain ⟨t, ht, het⟩ := hout
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun w hw => ?_))
    exact hψ0 t ht (het (hEv.1 he)) w (het (Finset.mem_of_mem_erase hw))
      (Finset.ne_of_mem_erase hw)
  push Not at hout
  rw [← Finset.sum_subset (s₁ := cellCofaces h 1 e) (fun t ht => hTv.2
      ⟨(mem_cellCofaces h).1 ht (hEv.1 he), fun htX => hout t htX ((mem_cellCofaces h).1 ht)⟩)
      fun t _ ht => ?_, hz e (hEv.1 he) hout, zero_mul]
  rw [mem_cellCofaces] at ht
  rw [not_not.1 fun e' => ht (cellFace_ne_zero_iff.1 e'), mul_zero]

end TorusTheorem
