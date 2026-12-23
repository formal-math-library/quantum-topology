/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.TRI.MultiDiagramDomains
import Canon.Lemmas.FloerAnalysis.TRI.FiniteDomains

/-!
# Finitely many non-negative domains, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.TRI.FiniteDomains`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

noncomputable section

namespace FarFloer.Based

open FloerAnalysis

open HeegaardFloer HeegaardFloer.DivisorLift Complex Metric Set
open scoped Topology

namespace MultiDiagram

variable {n : ℕ} (D : MultiDiagram n)

/-- The multi-periodic domains form a group. -/
def multiPeriodicDomains : AddSubgroup (D.Surface → ℤ) where
  carrier := {φ | D.IsMultiPeriodicDomain φ}
  add_mem' {φ ψ} hφ hψ i := by
    obtain ⟨hφ, hφb, hφc⟩ := hφ i
    obtain ⟨hψ, hψb, hψc⟩ := hψ i
    refine ⟨fun x hx y hy => ?_, fun y hy => ?_, fun p hp c hc q hq => ?_⟩
    · simp [hφ x hx y hy, hψ x hx y hy]
    · simp [hφb y hy, hψb y hy]
    · simp [mul_add, Finset.sum_add_distrib, hφc p hp c hc q hq, hψc p hp c hc q hq]
  zero_mem' _ := ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ _ => by simp⟩
  neg_mem' {φ} hφ i := by
    obtain ⟨hφ, hφb, hφc⟩ := hφ i
    refine ⟨fun x hx y hy => ?_, fun y hy => ?_, fun p hp c hc q hq => ?_⟩
    · simp [hφ x hx y hy]
    · simp [hφb y hy]
    · simp [Finset.sum_neg_distrib, hφc p hp c hc q hq]

/-- In an admissible multi-diagram a nowhere negative multi-periodic domain is zero. -/
theorem IsAdmissible.eq_zero_of_nonneg {D : MultiDiagram n} (hadm : D.IsAdmissible)
    {φ : D.Surface → ℤ} (hφ : D.IsMultiPeriodicDomain φ)
    (h0 : ∀ p ∉ ⋃ l, familySet D.curve l, 0 ≤ φ p) {p : D.Surface}
    (hp : p ∉ ⋃ l, familySet D.curve l) : φ p = 0 := by
  by_contra hne
  obtain ⟨-, q, hq, hneg⟩ := hadm φ hφ ⟨p, hp, hne⟩
  exact absurd (h0 q hq) hneg.not_ge

/-- **The bound.**  Let every nowhere negative multi-periodic domain that vanishes on `Q` be
zero.  Then the functions that are constant on the regions and have the same values at the
basepoints and on `Q` and the same alternating sums at the crossings are bounded at finitely
many points meeting every region, as far as they are non-negative there. -/
theorem exists_bound_of_alternating {Q : Set D.Surface}
    (hadm : ∀ φ, D.IsMultiPeriodicDomain φ → (∀ q ∈ Q, φ q = 0) →
      (∀ p ∉ ⋃ l, familySet D.curve l, 0 ≤ φ p) → ∀ p ∉ ⋃ l, familySet D.curve l, φ p = 0)
    {B : Set D.Surface} (hB : B.Finite)
    (hBoff : ∀ z ∈ B, z ∉ ⋃ l, familySet D.curve l)
    (hmeet : ∀ p ∉ ⋃ l, familySet D.curve l,
      ∃ z ∈ B, z ∈ connectedComponentIn (⋃ l, familySet D.curve l)ᶜ p)
    (s : Set (D.Surface → ℤ)) (hs : ∀ N ∈ s, ContinuousOn N (⋃ l, familySet D.curve l)ᶜ)
    (hsw : ∀ N ∈ s, ∀ N' ∈ s, ∀ m, N (D.w m) = N' (D.w m))
    (hsQ : ∀ N ∈ s, ∀ N' ∈ s, ∀ q ∈ Q, N q = N' q)
    (halt : ∀ N ∈ s, ∀ N' ∈ s, ∀ i j p κ δ Ψ, i ≠ j → IsCrossingData D.curve i j p κ δ Ψ →
      N (pencilPoint p κ) - N (pencilPoint p (I * κ)) + N (pencilPoint p (-κ)) -
          N (pencilPoint p (-(I * κ))) =
        N' (pencilPoint p κ) - N' (pencilPoint p (I * κ)) + N' (pencilPoint p (-κ)) -
          N' (pencilPoint p (-(I * κ)))) :
    ∃ M : ℕ, ∀ N ∈ s, (∀ z ∈ B, 0 ≤ N z) → ∀ z ∈ B, N z ≤ (M : ℤ) := by
  classical
  have : Finite B := hB.to_subtype
  let res : (D.Surface → ℤ) →+ (B → ℤ) := AddMonoidHom.mk' (fun f z => f z) fun _ _ => rfl
  have hPc : ∀ φ, D.IsMultiPeriodicDomain φ → ∀ x ∉ ⋃ l, familySet D.curve l,
      ∀ y ∈ connectedComponentIn (⋃ l, familySet D.curve l)ᶜ x, φ y = φ x := by
    intro φ hφ x hx y hy
    have hn : 0 < n := lt_of_lt_of_le two_pos D.two_le
    have he : univ \ (familySet D.curve ⟨0, hn⟩ ∪
        ⋃ j ∈ {j | j ≠ (⟨0, hn⟩ : Fin n)}, familySet D.curve j) =
        (⋃ l, familySet D.curve l)ᶜ := by
      rw [← compl_eq_univ_sdiff, compl_inj_iff]
      ext q
      simp only [mem_union, mem_iUnion, mem_ofPred_eq, exists_prop]
      refine ⟨fun h => h.elim (fun h => ⟨_, h⟩) fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ?_⟩
      rcases eq_or_ne j ⟨0, hn⟩ with rfl | hj
      · exact Or.inl h
      · exact Or.inr ⟨j, hj, h⟩
    have h := (hφ ⟨0, hn⟩).1
    exact h x (he.symm.subset hx) y
      (connectedComponentIn_mono x he.symm.subset hy)
  let G : AddSubgroup (D.Surface → ℤ) := D.multiPeriodicDomains ⊓
    { carrier := {φ | ∀ q ∈ Q, φ q = 0}
      add_mem' := fun hφ hψ q hq => by simp [hφ q hq, hψ q hq]
      zero_mem' := fun _ _ => rfl
      neg_mem' := fun hφ q hq => by simp [hφ q hq] }
  have hP : ∀ v ∈ G.map res, 0 ≤ v → v = 0 := by
    rintro _ ⟨φ, ⟨hφ, hφQ⟩, rfl⟩ h0
    refine funext fun z => hadm φ hφ hφQ (fun p hp => ?_) z (hBoff z z.2)
    obtain ⟨y, hyB, hy⟩ := hmeet p hp
    rw [← hPc φ hφ p hp y hy]
    exact h0 ⟨y, hyB⟩
  have hfin := finite_of_sub_mem_of_bounded_below hP 0
    (s := res '' {N ∈ s | ∀ z ∈ B, 0 ≤ N z})
    (by rintro _ ⟨N, hN, rfl⟩ z; exact hN.2 z z.2) ?_
  · obtain ⟨M, hM⟩ := ((hfin.prod (Set.finite_univ (α := B))).image
      fun e => (e.1 e.2).toNat).bddAbove
    refine ⟨M, fun N hN hN0 z hz => (Int.self_le_toNat _).trans ?_⟩
    exact_mod_cast hM ⟨(res N, ⟨z, hz⟩), ⟨⟨N, ⟨hN, hN0⟩, rfl⟩, mem_univ _⟩, rfl⟩
  · rintro _ ⟨N, ⟨hN, -⟩, rfl⟩ _ ⟨N', ⟨hN', -⟩, rfl⟩
    refine ⟨N' - N, ⟨D.isMultiPeriodicDomain_of_alternating ((hs N' hN').sub (hs N hN))
      (fun m => by simp [hsw N hN N' hN' m]) fun i j p κ δ Ψ hij hd => ?_,
      fun q hq => by simp [hsQ N hN N' hN' q hq]⟩, map_sub res _ _⟩
    simp only [Pi.sub_apply]
    linear_combination -(halt N hN N' hN' i j p κ δ Ψ hij hd)

end MultiDiagram

namespace MultiAnalyticData

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D)

/-- The marked points are finitely many and lie off all the circles. -/
theorem marked_finite_and_off :
    Δ.marked.Finite ∧ ∀ z ∈ Δ.marked, z ∉ ⋃ l, familySet D.curve l := by
  obtain ⟨J, hJ⟩ := Δ.exists_isNearlySymmetric
  have hn : 0 < n := lt_of_lt_of_le two_pos D.two_le
  refine ⟨(hJ ⟨0, hn⟩ ⟨0, hn⟩).1.1, fun z hz h => ?_⟩
  obtain ⟨l, hl⟩ := mem_iUnion.1 h
  obtain ⟨k, hk⟩ := mem_iUnion.1 hl
  exact Set.disjoint_left.1 (hJ l l).1.2.1 hz (mem_iUnion.2 ⟨k, Or.inl hk⟩)

/-- Let every nowhere negative multi-periodic domain that vanishes on `Q` be zero.  Then the
non-negative multiplicities of the `w`-free classes of triangles connecting three generators and
with given multiplicities on `Q` are bounded at the marked points. -/
theorem exists_multiplicity_bound_triangle_at {Q : Set D.Surface}
    (hQ : ∀ q ∈ Q, q ∉ ⋃ l, familySet D.curve l)
    (hadm : ∀ φ, D.IsMultiPeriodicDomain φ → (∀ q ∈ Q, φ q = 0) →
      (∀ p ∉ ⋃ l, familySet D.curve l, 0 ≤ φ p) → ∀ p ∉ ⋃ l, familySet D.curve l, φ p = 0)
    {i j l : Fin n} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) (k : D.Surface → ℤ) :
    ∃ M : ℕ, ∀ ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x.1 y.1 v.1,
      IsWFreeTriangle D.w ψ → (∀ q ∈ Q, IsTriangleMultiplicity q ψ (k q)) →
      (∀ z ∈ Δ.marked, ∀ m, IsTriangleMultiplicity z ψ m → 0 ≤ m) →
      ∀ z ∈ Δ.marked, ∀ m, IsTriangleMultiplicity z ψ m → m ≤ (M : ℤ) := by
  have hoff := Δ.marked_finite_and_off
  obtain ⟨M, hM⟩ := D.exists_bound_of_alternating hadm hoff.1 hoff.2 Δ.meetsEveryRegion
    {N | D.IsDomainRelation (Finsupp.single ⟨(i, j), x⟩ 1 + Finsupp.single ⟨(j, l), y⟩ 1 -
      Finsupp.single ⟨(i, l), v⟩ 1) N ∧ ∀ q ∈ Q, N q = k q}
    (fun N hN => hN.1.continuousOn)
    (fun N hN N' hN' m => (hN.1.apply_w m).trans (hN'.1.apply_w m).symm)
    (fun N hN N' hN' q hq => (hN.2 q hq).trans (hN'.2 q hq).symm)
    fun N hN N' hN' a b p κ δ Ψ hab hd => by
      have h := hN.1.two_mul_alternating a b p κ δ Ψ hab hd
      rw [← hN'.1.two_mul_alternating a b p κ δ Ψ hab hd] at h
      exact mul_left_cancel₀ two_ne_zero h
  refine ⟨M, fun ψ hψ hψQ h0 z hz m hm => ?_⟩
  obtain ⟨N, hrel, hN⟩ := D.exists_triangleDomain hij hjl hil ψ hψ
  rw [(hN z (hoff.2 z hz) m).1 hm]
  exact hM N ⟨hrel, fun q hq => ((hN q (hQ q hq) _).1 (hψQ q hq)).symm⟩
    (fun y hy => h0 y hy _ ((hN y (hoff.2 y hy) _).2 rfl)) z hz

/-- The non-negative multiplicities of the `w`-free classes of triangles connecting three
generators are bounded at the marked points. -/
theorem exists_multiplicity_bound_triangle (hadm : D.IsAdmissible) {i j l : Fin n} (hij : i ≠ j)
    (hjl : j ≠ l) (hil : i ≠ l) (x : D.Generator i j) (y : D.Generator j l)
    (v : D.Generator i l) :
    ∃ M : ℕ, ∀ ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x.1 y.1 v.1,
      IsWFreeTriangle D.w ψ →
      (∀ z ∈ Δ.marked, ∀ m, IsTriangleMultiplicity z ψ m → 0 ≤ m) →
      ∀ z ∈ Δ.marked, ∀ m, IsTriangleMultiplicity z ψ m → m ≤ (M : ℤ) := by
  obtain ⟨M, hM⟩ := Δ.exists_multiplicity_bound_triangle_at (Q := ∅) (fun _ hq => hq.elim)
    (fun _ hφ _ h0 _ => hadm.eq_zero_of_nonneg hφ h0) hij hjl hil x y v fun _ => 0
  exact ⟨M, fun ψ hψ => hM ψ hψ fun _ hq => hq.elim⟩

end MultiAnalyticData

end FarFloer.Based
