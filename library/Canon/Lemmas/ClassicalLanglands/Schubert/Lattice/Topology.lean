/-
The ind-topology on loops modulo arcs through windows.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Family

/-!
# Closed sets of loops of all sizes

A set of loops stable under arcs on the right is ind-closed when its part of each band and degree
is closed.  Such sets pull back to closed sets along polynomial families.

## Main definitions

* `HopfAlgebra.WeightRep.band`: the loops of given band and degree.
* `HopfAlgebra.WeightRep.IsIndClosed`: ind-closed sets.

## Main results

* `HopfAlgebra.WeightRep.IsClosedSet.inter_band`: closed sets meet bands in closed sets.
* `HopfAlgebra.WeightRep.IsClosedSet.union`: unions of closed sets of one degree are closed.
* `HopfAlgebra.WeightRep.isClosedSet_of_isClosed_points`: closedness may be tested in one window.
* `HopfAlgebra.WeightRep.IsIndClosed.isClosed_preimage`: preimages along families are closed.
-/

noncomputable section

open Multiplicative (ofAdd)
open AlgebraicGeometry (LoopGroup ArcGroup)
open LaurentSeries Grassmannian

universe u

namespace HopfAlgebra.WeightRep

attribute [local instance] AffineVariety.zariskiTopology AffineVariety.projectiveTopology

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ} (V : WeightRep D.torus n)

/-- The loops in the band of radius `N` of degree `e`. -/
def band (N : ℕ) (e : ℤ) : Set (LoopGroup k H k) :=
  {g | InBand N (V.lattice g) ∧ V.degree g = e}

/-- A set of loops stable under arcs on the right with closed part in each band and degree. -/
def IsIndClosed (Z : Set (LoopGroup k H k)) : Prop :=
  (∀ g ∈ Z, ∀ c ∈ (ArcGroup.toLoopGroup k H k).range, g * c ∈ Z) ∧
    ∀ N e, V.IsClosedSet (Z ∩ V.band N e)

/-- The Plücker point of a loop. -/
def point (N d : ℕ) [Nonempty (Fin d → Fin n × Fin (2 * N))] (g : LoopGroup k H k) :
    Projectivization k ((Fin d → Fin n × Fin (2 * N)) → k) :=
  pluckerPoint d (bandWindow N (V.lattice g))

/-- The Plücker points of a set are the images of its members. -/
theorem points_eq_image {N d : ℕ} [Nonempty (Fin d → Fin n × Fin (2 * N))]
    (S : Set (LoopGroup k H k)) : V.points N d S = V.point N d '' S :=
  Set.image_image _ _ _

/-- Loops with one lattice have one degree. -/
theorem degree_eq_of_lattice_eq {g g' : LoopGroup k H k} (h : V.lattice g = V.lattice g') :
    V.degree g = V.degree g' := by
  have h1 := V.degree_eq_zero_of_mem_range (V.lattice_eq_iff.1 h)
  rw [degree_mul, degree_inv] at h1
  omega

/-- Bands grow with the radius. -/
theorem band_mono {N N' : ℕ} (h : N ≤ N') (e : ℤ) : V.band N e ⊆ V.band N' e :=
  fun _ hg => ⟨hg.1.mono h, hg.2⟩

variable [Infinite k] [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X] (b : D.P.Base)

include b in
/-- The codimension of a member of a band. -/
theorem finrank_of_mem_band {N N₀ d : ℕ} {e : ℤ} (hN : N₀ ≤ N) (hd : (d : ℤ) = n * N + e)
    {g : LoopGroup k H k} (hg : g ∈ V.band N₀ e) :
    Module.finrank k ((Fin n × Fin (2 * N) → k) ⧸ bandWindow N (V.lattice g)) = d := by
  have h := V.finrank_window_lattice b (hg.1.mono hN)
  rw [hg.2, ← hd, Nat.cast_inj] at h
  exact h

include b in
/-- The Plücker point of a member of a band determines its lattice. -/
theorem point_inj {N N₀ d : ℕ} {e : ℤ} [Nonempty (Fin d → Fin n × Fin (2 * N))] (hN : N₀ ≤ N)
    (hd : (d : ℤ) = n * N + e) {g g' : LoopGroup k H k} (hg : g ∈ V.band N₀ e)
    (hg' : g' ∈ V.band N₀ e) (h : V.point N d g = V.point N d g') :
    V.lattice g = V.lattice g' :=
  window_injective (hg.1.mono hN) (hg'.1.mono hN)
    (pluckerPoint_inj (V.finrank_of_mem_band b hN hd hg) (V.finrank_of_mem_band b hN hd hg') h)

include b in
/-- A closed set meets a band in a closed set. -/
theorem IsClosedSet.inter_band {S : Set (LoopGroup k H k)} (hS : V.IsClosedSet S) (N₀ : ℕ)
    (e : ℤ) : V.IsClosedSet (S ∩ V.band N₀ e) := by
  obtain ⟨N₁, e₁, hmem, hcl⟩ := hS
  refine ⟨N₁ + N₀, e, fun g hg => ⟨hg.2.1.mono (by omega), hg.2.2⟩, fun N d hN hd _ => ?_⟩
  by_cases he : e₁ = e
  swap
  · rw [show S ∩ V.band N₀ e = ∅ from Set.eq_empty_iff_forall_notMem.2 fun g hg =>
      he ((hmem g hg.1).2.symm.trans hg.2.2)]
    simp [points]
  subst he
  convert (hcl N d (by omega) hd).inter (isClosed_windowFamily (k := k) n N N₀ d) using 1
  ext p
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨⟨_, ⟨g, hg.1, rfl⟩, rfl⟩, ⟨_, (mem_windowFamily_iff (by omega)).2 ⟨_, hg.2.1,
      V.lattice_le_comap_shift g, rfl, V.finrank_of_mem_band b (by omega) hd hg.2⟩, rfl⟩⟩
  · rintro ⟨⟨_, ⟨g, hg, rfl⟩, rfl⟩, ⟨W, hW, he⟩⟩
    obtain ⟨Λ, hΛ, -, rfl, hΛd⟩ := (mem_windowFamily_iff (by omega)).1 hW
    have heq := window_injective ((hmem g hg).1.mono (show N₁ ≤ N by omega))
      (hΛ.mono (show N₀ ≤ N by omega))
      (pluckerPoint_inj (V.finrank_of_mem_band b (show N₁ ≤ N by omega) hd (hmem g hg)) hΛd he.symm)
    exact ⟨_, ⟨g, ⟨hg, heq ▸ hΛ, (hmem g hg).2⟩, rfl⟩, rfl⟩

omit [Infinite k] [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X] in
/-- The empty set is closed. -/
theorem isClosedSet_empty : V.IsClosedSet (∅ : Set (LoopGroup k H k)) :=
  ⟨0, 0, fun _ h => h.elim, fun N d _ _ _ => by simp [points]⟩

omit [Infinite k] [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X] in
/-- The union of two closed sets of one degree is closed. -/
theorem IsClosedSet.union {S S' : Set (LoopGroup k H k)} (hS : V.IsClosedSet S)
    (hS' : V.IsClosedSet S') {e : ℤ} (he : ∀ g ∈ S ∪ S', V.degree g = e) :
    V.IsClosedSet (S ∪ S') := by
  obtain ⟨N₁, e₁, hmem, hcl⟩ := hS
  obtain ⟨N₂, e₂, hmem', hcl'⟩ := hS'
  refine ⟨N₁ + N₂, e, fun g hg => ⟨?_, he g hg⟩, fun N d hN hd _ => ?_⟩
  · rcases hg with hg | hg
    · exact (hmem g hg).1.mono (by omega)
    · exact (hmem' g hg).1.mono (by omega)
  rw [points_eq_image, Set.image_union, ← points_eq_image, ← points_eq_image]
  refine IsClosed.union ?_ ?_
  · rcases S.eq_empty_or_nonempty with rfl | ⟨g, hg⟩
    · simp [points]
    · have : e₁ = e := (hmem g hg).2.symm.trans (he g (Or.inl hg))
      exact hcl N d (by omega) (this ▸ hd)
  · rcases S'.eq_empty_or_nonempty with rfl | ⟨g, hg⟩
    · simp [points]
    · have : e₂ = e := (hmem' g hg).2.symm.trans (he g (Or.inr hg))
      exact hcl' N d (by omega) (this ▸ hd)

omit [Infinite k] [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X] in
/-- A finite union of closed sets of one degree is closed. -/
theorem isClosedSet_biUnion {α : Type*} (s : Finset α) (f : α → Set (LoopGroup k H k))
    (hf : ∀ a ∈ s, V.IsClosedSet (f a)) {e : ℤ} (he : ∀ a ∈ s, ∀ g ∈ f a, V.degree g = e) :
    V.IsClosedSet (⋃ a ∈ s, f a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using V.isClosedSet_empty
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    refine (hf a (Finset.mem_insert_self a s)).union V
      (ih (fun c hc => hf c (Finset.mem_insert_of_mem hc))
        fun c hc => he c (Finset.mem_insert_of_mem hc)) (e := e) ?_
    rintro g (hg | hg)
    · exact he a (Finset.mem_insert_self a s) g hg
    · obtain ⟨c, hc, hg⟩ := Set.mem_iUnion₂.1 hg
      exact he c (Finset.mem_insert_of_mem hc) g hg

omit [Infinite k] [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X] in
/-- A finite union of ind-closed sets is ind-closed. -/
theorem isIndClosed_biUnion {α : Type*} (s : Finset α) (f : α → Set (LoopGroup k H k))
    (hf : ∀ a ∈ s, V.IsIndClosed (f a)) : V.IsIndClosed (⋃ a ∈ s, f a) := by
  refine ⟨fun g hg c hc => ?_, fun N e => ?_⟩
  · obtain ⟨a, ha, hg⟩ := Set.mem_iUnion₂.1 hg
    exact Set.mem_iUnion₂.2 ⟨a, ha, (hf a ha).1 g hg c hc⟩
  · rw [Set.iUnion₂_inter]
    exact V.isClosedSet_biUnion s _ (fun a ha => (hf a ha).2 N e) fun _ _ g hg => hg.2.2

omit [Infinite k] [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X] in
/-- An ind-closed set contains with a loop all loops of the same lattice. -/
theorem IsIndClosed.mem_of_lattice_eq {Z : Set (LoopGroup k H k)} (hZ : V.IsIndClosed Z)
    {g g' : LoopGroup k H k} (hg : g ∈ Z) (h : V.lattice g = V.lattice g') : g' ∈ Z := by
  simpa using hZ.1 g hg _ (V.lattice_eq_iff.1 h)

variable [NeZero n]

include b in
/-- The parameters at which a polynomial family carries a loop into an ind-closed set form a
closed set. -/
theorem IsIndClosed.isClosed_preimage {Z : Set (LoopGroup k H k)} (hZ : V.IsIndClosed Z)
    {τ : Type*} {M : ℕ} {γ : (τ → k) → LoopGroup k H k}
    (hγ : V.IsPolyFamily M fun a => (γ a)⁻¹) (g : LoopGroup k H k) {e : ℤ}
    (he : ∀ a, V.degree (γ a * g) = e) : IsClosed {a | γ a * g ∈ Z} := by
  obtain ⟨N₁, hN₁⟩ := V.exists_inBand g
  have hband : ∀ a, γ a * g ∈ V.band (N₁ + M) e := fun a => ⟨by
    rw [lattice_mul]
    exact hN₁.comap (fun i j => (hγ.1 a i j).1) (fun i j => by simpa using (hγ.1 a i j).2)
      (V.mat_mul_inv _), he a⟩
  obtain ⟨N₀, e₀, hmem, hcl⟩ := hZ.2 (N₁ + M) e
  rcases (Z ∩ V.band (N₁ + M) e).eq_empty_or_nonempty with h0 | ⟨z, hz⟩
  · rw [show {a | γ a * g ∈ Z} = ∅ from Set.eq_empty_iff_forall_notMem.2 fun a ha =>
      Set.eq_empty_iff_forall_notMem.1 h0 _ ⟨ha, hband a⟩]
    exact isClosed_empty
  have he₀ : e₀ = e := (hmem z hz).2.symm.trans hz.2.2
  subst he₀
  set N := N₁ + M + N₀ + 1 with hN
  set d := Module.finrank k ((Fin n × Fin (2 * N) → k) ⧸ bandWindow N (V.lattice z)) with hdd
  have hd : (d : ℤ) = n * N + e₀ := by
    have h := V.finrank_window_lattice b ((hz.2.1).mono (show N₁ + M ≤ N by omega))
    rwa [hz.2.2, ← hdd] at h
  have : NeZero (2 * N) := ⟨by omega⟩
  have : Nonempty (Fin d → Fin n × Fin (2 * N)) := ⟨fun _ => (0, 0)⟩
  have hcont := hγ.continuous_points V g (N := N) (d := d) (by omega)
    (fun a => (hband a).1.mono (by omega))
    fun a => V.finrank_of_mem_band b (by omega) hd (hband a)
  convert (hcl N d (by omega) hd).preimage hcont using 1
  ext a
  refine ⟨fun ha => ⟨_, ⟨_, ⟨ha, hband a⟩, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨_, ⟨z', hz', rfl⟩, h⟩
  exact hZ.mem_of_lattice_eq V hz'.1
    (V.point_inj b (show N₁ + M ≤ N by omega) hd hz'.2 (hband a) h)

omit [Infinite k] [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X] [NeZero n] in
/-- Arcs on the left preserve bands. -/
theorem mul_mem_band {N : ℕ} {e : ℤ} {h g : LoopGroup k H k}
    (hh : h ∈ (ArcGroup.toLoopGroup k H k).range) (hg : g ∈ V.band N e) :
    h * g ∈ V.band N e := by
  obtain ⟨a, ha⟩ := hh
  have hA : ∀ (a : ArcGroup k H k) (i j : Fin n),
      V.mat (ArcGroup.toLoopGroup k H k a) i j ∈ degreeGE (-(0 : ℕ) : ℤ) := fun a i j => by
    simpa using V.mat_toLoopGroup_mem a i j
  refine ⟨?_, by rw [degree_mul, ← ha, degree_toLoopGroup, zero_add, hg.2]⟩
  rw [lattice_mul, ← ha, ← map_inv]
  exact hg.1.comap (hA a⁻¹) (hA a) (by rw [map_inv, mat_mul_inv])

omit [Infinite k] [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X] [NeZero n] in
/-- The windows of the members of a band lie in its family. -/
theorem window_mem_windowFamily [Infinite k] [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X]
    (b : D.P.Base) {N N₀ d : ℕ} {e : ℤ} (hN : N₀ ≤ N) (hd : (d : ℤ) = n * N + e)
    {g : LoopGroup k H k} (hg : g ∈ V.band N₀ e) :
    bandWindow N (V.lattice g) ∈ windowFamily n N N₀ d :=
  (mem_windowFamily_iff hN).2 ⟨_, hg.1, V.lattice_le_comap_shift g, rfl,
    V.finrank_of_mem_band b hN hd hg⟩

include b in
omit [NeZero n] in
/-- A bounded set of one degree whose Plücker points are closed in one large window is
closed. -/
theorem isClosedSet_of_isClosed_points {S : Set (LoopGroup k H k)} {N₀ : ℕ} {e : ℤ}
    (hS : S ⊆ V.band N₀ e) {N d : ℕ} [Nonempty (Fin d → Fin n × Fin (2 * N))] (hN : N₀ ≤ N)
    (hd : (d : ℤ) = n * N + e) (hcl : IsClosed (V.points N d S)) : V.IsClosedSet S := by
  refine ⟨N, e, fun g hg => ⟨(hS hg).1.mono hN, (hS hg).2⟩, fun N' d' hN' hd' _ => ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨g₀, hg₀⟩
  · simp [points]
  obtain ⟨m, rfl⟩ : ∃ m, d' = d + m := Nat.exists_eq_add_of_le (by
    have : (n : ℤ) * N ≤ n * N' := mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega)
  have h1 : ∀ i j, (1 : Matrix (Fin n) (Fin n) (LaurentSeries k)) i j ∈
      degreeGE (-(0 : ℕ) : ℤ) := fun i j => by
    rw [← V.mat_one (R := LaurentSeries k), ← map_one (ArcGroup.toLoopGroup k H k)]
    simpa using V.mat_toLoopGroup_mem 1 i j
  have hid : mulVecLinear (k := k) (1 : Matrix (Fin n) (Fin n) (LaurentSeries k)) =
      LinearMap.id := LinearMap.ext fun v => by
    rw [mulVecLinear_apply, Matrix.one_mulVec, LinearMap.id_apply]
  set L := windowMatrix (k := k) N N' (1 : Matrix (Fin n) (Fin n) (LaurentSeries k))
  have hw : ∀ {Λ : Submodule k (Fin n → LaurentSeries k)}, InBand N₀ Λ →
      (bandWindow N' Λ).comap L.mulVecLin = bandWindow N Λ := fun {Λ} hΛ => by
    rw [← window_comap (M := 0) (by omega) h1 (hΛ.mono (show N₀ ≤ N' by omega)), hid,
      Submodule.comap_id]
  have hcodim : ∀ Λ : Submodule k (Fin n → LaurentSeries k), InBand N₀ Λ →
      Module.finrank k ((Fin n × Fin (2 * N') → k) ⧸ bandWindow N' Λ) = d + m →
      Module.finrank k ((Fin n × Fin (2 * N) → k) ⧸ bandWindow N Λ) = d := by
    intro Λ hΛ hΛd
    have hr : ∀ {Λ' : Submodule k (Fin n → LaurentSeries k)}, InBand N₀ Λ' →
        LinearMap.range L.mulVecLin ⊔ bandWindow N' Λ' =
          LinearMap.range L.mulVecLin ⊔ bandWindow N' (bound (N₀ : ℤ)) :=
      fun h => range_sup_window (M := 0) (by omega) (by omega) h1 h1 (one_mul 1) h
    have c₀ := finrank_comap_add L.mulVecLin (bandWindow N' (V.lattice g₀))
    have c₁ := finrank_comap_add L.mulVecLin (bandWindow N' Λ)
    rw [hr (hS hg₀).1, hw (hS hg₀).1, V.finrank_of_mem_band b hN hd (hS hg₀),
      V.finrank_of_mem_band b (show N₀ ≤ N' by omega) hd' (hS hg₀)] at c₀
    rw [hr hΛ, hw hΛ, hΛd] at c₁
    omega
  convert Grassmannian.isClosed_comap_mem (d := d) (m := m)
    (isClosed_windowFamily n N' N₀ (d + m)) L (fun W hWd hW => by
      obtain ⟨Λ, hΛ, -, rfl, -⟩ := (mem_windowFamily_iff (show N₀ ≤ N' by omega)).1 hW
      rw [hw hΛ]
      exact hcodim Λ hΛ hWd) (fun W hW => hW.1) hcl using 1
  rw [points]
  congr 1
  ext W
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨V.window_mem_windowFamily b (show N₀ ≤ N' by omega) hd' (hS hg), ?_⟩
    rw [hw (hS hg).1]
    exact ⟨_, ⟨g, hg, rfl⟩, rfl⟩
  · rintro ⟨hW, hmem⟩
    obtain ⟨Λ, hΛ, -, rfl, hΛd⟩ := (mem_windowFamily_iff (show N₀ ≤ N' by omega)).1 hW
    rw [hw hΛ, V.mem_points_iff (hΛ.mono hN) (hcodim Λ hΛ hΛd) fun g hg =>
      ⟨(hS hg).1.mono hN, V.finrank_of_mem_band b hN hd (hS hg)⟩] at hmem
    obtain ⟨g, hg, rfl⟩ := hmem
    exact ⟨g, hg, rfl⟩

include b in
omit [NeZero n] in
/-- In a closed set of points, those carried into a closed set by an arc form a closed set. -/
theorem isClosed_points_left {S : Set (LoopGroup k H k)} {N₀ : ℕ} {e : ℤ} (hS : S ⊆ V.band N₀ e)
    {N d : ℕ} [Nonempty (Fin d → Fin n × Fin (2 * N))] (hN : N₀ ≤ N) (hd : (d : ℤ) = n * N + e)
    (hcl : IsClosed (V.points N d S)) {h : LoopGroup k H k}
    (hh : h ∈ (ArcGroup.toLoopGroup k H k).range)
    {Z : Set (Projectivization k ((Fin d → Fin n × Fin (2 * N)) → k))} (hZ : IsClosed Z) :
    IsClosed (V.points N d {g | g ∈ S ∧ V.point N d (h * g) ∈ Z}) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨g₀, hg₀⟩
  · simp [points]
  obtain ⟨a, ha⟩ := hh
  have hA : ∀ (a : ArcGroup k H k) (i j : Fin n),
      V.mat (ArcGroup.toLoopGroup k H k a) i j ∈ degreeGE (-(0 : ℕ) : ℤ) := fun a i j => by
    simpa using V.mat_toLoopGroup_mem a i j
  set L := windowMatrix (k := k) N N (V.mat h⁻¹)
  have hw : ∀ {g : LoopGroup k H k}, g ∈ V.band N₀ e →
      (bandWindow N (V.lattice g)).comap L.mulVecLin = bandWindow N (V.lattice (h * g)) :=
          fun hg => by
    rw [lattice_mul, ← window_comap (M := 0) (by omega)
      (fun i j => by rw [← ha, ← map_inv]; exact hA _ i j) (hg.1.mono hN)]
  have h𝒲 : IsClosed (pluckerPoint (d + 0) '' ((fun g => bandWindow N (V.lattice g)) '' S)) := hcl
  change IsClosed (pluckerPoint (d + 0) '' ((fun g => bandWindow N (V.lattice g)) '' _))
  convert Grassmannian.isClosed_comap_mem (d := d) (m := 0) h𝒲 L
    (fun W _ hW => by
      obtain ⟨g, hg, rfl⟩ := hW
      rw [hw (hS hg)]
      exact V.finrank_of_mem_band b hN hd (V.mul_mem_band ⟨a, ha⟩ (hS hg)))
    (fun W hW => by
      obtain ⟨g, hg, rfl⟩ := hW
      exact V.finrank_of_mem_band b hN hd (hS hg)) hZ using 2
  ext W
  constructor
  · rintro ⟨g, ⟨hg, hgZ⟩, rfl⟩
    exact ⟨⟨g, hg, rfl⟩, by rw [hw (hS hg)]; exact hgZ⟩
  · rintro ⟨⟨g, hg, rfl⟩, hgZ⟩
    rw [hw (hS hg)] at hgZ
    exact ⟨g, ⟨hg, hgZ⟩, rfl⟩

end HopfAlgebra.WeightRep
