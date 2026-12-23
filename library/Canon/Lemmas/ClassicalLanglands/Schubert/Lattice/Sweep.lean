/-
Closed sets of lattices and their sweeps by curves of loops.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Monomial
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Transport
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Datum

/-!
# Closed sets of lattices

A bounded set of loops of one degree is closed when the Plücker points of the windows of its
lattices form a closed set in all large windows.  The sweep of a closed set by two polynomial
curves of loops that agree at inverse parameters is closed.

## Main definitions

* `HopfAlgebra.WeightRep.points`: the Plücker points of the lattices of a set of loops.
* `HopfAlgebra.WeightRep.IsClosedSet`: closed sets of loops.
* `HopfAlgebra.WeightRep.IsPolyCurve`: polynomial curves of loops.

## Main results

* `HopfAlgebra.WeightRep.finrank_window_lattice`: the codimension of the window of a lattice.
* `HopfAlgebra.WeightRep.IsClosedSet.sweep`: sweeps of closed sets are closed.
-/

noncomputable section

open Multiplicative (ofAdd)
open AlgebraicGeometry (LoopGroup ArcGroup)
open LaurentSeries Grassmannian
open scoped Matrix

universe u

namespace HopfAlgebra.WeightRep

attribute [local instance] AffineVariety.zariskiTopology AffineVariety.projectiveTopology

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ} (V : WeightRep D.torus n)
  [Infinite k] [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X]

include V in
omit [Infinite k] [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X] in
/-- Left translation by an arc keeps the codimension of a window. -/
theorem finrank_window_comap_of_arc {N : ℕ} {Λ : Submodule k (Fin n → LaurentSeries k)}
    (hΛ : InBand N Λ) (a : ArcGroup k H k) :
    Module.finrank k ((Fin n × Fin (2 * N) → k) ⧸ bandWindow N
        (Λ.comap (mulVecLinear (V.mat (ArcGroup.toLoopGroup k H k a))))) =
      Module.finrank k ((Fin n × Fin (2 * N) → k) ⧸ bandWindow N Λ) := by
  set A := V.mat (ArcGroup.toLoopGroup k H k a)
  have hA : ∀ i j, A i j ∈ degreeGE (-(0 : ℕ) : ℤ) := fun i j => by
    simpa using V.mat_toLoopGroup_mem a i j
  rw [window_comap (show N + 0 ≤ N by omega) hA hΛ,
      ← finrank_comap_add (windowMatrix N N A).mulVecLin (bandWindow N Λ)]
  have hsurj : LinearMap.range (windowMatrix N N A).mulVecLin = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    set B := V.mat (ArcGroup.toLoopGroup k H k a)⁻¹
    have hB : ∀ i j, B i j ∈ degreeGE (0 : ℤ) := fun i j => by
      simp only [B, ← map_inv]; exact V.mat_toLoopGroup_mem _ i j
    set w := mulVecLinear B (windowVec N y) with hw
    have hwb : w ∈ bound (-N : ℤ) := mulVec_mem_bound hB (by omega) (windowVec_mem_bound y)
    have hu : windowVec N y = mulVecLinear A (windowVec N (truncate N w)) +
        mulVecLinear A (w - windowVec N (truncate N w)) := by
      rw [← map_add, add_sub_cancel, hw, mulVecLinear_apply, mulVecLinear_apply,
        Matrix.mulVec_mulVec, V.mat_mul_inv, Matrix.one_mulVec]
    have hy := congrArg (truncate N) hu
    rw [truncate_windowVec, map_add, ← windowMatrix_mulVec] at hy
    refine ⟨truncate N w, ?_⟩
    rw [hy, Matrix.mulVecLin_apply, left_eq_add]
    funext p
    exact mulVec_mem_bound hA (q := (N : ℤ)) (by omega) (sub_windowVec_truncate_mem hwb) p.1 _
      (by omega)
  have : Subsingleton ((Fin n × Fin (2 * N) → k) ⧸ (⊤ : Submodule k _)) :=
    Submodule.Quotient.subsingleton_iff.2 rfl
  rw [hsurj, top_sup_eq, Module.finrank_zero_of_subsingleton (R := k)
    (M := (Fin n × Fin (2 * N) → k) ⧸ (⊤ : Submodule k _)), add_zero]

variable (b : D.P.Base)

include b in
/-- The codimension of the window of a lattice is given by the degree. -/
theorem finrank_window_lattice {N : ℕ} {g : LoopGroup k H k} (hg : InBand N (V.lattice g)) :
    (Module.finrank k ((Fin n × Fin (2 * N) → k) ⧸ bandWindow N (V.lattice g)) : ℤ) =
      n * N + V.degree g := by
  obtain ⟨y, -, h, h', rfl⟩ := D.exists_cartan b g
  have h1 : V.lattice (ArcGroup.toLoopGroup k H k h * D.tpow (ofAdd y) *
      ArcGroup.toLoopGroup k H k h') =
      (V.lattice (D.tpow (ofAdd y))).comap
          (mulVecLinear (V.mat (ArcGroup.toLoopGroup k H k h⁻¹))) := by
    rw [map_inv, ← lattice_mul, V.lattice_eq_iff]
    exact ⟨h'⁻¹, by rw [map_inv]; group⟩
  have hy : InBand N (V.lattice (D.tpow (ofAdd y))) := by
    have hA : ∀ (a : ArcGroup k H k) (i j : Fin n),
        V.mat (ArcGroup.toLoopGroup k H k a) i j ∈ degreeGE (-(0 : ℕ) : ℤ) := fun a i j => by
      simpa using V.mat_toLoopGroup_mem a i j
    have h2 := (h1 ▸ hg).comap (hA h) (hA h⁻¹) (by rw [map_inv, mat_inv_mul])
    rwa [add_zero, ← Submodule.comap_comp, show (mulVecLinear (V.mat (ArcGroup.toLoopGroup k H k
      h⁻¹))).comp (mulVecLinear (V.mat (ArcGroup.toLoopGroup k H k h))) = LinearMap.id from
      LinearMap.ext fun v => by
        rw [LinearMap.comp_apply, mulVecLinear_apply, mulVecLinear_apply, Matrix.mulVec_mulVec,
          map_inv, mat_inv_mul, Matrix.one_mulVec, LinearMap.id_apply],
      Submodule.comap_id] at h2
  rw [h1, finrank_window_comap_of_arc V hy, degree_mul, degree_mul, degree_toLoopGroup,
    degree_toLoopGroup, zero_add, add_zero]
  rw [lattice_tpow] at hy ⊢
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (Fin 0 × Fin (2 * N)) := inferInstance
    rw [Module.finrank_zero_of_subsingleton]
    simp [degree_tpow]
  have hb : ∀ i, -(N : ℤ) ≤ V.exps y i ∧ V.exps y i ≤ N := by
    intro i
    have hsingle : ∀ c : ℤ, Pi.single i (HahnSeries.single c (1 : k)) ∈
        (monomial (V.exps y) : Submodule k (Fin n → LaurentSeries k)) ↔ V.exps y i ≤ c := by
      intro c
      refine ⟨fun h => ?_, fun h l => ?_⟩
      · by_contra hlt
        simpa using h i c (not_le.1 hlt)
      · rcases eq_or_ne l i with rfl | hl
        · simpa using degreeGE_anti h (single_mem_degreeGE c (1 : k))
        · simp [hl, zero_mem]
    refine ⟨?_, (hsingle N).1 (hy.1 fun l => ?_)⟩
    · have := hy.2 ((hsingle (V.exps y i)).2 le_rfl) i
      by_contra hlt
      simpa using this _ (not_le.1 hlt)
    · rcases eq_or_ne l i with rfl | hl
      · simpa using single_mem_degreeGE (N : ℤ) (1 : k)
      · simp [hl, zero_mem]
  rw [finrank_window_monomial hb, card_outside hb, degree_tpow]

/-- The Plücker points of the windows of the lattices of a set of loops. -/
def points (N d : ℕ) [Nonempty (Fin d → Fin n × Fin (2 * N))] (S : Set (LoopGroup k H k)) :
    Set (Projectivization k ((Fin d → Fin n × Fin (2 * N)) → k)) :=
  pluckerPoint d '' ((fun g => bandWindow N (V.lattice g)) '' S)

/-- A bounded set of loops of one degree whose Plücker points are closed in all large windows. -/
def IsClosedSet (S : Set (LoopGroup k H k)) : Prop :=
  ∃ (N₀ : ℕ) (e : ℤ), (∀ g ∈ S, InBand N₀ (V.lattice g) ∧ V.degree g = e) ∧
    ∀ N d : ℕ, N₀ ≤ N → (d : ℤ) = n * N + e →
      ∀ [Nonempty (Fin d → Fin n × Fin (2 * N))], IsClosed (V.points N d S)

/-- A curve of loops whose matrices have bounded poles, for the inverses too, and polynomial
coefficients. -/
def IsPolyCurve (M : ℕ) (γ : k → LoopGroup k H k) : Prop :=
  (∀ s i j, V.mat (γ s) i j ∈ degreeGE (-M : ℤ) ∧ V.mat (γ s)⁻¹ i j ∈ degreeGE (-M : ℤ)) ∧
    ∀ i j m, ∃ p : Polynomial k, ∀ s, (V.mat (γ s) i j).coeff m = p.eval s

omit [Infinite k] [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X] in
/-- A lattice has the Plücker point of a member of a set only if it is the lattice of one. -/
theorem mem_points_iff {N d : ℕ} [Nonempty (Fin d → Fin n × Fin (2 * N))]
    {S : Set (LoopGroup k H k)} {Λ : Submodule k (Fin n → LaurentSeries k)} (hΛ : InBand N Λ)
    (hd : Module.finrank k ((Fin n × Fin (2 * N) → k) ⧸ bandWindow N Λ) = d)
    (hS : ∀ g ∈ S, InBand N (V.lattice g) ∧
      Module.finrank k ((Fin n × Fin (2 * N) → k) ⧸ bandWindow N (V.lattice g)) = d) :
    pluckerPoint d (bandWindow N Λ) ∈ V.points N d S ↔ ∃ g ∈ S, V.lattice g = Λ := by
  refine ⟨?_, fun ⟨g, hg, h⟩ => ⟨_, ⟨g, hg, rfl⟩, by simp only [h]⟩⟩
  rintro ⟨_, ⟨g, hg, rfl⟩, h⟩
  exact ⟨g, hg, window_injective (hS g hg).1 hΛ (pluckerPoint_inj (hS g hg).2 hd h)⟩

variable [IsAlgClosed k] [NeZero n]

include b in
/-- The sweep of a closed set along two curves that agree at inverse parameters is closed. -/
theorem IsClosedSet.sweep {Z : Set (LoopGroup k H k)} (hZ : V.IsClosedSet Z)
    {γA γB : k → LoopGroup k H k} {M : ℕ} (hA : V.IsPolyCurve M γA) (hB : V.IsPolyCurve M γB)
    {δ : ℤ} (hδA : ∀ s, V.degree (γA s) = δ) (hδB : ∀ s, V.degree (γB s) = δ)
    (hAB : ∀ s ≠ 0, ∀ g, (∃ z ∈ Z, V.lattice g = V.lattice (γA s * z)) ↔
      ∃ z ∈ Z, V.lattice g = V.lattice (γB s⁻¹ * z)) :
    V.IsClosedSet ((⋃ s, (fun z => γA s * z) '' Z) ∪ (fun z => γB 0 * z) '' Z) := by
  classical
  obtain ⟨N₀, e, hmem, hcl⟩ := hZ
  set S := (⋃ s, (fun z => γA s * z) '' Z) ∪ (fun z => γB 0 * z) '' Z with hSdef
  have hband : ∀ γ : k → LoopGroup k H k, V.IsPolyCurve M γ → ∀ s, ∀ z ∈ Z,
      InBand (N₀ + M) (V.lattice (γ s * z)) := fun γ hγ s z hz => by
    rw [lattice_mul]
    exact (hmem z hz).1.comap (fun i j => (hγ.1 s i j).2) (fun i j => (hγ.1 s i j).1)
      (V.mat_mul_inv _)
  have hSmem : ∀ g ∈ S, InBand (N₀ + M) (V.lattice g) ∧ V.degree g = δ + e := by
    intro g hg
    rcases hg with hg | ⟨z, hz, rfl⟩
    · obtain ⟨s, z, hz, rfl⟩ := Set.mem_iUnion.1 hg
      exact ⟨hband γA hA s z hz, by rw [degree_mul, hδA, (hmem z hz).2]⟩
    · exact ⟨hband γB hB 0 z hz, by rw [degree_mul, hδB, (hmem z hz).2]⟩
  refine ⟨N₀ + 3 * M + 1, δ + e, fun g hg => ⟨(hSmem g hg).1.mono (by omega), (hSmem g hg).2⟩,
    fun N' d' hN' hd' _ => ?_⟩
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · have : S = ∅ := by simp [hSdef]
    simp [points, this]
  set N := N₀ + 2 * M + 1 with hN
  have : NeZero (2 * N) := ⟨by omega⟩
  have hfr : ∀ {R : ℕ} {g : LoopGroup k H k}, InBand R (V.lattice g) →
      (Module.finrank k ((Fin n × Fin (2 * R) → k) ⧸ bandWindow R (V.lattice g)) : ℤ) =
        n * R + V.degree g := fun h => V.finrank_window_lattice b h
  set d := Module.finrank k ((Fin n × Fin (2 * N) → k) ⧸ bandWindow N (V.lattice z₀)) with hd
  have hde : (d : ℤ) = n * N + e := by
    rw [hd, hfr ((hmem z₀ hz₀).1.mono (by omega)), (hmem z₀ hz₀).2]
  have hdd : ∀ {g : LoopGroup k H k}, InBand N (V.lattice g) → V.degree g = e →
      Module.finrank k ((Fin n × Fin (2 * N) → k) ⧸ bandWindow N (V.lattice g)) = d :=
          fun h he => by
    have h1 := hfr h
    rw [he, ← hde] at h1
    exact_mod_cast h1
  -- pullbacks of members along the curves
  have hcodim : ∀ γ : k → LoopGroup k H k, V.IsPolyCurve M γ → (∀ s, V.degree (γ s) = δ) → ∀ s Λ,
      InBand (N₀ + M) Λ → Module.finrank k ((Fin n × Fin (2 * N') → k) ⧸ bandWindow N' Λ) = d' →
      Module.finrank k ((Fin n × Fin (2 * N) → k) ⧸
        (bandWindow N' Λ).comap (windowMatrix N N' (V.mat (γ s))).mulVecLin) = d := by
    intro γ hγ hδ s Λ hΛ hΛd
    set A := V.mat (γ s) with hAdef
    set L := (windowMatrix N N' A).mulVecLin
    have hr : ∀ {Λ' : Submodule k (Fin n → LaurentSeries k)}, InBand (N₀ + M) Λ' →
        LinearMap.range L ⊔ bandWindow N' Λ' = LinearMap.range L ⊔
            bandWindow N' (bound ((N₀ + M : ℕ) : ℤ)) :=
      fun h => range_sup_window (M := M) (by omega) (by omega) (fun i j => (hγ.1 s i j).1)
        (fun i j => (hγ.1 s i j).2) (V.mat_mul_inv _) h
    have h0 := hband γ hγ s z₀ hz₀
    have e0 : Module.finrank k ((Fin n × Fin (2 * N') → k) ⧸ bandWindow N' (V.lattice (γ s * z₀))) =
        d' := by
      have h1 := hfr (h0.mono (show N₀ + M ≤ N' by omega))
      rw [degree_mul, hδ, (hmem z₀ hz₀).2, ← hd'] at h1
      exact_mod_cast h1
    have hz : (bandWindow N' (V.lattice (γ s * z₀))).comap L = bandWindow N (V.lattice z₀) := by
      rw [← window_comap (M := M) (by omega) (fun i j => (hγ.1 s i j).1) (h0.mono (by omega))]
      congr 1
      rw [show V.mat (γ s) = V.mat ((γ s)⁻¹)⁻¹ by rw [inv_inv], ← lattice_mul,
        inv_mul_cancel_left]
    have c0 := finrank_comap_add L (bandWindow N' (V.lattice (γ s * z₀)))
    have c1 := finrank_comap_add L (bandWindow N' Λ)
    rw [hr h0, e0, hz, ← hd] at c0
    rw [hr hΛ, hΛd] at c1
    omega
  -- the family of stable subspaces in the band, and the two charts
  have : Nonempty (Fin d → Fin n × Fin (2 * N)) := ⟨fun _ => (0, 0)⟩
  have hdle : d ≤ d' := by
    have h0 := hband γA hA 0 z₀ hz₀
    have h1 := hfr (h0.mono (show N₀ + M ≤ N' by omega))
    rw [degree_mul, hδA, (hmem z₀ hz₀).2, ← hd', Nat.cast_inj] at h1
    have h2 := hcodim γA hA hδA 0 _ h0 h1
    have h3 := finrank_comap_add (windowMatrix N N' (V.mat (γA 0))).mulVecLin
      (bandWindow N' (V.lattice (γA 0 * z₀)))
    omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hdle
  set 𝒲 : Set (Submodule k (Fin n × Fin (2 * N') → k)) := windowFamily n N' (N₀ + M) (d + m)
  -- charts: the matrices of `γ` in place of their inverses pull members back
  have hpull : ∀ γ : k → LoopGroup k H k, V.IsPolyCurve M γ → (∀ s, V.degree (γ s) = δ) →
      ∀ s Λ, InBand (N₀ + M) Λ → Λ ≤ Λ.comap shift →
      Module.finrank k ((Fin n × Fin (2 * N') → k) ⧸ bandWindow N' Λ) = d + m →
      (pluckerPoint d ((bandWindow N' Λ).comap (windowMatrix N N' (V.mat (γ s))).mulVecLin) ∈
        V.points N d Z ↔ ∃ z ∈ Z, V.lattice (γ s * z) = Λ) := by
    intro γ hγ hδ s Λ hΛ hst hΛd
    have hb' := (hΛ.mono (show N₀ + M ≤ N₀ + M + 0 by omega)).comap
      (fun i j => (hγ.1 s i j).1) (fun i j => (hγ.1 s i j).2) (V.mat_inv_mul _)
    have hw := window_comap (N := N) (M := M) (show N + M ≤ N' by omega)
      (fun i j => (hγ.1 s i j).1) (hΛ.mono (show N₀ + M ≤ N' by omega))
    have hd1 := hcodim γ hγ hδ s Λ hΛ hΛd
    rw [← hw] at hd1
    rw [← hw, V.mem_points_iff (hb'.mono (by omega)) hd1 fun g hg =>
      ⟨(hmem g hg).1.mono (by omega), hdd ((hmem g hg).1.mono (by omega)) (hmem g hg).2⟩]
    refine exists_congr fun z => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · rw [lattice_mul, h, ← Submodule.comap_comp]
      convert Submodule.comap_id Λ
      refine LinearMap.ext fun v => ?_
      rw [LinearMap.comp_apply, mulVecLinear_apply, mulVecLinear_apply, Matrix.mulVec_mulVec,
        mat_mul_inv, Matrix.one_mulVec, LinearMap.id_apply]
    · rw [← h, lattice_mul, ← Submodule.comap_comp]
      convert (Submodule.comap_id (V.lattice z)).symm
      refine LinearMap.ext fun v => ?_
      rw [LinearMap.comp_apply, mulVecLinear_apply, mulVecLinear_apply, Matrix.mulVec_mulVec,
        mat_inv_mul, Matrix.one_mulVec, LinearMap.id_apply]
  choose PA hPA using hA.2
  choose PB hPB using hB.2
  let LA : Matrix (Fin n × Fin (2 * N')) (Fin n × Fin (2 * N)) (Polynomial k) :=
    Matrix.of fun p q => PA p.1 q.1 (((p.2 : ℤ) - N') - ((q.2 : ℤ) - N))
  let LB : Matrix (Fin n × Fin (2 * N')) (Fin n × Fin (2 * N)) (Polynomial k) :=
    Matrix.of fun p q => PB p.1 q.1 (((p.2 : ℤ) - N') - ((q.2 : ℤ) - N))
  have hLA : ∀ s, LA.map (Polynomial.eval s) = windowMatrix N N' (V.mat (γA s)) := fun s =>
    Matrix.ext fun p q => (hPA _ _ _ s).symm
  have hLB : ∀ s, LB.map (Polynomial.eval s) = windowMatrix N N' (V.mat (γB s)) := fun s =>
    Matrix.ext fun p q => (hPB _ _ _ s).symm
  have hZ : IsClosed (V.points N d Z) := hcl N d (by omega) hde
  have h𝒲 : ∀ W ∈ 𝒲, ∃ Λ : Submodule k (Fin n → LaurentSeries k), InBand (N₀ + M) Λ ∧
      Λ ≤ Λ.comap shift ∧ bandWindow N' Λ = W ∧
        Module.finrank k ((Fin n × Fin (2 * N') → k) ⧸ W) = d + m :=
    fun W hW => (mem_windowFamily_iff (show N₀ + M ≤ N' by omega)).1 hW
  have hmain := Grassmannian.isClosed_sweep (d := d) (m := m) (𝒲 := 𝒲)
    (isClosed_windowFamily n N' (N₀ + M) (d + m))
    (fun W hW => hW.1) LA LB
    (fun s W hW => by
      obtain ⟨Λ, hΛ, -, rfl, hΛd⟩ := h𝒲 W hW
      rw [hLA]; exact hcodim γA hA hδA s Λ hΛ hΛd)
    (fun s W hW => by
      obtain ⟨Λ, hΛ, -, rfl, hΛd⟩ := h𝒲 W hW
      rw [hLB]; exact hcodim γB hB hδB s Λ hΛ hΛd)
    hZ (fun s hs W hW => by
      obtain ⟨Λ, hΛ, hst, rfl, hΛd⟩ := h𝒲 W hW
      rw [hLA, hLB, hpull γA hA hδA s Λ hΛ hst hΛd, hpull γB hB hδB s⁻¹ Λ hΛ hst hΛd]
      refine ⟨fun ⟨z, hz, he⟩ => ?_, fun ⟨z, hz, he⟩ => ?_⟩
      · obtain ⟨z', hz', he'⟩ := (hAB s hs (γA s * z)).1 ⟨z, hz, rfl⟩
        exact ⟨z', hz', he' ▸ he⟩
      · obtain ⟨z', hz', he'⟩ := (hAB s hs (γB s⁻¹ * z)).2 ⟨z, hz, rfl⟩
        exact ⟨z', hz', he' ▸ he⟩)
  convert hmain using 1
  rw [points]
  congr 1
  ext W
  constructor
  · rintro ⟨g, hg, rfl⟩
    have hgd : Module.finrank k ((Fin n × Fin (2 * N') → k) ⧸ bandWindow N' (V.lattice g)) =
        d + m := by
      have h1 := hfr ((hSmem g hg).1.mono (show N₀ + M ≤ N' by omega))
      rw [(hSmem g hg).2, ← hd'] at h1
      exact_mod_cast h1
    refine ⟨(mem_windowFamily_iff (show N₀ + M ≤ N' by omega)).2 ⟨_, (hSmem g hg).1,
      V.lattice_le_comap_shift g, rfl, hgd⟩, ?_⟩
    rcases hg with hg | ⟨z, hz, rfl⟩
    · obtain ⟨s, z, hz, rfl⟩ := Set.mem_iUnion.1 hg
      refine Or.inl ⟨s, ?_⟩
      rw [hLA, hpull γA hA hδA s _ (hband γA hA s z hz) (V.lattice_le_comap_shift _) hgd]
      exact ⟨z, hz, rfl⟩
    · refine Or.inr ?_
      rw [hLB, hpull γB hB hδB 0 _ (hband γB hB 0 z hz) (V.lattice_le_comap_shift _) hgd]
      exact ⟨z, hz, rfl⟩
  · rintro ⟨hW, h⟩
    obtain ⟨Λ, hΛ, hst, rfl, hΛd⟩ := h𝒲 W hW
    rcases h with ⟨s, hs⟩ | hs
    · rw [hLA, hpull γA hA hδA s Λ hΛ hst hΛd] at hs
      obtain ⟨z, hz, rfl⟩ := hs
      exact ⟨γA s * z, Or.inl (Set.mem_iUnion.2 ⟨s, z, hz, rfl⟩), rfl⟩
    · rw [hLB, hpull γB hB hδB 0 Λ hΛ hst hΛd] at hs
      obtain ⟨z, hz, rfl⟩ := hs
      exact ⟨γB 0 * z, Or.inr ⟨z, hz, rfl⟩, rfl⟩

end HopfAlgebra.WeightRep
