import Canon.Bridge.Proofs.WRT.OhtsukiSeries.LieWeight.Hump
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.RelativeIotaDegree
import Canon.LMO.Invariant
import Canon.Lemmas.Jacobi.OneLoop.GroupLike
import Canon.Lemmas.SkeinStructure.LoopExpansion.Axis.ZeroFramedEdges
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.AlternatingValue
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.ClosedExcess
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowValue
import Canon.Lemmas.SkeinStructure.LoopExpansion.ZeroFramed

/-!
# Alternating sums of modified integrals of links with windows

Links that differ only in windows away from a component `x` have modified integrals that on edges
are products with one factor for each window.  If none of them has in degree one a chord at `x`,
the alternating sums over the states of a set of windows are taken by the map `ι_n` that keeps
`x` to diagrams on a circle with vertices in excess of legs by at least the number of windows.

## Main results

* `SkeinStructure.NullType.sum_relativeIota_edgesValue_mem_eulerFiltration`: on edges.
* `SkeinStructure.NullType.exists_beads_circleClass_modifiedIntegral`: the modified integral with
  any framings on edges, by group-like beads.
* `SkeinStructure.NullType.sum_relativeIota_modifiedIntegral_mem_eulerFiltration`: the alternating
  sums of modified integrals.
-/

noncomputable section

open scoped Manifold
open Jacobi Jacobi.TangleSpace StrandChord Kontsevich
open GradedCompletion (component)
open SkeinStructure.LoopExpansion (edgesValue circleClass beads framingSeries eulerFiltration)
open ChordDiagram (Space)

namespace SkeinStructure.NullType

/-- **Alternating sums on edges with windows.**  Group-like series with windows away from the
circle `x`, whose value in one state has no chord at `x` in degree one: the alternating sum of
the values over the states of the windows in `U` goes under the map that keeps `x` to diagrams
whose vertices exceed their legs by at least the number of these windows. -/
theorem sum_relativeIota_edgesValue_mem_eulerFiltration {k : Type} [Field k] [CharZero k]
    {ι : Type} [Fintype ι] [DecidableEq ι] {n m : ℕ} (u : ι → Bool) {comp : ι → Fin (n + 1)}
    {o : Fin (n + 1) → List ι} (ho : ∀ e i, e ∈ o i ↔ comp e = i) (hnd : ∀ i, (o i).Nodup)
    (E : Fin m → Set ι) (hE : ∀ i j, ∀ e ∈ E i, ∀ f ∈ E j, comp e = comp f → i = j ∧ e = f)
    {x : Fin (n + 1)} (hx : ∀ i, ∀ e ∈ E i, comp e ≠ x)
    {A B : CompletedChordAlgebra k ι}
    (hA0 : component (ChordAlgebra.degreePart k ι) 0 A = 1)
    (hB0 : component (ChordAlgebra.degreePart k ι) 0 B = 1)
    (hA : CompletedChordAlgebra.IsComulSquare k A) (hB : CompletedChordAlgebra.IsComulSquare k B)
    {w : Fin m → Bool → CompletedChordAlgebra k ι}
    (hw0 : ∀ i b, component (ChordAlgebra.degreePart k ι) 0 (w i b) = 1)
    (hw : ∀ i b, CompletedChordAlgebra.IsComulSquare k (w i b))
    (hw1 : ∀ i, component (ChordAlgebra.degreePart k ι) 1 (w i true) =
      component (ChordAlgebra.degreePart k ι) 1 (w i false))
    (hwE : ∀ i b, CompletedChordAlgebra.SupportedOn k (E i) (w i b)) (b₀ : Fin m → Bool)
    (hv : ∀ t, chordCount k _ x t
      (edgesValue u comp o 1 (A * (List.ofFn fun i => w i (b₀ i)).prod * B)) = 0)
    (δ : k) (N : ℕ) (U : Finset (Fin m)) (d : ℕ) :
    ∑ J ∈ U.powerset, (-1 : k) ^ J.card •
        relativeIota k (fun _ : Fin (n + 1) => SiteKind.circle) x δ N (fun _ => Or.inr rfl)
          (edgesValue u comp o d (A * (List.ofFn fun i => w i (decide (i ∈ J))).prod * B)) ∈
      eulerFiltration k (fun _ : Unit => SiteKind.circle) U.card := by
  obtain ⟨G, W, hG0, hG, hW0, hW, hW1, hWA, hval⟩ :=
    exists_edgesValue_windows u ho hnd E hE A B hA0 hB0 hA hB w hw0 hw hw1 hwE
  have hs : ∀ i, x ∉ comp '' E i := fun i ⟨e, he, h⟩ => hx i e he h
  have hGs : ∀ e, component _ e (strandSeries k (Fin (n + 1)) G) ∈ eulerSpan k _ {x} 0 := by
    refine component_strandSeries_mem_eulerSpan_of_value hG0 hG
      (l := List.ofFn fun i => W i (b₀ i)) (fun v hv => ?_) (fun v hv => ?_)
      (isJoining_singletons _) fun t => ?_
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
      exact hW0 i _
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
      refine (hWA i _).mono fun t ht (h : t = x) => hs i ?_
      exact h ▸ ht
    · rw [← hval b₀ 1]
      exact hv t
  have hmem := relativeIota_mem_eulerFiltration x δ N (fun _ => Or.inr rfl)
    (join_singleton_mem_eulerSpan (isJoining_singletons (n + 1))
      (alternating_strandClass_mem_eulerSpan hGs hW0 hW hW1 hs hWA U d))
  simp only [map_sum, map_smul] at hmem
  simp only [hval]
  exact hmem

/-- Over the complex numbers `exp (z Θ)` is the framing series. -/
theorem framingSeries_eq_expTheta (z : ℂ) :
    framingSeries ℂ z = framedIntegral.expTheta z := by
  funext d
  refine Subtype.ext ?_
  rw [LoopExpansion.framingSeries_apply, smul_pow, smul_smul]
  change _ = (z ^ d / (d.factorial : ℂ)) • Space.of ℂ ChordDiagram.theta ^ d
  congr 1
  simp [div_eq_inv_mul]

/-- The element `ν` is group-like and begins with one. -/
theorem isComulSquare_nu : Space.Completed.IsComulSquare LMO.modifiedIntegral.nu ∧
    (LMO.modifiedIntegral.nu 0 : Space ℂ 1) = 1 := by
  rw [LMO.nu_eq_finalFramedIntegral_hump]
  exact ⟨isComulSquare_finalFramedIntegral Invariance.isMorse_hump 0,
    finalFramedIntegral_apply_zero hump 0⟩

/-- A product of group-like beads is group-like. -/
theorem isComulSquare_beads {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (s : Fin k → ι) {b : Fin k → CompletedChordAlgebra R (Fin 1)}
    (hb : ∀ c, CompletedChordAlgebra.IsComulSquare R (b c)) :
    CompletedChordAlgebra.IsComulSquare R (beads s b) :=
  CompletedChordAlgebra.IsComulSquare.list_prod fun Y hY => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hY
    exact (hb c).pull _

variable {n : ℕ}

/-- **The modified integral on edges.**  For self-writhes `sw` and numbers of maxima `nm` there
are group-like beads such that the modified integral of a Morse link with framings `w` is the
value on edges of the combinatorial integral of any diagram of it times the beads, when the
latter is the series of closures of formal sums on these edges. -/
theorem exists_beads_circleClass_modifiedIntegral {ι : Type} [Fintype ι] [DecidableEq ι]
    {u : ι → Bool} {comp : ι → Fin n} {o : Fin n → List ι}
    (ho : ∀ e i, e ∈ o i ↔ comp e = i) (hnd : ∀ i, (o i).Nodup) {s : Fin n → ι}
    (hs : ∀ c, comp (s c) = c) (hu : ∀ c, u (s c) = false)
    {Φ : CompletedChordAlgebra ℂ (Fin 3)} (hΦ : IsAssociator ℂ Φ)
    (h1 : component (ChordAlgebra.degreePart ℂ (Fin 3)) 1 Φ = 0)
    (hc : CompletedChordAlgebra.IsComulSquare ℂ Φ) (sw w : Fin n → ℤ) (nm : Fin n → ℕ) :
    ∃ Y : CompletedChordAlgebra ℂ ι,
      component (ChordAlgebra.degreePart ℂ ι) 0 Y = 1 ∧
      CompletedChordAlgebra.IsComulSquare ℂ Y ∧
      ∀ (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (D : ParenthesizedDiagram n)
        (X : CompletedChordAlgebra ℂ ι), L.IsMorse → D.Presents ⟨L, sw⟩ →
        (∀ c, D.numMaxima c = nm c) →
        (∀ d, (D.combinatorialIntegral Φ d : Space ℂ n) = ChordAlgebra.closures ℂ comp o
          (component (ChordAlgebra.degreePart ℂ ι) d
            (CompletedChordAlgebra.glue ℂ (fun e => (e, 0)) u X))) →
        ∀ d, circleClass ℂ n (LMO.modifiedIntegral ⟨L, w⟩ d : Space ℂ n) =
          edgesValue u comp o d (X * Y) := by
  set a : Fin n → Space.Completed ℂ 1 := fun c => LMO.modifiedIntegral.nu *
    (framingSeries ℂ (((w c - sw c : ℤ) : ℂ) / 2) *
      Ring.inverse (ParenthesizedDiagram.humpValue Φ) ^ nm c) with ha
  have hH0 := ParenthesizedDiagram.humpValue_apply_zero (Φ := Φ) hΦ.component_zero
  have hI0 := Space.Completed.ringInverse_apply_zero hH0
  have ha0 : ∀ c, (a c 0 : Space ℂ 1) = 1 := fun c => by
    simp only [ha]
    rw [Space.Completed.mul_apply_zero, Space.Completed.mul_apply_zero, isComulSquare_nu.2,
      LoopExpansion.framingSeries_apply_zero, Space.Completed.pow_apply_zero hI0, one_mul,
      one_mul]
  have hag : ∀ c, Space.Completed.IsComulSquare (a c) := fun c => by
    have hI := ((ParenthesizedDiagram.isComulSquare_humpValue hΦ.component_zero hc).ringInverse
      hH0).pow (nm c)
    simp only [ha]
    rw [Space.Completed.mul_eq_connectedSum, Space.Completed.mul_eq_connectedSum]
    exact isComulSquare_nu.1.connectedSum
      ((LoopExpansion.isComulSquare_framingSeries _).connectedSum hI 0) 0
  choose b hb using fun c => LoopExpansion.exists_circleClosure_eq (a c)
  refine ⟨beads s b, LoopExpansion.component_zero_beads s fun c =>
      LoopExpansion.component_zero_of_circleClosure (by rw [hb c, ha0]),
    isComulSquare_beads s fun c =>
      (LoopExpansion.isComulSquare_circleClosure_iff _).1 (hb c ▸ hag c),
    fun L D X hL hD hnm hX d => ?_⟩
  have hval : LMO.modifiedIntegral ⟨L, w⟩ = (List.finRange n).foldr
      (fun c y => Space.Completed.connectedSum c (a c) y) (D.combinatorialIntegral Φ) := by
    rw [LMO.modifiedIntegral, ← LoopExpansion.framedLinkIntegral_reframe L sw w,
      ← hD.normalized_eq_framedLinkIntegral hΦ h1 hc,
      ParenthesizedDiagram.normalizedCombinatorialIntegral]
    simp only [hnm, ← framingSeries_eq_expTheta]
    rw [← Space.Completed.foldr_connectedSum_mul, ← Space.Completed.foldr_connectedSum_mul]
    simp only [ha, mul_assoc]
  rw [hval, LoopExpansion.edgesValue_mul_beads ho hnd hs hu b X _ hX d]
  simp only [hb]

/-- **Alternating sums of modified integrals.**  Morse links `L b` have diagrams with one
self-writhe and one number of maxima on every circle, and with chords on edges the product of
group-like series with one factor for each window away from the circle `x`.  If one modified
integral has no chord at `x` in degree one, the alternating sums over the states go under the map
that keeps `x` to diagrams with vertices in excess of legs by at least the number of windows. -/
theorem sum_relativeIota_modifiedIntegral_mem_eulerFiltration {m : ℕ}
    {L : (Fin m → Bool) → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)}
    (hL : ∀ b, (L b).IsMorse) {D : (Fin m → Bool) → ParenthesizedDiagram (n + 1)}
    {sw : Fin (n + 1) → ℤ} (hD : ∀ b, (D b).Presents ⟨L b, sw⟩) {nm : Fin (n + 1) → ℕ}
    (hnm : ∀ b c, (D b).numMaxima c = nm c)
    {ι : Type} [Fintype ι] [DecidableEq ι] {u : ι → Bool} {comp : ι → Fin (n + 1)}
    {o : Fin (n + 1) → List ι} (ho : ∀ e i, e ∈ o i ↔ comp e = i) (hnd : ∀ i, (o i).Nodup)
    {s : Fin (n + 1) → ι} (hs : ∀ c, comp (s c) = c) (hu : ∀ c, u (s c) = false)
    {Φ : CompletedChordAlgebra ℂ (Fin 3)} (hΦ : IsAssociator ℂ Φ)
    (h1 : component (ChordAlgebra.degreePart ℂ (Fin 3)) 1 Φ = 0)
    (hc : CompletedChordAlgebra.IsComulSquare ℂ Φ)
    (E : Fin m → Set ι) (hE : ∀ i j, ∀ e ∈ E i, ∀ f ∈ E j, comp e = comp f → i = j ∧ e = f)
    {x : Fin (n + 1)} (hx : ∀ i, ∀ e ∈ E i, comp e ≠ x)
    {A B : CompletedChordAlgebra ℂ ι}
    (hA0 : component (ChordAlgebra.degreePart ℂ ι) 0 A = 1)
    (hB0 : component (ChordAlgebra.degreePart ℂ ι) 0 B = 1)
    (hA : CompletedChordAlgebra.IsComulSquare ℂ A) (hB : CompletedChordAlgebra.IsComulSquare ℂ B)
    {v : Fin m → Bool → CompletedChordAlgebra ℂ ι}
    (hv0 : ∀ i b, component (ChordAlgebra.degreePart ℂ ι) 0 (v i b) = 1)
    (hv : ∀ i b, CompletedChordAlgebra.IsComulSquare ℂ (v i b))
    (hv1 : ∀ i, component (ChordAlgebra.degreePart ℂ ι) 1 (v i true) =
      component (ChordAlgebra.degreePart ℂ ι) 1 (v i false))
    (hvE : ∀ i b, CompletedChordAlgebra.SupportedOn ℂ (E i) (v i b))
    (hG : ∀ b d, ((D b).combinatorialIntegral Φ d : ChordDiagram.Space ℂ (n + 1)) =
      ChordAlgebra.closures ℂ comp o (component (ChordAlgebra.degreePart ℂ ι) d
        (CompletedChordAlgebra.glue ℂ (fun e => (e, 0)) u
          (A * (List.ofFn fun i => v i (b i)).prod * B))))
    (w : Fin (n + 1) → ℤ) (b₀ : Fin m → Bool)
    (hmark : ∀ t, chordCount ℂ _ x t
      (circleClass ℂ (n + 1) (LMO.modifiedIntegral ⟨L b₀, w⟩ 1 : ChordDiagram.Space ℂ (n + 1))) = 0)
    (δ : ℂ) (N : ℕ) (U : Finset (Fin m)) (d : ℕ) :
    ∑ J ∈ U.powerset, (-1 : ℂ) ^ J.card •
        relativeIota ℂ (fun _ : Fin (n + 1) => SiteKind.circle) x δ N (fun _ => Or.inr rfl)
          (circleClass ℂ (n + 1)
            (LMO.modifiedIntegral ⟨L fun i => decide (i ∈ J), w⟩ d :
              ChordDiagram.Space ℂ (n + 1))) ∈
      eulerFiltration ℂ (fun _ : Unit => SiteKind.circle) U.card := by
  obtain ⟨Y, hY0, hY, hval⟩ :=
    exists_beads_circleClass_modifiedIntegral ho hnd hs hu hΦ h1 hc sw w nm
  have hval' : ∀ b e,
      circleClass ℂ (n + 1) (LMO.modifiedIntegral ⟨L b, w⟩ e : ChordDiagram.Space ℂ (n + 1)) =
      edgesValue u comp o e (A * (List.ofFn fun i => v i (b i)).prod * (B * Y)) := fun b e => by
    rw [hval (L b) (D b) _ (hL b) (hD b) (hnm b) (hG b) e, mul_assoc _ B Y]
  simp only [hval'] at hmark ⊢
  exact sum_relativeIota_edgesValue_mem_eulerFiltration u ho hnd E hE hx hA0
    (by rw [GradedCompletion.component_zero_mul, hB0, hY0, one_mul]) hA (hB.mul hY) hv0 hv hv1
    hvE b₀ hmark δ N U d

/-- Taking the part of a degree keeps the Euler filtration. -/
theorem degreeComponent_mem_eulerFiltration {R : Type*} [CommRing R] {κ : Unit → SiteKind} {p : ℕ}
    {y : TangleSpace R κ} (hy : y ∈ eulerFiltration R κ p) (d : ℕ) :
    degreeComponent R κ d y ∈ eulerFiltration R κ p := by
  refine Submodule.span_le
    (p := (eulerFiltration R κ p).comap (degreeComponent R κ d)) |>.2 ?_ hy
  rintro _ ⟨D, hD, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, degreeComponent_of]
  split_ifs
  · exact LoopExpansion.of_mem_eulerFiltration hD
  · exact zero_mem _

end SkeinStructure.NullType

end
