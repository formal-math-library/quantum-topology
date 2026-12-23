/-
The hat ranks of the integral surgeries on a knot with an L-space surgery.
-/
import Canon.Lemmas.FloerAnalysis.Grid.DiagramDiffeomorph
import Canon.Lemmas.FloerAnalysis.INV.Proofs.PartOne
import Canon.Lemmas.FloerAnalysis.SURG.FramingShift
import Canon.Lemmas.FloerAnalysis.SURG.HatTriangle
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.CodeSmoothing
import Canon.Lemmas.FloerAnalysis.SURG.TriangleOrdered
import Canon.Lemmas.Manifold3.Heegaard

/-!
# The ranks of integral surgeries

The hat rank of an oriented three-manifold is the dimension of its hat homology on any admissible
diagram with one basepoint.  Given invariance along moves and moves connecting diagrams it exists,
is kept by diffeomorphisms, and is one for the three-sphere.  The exact triangle bounds the rank
of the surgery of slope `n + 1` by one more than that of slope `n`.  So an integral surgery whose
rank is at most its slope `p` gives the ranks `T n` required by the count of classes: `T p ≤ p`
and `T (n + 1) ≤ T n + 1`.

## Main results

* `FloerAnalysis.Surgery.IsHatRank.le_add`: the bound from a triangle.
* `FloerAnalysis.Surgery.isHatRank_sphere`: the sphere has rank one.
* `FloerAnalysis.Surgery.exists_surgeryRanks`: the ranks of the surgeries on a knot.
-/

open Set Function Module HeegaardFloer
open scoped Manifold ContDiff
open Metric

noncomputable section

namespace FloerAnalysis.Surgery

open FloerAnalysis.Diag (IsSmoothDiagram exists_generic_complexStructure)


variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {P : Type*} [TopologicalSpace P] [T2Space P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
  {o : Manifold.Orientation (𝓡 3) M} {o₀ : Manifold.Orientation (𝓡 3) N}
  {o₁ : Manifold.Orientation (𝓡 3) P} {r r₀ r₁ : ℕ}

/-- The hat homology of a pointed diagram is finite-dimensional. -/
theorem finite_hatFloerHomology_diagram (D : PointedDiagram)
    (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) :
    Module.Finite (ZMod 2) (hatFloerHomology (range ∘ D.lower) (range ∘ D.upper) D.w J) := by
  have : Finite D.Generator := D.finite_generator
  rw [INV.hatFloerHomology_diagram_eq]
  exact finite_differentialHomology _

/-- A closed connected manifold has one hat rank. -/
theorem IsHatRank.unique [CompactSpace M] [ConnectedSpace M] {r' : ℕ} (h : IsHatRank o r)
    (h' : IsHatRank o r') : r = r' := by
  obtain ⟨D, hk, hA, hD, ⟨A⟩⟩ := Diag.exists_isDiagramOf_isAdmissible o
  obtain ⟨J, hJ, hJ'⟩ :=
    INV.exists_and A.toNearlySymmetricData (h D hk hD hA A) (h' D hk hD hA A)
  exact hJ.symm.trans hJ'

/-- Diffeomorphisms which preserve orientation keep the hat rank. -/
theorem IsHatRank.of_diffeomorph (φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (hφ : o.Preserves o₀ φ)
    (h : IsHatRank o r) : IsHatRank o₀ r := fun D hk hD hA => by
  refine h D hk ?_ hA
  obtain ⟨H₁, H₂, ι, hc⟩ := hD
  exact ⟨φ.symm '' H₁, φ.symm '' H₂, φ.symm ∘ ι, hc.map_diffeomorph φ.symm hφ.diffeomorph_symm⟩

/-- **The bound from an exact triangle.** -/
theorem IsHatRank.le_add [CompactSpace M] [ConnectedSpace M] [CompactSpace N] [ConnectedSpace N]
    [CompactSpace P] [ConnectedSpace P] (h : IsHatRank o r) (h₀ : IsHatRank o₀ r₀)
    (h₁ : IsHatRank o₁ r₁) (ht : HasHatTriangle o o₀ o₁) : r₁ ≤ r₀ + r := by
  obtain ⟨D, hk, hA, hD, ⟨A⟩⟩ := Diag.exists_isDiagramOf_isAdmissible o
  obtain ⟨D₀, hk₀, hA₀, hD₀, ⟨A₀⟩⟩ := Diag.exists_isDiagramOf_isAdmissible o₀
  obtain ⟨D₁, hk₁, hA₁, hD₁, ⟨A₁⟩⟩ := Diag.exists_isDiagramOf_isAdmissible o₁
  obtain ⟨J, hJ, hr⟩ := INV.exists_and A.toNearlySymmetricData
    (ht D D₀ D₁ hk hk₀ hk₁ hA hA₀ hA₁ hD hD₀ hD₁ A A₀ A₁) (h D hk hD hA A)
  obtain ⟨J₀, hJ₀, hr₀⟩ := INV.exists_and A₀.toNearlySymmetricData hJ (h₀ D₀ hk₀ hD₀ hA₀ A₀)
  obtain ⟨J₁, ⟨_, g, k, -, hgk, -⟩, hr₁⟩ :=
    INV.exists_and A₁.toNearlySymmetricData hJ₀ (h₁ D₁ hk₁ hD₁ hA₁ A₁)
  have := finite_hatFloerHomology_diagram D J
  have := finite_hatFloerHomology_diagram D₀ J₀
  have := finite_hatFloerHomology_diagram D₁ J₁
  rw [← hr, ← hr₀, ← hr₁]
  exact finrank_le_add_of_exact hgk

section Invariance

variable [CompactSpace M] [ConnectedSpace M] (I : BP.MoveInputs)
  (hjoin : ∀ D D' : PointedDiagram, D.k = 1 → D'.k = 1 → D.IsDiagramOf o → D'.IsDiagramOf o →
    D.IsAdmissible → D'.IsAdmissible → D.AreJoinedByAdmissibleMoves ∅ D' ∅)

include I hjoin

/-- Given invariance along moves and moves connecting diagrams, a closed connected oriented
manifold has a hat rank. -/
theorem exists_isHatRank : ∃ r, IsHatRank o r := by
  obtain ⟨V, _, _, hV⟩ := INV.exists_isHomologyOfDiagrams I hjoin
  refine ⟨finrank (ZMod 2) V, fun D hk hD hA A => ?_⟩
  obtain ⟨G, hG, hd, h⟩ := hV D.genus D rfl hk hD hA A
  exact ⟨G, hG, hd, fun J hJ => (h J hJ).some.finrank_eq⟩

/-- A manifold with a splitting of genus zero has hat rank one. -/
theorem isHatRank_one_of_isHeegaardSplitting {H₁ H₂ : Set M}
    (hs : Manifold3.IsHeegaardSplitting 0 H₁ H₂) : IsHatRank o 1 := by
  have hconn : IsConnected (H₁ ∩ H₂) :=
    isConnected_iff_connectedSpace.2 hs.isOfType_inter.connectedSpace
  let a : Fin 0 → Circle → M := fun i => i.elim0
  have hd : Manifold3.IsHeegaardDiagram 0 H₁ H₂ a a :=
    { isHeegaardSplitting := hs
      lower_isEmbedding := fun i => i.elim0
      upper_isEmbedding := fun i => i.elim0
      lower_subset := fun i => i.elim0
      upper_subset := fun i => i.elim0
      lower_disjoint := fun i => i.elim0
      upper_disjoint := fun i => i.elim0
      lower_bounds := fun i => i.elim0
      upper_bounds := fun i => i.elim0
      lower_connected := by simpa using hconn
      upper_connected := by simpa using hconn }
  obtain ⟨w, hw⟩ := hconn.nonempty
  obtain ⟨X, _, _, _, _, _, _, oX, C, K₁, K₂, a', b', w', ι, h, -, -, -, -, -⟩ :=
    exists_isSmoothDiagram_of_isHeegaardDiagram o hd (w := w)
      (fun p hp => absurd hp.1 (by simp)) ⟨hw, by simp⟩
  obtain ⟨S, _, _, _, _, _, _, _, oS, Φ, hoS, -, hΦ, -⟩ :=
    exists_generic_complexStructure h.isOfType oX (finite_empty (α := X))
  obtain ⟨V, _, _, hV⟩ := INV.exists_isHomologyOfDiagrams I hjoin
  obtain ⟨e⟩ := INV.nonempty_linearEquiv_of_genusZero I hV (h.isComplexHeegaardDiagram hoS hΦ)
  intro D hk hD hA A
  obtain ⟨G, hG, hd', h'⟩ := hV D.genus D rfl hk hD hA A
  exact ⟨G, hG, hd', fun J hJ =>
    (((h' J hJ).some.trans e.symm).finrank_eq).trans (finrank_self _)⟩

end Invariance

/-- The three-sphere has hat rank one. -/
theorem isHatRank_sphere (I : BP.MoveInputs)
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hjoin : ∀ D D' : PointedDiagram, D.k = 1 → D'.k = 1 → D.IsDiagramOf o → D'.IsDiagramOf o →
      D.IsAdmissible → D'.IsAdmissible → D.AreJoinedByAdmissibleMoves ∅ D' ∅) :
    IsHatRank o 1 := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact isHatRank_one_of_isHeegaardSplitting I hjoin
    (Manifold3.isHeegaardSplitting_hemispheres (by simp) (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
      (by simp))

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]

/-- **The ranks of the integral surgeries on a knot.**  If the filling of slope `p` has rank at
most `p` in either orientation, there are ranks `R n` of the surgeries of all slopes `n` with
`R p ≤ p` and `R (n + 1) ≤ R n + 1`, given invariance and the exact triangles of twisted tubes. -/
theorem exists_surgeryRanks (I : BP.MoveInputs)
    (hjoin : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M) (D D' : PointedDiagram), D.k = 1 → D'.k = 1 →
      D.IsDiagramOf o → D'.IsDiagramOf o → D.IsAdmissible → D'.IsAdmissible →
        D.AreJoinedByAdmissibleMoves ∅ D' ∅)
    (htri : ∀ (U : Knot.Tube K) (M₀ : Type) [TopologicalSpace M₀] [T2Space M₀]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀] [IsManifold (𝓡 3) ∞ M₀]
      (o₀ : Manifold.Orientation (𝓡 3) M₀),
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U (fun _ => 0) (fun _ => 1)
        o₀ →
      ∀ (M₁ : Type) [TopologicalSpace M₁] [T2Space M₁]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [IsManifold (𝓡 3) ∞ M₁]
        (o₁ : Manifold.Orientation (𝓡 3) M₁),
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U (fun _ => 1) (fun _ => 1)
          o₁ →
        HasHatTriangle (Manifold.sphereOrientation 3) o₀ o₁)
    {p : ℤ} (hY : DehnSurgery.IsKnotFilling T p 1 Y)
    (hr : ∀ oY : Manifold.Orientation (𝓡 3) Y, IsHatRank oY r) (hle : (r : ℤ) ≤ p) :
    ∃ R : ℤ → ℕ,
      (∀ (n : ℤ) (M : Type) [TopologicalSpace M] [T2Space M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        (o : Manifold.Orientation (𝓡 3) M),
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => n) (fun _ => 1)
          o → IsHatRank o (R n)) ∧
      (R p : ℤ) ≤ p ∧ ∀ n, p ≤ n → R (n + 1) ≤ R n + 1 := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨N₀, _, _, _, _, _, oN₀, oY, e, hN₀, -, he⟩ := exists_diffeomorph_of_isKnotFilling hY
  have hT : T.PreservesOrientation (Manifold.sphereOrientation 3) := hN₀.2.1
  choose N hTop hT2 hComp hCh hMan oN hN using
    fun n : ℤ => exists_isOrientedDehnSurgery_int hT n
  have hconn : ∀ n, ConnectedSpace (N n) := fun n =>
    have := (hN n).pathConnectedSpace
    inferInstance
  choose R hR using fun n => exists_isHatRank (o := oN n) I (hjoin (N n) (oN n))
  have hmodel : ∀ (n : ℤ) (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M),
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => n) (fun _ => 1)
        o → IsHatRank o (R n) := fun n M _ _ _ _ o ho => by
    obtain ⟨φ, hφ⟩ := (hN n).exists_diffeomorph ho
    exact (hR n).of_diffeomorph φ hφ
  refine ⟨R, hmodel, ?_, fun n _ => ?_⟩
  · have : PathConnectedSpace N₀ := hN₀.pathConnectedSpace
    have hrp : R p = r := (hmodel p N₀ oN₀ hN₀).unique
      ((hr oY).of_diffeomorph e.symm he.diffeomorph_symm)
    rwa [hrp]
  · have h0 := (isOrientedDehnSurgery_twist_iff (oY := Manifold.sphereOrientation 3) (T := T)
      (oM := oN n) 0 n).2 (by simpa using hN n)
    have h1 := (isOrientedDehnSurgery_twist_iff (oY := Manifold.sphereOrientation 3) (T := T)
      (oM := oN (n + 1)) 1 n).2 (by simpa [add_comm] using hN (n + 1))
    exact (isHatRank_sphere I _ (hjoin _ _)).le_add (hR n) (hR (n + 1))
      (htri _ (N n) (oN n) h0 (N (n + 1)) (oN (n + 1)) h1)

end FloerAnalysis.Surgery

end
