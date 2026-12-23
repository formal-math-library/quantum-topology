/-
Diagrams with one more pair read on the surface of the first.
-/
import Canon.Lemmas.FloerAnalysis.INV.Families
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Insert.AxisSlide
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.OffBend.Arcs
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Placed
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.PlacedMoves
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StraightEnds

/-!
# Diagrams with one more pair read on the surface of the first

A diagram with one more pair, to which a placed diagram leads, is read on the surface of that
diagram through a diffeomorphism: where its numbered points are, and which sets its lower and
upper circles miss there.  Pushes of the surface move all this along.

## Main definitions

* `FloerAnalysis.Link.LinkPointed.IsReadAs`: a diagram read on the surface of the first.
* `FloerAnalysis.Link.LinkPointed.CanReach`: some diagram reads so.

## Main results

* `FloerAnalysis.Link.LinkPointed.CanReach.push`: pushes.
* `FloerAnalysis.Link.isPointedFamily_transport`: pointed families carried by diffeomorphisms.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open Canon MOV

section

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [IsManifold 𝓘(ℝ, ℂ) ∞ S'] {k : ℕ}

/-- A diffeomorphism carries a pointed family to one, with any numbering of it and of the images
of the basepoints. -/
theorem isPointedFamily_transport {k' n n' : ℕ} {w : Fin k → S} {γ : Fin n → Circle → S}
    (h : INV.IsPointedFamily w γ) (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S') (σ : Fin n' ≃ Fin n)
    {w' : Fin k' → S'} (hinj : Injective w') (hw : φ '' range w = range w') :
    INV.IsPointedFamily w' fun i => φ ∘ γ (σ i) := by
  have hU : ⋃ i, range (φ ∘ γ (σ i)) = φ '' ⋃ i, range (γ i) := by
    simp only [range_comp, image_iUnion]
    exact σ.surjective.iUnion_comp fun i => φ '' range (γ i)
  refine ⟨fun i => (h.isSmoothEmbedding _).diffeomorph_comp φ, fun i j hij => ?_, fun m hm => ?_,
    fun p hp => ?_⟩
  · show Disjoint (range (φ ∘ γ (σ i))) (range (φ ∘ γ (σ j)))
    rw [range_comp, range_comp]
    exact disjoint_image_of_injective φ.injective (h.disjoint (σ.injective.ne hij))
  · obtain ⟨_, ⟨m', rfl⟩, hm'⟩ := hw.ge (mem_range_self m)
    rw [hU, ← hm'] at hm
    exact h.notMem m' (φ.injective.mem_set_image.1 hm)
  · rw [hU] at hp ⊢
    obtain ⟨q, rfl⟩ := φ.toHomeomorph.surjective p
    change φ q ∉ _ at hp
    show ∃! m, w' m ∈ connectedComponentIn _ (φ q)
    have hq : q ∉ ⋃ i, range (γ i) := fun h => hp (mem_image_of_mem _ h)
    obtain ⟨m, hm, hu⟩ := h.component q hq
    have hc : φ '' connectedComponentIn (⋃ i, range (γ i))ᶜ q =
        connectedComponentIn (φ '' ⋃ i, range (γ i))ᶜ (φ q) := by
      rw [← image_compl_eq (f := φ) φ.bijective]
      exact φ.toHomeomorph.image_connectedComponentIn hq
    obtain ⟨m₁, hm₁⟩ := hw.le (mem_image_of_mem φ (mem_range_self m))
    refine ⟨m₁, hc ▸ ⟨w m, hm, hm₁.symm⟩, fun m' hm' => hinj ?_⟩
    obtain ⟨_, ⟨m₀, rfl⟩, hm₀⟩ := hw.ge (mem_range_self m')
    simp only [← hc, ← hm₀] at hm'
    replace hm' := φ.injective.mem_set_image.1 hm'
    rw [← hm₀, hu m₀ hm', hm₁]

end

namespace LinkPointed

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ} {P : LinkPointed k}
  {comp : Fin k → Fin r} {L : Knot.Link (𝓡 3) M.carrier r} {U : Set M.carrier}
  {e : P.D.Surface → M.carrier} {c : Fin r} {W Z : Fin (k + 1) → P.D.Surface}
  {A B : Set P.D.Surface}

/-- The diagram `Q` with one more pair, on the component `c`, to which `P` leads, read on the
surface of `P` by `g`: it is placed for `L'` by `e ∘ g`, its numbered points are at `W` and `Z`,
and its lower circles miss `A`, its upper circles `B`. -/
structure IsReadAs (P : LinkPointed k) (comp : Fin k → Fin r) (L : Knot.Link (𝓡 3) M.carrier r)
    (U : Set M.carrier) (e : P.D.Surface → M.carrier) (c : Fin r)
    (W Z : Fin (k + 1) → P.D.Surface) (A B : Set P.D.Surface) (Q : LinkPointed (k + 1))
    (L' : Knot.Link (𝓡 3) M.carrier r) (g : Q.D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ P.D.Surface) :
    Prop where
  leadsTo : LeadsTo ⟨k, P, comp⟩ ⟨k + 1, Q, Fin.snoc comp c⟩
  isotopicB : L.IsotopicB L'
  placed : Q.IsPlacedFor L' (Fin.snoc comp c) U (e ∘ g)
  det_pos : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x : ℂ →L[ℝ] ℂ).det
  d_eq : Q.D.d = P.D.d + 1
  w_eq : ∀ i, g (Q.w i) = W i
  z_eq : ∀ i, g (Q.z i) = Z i
  lower_off : ∀ i u, g (Q.D.lower i u) ∉ A
  upper_off : ∀ i u, g (Q.D.upper i u) ∉ B

/-- Some diagram to which `P` leads reads with its numbered points at `W`, `Z` and its circles
off `A` and `B`. -/
def CanReach (P : LinkPointed k) (comp : Fin k → Fin r) (L : Knot.Link (𝓡 3) M.carrier r)
    (U : Set M.carrier) (e : P.D.Surface → M.carrier) (c : Fin r)
    (W Z : Fin (k + 1) → P.D.Surface) (A B : Set P.D.Surface) : Prop :=
  ∃ Q L' g, P.IsReadAs comp L U e c W Z A B Q L' g

/-- Smaller sets, and the same points. -/
theorem CanReach.mono (h : P.CanReach comp L U e c W Z A B) {W' Z' : Fin (k + 1) → P.D.Surface}
    {A' B' : Set P.D.Surface} (hW : W = W') (hZ : Z = Z') (hA : A' ⊆ A) (hB : B' ⊆ B) :
    P.CanReach comp L U e c W' Z' A' B' := by
  obtain ⟨Q, L', g, h⟩ := h
  exact ⟨Q, L', g, { h with
    w_eq := hW ▸ h.w_eq
    z_eq := hZ ▸ h.z_eq
    lower_off := fun i u hm => h.lower_off i u (hA hm)
    upper_off := fun i u hm => h.upper_off i u (hB hm) }⟩

/-- A push of the surface moves the points and the sets along. -/
theorem CanReach.push (h : P.CanReach comp L U e c W Z A B)
    {g₀ : P.D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ P.D.Surface} (hg₀ : IsSidePush U e g₀) :
    P.CanReach comp L U e c (g₀ ∘ W) (g₀ ∘ Z) (g₀ '' A) (g₀ '' B) := by
  obtain ⟨Q, L', g, h⟩ := h
  obtain ⟨hdet, Φ, hΦ, hΦ0, hΦU, hΦe⟩ := hg₀
  have ho : IsOrientationPreserving M.orientation M.orientation (Φ 1) :=
    isOrientationPreserving_of_family hΦ hΦ0
  have heq : Φ 1 ∘ (e ∘ g) = e ∘ g.trans g₀ := funext fun x => hΦe (g x)
  refine ⟨Q, L'.mapDiffeo (Φ 1), g.trans g₀,
    { leadsTo := h.leadsTo
      isotopicB := h.isotopicB.trans (isotopicB_mapDiffeo_of_family L' hΦ hΦ0)
      placed := ?_
      det_pos := fun x => BP.det_mfderiv_comp_pos (f := g) (g := g₀)
        (g.contMDiff.mdifferentiable (by simp) _)
        (g₀.contMDiff.mdifferentiable (by simp) _) (h.det_pos x) (hdet _)
      d_eq := h.d_eq
      w_eq := fun i => congrArg g₀ (h.w_eq i)
      z_eq := fun i => congrArg g₀ (h.z_eq i)
      lower_off := fun i u hm => h.lower_off i u (g₀.injective.mem_set_image.1 hm)
      upper_off := fun i u hm => h.upper_off i u (g₀.injective.mem_set_image.1 hm) }⟩
  exact heq ▸ hΦU 1 ▸ h.placed.mapDiffeo (Φ 1) ho

end LinkPointed

end FloerAnalysis.Link

end
