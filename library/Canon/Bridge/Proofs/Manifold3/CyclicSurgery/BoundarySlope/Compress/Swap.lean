/-
The hypotheses of the compression on the exchanged split.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.BandHom

/-!
# The exchanged split

The exchanged split moves the plane of the torus up by one, so its classes of segments are those
of the moved segments and its strands the next ones; the
group of its surface is the old one.  So what the band homomorphism of the first piece asks of a
split holds for the exchanged one, and that gives the homomorphism for the second piece.

## Main results

* `CyclicSurgery.Split.swap_planeClass`, `swap_globalClass`
* `CyclicSurgery.Split.swap_strandOne`, `surfaceHomOne_swap`
* `CyclicSurgery.Split.injective_swap_surface`, `sideStrand_notMem_swap`,
  `exists_swap_coordinates`: the hypotheses for the exchanged split.
-/

open Set Function Topology Real FundamentalGroup
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery

/-- Classes through equal sets agree. -/
theorem classThrough_inclusion_congr {M : Type*} [TopologicalSpace M] {A F F' : Set M}
    [PathConnectedSpace F] [PathConnectedSpace F'] (h : F = F') (hF : F ⊆ A) (hF' : F' ⊆ A)
    (x : F) {a b : F} (p : Path (Set.inclusion hF a) (Set.inclusion hF b)) {a' b' : F'}
    (p' : Path (Set.inclusion hF' a') (Set.inclusion hF' b')) (ha : (a : M) = a')
    (hb : (b : M) = b') (hp : ∀ t, (p t : M) = p' t) :
    classThrough ⟨Set.inclusion hF, continuous_inclusion hF⟩ x p =
      classThrough ⟨Set.inclusion hF', continuous_inclusion hF'⟩ ⟨x, h ▸ x.2⟩ p' := by
  subst h
  exact classThrough_eq _ _ (Subtype.ext ha) (Subtype.ext hb) fun t => Subtype.ext (hp t)

namespace Split

variable {M : Type*} [TopologicalSpace M] (S : Split M)

/-- The surface in that of the exchanged split. -/
def swapIncl : C(S.surface, S.swap.surface) :=
  ⟨fun y => ⟨y, y.2.2, y.2.1⟩, continuous_subtype_val.subtype_mk _⟩

instance pathConnectedSpace_swap_surface [h : PathConnectedSpace S.surface] :
    PathConnectedSpace S.swap.surface := by
  rw [S.swap_surface]
  exact h

/-- The exchanged split reads the plane one higher. -/
theorem swap_plane (z : ℝ × ℝ) : S.swap.plane z = S.plane (z.1, z.2 + 1) := by
  show S.collar ((_, Circle.exp (π * z.2 / S.num) * Circle.exp (π / S.num)), 0) = _
  rw [← Circle.exp_add, show π * z.2 / S.num + π / S.num = π * (z.2 + 1) / S.num by ring]
  rfl

variable [PathConnectedSpace S.surface] (x₀ : S.surface)

/-- The class of a segment in the exchanged split is that of the moved segment. -/
theorem swap_planeClass {A : Set M} (hA : S.surface ⊆ A) (hA' : S.swap.surface ⊆ A) (P Q : ℤ × ℤ)
    (h' : MapsTo S.swap.plane (segment ℝ (lattice P) (lattice Q)) A)
    (h : MapsTo S.plane (segment ℝ (lattice (P + (0, 1))) (lattice (Q + (0, 1)))) A) :
    S.swap.planeClass (S.swapIncl x₀) hA' P Q h' =
      S.planeClass x₀ hA (P + (0, 1)) (Q + (0, 1)) h := by
  refine classThrough_inclusion_congr S.swap_surface hA' hA _ _ _ ?_ ?_ fun t => ?_
  · show S.swap.plane _ = S.plane _
    rw [S.swap_plane]
    simp [lattice]
  · show S.swap.plane _ = S.plane _
    rw [S.swap_plane]
    simp [lattice]
  · show S.swap.plane (Path.segment _ _ t) = S.plane (Path.segment _ _ t)
    rw [S.swap_plane, segment_apply_eq, segment_apply_eq]
    congr 1
    ext <;> simp [lattice]; ring

/-- The same in the group of the manifold. -/
theorem swap_globalClass (P Q : ℤ × ℤ) :
    S.swap.globalClass (S.swapIncl x₀) P Q = S.globalClass x₀ (P + (0, 1)) (Q + (0, 1)) :=
  congrArg (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C((univ : Set M), M))
    (Set.inclusion (subset_univ S.surface) x₀))
    (S.swap_planeClass x₀ (subset_univ _) (subset_univ _) P Q (fun _ _ => mem_univ _)
      fun _ _ => mem_univ _)

omit [PathConnectedSpace S.surface] in
/-- The surface of the exchanged split in its first piece is the old one in the second. -/
theorem surfaceHomOne_swap (d : FundamentalGroup S.surface x₀) :
    S.swap.surfaceHomOne (S.swapIncl x₀) (FundamentalGroup.map S.swapIncl x₀ d) =
      S.surfaceHomTwo x₀ d := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective d
  rfl

omit [PathConnectedSpace S.surface] in
/-- The surface of the exchanged split in the manifold is the old one. -/
theorem range_swap_surface :
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.swap.surface, M))
        (S.swapIncl x₀)).range =
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.surface, M)) x₀).range :=
  by
  suffices key : ∀ (F : Set M) (hF : F = S.surface) (x : F), (x : M) = x₀ →
      HEq (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(F, M)) x).range
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.surface, M)) x₀).range
    from eq_of_heq (key _ S.swap_surface _ rfl)
  rintro F rfl x hx
  obtain rfl := Subtype.ext hx
  rfl

omit [PathConnectedSpace S.surface] in
/-- An injective surface stays so in the exchanged split. -/
theorem injective_swap_surface (hinj : Injective
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.surface, M)) x₀)) :
    Injective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.swap.surface, M))
      (S.swapIncl x₀)) := by
  suffices key : ∀ (F : Set M) (hF : F = S.surface) (x : F), (x : M) = x₀ →
      Injective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(F, M)) x)
    from key _ S.swap_surface _ rfl
  rintro F rfl x hx
  obtain rfl := Subtype.ext hx
  exact hinj

/-- The strands of the first piece of the exchanged split are those of the second piece. -/
theorem swap_strandOne (j : ℕ) :
    S.swap.strandOne (S.swapIncl x₀) j = S.strandTwo x₀ j := by
  refine classThrough_inclusion_congr S.swap_surface _ inter_subset_right _ _ _ ?_ ?_ fun t => ?_
  · show S.swap.plane _ = S.plane _
    rw [S.swap_plane]
    simp [lattice]; congr 1; ext <;> simp; ring
  · show S.swap.plane _ = S.plane _
    rw [S.swap_plane]
    simp [lattice]; congr 1; ext <;> simp; ring
  · show S.swap.plane (Path.segment _ _ t) = S.plane (Path.segment _ _ t)
    rw [S.swap_plane, segment_apply_eq, segment_apply_eq]
    congr 1
    ext <;> simp [lattice]; ring

variable (hM : TopManifold.IsTopologicalManifold 3 M)
  (h₁ : IsPathConnected S.pieceOne) (h₂ : IsPathConnected S.pieceTwo)
  (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))

include hM h₁ h₂ hflat in
/-- No strand of the exchanged split comes from its surface. -/
theorem sideStrand_notMem_swap (hinj : Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.surface, M)) x₀))
    (hs : ∀ k, 0 < k → S.sideStrand x₀ k ∉ (S.sideIncl x₀ (decide (Odd k))).range) {k : ℕ} :
    S.swap.sideStrand (S.swapIncl x₀) k ∉
      (S.swap.sideIncl (S.swapIncl x₀) (decide (Odd k))).range := by
  rintro ⟨d', hd'⟩
  have h := congrArg (S.swap.sideHom (S.swapIncl x₀) _) hd'
  rw [S.swap.sideHom_sideIncl, S.swap.sideHom_sideStrand, S.swap_globalClass] at h
  obtain ⟨d, hd⟩ : FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
      C(S.swap.surface, M)) (S.swapIncl x₀) d' ∈ (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(S.surface, M)) x₀).range :=
    S.range_swap_surface x₀ ▸ ⟨d', rfl⟩
  refine hs (k + 1) k.succ_pos ⟨d, S.injective_sideHom x₀ hM h₁ h₂ hflat hinj _ ?_⟩
  rw [S.sideHom_sideIncl, S.sideHom_sideStrand, hd, h]
  rfl

omit [PathConnectedSpace S.surface] in
/-- The torus of the exchanged split in the coordinates of the old one. -/
theorem exists_swap_coordinates {τ : Circle × Circle → M}
    {Ψ : Circle × Circle ≃ₜ Circle × Circle} (hP : ∀ q, S.torus q = τ (Ψ q)) :
    ∃ Ψ' : Circle × Circle ≃ₜ Circle × Circle, (∀ q, S.swap.torus q = τ (Ψ' q)) ∧
      ((Ψ' : C(Circle × Circle, Circle × Circle)).comp
          ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
        ((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩) := by
  refine ⟨((Homeomorph.refl Circle).prodCongr
      (Homeomorph.mulRight (Circle.exp (π / S.num)))).trans Ψ, fun q => hP _, ⟨{
    toFun := fun p => Ψ (p.2, Circle.exp ((1 - (p.1 : ℝ)) * (π / S.num)))
    continuous_toFun := Ψ.continuous.comp (by fun_prop)
    map_zero_left := fun u => by simp
    map_one_left := fun u => by simp }⟩⟩

end Split

end CyclicSurgery

end
