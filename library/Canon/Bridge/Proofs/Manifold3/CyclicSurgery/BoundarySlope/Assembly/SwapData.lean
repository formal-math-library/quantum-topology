/-
Sides of the exchanged split are sides of the second piece.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.Defs
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.Swap
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.SidesMap

/-!
# The second piece by the exchanged split

The surface of the exchanged split is the old one and its circles are the old ones moved on by
one, so they kill the same loops, and the based circles are carried to each other.  So a band
side, a second side and an injective capped surface on the first piece of the exchanged split
are the same on the second piece of the split.

## Main results

* `CyclicSurgery.Split.nonempty_bandData_two_of_swap`
* `CyclicSurgery.Split.nonempty_sideData_two_of_swap`
* `CyclicSurgery.Split.capped_le_two_of_swap`
-/

open Set Topology
open Manifold3.CyclicSurgery (Tower.BandData Tower.SideData)

noncomputable section

namespace CyclicSurgery

/-- A map of equal sets that moves no point carries based loops to based loops. -/
theorem map_classThrough_id_of_eq {M : Type*} [TopologicalSpace M] {F F' : Set M}
    [PathConnectedSpace F] [PathConnectedSpace F'] (hF : F = F') (i : C(F, F'))
    (hi : ∀ y, (i y : M) = y) (x : F) {a b : F} (p : Path a b) {a' b' : F'} (p' : Path a' b')
    (ha : (a : M) = a') (hb : (b : M) = b') (hp : ∀ t, (p t : M) = p' t) :
    FundamentalGroup.map i x (classThrough (ContinuousMap.id _) x p) =
      classThrough (ContinuousMap.id _) (i x) p' := by
  subst hF
  obtain rfl : i = ContinuousMap.id F := ContinuousMap.ext fun y => Subtype.ext (hi y)
  refine Eq.trans ?_
    (classThrough_eq _ _ (Subtype.ext ha) (Subtype.ext hb) fun t => Subtype.ext (hp t))
  rfl

namespace Split

variable {M : Type} [TopologicalSpace M] (S : Split M)

/-- The exchanged split has the same circles, so it kills the same loops. -/
theorem swap_circleKernel {A : Set M} (x : A) :
    S.swap.circleKernel x univ = S.circleKernel x univ := by
  refine le_antisymm (Subgroup.normalClosure_mono ?_) (Subgroup.normalClosure_mono ?_)
  · rintro g ⟨l, -, f, hf, h⟩
    exact ⟨l + 1, trivial, f, fun u => by rw [hf u, S.swap_circle], h⟩
  · rintro g ⟨l, -, f, hf, h⟩
    refine ⟨l + 2 * S.num - 1, trivial, f, fun u => ?_, h⟩
    rw [hf u, S.swap_circle, Nat.sub_add_cancel (by have := S.num_pos; omega),
      S.circle_add_two_mul_num]

variable (x₀ : S.surface)

/-- The surface of the exchanged split in the old one. -/
def swapBack : C(S.swap.surface, S.surface) :=
  ⟨fun y => ⟨y, y.2.2, y.2.1⟩, continuous_subtype_val.subtype_mk _⟩

/-- The two surfaces have one group. -/
theorem map_swapBack_swapIncl (d : FundamentalGroup S.surface x₀) :
    FundamentalGroup.map S.swapBack (S.swapIncl x₀) (FundamentalGroup.map S.swapIncl x₀ d) = d := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective d
  rfl

/-- The two surfaces have one group, the other way round. -/
theorem map_swapIncl_swapBack (d : FundamentalGroup S.swap.surface (S.swapIncl x₀)) :
    FundamentalGroup.map S.swapIncl x₀ (FundamentalGroup.map S.swapBack (S.swapIncl x₀) d) = d := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective d
  rfl

/-- The group of the surface of the exchanged split. -/
def swapSurfaceEquiv :
    FundamentalGroup S.surface x₀ ≃* FundamentalGroup S.swap.surface (S.swapIncl x₀) where
  toFun := FundamentalGroup.map S.swapIncl x₀
  invFun := FundamentalGroup.map S.swapBack (S.swapIncl x₀)
  left_inv := S.map_swapBack_swapIncl x₀
  right_inv := S.map_swapIncl_swapBack x₀
  map_mul' := map_mul _

/-- The circles kill the same loops of the two surfaces. -/
theorem map_swap_circleKernel :
    (S.circleKernel x₀ univ).map (S.swapSurfaceEquiv x₀).toMonoidHom =
      S.swap.circleKernel (S.swapIncl x₀) univ := by
  refine le_antisymm ((S.map_circleKernel_le_of_subset S.swap_surface.ge x₀ univ).trans
    (S.swap_circleKernel _).ge) fun g hg => ⟨(S.swapSurfaceEquiv x₀).symm g, ?_,
      (S.swapSurfaceEquiv x₀).apply_symm_apply g⟩
  have h := S.swap.map_circleKernel_le_of_subset S.swap_surface.le (S.swapIncl x₀) univ
    ⟨g, hg, rfl⟩
  rw [S.swap_circleKernel] at h
  exact h

variable [PathConnectedSpace S.surface]

/-- The based circles of the exchanged split are the next ones. -/
theorem swapSurfaceEquiv_loop (l : ℕ) :
    S.swapSurfaceEquiv x₀ (S.loop x₀ (l + 1)) = S.swap.loop (S.swapIncl x₀) l := by
  have e : ∀ u, (S.circleMap (l + 1) u : M) = S.swap.circleMap l u := fun u =>
    (DFunLike.congr_fun (S.swap_circle (l + 1)) u).symm
  exact map_classThrough_id_of_eq S.swap_surface.symm S.swapIncl (fun _ => rfl) x₀ _ _ (e 1) (e 1)
    fun t => e _

omit [PathConnectedSpace S.surface] in
/-- The capped surfaces of the two splits. -/
theorem exists_cap_equiv :
    ∃ χ : FundamentalGroup S.swap.surface (S.swapIncl x₀) ⧸
        S.swap.circleKernel (S.swapIncl x₀) univ ≃*
      FundamentalGroup S.surface x₀ ⧸ S.circleKernel x₀ univ,
      ∀ d, χ (QuotientGroup.mk' _ (S.swapSurfaceEquiv x₀ d)) = QuotientGroup.mk' _ d :=
  ⟨(QuotientGroup.congr _ _ (S.swapSurfaceEquiv x₀) (S.map_swap_circleKernel x₀)).symm, fun _ =>
    (MulEquiv.symm_apply_eq _).2 rfl⟩

/-- A band side of the first piece of the exchanged split is one of the second piece. -/
theorem nonempty_bandData_two_of_swap
    (h : Nonempty (Tower.BandData (S.swap.surfaceHomOne (S.swapIncl x₀))
      (S.swap.strandOne (S.swapIncl x₀))
      (fun i : Fin S.swap.num => S.swap.loop (S.swapIncl x₀) (2 * (i : ℕ)))
      (QuotientGroup.mk' (S.swap.circleKernel (S.swapIncl x₀) univ)))) :
    Nonempty (Tower.BandData (S.surfaceHomTwo x₀) (S.strandTwo x₀)
      (fun i : Fin S.num => S.loop x₀ (2 * (i : ℕ) + 1))
      (QuotientGroup.mk' (S.circleKernel x₀ univ))) := by
  obtain ⟨P⟩ := h
  obtain ⟨χ, hχ⟩ := S.exists_cap_equiv x₀
  exact P.nonempty_comap (S.swapSurfaceEquiv x₀).toMonoidHom χ (S.surfaceHomOne_swap x₀)
    (fun j _ => S.swap_strandOne x₀ j) (fun j => (S.swapSurfaceEquiv_loop x₀ _).symm) hχ
    (S.swapSurfaceEquiv x₀).surjective

/-- A second side of the first piece of the exchanged split is one of the second piece. -/
theorem nonempty_sideData_two_of_swap
    (h : Nonempty (Tower.SideData (S.swap.surfaceHomOne (S.swapIncl x₀))
      (S.swap.strandOne (S.swapIncl x₀))
      (fun i : Fin S.swap.num => S.swap.loop (S.swapIncl x₀) (2 * (i : ℕ)))
      (QuotientGroup.mk' (S.swap.circleKernel (S.swapIncl x₀) univ)))) :
    Nonempty (Tower.SideData (S.surfaceHomTwo x₀) (S.strandTwo x₀)
      (fun i : Fin S.num => S.loop x₀ (2 * (i : ℕ) + 1))
      (QuotientGroup.mk' (S.circleKernel x₀ univ))) := by
  obtain ⟨N⟩ := h
  obtain ⟨χ, hχ⟩ := S.exists_cap_equiv x₀
  exact N.nonempty_comap (S.swapSurfaceEquiv x₀).toMonoidHom χ (S.surfaceHomOne_swap x₀)
    (fun j _ => S.swap_strandOne x₀ j) (fun j => (S.swapSurfaceEquiv_loop x₀ _).symm) hχ

omit [PathConnectedSpace S.surface] in
/-- A capped surface injective in the first capped piece of the exchanged split is injective in
the second capped piece. -/
theorem capped_le_two_of_swap
    (h : (S.swap.circleKernel (Set.inclusion inter_subset_left (S.swapIncl x₀)) univ).comap
        (S.swap.surfaceHomOne (S.swapIncl x₀)) ≤ S.swap.circleKernel (S.swapIncl x₀) univ) :
    (S.circleKernel (Set.inclusion inter_subset_right x₀) univ).comap (S.surfaceHomTwo x₀) ≤
      S.circleKernel x₀ univ := by
  intro d hd
  have hmem : S.swap.surfaceHomOne (S.swapIncl x₀) (S.swapSurfaceEquiv x₀ d) ∈
      S.swap.circleKernel (Set.inclusion inter_subset_left (S.swapIncl x₀)) univ := by
    rw [S.swap_circleKernel]
    exact (S.surfaceHomOne_swap x₀ d).symm ▸ hd
  have hk := h (Subgroup.mem_comap.2 hmem)
  rw [← S.map_swap_circleKernel] at hk
  obtain ⟨d', hd', he⟩ := hk
  exact (S.swapSurfaceEquiv x₀).injective he ▸ hd'

end Split

end CyclicSurgery

end
