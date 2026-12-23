/-
The sides of a split bound the distance of two slopes with cyclic fillings.
-/
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Manifold.SmoothOrientation.Basic
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Assembly.BandSideNotCyclic
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Assembly.SlopeClass
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.Defs
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.Swap
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Presentation.CirclesBoundary
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Presentation.PairGenerators
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.TowerFrame.BandExists
import Canon.Lemmas.GroupTheory.TreeSpelling.SurfaceGroup

/-!
# The case of a split of positive genus

Let each piece of a split, in either order, be a band side or take the capped surface injectively
and supply a second side.  If neither piece is a band side, the filling along the circles takes
the capped surface injectively, so its group is not cyclic.  A band side with either kind of side
across makes the group of a filling at distance at least two not cyclic, and one on the second
piece is one on the first piece of the exchanged split, whose fillings are the same.

## Main results

* `CyclicSurgery.Split.swap_filling`: a filling in the exchanged split.
* `CyclicSurgery.Split.natAbs_le_one_of_sides`: the distance is at most one.
-/

open Set Function Topology Real Canon
open scoped Manifold ContDiff
open Manifold3.CyclicSurgery (Tower.BandData Tower.SideData)
open TreeSpelling (IsLocallyIndicable isLocallyIndicable_orientableWord)

noncomputable section

namespace CyclicSurgery.Split

section

variable {M : Type*} [TopologicalSpace M] (S : Split M)

/-- A filling along a straight circle is one along the same circle in the exchanged split. -/
theorem swap_filling {W : Type*} [TopologicalSpace W] {a b : ℤ} (hab : IsCoprime a b)
    (hW : Manifold3.IsDehnFilling M (fun _ : Unit => range S.torus)
      (fun _ u => S.torus (u ^ a, u ^ b)) W) :
    Manifold3.IsDehnFilling M (fun _ : Unit => range S.swap.torus)
      (fun _ u => S.swap.torus (u ^ a, u ^ b)) W := by
  let δ : C(Circle, Circle × Circle) :=
    ⟨fun u => (u ^ a, u ^ b * Circle.exp (-(π / S.num))), by fun_prop⟩
  refine Manifold3.IsDehnFilling.monomial_of_homotopic (δ := δ)
    (S.swap.isOpenEmbedding_collar.isEmbedding.comp (isEmbedding_prodMkLeft 0)) hab (Or.inl ⟨{
      toFun := fun p => (p.2 ^ a, p.2 ^ b * Circle.exp (-((1 - (p.1 : ℝ)) * (π / S.num))))
      continuous_toFun := by fun_prop
      map_zero_left := fun u => by simp [δ]
      map_one_left := fun u => by simp }⟩) ?_
  rw [range_swap_torus]
  convert hW using 3 with i u
  show S.torus ((δ u).1, (δ u).2 * Circle.exp (π / S.num)) = _
  simp [δ, mul_assoc]

variable [PathConnectedSpace S.surface] (x₀ : S.surface)

omit [PathConnectedSpace S.surface] in
/-- A surface injective in the manifold is injective in its two pieces. -/
theorem injective_surfaceHom
    (hinj : Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.surface, M)) x₀)) :
    Injective (S.surfaceHomOne x₀) ∧ Injective (S.surfaceHomTwo x₀) :=
  have e₁ : ∀ d, S.pieceHomOne x₀ (S.surfaceHomOne x₀ d) =
      FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.surface, M)) x₀ d :=
    fun d => by induction d using Quotient.ind with | _ p => rfl
  have e₂ : ∀ d, S.pieceHomTwo x₀ (S.surfaceHomTwo x₀ d) =
      FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.surface, M)) x₀ d :=
    fun d => by induction d using Quotient.ind with | _ p => rfl
  ⟨fun d d' h => hinj (by rw [← e₁, ← e₁, h]), fun d d' h => hinj (by rw [← e₂, ← e₂, h])⟩

end

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] (S : Split M)
  [PathConnectedSpace S.surface] (x₀ : S.surface)

omit [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] in
/-- The group of a capped surface of positive genus is locally indicable and not cyclic. -/
theorem capped_group (hor : Canon.IsOrientableManifold 3 M)
    (hbd : range S.torus = TopManifold.boundary 3 M)
    (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
    (hgenus : ¬ Surface.IsOfType S.surface 0 (2 * S.num) 0) :
    IsLocallyIndicable (FundamentalGroup S.surface x₀ ⧸ S.circleKernel x₀ univ) ∧
      ¬ IsCyclic (FundamentalGroup S.surface x₀ ⧸ S.circleKernel x₀ univ) := by
  obtain ⟨g, hg, hgen⟩ := S.exists_pairGenerators hor hbd
    (isPathConnected_iff_pathConnectedSpace.2 ‹_›) hflat
  have hg1 : 1 ≤ g := Nat.one_le_iff_ne_zero.2 fun h => hgenus (h ▸ hg)
  obtain ⟨θ₀, -, -, -, hcomap, hsup, -⟩ := hgen 0 x₀
  let K := S.circleKernel x₀ univ
  let φ : (FreeGroup (Fin g × Fin 2) ⧸ Subgroup.normalClosure
      ({Port.SurfaceWord.orientableWord g} : Set (FreeGroup (Fin g × Fin 2)))) →*
      FundamentalGroup S.surface x₀ ⧸ K :=
    QuotientGroup.map _ K (θ₀.comp (FreeGroup.map Sum.inl)) hcomap.ge
  have hφ : Bijective φ := by
    refine ⟨(injective_iff_map_eq_one φ).2 fun c hc => ?_, fun q => ?_⟩
    · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
      exact (QuotientGroup.eq_one_iff x).2
        (hcomap ▸ Subgroup.mem_comap.2 ((QuotientGroup.eq_one_iff _).1 hc))
    · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨y, ⟨w, rfl⟩, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_right.1
        (hsup ▸ Subgroup.mem_top x)
      exact ⟨QuotientGroup.mk w,
        (QuotientGroup.mk_mul_of_mem _ hk).symm⟩
  exact ⟨(isLocallyIndicable_orientableWord g).of_injective (MulEquiv.ofBijective φ hφ).symm
      (MulEquiv.ofBijective φ hφ).symm.injective,
    not_isCyclic_quotient_of_comap_eq hg1 K _ hcomap⟩

variable (Setting : Split M → Prop)
  (hside : ∀ (Q : Split M) [PathConnectedSpace Q.surface] (y₀ : Q.surface), Setting Q →
    Nonempty (Tower.BandData (Q.surfaceHomOne y₀) (Q.strandOne y₀)
        (fun i : Fin Q.num => Q.loop y₀ (2 * (i : ℕ)))
        (QuotientGroup.mk' (Q.circleKernel y₀ univ))) ∨
      (Nonempty (Tower.SideData (Q.surfaceHomOne y₀) (Q.strandOne y₀)
          (fun i : Fin Q.num => Q.loop y₀ (2 * (i : ℕ)))
          (QuotientGroup.mk' (Q.circleKernel y₀ univ))) ∧
        (Q.circleKernel (Set.inclusion inter_subset_left y₀) univ).comap (Q.surfaceHomOne y₀) ≤
          Q.circleKernel y₀ univ))
  (hswapBand : ∀ (Q : Split M) [PathConnectedSpace Q.surface] (y₀ : Q.surface),
    Nonempty (Tower.BandData (Q.swap.surfaceHomOne (Q.swapIncl y₀))
        (Q.swap.strandOne (Q.swapIncl y₀))
        (fun i : Fin Q.swap.num => Q.swap.loop (Q.swapIncl y₀) (2 * (i : ℕ)))
        (QuotientGroup.mk' (Q.swap.circleKernel (Q.swapIncl y₀) univ))) →
      Nonempty (Tower.BandData (Q.surfaceHomTwo y₀) (Q.strandTwo y₀)
        (fun i : Fin Q.num => Q.loop y₀ (2 * (i : ℕ) + 1))
        (QuotientGroup.mk' (Q.circleKernel y₀ univ))))
  (hswapSide : ∀ (Q : Split M) [PathConnectedSpace Q.surface] (y₀ : Q.surface),
    Nonempty (Tower.SideData (Q.swap.surfaceHomOne (Q.swapIncl y₀))
        (Q.swap.strandOne (Q.swapIncl y₀))
        (fun i : Fin Q.swap.num => Q.swap.loop (Q.swapIncl y₀) (2 * (i : ℕ)))
        (QuotientGroup.mk' (Q.swap.circleKernel (Q.swapIncl y₀) univ))) →
      Nonempty (Tower.SideData (Q.surfaceHomTwo y₀) (Q.strandTwo y₀)
        (fun i : Fin Q.num => Q.loop y₀ (2 * (i : ℕ) + 1))
        (QuotientGroup.mk' (Q.circleKernel y₀ univ))))
  (hswapCapped : ∀ (Q : Split M) [PathConnectedSpace Q.surface] (y₀ : Q.surface),
    (Q.swap.circleKernel (Set.inclusion inter_subset_left (Q.swapIncl y₀)) univ).comap
        (Q.swap.surfaceHomOne (Q.swapIncl y₀)) ≤ Q.swap.circleKernel (Q.swapIncl y₀) univ →
      (Q.circleKernel (Set.inclusion inter_subset_right y₀) univ).comap (Q.surfaceHomTwo y₀) ≤
        Q.circleKernel y₀ univ)
  (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : Manifold3.IsIrreducible M)
  (hbd : range S.torus = TopManifold.boundary 3 M) {a b : ℤ} (hab : IsCoprime a b)
  (h₁ : IsPathConnected S.pieceOne) (h₂ : IsPathConnected S.pieceTwo)
  (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
  (hinj : Injective
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.surface, M)) x₀))
  (hgenus : ¬ Surface.IsOfType S.surface 0 (2 * S.num) 0)

include hside hswapBand hswapSide hM hirr hbd hab h₁ h₂ hflat hinj hgenus in
/-- **A band side bounds the distance.** With a band side on the first piece and either kind of
side on the second the group of a filling at distance at least two is not cyclic. -/
theorem not_isCyclic_of_band (hset : Setting S.swap)
    (P : Tower.BandData (S.surfaceHomOne x₀) (S.strandOne x₀)
      (fun i : Fin S.num => S.loop x₀ (2 * (i : ℕ)))
      (QuotientGroup.mk' (S.circleKernel x₀ univ)))
    {W : Type} [TopologicalSpace W]
    (hW : Manifold3.IsDehnFilling M (fun _ : Unit => range S.torus)
      (fun _ u => S.torus (u ^ a, u ^ b)) W)
    (hb : 2 ≤ b.natAbs) : ∃ x : W, ¬ IsCyclic (FundamentalGroup W x) := by
  obtain ⟨o⟩ := hM
  have : PathConnectedSpace M := pathConnectedSpace_iff_univ.2
    (S.union_eq_univ ▸ h₁.union h₂ ⟨x₀, x₀.2⟩)
  have hbd' : range S.torus ⊆ manifoldBoundary 3 M := 
    (hbd.trans (TopManifold.boundary_eq_modelBoundary.trans manifoldBoundary_eq_boundary.symm)).le
  obtain ⟨hD₁, hD₂⟩ := S.injective_surfaceHom x₀ hinj
  obtain ⟨j, g, hg⟩ := hW.2.2
  refine ⟨j x₀, ?_⟩
  have hprod := S.prod_loop_mem_commutator
    (Bridge.isOrientableManifold_of_isOrientableB_halfSpace ⟨o⟩) hbd hflat x₀
  rcases hside S.swap (S.swapIncl x₀) hset with hQ | ⟨hN, -⟩
  · obtain ⟨Q⟩ := hswapBand S x₀ hQ
    exact S.not_isCyclic_filling_of_bandSides x₀ o.toOther hirr hbd' hab hb h₁ h₂ hflat hW hg hD₁
      hD₂ hprod
      (QuotientGroup.ker_mk' _)
      (S.capped_group x₀ (Bridge.isOrientableManifold_of_isOrientableB_halfSpace ⟨o⟩) hbd hflat
        hgenus).1 P Q
  · obtain ⟨N⟩ := hswapSide S x₀ hN
    exact S.not_isCyclic_filling_of_bandSide x₀ o.toOther hirr hbd' hab hb h₁ h₂ hflat hW hg hD₁
      hD₂ hprod
      (QuotientGroup.ker_mk' _) P N

include hside hswapBand hswapSide hswapCapped hM hirr hbd hab h₁ h₂ hflat hinj hgenus in
/-- **The case of positive genus.** A split whose exchanged splits keep a setting that makes each
first piece a band side or a second side bounds the distance of two slopes with cyclic fillings,
the first that of the circles. -/
theorem natAbs_le_one_of_sides (hset : ∀ Q, Setting Q → Setting Q.swap) (hS : Setting S)
    {W₁ W₂ : Type} [TopologicalSpace W₁] [TopologicalSpace W₂]
    (hW₁ : Manifold3.IsDehnFilling M (fun _ : Unit => range S.torus)
      (fun _ u => S.torus (u, 1)) W₁)
    (hW₂ : Manifold3.IsDehnFilling M (fun _ : Unit => range S.torus)
      (fun _ u => S.torus (u ^ a, u ^ b)) W₂)
    (hc₁ : ∀ x : W₁, IsCyclic (FundamentalGroup W₁ x))
    (hc₂ : ∀ x : W₂, IsCyclic (FundamentalGroup W₂ x)) : b.natAbs ≤ 1 := by
  by_contra! hb
  rcases hside S x₀ hS with ⟨⟨P⟩⟩ | ⟨-, hC₁⟩
  · obtain ⟨x, hx⟩ := S.not_isCyclic_of_band x₀ Setting hside hswapBand hswapSide hM hirr hbd hab
      h₁ h₂ hflat hinj hgenus (hset _ hS) P hW₂ hb
    exact hx (hc₂ x)
  rcases hside S.swap (S.swapIncl x₀) (hset _ hS) with ⟨⟨P⟩⟩ | ⟨-, hC₂'⟩
  · -- the band is on the second piece
    have hbd' : range S.swap.torus = TopManifold.boundary 3 M := S.range_swap_torus.trans hbd
    have hflat' := S.swap_flat hflat
    have hinj' : Injective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(S.swap.surface, M)) (S.swapIncl x₀)) :=
      S.injective_swap_surface x₀ hinj
    obtain ⟨x, hx⟩ := S.swap.not_isCyclic_of_band (S.swapIncl x₀) Setting hside hswapBand hswapSide
      hM hirr hbd' hab h₂ h₁ hflat' hinj' (S.swap_surface.symm ▸ hgenus) (hset _ (hset _ hS)) P
      (S.swap_filling hab hW₂) hb
    exact hx (hc₂ x)
  -- neither piece is a band side
  have hC₂ := hswapCapped S x₀ hC₂'
  obtain ⟨-, hnc⟩ := S.capped_group x₀ (Bridge.isOrientableManifold_of_isOrientableB_halfSpace hM)
    hbd hflat hgenus
  have hW₁' : Manifold3.IsDehnFilling M (fun _ : Unit => range S.torus)
      (fun _ u => S.torus (u ^ (1 : ℤ), u ^ (0 : ℤ))) W₁ := by simpa using hW₁
  obtain ⟨j, g, hg⟩ := hW₁'.2.2
  obtain ⟨d, hd, hd'⟩ := S.exists_mem_capped_of_isCyclic x₀ hW₁.1 h₁ h₂ hflat S.torus
    (S.isOpenEmbedding_collar.isEmbedding.comp (isEmbedding_prodMkLeft 0))
    (isCoprime_one_left (x := (0 : ℤ))) (ContinuousMap.id _)
    (by
      refine ⟨ContinuousMap.Homotopy.refl _ |>.cast rfl (ContinuousMap.ext fun u => ?_)⟩
      show S.torus (u ^ (1 : ℤ), u ^ (0 : ℤ)) = S.circle 0 u
      simp [circle])
    hW₁' hg (hc₁ _) hnc
  rcases hd' with h | h
  · refine hd (hC₁ (Subgroup.mem_comap.2 (Subgroup.normalClosure_le_normal ?_ h)))
    rintro _ ⟨k, hk, rfl⟩
    exact S.map_circleKernel_le_of_subset inter_subset_left x₀ univ ⟨k, hk, rfl⟩
  · refine hd (hC₂ (Subgroup.mem_comap.2 (Subgroup.normalClosure_le_normal ?_ h)))
    rintro _ ⟨k, hk, rfl⟩
    exact S.map_circleKernel_le_of_subset inter_subset_right x₀ univ ⟨k, hk, rfl⟩

end CyclicSurgery.Split

end
