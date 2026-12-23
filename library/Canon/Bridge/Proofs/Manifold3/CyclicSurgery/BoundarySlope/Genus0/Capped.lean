/-
A planar split whose filling along the circles has a cyclic group has a simply connected capped
side.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Presentation.PairGenerators
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.TowerFrame.Filling
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.Defs
import Canon.Lemmas.GroupTheory.PushoutCentre
import Canon.Lemmas.Surface.TypeGenus
import Mathlib.Algebra.Category.Grp.Basic

/-!
# A capped side of a planar split

When the surface of a split is planar its capped group is trivial, so the group of the filling
along the circles maps onto the free product of the groups of the two capped pieces.  If it is
cyclic one of them is trivial.

## Main results

* `CyclicSurgery.subsingleton_or_subsingleton_of_commute`
* `CyclicSurgery.Split.circleKernel_univ_eq_top`: the capped surface.
* `CyclicSurgery.Split.exists_capped_eq_top`: one of the capped pieces.
-/

open Set Topology Monoid FundamentalGroup

noncomputable section

namespace CyclicSurgery

/-- A free product in which the factors commute has a trivial factor. -/
theorem subsingleton_or_subsingleton_of_commute {A B : Type} [Group A] [Group B]
    (h : ∀ (x : A) (y : B), Coprod.inl x * Coprod.inr y = Coprod.inr y * Coprod.inl x) :
    Subsingleton A ∨ Subsingleton B := by
  by_contra hne
  rw [not_or, not_subsingleton_iff_nontrivial, not_subsingleton_iff_nontrivial] at hne
  obtain ⟨x, hx⟩ := @exists_ne A hne.1 1
  obtain ⟨y, hy⟩ := @exists_ne B hne.2 1
  let F : Bool → GrpCat.{0} := fun i => bif i then GrpCat.of A else GrpCat.of B
  let φ : ∀ i, PUnit.{1} →* F i := fun _ => 1
  have hφ : ∀ i, Function.Injective (φ i) := fun i _ _ _ => rfl
  let f : Coprod A B →* PushoutI φ :=
    Coprod.lift (PushoutI.of (φ := φ) true : A →* _) (PushoutI.of (φ := φ) false : B →* _)
  have hxy := congrArg f (h x y)
  rw [← mul_inv_eq_one] at hxy
  refine PushoutI.listProd_ne_one hφ
    (L := [⟨true, x⟩, ⟨false, y⟩, ⟨true, x⁻¹⟩, ⟨false, y⁻¹⟩]) (by simp) ?_ ?_ ?_
  · intro l hl
    rw [show (φ l.1).range = ⊥ from MonoidHom.range_one]
    fin_cases hl
    exacts [hx, hy, inv_ne_one.2 hx, inv_ne_one.2 hy]
  · simp
  · simpa [f, mul_assoc] using hxy

namespace Split

variable {M : Type} [TopologicalSpace M] [CompactSpace M] (S : Split M)
  (hor : Canon.IsOrientableManifold 3 M) (hbd : range S.torus = TopManifold.boundary 3 M)
  (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
  [PathConnectedSpace S.surface] (x₀ : S.surface)
  (hplanar : Surface.IsOfType S.surface 0 (2 * S.num) 0)

include hor hbd hflat hplanar in
/-- The circles of a planar surface generate its group normally. -/
theorem circleKernel_univ_eq_top : S.circleKernel x₀ univ = ⊤ := by
  obtain ⟨g, hg, hgen⟩ := S.exists_pairGenerators hor hbd
    (isPathConnected_iff_pathConnectedSpace.2 ‹_›) hflat
  obtain rfl : g = 0 := hg.genus_unique hplanar
  obtain ⟨θ₀, θ, -, -, -, htop, -⟩ := hgen 0 x₀
  rw [← htop, right_eq_sup]
  rintro _ ⟨w, rfl⟩
  rw [show w = 1 from Subsingleton.elim _ _, map_one]
  exact one_mem _

include hor hbd hflat hplanar in
/-- **A capped side.** When the filling of a planar split along its circles has a cyclic group,
the circles normally generate the group of one of the pieces. -/
theorem exists_capped_eq_top (h₁ : IsPathConnected S.pieceOne) (h₂ : IsPathConnected S.pieceTwo)
    {W : Type} [TopologicalSpace W]
    (hW : Manifold3.IsDehnFilling M (fun _ : Unit => range S.torus)
      (fun _ u => S.torus (u, 1)) W)
    (hcyc : ∀ w : W, IsCyclic (FundamentalGroup W w)) :
    S.circleKernel (Set.inclusion inter_subset_left x₀ : S.pieceOne) univ = ⊤ ∨
      S.circleKernel (Set.inclusion inter_subset_right x₀ : S.pieceTwo) univ = ⊤ := by
  have hM : TopManifold.IsTopologicalManifold 3 M :=
    TopManifold.IsTopologicalManifold.ofOther hor.1
  have : PathConnectedSpace M := pathConnectedSpace_iff_univ.2
    (S.union_eq_univ ▸ h₁.union h₂ ⟨x₀, x₀.2⟩)
  set Kp := S.circleKernel (Set.inclusion inter_subset_left x₀ : S.pieceOne) univ
  set Km := S.circleKernel (Set.inclusion inter_subset_right x₀ : S.pieceTwo) univ
  let fp := (Coprod.inl : _ →* Coprod (_ ⧸ Kp) (_ ⧸ Km)).comp (QuotientGroup.mk' Kp)
  let fm := (Coprod.inr : _ →* Coprod (_ ⧸ Kp) (_ ⧸ Km)).comp (QuotientGroup.mk' Km)
  have hK := S.circleKernel_univ_eq_top hor hbd hflat x₀ hplanar
  have hp : ∀ d, fp (S.surfaceHomOne x₀ d) = 1 := fun d => by
    have hd : S.surfaceHomOne x₀ d ∈ Kp :=
      S.map_circleKernel_le_of_subset inter_subset_left x₀ univ ⟨d, hK ▸ Subgroup.mem_top d, rfl⟩
    show Coprod.inl (QuotientGroup.mk (S.surfaceHomOne x₀ d)) = 1
    rw [(QuotientGroup.eq_one_iff _).2 hd, map_one]
  have hm : ∀ d, fm (S.surfaceHomTwo x₀ d) = 1 := fun d => by
    have hd : S.surfaceHomTwo x₀ d ∈ Km :=
      S.map_circleKernel_le_of_subset inter_subset_right x₀ univ ⟨d, hK ▸ Subgroup.mem_top d, rfl⟩
    show Coprod.inr (QuotientGroup.mk (S.surfaceHomTwo x₀ d)) = 1
    rw [(QuotientGroup.eq_one_iff _).2 hd, map_one]
  obtain ⟨ψ, hψp, hψm⟩ := S.exists_hom_manifold x₀ hM h₁ h₂ hflat fp fm
    fun d => (hp d).trans (hm d).symm
  have hper : ψ (S.periodHom x₀ (.ofAdd (1, 0))) = 1 := by
    rw [← S.periodHom_fst x₀ inter_subset_left]
    exact (DFunLike.congr_fun hψp _).trans (hp _)
  have hkill : Canon.KillsLoopsThrough ψ
      ⟨fun u => S.torus (u ^ (1 : ℤ), u ^ (0 : ℤ)), by fun_prop⟩ :=
    S.killsLoopsThrough_slope x₀ hper _ fun _ => rfl
  have hW' : Manifold3.IsDehnFilling M (fun _ : Unit => range S.torus)
      (fun _ u => S.torus (u ^ (1 : ℤ), u ^ (0 : ℤ))) W := by
    simpa using hW
  obtain ⟨-, -, j, g, hg⟩ := id hW'
  obtain ⟨Φ, hΦ⟩ := exists_hom_of_killsLoopsThrough S.torus
    (S.isOpenEmbedding_collar.isEmbedding.comp (isEmbedding_prodMkLeft 0)) (isCoprime_one_left)
    hW' hg (x₀ : M) ψ hkill
  have := hcyc (j (x₀ : M))
  have hcomm : ∀ z z', ψ z * ψ z' = ψ z' * ψ z := fun z z' => by
    rw [← hΦ, MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_mul Φ, ← map_mul Φ,
      (IsCyclic.commGroup (α := FundamentalGroup W (j (x₀ : M)))).mul_comm]
  rcases subsingleton_or_subsingleton_of_commute
    (A := FundamentalGroup S.pieceOne _ ⧸ Kp) (B := FundamentalGroup S.pieceTwo _ ⧸ Km)
    fun x y => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
      have h := hcomm (S.pieceHomOne x₀ x) (S.pieceHomTwo x₀ y)
      rwa [← MonoidHom.comp_apply ψ, ← MonoidHom.comp_apply ψ, hψp, hψm] at h with h | h
  · exact Or.inl (QuotientGroup.subsingleton_iff.1 h)
  · exact Or.inr (QuotientGroup.subsingleton_iff.1 h)

end Split

end CyclicSurgery

end
