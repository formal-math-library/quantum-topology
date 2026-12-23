/-
Every picture of a planar arc diagram has a wiring diagram.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.HoleCylinder
import Canon.Lemmas.BarNatan.ArcDrawing.Unique.StrandArc

/-!
# The wiring diagram of a picture

The strands of a picture join its marked points in pairs, and finitely many of them are closed.

## Main results

* `RefinedNotions.ArcPicture.exists_isPictureOf`: the wiring diagram of a picture.
-/

open Set Metric BarNatan Underlying ComparisonTheorems.WehrliEmbedded

namespace RefinedNotions.ArcPicture

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ} (P : ArcPicture ks p)

/-- Different marked points are different points of the plane. -/
theorem point_injective : Function.Injective P.point := by
  have key (q y) : P.point (Sum.inl q) ≠ P.point (Sum.inr y) := fun h => by
    have h1 : ‖P.point (Sum.inl q)‖ = 1 :=
      mem_sphere_zero_iff_norm.1 (P.strands_inter_sphere.symm.subset (mem_range_self q)).2
    have h2 : ‖(2 * markedPoint (ks y.1) y.2 : ℂ)‖ ≤ 3 := by
      rw [norm_mul, norm_markedPoint, RCLike.norm_ofNat]
      norm_num
    exact (P.norm_hole_lt_one y.1 h2).ne ((congrArg norm h).symm.trans h1)
  rintro (q | y) (q' | y') h
  · exact congrArg _ (P.strictMono_arg.injective (congrArg Complex.arg h))
  · exact (key q y' h).elim
  · exact (key q' y h.symm).elim
  · exact congrArg _ (P.point_inr_injective h)

/-- **Every picture has a wiring diagram.** -/
theorem exists_isPictureOf : ∃ D : ArcDiagram (Fin d) ks k, P.IsPictureOf D := by
  have := isCompact_iff_compactSpace.1 P.isCompact_strands
  have hE := P.isCurveWithEnds_strands
  -- the strand of a marked point has two marked points
  have h1 (x : ArcEnd (Fin d) ks k) : ∃ y ≠ x, ∀ z,
      P.point z ∈ connectedComponentIn P.strands (P.point x) ↔ z = x ∨ z = y := by
    have hx := P.point_mem x
    rcases hE.isArc_or_isJordanCurve ⟨P.point x, hx⟩ with ⟨a, b, hab, hends⟩ | ⟨-, hd⟩
    · obtain ⟨u, hu⟩ : a.1 ∈ range P.point := (hends.ge (Or.inl rfl)).2
      obtain ⟨v, hv⟩ : b.1 ∈ range P.point := (hends.ge (Or.inr rfl)).2
      have hmem (z) : P.point z ∈ connectedComponentIn P.strands (P.point x) ↔ z = u ∨ z = v := by
        rw [connectedComponentIn_eq_image hx]
        constructor
        · rintro ⟨w, hw, h⟩
          refine (hends.le ⟨hw, z, h.symm⟩).imp (fun h' => ?_) fun h' => ?_
          · exact P.point_injective (h.symm.trans ((congrArg Subtype.val h').trans hu.symm))
          · exact P.point_injective (h.symm.trans ((congrArg Subtype.val h').trans hv.symm))
        · rintro (rfl | rfl)
          exacts [⟨a, (hends.ge (Or.inl rfl)).1, hu.symm⟩, ⟨b, (hends.ge (Or.inr rfl)).1, hv.symm⟩]
      have huv : u ≠ v := fun h => hab.ne (Subtype.ext (hu.symm.trans ((congrArg _ h).trans hv)))
      rcases (hmem x).1 (mem_connectedComponentIn hx) with rfl | rfl
      exacts [⟨v, huv.symm, hmem⟩, ⟨u, huv, fun z => (hmem z).trans or_comm⟩]
    · exact absurd ⟨x, rfl⟩ (disjoint_left.1 hd mem_connectedComponent)
  choose π hπ hπ' using h1
  have h2 (x) : π (π x) = x := by
    have h := hπ' (π x) x
    rw [← connectedComponentIn_eq ((hπ' x (π x)).2 (Or.inr rfl))] at h
    exact ((h.1 (mem_connectedComponentIn (P.point_mem x))).resolve_left (hπ x).symm).symm
  -- there are finitely many strands
  have h3 : (connectedComponentIn P.strands '' P.strands).Finite := by
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
      (connectedComponent : P.strands → Set P.strands) hE.isOpen_connectedComponent
      fun x _ => mem_iUnion.2 ⟨x, mem_connectedComponent⟩
    refine (s.finite_toSet.image fun x => Subtype.val '' connectedComponent x).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hs (mem_univ (⟨x, hx⟩ : P.strands)))
    exact ⟨y, hy, by dsimp only; rw [connectedComponentIn_eq_image hx, connectedComponent_eq hxy]⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, {K ∈ connectedComponentIn P.strands '' P.strands |
      ∀ x, P.point x ∉ K}.encard = n := ⟨_, (h3.subset (sep_subset _ _)).encard_eq_coe⟩
  exact ⟨⟨π, h2, hπ, n⟩, hπ', hn⟩

end RefinedNotions.ArcPicture
