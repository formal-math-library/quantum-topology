/-
The pushed surface of one piece makes the group of a filling non-cyclic.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Extension.NotCyclic
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Extension.PushedPair

/-!
# The pushed surface and the filling

The labelled surface pushed off the torus is seen from a point of the torus; carried to any base
point on the surface along the surface, its labels still have the stabilisers that the groups of
the sides give.  So a group of the first side that holds the loops of the spine, with a
homomorphism of it and one of the second piece over the relation of the slope, refutes a cyclic
filling; so do groups of both sides that hold the loops of both spines.

## Main definitions

* `CyclicSurgery.Compress.rebaseLabelling`: a labelling seen from another base point.

## Main results

* `CyclicSurgery.Compress.pull_mem_loopsIn`: change of base point inside a set.
* `CyclicSurgery.Split.exists_pushed_labelling_at_torus`: the pushed surface seen from the
  surface.
* `CyclicSurgery.Split.not_isCyclic_filling`: the filling is not cyclic.
* `CyclicSurgery.Split.not_isCyclic_filling_pair`: the same with proper groups of both sides.
-/

open Set Topology Function Canon
open scoped Manifold ContDiff unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open Manifold3.CyclicSurgery (Tower.strandWord)
open CyclicSurgery.Compress

noncomputable section

namespace CyclicSurgery.Compress

variable {M : Type*} [TopologicalSpace M] {x₀ x₁ : M}

/-- A path in a set carries the loops of the set at its end to those at its start. -/
theorem pull_mem_loopsIn {A : Set M} (hx₀ : x₀ ∈ A) (hx₁ : x₁ ∈ A) (s₀ : Path x₀ x₁)
    (hs₀ : ∀ t, s₀ t ∈ A) {γ : FundamentalGroup M x₁} (hγ : γ ∈ loopsIn hx₁) :
    pull (qmk s₀) γ ∈ loopsIn hx₀ := by
  obtain ⟨δ, rfl⟩ := hγ
  induction δ using Quotient.ind with | _ l => ?_
  show FundamentalGroup.fromPath
    (((qmk s₀).trans (qmk (l.map continuous_subtype_val))).trans (qmk s₀).symm) ∈ _
  rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_trans]
  refine fromPath_mem_loopsIn hx₀ _ fun t => range_subset_iff.1 ?_ t
  rw [Path.trans_range, Path.trans_range, Path.symm_range]
  exact union_subset (union_subset (range_subset_iff.2 hs₀)
    (range_subset_iff.2 fun t => (l t).2)) (range_subset_iff.2 hs₀)

/-- A labelling seen from another base point along a class of paths to it. -/
def rebaseLabelling {V : Type*} {act : FundamentalGroup M x₁ → V → V} {U : Set M}
    (q : Path.Homotopic.Quotient x₀ x₁) (L : Labelling act U) :
    Labelling (fun γ => act (pull q.symm γ)) U where
  toFun z hz p := L.toFun z hz (q.symm.trans p)
  map_loop z hz γ p := by
    rw [map_inv, ← L.map_loop z hz (pull q.symm γ) (q.symm.trans p)]
    congr 1
    show q.symm.trans ((FundamentalGroup.toPath γ).trans p) =
      ((q.symm.trans (FundamentalGroup.toPath γ)).trans q.symm.symm).trans (q.symm.trans p)
    simp only [symm_symm', Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc q, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  map_path z w hz hw p η hη := by
    rw [← Path.Homotopic.Quotient.trans_assoc]
    exact L.map_path z w hz hw (q.symm.trans p) η hη

end CyclicSurgery.Compress

namespace CyclicSurgery.Split

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] (S : Split M)
  [PathConnectedSpace S.surface] (x₀ : S.surface) {W : Type} [TopologicalSpace W] {a b : ℤ}
  {j : M → W} {g : Unit → Metric.closedBall (0 : ℂ) 1 × Circle → W} {Ip G : Type} [Group Ip]
  [Group G]

/-- **The pushed surface seen from the surface.** When a group of the first piece holds the
loops of its spine, the surface pushed off the torus is labelled from any base point on the surface
so that the stabilisers on it are conjugate into that group and the one of the label at the torus
lies in what that group and the second piece generate. -/
theorem exists_pushed_labelling_at_torus (hbd : range S.torus ⊆ manifoldBoundary 3 M)
    (h₂ : IsPathConnected S.pieceTwo)
    (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
    (h : Ip →* FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀))
    (hspine : loopsIn (A := S.tubesOne) (x₀ := (x₀ : M)) (Or.inl x₀.2) ≤
      ((S.pieceHomOne x₀).comp h).range) :
    ∃ (E V : Type) (actE : FundamentalGroup M (x₀ : M) → E → E)
      (actV : FundamentalGroup M (x₀ : M) → V → V) (S₀ : Set M) (_ : IsSmoothTwoSidedSurface S₀)
      (_ : S₀ ∩ manifoldBoundary 3 M = ∅) (_ : Labelling actE S₀)
      (Lc : Labelling actV S₀ᶜ) (v₀ : V),
      (∀ v, ∃ e, ∀ γ, actE γ v = v → e⁻¹ * γ * e ∈ ((S.pieceHomOne x₀).comp h).range) ∧
      (∀ γ, actV γ v₀ = v₀ →
        γ ∈ ((S.pieceHomOne x₀).comp h).range ⊔ (S.pieceHomTwo x₀).range) ∧
      ∀ hy : S.outPoint ∈ S₀ᶜ, Lc.toFun S.outPoint hy (S.outPath x₀) = v₀ := by
  have hy : S.outPoint ∈ S.surface := (S.mark (0, 1)).2
  obtain ⟨S₀, hS₀, hS₀b, hy', Lc, Ls, hLc⟩ := S.exists_pushed_labelled hflat
    (isPathConnected_iff_pathConnectedSpace.2 ‹_›) h₂ hy S.outPoint_mem
    (manifoldBoundary_eq_boundary.le (hbd S.outPoint_mem))
  let s₀ : Path (x₀ : M) S.outPoint :=
    (PathConnectedSpace.somePath x₀ (S.mark (0, 1))).map continuous_subtype_val
  have hs₀ : ∀ t, s₀ t ∈ S.surface := fun t => (PathConnectedSpace.somePath x₀ _ t).2
  -- the loops of the spine and of the second piece at that point come from the two sides
  have hJ : (loopsIn (A := S.tubesOne) (.inl hy)).map (pull (S.outPath x₀)) ≤
      ((S.pieceHomOne x₀).comp h).range := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact hspine (pull_mem_loopsIn (A := S.tubesOne) (Or.inl x₀.2) (Or.inl hy) s₀
      (fun t => Or.inl (hs₀ t)) hγ)
  have hP : (loopsIn hy.2).map (pull (S.outPath x₀)) ≤
      (S.pieceHomTwo x₀).range := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact pull_mem_loopsIn x₀.2.2 hy.2 s₀ (fun t => (hs₀ t).2) hγ
  have hback : ∀ γ, pull (S.outPath x₀) (pull (S.outPath x₀).symm γ) = γ := fun γ => by
    simpa [symm_symm'] using pull_symm_pull (S.outPath x₀).symm γ
  refine ⟨_, _, _, _, S₀, hS₀, hS₀b, rebaseLabelling (S.outPath x₀) Ls,
    rebaseLabelling (S.outPath x₀) Lc, Sum.inl (QuotientGroup.mk 1), ?_, ?_, ?_⟩
  · intro v
    obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective v
    refine ⟨pull (S.outPath x₀) e, fun γ hγ => ?_⟩
    have hm := inv_mem (QuotientGroup.eq.1 hγ)
    refine hJ ⟨e⁻¹ * pull (S.outPath x₀).symm γ * e, ?_, ?_⟩
    · simpa only [mul_inv_rev, inv_inv, mul_assoc, smul_eq_mul, SetLike.mem_coe] using hm
    · rw [map_mul, map_mul, map_inv, hback]
  · intro γ hγ
    have hm := inv_mem (QuotientGroup.eq.1 (Sum.inl_injective hγ))
    rw [← hback γ]
    refine sup_le_sup hJ hP ?_
    rw [← Subgroup.map_sup]
    exact ⟨_, by simpa only [mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, smul_eq_mul,
      SetLike.mem_coe] using hm, rfl⟩
  · intro hy''
    show Lc.toFun _ _ ((S.outPath x₀).symm.trans (S.outPath x₀)) = _
    rw [Path.Homotopic.Quotient.symm_trans]
    exact hLc

/-- **The filling is not cyclic.** A group injected into that of the first piece over the surface
and onto which the loops of its spine go, with a homomorphism of it that keeps closed surface
groups and one of the second piece, agreeing on the surface, in a group in which the relation of
the slope holds and two of its values do not commute. -/
theorem not_isCyclic_filling (o : ManifoldOrientation (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) (hbd : range S.torus ⊆ manifoldBoundary 3 M)
    (hab : IsCoprime a b) (hb : b ≠ 0)
    (h₁ : IsPathConnected S.pieceOne) (h₂ : IsPathConnected S.pieceTwo)
    (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
    (hW : Manifold3.IsDehnFilling M (fun _ : Unit => range S.torus)
      (fun _ u => S.torus (u ^ a, u ^ b)) W)
    (hg : Manifold3.IsDehnFillingGluing j g (fun _ : Unit => range S.torus)
      (fun _ u => S.torus (u ^ a, u ^ b)))
    (hD₁ : Injective (S.surfaceHomOne x₀)) (hD₂ : Injective (S.surfaceHomTwo x₀))
    (h : Ip →* FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀))
    (hh : Injective h)
    (hspine : loopsIn (A := S.tubesOne) (x₀ := (x₀ : M)) (Or.inl x₀.2) ≤
      ((S.pieceHomOne x₀).comp h).range)
    (ip : FundamentalGroup S.surface x₀ →* Ip)
    (hip : ∀ d, h (ip d) = S.surfaceHomOne x₀ d) (str : ℕ → Ip)
    (hstr : ∀ i < S.num, h (str i) = S.strandOne x₀ i)
    (fp : Ip →* G)
    (fm : FundamentalGroup S.pieceTwo (Set.inclusion inter_subset_right x₀) →* G)
    (hagree : ∀ d, fp (ip d) = fm (S.surfaceHomTwo x₀ d))
    (hrel : Tower.strandWord (fun i => fp (str i)) (fun i => fm (S.strandTwo x₀ i)) S.num ^
        b.natAbs * fp (ip (S.loop x₀ 0)) ^ (b.sign * a) = 1)
    (hfp : ∀ n, 1 ≤ n → ∀ φ : PresentedGroup {SurfaceWord.orientableWord n} →* Ip,
      Injective φ → Injective (fp.comp φ))
    {x y : Ip} (hxy : fp x * fp y ≠ fp y * fp x) :
    ¬ IsCyclic (FundamentalGroup W (j x₀)) := by
  obtain ⟨E, V, actE, actV, S₀, hS₀, hS₀b, Ls, Lc, v₀, hactE, hactV, hLc⟩ :=
    S.exists_pushed_labelling_at_torus x₀ hbd h₂ hflat h hspine
  exact S.not_isCyclic_filling_of_labelling x₀ o hirr hbd hab hb h₁ h₂ hflat hW hg hD₁ hD₂ h hh ip
    hip str hstr (MonoidHom.id _) injective_id (S.surfaceHomTwo x₀) (fun _ => rfl)
    (S.strandTwo x₀) (fun _ _ => rfl) fp fm hagree hrel hfp (fun hns => (hns surjective_id).elim)
    hxy (fun v => (hactE v).imp fun _ he => Or.inl he) hS₀ hS₀b Ls Lc v₀ hactV hLc

/-- **The filling is not cyclic, both sides proper.** The same with groups injected into those of
both pieces that hold the loops of both spines, whose homomorphisms both keep closed surface
groups. -/
theorem not_isCyclic_filling_pair {Im : Type} [Group Im] (o : ManifoldOrientation (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) (hbd : range S.torus ⊆ manifoldBoundary 3 M)
    (hab : IsCoprime a b) (hb : b ≠ 0)
    (h₁ : IsPathConnected S.pieceOne) (h₂ : IsPathConnected S.pieceTwo)
    (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
    (hW : Manifold3.IsDehnFilling M (fun _ : Unit => range S.torus)
      (fun _ u => S.torus (u ^ a, u ^ b)) W)
    (hg : Manifold3.IsDehnFillingGluing j g (fun _ : Unit => range S.torus)
      (fun _ u => S.torus (u ^ a, u ^ b)))
    (hD₁ : Injective (S.surfaceHomOne x₀)) (hD₂ : Injective (S.surfaceHomTwo x₀))
    (h : Ip →* FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀))
    (hh : Injective h)
    (hspine : loopsIn (A := S.tubesOne) (x₀ := (x₀ : M)) (Or.inl x₀.2) ≤
      ((S.pieceHomOne x₀).comp h).range)
    (ip : FundamentalGroup S.surface x₀ →* Ip)
    (hip : ∀ d, h (ip d) = S.surfaceHomOne x₀ d) (str : ℕ → Ip)
    (hstr : ∀ i < S.num, h (str i) = S.strandOne x₀ i)
    (h' : Im →* FundamentalGroup S.pieceTwo (Set.inclusion inter_subset_right x₀))
    (hh' : Injective h')
    (hspine' : loopsIn (A := S.swap.tubesOne) (x₀ := (x₀ : M))
        (Or.inl (S.swap_surface.ge x₀.2)) ≤ ((S.pieceHomTwo x₀).comp h').range)
    (im : FundamentalGroup S.surface x₀ →* Im)
    (him : ∀ d, h' (im d) = S.surfaceHomTwo x₀ d) (str' : ℕ → Im)
    (hstr' : ∀ i < S.num, h' (str' i) = S.strandTwo x₀ i)
    (fp : Ip →* G) (fm : Im →* G) (hagree : ∀ d, fp (ip d) = fm (im d))
    (hrel : Tower.strandWord (fun i => fp (str i)) (fun i => fm (str' i)) S.num ^
        b.natAbs * fp (ip (S.loop x₀ 0)) ^ (b.sign * a) = 1)
    (hfp : ∀ n, 1 ≤ n → ∀ φ : PresentedGroup {SurfaceWord.orientableWord n} →* Ip,
      Injective φ → Injective (fp.comp φ))
    (hfm : ∀ n, 1 ≤ n → ∀ φ : PresentedGroup {SurfaceWord.orientableWord n} →* Im,
      Injective φ → Injective (fm.comp φ))
    {x y : Ip} (hxy : fp x * fp y ≠ fp y * fp x) :
    ¬ IsCyclic (FundamentalGroup W (j x₀)) := by
  by_cases hsurj : Surjective h'
  · -- then the second side is whole and one copy is enough
    let e := MulEquiv.ofBijective h' ⟨hh', hsurj⟩
    have he : ∀ w, e.symm (h' w) = w := e.symm_apply_apply
    refine S.not_isCyclic_filling x₀ o hirr hbd hab hb h₁ h₂ hflat hW hg hD₁ hD₂ h hh hspine ip hip
      str hstr fp (fm.comp e.symm.toMonoidHom) (fun d => ?_) ?_ hfp hxy
    · show _ = fm (e.symm _)
      rw [hagree, ← him, he]
    · rw [← hrel]
      refine congrArg (· * _) (congrArg (· ^ b.natAbs) ?_)
      exact map_strandWord_of_eq (MonoidHom.id G) S.num (fun _ _ => rfl)
        (fun i hi => show fm (e.symm _) = _ by rw [← hstr' i hi, he])
  have hy : S.outPoint ∈ S.surface := (S.mark (0, 1)).2
  obtain ⟨S₀, hS₀, hS₀b, hy', Lc, Ls, hLc⟩ := S.exists_pushedPair_labelled hflat
    (isPathConnected_iff_pathConnectedSpace.2 ‹_›) hy S.outPoint_mem
    (manifoldBoundary_eq_boundary.le (hbd S.outPoint_mem))
  let s₀ : Path (x₀ : M) S.outPoint :=
    (PathConnectedSpace.somePath x₀ (S.mark (0, 1))).map continuous_subtype_val
  have hs₀ : ∀ t, s₀ t ∈ S.surface := fun t => (PathConnectedSpace.somePath x₀ _ t).2
  -- the loops of the spines at that point come from the two sides
  have hJ : (loopsIn (A := S.tubesOne) (.inl hy)).map (pull (S.outPath x₀)) ≤
      ((S.pieceHomOne x₀).comp h).range := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact hspine (pull_mem_loopsIn (A := S.tubesOne) (Or.inl x₀.2) (Or.inl hy) s₀
      (fun t => Or.inl (hs₀ t)) hγ)
  have hP : (loopsIn (A := S.swap.tubesOne) (.inl (S.swap_surface.ge hy))).map
      (pull (S.outPath x₀)) ≤ ((S.pieceHomTwo x₀).comp h').range := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact hspine' (pull_mem_loopsIn (A := S.swap.tubesOne) (Or.inl (S.swap_surface.ge x₀.2))
      (Or.inl (S.swap_surface.ge hy)) s₀ (fun t => Or.inl (S.swap_surface.ge (hs₀ t))) hγ)
  have hback : ∀ γ, pull (S.outPath x₀) (pull (S.outPath x₀).symm γ) = γ := fun γ => by
    simpa [symm_symm'] using pull_symm_pull (S.outPath x₀).symm γ
  refine S.not_isCyclic_filling_of_labelling x₀ o hirr hbd hab hb h₁ h₂ hflat hW hg hD₁ hD₂ h hh ip
    hip str hstr h' hh' im him str' hstr' fp fm hagree hrel hfp (fun _ => hfm)
    hxy ?_ hS₀ hS₀b (rebaseLabelling (S.outPath x₀) Ls) (rebaseLabelling (S.outPath x₀) Lc)
    (Sum.inl (QuotientGroup.mk 1)) ?_ ?_
  · rintro (v | v) <;> obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective v
    · refine ⟨pull (S.outPath x₀) e, Or.inl fun γ hγ => ?_⟩
      have hm := inv_mem (QuotientGroup.eq.1 (Sum.inl_injective hγ))
      refine hJ ⟨e⁻¹ * pull (S.outPath x₀).symm γ * e, ?_, ?_⟩
      · simpa only [mul_inv_rev, inv_inv, mul_assoc, smul_eq_mul, SetLike.mem_coe] using hm
      · rw [map_mul, map_mul, map_inv, hback]
    · refine ⟨pull (S.outPath x₀) e, Or.inr ⟨hsurj, fun γ hγ => ?_⟩⟩
      have hm := inv_mem (QuotientGroup.eq.1 (Sum.inr_injective hγ))
      refine hP ⟨e⁻¹ * pull (S.outPath x₀).symm γ * e, ?_, ?_⟩
      · simpa only [mul_inv_rev, inv_inv, mul_assoc, smul_eq_mul, SetLike.mem_coe] using hm
      · rw [map_mul, map_mul, map_inv, hback]
  · intro γ hγ
    have hm := inv_mem (QuotientGroup.eq.1 (Sum.inl_injective hγ))
    rw [← hback γ]
    refine sup_le_sup hJ hP ?_
    rw [← Subgroup.map_sup]
    exact ⟨_, by simpa only [mul_inv_rev, inv_inv, inv_one, mul_one, one_mul, smul_eq_mul,
      SetLike.mem_coe] using hm, rfl⟩
  · intro hy''
    show Lc.toFun _ _ ((S.outPath x₀).symm.trans (S.outPath x₀)) = _
    rw [Path.Homotopic.Quotient.symm_trans]
    exact hLc

end CyclicSurgery.Split

end
