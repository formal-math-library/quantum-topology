import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Knot.OpenTube
import Canon.Lemmas.Manifold3.DehnFillingManifold
import Canon.Lemmas.Topology.SolidTorusExtension
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CollarAbsorption

/-!
# The open tubes of a Dehn filling

In a Dehn filling of a compact 3-manifold each solid torus goes on through a collar of the torus
along which it is attached to an open tube in the interior of the filling. Pushing the tubes
outwards shows that the interior of the manifold that is filled is the interior of the filling
with the cores of the tubes removed.

## Main results

* `Knot.OpenTube.nonempty_homeomorph_compl_cores`: finitely many disjoint tubes may be pushed
  outwards together.
* `Manifold3.IsDehnFillingGluing.exists_openTubes_collar`: the tubes of a gluing along a collar.
* `Manifold3.IsDehnFilling.exists_openTubes`: the tubes of a filling, and the complement of their
  cores.
-/

noncomputable section

open Set Metric Topology Module

namespace Knot.OpenTube

/-- The complement of the cores of finitely many disjoint open tubes in a Hausdorff space is
homeomorphic to the complement of their closed unit tubes. -/
theorem nonempty_homeomorph_compl_cores {κ M : Type*} [Finite κ] [TopologicalSpace M] [T2Space M]
    {σ : κ → Circle × ℂ → M} (hσ : ∀ i, IsOpenEmbedding (σ i))
    (hd : Pairwise fun i k => Disjoint (range (σ i)) (range (σ k))) :
    Nonempty (↥(⋃ i, σ i '' {p | p.2 = 0})ᶜ ≃ₜ ↥(⋃ i, σ i '' {p | ‖p.2‖ ≤ 1})ᶜ) := by
  classical
  let B : Finset κ → κ → Set M := fun s i =>
    σ i '' if i ∈ s then {p | ‖p.2‖ ≤ 1} else {p | p.2 = 0}
  have hB : ∀ s i, IsClosed (B s i) := fun s i => by
    simp only [B]
    split_ifs
    · exact isClosed_image_closedTube (hσ i).continuous 1
    · rw [show {p : Circle × ℂ | p.2 = 0} = univ ×ˢ {0} by ext p; simp]
      exact ((isCompact_univ.prod isCompact_singleton).image (hσ i).continuous).isClosed
  suffices key : ∀ s : Finset κ, Nonempty (↥(⋃ i, σ i '' {p | p.2 = 0})ᶜ ≃ₜ ↥(⋃ i, B s i)ᶜ) by
    have := Fintype.ofFinite κ
    obtain ⟨e⟩ := key Finset.univ
    exact ⟨e.trans (Homeomorph.setCongr (by simp [B]))⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Homeomorph.setCongr (by simp [B])⟩
  | @insert k s hk ih =>
    obtain ⟨e⟩ := ih
    let R : Set M := ⋃ i : {i // i ≠ k}, B s i
    have hR : IsClosed R := isClosed_iUnion_of_finite fun i => hB s i
    have hσR : ∀ p, σ k p ∈ Rᶜ := by
      intro p hp
      obtain ⟨⟨i, hik⟩, hi⟩ := mem_iUnion.1 hp
      exact Set.disjoint_left.1 (hd hik) (image_subset_range _ _ hi) ⟨p, rfl⟩
    have hν : IsOpenEmbedding (codRestrict (σ k) Rᶜ hσR) :=
      IsOpenEmbedding.of_comp _ hR.isOpen_compl.isOpenEmbedding_subtypeVal (hσ k)
    have hval : ∀ A, Subtype.val '' (codRestrict (σ k) Rᶜ hσR '' A)ᶜ = (R ∪ σ k '' A)ᶜ := by
      intro A
      ext x
      constructor
      · rintro ⟨⟨y, hy⟩, hyA, rfl⟩ (hy' | ⟨p, hp, hpy⟩)
        · exact hy hy'
        · exact hyA ⟨p, hp, Subtype.ext hpy⟩
      · intro hx
        refine ⟨⟨x, fun h => hx (Or.inl h)⟩, ?_, rfl⟩
        rintro ⟨p, hp, hpx⟩
        exact hx (Or.inr ⟨p, hp, congrArg Subtype.val hpx⟩)
    have hsplit : ∀ t : Finset κ, (∀ i, i ≠ k → B t i = B s i) → R ∪ B t k = ⋃ i, B t i := by
      intro t ht
      refine Subset.antisymm ?_ (iUnion_subset fun i => ?_)
      · exact union_subset (iUnion_subset fun i => ht i i.2 ▸ subset_iUnion (B t) i.1)
          (subset_iUnion (B t) k)
      · rcases eq_or_ne i k with rfl | hik
        · exact subset_union_right
        · exact (ht i hik).le.trans (subset_union_of_subset_left
            (subset_iUnion (fun i : {i // i ≠ k} => B s i) ⟨i, hik⟩) _)
    have h₀ := hsplit s fun _ _ => rfl
    have h₁ := hsplit (insert k s) fun i hik => by simp [B, hik]
    have hk₀ : B s k = σ k '' {p | p.2 = 0} := by simp [B, hk]
    have hk₁ : B (insert k s) k = σ k '' {p | ‖p.2‖ ≤ 1} := by simp [B]
    rw [hk₀] at h₀
    rw [hk₁] at h₁
    obtain ⟨f⟩ := nonempty_homeomorph_compl_core hν
    let v := fun A => (IsEmbedding.subtypeVal.homeomorphImage
      (codRestrict (σ k) Rᶜ hσR '' A)ᶜ).trans (Homeomorph.setCongr (hval A))
    exact ⟨e.trans (((Homeomorph.setCongr (congrArg compl h₀.symm)).trans (v _).symm).trans
      ((f.trans (v _)).trans (Homeomorph.setCongr (congrArg compl h₁))))⟩

end Knot.OpenTube

namespace Manifold3

/-- The tubes of a gluing along a collar of the boundary: each solid torus is the closed unit
tube of an open tube in the interior of the filling, and the rest of this tube is the collar of
the torus along which it is attached. -/
theorem IsDehnFillingGluing.exists_openTubes_collar {ι : Type*} [Finite ι] {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M] {T : ι → Set N} {c : ι → Circle → N} {j : N → M}
    {g : ι → closedBall (0 : ℂ) 1 × Circle → M} (hg : IsDehnFillingGluing j g T c)
    (hN : TopManifold.IsTopologicalManifold 3 N) (hTb : ∀ i, T i ⊆ TopManifold.boundary 3 N)
    {col : Canon.manifoldBoundary 3 N × Ico (0 : ℝ) 1 → N} (hcol : IsOpenEmbedding col)
    (hcol0 : ∀ x, col (x, ⟨0, left_mem_Ico.2 one_pos⟩) = x)
    (hcolb : ∀ q, col q ∈ Canon.manifoldBoundary 3 N → (q.2 : ℝ) = 0) :
    ∃ σ : ι → Circle × ℂ → M, (∀ i, IsOpenEmbedding (σ i)) ∧
      (Pairwise fun i k => Disjoint (range (σ i)) (range (σ k))) ∧
      (∀ i x, σ i x ∉ TopManifold.boundary 3 M) ∧
      (∀ i x (hx : ‖x.2‖ ≤ 1),
        σ i x = g i (⟨x.2, mem_closedBall_zero_iff.2 hx⟩, x.1)) ∧
      ∀ i q, (q.1 : N) ∈ T i → j (col q) ∈ range (σ i) := by
  classical
  have := hN.t2Space
  have hMm := hg.isTopologicalManifold hN hTb
  have hbeq := hN.boundary_eq_other
  have hj : IsClosedEmbedding j := hg.1
  have hgi : ∀ i, IsClosedEmbedding (g i) := hg.2.1
  -- the gluing parametrises each torus
  let bd : Circle × Circle → closedBall (0 : ℂ) 1 × Circle := fun q =>
    (⟨q.2, mem_closedBall_zero_iff.2 q.2.norm_coe.le⟩, q.1)
  have hbd : ∀ i q, ∃ n ∈ T i, j n = g i (bd q) := fun i q =>
    (hg.2.2.2.2.2.1 i).subset ⟨bd q, q.2.norm_coe, rfl⟩
  choose ψ hψT hjψ using hbd
  have hψc : ∀ i, Continuous (ψ i) := fun i => hj.isEmbedding.continuous_iff.2 <| by
    rw [show j ∘ ψ i = g i ∘ bd from funext (hjψ i)]
    exact (hgi i).continuous.comp (Continuous.prodMk
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _) continuous_fst)
  have hψi : ∀ i, Function.Injective (ψ i) := fun i p q hpq => by
    have h1 := (hgi i).injective ((hjψ i p).symm.trans ((congrArg j hpq).trans (hjψ i q)))
    simp only [bd, Prod.mk.injEq, Subtype.mk.injEq] at h1
    exact Prod.ext h1.2 (Circle.ext h1.1)
  -- the part of a tube outside its solid torus
  let dir : {x : Circle × ℂ // 1 ≤ ‖x.2‖} → Circle := fun x =>
    SolidTorusExtension.toCircle (x.1.2 / (‖x.1.2‖ : ℂ)) (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (zero_lt_one.trans_le x.2).ne'])
  let ht : {x : Circle × ℂ // 1 ≤ ‖x.2‖} → Ico (0 : ℝ) 1 := fun x =>
    ⟨1 - 1 / ‖x.1.2‖, sub_nonneg.2 ((div_le_one (zero_lt_one.trans_le x.2)).2 x.2),
      sub_lt_self _ (div_pos one_pos (zero_lt_one.trans_le x.2))⟩
  let nn : ι → {x : Circle × ℂ // 1 ≤ ‖x.2‖} → N := fun i x =>
    col (⟨ψ i (x.1.1, dir x), hbeq ▸ hTb i (hψT i _)⟩, ht x)
  have hdirc : Continuous dir := by
    refine Continuous.subtype_mk (Continuous.div₀ (by fun_prop) (by fun_prop) fun x => ?_) _
    exact Complex.ofReal_ne_zero.2 (zero_lt_one.trans_le x.2).ne'
  have hnnc : ∀ i, Continuous (nn i) := fun i => by
    refine hcol.continuous.comp (Continuous.prodMk (Continuous.subtype_mk ?_ _)
      (Continuous.subtype_mk (continuous_const.sub (Continuous.div₀ continuous_const (by fun_prop)
        fun x => (zero_lt_one.trans_le x.2).ne')) _))
    exact (hψc i).comp ((continuous_fst.comp continuous_subtype_val).prodMk hdirc)
  let σ : ι → Circle × ℂ → M := fun i x =>
    if hx : ‖x.2‖ ≤ 1 then g i (⟨x.2, mem_closedBall_zero_iff.2 hx⟩, x.1)
    else j (nn i ⟨x, (not_le.1 hx).le⟩)
  have hin : ∀ i x (hx : ‖x.2‖ ≤ 1),
      σ i x = g i (⟨x.2, mem_closedBall_zero_iff.2 hx⟩, x.1) := fun i x hx => dif_pos hx
  have hout : ∀ i x (hx : 1 ≤ ‖x.2‖), σ i x = j (nn i ⟨x, hx⟩) := by
    intro i x hx
    by_cases h1 : ‖x.2‖ ≤ 1
    · have hn : ‖x.2‖ = 1 := le_antisymm h1 hx
      have ht0 : ht ⟨x, hx⟩ = ⟨0, left_mem_Ico.2 one_pos⟩ := Subtype.ext (by simp [ht, hn])
      rw [hin i x h1]
      simp only [nn, ht0, hcol0, hjψ, bd]
      congr 1
      exact Prod.ext (Subtype.ext (by simp [dir, hn])) rfl
    · exact dif_neg h1
  -- outside the solid tori a tube lies over the interior of the manifold that is filled
  have hnb : ∀ i (x : {x : Circle × ℂ // 1 ≤ ‖x.2‖}), 1 < ‖x.1.2‖ →
      nn i x ∉ TopManifold.boundary 3 N := fun i x hx hb => by
    have h0 : 1 - 1 / ‖x.1.2‖ = 0 := hcolb _ (hbeq ▸ hb)
    have := (div_lt_one (zero_lt_one.trans hx)).2 hx
    linarith
  have hsep : ∀ i k x p, 1 < ‖x.2‖ → σ i x ≠ g k p := fun i k x p hx he => by
    rw [hout i x hx.le] at he
    exact hnb i _ hx (hTb k ((hg.preimage_range k).subset ⟨p, he.symm⟩))
  have hinjσ : ∀ i k x y, σ i x = σ k y → i = k ∧ x = y := by
    intro i k x y he
    rcases le_or_gt ‖x.2‖ 1 with hx | hx <;> rcases le_or_gt ‖y.2‖ 1 with hy | hy
    · rw [hin i x hx, hin k y hy] at he
      obtain rfl : i = k := by
        by_contra hik
        exact Set.disjoint_left.1 (hg.2.2.1 i k hik) ⟨_, he⟩ ⟨_, rfl⟩
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((hgi i).injective he)
      exact ⟨rfl, Prod.ext h2 (congrArg Subtype.val h1)⟩
    · exact absurd (he.symm.trans (hin i x hx)) (hsep k i y _ hy)
    · exact absurd (he.trans (hin k y hy)) (hsep i k x _ hx)
    · rw [hout i x hx.le, hout k y hy.le] at he
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hcol.injective (hj.injective he))
      have h1' : ψ i (x.1, dir ⟨x, hx.le⟩) = ψ k (y.1, dir ⟨y, hy.le⟩) := congrArg Subtype.val h1
      obtain rfl : i = k := by
        by_contra hik
        exact Set.disjoint_left.1 (hg.disjoint_torus hik) (hψT i _) (h1' ▸ hψT k _)
      obtain ⟨hz, hd⟩ := Prod.ext_iff.1 (hψi i h1')
      have hr : 1 - 1 / ‖x.2‖ = 1 - 1 / ‖y.2‖ := congrArg Subtype.val h2
      have hr' : ‖x.2‖ = ‖y.2‖ := by simpa using hr
      have hd' : x.2 / (‖x.2‖ : ℂ) = y.2 / (‖y.2‖ : ℂ) := congrArg Subtype.val hd
      rw [← hr'] at hd'
      exact ⟨rfl, Prod.ext hz
        ((div_left_inj' (Complex.ofReal_ne_zero.2 (zero_lt_one.trans hx).ne')).1 hd')⟩
  have hσc : ∀ i, Continuous (σ i) := fun i => by
    have hcover : {x : Circle × ℂ | ‖x.2‖ ≤ 1} ∪ {x | 1 ≤ ‖x.2‖} = univ :=
      eq_univ_of_forall fun x => le_total ‖x.2‖ 1
    rw [← continuousOn_univ, ← hcover]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le (by fun_prop) continuous_const)
      (isClosed_le continuous_const (by fun_prop))
    · rw [continuousOn_iff_continuous_domRestrict]
      refine ((hgi i).continuous.comp (Continuous.prodMk (Continuous.subtype_mk ?_ ?_)
        (continuous_fst.comp continuous_subtype_val))).congr fun x => (hin i x.1 x.2).symm
      · exact continuous_snd.comp continuous_subtype_val
      · exact fun x => mem_closedBall_zero_iff.2 x.2
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (hj.continuous.comp (hnnc i)).congr fun x => (hout i x.1 x.2).symm
  -- invariance of domain makes the tubes open
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℂ) = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      Complex.finrank_real_complex]
  have hchart : ∀ q : Circle × ℂ, ∃ φ : OpenPartialHomeomorph (Circle × ℂ)
      (EuclideanSpace ℝ (Fin 1) × ℂ), q ∈ φ.source := fun q =>
    ⟨(chartAt (EuclideanSpace ℝ (Fin 1)) q.1).prod (OpenPartialHomeomorph.refl ℂ), by simp⟩
  have hopen : ∀ i, IsOpenEmbedding (σ i) := fun i =>
    have hinj : Function.Injective (σ i) := fun x y he => (hinjσ i i x y he).2
    IsOpenEmbedding.of_continuous_injective_isOpenMap (hσc i) hinj
      (Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 1) × ℂ)
        (F := EuclideanSpace ℝ (Fin 3)) hdim continuous_subtype_val Subtype.val_injective
        hchart hMm.exists_halfSpace_chart (hσc i) hinj)
  have hnotb : ∀ i x, σ i x ∈ (TopManifold.boundary 3 M)ᶜ := fun i x hb => by
    obtain ⟨φ, hφ⟩ := hchart x
    exact TopManifold.notMem_boundary_of_mem_source
      (φ.trans (ContinuousLinearEquiv.ofFinrankEq hdim).toHomeomorph.toOpenPartialHomeomorph)
      ⟨hφ, trivial⟩ ((TopManifold.mem_boundary_iff_of_isOpenEmbedding (hopen i) x).1 hb)
  refine ⟨σ, hopen, fun i k hik => Set.disjoint_left.2 fun y ⟨x, hx⟩ ⟨x', hx'⟩ =>
    hik (hinjσ i k x x' (hx.trans hx'.symm)).1, hnotb, hin, fun i q hq => ?_⟩
  -- a point of the collar of the torus is the image of the circle through it and a radius
  obtain ⟨p, hp, hpn⟩ := (hg.2.2.2.2.2.1 i).symm.subset (mem_image_of_mem j hq)
  let u : Circle := ⟨p.1, mem_sphere_zero_iff_norm.2 hp⟩
  have hψq : ψ i (p.2, u) = q.1 := hj.injective (by
    rw [hjψ i, ← hpn])
  set r : ℝ := 1 / (1 - q.2) with hr
  have hs : (0 : ℝ) < 1 - q.2 := sub_pos.2 q.2.2.2
  have hr1 : 1 ≤ r := by
    rw [hr, le_div_iff₀ hs, one_mul]
    linarith [q.2.2.1]
  have hnorm : ‖(u : ℂ) * (r : ℂ)‖ = r := by
    rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hx : 1 ≤ ‖((p.2, (u : ℂ) * (r : ℂ)) : Circle × ℂ).2‖ := hr1.trans hnorm.ge
  refine ⟨(p.2, (u : ℂ) * (r : ℂ)), (hout i _ hx).trans (congrArg j ?_)⟩
  have hd : dir ⟨_, hx⟩ = u := Circle.ext (by
    simp only [dir, SolidTorusExtension.toCircle]
    show (u : ℂ) * (r : ℂ) / _ = _
    rw [hnorm, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 (by linarith))])
  have ht' : ht ⟨_, hx⟩ = q.2 := Subtype.ext (by
    show 1 - 1 / ‖(u : ℂ) * (r : ℂ)‖ = _
    rw [hnorm, hr, one_div_one_div, sub_sub_cancel])
  simp only [nn, hd, ht']
  exact congrArg col (Prod.ext (Subtype.ext hψq) rfl)

/-- The tubes of a Dehn filling of a compact 3-manifold: disjoint open tubes in the interior of
the filling, such that the complement of their cores there is homeomorphic to the interior of
the manifold that is filled. -/
theorem IsDehnFilling.exists_openTubes {ι : Type*} [Finite ι] {N M : Type*} [TopologicalSpace N]
    [CompactSpace N] [TopologicalSpace M] {T : ι → Set N} {c : ι → Circle → N}
    (h : IsDehnFilling N T c M) :
    ∃ σ : ι → Circle × ℂ → ↥(TopManifold.boundary 3 M)ᶜ, (∀ i, IsOpenEmbedding (σ i)) ∧
      (Pairwise fun i k => Disjoint (range (σ i)) (range (σ k))) ∧
      Nonempty (↥(TopManifold.boundary 3 N)ᶜ ≃ₜ ↥(⋃ i, σ i '' {p | p.2 = 0})ᶜ) := by
  classical
  have hN := h.isTopologicalManifold
  have hMm := h.isTopologicalManifold_filling
  have := hN.t2Space
  have := hMm.t2Space
  obtain ⟨col, hcol, hcol0, hcolb⟩ := hN.toOther.exists_boundaryCollar
  obtain ⟨j, g, hg⟩ := h.exists_gluing
  have hj : IsClosedEmbedding j := hg.1
  have hTb := h.subset_boundary
  have hMb := hg.boundary_eq hN hTb
  obtain ⟨σ, hopen, hdis, hnotb, hin, -⟩ := hg.exists_openTubes_collar hN hTb hcol hcol0 hcolb
  let σ' : ι → Circle × ℂ → ↥(TopManifold.boundary 3 M)ᶜ := fun i => codRestrict (σ i) _ (hnotb i)
  have hσ' : ∀ i, IsOpenEmbedding (σ' i) := fun i =>
    IsOpenEmbedding.of_comp _ hMm.isClosed_boundary.isOpen_compl.isOpenEmbedding_subtypeVal
      (hopen i)
  have hdisj : Pairwise fun i k => Disjoint (range (σ' i)) (range (σ' k)) := fun i k hik =>
    Set.disjoint_left.2 fun y ⟨x, hx⟩ ⟨x', hx'⟩ => Set.disjoint_left.1 (hdis hik)
      ⟨x, congrArg Subtype.val hx⟩ ⟨x', congrArg Subtype.val hx'⟩
  obtain ⟨e⟩ := Knot.OpenTube.nonempty_homeomorph_compl_cores hσ' hdisj
  have hset : Subtype.val '' (⋃ i, σ' i '' {p | ‖p.2‖ ≤ 1})ᶜ =
      j '' (TopManifold.boundary 3 N)ᶜ := by
    ext y
    constructor
    · rintro ⟨⟨y, hy⟩, hyt, rfl⟩
      have hyg : ∀ i, y ∉ range (g i) := by
        rintro i ⟨p, rfl⟩
        have hp : ‖(p.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.1.2
        exact hyt (mem_iUnion.2 ⟨i, (p.2, (p.1 : ℂ)), hp, Subtype.ext (hin i _ hp)⟩)
      rcases (hg.2.2.2.1.symm ▸ mem_univ y : y ∈ range j ∪ ⋃ i, range (g i)) with ⟨n, rfl⟩ | hy'
      · refine ⟨n, fun hn => hy (hMb ▸ mem_image_of_mem j ⟨hn, fun hnT => ?_⟩), rfl⟩
        obtain ⟨i, hi⟩ := mem_iUnion.1 hnT
        exact hyg i ((hg.preimage_range i).superset hi)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hy'
        exact absurd hi (hyg i)
    · rintro ⟨n, hn, rfl⟩
      refine ⟨⟨j n, fun hb => ?_⟩, fun hyt => ?_, rfl⟩
      · obtain ⟨m, hm, hmn⟩ := hMb ▸ hb
        exact hn (hj.injective hmn ▸ hm.1)
      · obtain ⟨i, x, hx, hxn⟩ := mem_iUnion.1 hyt
        exact hn (hTb i ((hg.preimage_range i).subset
          ⟨_, (hin i x hx).symm.trans (congrArg Subtype.val hxn)⟩))
  exact ⟨σ', hσ', hdisj, ⟨((hj.isEmbedding.homeomorphImage _).trans
    (Homeomorph.setCongr hset.symm)).trans
      ((IsEmbedding.subtypeVal.homeomorphImage _).symm.trans e.symm)⟩⟩

end Manifold3

end
