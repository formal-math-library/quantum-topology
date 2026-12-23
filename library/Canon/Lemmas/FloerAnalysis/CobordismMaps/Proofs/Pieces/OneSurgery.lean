/-
A piece with one critical point, of index one, is a surgery along a framed zero-sphere.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.Interior
import Canon.Lemmas.HandleCalculus.Proofs.Crossing.Collar
import Canon.Lemmas.HandleCalculus.Proofs.Crossing.Exists
import Canon.Lemmas.HandleCalculus.Proofs.Crossing.FootSphere
import Canon.Lemmas.HandleCalculus.Proofs.Crossing.Surgery
import Canon.Lemmas.Manifold.Orientation.Pullback

/-!
# The ends of a piece of index one

If the height of a piece has a single critical point, of index one, then in the interior low and
high levels are parametrised by the ends, and the orbits of a pseudo-gradient show the outgoing end
as the surgery of the incoming one along a framed zero-sphere.

## Main results

* `HandleCalculus.IsLevelSection.of_reverse`: a section of the reversed field;
* `FloerAnalysis.Piece.HasIndices.exists_isSurgery`: the surgery.
-/

noncomputable section

open Set Function Filter Topology Manifold Canon
open scoped Manifold ContDiff

namespace HandleCalculus

variable {n m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) N] [IsManifold (𝓡 m) ∞ N]
  {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M} {h : M → ℝ} {j : N → M}

omit [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 m) ∞ N] in
/-- A section of a level for the reversed field is one for the field, with the function
negated. -/
theorem IsLevelSection.of_reverse (hj : IsLevelSection (m := m) (fun x => -X x) h j) :
    IsLevelSection (m := m) X (fun x => -h x) j where
  isFlowCut := by
    refine ⟨hj.isFlowCut.contMDiff.neg, fun x hx => ?_⟩
    exact (hj.isFlowCut.pos x (neg_eq_zero.1 hx)).trans_eq
      (((differential (𝓡 n) 𝓘(ℝ, ℝ) h x).map_neg (X x)).trans
        (DFunLike.congr_fun (mfderiv_neg (f := h) (x := x)) (X x)).symm)
  contMDiff := hj.contMDiff
  injective := hj.injective
  injective_mfderiv := hj.injective_mfderiv
  range_eq := by simpa using hj.range_eq

/-- Reversing the time turns the orientation of the orbit map. -/
theorem preservesAt_orbitMap_of_reverse (hφ : IsFlowOf φ X)
    (hj : ContMDiff (𝓡 m) (𝓡 n) ∞ j) {o : Manifold.Orientation (𝓡 m) N}
    {oM : Manifold.Orientation (𝓡 n) M} {z : N}
    (ho : (lineOrientation.prod o).PreservesAt (-oM) (orbitMap (fun t => φ (-t)) j) (0, z)) :
    (lineOrientation.prod o).PreservesAt oM (orbitMap φ j) (0, z) := by
  have hs : (lineOrientation.prod o).PreservesAt (-(lineOrientation.prod o))
      (Prod.map (fun t : ℝ => -t) id) ((0 : ℝ), z) := by
    rw [← Manifold.Orientation.neg_prod]
    exact Manifold.Orientation.PreservesAt.prodMap
      (Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg (hasDerivAt_neg 0)
        (by norm_num) _) (Manifold.Orientation.preservesAt_id o z)
      (differentiable_neg 0).mdifferentiableAt mdifferentiableAt_id
  have hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 n) (orbitMap (fun t => φ (-t)) j)
      (Prod.map (fun t : ℝ => -t) id ((0 : ℝ), z)) :=
    ((hφ.contMDiff.comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk
      (hj.comp contMDiff_snd))) _).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hg : (-(lineOrientation.prod o)).PreservesAt oM (orbitMap (fun t => φ (-t)) j)
      (Prod.map (fun t : ℝ => -t) id ((0 : ℝ), z)) := by
    rw [Prod.map_apply, neg_zero, id, Manifold.Orientation.preservesAt_neg_left_iff]
    exact ho
  refine (Manifold.Orientation.PreservesAt.comp (g := orbitMap (fun t => φ (-t)) j) hg hs hd
    ((differentiable_neg 0).mdifferentiableAt.prodMap mdifferentiableAt_id)).congr_of_eventuallyEq
    (Eventually.of_forall fun q => ?_)
  simp [orbitMap]

end HandleCalculus

namespace FloerAnalysis.Piece

open HandleCalculus

variable {X X' : BasedThreeManifold} {P : Piece X X'}

/-- **The surgery at a critical point of index one.**  If the height of a piece has a single
critical point, of index one, the outgoing end is a surgery of the incoming end along a framed
zero-sphere. -/
theorem HasIndices.exists_isSurgery (hP : P.HasIndices {1}) {p₀ : P.cob.bordism.carrier}
    (hp₀ : Manifold.IsCriticalPoint (𝓡∂ 4) P.fn p₀)
    (huniq : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) P.fn x → x = p₀) :
    ∃ S : FramedSphere.Embedding X.orientation 0 3, S.IsSurgery X'.orientation := by
  obtain ⟨hH, hidx⟩ := hP
  have : Nonempty X.carrier := ⟨X.basepoint⟩
  have : Nonempty X'.carrier := ⟨X'.basepoint⟩
  obtain ⟨U, _, _, _, _, _, ι, hι, he, hr⟩ := P.cob.bordism.exists_interior
  have hιb : ∀ u, Bijective (mfderiv (𝓡 4) (𝓡∂ 4) ι u) := fun u =>
    ((hι u).mfderivToContinuousLinearEquiv (by simp)).bijective
  set oU := P.cob.bordism.orientation.comap ι (hι.contMDiff.of_le (by simp)) hιb
  have hoU : oU.Preserves P.cob.bordism.orientation ι := Manifold.Orientation.preserves_comap _ _ _ _
  obtain ⟨E, -, hE⟩ := hH.exists_ends hι he hr
  obtain ⟨Z, φ, hZ, hφ, hlin, hind⟩ := hH.exists_gradient hι hE
  set f : U → ℝ := fun u => endCoord (P.fn (ι u))
  have hmem : ∀ u, P.fn (ι u) ∈ Ioo (0 : ℝ) 1 := fun u => hH.apply_mem_Ioo hι u
  have hfι : ∀ u, MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (P.fn ∘ ι) u := fun u =>
    ((hH.contMDiff.comp hι.contMDiff) u).mdifferentiableAt (by simp)
  obtain ⟨p, hp⟩ : p₀ ∈ range ι := by rw [hr]; exact hH.isInteriorPoint _ hp₀
  have hzero : ∀ q, Z q = 0 → q = p := fun q hq => by
    obtain ⟨i, hi⟩ := hlin q hq
    exact he.injective ((huniq _ (hind q i hi).1).trans hp.symm)
  have hpZ : Z p = 0 := by
    refine hZ.pseudo.eq_zero p ⟨hE.isMorse.1.mdifferentiableAt (by simp), ?_⟩
    have h0 : mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (P.fn ∘ ι) p = 0 := by
      rw [mfderiv_comp p (hH.contMDiff.mdifferentiableAt (by simp))
        ((hι p).mdifferentiableAt (by simp)), hp, hp₀.2]
      rfl
    rw [show f = endCoord ∘ (P.fn ∘ ι) from rfl, mfderiv_comp p
      ((contDiffOn_endCoord.contDiffAt (isOpen_Ioo.mem_nhds (hmem p))).differentiableAt
        (by simp)).mdifferentiableAt (hfι p), h0]
    exact ContinuousLinearMap.comp_zero _
  obtain ⟨i, hi⟩ := hlin p hpZ
  obtain rfl : i = 1 := (hind p i hi).2 ▸ mem_singleton_iff.1 (hidx _ (hind p i hi).1)
  have hpos : ∀ u, u ≠ p → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) f u (Z u) := fun u hu =>
    hZ.pseudo.pos u fun hc => hu (hzero u (hZ.pseudo.eq_zero u hc))
  have hbd : ∀ {x}, x ∈ (𝓡∂ 4).boundary P.cob.bordism.carrier → (𝓡∂ 4).IsBoundaryPoint x := fun h => h
  -- the low level
  obtain ⟨a₀, j₀, ha₀, hj₀, ho₀⟩ := exists_levelSection (m := 3) (c₀ := P.cob.bordism.inCollar)
    (oL := X.orientation) (oA := P.cob.bordism.orientation) (oU := oU) P.cob.bordism.isLocalDiffeomorph_inCollar
    P.cob.bordism.injective_inCollar
    (fun y => hbd (by
      rw [P.cob.bordism.boundary_eq]
      exact .inl ⟨(halfLineMk 0, y), halfLineCoord_mk_of_nonneg le_rfl, rfl⟩))
    hH.contMDiff (fun x => (hH.mem_Icc x).1) (fun y => (hH.eq_zero_iff _).2 ⟨y, rfl⟩)
    (fun x hx => (hH.eq_zero_iff x).1 hx)
    (fun y hc => ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hH.isInteriorPoint _ hc)
      (hbd (by
        rw [P.cob.bordism.boundary_eq]
        exact .inl ⟨(halfLineMk 0, y), halfLineCoord_mk_of_nonneg le_rfl, rfl⟩)))
    hι he hr hmem P.cob.bordism.preserves_inCollar hoU hφ hE.isMorse.1 (hmem p).1
    (fun u hu => hpos u fun e => by rw [e] at hu; exact lt_irrefl _ hu) (f p - 1)
  -- the high level, for the reversed field
  have hrev : (fun u => endCoord (1 - P.fn (ι u))) = fun u => -f u :=
    funext fun u => BordismB.endCoord_one_sub _
  obtain ⟨a₁, j₁, ha₁, hj₁, ho₁⟩ := exists_levelSection (m := 3) (c₀ := P.cob.bordism.outCollar)
    (oL := X'.orientation) (oA := -P.cob.bordism.orientation) (oU := -oU) (g := fun x => 1 - P.fn x)
    P.cob.bordism.isLocalDiffeomorph_outCollar P.cob.bordism.injective_outCollar
    (fun y => hbd (by
      rw [P.cob.bordism.boundary_eq]
      exact .inr ⟨(halfLineMk 0, y), halfLineCoord_mk_of_nonneg le_rfl, rfl⟩))
    (contMDiff_const.sub hH.contMDiff) (fun x => sub_nonneg.2 (hH.mem_Icc x).2)
    (fun y => sub_eq_zero.2 ((hH.eq_one_iff _).2 ⟨y, rfl⟩).symm)
    (fun x hx => (hH.eq_one_iff x).1 (sub_eq_zero.1 hx).symm)
    (fun y hc => ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hH.isInteriorPoint _
      ⟨hH.contMDiff.mdifferentiableAt (by simp), by
        have h1 := hc.2
        rw [show (fun x => 1 - P.fn x) = (fun _ => (1 : ℝ)) - P.fn from rfl,
          mfderiv_sub mdifferentiableAt_const (hH.contMDiff.mdifferentiableAt (by simp)),
          mfderiv_const] at h1
        exact neg_eq_zero.1 ((zero_sub _).symm.trans h1)⟩)
      (hbd (by
        rw [P.cob.bordism.boundary_eq]
        exact .inr ⟨(halfLineMk 0, y), halfLineCoord_mk_of_nonneg le_rfl, rfl⟩)))
    hι he hr (fun u => ⟨sub_pos.2 (hmem u).2, sub_lt_self 1 (hmem u).1⟩) P.cob.bordism.reverses_outCollar
    (fun u => Manifold.Orientation.preservesAt_neg_neg_iff.2 (hoU u)) hφ.reverse
    (hrev ▸ hE.isMorse.1.neg) (sub_pos.2 (hmem p).2)
    (fun u hu => by
      have h1 := hpos u fun e => by rw [e] at hu; exact lt_irrefl _ hu
      rw [hrev]
      exact h1.trans_eq (((neg_neg _).symm.trans
        (congrArg Neg.neg ((differential (𝓡 4) 𝓘(ℝ, ℝ) f u).map_neg (Z u)).symm)).trans
          (DFunLike.congr_fun (mfderiv_neg (f := f) (x := u)) (-Z u)).symm))
    (-f p - 1)
  have hj₁' := hj₁.of_reverse
  have hcut : (fun u => -(endCoord (1 - P.fn (ι u)) - a₁)) = fun u => f u - -a₁ :=
    funext fun u => by rw [BordismB.endCoord_one_sub]; ring
  obtain ⟨c, δ, hs⟩ := exists_isSaddleBetween hZ hE hφ hi hzero hj₀ (hcut ▸ hj₁')
    (hE.isTame.isStdCut_sub_const a₀) (hE.isTame.isStdCut_sub_const (-a₁))
    (show 0 < f p - a₀ by linarith) (show f p - -a₁ < 0 by linarith) ho₀
    (fun z => preservesAt_orbitMap_of_reverse hφ hj₁.contMDiff (ho₁ z))
  obtain ⟨S, hS⟩ := hs.exists_footSphere
  exact ⟨S, hs.isSurgery hS⟩

end FloerAnalysis.Piece

end
