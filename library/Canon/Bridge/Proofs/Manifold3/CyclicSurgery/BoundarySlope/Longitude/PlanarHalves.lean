/-
Planar halves whose circles are bases of the first piece carry its whole group.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.HalfCircles
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.SurfaceType
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.TubeSplitPieces
import Canon.Lemmas.GroupTheory.FreeGroup.PlanarSides
import Canon.Lemmas.GroupTheory.StableLetterKernel

/-!
# Planar halves and the group of the first piece

The circles of a planar half have product one and generate its group, and in the first piece the
circle at one end of a strand is that at the other.  If all strands but any one give a basis of
the group of the piece up to conjugation, then each half carries the whole group, by Gordon's
lemma.  The basis may be read in the split along the tube on the strand left out, as its first
piece has the same group and its circles are the other ones.

## Main results

* `CyclicSurgery.Split.DoubledHalves.surjective_map_half`: a planar half carries the group.
* `CyclicSurgery.Split.exists_basis_pieceOne`: the basis from the split along one tube.
-/

open Set Function Topology Real FundamentalGroup
open scoped unitInterval

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type} [TopologicalSpace M] (S : Split M)

/-- The circle `k` in the first piece. -/
def pieceCircle (k : ℕ) : C(Circle, S.pieceOne) :=
  ⟨fun u => ⟨S.circle k u, (S.circle_mem_surface k u).1⟩, (S.circle k).continuous.subtype_mk _⟩

/-- The two circles at the ends of a strand are homotopic in the first piece. -/
theorem pieceCircle_homotopic (j : ℕ) :
    (S.pieceCircle (2 * j + 1)).Homotopic (S.pieceCircle (2 * j + 2)) := by
  let G : I × Circle → M := fun p =>
    S.torus (p.2, Circle.exp (π * ((2 * j + 1 : ℕ) + (p.1 : ℝ)) / S.num))
  have hG : ∀ p, G p ∈ S.pieceOne := fun p => S.annulus_subset_pieceOne ⟨j, rfl⟩
    ⟨(p.2, (2 * j + 1 : ℕ) + (p.1 : ℝ)),
      ⟨trivial, by linarith [p.1.2.1], by linarith [p.1.2.2]⟩, rfl⟩
  exact ⟨{
    toFun := fun p => ⟨G p, hG p⟩
    continuous_toFun := (S.torus.continuous.comp (by fun_prop)).subtype_mk _
    map_zero_left := fun u => Subtype.ext (by simp [G, pieceCircle, circle])
    map_one_left := fun u => Subtype.ext (by
      show S.torus _ = S.torus _
      simp only [Set.Icc.coe_one]
      push_cast
      ring_nf) }⟩

/-- The group of the piece is free on the circles of the strands other than `i`, up to
conjugation, at the point `x`. -/
def HasCircleBasis {m : ℕ} (x : S.pieceOne) (i : Fin (m + 1)) : Prop :=
  ∃ e : FreeGroup {j : Fin (m + 1) // j ≠ i} ≃* FundamentalGroup S.pieceOne x,
    ∀ j, RepresentsLoop (e (.of j)) (S.pieceCircle (2 * (j.1 : ℕ) + 1))

namespace DoubledHalves

variable {S} (H : S.DoubledHalves)

/-- **A planar half carries the group of the piece**, if the strands other than any one give a
basis of this group up to conjugation. -/
theorem surjective_map_half (hg : H.genus = 0) {m : ℕ} (hm : S.num = m + 1)
    (hbasis : ∀ (i : Fin (m + 1)) (x : S.pieceOne), S.HasCircleBasis x i) (b : Bool)
    (y : H.half b) :
    Surjective (FundamentalGroup.map
      (⟨Set.inclusion (H.half_subset b), continuous_inclusion _⟩ : C(H.half b, S.pieceOne)) y) := by
  classical
  let p : ℕ := if b then 1 else 2
  have hp : p = 1 ∨ p = 2 := by cases b <;> simp [p]
  have hpar : ∀ j : ℕ, decide (Odd (2 * j + p)) = b := fun j => by
    cases b <;> simp [p, parity_simps]
  have hmem : ∀ (j : Fin (m + 1)) u, S.circle (2 * (j : ℕ) + p) u ∈ H.half b := fun j u => by
    have h := H.circle_mem (2 * (j : ℕ) + p) u
    rwa [hpar] at h
  let γ : Fin (m + 1) → C(Circle, H.half b) := fun j =>
    ⟨fun u => ⟨S.circle (2 * (j : ℕ) + p) u, hmem j u⟩, (S.circle _).continuous.subtype_mk _⟩
  have hγi : ∀ j, Injective (γ j) := fun j u v h =>
    congrArg (fun q : (Circle × Circle) × NNReal => q.1.1)
      (S.isOpenEmbedding_collar.injective (congrArg Subtype.val h))
  have hγd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)) := fun i j hij =>
    disjoint_left.2 fun z ⟨u, hu⟩ ⟨v, hv⟩ => hij (Fin.ext ((filledCircles_modEq
      (hm.symm ▸ i.2 : (i : ℕ) < S.num) (hm.symm ▸ j.2 : (j : ℕ) < S.num) hp hp).1
        (S.modEq_of_circle_eq (congrArg Subtype.val (hu.trans hv.symm)))).1)
  have hB : Surface.IsOfType (H.half b) 0 (m + 1) 0 := by
    have h := H.isOfType b
    rwa [hg, hm] at h
  obtain ⟨x, hprod, hgen, hx⟩ := Surface.exists_generators_of_genus_zero hB γ hγi
    (fun j u => (H.not_isPlanarAt_iff b _).2 ⟨_, u, rfl⟩) hγd y
  let ι : C(H.half b, S.pieceOne) := ⟨Set.inclusion (H.half_subset b), continuous_inclusion _⟩
  let f := FundamentalGroup.map ι y
  -- the images are bases up to conjugation, as those of the odd circles are
  have hside : ∀ (j : Fin (m + 1)) (c : FundamentalGroup S.pieceOne (ι y)),
      RepresentsLoop c (S.pieceCircle (2 * (j : ℕ) + 1)) →
        IsConj c (f (x j)) ∨ IsConj c⁻¹ (f (x j)) := fun j c hc => by
    obtain ⟨z, hz, hxz⟩ := hx j
    have hfz : RepresentsLoop (f z) (S.pieceCircle (2 * (j : ℕ) + 1)) := by
      have h := hz.map ι
      rcases hp with hp | hp
      · rwa [show ι.comp (γ j) = S.pieceCircle (2 * (j : ℕ) + 1) from
          ContinuousMap.ext fun u => Subtype.ext (by simp [ι, γ, pieceCircle, hp])] at h
      · rw [show ι.comp (γ j) = S.pieceCircle (2 * (j : ℕ) + 2) from
          ContinuousMap.ext fun u => Subtype.ext (by simp [ι, γ, pieceCircle, hp])] at h
        exact (representsLoop_congr (S.pieceCircle_homotopic (j : ℕ))).2 h
    have hcz := hc.iff_isConj.1 hfz
    rcases hxz with hxz | hxz <;> rw [hxz]
    · exact .inl hcz
    · refine .inr ?_
      rw [map_inv]
      obtain ⟨a, ha⟩ := isConj_iff.1 hcz
      exact isConj_iff.2 ⟨a, by rw [← ha]; group⟩
  have htop := FreeGroup.closure_range_eq_top_of_forall_basis (f ∘ x)
    (by rw [← List.map_ofFn, ← map_list_prod, hprod, map_one])
    fun l => by
      obtain ⟨e, he⟩ := hbasis l (ι y)
      exact FreeGroup.exists_equiv_conj_of_signs (Equiv.refl _) e (fun j => f (x j.1))
        fun j => hside _ _ (he j)
  rw [range_comp, ← MonoidHom.map_closure, hgen, ← MonoidHom.range_eq_map] at htop
  exact MonoidHom.range_eq_top.1 htop

end DoubledHalves

variable [T2Space M]

/-- **The basis from the split along one tube.**  A basis of the first piece of the split along
the tube on the strand `i` by the circles of its strands, up to conjugation, is one of the first
piece by those of the other strands. -/
theorem exists_basis_pieceOne {m : ℕ} (hm : S.num = m + 1) (hn : 2 ≤ S.num) (i : Fin (m + 1))
    (hone : IsPathConnected S.pieceOne) (hl : Odd (2 * (i : ℕ) + 1))
    (x₁ : (S.tubeSplit hl hn).pieceOne)
    (hbasis : ∃ e : FreeGroup (Fin m) ≃* FundamentalGroup (S.tubeSplit hl hn).pieceOne x₁,
      ∀ j : Fin m, RepresentsLoop (e (.of j)) ((S.tubeSplit hl hn).pieceCircle (2 * (j : ℕ) + 1)))
    (x : S.pieceOne) : S.HasCircleBasis x i := by
  obtain ⟨e, he⟩ := hbasis
  have hbij := S.bijective_map_pushedIncl hl x₁
  have : PathConnectedSpace S.pieceOne := isPathConnected_iff_pathConnectedSpace.1 hone
  let E : FundamentalGroup (S.tubeSplit hl hn).pieceOne x₁ ≃* FundamentalGroup S.pieceOne x :=
    (MulEquiv.ofBijective (FundamentalGroup.map (S.pushedIncl (2 * (i : ℕ) + 1)) x₁) hbij).trans
      (fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath _ x))
  -- the strand `j` of the smaller split is the strand after `i` by `j + 1`
  have hlt : ∀ j : Fin m, (((j : ℕ) + (i : ℕ) + 1) % (m + 1)) ≠ (i : ℕ) := fun j h => by
    have hj := j.2
    have hi := i.2
    rcases lt_or_ge ((j : ℕ) + i + 1) (m + 1) with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at h
      omega
    · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at h
      omega
  let shift : Fin m → {j : Fin (m + 1) // j ≠ i} := fun j =>
    ⟨⟨((j : ℕ) + i + 1) % (m + 1), Nat.mod_lt _ m.succ_pos⟩, fun h => hlt j (congrArg Fin.val h)⟩
  have hshift : Bijective shift := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun j j' h => ?_, by simp⟩
    have h' : ((j : ℕ) + i + 1) % (m + 1) = ((j' : ℕ) + i + 1) % (m + 1) :=
      congrArg (fun z : {j : Fin (m + 1) // j ≠ i} => (z.1 : ℕ)) h
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt
      (Nat.ModEq.add_right_cancel' ((i : ℕ) + 1) (by simpa [Nat.ModEq, add_assoc] using h'))
      (Nat.lt_succ_of_lt j.2) (Nat.lt_succ_of_lt j'.2))
  let σ' := Equiv.ofBijective shift hshift
  refine ⟨((FreeGroup.freeGroupCongr σ').symm.trans e).trans E, fun j => ?_⟩
  obtain ⟨j₀, rfl⟩ := σ'.surjective j
  rw [show (((FreeGroup.freeGroupCongr σ').symm.trans e).trans E) (.of (σ' j₀)) =
    E (e (.of j₀)) by simp [FreeGroup.freeGroupCongr]]
  refine (representsLoop_mulEquivOfPath_iff _).2 ?_
  show RepresentsLoop (FundamentalGroup.map (S.pushedIncl _) x₁ (e (.of j₀))) _
  suffices key : (S.pushedIncl (2 * (i : ℕ) + 1)).comp
      ((S.tubeSplit hl hn).pieceCircle (2 * (j₀ : ℕ) + 1)) =
        S.pieceCircle (2 * ((σ' j₀).1 : ℕ) + 1) from key ▸ (he j₀).map _
  have hj := j₀.2
  refine ContinuousMap.ext fun u => Subtype.ext (Eq.symm ?_)
  show S.circle _ u = (S.tubeSplit hl hn).circle _ u
  rw [S.tubeSplit_circle hl hn (by omega) (by omega)]
  refine DFunLike.congr_fun (S.circle_eq_of_modEq ?_) u
  show 2 * (((j₀ : ℕ) + i + 1) % (m + 1)) + 1 ≡ _ [MOD 2 * S.num]
  rw [hm]
  refine ((((Nat.mod_modEq ((j₀ : ℕ) + i + 1) (m + 1)).mul_left' 2).add_right 1).trans ?_)
  rw [show 2 * ((j₀ : ℕ) + i + 1) + 1 = 2 * (j₀ : ℕ) + 1 + (2 * i + 1) + 1 by ring]

end CyclicSurgery.Split

end
