/-
The last strand of a capped side of a planar split.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.Injective
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.BandHom
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Genus0.Peripheral
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Presentation.PairGenerators
import Canon.Lemmas.GroupTheory.TreeAction.InvariantTree
import Canon.Lemmas.Surface.TypeGenus

/-!
# The last strand of a planar side

Tubed along an annulus and with the other circles capped, a planar surface has the group of a
torus.  So it compresses in the first piece, as no piece holds such a group, and on the tree of
this compression its group is abelian and its circle moves every vertex.  When the circles
normally generate the group of the piece, the group of the last tubed surface is then that of
this one circle.

## Main results

* `CyclicSurgery.Split.exists_planar_tubed`: the group of the torus.
* `CyclicSurgery.Split.not_tubedInjective_erase`: the last tubed surface compresses.
* `CyclicSurgery.Split.tubedHomOne_mem_zpowers_of_tree`: it gives the powers of one circle.
-/

open Set Function Topology MulAction FundamentalGroup
open TreeSpelling TreeAction Manifold3.CyclicSurgery
open scoped Manifold ContDiff commutatorElement

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type} [TopologicalSpace M] [CompactSpace M] (S : Split M)
  (hor : Canon.IsOrientableManifold 3 M) (hbd : range S.torus = TopManifold.boundary 3 M)
  (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
  [PathConnectedSpace S.surface] (x₀ : S.surface)
  (hplanar : Surface.IsOfType S.surface 0 (2 * S.num) 0)

include hor hbd hflat hplanar in
/-- **The group of the torus.**  Tubed along the annulus `l` with the other circles capped, a
planar surface has the group `ℤ²`, in which the circle `l` has infinite order. -/
theorem exists_planar_tubed (l : ℕ) :
    let K := S.circleKernel (S.intoTubed l x₀) (S.otherCircles l)
    (∀ y z : FundamentalGroup (S.tubedAt l) (S.intoTubed l x₀), ⁅y, z⁆ ∈ K) ∧
      (∃ ρ : Multiplicative (ℤ × ℤ) →* FundamentalGroup (S.tubedAt l) (S.intoTubed l x₀) ⧸ K,
        Injective ρ) ∧
      ∀ y, RepresentsLoop y (S.surfaceCircle l) → ∀ n : ℤ,
        FundamentalGroup.map (S.intoTubed l) x₀ y ^ n ∈ K → n = 0 := by
  intro K
  obtain ⟨g, hg, hgen⟩ := S.exists_pairGenerators hor hbd
    (isPathConnected_iff_pathConnectedSpace.2 ‹_›) hflat
  obtain rfl : g = 0 := hg.genus_unique hplanar
  obtain ⟨θ₀, θ, -, -, -, -, ⟨e, he⟩, hoff, hK, htop⟩ := hgen l x₀
  rw [show tubedRelator (Port.SurfaceWord.orientableWord 0) =
      ⁅circleGen (Fin 0 × Fin 2), tubeGen (Fin 0 × Fin 2)⁆ by
    simp [tubedRelator, Port.SurfaceWord.orientableWord]] at hK
  let q := QuotientGroup.mk' K
  -- the two generators commute modulo `K` and generate
  have hct : ⁅q (θ (circleGen _)), q (θ (tubeGen _))⁆ = 1 := by
    rw [← map_commutatorElement, ← map_commutatorElement]
    refine (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_comap.1 ?_)
    rw [hK]
    exact Subgroup.subset_normalClosure rfl
  have hcomm := commutatorElement_eq_one_iff_mul_comm.1 hct
  let ρ : Multiplicative (ℤ × ℤ) →* FundamentalGroup (S.tubedAt l) (S.intoTubed l x₀) ⧸ K :=
    MonoidHom.mk' (fun v => q (θ (circleGen _)) ^ v.toAdd.1 * q (θ (tubeGen _)) ^ v.toAdd.2)
      fun v w => by
        rw [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add, zpow_add,
          mul_assoc, mul_assoc, ← mul_assoc (q (θ (circleGen _)) ^ w.toAdd.1),
          ((Commute.zpow_zpow hcomm _ _ : Commute (q (θ (circleGen _)) ^ w.toAdd.1)
            (q (θ (tubeGen _)) ^ v.toAdd.2))).eq, mul_assoc]
  let ψ : FreeGroup ((Fin 0 × Fin 2) ⊕ Fin 2) →* Multiplicative (ℤ × ℤ) :=
    FreeGroup.lift (Sum.elim (fun a => a.1.elim0) ![.ofAdd (1, 0), .ofAdd (0, 1)])
  have hψK : K.comap θ ≤ ψ.ker := by
    rw [hK]
    refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_)
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm, mul_comm]
  have hρ : Injective ρ := by
    refine (injective_iff_map_eq_one ρ).2 fun v hv => ?_
    have h := hψK (x := circleGen _ ^ v.toAdd.1 * tubeGen _ ^ v.toAdd.2)
      (Subgroup.mem_comap.2 ((QuotientGroup.eq_one_iff _).1 (show q (θ _) = 1 by
        rw [map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow]
        exact hv)))
    rw [MonoidHom.mem_ker, map_mul, map_zpow, map_zpow] at h
    simpa [ψ, ← ofAdd_zsmul, ← ofAdd_add, Prod.ext_iff] using h
  have hsurj : Surjective ρ := fun z => by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective K z
    obtain ⟨_, ⟨w, rfl⟩, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_right.1
      (htop ▸ Subgroup.mem_top y)
    show q (θ w * k) ∈ ρ.range
    rw [map_mul, show q k = 1 from (QuotientGroup.eq_one_iff k).2 hk, mul_one]
    induction w using FreeGroup.induction_on with
    | C1 => rw [map_one, map_one]; exact one_mem _
    | of a =>
      rcases a with a | a
      · exact a.1.elim0
      · fin_cases a
        exacts [⟨.ofAdd (1, 0), by simp [ρ]⟩, ⟨.ofAdd (0, 1), by simp [ρ]⟩]
    | inv_of a ha => rw [map_inv, map_inv]; exact inv_mem ha
    | mul a b ha hb => rw [map_mul, map_mul]; exact mul_mem ha hb
  have hab : ∀ a b : FundamentalGroup (S.tubedAt l) (S.intoTubed l x₀) ⧸ K, a * b = b * a :=
    fun a b => by
      obtain ⟨v, rfl⟩ := hsurj a
      obtain ⟨w, rfl⟩ := hsurj b
      rw [← map_mul, ← map_mul, mul_comm]
  refine ⟨fun y z => (QuotientGroup.eq_one_iff _).1 ?_, ⟨ρ, hρ⟩, fun y hy n hn => ?_⟩
  · show q ⁅y, z⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact hab _ _
  · obtain ⟨s, rfl⟩ := isConj_iff.1 (he.isConj hy)
    have h := (QuotientGroup.eq_one_iff _).2 hn
    change q _ = 1 at h
    rw [map_zpow, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, hab, inv_mul_cancel_left,
      map_zpow, map_zpow, ← MonoidHom.comp_apply (FundamentalGroup.map (S.intoTubed l) x₀),
      ← hoff, ← zpow_mul] at h
    have h' : ρ (.ofAdd ((e : ℤ) * n, 0)) = ρ 1 := by
      simpa [ρ, MonoidHom.comp_apply] using h
    simpa using congrArg (fun v => (Multiplicative.toAdd v).1) (hρ h')

variable [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  (h₁ : IsPathConnected S.pieceOne) (h₂ : IsPathConnected S.pieceTwo)

include hor hbd hflat hplanar h₁ h₂ in
/-- **The last tubed surface compresses.** -/
theorem not_tubedInjective_erase (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (T : Manifold3.BoundaryTori M 1) (C : Hyperbolic.CompleteStructure ((𝓡∂ 3).interior M))
    (hvol : C.volume < ⊤) {Ψ : Circle × Circle ≃ₜ Circle × Circle}
    (hP : ∀ q, S.torus q = T.torus 0 (Ψ q)) {a b : ℤ}
    (hΨ : ((Ψ : C(Circle × Circle, Circle × Circle)).comp
        ⟨fun u => (u, 1), by fun_prop⟩).Homotopic ⟨fun z => (z ^ a, z ^ b), by fun_prop⟩ ∨
      ((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
        ⟨fun z => (z ^ (-a), z ^ (-b)), by fun_prop⟩)
    (hmin : ∀ G' : Set M, Canon.IsSmoothTwoSidedSurface G' → IsConnected G' →
      (G' ∩ range (T.torus 0)).Nonempty → HasSlope (T.torus 0) a b G' →
      Manifold3.IsPi1Injective G' → IsCompressedWithin (T.torus 0) a b G' S.pieceOne (2 * S.num) →
      Nat.card (ConnectedComponents (T.torus 0 ⁻¹' G')) < 2 * S.num →
        Manifold3.IsBoundaryParallel G')
    (hinj : Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.surface, M)) x₀))
    (hs : ∀ k, 0 < k → S.sideStrand x₀ k ∉ (S.sideIncl x₀ (decide (Odd k))).range)
    (hmal : ∀ h, h * S.periodHom x₀ (.ofAdd (1, 0)) * h⁻¹ ∈ (S.periodHom x₀).range →
      h ∈ (S.periodHom x₀).range)
    (htwo : S.periodHom x₀ (.ofAdd (2, 0)) ≠ 1) {i : ℕ} (hi : i < S.num) :
    ¬ (S.circleKernel (Set.inclusion inter_subset_left x₀)
        (filledCircles ((Finset.range S.num).erase i))).comap (S.tubedHomOne x₀ i) ≤
      S.circleKernel (S.intoTubed (2 * i + 1) x₀)
        (filledCircles ((Finset.range S.num).erase i)) := by
  intro hle
  obtain ⟨-, ⟨ρ, hρ⟩, -⟩ := S.exists_planar_tubed hor hbd hflat x₀ hplanar (2 * i + 1)
  obtain ⟨U, hU, idx, h, -, -, -, -, hdef, -⟩ := S.exists_bandHom hor hbd x₀ h₁ h₂ hflat
    (T.isEmbedding 0) hP hΨ hmin hinj hs hmal htwo (odd_two_mul_add_one i)
  refine S.not_injective_hom_pieceOne x₀ hM T C hvol hP h₁ h₂ hflat hinj hs
    ((h.comp Monoid.Coprod.inl).comp ρ) ((injective_iff_map_eq_one _).2 fun v hv => hρ ?_)
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (ρ v)
  obtain ⟨k, hk, hgk⟩ := hdef g
  have h1 : S.tubedHomOne x₀ i (g * k) = 1 := by
    rw [show S.tubedHomOne x₀ i (g * k) = h (.inl (QuotientGroup.mk g)) from hgk.symm, hg]
    exact hv
  rw [map_one, ← hg, QuotientGroup.eq_one_iff, ← Subgroup.mul_mem_cancel_right _ hk,
    S.circleKernel_otherCircles _ hi]
  exact hle (Subgroup.mem_comap.2 (h1 ▸ one_mem _))

omit [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
include hor hbd hflat hplanar in
/-- **The last tubed surface is one circle.**  When the circles normally generate the group of
the first piece, the tree of the compression puts the group of the last tubed surface in the
powers of the circle of its strand. -/
theorem tubedHomOne_mem_zpowers_of_tree
    (htop : S.circleKernel (Set.inclusion inter_subset_left x₀ : S.pieceOne) univ = ⊤)
    {i : ℕ} (hi : i < S.num) {V : Type}
    [MulAction (FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀) ⧸
      S.circleKernel (Set.inclusion inter_subset_left x₀)
        (filledCircles ((Finset.range S.num).erase i))) V] {T : SimpleGraph V}
    (hT : IsFreeOnEdges
      (FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀) ⧸
        S.circleKernel (Set.inclusion inter_subset_left x₀)
          (filledCircles ((Finset.range S.num).erase i))) T)
    {W : Set V} (hWc : (T.induce W).Preconnected)
    (hGW : ∀ γ ∈ ((QuotientGroup.mk' (S.circleKernel (Set.inclusion inter_subset_left x₀)
      (filledCircles ((Finset.range S.num).erase i)))).comp (S.tubedHomOne x₀ i)).range,
        ∀ v ∈ W, γ • v ∈ W)
    {u v : V} (huv : T.Adj u v) (hu : u ∈ W) (hv : v ∈ W)
    (hone : ∀ ⦃x y⦄, T.Adj x y → ∃ γ : FundamentalGroup S.pieceOne
      (Set.inclusion inter_subset_left x₀) ⧸ S.circleKernel (Set.inclusion inter_subset_left x₀)
        (filledCircles ((Finset.range S.num).erase i)), s(γ • u, γ • v) = s(x, y))
    (hW : ∀ ⦃x y⦄, T.Adj x y → x ∈ W → y ∈ W →
      ∀ γ : FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀) ⧸
          S.circleKernel (Set.inclusion inter_subset_left x₀)
            (filledCircles ((Finset.range S.num).erase i)),
        γ • x ∈ W → γ • y ∈ W →
        γ ∈ ((QuotientGroup.mk' (S.circleKernel (Set.inclusion inter_subset_left x₀)
          (filledCircles ((Finset.range S.num).erase i)))).comp (S.tubedHomOne x₀ i)).range)
    (hloc : ∀ z ∈ W, IsLocallyIndicable (stabilizer
      ((QuotientGroup.mk' (S.circleKernel (Set.inclusion inter_subset_left x₀)
        (filledCircles ((Finset.range S.num).erase i)))).comp (S.tubedHomOne x₀ i)).range z))
    (hmoves : ∀ z ∈ W, QuotientGroup.mk' (S.circleKernel (Set.inclusion inter_subset_left x₀)
        (filledCircles ((Finset.range S.num).erase i))) (S.pieceLoop x₀ i) • z ≠ z)
    (d : FundamentalGroup (S.tubedAt (2 * i + 1)) (S.intoTubed (2 * i + 1) x₀)) :
    QuotientGroup.mk' (S.circleKernel (Set.inclusion inter_subset_left x₀)
        (filledCircles ((Finset.range S.num).erase i))) (S.tubedHomOne x₀ i d) ∈
      Subgroup.zpowers (QuotientGroup.mk' (S.circleKernel (Set.inclusion inter_subset_left x₀)
        (filledCircles ((Finset.range S.num).erase i))) (S.pieceLoop x₀ i)) := by
  obtain ⟨hab, -, -⟩ := S.exists_planar_tubed hor hbd hflat x₀ hplanar (2 * i + 1)
  set K := S.circleKernel (Set.inclusion inter_subset_left x₀ : S.pieceOne)
    (filledCircles ((Finset.range S.num).erase i)) with hKdef
  set F := (QuotientGroup.mk' K).comp (S.tubedHomOne x₀ i)
  let r : F.range := ⟨QuotientGroup.mk' K (S.pieceLoop x₀ i),
    FundamentalGroup.map (S.intoTubed (2 * i + 1)) x₀ (S.loop x₀ (2 * i)),
    congrArg (QuotientGroup.mk' K)
      (DFunLike.congr_fun (S.tubedHomOne_comp_intoTubed x₀ i) (S.loop x₀ (2 * i)))⟩
  obtain ⟨V₀, _, T₀, a₀, b₀, -, -, -, -, -, hN, -⟩ :=
    exists_tree_of_invariant hT F.range r hWc hGW huv hu hv hone hW hloc hmoves
  -- the group of the tubed surface is abelian there
  have hcomm : ∀ γ δ : F.range, γ * δ = δ * γ := by
    rintro ⟨_, y, rfl⟩ ⟨_, z, rfl⟩
    refine Subtype.ext (commutatorElement_eq_one_iff_mul_comm.1 ?_)
    show ⁅F y, F z⁆ = 1
    rw [← map_commutatorElement]
    refine (QuotientGroup.eq_one_iff _).2 ?_
    exact S.map_circleKernel_le_of_subset (S.tubedAt_subset_pieceOne i) _ _
      ⟨⁅y, z⁆, (S.circleKernel_otherCircles _ hi).le (hab y z), rfl⟩
  have : (Subgroup.zpowers r).Normal := ⟨fun x hx g => by
    rw [hcomm g x, mul_inv_cancel_right]; exact hx⟩
  -- and the circle normally generates the quotient
  have hall : ⊤ ≤ (Subgroup.normalClosure {(r : _ ⧸ K)}).comap (QuotientGroup.mk' K) := by
    rw [← htop]
    refine (S.circleKernel_le_of_modEq _ fun k _ =>
      exists_filledCircles_modEq S.num_pos k).trans ?_
    rw [S.circleKernel_filledCircles]
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨k, hk, rfl⟩
    by_cases hki : k = i
    · subst hki
      exact Subgroup.subset_normalClosure rfl
    · refine Subgroup.mem_comap.2 ?_
      rw [show QuotientGroup.mk' K (S.pieceLoop x₀ k) = 1 from (QuotientGroup.eq_one_iff _).2 (by
        rw [hKdef, S.circleKernel_filledCircles]
        exact Subgroup.subset_normalClosure ⟨k, Finset.mem_erase.2 ⟨hki, hk⟩, rfl⟩)]
      exact one_mem _
  obtain ⟨m, hm⟩ := Subgroup.normalClosure_le_normal
    (Set.singleton_subset_iff.2 (Subgroup.mem_zpowers r))
    (hN ⟨F d, d, rfl⟩ (hall (Subgroup.mem_top (S.tubedHomOne x₀ i d))))
  exact ⟨m, congrArg Subtype.val hm⟩

end CyclicSurgery.Split

end
