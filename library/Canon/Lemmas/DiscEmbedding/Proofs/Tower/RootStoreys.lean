/-
Storeys of every height on the sockets of a first stage over a covering.
-/
import Canon.Lemmas.DiscEmbedding.Grope.NegligibleUnion
import Canon.Lemmas.DiscEmbedding.Grope.StoreyBase
import Canon.Lemmas.DiscEmbedding.Proofs.Grope.StoreyExistence
import Canon.Lemmas.DiscEmbedding.Proofs.Tower.RootDiscs
import Canon.Lemmas.DiscEmbedding.Tower.BaseSheets
import Canon.Lemmas.DiscEmbedding.Tower.CrossingSides

/-!
# Storeys on the sockets of a first stage

Over a covering in which the interior less a first stage and what it stands on has simply
connected preimage and into which the sockets lift, dual discs at the sockets give storeys of
every height on both kinds of turned sockets.  The discs on the negative sockets are built first
and those on the positive sockets off them; the storey on the latter is completed, and the former
keep dual tori off it.  The two storeys are negligible together and leave the preimage simply
connected.

## Main results

* `DiscEmbedding.PairedDiscs.exists_rootStoreys`: the storeys.
* `DiscEmbedding.PairedDiscs.eventually_exists_rootStoreys`: the same for thin first stages with
  thickened dual spheres.
-/

open Set Metric Function Filter Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M] [IsManifold J 1 M]
  [T2Space M] [SecondCountableTopology M] [LocallyPathConnectedSpace M]
  {E : Type*} [TopologicalSpace E] {p : E → M}

namespace PairedDiscs

variable {ι : Type u} [Finite ι] {P : PairedDiscs J M ι} {X : Set M} {ε δ : ℝ}
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))} {o : Manifold.Orientation J M}

/-- **Storeys on the sockets of a first stage.** -/
theorem exists_rootStoreys (hdim : finrank ℝ EM = 4) (hP : P.PreservesOrientation ν o)
    (hXc : IsClosed X) (hX : P.AttachedTo X) (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius) (hδ : 0 < δ)
    (hδr : δ ≤ P.radius) (htube : ∀ k ∈ P.couples, Disjoint (P.tubeCore ε k) X)
    (hsock : ∀ k s, IsTube J circlePeriods (P.socket ε δ s k) ∧
      ∀ q, P.socket ε δ s k q ∈ ⋃ j, P.stage ε j ↔ q.2 = 0)
    (hp : IsCoveringMap p) (hsurj : Surjective p)
    (hs : IsSimplyConnected (p ⁻¹' (J.interior M \ (X ∪ ⋃ j, P.stage ε j))))
    (hlift : ∀ k s, ∃ L : ℂ × ℂ → E, Continuous L ∧ (∀ z w, L (z + 1, w) = L (z, w)) ∧
      ∀ q, p (L q) = P.socket ε δ s k q)
    (hdual : ∀ k s, ∃ r > (0 : ℝ), ∀ z : ℂ, |z.im| < r →
      HasDualDiscs J (J.interior M \ (X ∪ ⋃ j, P.stage ε j)) (P.socket ε δ s k) z)
    (n : ℕ) :
    ∃ (j : Bool → {k // k ∈ P.couples} → ℤ) (PA : Set (Σ ι : Type u, PlumbedDiscs J M ι))
      (A : Set M) (PB : Set (Σ ι : Type u, PlumbedDiscs J M ι)) (B : Set M),
      IsStorey J (X ∪ ⋃ i, P.stage ε i) (fun k => P.turnedSocket ε δ (j true k) true k) (n + 1)
        PA A ∧
      IsStorey J ((X ∪ ⋃ i, P.stage ε i) ∪ A)
        (fun k => P.turnedSocket ε δ (j false k) false k) (n + 1) PB B ∧
      IsNegligible (J.interior M \ (X ∪ ⋃ i, P.stage ε i)) A ∧
      IsNegligible (J.interior M \ ((X ∪ ⋃ i, P.stage ε i) ∪ A)) B ∧
      IsNegligible (J.interior M \ (X ∪ ⋃ i, P.stage ε i)) (A ∪ B) ∧
      IsSimplyConnected (p ⁻¹' (J.interior M \ ((X ∪ ⋃ i, P.stage ε i) ∪ A ∪ B))) ∧
      IsPathConnected (J.interior M \ ((X ∪ ⋃ i, P.stage ε i) ∪ A ∪ B)) := by
  set B₀ := X ∪ ⋃ i, P.stage ε i with hB₀
  have hB₀c : IsClosed B₀ := isClosed_union_stages hXc hε hεr
  have hsc : ∀ {S : Set M}, IsClosed S → IsSurfaceCovered J S →
      IsNegligible (J.interior M \ B₀) S →
      IsSimplyConnected (p ⁻¹' (J.interior M \ (B₀ ∪ S))) := fun hSc hSs hSn =>
    isSimplyConnected_preimage_of_isNegligible hdim hXc hε hεr hp hs hSc hSs hSn
  have hpc : ∀ {U : Set M}, IsSimplyConnected (p ⁻¹' U) → IsPathConnected U := fun {U} h => by
    have h' := h.isPathConnected.image hp.continuous
    rwa [image_preimage_eq _ hsurj] at h'
  have hcores : ∀ (s : Bool) (j : {k // k ∈ P.couples} → ℤ) (k : {k // k ∈ P.couples}),
      (range fun x : ℝ => P.turnedSocket ε δ (j k) s k ((x : ℂ), 0)) =
        range fun x : ℝ => P.socket ε δ s k ((x : ℂ), 0) := fun s j k =>
    congrArg range (funext fun x => (P.turnedSocket_spec (hsock k s) (j k)).2.1 _)
  have hline : ∀ s k (x : ℝ), P.socket ε δ s k ((x : ℂ), 0) ∈ B₀ := fun s k x =>
    Or.inr (((hsock k s).2 _).2 rfl)
  -- discs on the negative sockets
  obtain ⟨jB, DB, hDBX, hDBC, hDBo, hDBself, hDBneg, ⟨DTB⟩⟩ := exists_socketDiscs hdim hP hXc hX
    hε hεr hδ hδr htube hsock hp hs hlift hsurj (s := false) (A := ∅) isClosed_empty
    ⟨∅, countable_empty, by simp, empty_subset _⟩ (isNegligible_empty _) (by simp)
    (fun k => ⟨1, one_pos, by simp⟩) (fun k => by
      obtain ⟨r, hr, h⟩ := exists_hasMeridianDiscs_socket hXc hX hε hεr hδ hδr htube hsock hdual k
        false
      exact ⟨r, hr, fun z hz _ => by simpa [hB₀] using h z hz⟩)
  rw [union_empty] at hDBX DTB
  rw [sdiff_empty] at hDBneg
  set SB₁ := DB.support with hSB₁
  have hSB₁c : IsClosed SB₁ := DB.isClosed_support
  have hSB₁s : IsSurfaceCovered J SB₁ :=
    (IsSurfaceCovered.iUnion fun k => DB.isSurfaceCovered_disc k).mono
      (iUnion_mono fun k => image_mono (closedBall_subset_ball one_lt_two))
  have hSB₁A : SB₁ ∩ B₀ ⊆
      ⋃ k : {k // k ∈ P.couples}, range fun x : ℝ => P.socket ε δ false k ((x : ℂ), 0) := by
    rintro y ⟨hy, hy'⟩
    obtain ⟨k, x, hx, rfl⟩ := mem_iUnion.1 hy
    refine mem_iUnion.2 ⟨k, hcores false jB k ▸ (hDBC k).rim_eq.subset
      ⟨x, mem_sphere_zero_iff_norm.2 ((hDBX k x hx).1 hy'), rfl⟩⟩
  have hside := P.exists_crossing_side hε hεr hδ hδr hsock hSB₁c true
    ((inter_subset_inter_right _ subset_union_right).trans hSB₁A) jB fun k => by
      obtain ⟨r, hr, h⟩ := DB.exists_collar (P.turnedSocket_spec (hsock k false) (jB k)).1 (hDBC k)
      exact ⟨r, hr, fun z w hz hw hm => ⟨(h z w hz hw hm).1, (h z w hz hw hm).2.2⟩⟩
  -- discs on the positive sockets off them
  obtain ⟨jA, DA, hDAX, hDAC, hDAo, hDAself, hDAneg, ⟨DTA⟩⟩ := exists_socketDiscs hdim hP hXc hX
    hε hεr hδ hδr htube hsock hp hs hlift hsurj (s := true) hSB₁c hSB₁s hDBneg hSB₁A hside
    (fun k => by
      obtain ⟨r, hr, h⟩ := exists_hasMeridianDiscs_socket hXc hX hε hεr hδ hδr htube hsock hdual k
        true
      obtain ⟨r', hr', hs'⟩ := hside k
      refine ⟨min r r', lt_min hr hr', fun z hz hre => ?_⟩
      refine DTB.hasMeridianDiscs_diff_support hdim o hB₀c hDBX hDBneg
        (hsock k true).1.contMDiff.continuous.continuousAt (fun hm => ?_)
        (h z (hz.trans_le (min_le_left _ _)))
      obtain ⟨-, m, hm'⟩ := hs' z 0 (hz.trans_le (min_le_right _ _)) (by simpa using hr') hm
      simp only [↓reduceIte] at hre hm'
      have : (1 : ℝ) = 2 * (m : ℝ) := by linarith
      have h2 : (1 : ℤ) = 2 * m := by exact_mod_cast this
      omega)
  rw [Set.sdiff_sdiff] at hDAneg
  -- the storey on the positive sockets
  obtain ⟨PA, A, hA₁, hAneg₁, -⟩ := DTA.exists_isStorey hdim hDAo (hB₀c.union hSB₁c) hDAX
    (hpc (hsc hSB₁c hSB₁s hDBneg)) hDAself hDAneg hDAC n
  have hA : IsStorey J B₀ (fun k => P.turnedSocket ε δ (jA k) true k) (n + 1) PA A :=
    hA₁.of_base subset_union_left fun k x => by
      rw [(P.turnedSocket_spec (hsock k true) (jA k)).2.1]
      exact hline true k x
  have hAc : IsClosed A := hA.isCompact.isClosed
  have hAB : IsNegligible (J.interior M \ B₀) (SB₁ ∪ A) :=
    hDBneg.union (by rwa [Set.sdiff_sdiff])
  have hAneg : IsNegligible (J.interior M \ B₀) A := hAB.of_union (by omega)
    ((J.isOpen_interior (n := ∞) (by simp)).sdiff hB₀c) sdiff_subset hSB₁c hSB₁s hAc
  have hDBneg' : IsNegligible (J.interior M \ (B₀ ∪ A)) SB₁ := by
    rw [← Set.sdiff_sdiff]
    exact hAB.diff_of_union
  have hDBX' : DB.AttachedTo (B₀ ∪ A) := fun k x hx => by
    refine ⟨fun hm => (hDBX k x hx).1 (hm.elim id fun hmA => ?_),
      fun he => Or.inl ((hDBX k x hx).2 he)⟩
    obtain ⟨k', t, ht⟩ := mem_iUnion.1
      (hA₁.inter_eq_cores.subset ⟨hmA, Or.inr (mem_iUnion.2 ⟨k, x, hx, rfl⟩)⟩)
    rw [← ht]
    exact Or.inr (((P.turnedSocket_spec (hsock k' true) (jA k')).2.2 _).2 rfl)
  -- the storey on the negative sockets off it
  obtain ⟨DTB'⟩ := exists_dualTori_socket hdim hXc hX hε hεr hδ hδr htube hsock hp hs hlift false
    hAc hA.isSurfaceCovered hAneg (f := id) injective_id
    (subset_union_of_subset_left (fun y hy => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hA.inter_eq_cores.subset hy)
      exact mem_iUnion.2 ⟨k, hcores true jA k ▸ hk⟩) _) jB hDBX' hDBC
  obtain ⟨PB, B, hB, hBneg, -⟩ := DTB'.exists_isStorey hdim hDBo (hB₀c.union hAc) hDBX'
    (hpc (hsc hAc hA.isSurfaceCovered hAneg)) hDBself hDBneg' hDBC n
  have hall : IsNegligible (J.interior M \ B₀) (A ∪ B) :=
    hAneg.union (by rwa [Set.sdiff_sdiff])
  have hscAB : IsSimplyConnected (p ⁻¹' (J.interior M \ (B₀ ∪ A ∪ B))) := by
    rw [union_assoc]
    exact hsc (hAc.union hB.isCompact.isClosed) (hA.isSurfaceCovered.union hB.isSurfaceCovered)
      hall
  exact ⟨fun s => if s then jA else jB, PA, A, PB, B, hA, hB, hAneg, hBneg, hall, hscAB,
    hpc hscAB⟩

/-- **Storeys on thin first stages** with thickened dual spheres, over a covering in which the
couples lie on one sheet. -/
theorem eventually_exists_rootStoreys {G : Type*} [Group G] [MulAction G E]
    [LocallyPathConnectedSpace E] (hdim : finrank ℝ EM = 4) (hP : P.PreservesOrientation ν o)
    (hp : IsQuotientCoveringMap p G) (hXc : IsClosed X) (hX : P.AttachedTo X)
    {g : ι → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M}
    {c : ι → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {x : ι → ℂ}
    (hg : ∀ i, P.IsDualSphere X i (g i) (c i) (x i))
    {T : ι → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → M}
    (hT : ∀ i, ContMDiff ((𝓡 2).prod (𝓡 2)) J ∞ (T i))
    (hTb : ∀ i a, Bijective (mfderiv ((𝓡 2).prod (𝓡 2)) J (T i) (a, 0)))
    (hTg : ∀ i a, T i (a, 0) = g i a)
    (hs : IsSimplyConnected (p ⁻¹' (J.interior M \ X))) {L : ι → ℂ × ℂ → E}
    (hL : ∀ i, ContinuousOn (L i) (ball 0 2 ×ˢ ball 0 P.radius))
    (hLp : ∀ i, ∀ q ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) P.radius, p (L i q) = P.toFun i q)
    (hsheet : ∀ k ∈ P.couples, ∃ a : G, ∀ b, L k.1.1 (k.1.2 + endShift P.halfLength b, 0) =
      a • L k.2.1 (k.2.2 + endShift P.halfLength b, 0)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 32 * ε ≤ P.radius ∧
      (∀ k ∈ P.couples, Disjoint (P.tubeCore ε k) X) ∧
      IsSimplyConnected (p ⁻¹' (J.interior M \ (X ∪ ⋃ i, P.stage ε i))) ∧
      ∃ δ, 0 < δ ∧ δ ≤ P.radius ∧
        (∀ k s, IsTube J circlePeriods (P.socket ε δ s k) ∧
          ∀ q, P.socket ε δ s k q ∈ ⋃ j, P.stage ε j ↔ q.2 = 0) ∧
        ∀ n : ℕ, ∃ (j : Bool → {k // k ∈ P.couples} → ℤ)
          (PA : Set (Σ ι : Type u, PlumbedDiscs J M ι)) (A : Set M)
          (PB : Set (Σ ι : Type u, PlumbedDiscs J M ι)) (B : Set M),
          IsStorey J (X ∪ ⋃ i, P.stage ε i) (fun k => P.turnedSocket ε δ (j true k) true k)
            (n + 1) PA A ∧
          IsStorey J ((X ∪ ⋃ i, P.stage ε i) ∪ A)
            (fun k => P.turnedSocket ε δ (j false k) false k) (n + 1) PB B ∧
          IsNegligible (J.interior M \ (X ∪ ⋃ i, P.stage ε i)) A ∧
          IsNegligible (J.interior M \ ((X ∪ ⋃ i, P.stage ε i) ∪ A)) B ∧
          IsNegligible (J.interior M \ (X ∪ ⋃ i, P.stage ε i)) (A ∪ B) ∧
          IsSimplyConnected (p ⁻¹' (J.interior M \ ((X ∪ ⋃ i, P.stage ε i) ∪ A ∪ B))) ∧
          IsPathConnected (J.interior M \ ((X ∪ ⋃ i, P.stage ε i) ∪ A ∪ B)) := by
  filter_upwards [P.eventually_disjoint_tubeCores hXc hX, P.eventually_exists_sockets_lift hp hXc hX hg hs hL hLp hsheet,
    P.eventually_hasDualDiscs hXc hX hg hT hTb hTg, self_mem_nhdsWithin]
    with ε htube ⟨hεr, hsε, δ, hδ, hδr, hk⟩ ⟨_, _, hd⟩ (hε : 0 < ε)
  refine ⟨hεr, htube, hsε, δ, hδ, hδr, fun k s => (hk k s).1, fun n =>
    exists_rootStoreys hdim hP hXc hX hε hεr hδ hδr htube (fun k s => (hk k s).1) hp.isCoveringMap
      hp.surjective hsε (fun k s => (hk k s).2) (fun k s => ?_) n⟩
  exact P.hasDualDiscs_socket hε hεr hXc hX htube hδ hδr (fun k s => (hk k s).1)
    (hg k.1.1.1).norm_lt (hd k.1.1.1).1 (hd k.1.1.1).2 s

end PairedDiscs

end DiscEmbedding
