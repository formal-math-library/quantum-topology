/-
The annulus lemma for a band without a smooth level.
-/
import Canon.Bridge.Proofs.AnnulusLemma.Annulus
import Canon.Bridge.Proofs.AnnulusLemma.BandLevel
import Canon.Bridge.Proofs.AnnulusLemma.CylinderSides

/-!
# The annulus lemma for any band

A band shrunk off a path round it has a parallel band with a smooth level. The sides of the
parallel are joined to those of the band in it, so the abelian subgroup, the element across the
band and the loop pass to the parallel, to which the annulus lemma applies.

## Main results

* `AnnulusLemma.exists_parallel_annulus_of_band`
-/

open Set Function Topology
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (IsSmoothTwoSidedSurface IsPi1Injective manifoldBoundary)
open scoped Manifold ContDiff

noncomputable section

namespace AnnulusLemma

variable {X : Type} [TopologicalSpace X]

/-- A path in a band from the base point goes round the core and then straight. -/
theorem exists_zpow_bandArc (η : C(Circle × ℝ, X)) (hη : IsEmbedding η) {t : ℝ}
    (ν : Path (η (1, 0)) (η (1, t))) (hν : ∀ u, ν u ∈ range η) :
    ∃ n : ℤ, qmk ν = (coreClass η ^ n).toPath.trans (qmk (bandArc η t)) := by
  have hmem : ∀ u, (ν.trans (bandArc η t).symm) u ∈ range η := fun u => by
    have hu := mem_range_self (f := ν.trans (bandArc η t).symm) u
    rw [Path.trans_range, Path.symm_range] at hu
    rcases hu with ⟨w, hw⟩ | ⟨w, hw⟩
    exacts [hw ▸ hν w, hw ▸ bandArc_mem η t w]
  obtain ⟨n, hn⟩ := fromPath_mem_zpowers_of_range η hη (0 : ℝ) _ hmem
  refine ⟨n, ?_⟩
  have hn' : (coreClass η ^ n).toPath = qmk (ν.trans (bandArc η t).symm) := hn
  rw [hn', Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

/-- Conjugation by a path with the base point renamed. -/
theorem conj_cast {x x' y : X} (h : x = x') (α : Path x' y) (g : FundamentalGroup X y) :
    ((qmk (α.cast h rfl)).trans g.toPath).trans (qmk (α.cast h rfl)).symm =
      (((qmk α).trans g.toPath).trans (qmk α).symm).cast h h := by
  subst h
  simp

/-- Renaming the base point commutes with inversion. -/
theorem inv_cast {x x' : X} (h : x = x') (g : FundamentalGroup X x') :
    FundamentalGroup.fromPath (g⁻¹.toPath.cast h h) =
      (FundamentalGroup.fromPath (g.toPath.cast h h))⁻¹ := by
  subst h
  simp

/-- A path between points of the band is carried to a path between the sides of a parallel, and
the element that it gives to one that differs by powers of the core. -/
theorem exists_transfer_path (η₀ η : C(Circle × ℝ, X)) (hη₀ : IsEmbedding η₀)
    (α : Path (η₀ (1, 0)) (η (1, 0))) (hα : ∀ u, α u ∈ range η₀) (hsub : range η ⊆ range η₀)
    {D : Set X} (hD : range η₀ \ η '' {z | z.2 = 0} ⊆ D) {t t' : ℝ}
    (π : Path (η₀ (1, t)) (η₀ (1, t'))) (hπ : ∀ u, π u ∈ D)
    (h₁ : JoinedIn (range η₀ \ η '' {z | z.2 = 0}) (η₀ (1, t)) (η (1, -1)))
    (h₂ : JoinedIn (range η₀ \ η '' {z | z.2 = 0}) (η₀ (1, t')) (η (1, 1))) :
    ∃ π' : Path (η (1, -1)) (η (1, 1)), (∀ u, π' u ∈ D) ∧ ∃ i j : ℤ,
      FundamentalGroup.fundamentalGroupMulEquivOfPath α.symm (FundamentalGroup.fromPath
          (((qmk (bandArc η (-1))).trans (qmk π')).trans (qmk (bandArc η 1)).symm)) =
        coreClass η₀ ^ i * FundamentalGroup.fromPath
          (((qmk (bandArc η₀ t)).trans (qmk π)).trans (qmk (bandArc η₀ t')).symm) *
            coreClass η₀ ^ j := by
  obtain ⟨σ, hσ⟩ := h₁
  obtain ⟨σ', hσ'⟩ := h₂
  refine ⟨(σ.symm.trans π).trans σ', fun u => ?_, ?_⟩
  · have hu := mem_range_self (f := (σ.symm.trans π).trans σ') u
    rw [Path.trans_range, Path.trans_range, Path.symm_range] at hu
    rcases hu with (⟨w, hw⟩ | ⟨w, hw⟩) | ⟨w, hw⟩
    exacts [hw ▸ hD (hσ w), hw ▸ hπ w, hw ▸ hD (hσ' w)]
  have hin : ∀ {r r' : ℝ} (τ : Path (η₀ (1, r')) (η (1, r))), (∀ u, τ u ∈ range η₀) →
      ∀ u, ((α.trans (bandArc η r)).trans τ.symm) u ∈ range η₀ := fun {r r'} τ hτ u => by
    have hu := mem_range_self (f := (α.trans (bandArc η r)).trans τ.symm) u
    rw [Path.trans_range, Path.trans_range, Path.symm_range] at hu
    rcases hu with (⟨w, hw⟩ | ⟨w, hw⟩) | ⟨w, hw⟩
    exacts [hw ▸ hα w, hw ▸ hsub (bandArc_mem η r w), hw ▸ hτ w]
  obtain ⟨n, hn⟩ := exists_zpow_bandArc η₀ hη₀ _ (hin σ fun u => (hσ u).1)
  obtain ⟨n', hn'⟩ := exists_zpow_bandArc η₀ hη₀ _ (hin σ' fun u => (hσ' u).1)
  refine ⟨-n', n, (mulEquivOfPath_symm_apply α _).trans ?_⟩
  rw [zpow_neg]
  show ((qmk α).trans (((qmk (bandArc η (-1))).trans (qmk ((σ.symm.trans π).trans σ'))).trans
      (qmk (bandArc η 1)).symm)).trans (qmk α).symm =
    (coreClass η₀ ^ n).toPath.trans
      ((((qmk (bandArc η₀ t)).trans (qmk π)).trans (qmk (bandArc η₀ t')).symm).trans
        (coreClass η₀ ^ n').toPath.symm)
  have e : (((coreClass η₀ ^ n).toPath.trans (qmk (bandArc η₀ t))).trans (qmk π)).trans
      ((coreClass η₀ ^ n').toPath.trans (qmk (bandArc η₀ t'))).symm =
      (coreClass η₀ ^ n).toPath.trans
      ((((qmk (bandArc η₀ t)).trans (qmk π)).trans (qmk (bandArc η₀ t')).symm).trans
        (coreClass η₀ ^ n').toPath.symm) := by
    simp only [symm_trans_eq, Path.Homotopic.Quotient.trans_assoc]
  rw [← e, ← hn, ← hn']
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, symm_trans_eq,
    Canon.quotient_symm_symm, Path.Homotopic.Quotient.trans_assoc]

variable [T2Space X] [CompactSpace X] [PathConnectedSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]

/-- **The annulus lemma for any band.** Only the elements of the abelian subgroup `A` commensurate
the core of the band `η₀`, and the loop `l` in the open part `R₀` of the collared region `R` is
carried to a non-zero power of the core. Then an annulus runs from a parallel of the core in the
band to the neighbourhood `Rp` of `R`, and non-zero powers of its far rim and of `l` are conjugate
along a path in `Rp`. -/
theorem exists_parallel_annulus_of_band (hX : TorusTheorem.IsBoundedPiece X)
    (η₀ : C(Circle × ℝ, X)) (hη₀ : IsEmbedding η₀) (hη₀B : range η₀ ⊆ manifoldBoundary 3 X)
    (hη₀o : IsOpen (Subtype.val ⁻¹' range η₀ : Set (manifoldBoundary 3 X)))
    (hord : ¬ IsOfFinOrder (coreClass η₀))
    {R R₀ Rp : Set X} (hRc : IsCompact R) (hRRp : R ⊆ Rp) (hRpB : Rp ⊆ manifoldBoundary 3 X)
    (hRpo : IsOpen (Subtype.val ⁻¹' Rp : Set (manifoldBoundary 3 X)))
    (hdisj : Disjoint (range η₀) Rp)
    (hinj : ∀ y : Rp, Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Rp, X)) y))
    {κ : Type*} {c : κ → Circle × ℝ → X} (hc : ∀ i, IsEmbedding (c i))
    (hcRp : ∀ i, range (c i) ⊆ Rp)
    (hco : ∀ i, IsOpen (Subtype.val ⁻¹' range (c i) : Set (manifoldBoundary 3 X)))
    (hcinj : ∀ i, Injective (FundamentalGroup.map (⟨c i, (hc i).continuous⟩ : C(Circle × ℝ, X))
      (1, 0)))
    (hcR : ∀ i z, c i z ∈ R ↔ z.2 ≤ 0)
    (hcov : ∀ x ∈ R, (∃ i, x ∈ range (c i)) ∨
      ∃ V, IsOpen V ∧ x ∈ V ∧ V ∩ manifoldBoundary 3 X ⊆ R)
    (hRpc : ∀ y ∈ Rp, y ∈ R ∨ ∃ i, y ∈ range (c i))
    (hrim : ∀ y ∈ Rp, ∃ i, (connectedComponentIn Rp y ∩ range (c i)).Nonempty)
    {A : Subgroup (FundamentalGroup X (η₀ (1, 0)))} {b : FundamentalGroup X (η₀ (1, 0))}
    (haA : coreClass η₀ ∈ A) (hbA : b ∈ A) (hcomm : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
    (hgen : ∀ g ∈ A, ∃ i j : ℤ, g = coreClass η₀ ^ i * b ^ j)
    (hb : (∃ π : Path (η₀ (1, -1)) (η₀ (1, 1)),
      (∀ u, π u ∈ manifoldBoundary 3 X \ (Rp ∪ η₀ '' {z | z.2 = 0})) ∧
      b = FundamentalGroup.fromPath (((qmk (bandArc η₀ (-1))).trans (qmk π)).trans
        (qmk (bandArc η₀ 1)).symm)) ∨ b = 1)
    (hmal : ∀ (g : FundamentalGroup X (η₀ (1, 0))) (i j : ℤ), i ≠ 0 →
      g * coreClass η₀ ^ i * g⁻¹ = coreClass η₀ ^ j → g ∈ A)
    (hR₀ : R₀ ⊆ R) (hR₀o : IsOpen (Subtype.val ⁻¹' R₀ : Set (manifoldBoundary 3 X)))
    {y : X} (l : Path y y) (hl : ∀ u, l u ∈ R₀) (β : Path (η₀ (1, 0)) y) {m : ℤ} (hm : m ≠ 0)
    (hlβ : FundamentalGroup.fromPath (((qmk β).trans (qmk l)).trans (qmk β).symm) =
      coreClass η₀ ^ m) :
    ∃ (η : C(Circle × ℝ, X)) (α : Path (η₀ (1, 0)) (η (1, 0))) (S : Set X) (t : ℝ)
      (E : Circle × unitInterval ≃ₜ ↥S) (r : C(Circle, X)) (ρ : Path y (r 1)) (i j : ℤ),
      IsEmbedding η ∧ range η ⊆ range η₀ ∧ (∀ u, α u ∈ range η₀) ∧
      (FundamentalGroup.fromPath (((qmk α).trans (coreClass η).toPath).trans (qmk α).symm) =
          coreClass η₀ ∨
        FundamentalGroup.fromPath (((qmk α).trans (coreClass η).toPath).trans (qmk α).symm) =
          (coreClass η₀)⁻¹) ∧
      IsSmoothTwoSidedSurface S ∧ IsPi1Injective S ∧
      (∀ z, (E (z, 0) : X) = η (z, t)) ∧
      (∀ q, (E q : X) ∈ manifoldBoundary 3 X ↔ q.2 = 0 ∨ q.2 = 1) ∧
      (∀ z, r z = E (z, 1)) ∧ (∀ z, r z ∈ Rp) ∧ (∀ u, ρ u ∈ Rp) ∧ i ≠ 0 ∧ j ≠ 0 ∧
      FundamentalGroup.fromPath
          (((qmk ρ).trans (Canon.curveClass r).toPath).trans (qmk ρ).symm) ^ i =
        FundamentalGroup.fromPath (qmk l) ^ j := by
  classical
  -- the band shrunk off the path round it
  obtain ⟨K, hKc, hK, hKπ⟩ : ∃ K : Set X, IsCompact K ∧ Disjoint K (η₀ '' {z | z.2 = 0}) ∧
      ((∃ π : Path (η₀ (1, -1)) (η₀ (1, 1)), range π ⊆ K ∧
        (∀ u, π u ∈ manifoldBoundary 3 X \ Rp) ∧
        b = FundamentalGroup.fromPath (((qmk (bandArc η₀ (-1))).trans (qmk π)).trans
          (qmk (bandArc η₀ 1)).symm)) ∨ b = 1) := by
    rcases hb with ⟨π, hπ, hbπ⟩ | hb
    · refine ⟨range π, isCompact_range π.continuous, ?_, Or.inl ⟨π, Subset.rfl, fun u =>
        ⟨(hπ u).1, fun h => (hπ u).2 (Or.inl h)⟩, hbπ⟩⟩
      rw [Set.disjoint_left]
      rintro _ ⟨u, rfl⟩ h
      exact (hπ u).2 (Or.inr h)
    · exact ⟨∅, isCompact_empty, disjoint_bot_left, Or.inr hb⟩
  have hO : IsOpen (Subtype.val ⁻¹' (η₀ '' {z | |z.2| < 1} \ K) :
      Set (manifoldBoundary 3 X)) := by
    obtain ⟨U, hU, hUe⟩ := hη₀.isInducing.isOpen_iff.1
      (isOpen_lt (by fun_prop) continuous_const : IsOpen {z : Circle × ℝ | |z.2| < 1})
    have e : (Subtype.val ⁻¹' (η₀ '' {z | |z.2| < 1}) : Set (manifoldBoundary 3 X)) =
        Subtype.val ⁻¹' range η₀ ∩ Subtype.val ⁻¹' U := by
      ext x
      constructor
      · rintro ⟨z, hz, he⟩
        exact ⟨⟨z, he⟩, show x.1 ∈ U from he ▸ hUe.ge hz⟩
      · rintro ⟨⟨z, he⟩, hxU⟩
        exact ⟨z, hUe.le (show η₀ z ∈ U from he.symm ▸ hxU), he⟩
    rw [preimage_sdiff, e]
    exact (hη₀o.inter (hU.preimage continuous_subtype_val)).sdiff
      (hKc.isClosed.preimage continuous_subtype_val)
  obtain ⟨η₁, hη₁, hη₁sub, hη₁O, hη₁o, hη₁0, -⟩ := exists_band_subset η₀ hη₀ hη₀B hη₀o hO
    fun z => ⟨⟨(z, 0), show |(0 : ℝ)| < 1 by simp, rfl⟩,
      fun h => Set.disjoint_left.1 hK h ⟨(z, 0), rfl, rfl⟩⟩
  obtain ⟨η, U, σ, φ, α₁, hη, hηsub, hηo, hlev, hα₁, hclass₁⟩ :=
    exists_bandLevel η₁ hη₁ (hη₁sub.trans hη₀B) hη₁o
  -- the parallel seen from the base point of the band
  have hbase : η₀ (1, 0) = η₁ (1, 0) := (hη₁0 1).symm
  let α : Path (η₀ (1, 0)) (η (1, 0)) := α₁.cast hbase rfl
  have hα : ∀ u, α u ∈ range η₀ := fun u => hη₁sub (hα₁ u)
  have hsub : range η ⊆ range η₀ := hηsub.trans hη₁sub
  set ψ := FundamentalGroup.fundamentalGroupMulEquivOfPath α.symm with hψdef
  set a := coreClass η₀ with ha
  have hψ : ∀ g, ψ g = FundamentalGroup.fromPath
      (((qmk α).trans g.toPath).trans (qmk α).symm) := fun g => mulEquivOfPath_symm_apply α g
  have hcore₁ : FundamentalGroup.fromPath ((coreClass η₁).toPath.cast hbase hbase) = a := by
    show (qmk (Canon.circlePath.map (η₁.comp ((ContinuousMap.id Circle).prodMk
      (.const Circle (0 : ℝ)))).continuous) : Quotient (η₁ (1, 0)) (η₁ (1, 0))).cast hbase hbase =
      (qmk (Canon.circlePath.map (η₀.comp ((ContinuousMap.id Circle).prodMk
      (.const Circle (0 : ℝ)))).continuous) : Quotient (η₀ (1, 0)) (η₀ (1, 0)))
    refine (Path.Homotopic.Quotient.mk_cast _ _ _).symm.trans ?_
    exact congrArg qmk (Path.ext (funext fun u => hη₁0 _))
  have hclass : ψ (coreClass η) = a ∨ ψ (coreClass η) = a⁻¹ := by
    rw [hψ, conj_cast hbase α₁ (coreClass η)]
    refine hclass₁.imp (fun h => ?_) fun h => ?_
    · rw [← hcore₁]
      exact congrArg (fun g : FundamentalGroup X (η₁ (1, 0)) =>
        FundamentalGroup.fromPath (g.toPath.cast hbase hbase)) h
    · rw [← hcore₁, ← inv_cast hbase]
      exact congrArg (fun g : FundamentalGroup X (η₁ (1, 0)) =>
        FundamentalGroup.fromPath (g.toPath.cast hbase hbase)) h
  obtain ⟨ε, hε, hψa⟩ : ∃ ε : ℤ, ε * ε = 1 ∧ ψ (coreClass η) = a ^ ε :=
    hclass.elim (fun h => ⟨1, one_mul 1, by rw [h, zpow_one]⟩)
      fun h => ⟨-1, by norm_num, by rw [h, zpow_neg_one]⟩
  have hε0 : ε ≠ 0 := fun h => by rw [h] at hε; norm_num at hε
  have hordη : ¬ IsOfFinOrder (coreClass η) := fun h => hord <| by
    have h' := ψ.toMonoidHom.isOfFinOrder h
    rw [MulEquiv.coe_toMonoidHom, hψa] at h'
    obtain ⟨k, hk, hk1⟩ := isOfFinOrder_iff_zpow_eq_one.1 h'
    exact isOfFinOrder_iff_zpow_eq_one.2 ⟨ε * k, mul_ne_zero hε0 hk, by rwa [zpow_mul]⟩
  have hηO : range η ⊆ η₀ '' {z | |z.2| < 1} \ K := hηsub.trans hη₁O
  have hh : ∀ z w, η₀ w = η (z, 0) → |w.2| < 1 := fun z w hw => by
    obtain ⟨w', hw', he⟩ := (hηO (mem_range_self (z, (0 : ℝ)))).1
    rwa [hη₀.injective (hw.trans he.symm)]
  obtain ⟨s, hs, hj₂, hj₁⟩ := exists_side_of_parallel η₀ η hη₀ hη₀B hη hsub hηo
    (fun h => hordη (h ▸ IsOfFinOrder.one)) hh
  have hDη : range η₀ \ η '' {z | z.2 = 0} ⊆
      manifoldBoundary 3 X \ (Rp ∪ η '' {z | z.2 = 0}) := fun x hx =>
    ⟨hη₀B hx.1, fun h => h.elim (fun h' => hdisj.le_bot ⟨hx.1, h'⟩) hx.2⟩
  -- the element across the parallel
  obtain ⟨b', hb', f, hf, hψb⟩ : ∃ b' : FundamentalGroup X (η (1, 0)),
      ((∃ π : Path (η (1, -1)) (η (1, 1)),
        (∀ u, π u ∈ manifoldBoundary 3 X \ (Rp ∪ η '' {z | z.2 = 0})) ∧
        b' = FundamentalGroup.fromPath (((qmk (bandArc η (-1))).trans (qmk π)).trans
          (qmk (bandArc η 1)).symm)) ∨ b' = 1) ∧
      ∃ f : ℤ, f * f = 1 ∧ ∃ i j : ℤ, ψ b' = a ^ i * b ^ f * a ^ j := by
    rcases hKπ with ⟨π, hπK, hπ, hbπ⟩ | hb1
    · have hπD : ∀ u, π u ∈ manifoldBoundary 3 X \ (Rp ∪ η '' {z | z.2 = 0}) := fun u =>
        ⟨(hπ u).1, fun h => h.elim (hπ u).2 fun h' =>
          (hηO (image_subset_range _ _ h')).2 (hπK (mem_range_self u))⟩
      rcases hs with rfl | rfl
      · obtain ⟨π', hπ', i, j, hij⟩ :=
          exists_transfer_path η₀ η hη₀ α hα hsub hDη π hπD hj₁ hj₂
        exact ⟨_, Or.inl ⟨π', hπ', rfl⟩, 1, one_mul 1, i, j, by rw [zpow_one, hbπ]; exact hij⟩
      · rw [neg_neg] at hj₁
        obtain ⟨π', hπ', i, j, hij⟩ := exists_transfer_path η₀ η hη₀ α hα hsub hDη π.symm
          (fun u => by simpa using hπD (unitInterval.symm u)) hj₁ hj₂
        refine ⟨_, Or.inl ⟨π', hπ', rfl⟩, -1, by norm_num, i, j, hij.trans ?_⟩
        rw [zpow_neg_one, hbπ]
        refine congrArg (a ^ i * · * a ^ j) ?_
        show ((qmk (bandArc η₀ 1)).trans (qmk π.symm)).trans (qmk (bandArc η₀ (-1))).symm =
          (((qmk (bandArc η₀ (-1))).trans (qmk π)).trans (qmk (bandArc η₀ 1)).symm).symm
        simp only [Path.Homotopic.Quotient.mk_symm, symm_trans_eq, Canon.quotient_symm_symm,
          Path.Homotopic.Quotient.trans_assoc]
    · exact ⟨1, Or.inr rfl, 1, one_mul 1, 0, 0,
        by rw [hb1, map_one, one_zpow, zpow_zero, one_mul, one_mul]⟩
  obtain ⟨i₀, j₀, hψb⟩ := hψb
  -- the subgroup and the loop seen from the parallel
  have hb'A : ψ b' ∈ A :=
    hψb ▸ A.mul_mem (A.mul_mem (A.zpow_mem haA _) (A.zpow_mem hbA _)) (A.zpow_mem haA _)
  have hgen' : ∀ g ∈ A.comap ψ.toMonoidHom, ∃ i j : ℤ, g = coreClass η ^ i * b' ^ j := by
    intro g hg
    obtain ⟨i, j, hij⟩ := hgen _ (Subgroup.mem_comap.1 hg)
    refine ⟨ε * (i - f * j * (i₀ + j₀)), f * j, ψ.injective ?_⟩
    rw [map_mul, map_zpow, map_zpow, hψa, hψb, ← zpow_mul, ← mul_assoc ε ε, hε, one_mul]
    have h1 : a ^ i₀ * b ^ f * a ^ j₀ = a ^ (i₀ + j₀) * b ^ f := by
      rw [mul_assoc, hcomm _ (A.zpow_mem hbA f) _ (A.zpow_mem haA j₀), ← mul_assoc, ← zpow_add]
    have h2 : Commute (a ^ (i₀ + j₀)) (b ^ f) :=
      hcomm _ (A.zpow_mem haA _) _ (A.zpow_mem hbA _)
    rw [h1, h2.mul_zpow, ← zpow_mul, ← zpow_mul, ← mul_assoc, ← zpow_add, ← mul_assoc f f, hf,
      one_mul, show i - f * j * (i₀ + j₀) + (i₀ + j₀) * (f * j) = i by ring]
    exact hij
  have hlβ' : FundamentalGroup.fromPath (((qmk (α.symm.trans β)).trans (qmk l)).trans
      (qmk (α.symm.trans β)).symm) = coreClass η ^ (ε * m) := ψ.injective <| by
    rw [map_zpow, hψa, ← zpow_mul, ← mul_assoc, hε, one_mul, hψ, ← hlβ]
    refine congrArg FundamentalGroup.fromPath ?_
    show ((qmk α).trans (((qmk (α.symm.trans β)).trans (qmk l)).trans
      (qmk (α.symm.trans β)).symm)).trans (qmk α).symm = _
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, symm_trans_eq,
      Canon.quotient_symm_symm, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
    rw [← Path.Homotopic.Quotient.trans_assoc (qmk α) (qmk α).symm,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  obtain ⟨S, t, E, r, ρ, i, j, hS, hSi, hE, hEB, hr, hrR, hρ, hi, hj, hij⟩ :=
    exists_parallel_annulus hX η hη (hsub.trans hη₀B) hηo hordη hlev hRc hRRp hRpB hRpo
      (hdisj.mono_left hsub) hinj hc hcRp hco hcinj hcR hcov hRpc hrim
      (A := A.comap ψ.toMonoidHom) (b := b')
      (show ψ (coreClass η) ∈ A from hψa ▸ A.zpow_mem haA ε) hb'A
      (fun x hx z hz => ψ.injective (by rw [map_mul, map_mul]; exact hcomm _ hx _ hz)) hgen' hb'
      (fun g i j hi' he => hmal (ψ g) (ε * i) (ε * j) (mul_ne_zero hε0 hi') (by
        have := congrArg ψ he
        rwa [map_mul, map_mul, map_inv, map_zpow, map_zpow, hψa, ← zpow_mul, ← zpow_mul] at this))
      hR₀ hR₀o l hl (α.symm.trans β) (mul_ne_zero hε0 hm) hlβ'
  exact ⟨η, α, S, t, E, r, ρ, i, j, hη, hsub, hα, hψ (coreClass η) ▸ hclass, hS, hSi, hE, hEB,
    hr, hrR, hρ, hi, hj, hij⟩

end AnnulusLemma
