/-
Compressing a connected surface as long as possible, on fundamental groups.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.Coloured
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.Step
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.InjectiveSurface

/-!
# The group of a connected surface that is compressed

Compressing a connected smooth two-sided surface as long as possible gives a π₁-injective surface
with the same trace on the boundary.  The fundamental group of the surface maps onto the free
product of the groups of the components of the new one and a free group, over the fundamental
group of the manifold, and a loop in the trace goes to a conjugate of itself in the factor of its
component.  Two colours of the complement that meet along the trace stay.

## Main definitions

* `CyclicSurgery.Compress.SplitsOnto`: such a map of fundamental groups.

## Main results

* `CyclicSurgery.Compress.exists_splitsOnto`: the compressed surface and the map.
-/

open Set Metric Topology Function Canon
open scoped Manifold ContDiff unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk trans_assoc symm_trans refl_trans trans_refl)

noncomputable section

namespace CyclicSurgery.Compress

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {S : Set M}

/-- The group at a point of the set `S` maps onto the free product of the groups of the components
of the set `T` and a free group of finite rank, over the group of the space, and a loop on the
boundary of the manifold goes to a conjugate of itself in the factor of its component. -/
def SplitsOnto (x : S) (T : Set M) : Prop :=
  ∃ (P : Pinned T (x : M)) (n : ℕ) (letter : Fin n → FundamentalGroup M (x : M))
    (Φ : FundamentalGroup S x →* P.Group (Fin n)),
    Surjective Φ ∧
      (P.toM letter).comp Φ =
        FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) x ∧
      ∀ (a : S) (a' : T), (a : M) = a' → (a : M) ∈ manifoldBoundary 3 M → ∀ c : Quotient x a,
        ∃ (g : P.Group (Fin n)) (τ : Quotient (P.base (ConnectedComponents.mk a')) a'),
          ∀ (k : Path a a) (k' : Path a' a'), (∀ t, (k t : M) = k' t) →
            (∀ t, (k t : M) ∈ manifoldBoundary 3 M) →
              Φ (FundamentalGroup.fromPath ((c.trans (mk k)).trans c.symm)) =
                g * Monoid.Coprod.inl (P.factor (ConnectedComponents.mk a')
                  (FundamentalGroup.fromPath ((τ.trans (mk k')).trans τ.symm))) * g⁻¹

omit [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- A connected set splits onto itself. -/
theorem splitsOnto_self [PathConnectedSpace S] (x : S) : SplitsOnto x S := by
  have hone : ∀ D : ConnectedComponents S, ConnectedComponents.mk x = D := fun D => by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe D
    exact ConnectedComponents.coe_eq_coe'.2 (by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact mem_univ x)
  let P : Pinned S (x : M) := ⟨fun _ => x, hone, fun _ => Quotient.refl _⟩
  let Φ₀ : FundamentalGroup S x →* P.Group (Fin 0) :=
    Monoid.Coprod.inl.comp (P.factor (ConnectedComponents.mk x))
  refine ⟨P, 0, Fin.elim0, Φ₀, ?_, ?_, ?_⟩
  · refine MonoidHom.range_eq_top.1 (eq_top_iff.2 fun y hy => ?_)
    clear hy
    induction y using Monoid.Coprod.induction_on with
    | inl w =>
      show w ∈ Subgroup.comap Monoid.Coprod.inl Φ₀.range
      induction w using Monoid.CoprodI.induction_on with
      | one => exact Subgroup.one_mem _
      | of D g =>
        obtain rfl := hone D
        exact ⟨g, rfl⟩
      | mul u v hu hv => exact Subgroup.mul_mem _ hu hv
    | inr w =>
      rw [Subsingleton.elim w 1, map_one]
      exact Subgroup.one_mem _
    | mul u v hu hv => exact Subgroup.mul_mem _ hu hv
  · refine MonoidHom.ext fun g => ?_
    show P.toM (Fin.elim0 : Fin 0 → FundamentalGroup M (x : M))
      (Monoid.Coprod.inl (P.factor (ConnectedComponents.mk x) g)) = _
    rw [P.toM_inl]
    refine (Monoid.CoprodI.lift_of (M := fun D => FundamentalGroup S (P.base D)) _ g).trans ?_
    show FundamentalGroup.fromPath (((Quotient.refl (x : M)).trans ((FundamentalGroup.toPath g).map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)))).trans (Quotient.refl (x : M)).symm) = _
    rw [refl_trans]
    refine (congrArg
      (fun q => FundamentalGroup.fromPath (((FundamentalGroup.toPath g).map _).trans q))
      (?_ : (Quotient.refl (x : M)).symm = Quotient.refl (x : M))).trans ?_
    · rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm]
    exact congrArg FundamentalGroup.fromPath (trans_refl _)
  · intro a a' h _ c
    obtain rfl : a = a' := Subtype.ext h
    refine ⟨1, c, fun k k' hk _ => ?_⟩
    obtain rfl : k = k' := Path.ext (funext fun t => Subtype.ext (hk t))
    rw [one_mul, inv_one, mul_one]
    have key : ∀ (D : ConnectedComponents S) (g : FundamentalGroup S x),
        (Monoid.Coprod.inl (P.factor (ConnectedComponents.mk x) g) : P.Group (Fin 0)) =
          Monoid.Coprod.inl (P.factor D g) := fun D g => by
      obtain rfl := hone D
      rfl
    exact key _ _

variable [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]

/-- A splitting passes on through a compression. -/
theorem SplitsOnto.compressed {x : S} {U : Set M}
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M} (h : SplitsOnto x U)
    (hU : IsSmoothTwoSidedSurface U) (he : IsCompressionChart U e)
    (hU' : IsSmoothTwoSidedSurface (Canon.compressed U e))
    (htr : U ∩ manifoldBoundary 3 M = S ∩ manifoldBoundary 3 M) :
    SplitsOnto x (Canon.compressed U e) := by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hUm := hU.isTopologicalManifoldWithBoundary
  have hTm := hU'.isTopologicalManifoldWithBoundary
  have := hUm.locallyPathConnectedSpace
  have := hTm.locallyPathConnectedSpace
  obtain ⟨P, n, letter, Φ, hsurj, hover, htrace⟩ := h
  obtain ⟨P', ψ, hψM, hψs, hψt⟩ :=
    exists_step he hTm (centres_subset_interior he hU') hUm P
  obtain ⟨n', ⟨r⟩⟩ := Finite.exists_equiv_fin (Fin n ⊕ Crossing he)
  let ι₁ : P'.Group (Crossing he) →* P'.Group (Fin n') :=
    Monoid.Coprod.map (MonoidHom.id _) (FreeGroup.map (r ∘ Sum.inr))
  let Ψ : P.Group (Fin n) →* P'.Group (Fin n') :=
    Monoid.Coprod.lift (ι₁.comp ψ) (Monoid.Coprod.inr.comp (FreeGroup.map (r ∘ Sum.inl)))
  let letter' : Fin n' → FundamentalGroup M (x : M) :=
    Sum.elim letter (crossLetter he (x : M) P') ∘ r.symm
  have hΨs : Surjective Ψ := by
    refine MonoidHom.range_eq_top.1 (eq_top_iff.2 fun y hy => ?_)
    clear hy
    have hι : ι₁.range ≤ Ψ.range := by
      rintro _ ⟨z, rfl⟩
      obtain ⟨w, rfl⟩ := hψs z
      exact ⟨Monoid.Coprod.inl w, Monoid.Coprod.lift_apply_inl _ _ w⟩
    induction y using Monoid.Coprod.induction_on with
    | inl w => exact hι ⟨Monoid.Coprod.inl w, by simp [ι₁]⟩
    | inr w =>
      induction w using FreeGroup.induction_on with
      | C1 => rw [map_one]; exact one_mem _
      | of l =>
        obtain ⟨l | l, rfl⟩ := r.surjective l
        · exact ⟨Monoid.Coprod.inr (FreeGroup.of l), by simp [Ψ]⟩
        · exact hι ⟨Monoid.Coprod.inr (FreeGroup.of l), by simp [ι₁]⟩
      | inv_of l hl => rw [map_inv]; exact inv_mem hl
      | mul u v hu hv => rw [map_mul]; exact mul_mem hu hv
    | mul u v hu hv => exact mul_mem hu hv
  have hι₁M : (P'.toM letter').comp ι₁ = P'.toM (crossLetter he (x : M) P') := by
    refine Monoid.Coprod.hom_ext (MonoidHom.ext fun w => ?_) (FreeGroup.ext_hom _ _ fun l => ?_)
    · show P'.toM letter' (ι₁ (Monoid.Coprod.inl w)) =
        P'.toM (crossLetter he (x : M) P') (Monoid.Coprod.inl w)
      rw [Monoid.Coprod.map_apply_inl, MonoidHom.id_apply, P'.toM_inl, P'.toM_inl]
    · show P'.toM letter' (ι₁ (Monoid.Coprod.inr (FreeGroup.of l))) =
        P'.toM (crossLetter he (x : M) P') (Monoid.Coprod.inr (FreeGroup.of l))
      rw [Monoid.Coprod.map_apply_inr, FreeGroup.map.of, P'.toM_inr_of, P'.toM_inr_of]
      simp [letter']
  have hΨM : (P'.toM letter').comp Ψ = P.toM letter := by
    refine Monoid.Coprod.hom_ext (MonoidHom.ext fun w => ?_) (FreeGroup.ext_hom _ _ fun l => ?_)
    · show P'.toM letter' (Ψ (Monoid.Coprod.inl w)) = P.toM letter (Monoid.Coprod.inl w)
      rw [Monoid.Coprod.lift_apply_inl, P.toM_inl, ← hψM, MonoidHom.comp_apply,
        MonoidHom.comp_apply, ← hι₁M]
      rfl
    · show P'.toM letter' (Ψ (Monoid.Coprod.inr (FreeGroup.of l))) =
        P.toM letter (Monoid.Coprod.inr (FreeGroup.of l))
      rw [Monoid.Coprod.lift_apply_inr, MonoidHom.comp_apply, FreeGroup.map.of, P'.toM_inr_of,
        P.toM_inr_of]
      simp [letter']
  refine ⟨P', n', letter', Ψ.comp Φ, hΨs.comp hsurj, ?_, ?_⟩
  · rw [← MonoidHom.comp_assoc, hΨM, hover]
  intro a a' ha hab c
  have haU : (a : M) ∈ U := (htr.symm.subset ⟨a.2, hab⟩).1
  have hnt : ∀ {y : M}, y ∈ manifoldBoundary 3 M → y ∉ e.target := fun hy hyt => by
    rw [manifoldBoundary_eq_boundary] at hy
    exact disjoint_left.1 (𝓡∂ 3).disjoint_interior_boundary (he.target_subset hyt) hy
  obtain ⟨g, τ, hg⟩ := htrace a ⟨a, haU⟩ rfl hab c
  obtain ⟨g', hg'⟩ := hψt (ConnectedComponents.mk ⟨a, haU⟩) ⟨a, haU⟩ a' ha (hnt hab) τ
  refine ⟨Ψ g * ι₁ g', P'.toPoint a', fun k k' hk hkb => ?_⟩
  let k₁ : Path (⟨a, haU⟩ : U) ⟨a, haU⟩ :=
    { toFun := fun t => ⟨k t, (htr.symm.subset ⟨(k t).2, hkb t⟩).1⟩
      source' := Subtype.ext (show (k 0 : M) = (a : M) by rw [k.source])
      target' := Subtype.ext (show (k 1 : M) = (a : M) by rw [k.target]) }
  have hv : (P'.value (mk k'))⁻¹ = P'.factor (ConnectedComponents.mk a')
      (FundamentalGroup.fromPath (((P'.toPoint a').trans (mk k')).trans (P'.toPoint a').symm)) := by
    show (pinValue P'.base _ _ _)⁻¹ = _
    rw [pinValue_self, conjLoop, map_inv, inv_inv]
    rfl
  have hι₁ : ∀ w, ι₁ (Monoid.Coprod.inl w) = Monoid.Coprod.inl w := fun w => by simp [ι₁]
  have h1 := hg' k₁ k' hk fun t => hnt (hkb t)
  rw [MonoidHom.comp_apply, hg k k₁ (fun _ => rfl) hkb, ← hv]
  simp only [map_mul, map_inv]
  rw [Monoid.Coprod.lift_apply_inl, MonoidHom.comp_apply, h1]
  simp only [map_mul, map_inv, hι₁]
  group

/-- **Compressing as long as possible, on fundamental groups.** -/
theorem exists_splitsOnto (hS : IsSmoothTwoSidedSurface S) [PathConnectedSpace S] (x : S) :
    ∃ T, IsSmoothTwoSidedSurface T ∧
      T ∩ manifoldBoundary 3 M = S ∩ manifoldBoundary 3 M ∧
      Canon.IsPi1Injective T ∧ SplitsOnto x T ∧
      (IsTwoColoured S (manifoldBoundary 3 M) → IsTwoColoured T (manifoldBoundary 3 M)) := by
  suffices h : ∀ m : ℕ ×ₗ ℕ, ∀ U : Set M, surfaceMeasure U = m → IsSmoothTwoSidedSurface U →
      U ∩ manifoldBoundary 3 M = S ∩ manifoldBoundary 3 M → SplitsOnto x U →
      ∃ T, IsSmoothTwoSidedSurface T ∧ T ∩ manifoldBoundary 3 M = S ∩ manifoldBoundary 3 M ∧
        Canon.IsPi1Injective T ∧ SplitsOnto x T ∧
        (IsTwoColoured U (manifoldBoundary 3 M) → IsTwoColoured T (manifoldBoundary 3 M)) from
    h _ S rfl hS rfl (splitsOnto_self x)
  intro m
  induction m using WellFoundedLT.induction with
  | _ m ih =>
    rintro U rfl hU htr hsp
    by_cases hinj : Canon.IsPi1Injective U
    · exact ⟨U, hU, htr, hinj, hsp, id⟩
    obtain ⟨e, he, hU', hlt⟩ := hU.exists_compressionChart_of_not_isPi1Injective hinj
    obtain ⟨T, hT, htr', hi, hsp', hcol⟩ := ih _ hlt _ rfl hU'
      (he.compressed_inter_boundary.trans htr) (hsp.compressed hU he hU' htr)
    refine ⟨T, hT, htr', hi, hsp', fun hc => hcol (isTwoColoured_compressed he hU'.1 x (fun y hy =>
      ?_) hc)⟩
    exact ((PathConnectedSpace.joined x ⟨y, (htr.le hy).1⟩).map continuous_subtype_val)

end CyclicSurgery.Compress

end
