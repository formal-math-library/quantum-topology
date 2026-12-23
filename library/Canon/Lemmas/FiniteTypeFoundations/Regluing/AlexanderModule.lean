import Canon.Alexander.NormalizedPolynomial
import Canon.Lemmas.Alexander.CutAlongCollar
import Canon.Lemmas.Alexander.SpacePolynomial
import Canon.Lemmas.FiniteTypeFoundations.Regluing.Homology
import Canon.Lemmas.FiniteTypeFoundations.Regluing.Spanned
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.RingTheory.ModuleOrderTransport

/-!
# The cut complement of a spanned knot in a regluing

In a regluing the knot of a spanned model bounds the pushed piece, which has a collar in the
knot complement.  Alexander modules of cuts are universal for their relations, so modules with
isomorphic relations are isomorphic.

## Main definitions

* `IsRegluingData.cutCompl`: the complement of the pushed piece in the knot complement;
* `IsRegluingData.pushCollar`: the collar of the pushed piece there.

## Main results

* `exists_linearEquiv_of_universal`: universal cut modules with the same relations are
  isomorphic.
-/

open LaurentPolynomial Set Topology FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Regluing

/-- The class transport of a closed curve is the class of any element representing it. -/
theorem classTransport_circleLoop {X : Type} [TopologicalSpace X] [PathConnectedSpace X] {x : X}
    {g : FundamentalGroup X x} {γ : C(Circle, X)} (h : RepresentsLoop g γ) :
    (classTransport x).toFun (circleLoop γ) = Abelianization.of g := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  rw [fundamentalGroupMulEquivOfPath_apply, ← hp, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_trans] at hq
  have e := (classTransport x).map_homotopic (Path.Homotopic.Quotient.exact hq)
  rw [PathTransport.map_trans, PathTransport.map_trans, PathTransport.toFun_symm,
    classTransport_apply, mul_left_comm, inv_mul_cancel, mul_one] at e
  rw [← e, hp]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]
  {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N} {H₁ H₂ : Set M}
  {j₁ j₂ : M → N} {τ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)} {D : TwistModel oM H₁ H₂ τ}
  {c : ↥(H₁ ∩ H₂) × ℝ → M} {B : Set ↥(H₁ ∩ H₂)}

omit [T2Space M] in
/-- A manifold is its own regluing by the identity. -/
theorem isRegluingData_id (hs : Manifold3.IsTwoSidedSplitting H₁ H₂) :
    IsRegluingData oM H₁ H₂ id oM id id where
  isClosedEmbedding_fst := hs.1.isClosedEmbedding_subtypeVal
  isClosedEmbedding_snd := hs.2.1.isClosedEmbedding_subtypeVal
  cover := by simpa using hs.2.2.1
  inter_eq := by simp
  glue _ := rfl
  smooth_snd _ _ := contMDiffAt_id
  smooth_fst _ _ := contMDiffAt_id
  preservesAt _ _ := oM.preservesAt_id _
  preservesAt_snd _ _ := oM.preservesAt_id _

omit [T2Space M] in
/-- The knot of a spanned model is in the cut. -/
theorem TwistModel.IsSpanned.carrier_subset_cutSet (hsp : D.IsSpanned c B) :
    D.knot.carrier ⊆ cutSet c B := by
  rw [hsp.carrier_eq]
  exact image_mono (prod_mono frontier_subset_closure subset_rfl)

variable {ψ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)}

/-- The complement of the pushed piece in the knot complement. -/
def IsRegluingData.cutCompl (h : IsRegluingData oM H₁ H₂ ψ oN j₁ j₂)
    (D : TwistModel oM H₁ H₂ τ) (c : ↥(H₁ ∩ H₂) × ℝ → M) (B : Set ↥(H₁ ∩ H₂)) :
    Set ↥(h.knot D).complement :=
  Subtype.val ⁻¹' (j₁ '' cutSet c B)ᶜ

variable (h : IsRegluingData oM H₁ H₂ ψ oN j₁ j₂) (hs : Manifold3.IsTwoSidedSplitting H₁ H₂)
  (hc : IsBicollar H₁ H₂ c) (hsp : D.IsSpanned c B)

omit [T2Space M] in
include hsp in
/-- The complement of the pushed piece, as a subset of the regluing. -/
theorem IsRegluingData.range_cutCompl :
    range (fun u : h.cutCompl D c B => ((u : ↥(h.knot D).complement) : N)) =
      (j₁ '' cutSet c B)ᶜ := by
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    exact u.2
  · intro hy
    have : y ∈ (h.knot D).complement := fun hK => hy (by
      rw [h.carrier_knot] at hK
      exact image_mono hsp.carrier_subset_cutSet hK)
    exact ⟨⟨⟨y, this⟩, hy⟩, rfl⟩

omit [T2Space M] in
include hs hc hsp in
/-- The pushed collar avoids the knot. -/
theorem IsRegluingData.pushMap_mem_complement (p : B × ℝ) :
    j₁ (pushMap c B p) ∈ (h.knot D).complement := by
  refine h.fst_mem_complement D (interior_subset (pushMap_mem_interior hs hc p)) fun hK => ?_
  rw [hsp.carrier_eq] at hK
  obtain ⟨q, hq, hqp⟩ := hK
  have := hc.isOpenEmbedding.injective hqp
  subst this
  exact hq.1.2 (hsp.isOpen.interior_eq.symm.subset p.1.2)

/-- The collar of the pushed piece in the knot complement. -/
def IsRegluingData.pushCollar (p : B × ℝ) : ↥(h.knot D).complement :=
  ⟨j₁ (pushMap c B p), h.pushMap_mem_complement hs hc hsp p⟩

omit [T2Space M] in
/-- The collar is an open embedding. -/
theorem IsRegluingData.isOpenEmbedding_pushCollar :
    IsOpenEmbedding (h.pushCollar hs hc hsp) := by
  have hcont : Continuous (pushMap c B) := (isOpenEmbedding_pushMap hc hsp.isOpen).continuous
  have h1 : IsOpenEmbedding (fun p : B × ℝ => j₁ (pushMap c B p)) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact h.continuousOn_fst.comp_continuous hcont fun p =>
        interior_subset (pushMap_mem_interior hs hc p)
    · exact fun p q hpq => (isOpenEmbedding_pushMap hc hsp.isOpen).injective (h.injOn_fst
        (interior_subset (pushMap_mem_interior hs hc p))
        (interior_subset (pushMap_mem_interior hs hc q)) hpq)
    · intro O hO
      rw [show (fun p : B × ℝ => j₁ (pushMap c B p)) '' O = j₁ '' (pushMap c B '' O) from
        (image_image _ _ _).symm, isOpen_iff_mem_nhds]
      rintro _ ⟨x, hx, rfl⟩
      have hxi : x ∈ interior H₁ := by
        obtain ⟨p, -, rfl⟩ := hx
        exact pushMap_mem_interior hs hc p
      obtain ⟨Φ, hxΦ, heq⟩ := h.isLocalDiffeomorphAt_fst hxi
      have hmap : Filter.map j₁ (𝓝 x) = 𝓝 (j₁ x) := by
        rw [Filter.map_congr
            (Filter.eventually_of_mem (Φ.open_source.mem_nhds hxΦ) fun y hy => heq hy),
          heq hxΦ]
        exact Φ.toOpenPartialHomeomorph.map_nhds_eq hxΦ
      rw [← hmap]
      exact Filter.image_mem_map
        (((isOpenEmbedding_pushMap hc hsp.isOpen).isOpenMap O hO).mem_nhds hx)
  exact ⟨h1.isEmbedding.codRestrict _ _, by
    have : range (h.pushCollar hs hc hsp) =
        Subtype.val ⁻¹' range (fun p : B × ℝ => j₁ (pushMap c B p)) := by
      ext u
      exact ⟨fun ⟨p, hp⟩ => ⟨p, congrArg Subtype.val hp⟩, fun ⟨p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩
    rw [this]
    exact h1.isOpen_range.preimage continuous_subtype_val⟩

omit [T2Space M] in
/-- The level zero of the collar is what is cut. -/
theorem IsRegluingData.compl_cutCompl :
    (h.cutCompl D c B)ᶜ = h.pushCollar hs hc hsp '' {p | p.2 = 0} := by
  ext u
  constructor
  · intro hu
    obtain ⟨x, hx, hxu⟩ := not_not.1 hu
    have hxK : x ∉ D.knot.carrier := fun hK => u.2 (by
      rw [h.carrier_knot]
      exact ⟨x, hK, hxu⟩)
    have hx' : x ∈ pushMap c B '' {p | p.2 = 0} := by
      rw [image_pushMap_zero, ← cutSet_diff hc hsp.isOpen, ← hsp.carrier_eq]
      exact ⟨hx, hxK⟩
    obtain ⟨p, hp, rfl⟩ := hx'
    exact ⟨p, hp, Subtype.ext hxu⟩
  · rintro ⟨p, hp, rfl⟩ hu
    have : pushMap c B p ∈ cutSet c B := by
      have := mem_image_of_mem (pushMap c B) hp
      rw [image_pushMap_zero, ← cutSet_diff hc hsp.isOpen] at this
      exact this.1
    exact hu ⟨_, this, rfl⟩

omit [T2Space M] in
include hs hc hsp in
/-- A push-off avoids the cut. -/
theorem IsRegluingData.pushCollar_mem_cutCompl (b : B) {s : ℝ} (hs0 : s ≠ 0) :
    h.pushCollar hs hc hsp (b, s) ∈ h.cutCompl D c B := by
  by_contra hh
  obtain ⟨p, hp, hpe⟩ := (h.compl_cutCompl hs hc hsp).subset hh
  have := (h.isOpenEmbedding_pushCollar hs hc hsp).injective hpe
  subst this
  exact hs0 hp

/-- The push-off of the piece at a level other than zero. -/
def IsRegluingData.pushOff (s : ℝ) (hs0 : s ≠ 0) : C(B, h.cutCompl D c B) :=
  ⟨fun b => ⟨h.pushCollar hs hc hsp (b, s), h.pushCollar_mem_cutCompl hs hc hsp b hs0⟩,
    ((h.isOpenEmbedding_pushCollar hs hc hsp).continuous.comp
      (continuous_id.prodMk continuous_const)).subtype_mk _⟩

/-- A universal cut module is isomorphic to another with the same relations. -/
theorem exists_linearEquiv_of_universal {G G' Γ Γ' : Type} [Group G] [Group G'] [Group Γ]
    [Group Γ'] {n : G →* Multiplicative ℤ} {hn : Function.Surjective n}
    {n' : G' →* Multiplicative ℤ} {hn' : Function.Surjective n'} (j : Γ →* n.ker)
    (j' : Γ' →* n'.ker) (α : Abelianization Γ ≃* Abelianization Γ')
    (R : Abelianization Γ → Abelianization Γ → Prop)
    (R' : Abelianization Γ' → Abelianization Γ' → Prop) (hR : ∀ a b, R a b → R' (α a) (α b))
    (hR' : ∀ a b, R' a b → R (α.symm a) (α.symm b))
    (hrel : ∀ gp gm, R (Abelianization.of gp) (Abelianization.of gm) →
      Alexander.Module.mk n hn (j gm) = (T 1 : ℤ[T;T⁻¹]) • Alexander.Module.mk n hn (j gp))
    (hrel' : ∀ gp gm, R' (Abelianization.of gp) (Abelianization.of gm) →
      Alexander.Module.mk n' hn' (j' gm) = (T 1 : ℤ[T;T⁻¹]) • Alexander.Module.mk n' hn' (j' gp))
    (huniv : ∀ (A : Type) [AddCommGroup A] [_root_.Module ℤ[T;T⁻¹] A]
      (f : Additive (Abelianization Γ) →+ A),
      (∀ a b, R a b → f (Additive.ofMul b) = (T 1 : ℤ[T;T⁻¹]) • f (Additive.ofMul a)) →
        ∃! F : Alexander.Module n hn →ₗ[ℤ[T;T⁻¹]] A,
          ∀ g, F (Alexander.Module.mk n hn (j g)) = f (Additive.ofMul (Abelianization.of g)))
    (huniv' : ∀ (A : Type) [AddCommGroup A] [_root_.Module ℤ[T;T⁻¹] A]
      (f : Additive (Abelianization Γ') →+ A),
      (∀ a b, R' a b → f (Additive.ofMul b) = (T 1 : ℤ[T;T⁻¹]) • f (Additive.ofMul a)) →
        ∃! F : Alexander.Module n' hn' →ₗ[ℤ[T;T⁻¹]] A,
          ∀ g, F (Alexander.Module.mk n' hn' (j' g)) =
            f (Additive.ofMul (Abelianization.of g))) :
    Nonempty (Alexander.Module n hn ≃ₗ[ℤ[T;T⁻¹]] Alexander.Module n' hn') := by
  let mkHom : Additive (Abelianization Γ) →+ Alexander.Module n hn :=
    MonoidHom.toAdditiveLeft (Abelianization.lift
      { toFun := fun g => Multiplicative.ofAdd (Alexander.Module.mk n hn (j g))
        map_one' := by rw [map_one, Alexander.Module.mk_one]; rfl
        map_mul' := fun a b => by rw [map_mul, Alexander.Module.mk_mul]; rfl })
  let mkHom' : Additive (Abelianization Γ') →+ Alexander.Module n' hn' :=
    MonoidHom.toAdditiveLeft (Abelianization.lift
      { toFun := fun g => Multiplicative.ofAdd (Alexander.Module.mk n' hn' (j' g))
        map_one' := by rw [map_one, Alexander.Module.mk_one]; rfl
        map_mul' := fun a b => by rw [map_mul, Alexander.Module.mk_mul]; rfl })
  let A : Additive (Abelianization Γ) →+ Additive (Abelianization Γ') :=
    MonoidHom.toAdditive α.toMonoidHom
  let A' : Additive (Abelianization Γ') →+ Additive (Abelianization Γ) :=
    MonoidHom.toAdditive α.symm.toMonoidHom
  have hmk : ∀ g, mkHom (Additive.ofMul (Abelianization.of g)) =
      Alexander.Module.mk n hn (j g) := fun _ => rfl
  have hmk' : ∀ g, mkHom' (Additive.ofMul (Abelianization.of g)) =
      Alexander.Module.mk n' hn' (j' g) := fun _ => rfl
  obtain ⟨F, hF, -⟩ := huniv _ (mkHom'.comp A) fun a b hab => by
    obtain ⟨gp, hgp⟩ := QuotientGroup.mk_surjective (α a)
    obtain ⟨gm, hgm⟩ := QuotientGroup.mk_surjective (α b)
    have := hR a b hab
    rw [← hgp, ← hgm] at this
    change mkHom' (Additive.ofMul (α b)) = _ • mkHom' (Additive.ofMul (α a))
    rw [← hgp, ← hgm]
    exact (hmk' gm).trans ((hrel' gp gm this).trans (congrArg _ (hmk' gp).symm))
  obtain ⟨F', hF', -⟩ := huniv' _ (mkHom.comp A') fun a b hab => by
    obtain ⟨gp, hgp⟩ := QuotientGroup.mk_surjective (α.symm a)
    obtain ⟨gm, hgm⟩ := QuotientGroup.mk_surjective (α.symm b)
    have := hR' a b hab
    rw [← hgp, ← hgm] at this
    change mkHom (Additive.ofMul (α.symm b)) = _ • mkHom (Additive.ofMul (α.symm a))
    rw [← hgp, ← hgm]
    exact (hmk gm).trans ((hrel gp gm this).trans (congrArg _ (hmk gp).symm))
  have hFa : ∀ a, F (mkHom (Additive.ofMul a)) = mkHom' (Additive.ofMul (α a)) := fun a => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    exact (congrArg F (hmk g)).trans (hF g)
  have hFa' : ∀ a, F' (mkHom' (Additive.ofMul a)) = mkHom (Additive.ofMul (α.symm a)) := fun a => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    exact (congrArg F' (hmk' g)).trans (hF' g)
  refine ⟨LinearEquiv.ofLinearMap F F' ?_ ?_⟩
  · refine (huniv' _ mkHom' fun a b hab => ?_).unique (fun g => ?_) (fun g => by simp [hmk'])
    · obtain ⟨gp, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨gm, rfl⟩ := QuotientGroup.mk_surjective b
      exact hrel' gp gm hab
    · rw [LinearMap.comp_apply, hF' g]
      exact (hFa _).trans (congrArg (fun x => mkHom' (Additive.ofMul x))
        (α.apply_symm_apply (Abelianization.of g)))
  · refine (huniv _ mkHom fun a b hab => ?_).unique (fun g => ?_) (fun g => by simp [hmk])
    · obtain ⟨gp, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨gm, rfl⟩ := QuotientGroup.mk_surjective b
      exact hrel gp gm hab
    · rw [LinearMap.comp_apply, hF g]
      exact (hFa' _).trans (congrArg (fun x => mkHom (Additive.ofMul x))
        (α.symm_apply_apply (Abelianization.of g)))

end FiniteTypeFoundations.Regluing

end
