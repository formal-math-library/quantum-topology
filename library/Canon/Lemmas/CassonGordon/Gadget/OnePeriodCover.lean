/-
The cover of a gadget in a larger space with one period.
-/
import Canon.Lemmas.CassonGordon.StarFilling.BallSignature
import Canon.Lemmas.CassonGordon.StarFilling.OnePeriod
import Canon.Lemmas.CassonGordon.StarFilling.Transfer

/-!
# A gadget with one period

Let a gadget lie openly in a closed oriented space, let its centre have no rational cohomology in
degree two and let the classes on the translates of the arms be, up to restrictions from the
centre, at most one line which the group fixes.  Then the centre and the legs cover the gadget with
one period.  So the classes with compact support in the gadget are fixed and their form has rank at
most one.

## Main definitions and results

* `CassonGordon.Centre.armsSet`, `CassonGordon.Centre.HasOneClassAtArms`.
* `CassonGordon.Gadget.exists_isOnePeriodCover`.
* `CassonGordon.Gadget.cohomologyRep_eq_self_of_oneClass`,
  `CassonGordon.Gadget.signatureOn_classesIn_of_oneClass`.
-/

open Set Function Topology AlgebraicTopology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

variable {G : Type} [CommGroup G] {L : Fin 3 → Leg G} {C : Type} [TopologicalSpace C]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) C] [IsManifold (𝓡 4) ∞ C] [MulAction G C]

/-- **A leg has no cohomology in degree two**, whatever its order. -/
theorem Leg.cocyclesOn_range_two_le {L : Leg G} {X : Type} [TopologicalSpace X] (P : C(L.Plane, X))
    (hP : IsLocalHomeomorph P) (hfib : ∀ v v', P v = P v' ↔ ∃ h ∈ L.char.ker, h • v' = v) :
    cocyclesOn (range P) 2 ≤ coboundariesOn (range P) 2 := by
  by_cases hN : L.order = 1
  · intro η hη
    refine mem_coboundariesOn_of_covered L.char.ker P hP hfib subset_rfl ?_
    have hall : ∀ v : EuclideanSpace ℝ (Fin 4), v ∈ L.points := fun v => Or.inr hN
    refine mem_coboundariesOn_of_homotopic_id (x := ⟨⟨0, hall 0⟩, mem_range_self _⟩) ?_
      (singularCochainMap_mem_cocyclesOn P hη)
    refine ⟨{
      toFun := fun p => ⟨⟨(p.1 : ℝ) • ((p.2 : L.Plane) : EuclideanSpace ℝ (Fin 4)), hall _⟩,
        mem_range_self _⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun v => Subtype.ext (Subtype.ext (by simp))
      map_one_left := fun v => Subtype.ext (Subtype.ext (by simp)) }⟩
  · exact cocyclesOn_range_le P hP hfib hN (Or.inr rfl)

namespace Centre

/-- The translates of the arms. -/
def armsSet (K : Centre L C) : Set C :=
  ⋃ i, ⋃ g : G, (fun v => g • K.arm i v) '' Leg.region

/-- The group keeps the translates of the arms. -/
theorem mapsTo_smul_armsSet (K : Centre L C) (g : G) : MapsTo (g • ·) K.armsSet K.armsSet := by
  intro x hx
  simp only [armsSet, mem_iUnion, mem_image] at hx ⊢
  obtain ⟨i, a, v, hv, rfl⟩ := hx
  exact ⟨i, g * a, v, hv, mul_smul g a _⟩

/-- The classes on the translates of the arms are, up to restrictions, one line which is fixed. -/
def HasOneClassAtArms [ContinuousConstSMul G C] (K : Centre L C) : Prop :=
  ∃ Θ ∈ cocyclesOn K.armsSet 1,
    (∀ g : G, singularCochainMap ℚ ℚ 1 ((Homeomorph.smul g : C ≃ₜ C) : C(C, C)) Θ - Θ ∈
      coboundariesOn K.armsSet 1) ∧
    ∀ δ ∈ cocyclesOn K.armsSet 1, ∃ η ∈ cocyclesOn (univ : Set C) 1, ∃ c : ℚ,
      δ - η - c • Θ ∈ coboundariesOn K.armsSet 1

end Centre

variable {K : Centre L C} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W] [MulAction G W]
  {X : Type} [TopologicalSpace X] (Γ : Gadget K W) (j : C(W, X))

/-- The centre of a gadget in a larger space. -/
private def centreEmbedding : C(C, X) :=
  j.comp ⟨Γ.centre, Γ.isOpenEmbedding_centre.continuous⟩

/-- The centre meets the legs in the translates of the arms. -/
theorem Gadget.centreSet_inter_legSet (hj : Injective j) :
    Γ.centreSet j ∩ ⋃ i, Γ.legSet j i = (j ∘ Γ.centre) '' K.armsSet := by
  ext x
  constructor
  · rintro ⟨⟨_, ⟨c, rfl⟩, rfl⟩, hx⟩
    obtain ⟨i, _, ⟨q, rfl⟩, e⟩ := mem_iUnion.1 hx
    obtain ⟨g, v, rfl⟩ := exists_inducedClass_eq q
    obtain ⟨hv, hc⟩ := (Γ.leg_eq_centre_iff i g v c).1 (hj e)
    exact ⟨c, mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨g, _, hv, hc⟩⟩, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    simp only [Centre.armsSet, mem_iUnion, mem_image] at hc
    obtain ⟨i, g, v, hv, rfl⟩ := hc
    exact ⟨mem_image_of_mem _ (mem_range_self _), mem_iUnion.2 ⟨i, _, mem_range_self _,
      congrArg j ((Γ.leg_eq_centre_iff i g ⟨v, (L i).mem_points_of_mem_region hv⟩ _).2 ⟨hv, rfl⟩)⟩⟩

/-- The legs have no cohomology in degree two. -/
theorem Gadget.cocyclesOn_iUnion_legSet_le [Finite G] (hj : IsOpenEmbedding j) :
    cocyclesOn (⋃ i, Γ.legSet j i) 2 ≤ coboundariesOn (⋃ i, Γ.legSet j i) 2 := fun η hη => by
  let κ := Σ i : Fin 3, G ⧸ (L i).char.range
  let P : ∀ i, G → C((L i).Plane, X) := fun i g => j.comp (Γ.legMap i g)
  have hP : ∀ i g, IsLocalHomeomorph (P i g) := fun i g =>
    hj.isLocalHomeomorph.comp (Γ.isLocalHomeomorph_legMap i g)
  have hfib : ∀ i g (v v' : (L i).Plane), P i g v = P i g v' ↔
      ∃ h ∈ (L i).char.ker, h • v' = v := fun i g v v' =>
    hj.injective.eq_iff.trans (Γ.legMap_eq_iff i g v v')
  have hdisj : ∀ {a b : κ} {v : (L a.1).Plane} {v' : (L b.1).Plane},
      P a.1 a.2.out v = P b.1 b.2.out v' → a = b := fun {a b v v'} e => by
    obtain ⟨i, c⟩ := a
    obtain ⟨k, c'⟩ := b
    have e' := hj.injective e
    obtain rfl : i = k := by_contra fun hik =>
      disjoint_left.1 (Γ.disjoint_leg i k hik) (mem_range_self _) ⟨_, e'.symm⟩
    obtain ⟨h, h1, -⟩ := inducedClass_eq_iff.1 ((Γ.isOpenEmbedding_leg i).injective e')
    rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c', ← h1,
      QuotientGroup.mk_mul_of_mem _ (inv_mem (MonoidHom.mem_range.2 ⟨h, rfl⟩))]
  have hB : (⋃ i, Γ.legSet j i) = ⋃ a : κ, range (P a.1 a.2.out) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, _, ⟨q, rfl⟩, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨g, v, rfl⟩ := exists_inducedClass_eq q
      obtain ⟨h, hh⟩ : ∃ h, (L i).char h =
          ((QuotientGroup.mk g : G ⧸ (L i).char.range).out)⁻¹ * g :=
        MonoidHom.mem_range.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' _))
      refine mem_iUnion.2 ⟨⟨i, QuotientGroup.mk g⟩, h • v,
        congrArg j (congrArg (Γ.leg i) (inducedClass_eq_iff.2 ⟨h, ?_, rfl⟩))⟩
      rw [hh, mul_inv_rev, inv_inv, mul_inv_cancel_left]
    · intro hx
      obtain ⟨a, v, rfl⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨a.1, mem_image_of_mem _ (mem_range_self _)⟩
  rw [hB] at hη ⊢
  refine mem_coboundariesOn_succ.2 (exists_primitive_iUnion (R := ℚ)
    (s := fun a : κ => range (P a.1 a.2.out))
    (fun a => (hP _ _).isOpenMap.isOpen_range)
    (fun a b hab => disjoint_left.2 fun x ⟨v, hv⟩ ⟨v', hv'⟩ => hab (hdisj (hv.trans hv'.symm)))
    (mem_cocyclesOn.1 hη) fun a => mem_coboundariesOn_succ.1 ?_)
  exact Leg.cocyclesOn_range_two_le (P a.1 a.2.out) (hP _ _) (hfib _ _)
    (cocyclesOn_anti (subset_iUnion (fun a : κ => range (P a.1 a.2.out)) a) 2 hη)

variable [ContinuousConstSMul G C]

/-- **A gadget has one period**, which every map that translates it keeps. -/
theorem Gadget.exists_isOnePeriodCover [Finite G] (hj : IsOpenEmbedding j)
    (hC : ∀ φ ∈ singularCocyclesB ℚ C ℚ 2, ∃ b, φ = singularCoboundary ℚ C ℚ 1 b)
    (hone : K.HasOneClassAtArms) :
    ∃ T, IsOnePeriodCover (Γ.centreSet j) (⋃ i, Γ.legSet j i) T ∧
      ∀ (a : G) (γ : C(X, X)), (∀ w, γ (j w) = j (a • w)) →
        ∀ η ∈ cocyclesOn (Γ.centreSet j ∩ ⋃ i, Γ.legSet j i) 1,
          T (singularCochainMap ℚ ℚ 1 γ η) = T η := by
  obtain ⟨Θ, hΘ, hΘg, hall⟩ := hone
  set E : Submodule ℚ (singularCochain C ℚ 1) :=
    cocyclesOn (univ : Set C) 1 ⊔ coboundariesOn K.armsSet 1
  obtain ⟨f, hfE, hf⟩ : ∃ f : singularCochain C ℚ 1 →ₗ[ℚ] ℚ, (∀ e ∈ E, f e = 0) ∧
      ∀ δ ∈ cocyclesOn K.armsSet 1, f δ = 0 → δ ∈ E := by
    have key : ∀ δ ∈ cocyclesOn K.armsSet 1, ∃ c : ℚ, δ - c • Θ ∈ E := fun δ hδ => by
      obtain ⟨η, hη, c, hc⟩ := hall δ hδ
      refine ⟨c, ?_⟩
      rw [show δ - c • Θ = η + (δ - η - c • Θ) by abel]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hη) (Submodule.mem_sup_right hc)
    by_cases hΘE : Θ ∈ E
    · refine ⟨0, fun _ _ => rfl, fun δ hδ _ => ?_⟩
      obtain ⟨c, hc⟩ := key δ hδ
      simpa using Submodule.add_mem _ hc (Submodule.smul_mem _ c hΘE)
    obtain ⟨f, hfΘ, hfE⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hΘE inferInstance
    have hfE' : ∀ e ∈ E, f e = 0 := fun e he =>
      (Submodule.mem_bot ℚ).1 (hfE ▸ Submodule.mem_map_of_mem he)
    refine ⟨f, hfE', fun δ hδ h0 => ?_⟩
    obtain ⟨c, hc⟩ := key δ hδ
    have h1 := hfE' _ hc
    rw [map_sub, map_smul, h0, zero_sub, neg_eq_zero, smul_eq_mul, mul_eq_zero] at h1
    simpa [h1.resolve_right hfΘ] using hc
  set ιc := centreEmbedding Γ j
  have hemb : IsEmbedding ιc := hj.isEmbedding.comp Γ.isOpenEmbedding_centre.isEmbedding
  have hAB : Γ.centreSet j ∩ (⋃ i, Γ.legSet j i) = ιc '' K.armsSet :=
    Γ.centreSet_inter_legSet j hj.injective
  have hA : range ιc = Γ.centreSet j := range_comp j Γ.centre
  have hpull : ∀ {η : singularCochain X ℚ 1},
      η ∈ cocyclesOn (Γ.centreSet j ∩ ⋃ i, Γ.legSet j i) 1 →
        singularCochainMap ℚ ℚ 1 ιc η ∈ cocyclesOn K.armsSet 1 := fun {η} hη => by
    rw [hAB] at hη
    exact cocyclesOn_anti (subset_preimage_image _ _) 1 (singularCochainMap_mem_cocyclesOn ιc hη)
  refine ⟨f.comp (singularCochainMap ℚ ℚ 1 ιc),
    ⟨hj.isOpenMap _ Γ.isOpenEmbedding_centre.isOpen_range,
      isOpen_iUnion fun i => hj.isOpenMap _ (Γ.isOpenEmbedding_leg i).isOpen_range,
      hA ▸ cocyclesOn_range_le ιc hemb hC, Γ.cocyclesOn_iUnion_legSet_le j hj,
      fun η hη hT => ?_⟩, fun a γ hγ η hη => ?_⟩
  · obtain ⟨ζ, hζ, e, he, hζe⟩ := Submodule.mem_sup.1 (hf _ (hpull hη) hT)
    obtain ⟨ψ, hψ, hψζ⟩ := exists_mem_cocyclesOn_range_map_eq ιc hemb
      (show ζ ∈ singularCocyclesB ℚ C ℚ 1 by rwa [← cocyclesOn_univ])
    refine ⟨ψ, hA ▸ hψ, ?_⟩
    rw [hAB]
    refine mem_coboundariesOn_image_of_isEmbedding ιc hemb ?_
    rw [map_sub, hψζ, ← hζe, add_sub_cancel_left]
    exact he
  · show f (singularCochainMap ℚ ℚ 1 ιc (singularCochainMap ℚ ℚ 1 γ η)) =
      f (singularCochainMap ℚ ℚ 1 ιc η)
    set ρ : C(C, C) := ((Homeomorph.smul a : C ≃ₜ C) : C(C, C))
    have e : γ.comp ιc = ιc.comp ρ := ContinuousMap.ext fun c =>
      (hγ _).trans (congrArg j (Γ.centre_smul a c).symm)
    rw [← LinearMap.comp_apply (f := singularCochainMap ℚ ℚ 1 ιc), ← singularCochainMap_comp, e,
      singularCochainMap_comp,
      LinearMap.comp_apply]
    set δ := singularCochainMap ℚ ℚ 1 ιc η
    obtain ⟨ζ, hζ, c, hc⟩ := hall δ (hpull hη)
    have hζ' : singularCochainMap ℚ ℚ 1 ρ ζ ∈ cocyclesOn (univ : Set C) 1 := by
      simpa using singularCochainMap_mem_cocyclesOn ρ hζ
    have hc' : singularCochainMap ℚ ℚ 1 ρ (δ - ζ - c • Θ) ∈ coboundariesOn K.armsSet 1 := by
      obtain ⟨u, hu⟩ := mem_coboundariesOn_succ.1 hc
      refine mem_coboundariesOn_succ.2 ⟨singularCochainMap ℚ ℚ 0 ρ u, ?_⟩
      have h := (hu.singularCochainMap ℚ ρ).mono (K.mapsTo_smul_armsSet a)
      rwa [map_sub, singularCochainMap_singularCoboundary] at h
    have h1 := hfE _ (Submodule.mem_sup_left hζ)
    have h2 := hfE _ (Submodule.mem_sup_left hζ')
    have h3 := hfE _ (Submodule.mem_sup_right hc)
    have h4 := hfE _ (Submodule.mem_sup_right hc')
    have h5 := hfE _ (Submodule.mem_sup_right (hΘg a))
    simp only [map_sub, map_smul, smul_eq_mul] at h1 h2 h3 h4 h5 ⊢
    have h6 : f (singularCochainMap ℚ ℚ 1 ρ Θ) = f Θ := sub_eq_zero.1 h5
    rw [h6] at h4
    linarith

variable [T2Space X] [CompactSpace X] {O : singularChain X 4 → X → Prop}

include Γ in
/-- **The group fixes the classes in a gadget with one class at its arms.** -/
theorem Gadget.cohomologyRep_eq_self_of_oneClass [Finite G] [MulAction G X]
    [ContinuousConstSMul G X] (hO : IsOrientation O)
    (hgO : ∀ g : G, MapsOrientation ((Homeomorph.smul g : X ≃ₜ X) : C(X, X)) O O)
    (hj : IsOpenEmbedding j) (hjg : ∀ (g : G) w, j (g • w) = g • j w)
    (hC : ∀ φ ∈ singularCocyclesB ℚ C ℚ 2, ∃ b, φ = singularCoboundary ℚ C ℚ 1 b)
    (hone : K.HasOneClassAtArms) (g : G) {x : singularCohomologyB ℚ X ℚ 2}
    (hx : x ∈ classesIn (range j) 2) : cohomologyRep G X 2 g x = x := by
  obtain ⟨T, h, hT⟩ := Γ.exists_isOnePeriodCover j hj hC hone
  rw [← Γ.centreSet_union_legSet j] at hx
  refine h.cohomologyRep_eq_self hO hgO (fun a => ?_) (fun a => ?_)
    (fun a η hη => hT a _ (fun w => (hjg a w).symm) η hη) g hx
  · rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨_, ⟨a • c, rfl⟩, by rw [Γ.centre_smul, hjg]⟩
  · intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact mem_iUnion.2 ⟨i, Γ.mapsTo_smul_legSet j hjg a i hi⟩

include Γ in
/-- **The form in such a gadget has rank at most one.** -/
theorem Gadget.signatureOn_classesIn_of_oneClass [Finite G] (hO : IsOrientation O)
    (hj : IsOpenEmbedding j)
    (hC : ∀ φ ∈ singularCocyclesB ℚ C ℚ 2, ∃ b, φ = singularCoboundary ℚ C ℚ 1 b)
    (hone : K.HasOneClassAtArms) {x : singularCohomologyB ℚ X ℚ 2}
    (hx : x ∈ classesIn (range j) 2)
    (hx0 : Oriented.selfPairing hO (k := 2) rfl x x ≠ 0) :
    (Oriented.selfPairing hO (k := 2) rfl).signatureOn (classesIn (range j) 2) =
      ((SignType.sign (Oriented.selfPairing hO (k := 2) rfl x x) : SignType) : ℤ) := by
  obtain ⟨T, h, -⟩ := Γ.exists_isOnePeriodCover j hj hC hone
  rw [← Γ.centreSet_union_legSet j] at hx ⊢
  exact h.signatureOn_classesIn hO hx hx0

end CassonGordon
