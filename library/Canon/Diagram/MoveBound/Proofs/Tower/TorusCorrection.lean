/-
A homeomorphism of space is given any homotopic values on disjoint tori of a manifold in space.
-/
import Canon.Manifold3.GeometricDecomposition.Proofs.Reduction
import Canon.Manifold3.TorusDecomposition.Proofs.BandFibration
import Canon.Lemmas.Manifold3.GlueCollar

/-!
# Prescribing a homeomorphism on tori

A homeomorphism of a torus homotopic to the identity is isotopic to it.  The isotopy, run out and
back in a thin bicollar, gives a homeomorphism of the surrounding space, supported in the bicollar,
which is the given one on the torus.  So a homeomorphism of space may be changed inside a manifold
`M` so as to take prescribed homotopic values on finitely many disjoint two-sided tori of `M`.

## Main results

* `LowDimensionalTopology.Tower.exists_homeomorph_eqOn_bicollar`: one torus.
* `LowDimensionalTopology.Tower.exists_homeomorph_eqOn_tori`: a family of tori.
* `LowDimensionalTopology.Tower.exists_homeomorph_eqOn_of_homotopic`: prescribed homotopic values.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A homeomorphism of a torus homotopic to the identity is the middle level of a homeomorphism
of the thickened torus which fixes both ends. -/
theorem exists_thickened_of_homotopic_id {T : Type*} [TopologicalSpace T]
    (τ : T ≃ₜ Circle × Circle) (h : T ≃ₜ T)
    (hh : (h : C(T, T)).Homotopic (ContinuousMap.id T)) :
    ∃ Θ : T × Icc (-1 : ℝ) 1 ≃ₜ T × Icc (-1 : ℝ) 1,
      (∀ x (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → Θ (x, t) = (h x, t)) ∧
        ∀ x (t : Icc (-1 : ℝ) 1), |(t : ℝ)| = 1 → Θ (x, t) = (x, t) := by
  obtain ⟨F, hF, hF0, hF1⟩ := NormalSurfaces.TorusFamily.exists_isotopy_of_homotopic_id
    ((τ.symm.trans h).trans τ) (by
      convert ((ContinuousMap.Homotopic.refl (τ : C(T, Circle × Circle))).comp hh).comp
        (ContinuousMap.Homotopic.refl (τ.symm : C(Circle × Circle, T))) using 1 <;>
        ext1 x <;> simp)
  let G : I × T ≃ₜ I × T := (((Homeomorph.refl I).prodCongr τ).trans F).trans
    ((Homeomorph.refl I).prodCongr τ.symm)
  have hG : ∀ p, (G p).1 = p.1 := fun p => by simp [G, hF]
  have hG' : ∀ p, (G.symm p).1 = p.1 := fun p => by rw [← hG (G.symm p), G.apply_symm_apply]
  let ρ : Icc (-1 : ℝ) 1 → I := fun t => projIcc 0 1 zero_le_one (1 - |(t : ℝ)|)
  have hρ : Continuous ρ := continuous_projIcc.comp
    (continuous_const.sub (continuous_subtype_val.abs))
  refine ⟨{ toFun := fun p => ((G (ρ p.2, p.1)).2, p.2)
            invFun := fun p => ((G.symm (ρ p.2, p.1)).2, p.2)
            left_inv := fun p => Prod.ext ?_ rfl
            right_inv := fun p => Prod.ext ?_ rfl
            continuous_toFun := by fun_prop
            continuous_invFun := by fun_prop }, fun x t ht => ?_, fun x t ht => ?_⟩
  · show (G.symm (ρ p.2, (G (ρ p.2, p.1)).2)).2 = p.1
    rw [show (ρ p.2, (G (ρ p.2, p.1)).2) = G (ρ p.2, p.1) from Prod.ext (hG (ρ p.2, p.1)).symm rfl,
      G.symm_apply_apply]
  · show (G (ρ p.2, (G.symm (ρ p.2, p.1)).2)).2 = p.1
    rw [show (ρ p.2, (G.symm (ρ p.2, p.1)).2) = G.symm (ρ p.2, p.1) from
      Prod.ext (hG' (ρ p.2, p.1)).symm rfl, G.apply_symm_apply]
  · have h1 : ρ t = 1 := by simp [ρ, ht]
    show ((G (ρ t, x)).2, t) = (h x, t)
    simp [h1, G, hF1]
  · have h0 : ρ t = 0 := by simp [ρ, ht]
    show ((G (ρ t, x)).2, t) = (x, t)
    simp [h0, G, hF0]

/-- **One torus.**  A homeomorphism of a bicollared torus homotopic to the identity extends to
one of the space which fixes everything outside the bicollar. -/
theorem exists_homeomorph_eqOn_bicollar {X : Type*} [TopologicalSpace X] [T2Space X] {T : Set X}
    (τ : T ≃ₜ Circle × Circle) {κ : T × Icc (-1 : ℝ) 1 → X} (hκ : IsEmbedding κ)
    (hκ0 : ∀ x (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → κ (x, t) = x)
    (hopen : IsOpen (κ '' {p | |(p.2 : ℝ)| < 1})) (h : T ≃ₜ T)
    (hh : (h : C(T, T)).Homotopic (ContinuousMap.id T)) :
    ∃ Φ : X ≃ₜ X, (∀ x : T, Φ x = h x) ∧ ∀ q ∉ range κ, Φ q = q := by
  have : CompactSpace T := τ.symm.compactSpace
  obtain ⟨Θ, hΘ0, hΘ1⟩ := exists_thickened_of_homotopic_id τ h hh
  obtain ⟨Φ, hΦ, hout⟩ := Manifold3.GluePieces.exists_homeomorph_extend_fixing
    (hκ.continuous.isClosedEmbedding hκ.injective) hopen Θ fun p hp =>
      hΘ1 p.1 p.2 (le_antisymm (abs_le.2 p.2.2) (not_lt.1 hp))
  refine ⟨Φ, fun x => ?_, hout⟩
  have hx := hΦ (x, ⟨0, by norm_num⟩)
  rwa [hΘ0 x _ rfl, hκ0 x _ rfl, hκ0 (h x) _ rfl] at hx

/-- A compact two-sided set of `M` in an open subset `U` of `M` has a bicollar in `U`, thin
enough that its open part is open in space. -/
theorem exists_bicollar_subset {M U : Set (EuclideanSpace ℝ (Fin 3))} {T : Set M}
    (hT : IsCompact T) (htwo : Manifold3.IsTwoSided T) (hU : IsOpen U) (hUM : U ⊆ M)
    (hTU : Subtype.val '' T ⊆ U) :
    ∃ κ : ↥(Subtype.val '' T) × Icc (-1 : ℝ) 1 → EuclideanSpace ℝ (Fin 3), IsEmbedding κ ∧
      (∀ x (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → κ (x, t) = x) ∧
        IsOpen (κ '' {p | |(p.2 : ℝ)| < 1}) ∧ range κ ⊆ U := by
  obtain ⟨c, hc, hc0, hcn, -⟩ := htwo
  have : CompactSpace T := isCompact_iff_compactSpace.1 hT
  have : CompactSpace ↥(Subtype.val '' T) :=
    isCompact_iff_compactSpace.1 (hT.image continuous_subtype_val)
  let W : Set M := Subtype.val ⁻¹' U ∩ interior (range c)
  have hW : IsOpen W := (hU.preimage continuous_subtype_val).inter isOpen_interior
  have hTW : T ⊆ W := fun x hx =>
    ⟨hTU ⟨x, hx, rfl⟩, subset_interior_iff_mem_nhdsSet.2 hcn hx⟩
  obtain ⟨u, v, -, hv, huniv, h0v, huv⟩ := generalized_tube_lemma (isCompact_univ (X := T))
    (isCompact_singleton (x := (⟨0, by norm_num⟩ : Icc (-1 : ℝ) 1)))
    (hW.preimage hc.continuous) (by
      rintro ⟨x, t⟩ ⟨-, rfl⟩
      show c (x, _) ∈ W
      rw [hc0 x _ rfl]
      exact hTW x.2)
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv _ (h0v rfl)
  set a := min (ε / 2) 1 with ha
  have ha0 : 0 < a := lt_min (half_pos hε) one_pos
  have hmul : ∀ t : Icc (-1 : ℝ) 1, |a * t| ≤ a := fun t => by
    rw [abs_mul, abs_of_pos ha0]
    exact mul_le_of_le_one_right ha0.le (abs_le.2 t.2)
  let sc : Icc (-1 : ℝ) 1 → Icc (-1 : ℝ) 1 := fun t =>
    ⟨a * t, abs_le.1 ((hmul t).trans (min_le_right _ _))⟩
  have hscW : ∀ x t, c (x, sc t) ∈ W := fun x t => huv ⟨huniv trivial, hεv (by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have h1 := (hmul t).trans (min_le_left (ε / 2) 1)
    simp only [sc, sub_zero]
    linarith)⟩
  let e : ↥(Subtype.val '' T) ≃ₜ T := (IsEmbedding.subtypeVal.homeomorphImage T).symm
  have he : ∀ x, ((e x : M) : EuclideanSpace ℝ (Fin 3)) = x := fun x =>
    congrArg Subtype.val (e.symm_apply_apply x)
  let κ : ↥(Subtype.val '' T) × Icc (-1 : ℝ) 1 → EuclideanSpace ℝ (Fin 3) :=
    fun p => (c (e p.1, sc p.2) : M)
  have hκc : Continuous κ := by
    have hsc : Continuous sc := by fun_prop
    exact continuous_subtype_val.comp (hc.continuous.comp
      ((e.continuous.comp continuous_fst).prodMk (hsc.comp continuous_snd)))
  have hκi : Function.Injective κ := fun p q hpq => by
    have h := Prod.ext_iff.1 (hc.injective (Subtype.ext hpq))
    exact Prod.ext (e.injective h.1)
      (Subtype.ext (mul_left_cancel₀ ha0.ne' (congrArg Subtype.val h.2)))
  refine ⟨κ, (hκc.isClosedEmbedding hκi).isEmbedding, fun x t ht => ?_, ?_,
    range_subset_iff.2 fun p => (hscW _ _).1⟩
  · show (c (e x, sc t) : EuclideanSpace ℝ (Fin 3)) = x
    rw [hc0 _ _ (by simp [sc, ht]), he]
  let O : Set (T × Icc (-1 : ℝ) 1) := {p | |(p.2 : ℝ)| < a}
  have hO : IsOpen O := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨Q, hQ, hQO⟩ := (hc.isInducing.isOpen_iff).1 hO
  have him : κ '' {p | |(p.2 : ℝ)| < 1} = Subtype.val '' (Q ∩ W) := by
    ext y
    constructor
    · rintro ⟨⟨x, t⟩, ht, rfl⟩
      refine ⟨c (e x, sc t), ⟨?_, hscW _ _⟩, rfl⟩
      show (e x, sc t) ∈ c ⁻¹' Q
      rw [hQO]
      show |a * (t : ℝ)| < a
      rw [abs_mul, abs_of_pos ha0]
      exact mul_lt_of_lt_one_right ha0 ht
    · rintro ⟨z, ⟨hzQ, hzW⟩, rfl⟩
      obtain ⟨⟨x, s⟩, rfl⟩ := interior_subset hzW.2
      have hs : |(s : ℝ)| < a := hQO.le hzQ
      obtain ⟨h1, h2⟩ := abs_lt.1 hs
      refine ⟨(e.symm x, ⟨s / a, (le_div_iff₀ ha0).2 (by linarith),
        (div_le_iff₀ ha0).2 (by linarith)⟩), ?_, ?_⟩
      · show |(s : ℝ) / a| < 1
        rw [abs_div, abs_of_pos ha0, div_lt_one ha0]
        exact hs
      · simp [κ, sc, mul_div_cancel₀ _ ha0.ne']
  rw [him]
  obtain ⟨Q', hQ', hQW⟩ := isOpen_induced_iff.1 (hQ.inter hW)
  rw [show Subtype.val '' (Q ∩ W) = Q' ∩ U from ?_]
  · exact hQ'.inter hU
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hQW.ge hz, hz.2.1⟩
  · rintro ⟨hyQ, hyU⟩
    exact ⟨⟨y, hUM hyU⟩, hQW.le hyQ, rfl⟩

/-- **A family of tori.**  Homeomorphisms homotopic to the identity of finitely many disjoint
two-sided tori inside `M` extend to one of space which fixes everything outside the interior of
`M`. -/
theorem exists_homeomorph_eqOn_tori {M : Set (EuclideanSpace ℝ (Fin 3))} {𝒯 : Set (Set M)}
    (hfin : 𝒯.Finite) (hdis : 𝒯.PairwiseDisjoint id)
    (htor : ∀ T ∈ 𝒯, Nonempty (T ≃ₜ Circle × Circle) ∧ Manifold3.IsTwoSided T ∧
      Subtype.val '' T ⊆ interior M)
    (h : ∀ T : Set M, ↥(Subtype.val '' T) ≃ₜ ↥(Subtype.val '' T))
    (hh : ∀ T ∈ 𝒯, (h T : C(↥(Subtype.val '' T), ↥(Subtype.val '' T))).Homotopic
      (ContinuousMap.id _)) :
    ∃ Φ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      (∀ x ∉ interior M, Φ x = x) ∧
        ∀ T ∈ 𝒯, ∀ x : ↥(Subtype.val '' T), Φ x = h T x := by
  have hcpt : ∀ T ∈ 𝒯, IsCompact (Subtype.val '' T) := fun T hT =>
    (isCompact_iff_compactSpace.2 (htor T hT).1.some.symm.compactSpace).image
      continuous_subtype_val
  suffices ∀ 𝒮 ⊆ 𝒯, ∃ Φ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      (∀ x ∉ interior M, Φ x = x) ∧ (∀ T ∈ 𝒮, ∀ x : ↥(Subtype.val '' T), Φ x = h T x) ∧
        ∀ T ∈ 𝒯 \ 𝒮, ∀ x ∈ Subtype.val '' T, Φ x = x by
    obtain ⟨Φ, h1, h2, -⟩ := this 𝒯 Subset.rfl
    exact ⟨Φ, h1, h2⟩
  intro 𝒮 h𝒮
  induction 𝒮, hfin.subset h𝒮 using Set.Finite.induction_on with
  | empty =>
    exact ⟨Homeomorph.refl _, fun _ _ => rfl, fun _ hT => hT.elim, fun _ _ _ _ => rfl⟩
  | @insert T 𝒮 hT𝒮 _ ih =>
    obtain ⟨hT, h𝒮'⟩ := insert_subset_iff.1 h𝒮
    obtain ⟨Φ, hΦout, hΦS, hΦrest⟩ := ih h𝒮'
    set U : Set (EuclideanSpace ℝ (Fin 3)) :=
      interior M \ ⋃ S ∈ 𝒯 \ {T}, Subtype.val '' S with hU
    have hUo : IsOpen U := isOpen_interior.sdiff
      (hfin.sdiff.isClosed_biUnion fun S hS => (hcpt S hS.1).isClosed)
    have hTU : Subtype.val '' T ⊆ U := by
      rintro x ⟨z, hz, rfl⟩
      refine ⟨(htor T hT).2.2 ⟨z, hz, rfl⟩, fun hx => ?_⟩
      obtain ⟨S, hS, w, hw, hwz⟩ := mem_iUnion₂.1 hx
      exact (hdis hS.1 hT hS.2).ne_of_mem hw hz (Subtype.ext hwz)
    obtain ⟨κ, hκ, hκ0, hκo, hκU⟩ := exists_bicollar_subset
      (isCompact_iff_compactSpace.2 (htor T hT).1.some.symm.compactSpace) (htor T hT).2.1 hUo
      (sdiff_subset.trans interior_subset) hTU
    obtain ⟨Ψ, hΨT, hΨout⟩ := exists_homeomorph_eqOn_bicollar
      ((IsEmbedding.subtypeVal.homeomorphImage T).symm.trans (htor T hT).1.some) hκ hκ0 hκo
      (h T) (hh T hT)
    have hΨfix : ∀ S ∈ 𝒯, S ≠ T → ∀ x ∈ Subtype.val '' S, Ψ x = x := fun S hS hne x hx =>
      hΨout x fun hxr => (hκU hxr).2 (mem_biUnion ⟨hS, hne⟩ hx)
    refine ⟨Ψ.trans Φ, fun x hx => ?_, fun S hS x => ?_, fun S hS x hx => ?_⟩
    · show Φ (Ψ x) = x
      rw [hΨout x fun hxr => hx (hκU hxr).1, hΦout x hx]
    · show Φ (Ψ x) = h S x
      rcases hS with rfl | hS
      · rw [hΨT, hΦrest S ⟨hT, hT𝒮⟩ _ (h S x).2]
      · rw [hΨfix S (h𝒮' hS) (fun e => hT𝒮 (e ▸ hS)) _ x.2, hΦS S hS]
    · show Φ (Ψ x) = x
      rw [hΨfix S hS.1 (fun e => hS.2 (e ▸ mem_insert T 𝒮)) x hx,
        hΦrest S ⟨hS.1, fun h' => hS.2 (mem_insert_of_mem _ h')⟩ x hx]

/-- **Prescribed homotopic values.**  When on each torus of a family inside `M` the map `g` is a
bijection onto the image under `H` and homotopic to `H`, the homeomorphism `H` may be changed in
the interior of `M` to agree with `g` on the tori. -/
theorem exists_homeomorph_eqOn_of_homotopic {M : Set (EuclideanSpace ℝ (Fin 3))}
    {𝒯 : Set (Set M)} (hfin : 𝒯.Finite) (hdis : 𝒯.PairwiseDisjoint id)
    (htor : ∀ T ∈ 𝒯, Nonempty (T ≃ₜ Circle × Circle) ∧ Manifold3.IsTwoSided T ∧
      Subtype.val '' T ⊆ interior M)
    (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hg : ∀ T ∈ 𝒯, ∃ (hc : ContinuousOn g (Subtype.val '' T))
      (hb : BijOn g (Subtype.val '' T) (H '' (Subtype.val '' T))),
      (⟨hb.mapsTo.restrict, hc.mapsToRestrict hb.mapsTo⟩ :
          C(↥(Subtype.val '' T), ↥(H '' (Subtype.val '' T)))).Homotopic
        (H.image (Subtype.val '' T) : C(↥(Subtype.val '' T), ↥(H '' (Subtype.val '' T))))) :
    ∃ H₁ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      EqOn H₁ H (interior M)ᶜ ∧ H₁ '' M = H '' M ∧
        ∀ T ∈ 𝒯, EqOn H₁ g (Subtype.val '' T) ∧
          H₁ '' (Subtype.val '' T) = H '' (Subtype.val '' T) := by
  classical
  choose hc hb hhom using hg
  have key : ∀ T : Set M, ∃ h : ↥(Subtype.val '' T) ≃ₜ ↥(Subtype.val '' T), T ∈ 𝒯 →
      (h : C(↥(Subtype.val '' T), ↥(Subtype.val '' T))).Homotopic (ContinuousMap.id _) ∧
        ∀ x, H (h x) = g x := by
    intro T
    by_cases hT : T ∈ 𝒯
    · have : CompactSpace ↥(Subtype.val '' T) := isCompact_iff_compactSpace.1
        ((isCompact_iff_compactSpace.2 (htor T hT).1.some.symm.compactSpace).image
          continuous_subtype_val)
      let G : ↥(Subtype.val '' T) ≃ₜ ↥(H '' (Subtype.val '' T)) :=
        Continuous.homeoOfEquivCompactToT2 (f := (hb T hT).equiv g)
          ((hc T hT).mapsToRestrict (hb T hT).mapsTo)
      refine ⟨G.trans (H.image _).symm, fun _ => ⟨?_, fun x => ?_⟩⟩
      · convert (ContinuousMap.Homotopic.refl ((H.image (Subtype.val '' T)).symm :
          C(↥(H '' (Subtype.val '' T)), ↥(Subtype.val '' T)))).comp (hhom T hT) using 1
        · exact ContinuousMap.ext fun x => rfl
        · exact ContinuousMap.ext fun x => ((H.image _).symm_apply_apply x).symm
      · exact congrArg Subtype.val ((H.image _).apply_symm_apply (G x))
    · exact ⟨Homeomorph.refl _, fun h => absurd h hT⟩
  choose h hh using key
  obtain ⟨Φ, hout, hin⟩ := exists_homeomorph_eqOn_tori hfin hdis htor h fun T hT => (hh T hT).1
  refine ⟨Φ.trans H, fun x hx => congrArg H (hout x hx), ?_, fun T hT => ⟨fun x hx => ?_, ?_⟩⟩
  · show (fun x => H (Φ x)) '' M = H '' M
    rw [← image_image]
    refine congrArg (H '' ·) (Subset.antisymm ?_ fun x hx => ?_)
    · rintro _ ⟨x, hx, rfl⟩
      by_contra hout'
      have h2 := hout (Φ x) fun h' => hout' (interior_subset h')
      exact hout' (mem_of_eq_of_mem (Φ.injective h2) hx)
    · refine ⟨Φ.symm x, ?_, Φ.apply_symm_apply x⟩
      by_contra hx'
      have h2 := hout (Φ.symm x) fun h' => hx' (interior_subset h')
      exact hx' (mem_of_eq_of_mem (h2.symm.trans (Φ.apply_symm_apply x)) hx)
  · show H (Φ x) = g x
    exact (congrArg H (hin T hT ⟨x, hx⟩)).trans ((hh T hT).2 ⟨x, hx⟩)
  · show (fun x => H (Φ x)) '' _ = _
    rw [← image_image]
    refine congrArg (H '' ·) (Subset.antisymm ?_ fun x hx => ?_)
    · rintro _ ⟨x, hx, rfl⟩
      rw [hin T hT ⟨x, hx⟩]
      exact (h T _).2
    · refine ⟨((h T).symm ⟨x, hx⟩ : ↥(Subtype.val '' T)), Subtype.coe_prop _, ?_⟩
      rw [hin T hT, Homeomorph.apply_symm_apply]

end LowDimensionalTopology.Tower
