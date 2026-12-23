/-
Mapping classes of a surface with boundary read in the surface got by capping it.
-/
import Canon.Bridge.Proofs.Surface.CappedExtension
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Surface.NielsenThurston

/-!
# Mapping classes of a bordered surface in its capping

A diffeomorphism of the capped surface which is the identity about the closed discs restricts to a
diffeomorphism of the bordered surface fixing the boundary.  Isotopic diffeomorphisms extend to
maps homotopic relative to the centres, also when the isotopy moves the boundary.  A map keeping
a system of essential curves has a power keeping one of them.

## Main definitions

* `QuantumRep.Capping.extendDiffeoHom`: the extension on the diffeomorphisms fixing the boundary.

## Main results

* `QuantumRep.Capping.exists_diffeoGroup_map_eq`: restriction;
* `QuantumRep.Capping.homotopicRel_of_mk_eq`, `QuantumRep.Capping.homotopicRel_one_of_isotopic`;
* `QuantumRep.exists_iterate_image_eq_of_isEssentialCurveSystem`.
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

/-- A homeomorphism mapping a system of essential curves onto itself has a positive power
mapping one of the curves onto itself. -/
theorem exists_iterate_image_eq_of_isEssentialCurveSystem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*}
    [TopologicalSpace S] [ChartedSpace H S] [T2Space S] {P C : Set S}
    (hC : Surface.IsEssentialCurveSystem I P C) (f : S ≃ₜ S) (hf : f '' C = C) :
    ∃ m : ℕ, 0 < m ∧ ∃ c : Set ↥(I.interior S \ P), Surface.IsSimpleClosedCurve c ∧
      ¬ Surface.IsContractibleCurve c ∧ ¬ Surface.IsPeripheralLoop c ∧
      (⇑f)^[m] '' (Subtype.val '' c) = Subtype.val '' c := by
  obtain ⟨n, c, hc, hdisj, hCc, hne⟩ := hC
  let D : Fin n → Set S := fun i => Subtype.val '' c i
  have hcl : ∀ i, IsClosed (D i) ∧ IsPreconnected (D i) ∧ (D i).Nonempty := fun i => by
    obtain ⟨γ, hγ, hγc⟩ := (hc i).1
    have hD : D i = range (Subtype.val ∘ γ) := by rw [range_comp, hγc]
    have hcont : Continuous (Subtype.val ∘ γ) := continuous_subtype_val.comp hγ.continuous
    rw [hD]
    exact ⟨(isCompact_range hcont).isClosed, isPreconnected_range hcont, range_nonempty _⟩
  have hDd : ∀ i j, i ≠ j → Disjoint (D i) (D j) := fun i j h =>
    (disjoint_image_iff Subtype.val_injective).2 (hdisj h)
  have hstep : ∀ i, ∃ j, f '' D i ⊆ D j := fun i => by
    obtain ⟨x, hx⟩ := (hcl i).2.2
    have hfx : f x ∈ C := hf ▸ mem_image_of_mem f (hCc ▸ mem_iUnion.2 ⟨i, hx⟩)
    rw [hCc, mem_iUnion] at hfx
    obtain ⟨j, hj⟩ := hfx
    refine ⟨j, ?_⟩
    let B : Set S := ⋃ l : {l : Fin n // l ≠ j}, D l
    have hB : IsClosed B := isClosed_iUnion_of_finite fun l => (hcl l).1
    rintro y hy
    have hsub : f '' D i ⊆ D j ∪ B := by
      rintro _ ⟨z, hz, rfl⟩
      have : f z ∈ C := hf ▸ mem_image_of_mem f (hCc ▸ mem_iUnion.2 ⟨i, hz⟩)
      rw [hCc, mem_iUnion] at this
      obtain ⟨l, hl⟩ := this
      by_cases hlj : l = j
      · subst hlj; exact Or.inl hl
      · exact Or.inr (mem_iUnion.2 ⟨⟨l, hlj⟩, hl⟩)
    rcases hsub hy with h | h
    · exact h
    · obtain ⟨w, -, hwj, hwB⟩ := isPreconnected_closed_iff.1
        ((hcl i).2.1.image f f.continuous.continuousOn) (D j) B (hcl j).1 hB hsub
        ⟨_, mem_image_of_mem f hx, hj⟩ ⟨y, hy, h⟩
      obtain ⟨⟨l, hl⟩, hwl⟩ := mem_iUnion.1 hwB
      exact absurd hwl (disjoint_left.1 (hDd j l (Ne.symm hl)) hwj)
  choose σ hσ using hstep
  have hindex : ∀ i j x, x ∈ D i → x ∈ D j → i = j := fun i j x hi hj =>
    by_contra fun h => disjoint_left.1 (hDd i j h) hi hj
  have hpre : ∀ j, ∀ y ∈ D j, ∃ i, ∃ x ∈ D i, f x = y ∧ σ i = j := fun j y hy => by
    have hyC : y ∈ f '' C := hf.symm ▸ hCc ▸ mem_iUnion.2 ⟨j, hy⟩
    obtain ⟨x, hx, rfl⟩ := hyC
    rw [hCc, mem_iUnion] at hx
    obtain ⟨i, hi⟩ := hx
    exact ⟨i, x, hi, rfl, hindex _ _ _ (hσ i (mem_image_of_mem f hi)) hy⟩
  have hsurj : Surjective σ := fun j => by
    obtain ⟨y, hy⟩ := (hcl j).2.2
    obtain ⟨i, -, -, -, hi⟩ := hpre j y hy
    exact ⟨i, hi⟩
  have hbij : Bijective σ := Finite.surjective_iff_bijective.1 hsurj
  have heq : ∀ i, f '' D i = D (σ i) := fun i => (hσ i).antisymm fun y hy => by
    obtain ⟨l, x, hx, rfl, hl⟩ := hpre _ y hy
    obtain rfl := hbij.1 hl
    exact mem_image_of_mem f hx
  have hit : ∀ (m : ℕ) i, (⇑f)^[m] '' D i = D (σ^[m] i) := fun m i => by
    induction m with
    | zero => simp
    | succ m ih => rw [iterate_succ', image_comp, ih, heq, iterate_succ_apply']
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective σ hbij
  obtain ⟨x, hx⟩ := hne
  rw [hCc, mem_iUnion] at hx
  obtain ⟨i₀, -⟩ := hx
  refine ⟨orderOf τ, orderOf_pos τ, c i₀, (hc i₀).1, (hc i₀).2.1, (hc i₀).2.2,
    (hit _ i₀).trans ?_⟩
  rw [show σ^[orderOf τ] i₀ = (τ ^ orderOf τ) i₀ from (congrFun (Equiv.Perm.coe_pow τ _) i₀).symm,
    pow_orderOf_eq_one]
  rfl

namespace Capping

variable {S X : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
      [IsManifold (𝓡 2) ∞ X]
  [CompactSpace S] [T2Space X] {n : ℕ} (κ : Capping S X n)
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡 2) X}

omit [CompactSpace S] in
/-- The diffeomorphisms of the group fix the boundary. -/
theorem diffeoGroup_le_fixing :
    Surface.diffeoGroup o (∅ : Set S) ≤ Homeomorph.fixing ((𝓡∂ 2).boundary S) :=
  fun _ hf => hf.1.2

variable (o) in
/-- Extension by the identity, on the diffeomorphisms fixing the boundary. -/
def extendDiffeoHom : Surface.diffeoGroup o (∅ : Set S) →* (X ≃ₜ X) :=
  κ.extendHom.comp (Subgroup.inclusion diffeoGroup_le_fixing)

omit [IsManifold (𝓡 2) ∞ X] in
/-- The extension as a function. -/
theorem coe_extendDiffeoHom (f : Surface.diffeoGroup o (∅ : Set S)) :
    ⇑(κ.extendDiffeoHom o f) = κ.extendMap (f : S ≃ₜ S) :=
  rfl

omit [IsManifold (𝓡 2) ∞ X] in
/-- The extension fixes the centres. -/
theorem extendDiffeoHom_centre (f : Surface.diffeoGroup o (∅ : Set S)) {p : X}
    (hp : p ∈ κ.centres) : κ.extendDiffeoHom o f p = p :=
  κ.extendMap_centre f.2.1.2 hp

omit [IsManifold (𝓡 2) ∞ X] in
/-- Diffeomorphisms with the same class extend to maps homotopic relative to the centres. -/
theorem homotopicRel_of_mk_eq {f g : Surface.diffeoGroup o (∅ : Set S)}
    (h : (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) = QuotientGroup.mk g) :
    (κ.extendDiffeoHom o f : C(X, X)).HomotopicRel (κ.extendDiffeoHom o g) κ.centres := by
  obtain ⟨F, -, hF, h0, h1⟩ := Surface.Mod.mk_eq_mk_iff.1 h
  exact κ.homotopicRel_extendHom _ _ F hF.continuous h0 h1

omit [IsManifold (𝓡 2) ∞ X] in
/-- A diffeomorphism isotopic to the identity by an isotopy which may move the boundary extends
to a map homotopic to the identity relative to the centres. -/
theorem homotopicRel_one_of_isotopic {f : Surface.diffeoGroup o (∅ : Set S)}
    {G : Subgroup (S ≃ₜ S)} (h : Surface.SmoothIsotopicThrough (𝓡∂ 2) G (f : S ≃ₜ S) 1) :
    (κ.extendDiffeoHom o f : C(X, X)).HomotopicRel (ContinuousMap.id X) κ.centres := by
  obtain ⟨F, -, hF, h0, h1⟩ := h
  have h2 := κ.homotopicRel_extendHom (Subgroup.inclusion diffeoGroup_le_fixing f)
    (Subgroup.inclusion diffeoGroup_le_fixing (1 : Surface.diffeoGroup o (∅ : Set S))) F
    hF.continuous h0 h1
  rw [map_one, map_one] at h2
  exact h2

/-- A diffeomorphism of the capped surface which is the identity about the closed discs restricts
to one of the bordered surface fixing the boundary. -/
theorem exists_diffeoGroup_map_eq (hκ : o.Preserves o' κ.map)
    (F : Surface.diffeoGroup o' (∅ : Set X)) {V : Set X} (hV : IsOpen V)
    (hVd : ∀ i z, ‖z‖ ≤ 1 → κ.disc i z ∈ V) (hFV : ∀ y ∈ V, (F : X ≃ₜ X) y = y) :
    ∃ f : Surface.diffeoGroup o (∅ : Set S),
      ∀ x, κ.map ((f : S ≃ₜ S) x) = (F : X ≃ₜ X) (κ.map x) := by
  have hFV' : ∀ y ∈ V, (F : X ≃ₜ X).symm y = y := fun y hy => by
    rw [Homeomorph.symm_apply_eq, hFV y hy]
  have hkeep : ∀ G : X ≃ₜ X, (∀ y ∈ V, G y = y) → ∀ x, G (κ.map x) ∈ range κ.map := by
    intro G hG x
    rcases κ.exists_eq_map_or_disc (G (κ.map x)) with h | ⟨i, z, hz, hzx⟩
    · exact h
    · have h := hVd i z hz.le
      rw [hzx] at h
      exact ⟨x, G.injective (hG _ h).symm⟩
  choose f hf using hkeep (F : X ≃ₜ X) hFV
  choose f' hf' using hkeep (F : X ≃ₜ X).symm hFV'
  have hfc : Continuous f := by
    rw [κ.isClosedEmbedding_map.isInducing.continuous_iff, show κ.map ∘ f = _ from funext hf]
    exact (Homeomorph.continuous _).comp κ.contMDiff_map.continuous
  have hfc' : Continuous f' := by
    rw [κ.isClosedEmbedding_map.isInducing.continuous_iff, show κ.map ∘ f' = _ from funext hf']
    exact (Homeomorph.continuous _).comp κ.contMDiff_map.continuous
  let e : S ≃ₜ S :=
    { toFun := f
      invFun := f'
      left_inv := fun x => κ.injective_map (by rw [hf', hf, Homeomorph.symm_apply_apply])
      right_inv := fun x => κ.injective_map (by rw [hf, hf', Homeomorph.apply_symm_apply])
      continuous_toFun := hfc
      continuous_invFun := hfc' }
  have hbV : ∀ b ∈ (𝓡∂ 2).boundary S, κ.map b ∈ V := fun b hb => by
    have h : κ.map b ∈ κ.map '' (𝓡∂ 2).boundary S := mem_image_of_mem _ hb
    rw [κ.image_boundary, mem_iUnion] at h
    obtain ⟨i, z, hz, hzb⟩ := h
    exact hzb ▸ hVd i z (by simpa using le_of_eq (mem_sphere_zero_iff_norm.1 hz))
  have hfix : ∀ b ∈ (𝓡∂ 2).boundary S, e b = b := fun b hb =>
    κ.injective_map ((hf b).trans (hFV _ (hbV b hb)))
  have hcases : ∀ (G : X ≃ₜ X) (d : S ≃ₜ S), ContMDiff (𝓡 2) (𝓡 2) ∞ G →
      (∀ y ∈ V, G y = y) → (∀ x, κ.map (d x) = G (κ.map x)) →
      (∀ b ∈ (𝓡∂ 2).boundary S, d b = b) → ∀ x, (d =ᶠ[𝓝 x] id) ∨
        ∃ hloc : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡 2) ∞ κ.map (d x),
          d =ᶠ[𝓝 x] hloc.localInverse ∘ (G ∘ κ.map) := by
    intro G d hG hGV hd hdb x
    by_cases hb : x ∈ (𝓡∂ 2).boundary S
    · left
      have hnhds : κ.map ⁻¹' V ∈ 𝓝 x :=
        (hV.preimage κ.contMDiff_map.continuous).mem_nhds (hbV x hb)
      filter_upwards [hnhds] with y hy
      exact κ.injective_map ((hd y).trans (hGV _ hy))
    · right
      have hint : (𝓡∂ 2).IsInteriorPoint (d x) := by
        by_contra h
        have hm : d x ∈ (𝓡∂ 2).boundary S := by
          rw [← (𝓡∂ 2).compl_interior]; exact h
        exact hb (d.injective (hdb _ hm) ▸ hm)
      let hloc := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hint
        (Eventually.of_forall fun y => κ.contMDiff_map y) (κ.bijective_mfderiv_map _)
      refine ⟨hloc, ?_⟩
      have hsrc : ∀ᶠ y in 𝓝 x, d y ∈ hloc.localInverse.target :=
        d.continuous.continuousAt.preimage_mem_nhds
          (hloc.localInverse.open_target.mem_nhds hloc.localInverse_mem_target)
      filter_upwards [hsrc] with y hy
      simp only [comp_apply, ← hd y, hloc.localInverse_left_inv hy]
  have hsmooth : ∀ (G : X ≃ₜ X) (d : S ≃ₜ S), ContMDiff (𝓡 2) (𝓡 2) ∞ G →
      (∀ y ∈ V, G y = y) → (∀ x, κ.map (d x) = G (κ.map x)) →
      (∀ b ∈ (𝓡∂ 2).boundary S, d b = b) → ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ d := by
    intro G d hG hGV hd hdb x
    rcases hcases G d hG hGV hd hdb x with h | ⟨hloc, h⟩
    · exact contMDiffAt_id.congr_of_eventuallyEq h
    · refine ContMDiffAt.congr_of_eventuallyEq (ContMDiffAt.comp x ?_
        ((hG _).comp x (κ.contMDiff_map x))) h
      simp only [comp_apply, ← hd x]
      exact hloc.localInverse_contMDiffAt
  have hFs := Surface.contMDiff_of_mem_diffeoGroup F.2
  have hfix' : ∀ b ∈ (𝓡∂ 2).boundary S, e.symm b = b := fun b hb => by
    rw [Homeomorph.symm_apply_eq, hfix b hb]
  have he : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ e := hsmooth _ e hFs hFV hf hfix
  have he' : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ e.symm :=
    hsmooth _ e.symm (Surface.contMDiff_symm_of_mem_diffeoGroup F.2) hFV' hf' hfix'
  have hor : o.Preserves o e := fun x => by
    rcases hcases _ e hFs hFV hf hfix x with h | ⟨hloc, h⟩
    · exact (o.preservesAt_id x).congr_of_eventuallyEq h.symm
    · have hψ : MDifferentiableAt (𝓡 2) (𝓡∂ 2) hloc.localInverse (κ.map (e x)) :=
        hloc.localInverse_contMDiffAt.mdifferentiableAt (by simp)
      have h1 : o'.PreservesAt o hloc.localInverse (κ.map (e x)) :=
        Manifold.Orientation.PreservesAt.of_comp_right (hκ (e x))
          ((o.preservesAt_id (e x)).congr_of_eventuallyEq
            (hloc.localInverse_eventuallyEq_left).symm) hψ
          ((κ.contMDiff_map _).mdifferentiableAt (by simp))
      rw [show κ.map (e x) = _ from hf x] at h1 hψ
      have h2 : o.PreservesAt o' ((F : X ≃ₜ X) ∘ κ.map) x :=
        (F.2.1.1.2.2 (κ.map x)).comp (hκ x) ((hFs _).mdifferentiableAt (by simp))
          ((κ.contMDiff_map x).mdifferentiableAt (by simp))
      exact (Manifold.Orientation.PreservesAt.comp (f := (F : X ≃ₜ X) ∘ κ.map)
        (g := hloc.localInverse) h1 h2 hψ
        (((hFs _).comp x (κ.contMDiff_map x)).mdifferentiableAt (by simp))).congr_of_eventuallyEq
          h.symm
  exact ⟨⟨e, ⟨⟨he, he', hor⟩, hfix⟩, image_empty _⟩, hf⟩

omit [IsManifold (𝓡 2) ∞ X] in
/-- A map which is the identity on the closed discs and restricts to a diffeomorphism is its
extension. -/
theorem extendDiffeoHom_eq_of_map_eq (f : Surface.diffeoGroup o (∅ : Set S)) (F : X ≃ₜ X)
    (hFd : ∀ i z, ‖z‖ ≤ 1 → F (κ.disc i z) = κ.disc i z)
    (hf : ∀ x, κ.map ((f : S ≃ₜ S) x) = F (κ.map x)) : κ.extendDiffeoHom o f = F := by
  refine Homeomorph.ext fun y => ?_
  rw [coe_extendDiffeoHom]
  rcases κ.exists_eq_map_or_disc y with ⟨x, rfl⟩ | ⟨i, z, hz, rfl⟩
  · rw [extendMap_map, hf]
  · rw [κ.extendMap_disc f.2.1.2 i hz.le, hFd i z hz.le]

end Capping

end QuantumRep
