import Canon.AlgebraicTopology.Spectrum.LMS.ChangeOfGroup.Universal

/-!
# Coherent families with a strict composition law

The second law of a coherent family of equivariant spectra asks for a homotopy along a path of
isometries. If the isometries compose strictly and so do the maps, a stationary homotopy will do.

## Main results

* `ComplementaryLemmas.ChangeOfGroupPath.const`: the stationary homotopy of a map.
* `ComplementaryLemmas.exists_changeOfGroupPath_of_strict`: the strict law implies the second law.
-/

universe w u u' v

open CategoryTheory OnePoint Topology CoordinateFree

noncomputable section

namespace ComplementaryLemmas

/-- A continuous map from a closed part of `T × S` over a compact part of `T` is continuous on
one-point compactifications if it does not move the coordinate in `S`. -/
theorem continuous_onePointMap_of_compact {T S B : Type*} [TopologicalSpace T] [TopologicalSpace S]
    [TopologicalSpace B] [T2Space S] [T2Space B] {K : Set T} (hK : IsCompact K)
    {P : T × S → Prop} (hP : IsClosed {p | p.1 ∈ K ∧ P p})
    {f : {p : T × S // p.1 ∈ K ∧ P p} → B} (hf : Continuous f) {g : B → S} (hg : Continuous g)
    (hfg : ∀ p, g (f p) = p.1.2) : Continuous (OnePoint.map f) := by
  refine OnePoint.continuous_map hf ?_
  refine (Filter.hasBasis_coclosedCompact.tendsto_iff Filter.hasBasis_coclosedCompact).2
    fun C hC => ⟨f ⁻¹' C, ⟨hC.1.preimage hf, ?_⟩, fun z hz => hz⟩
  have h := hP.isClosedEmbedding_subtypeVal.isCompact_preimage (hK.prod (hC.2.image hg))
  exact h.of_isClosed_subset (hC.1.preimage hf) fun p hp => ⟨p.2.1, f p, hp, hfg p⟩

variable {H G₁ G₂ : Type w} [Group H] [Group G₁] [TopologicalSpace G₁] [Group G₂]
  [TopologicalSpace G₂] {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {U' : Type u'} [NormedAddCommGroup U'] [InnerProductSpace ℝ U'] {𝒰₁ : GUniverse G₁ U}
  {𝒰₂ : GUniverse G₂ U'}

/-- The stationary homotopy of a map along one isometry. -/
def ChangeOfGroupPath.const {β₁ : H →* G₁} {β₂ : H →* G₂} {j : U →ₗᵢ[ℝ] U'}
    {X : GPrespectrum.{w, u, v} 𝒰₁} {Y : GPrespectrum.{w, u', v} 𝒰₂}
    (ζ : ChangeOfGroupHom β₁ β₂ j X Y) :
    ChangeOfGroupPath β₁ β₂ (ContinuousMap.const _ ⟨j⟩) X Y where
  hom _ := ζ
  continuous_thom K hK V W hW := by
    rcases K.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
    · refine (continuous_const (y := Y.base W)).congr fun q => ?_
      obtain ⟨z, x⟩ := q
      induction z using OnePoint.rec with
      | infty => rfl
      | coe z => exact z.2.1.elim
    · have : FiniteDimensional ℝ W.1 := 𝒰₂.indexingSet.finiteDimensional_of_mem _ W.2
      have hP : IsClosed {p : unitInterval × W.1 | p.1 ∈ K ∧ (p.2 : U') ∈
          (V.1.map j.toLinearMap)ᗮ} :=
        (hK.isClosed.preimage continuous_fst).inter
          ((Submodule.isClosed_orthogonal _).preimage
            (continuous_subtype_val.comp continuous_snd))
      have h := continuous_onePointMap_of_compact hK hP
        (f := fun p => (⟨p.1.2, p.1.2.2, p.2.2⟩ : ↥(W.1 ⊓ (V.1.map j.toLinearMap)ᗮ)))
        (by fun_prop) (g := fun b => (⟨b.1, b.2.1⟩ : W.1)) (by fun_prop) fun _ => rfl
      refine ((ζ.map V W (hW t ht)).continuous.comp
        (continuous_snd.prodMk (h.comp continuous_fst))).congr fun q => ?_
      obtain ⟨z, x⟩ := q
      induction z using OnePoint.rec with
      | infty => exact ζ.map_infty V W _ x
      | coe z => rfl


variable {ι : Type*} {Γ : ι → Type w} [∀ i, Group (Γ i)] [∀ i, TopologicalSpace (Γ i)]
  {Ū : ι → Type u} [∀ i, NormedAddCommGroup (Ū i)] [∀ i, InnerProductSpace ℝ (Ū i)]

/-- A strict composition law gives the second law of a coherent family. -/
theorem exists_changeOfGroupPath_of_strict (𝔘 : CoherentUniverses Γ Ū) {i k l : ι} {α : Γ k →* Γ l}
    {δ : Γ i →* Γ k} (hα : α ∈ 𝔘.hom k l) (hδ : δ ∈ 𝔘.hom i k)
    (hj : 𝔘.iso i l (α.comp δ) = (𝔘.iso i k δ).comp (𝔘.iso k l α))
    {X : GPrespectrum.{w, u, v} (𝔘.gUniverse l)} {Y : GPrespectrum.{w, u, v} (𝔘.gUniverse k)}
    {Z : GPrespectrum.{w, u, v} (𝔘.gUniverse i)}
    (ζ₁ : ChangeOfGroupHom (α.comp δ) (MonoidHom.id _) (𝔘.iso i l (α.comp δ)) X Z)
    (ζ₂ : ChangeOfGroupHom α (MonoidHom.id _) (𝔘.iso k l α) X Y)
    (ζ₃ : ChangeOfGroupHom δ (MonoidHom.id _) (𝔘.iso i k δ) Y Z)
    (hζ : ∀ (V : (𝔘.gUniverse l).indexingSet) (W : (𝔘.gUniverse k).indexingSet)
        (W' : (𝔘.gUniverse i).indexingSet) h h' h'' x
        (a : ↥(W.1 ⊓ (V.1.map (𝔘.iso k l α).toLinearMap)ᗮ))
        (b : ↥(W'.1 ⊓ (W.1.map (𝔘.iso i k δ).toLinearMap)ᗮ))
        (c : ↥(W'.1 ⊓ (V.1.map (𝔘.iso i l (α.comp δ)).toLinearMap)ᗮ)),
        (c : Ū i) = 𝔘.iso i k δ a + b →
        ζ₁.map V W' h'' (x, .some c) = ζ₃.map W W' h' (ζ₂.map V W h (x, .some a), .some b)) :
    ∃ (γ : C(unitInterval, LinearIsometrySpace (Ū l) (Ū i)))
      (F : ChangeOfGroupPath (α.comp δ) (MonoidHom.id _) γ X Z),
      γ 0 = ⟨𝔘.iso i l (α.comp δ)⟩ ∧ γ 1 = ⟨(𝔘.iso i k δ).comp (𝔘.iso k l α)⟩ ∧
      (∀ t h u, γ t ((𝔘.gUniverse l).act (α (δ h)) u) = (𝔘.gUniverse i).act h (γ t u)) ∧
      (∀ (V : (𝔘.gUniverse l).indexingSet) (W : (𝔘.gUniverse i).indexingSet) h h' x
        (a : ↥(W.1 ⊓ (V.1.map (γ 0).toLinearIsometry.toLinearMap)ᗮ))
        (b : ↥(W.1 ⊓ (V.1.map (𝔘.iso i l (α.comp δ)).toLinearMap)ᗮ)), (a : Ū i) = b →
        (F.hom 0).map V W h (x, .some a) = ζ₁.map V W h' (x, .some b)) ∧
      ∀ (V : (𝔘.gUniverse l).indexingSet) (W : (𝔘.gUniverse k).indexingSet)
        (W' : (𝔘.gUniverse i).indexingSet) h h' h'' x
        (a : ↥(W.1 ⊓ (V.1.map (𝔘.iso k l α).toLinearMap)ᗮ))
        (b : ↥(W'.1 ⊓ (W.1.map (𝔘.iso i k δ).toLinearMap)ᗮ))
        (c : ↥(W'.1 ⊓ (V.1.map (γ 1).toLinearIsometry.toLinearMap)ᗮ)),
        (c : Ū i) = 𝔘.iso i k δ a + b →
        (F.hom 1).map V W' h'' (x, .some c) =
          ζ₃.map W W' h' (ζ₂.map V W h (x, .some a), .some b) :=
  ⟨_, ChangeOfGroupPath.const ζ₁, rfl, congrArg LinearIsometrySpace.mk hj,
    fun _ => 𝔘.iso_act i l (α.comp δ) (𝔘.comp_mem i k l α δ hα hδ),
    fun V W h _ x _ _ hab => congrArg (fun c => ζ₁.map V W h (x, .some c)) (Subtype.ext hab), hζ⟩

end ComplementaryLemmas
