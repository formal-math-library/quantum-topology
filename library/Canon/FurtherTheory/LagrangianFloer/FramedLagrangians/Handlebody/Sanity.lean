/-
Tests for the framed Lagrangian of a handlebody.
-/
import Canon.FurtherTheory.LagrangianFloer.FramedLagrangians.Handlebody
import Canon.Lemmas.FurtherTheory.LagrangianFloer.FramedChart
import Canon.Lemmas.FurtherTheory.LagrangianFloer.FramedExistence
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LargerManifold.SpinIsomorphism
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TorusGenerators
import Canon.Lemmas.Manifold3.HeegaardSphere
import Canon.Lemmas.FurtherNotions.SkeinFloer.DyingGenerators
import Canon.Lemmas.FurtherNotions.SkeinFloer.FramedPair
import Canon.Lemmas.FurtherNotions.SkeinFloer.LastPair

/-!
# Tests for the framed Lagrangian of a handlebody

The framed Lagrangians of a Heegaard splitting consist of the classes of the representations that
extend over its compression bodies.  They are complex Lagrangians of the twisted character variety,
with one spin structure each, and as spaces they are the representation varieties of the groups of
the handlebodies; they meet in the representation variety of the three-manifold.  They have the
equations of the source, as for the splitting of the three-sphere into two solid tori.
-/

noncomputable section

namespace FurtherTheory.LagrangianFloer.HandlebodySanity

open FarTopology.SkeinFloer hiding Coord
open Manifold Manifold3 Set Topology TwistedCharacterVariety
open scoped Manifold ContDiff MatrixGroups

universe u

/-- The twisted representations of the free group on standard generators. -/
abbrev Rep (n : ℕ) : Type := TwistedRep (MulEquiv.refl (FreeGroup (Fin n ⊕ Fin n)))

variable {Y : Type u} [TopologicalSpace Y] {g : ℕ} {U₀ U₁ : Set Y}

/-- The group of the closed surface of genus `g`, with its standard generators. -/
abbrev SurfaceGroup (g : ℕ) : Type :=
  PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g)))

/-- **The first compression body**: for a ball around the base point, the classes of the first
framed Lagrangian are those of the representations that extend over the connected sum of the
handlebody and half of the thickened torus, without the line over the point `w`. -/
theorem classOf_mem_fst_iff [T2Space Y] {h : IsHeegaardSplitting g U₀ U₁} (L : FramedLagrangians h)
    (ρ : TwistedRep L.sumGenerators) : FurtherNotions.classOf L.sumGenerators ρ ∈
        framedLagrangian inter_subset_left ⟨L.basePoint.1, L.basePoint.2.1⟩ L.generators ↔
      ∃ σ : FundamentalGroup (TorusSum.part L.ball U₀ (Iic (1 / 2))) _ →* SL(2, ℂ), ρ.1 = σ.comp
        (inclusionMap (TorusSum.part_mono L.ball inter_subset_left
          (singleton_subset_iff.2 self_mem_Iic)) _) := by
  rw [← L.mem_fst_iff, L.classOf_mem_fst_iff, FurtherNotions.classOf_mem_framedLagrangian_iff]

/-- **The second compression body**: the same with the other half of the thickened torus. -/
theorem classOf_mem_snd_iff [T2Space Y] {h : IsHeegaardSplitting g U₀ U₁} (L : FramedLagrangians h)
    (ρ : TwistedRep L.sumGenerators) : FurtherNotions.classOf L.sumGenerators ρ ∈
        framedLagrangian inter_subset_right ⟨L.basePoint.1, L.basePoint.2.1⟩ L.generators ↔
      ∃ σ : FundamentalGroup (TorusSum.part L.ball U₁ (Ici (1 / 2))) _ →* SL(2, ℂ), ρ.1 = σ.comp
        (inclusionMap (TorusSum.part_mono L.ball inter_subset_right
          (singleton_subset_iff.2 self_mem_Ici)) _) := by
  rw [← L.mem_snd_iff, L.classOf_mem_snd_iff, FurtherNotions.classOf_mem_framedLagrangian_iff]

/-- The class of a twisted representation lies in the framed Lagrangian if and only if its values at
the first generators come from a representation of the group of the handlebody. -/
theorem mk_mem_iff {S U : Set Y} (hU : S ⊆ U) (z : S) (φ : SurfaceGroup g ≃* FundamentalGroup S z)
    (ρ : Rep (g + 1)) : mk ρ ∈ framedLagrangian hU z φ ↔
      ∃ η : FundamentalGroup U ⟨z, hU z.2⟩ →* SL(2, ℂ), ∀ s : Fin g ⊕ Fin g,
        ρ.1 (.of (s.map Fin.castSucc Fin.castSucc)) = η (inclusionMap hU z (φ (.of s))) :=
  FurtherNotions.classOf_mem_framedLagrangian_iff (.refl _) hU z φ ρ

section Splitting

variable [T2Space Y] (h : IsHeegaardSplitting g U₀ U₁) (z : ↥(U₀ ∩ U₁))
  (φ : SurfaceGroup g ≃* FundamentalGroup ↥(U₀ ∩ U₁) z)

/-- The homomorphism from the group of the surface to that of the first handlebody. -/
abbrev toFst : SurfaceGroup g →* FundamentalGroup U₀ ⟨z, z.2.1⟩ :=
  (inclusionMap inter_subset_left z).comp φ.toMonoidHom

/-- The homomorphism from the group of the surface to that of the second handlebody. -/
abbrev toSnd : SurfaceGroup g →* FundamentalGroup U₁ ⟨z, z.2.2⟩ :=
  (inclusionMap inter_subset_right z).comp φ.toMonoidHom

include h in
/-- **The chart around the representations of the closed surface**: the tuples near them, completed
by a last pair, are an open part of the twisted character variety.  It contains both Lagrangians,
which consist of the tuples that come from representations of the groups of the handlebodies. -/
theorem exists_chart : ∃ κ : twistedNeighbourhood g → TwistedCharacterVariety (g + 1),
    IsOpenEmbedding κ ∧ (∀ x ρ, ρ.matrices = stabilise x.1 → κ x = mk ρ) ∧
    κ '' (Subtype.val ⁻¹' factoringTuples (toFst z φ)) = framedLagrangian inter_subset_left z φ ∧
    κ '' (Subtype.val ⁻¹' factoringTuples (toSnd z φ)) = framedLagrangian inter_subset_right z φ :=
  FurtherNotions.exists_chart h z φ

/-- The representations of a group onto which the surface group maps, as a space of tuples. -/
theorem exists_homeomorph_factoringTuples {π : Type*} [Group π] (ι : SurfaceGroup g →* π)
    (hι : Function.Surjective ι) :
    let _ := CharacterVariety.repTopology π
    ∃ e : (π →* SL(2, ℂ)) ≃ₜ factoringTuples ι, ∀ η,
      (e η).1 = tupleArray fun s => η (ι (.of s)) := by
  intro _
  have hcl : Subgroup.closure (range fun s => ι (PresentedGroup.of s)) = ⊤ := by
    rw [range_comp', ← MonoidHom.map_closure, PresentedGroup.closure_range_of,
      ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.2 hι]
  have hemb : IsEmbedding fun η : π →* SL(2, ℂ) => tupleArray fun s => η (ι (.of s)) :=
    ⟨⟨CharacterVariety.repTopology_eq_induced_of_closure _ hcl⟩, fun η η' h =>
      MonoidHom.eq_of_eqOn_dense hcl (by rintro _ ⟨s, rfl⟩; exact Subtype.ext (congrFun h s))⟩
  exact ⟨hemb.toHomeomorph.trans (.setCongr (factoringTuples_eq_range ι).symm), fun η => rfl⟩

/-- The twisted representation `ρ` has the values `x` at the first generators, and the anticommuting
pair `!![i, 0; 0, -i]`, `!![0, 1; -1, 0]` at the last two. -/
def IsCompletion (x : Fin g ⊕ Fin g → SL(2, ℂ)) (ρ : Rep (g + 1)) : Prop :=
  (∀ s, ρ.1 (.of (s.map Fin.castSucc Fin.castSucc)) = x s) ∧
    (ρ.1 (.of (.inl (Fin.last g)))).1 = !![Complex.I, 0; 0, -Complex.I] ∧
      (ρ.1 (.of (.inr (Fin.last g)))).1 = !![0, 1; -1, 0]

omit [T2Space Y] in
/-- A space of tuples with `∏ [Aᵢ, Bᵢ] = 1` is the space of their classes in the chart. -/
theorem exists_homeomorph_image {κ : twistedNeighbourhood g → TwistedCharacterVariety (g + 1)}
    (hκ : IsOpenEmbedding κ) (hκ' : ∀ x ρ, ρ.matrices = stabilise x.1 → κ x = mk ρ) {R : Type*}
    [TopologicalSpace R] {T : Set (SurfaceTuple g)} (hT : T ⊆ twistedNeighbourhood g)
    (hT' : ∀ x ∈ T, commutatorProduct x = 1) (e : R ≃ₜ T) :
    ∃ F : R ≃ₜ ↥(κ '' (Subtype.val ⁻¹' T)), ∀ r x ρ, (e r).1 = tupleArray x → IsCompletion x ρ →
      (F r).1 = mk ρ := by
  have h1 : IsEmbedding (κ ∘ inclusion hT) := hκ.isEmbedding.comp (.inclusion hT)
  have h2 : range (κ ∘ inclusion hT) = κ '' (Subtype.val ⁻¹' T) := by
    rw [range_comp, range_inclusion]
    rfl
  exact ⟨e.trans (h1.toHomeomorph.trans (.setCongr h2)), fun r x ρ hx hρ => hκ' _ ρ
    ((FurtherNotions.matrices_eq_stabilise_iff (hT' _ (e r).2) ρ).2 ⟨fun s =>
      (congrArg Subtype.val (hρ.1 s)).trans (congrFun hx s).symm, hρ.2⟩)⟩

include h in
/-- **The framed Lagrangians are the spaces of the representations of the groups of the
handlebodies**: a representation stands for the twisted one with its values at the first generators
and the fixed anticommuting last pair. -/
theorem exists_homeomorph_rep :
    (let _ := CharacterVariety.repTopology (FundamentalGroup U₀ ⟨z, z.2.1⟩)
      ∃ e : (FundamentalGroup U₀ ⟨z, z.2.1⟩ →* SL(2, ℂ)) ≃ₜ framedLagrangian inter_subset_left z φ,
        ∀ η ρ, IsCompletion (fun s => η (toFst z φ (.of s))) ρ → (e η).1 = mk ρ) ∧
    let _ := CharacterVariety.repTopology (FundamentalGroup U₁ ⟨z, z.2.2⟩)
    ∃ e : (FundamentalGroup U₁ ⟨z, z.2.2⟩ →* SL(2, ℂ)) ≃ₜ framedLagrangian inter_subset_right z φ,
      ∀ η ρ, IsCompletion (fun s => η (toSnd z φ (.of s))) ρ → (e η).1 = mk ρ := by
  obtain ⟨κ, hκ, hκ', h₀, h₁⟩ := exists_chart h z φ
  rw [← h₀, ← h₁]
  constructor <;> intro _
  · obtain ⟨e, he⟩ := exists_homeomorph_factoringTuples (toFst z φ)
      ((Splitting.surjective_map_surface_fst h _).comp φ.surjective)
    obtain ⟨F, hF⟩ := exists_homeomorph_image hκ hκ' (fun x hx => hx.1)
      (fun x hx => commutatorProduct_of_mem hx) e
    exact ⟨F, fun η ρ => hF η _ ρ (he η)⟩
  · obtain ⟨e, he⟩ := exists_homeomorph_factoringTuples (toSnd z φ)
      ((Splitting.surjective_map_surface_snd h _).comp φ.surjective)
    obtain ⟨F, hF⟩ := exists_homeomorph_image hκ hκ' (fun x hx => hx.1)
      (fun x hx => commutatorProduct_of_mem hx) e
    exact ⟨F, fun η ρ => hF η _ ρ (he η)⟩

/-- The representations of a free group are families of matrices, the values at a basis. -/
theorem exists_homeomorph_basis {π : Type*} [Group π] (B : FreeGroupBasis (Fin g) π) :
    let _ := CharacterVariety.repTopology π
    ∃ e : (π →* SL(2, ℂ)) ≃ₜ (Fin g → SL(2, ℂ)), ∀ η i, e η i = η (B i) := by
  intro _
  have hB : Subgroup.closure (range B) = ⊤ := by
    have h1 : range B = B.repr.symm.toMonoidHom '' range FreeGroup.of := by
      rw [← range_comp]
      rfl
    rw [h1, ← MonoidHom.map_closure, FreeGroup.closure_range_of, ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.2 B.repr.symm.surjective
  have hv : IsInducing fun (x : Fin g → SL(2, ℂ)) i => (x i).1 := .piMap fun _ => .subtypeVal
  exact ⟨B.lift.symm.toHomeomorphOfIsInducing (hv.of_comp_iff.1
    ⟨CharacterVariety.repTopology_eq_induced_of_closure _ hB⟩), fun η i => rfl⟩

include h in
/-- **The framed Lagrangians are products of `g` copies of `SL₂(ℂ)`.** -/
theorem exists_homeomorph_prod :
    Nonempty (framedLagrangian inter_subset_left z φ ≃ₜ (Fin g → SL(2, ℂ))) ∧
      Nonempty (framedLagrangian inter_subset_right z φ ≃ₜ (Fin g → SL(2, ℂ))) := by
  obtain ⟨⟨e₀, -⟩, e₁, -⟩ := exists_homeomorph_rep h z φ
  obtain ⟨f₀, -⟩ := h.exists_homeomorph_fst
  obtain ⟨f₁, -⟩ := h.exists_homeomorph_snd
  obtain ⟨B₀⟩ := nonempty_freeGroupBasis_of_homeomorph_handlebody f₀ ⟨z, z.2.1⟩
  obtain ⟨B₁⟩ := nonempty_freeGroupBasis_of_homeomorph_handlebody f₁ ⟨z, z.2.2⟩
  let _ := CharacterVariety.repTopology (FundamentalGroup U₀ ⟨z, z.2.1⟩)
  let _ := CharacterVariety.repTopology (FundamentalGroup U₁ ⟨z, z.2.2⟩)
  exact ⟨⟨e₀.symm.trans (exists_homeomorph_basis B₀).choose⟩,
    ⟨e₁.symm.trans (exists_homeomorph_basis B₁).choose⟩⟩

include h in
/-- **The framed Lagrangians meet in the space of the representations of the group of `Y`**. -/
theorem exists_homeomorph_inter :
    let _ := CharacterVariety.repTopology (FundamentalGroup Y z.1)
    ∃ e : (FundamentalGroup Y z.1 →* SL(2, ℂ)) ≃ₜ
        ↥(framedLagrangian inter_subset_left z φ ∩ framedLagrangian inter_subset_right z φ),
      ∀ η ρ, IsCompletion (fun s => η (Splitting.surfaceToSpace U₀ U₁ z (φ (.of s)))) ρ →
        (e η).1 = mk ρ := by
  intro _
  obtain ⟨κ, hκ, hκ', h₀, h₁⟩ := exists_chart h z φ
  obtain ⟨w₀, w₁, hw₀, hw₁⟩ := SkeinFloer.exists_words h z φ
  obtain ⟨-, e, he⟩ := exists_homeomorph_intersection ⟨z, φ, w₀, w₁, hw₀, hw₁⟩ h
  obtain ⟨F, hF⟩ := exists_homeomorph_image hκ hκ' (fun x hx => hx.1.1)
    (fun x hx => commutatorProduct_of_mem hx.1) e
  rw [← h₀, ← h₁, ← image_inter hκ.injective, ← preimage_inter]
  exact ⟨F, fun η ρ => hF η _ ρ (funext (he η))⟩

include h in
/-- **The framed Lagrangians are complex Lagrangians** of the twisted character variety, with spin
structures. -/
theorem exists_carrier_eq :
    (∃ L : SpinLagrangian (FurtherNotions.isHolomorphicSymplecticForm_form g),
      L.carrier = framedLagrangian inter_subset_left z φ) ∧
    ∃ L : SpinLagrangian (FurtherNotions.isHolomorphicSymplecticForm_form g),
      L.carrier = framedLagrangian inter_subset_right z φ :=
  FurtherNotions.exists_spinLagrangian h z φ

include h in
/-- The framed Lagrangians have only one spin structure. -/
theorem exists_spin_iso {L : SpinLagrangian (FurtherNotions.isHolomorphicSymplecticForm_form g)}
    (hL : L.carrier = framedLagrangian inter_subset_left z φ ∨
      L.carrier = framedLagrangian inter_subset_right z φ) (S : CanonicalRoot (g * 3) L.carrier) :
    ∃ ψ : ∀ x, L.spin.fibre x →L[ℂ] S.fibre x,
      (Continuous fun x => Bundle.TotalSpace.mk' (ℂ →L[ℂ] ℂ)
        (E := fun x => L.spin.fibre x →L[ℂ] S.fibre x) x (ψ x)) ∧
      ∀ x s, S.square x (ψ x s) = L.spin.square x s := by
  have : SimplyConnectedSpace L.carrier := by
    rcases hL with hL | hL <;> rw [hL]
    exacts [(FurtherNotions.simplyConnectedSpace_framedLagrangian h z φ).1,
      (FurtherNotions.simplyConnectedSpace_framedLagrangian h z φ).2]
  exact L.spin.exists_hom_square_eq S

include h in
/-- **The equations of the framed Lagrangians**: when half of the generators, such as `a₁, …, a_g`,
die in a handlebody, its Lagrangian consists of the classes of the representations with value `1` at
them. -/
theorem mk_mem_iff_of_dies {a b : Fin g → Fin g ⊕ Fin g} (hab : ∀ s, s ∈ range a ∪ range b)
    (ρ : Rep (g + 1)) :
    ((∀ i, toFst z φ (.of (a i)) = 1) → (mk ρ ∈ framedLagrangian inter_subset_left z φ ↔
      ∀ i, ρ.1 (.of ((a i).map Fin.castSucc Fin.castSucc)) = 1)) ∧
    ((∀ i, toSnd z φ (.of (a i)) = 1) → (mk ρ ∈ framedLagrangian inter_subset_right z φ ↔
      ∀ i, ρ.1 (.of ((a i).map Fin.castSucc Fin.castSucc)) = 1)) := by
  obtain ⟨e₀, -⟩ := h.exists_homeomorph_fst
  obtain ⟨e₁, -⟩ := h.exists_homeomorph_snd
  exact ⟨fun ha => (mk_mem_iff _ z φ ρ).trans (FurtherNotions.exists_rep_iff_of_dies (toFst z φ)
      ((Splitting.surjective_map_surface_fst h _).comp φ.surjective)
      (nonempty_freeGroupBasis_of_homeomorph_handlebody e₀ _) hab ha _),
    fun ha => (mk_mem_iff _ z φ ρ).trans (FurtherNotions.exists_rep_iff_of_dies (toSnd z φ)
      ((Splitting.surjective_map_surface_snd h _).comp φ.surjective)
      (nonempty_freeGroupBasis_of_homeomorph_handlebody e₁ _) hab ha _)⟩

end Splitting

/-- **The splitting of the three-sphere into two solid tori**: for generators `a`, dying in the
first solid torus, and `b`, dying in the second, the Lagrangians are given by the value `1` at `a`
and at `b`.  Neither contains the other. -/
theorem exists_clifford :
    ∃ (V₀ V₁ : Set {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) (_ : IsHeegaardSplitting 1 V₀ V₁)
      (z : ↥(V₀ ∩ V₁)) (φ : SurfaceGroup 1 ≃* FundamentalGroup ↥(V₀ ∩ V₁) z),
      (∀ ρ : Rep 2, (mk ρ ∈ framedLagrangian inter_subset_left z φ ↔ ρ.1 (.of (.inl 0)) = 1) ∧
        (mk ρ ∈ framedLagrangian inter_subset_right z φ ↔ ρ.1 (.of (.inr 0)) = 1)) ∧
      ¬ framedLagrangian inter_subset_left z φ ⊆ framedLagrangian inter_subset_right z φ ∧
      ¬ framedLagrangian inter_subset_right z φ ⊆ framedLagrangian inter_subset_left z φ := by
  obtain ⟨μ, ha, hb, -⟩ := exists_meridians_clifford
  have h := isHeegaardSplitting_clifford
  have h0 : ∀ ρ : Rep 2,
      (mk ρ ∈ framedLagrangian inter_subset_left μ.base μ.surfaceGroup ↔ ρ.1 (.of (.inl 0)) = 1) ∧
      (mk ρ ∈ framedLagrangian inter_subset_right μ.base μ.surfaceGroup ↔
        ρ.1 (.of (.inr 0)) = 1) := fun ρ =>
    ⟨((mk_mem_iff_of_dies h μ.base μ.surfaceGroup (a := .inl) (b := .inr)
        (fun s => by cases s <;> simp) ρ).1 ha).trans Fin.forall_fin_one,
      ((mk_mem_iff_of_dies h μ.base μ.surfaceGroup (a := .inr) (b := .inl)
        (fun s => by cases s <;> simp) ρ).2 hb).trans Fin.forall_fin_one⟩
  have h1 : (-1 : SL(2, ℂ)) ≠ 1 := fun h => by
    have := congrFun (congrFun (congrArg Subtype.val h) 0) 0
    norm_num at this
  refine ⟨_, _, h, μ.base, μ.surfaceGroup, h0, fun hs => ?_, fun hs => ?_⟩
  · obtain ⟨ρ, hρ, -⟩ := FurtherNotions.exists_twistedRep (.refl _) (g := 1)
      (x := Sum.elim 1 fun _ => -1) (by simp [Surface.surfaceRelator])
    exact h1 ((hρ (.inr 0)).symm.trans ((h0 ρ).2.1 (hs ((h0 ρ).1.2 (hρ (.inl 0))))))
  · obtain ⟨ρ, hρ, -⟩ := FurtherNotions.exists_twistedRep (.refl _) (g := 1)
      (x := Sum.elim (fun _ => -1) 1) (by simp [Surface.surfaceRelator])
    exact h1 ((hρ (.inl 0)).symm.trans ((h0 ρ).1.1 (hs ((h0 ρ).2.2 (hρ (.inr 0))))))

end FurtherTheory.LagrangianFloer.HandlebodySanity

end
