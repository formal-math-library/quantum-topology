import Canon.AlgebraicGeometry.FarguesFontaine.Basic
import Canon.AlgebraicGeometry.Adic.StructurePresheaf

universe u

open CategoryTheory Opposite TopologicalSpace Topology

namespace FarguesFontaine

variable (p : ℕ) [Fact p.Prime] {O : Type u} [CommRing O] (ϖ : O)

/-- `W(O)`, with the adic topology of the ideal of definition `idealOfDefinition p ϖ`, is a Huber
ring.
See more: caraiani-scholze-generic-part, §3.2, unnumbered, pdf p. 26.
Catalogue: nt-con-the-space-y-0. -/
theorem isHuberRing_idealOfDefinition :
    @IsHuberRing (WittVector p O) _ (idealOfDefinition p ϖ).adicTopology := by
  let _ : WithIdeal (WittVector p O) := ⟨idealOfDefinition p ϖ⟩
  refine { toIsTopologicalRing := inferInstance, exists_isRingOfDefinition := ?_ }
  refine ⟨⊤, isOpen_univ, (idealOfDefinition p ϖ).map (Subring.topEquiv).symm.toRingHom,
    Ideal.FG.map (Submodule.fg_span (Set.toFinite _)) _, ?_⟩
  have key : ∀ n : ℕ, (((idealOfDefinition p ϖ).map (Subring.topEquiv).symm.toRingHom ^ n :
      Ideal (⊤ : Subring (WittVector p O))) : Set (⊤ : Subring (WittVector p O))) =
      Subtype.val ⁻¹' ((idealOfDefinition p ϖ ^ n : Ideal (WittVector p O)) : Set _) := by
    intro n
    rw [← Ideal.map_pow]
    ext x
    change x ∈ Ideal.map ((Subring.topEquiv).symm : WittVector p O ≃+* _) _ ↔ _
    rw [Ideal.map_symm]
    rfl
  rw [isAdic_iff]
  refine ⟨fun n => ?_, fun s hs => ?_⟩
  · rw [key]
    exact continuous_subtype_val.isOpen_preimage _
      ((WithIdeal.i (R := WittVector p O)).openAddSubgroup n).isOpen'
  · rw [nhds_subtype, Filter.mem_comap] at hs
    obtain ⟨t, ht, hts⟩ := hs
    obtain ⟨n, -, hn⟩ := (idealOfDefinition p ϖ).hasBasis_nhds_zero_adic.mem_iff.mp ht
    exact ⟨n, (key n).symm ▸ fun x hx => hts (hn hx)⟩

/-- `W(O)` is a ring of integral elements of itself for the `(p, [ϖ])`-adic topology: open,
integrally closed, power-bounded.
See more: caraiani-scholze-generic-part, §3.2, unnumbered, pdf p. 26.
Catalogue: nt-con-the-space-y-0. -/
theorem isRingOfIntegralElements_top_idealOfDefinition :
    @Subring.IsRingOfIntegralElements (WittVector p O) _
      (idealOfDefinition p ϖ).adicTopology ⊤ := by
  let _ := (idealOfDefinition p ϖ).adicTopology
  refine ⟨isOpen_univ, ?_, fun x _ U hU => ?_⟩
  · exact isIntegrallyClosedIn_iff.2 ⟨Subtype.val_injective, fun {x} _ => ⟨⟨x, trivial⟩, rfl⟩⟩
  · obtain ⟨n, -, hn⟩ := (idealOfDefinition p ϖ).hasBasis_nhds_zero_adic.mem_iff.mp hU
    exact ⟨_, (idealOfDefinition p ϖ).hasBasis_nhds_zero_adic.mem_of_mem trivial (i := n),
      fun v hv s _ => hn (Ideal.mul_mem_right _ _ hv)⟩

/-- The Huber pair `(W(O), W(O))`, `W(O)` with the `(p, [ϖ])`-adic topology.
See more: caraiani-scholze-generic-part, §3.2, unnumbered, pdf p. 26.
Catalogue: nt-con-the-space-y-0. -/
noncomputable def huberPair :
    @HuberPair (WittVector p O) _ (idealOfDefinition p ϖ).adicTopology :=
  let _ := (idealOfDefinition p ϖ).adicTopology
  { isHuberRing := isHuberRing_idealOfDefinition p ϖ
    plus := ⊤
    isRingOfIntegralElements := isRingOfIntegralElements_top_idealOfDefinition p ϖ }

/-- The inclusion `Y_(0,∞) → Spa(W(O), W(O))`.
See more: caraiani-scholze-generic-part, §3.2, unnumbered, pdf p. 26.
Catalogue: nt-con-the-space-y-0. -/
def Y.toSpa (x : Y p ϖ) :
    @Spa (WittVector p O) _ (idealOfDefinition p ϖ).adicTopology (huberPair p ϖ) :=
  ⟨x.1, x.2.1, fun a _ => x.2.2.1 a⟩

/-- The image of `Y_(0,∞)` in `Spa(W(O), W(O))` is the open `{|p[ϖ]| ≠ 0}`, written with the
library's `Spa.rationalOpen` at `T = ∅`: `(∅, p[ϖ])` is no rational presentation in Huber's
sense unless `(0)` is open.
See more: caraiani-scholze-generic-part, §3.2, unnumbered, pdf p. 26.
Catalogue: nt-con-the-space-y-0. -/
theorem Y.range_toSpa :
    Set.range (Y.toSpa p ϖ) =
      @Spa.rationalOpen (WittVector p O) _ (idealOfDefinition p ϖ).adicTopology (huberPair p ϖ)
        ∅ ((p : WittVector p O) * WittVector.teichmuller p ϖ) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨fun t ht => absurd ht (Finset.notMem_empty t), y.2.2.2⟩
  · rintro ⟨-, hx⟩
    exact ⟨⟨x.1, x.2.1, fun a => x.2.2 a trivial, hx⟩, rfl⟩

/-- `Y_(0,∞) → Spa(W(O), W(O))` is an open embedding.
See more: caraiani-scholze-generic-part, §3.2, unnumbered, pdf p. 26.
Catalogue: nt-con-the-space-y-0. -/
theorem Y.isOpenEmbedding_toSpa :
    let _ := (idealOfDefinition p ϖ).adicTopology
    IsOpenEmbedding (Y.toSpa p ϖ) := by
  intro _
  refine ⟨⟨⟨?_⟩, fun x y h => Subtype.ext (congrArg Subtype.val h :)⟩, ?_⟩
  · change TopologicalSpace.generateFrom _ = TopologicalSpace.induced _ (.generateFrom _)
    rw [induced_generateFrom_eq, ← Set.range_comp]
    rfl
  · rw [Y.range_toSpa]
    refine TopologicalSpace.GenerateOpen.basic _ ⟨((p : WittVector p O) *
      WittVector.teichmuller p ϖ, (p : WittVector p O) * WittVector.teichmuller p ϖ), ?_⟩
    ext x
    simp only [Spa.rationalOpen, Set.mem_ofPred_eq, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, true_and, and_iff_right_iff_imp]
    exact fun _ => x.1.vle_refl _

/-- The structure presheaf `O_Y` of `Y_(0,∞)`: the restriction of the structure presheaf of
`Spa(W(O), W(O))` along the open embedding `Y_(0,∞) → Spa(W(O), W(O))`;
`O_Y(U) = O_{Spa}(U)` for `U ⊆ Y_(0,∞)` open, the compatible families over the rational subsets
`U(T/s)` (`TA` open) inside the image of `U`. A presheaf only: its sheaf property and the
valuations on its stalks are not given here.
See more: caraiani-scholze-generic-part, §3.2, unnumbered, pdf p. 26.
Catalogue: nt-con-the-space-y-0. -/
noncomputable def Y.structurePresheaf :
    TopCat.Presheaf TopCommRingCat.{u} (TopCat.of (Y p ϖ)) :=
  let _ := (idealOfDefinition p ϖ).adicTopology
  (IsOpenMap.functor (X := TopCat.of (Y p ϖ)) (f := TopCat.ofHom ⟨Y.toSpa p ϖ,
      (Y.isOpenEmbedding_toSpa p ϖ).continuous⟩)
    (Y.isOpenEmbedding_toSpa p ϖ).isOpenMap).op ⋙ Spa.structurePresheaf (huberPair p ϖ)

end FarguesFontaine
