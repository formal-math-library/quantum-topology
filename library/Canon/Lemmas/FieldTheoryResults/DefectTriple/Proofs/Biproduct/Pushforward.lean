/-
Pushing families along natural transformations of pointed finite sets.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentOverNerve
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.CoCartesianHomotopyUnique
import Canon.Lemmas.InfinityCat.CoCartesianSectionsCone
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.NervePrism
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Pushforward along a natural transformation of pointed finite sets

Let `q : V ⟶ N(Fin_*)` be a coCartesian fibration, `b : K ⟶ N(Fin_*)` and `ν : F ⟶ G` a natural
transformation of endofunctors of pointed finite sets.  A map `a` over `G b` is a pushforward of a
map `d` over `F b` when a homotopy from `d` to `a` over `ν b` has coCartesian components.  Such
pushforwards exist, are unique up to natural equivalence over the base and compose.

See more: Lurie, *Higher algebra*, 2.4.3 and 3.2.4.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.IsPushforward`
* `FieldTheoryResults.DefectTriple.exists_isPushforward`, `FieldTheoryResults.DefectTriple.IsPushforward.unique`
* `FieldTheoryResults.DefectTriple.IsPushforward.trans`, `FieldTheoryResults.DefectTriple.IsPushforward.image`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {K L V : SSet.{u}} {q : V ⟶ NFin.{u}} {b : K ⟶ NFin.{u}}
  {F G H : FinPtd.{u} ⥤ FinPtd.{u}}

/-- A functor of pointed finite sets on the nerve. -/
abbrev indexMap (F : FinPtd.{u} ⥤ FinPtd.{u}) : NFin.{u} ⟶ NFin.{u} :=
  nerveMap F

/-- A natural transformation of pointed finite sets on the nerve. -/
def indexHomotopy (ν : F ⟶ G) : NFin.{u} ⊗ Δ[1] ⟶ NFin.{u} :=
  nerveHomotopy ν

/-- Two composable natural transformations of pointed finite sets on the nerve. -/
def indexPrism (ν : F ⟶ G) (μ : G ⟶ H) : NFin.{u} ⊗ Δ[2] ⟶ NFin.{u} :=
  nervePrism ν μ

/-- The homotopy starts at the source functor. -/
@[reassoc]
theorem ι₀_indexHomotopy (ν : F ⟶ G) : ι₀ ≫ indexHomotopy ν = indexMap F :=
  ι₀_nerveHomotopy ν

/-- The homotopy ends at the target functor. -/
@[reassoc]
theorem ι₁_indexHomotopy (ν : F ⟶ G) : ι₁ ≫ indexHomotopy ν = indexMap G :=
  ι₁_nerveHomotopy ν

/-- The homotopy of an identity is constant. -/
theorem indexHomotopy_id (F : FinPtd.{u} ⥤ FinPtd.{u}) :
    indexHomotopy (𝟙 F) = fst _ _ ≫ indexMap F :=
  nerveHomotopy_id F

/-- The first side of the prism. -/
theorem δ_two_indexPrism (ν : F ⟶ G) (μ : G ⟶ H) :
    NFin.{u} ◁ stdSimplex.δ 2 ≫ indexPrism ν μ = indexHomotopy ν :=
  δ_two_nervePrism ν μ

/-- The composed side of the prism. -/
theorem δ_one_indexPrism (ν : F ⟶ G) (μ : G ⟶ H) :
    NFin.{u} ◁ stdSimplex.δ 1 ≫ indexPrism ν μ = indexHomotopy (ν ≫ μ) :=
  δ_one_nervePrism ν μ

/-- The last side of the prism. -/
theorem δ_zero_indexPrism (ν : F ⟶ G) (μ : G ⟶ H) :
    NFin.{u} ◁ stdSimplex.δ 0 ≫ indexPrism ν μ = indexHomotopy μ :=
  δ_zero_nervePrism ν μ

/-- The map `a` is a pushforward of the map `d` along `ν`: a homotopy from `d` to `a` over the
values of `ν` at `b` has coCartesian components. -/
def IsPushforward (q : V ⟶ NFin.{u}) (b : K ⟶ NFin.{u}) {F G : FinPtd.{u} ⥤ FinPtd.{u}}
    (ν : F ⟶ G) (d a : K ⟶ V) : Prop :=
  ∃ h : K ⊗ Δ[1] ⟶ V, ι₀ ≫ h = d ∧ ι₁ ≫ h = a ∧ h ≫ q = b ▷ Δ[1] ≫ indexHomotopy ν ∧
    ∀ k : K _⦋0⦌, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h))

/-- The nerve of pointed finite sets is a quasicategory. -/
local instance indexQuasicategory : Quasicategory NFin.{u} :=
  inferInstanceAs (Quasicategory (nerve FinPtd.{u}))

namespace IsPushforward

variable {ν : F ⟶ G} {d a a' : K ⟶ V}

/-- The source lies over the values of the source functor. -/
theorem comp_source (h : IsPushforward q b ν d a) : d ≫ q = b ≫ indexMap F := by
  obtain ⟨h, rfl, -, hq, -⟩ := h
  rw [Category.assoc, hq, ι₀_comp_assoc, ι₀_indexHomotopy]

/-- The pushforward lies over the values of the target functor. -/
theorem comp_target (h : IsPushforward q b ν d a) : a ≫ q = b ≫ indexMap G := by
  obtain ⟨h, -, rfl, hq, -⟩ := h
  rw [Category.assoc, hq, ι₁_comp_assoc, ι₁_indexHomotopy]

/-- Two pushforwards of one map are naturally equivalent over the base. -/
theorem unique (hq : IsCoCartesianFibration q) (h : IsPushforward q b ν d a)
    (h' : IsPushforward q b ν d a') : AreNaturallyEquivalentOver q a a' := by
  obtain ⟨h, h₀, rfl, hq₁, hc⟩ := h
  obtain ⟨h', h₀', rfl, hq₁', hc'⟩ := h'
  have := hq.1
  obtain ⟨c, c₀, c₁, cq, hci⟩ :=
    hq.exists_invertible_between_ends h h' (hq₁'.trans hq₁.symm) (h₀'.trans h₀.symm) hc hc'
  exact areNaturallyEquivalentOver_of_transformation c c₀ c₁
    (cq.trans (by rw [← Category.assoc ι₁, ← Category.assoc])) hci

/-- Pushforwards compose. -/
theorem trans (hq : IsCoCartesianFibration q) {μ : G ⟶ H} {c : K ⟶ V}
    (h : IsPushforward q b ν d a) (h' : IsPushforward q b μ a c) :
    IsPushforward q b (ν ≫ μ) d c := by
  obtain ⟨h, h₀, h₁, hq₁, hc⟩ := h
  obtain ⟨h', h₀', h₁', hq₁', hc'⟩ := h'
  obtain ⟨g, gq, g₀, g₁, gc⟩ := exists_composite_over hq.1 h h' (h₁.trans h₀'.symm)
    (b ▷ Δ[2] ≫ indexPrism ν μ)
    (by rw [whisker_exchange_assoc, δ_two_indexPrism, hq₁])
    (by rw [whisker_exchange_assoc, δ_zero_indexPrism, hq₁']) hc hc'
  exact ⟨g, g₀.trans h₀, g₁.trans h₁',
    by rw [gq, whisker_exchange_assoc, δ_one_indexPrism], gc⟩

/-- Pushforwards restrict along maps of the parameters. -/
theorem precomp (h : IsPushforward q b ν d a) (g : L ⟶ K) :
    IsPushforward q (g ≫ b) ν (g ≫ d) (g ≫ a) := by
  obtain ⟨h, h₀, h₁, hq₁, hc⟩ := h
  refine ⟨g ▷ Δ[1] ≫ h, by rw [ι₀_comp_assoc, h₀], by rw [ι₁_comp_assoc, h₁],
    by rw [Category.assoc, hq₁, comp_whiskerRight_assoc], fun k => ?_⟩
  rw [lift_whiskerRight_assoc, const_comp]
  exact hc _

/-- A pushforward keeps the coCartesian edges that its source keeps. -/
theorem isCoCartesianEdge_app (hq : IsCoCartesianFibration q) (h : IsPushforward q b ν d a)
    {e : K _⦋1⦌} (he : IsCoCartesianEdge q (d.app _ e)) : IsCoCartesianEdge q (a.app _ e) := by
  obtain ⟨h, rfl, rfl, -, hc⟩ := h
  exact isCoCartesianEdge_app_end hq.1 h e he hc

end IsPushforward

/-- Every map over the values of the source functor has a pushforward. -/
theorem exists_isPushforward (hq : IsCoCartesianFibration q) (ν : F ⟶ G) {d : K ⟶ V}
    (hd : d ≫ q = b ≫ indexMap F) : ∃ a, IsPushforward q b ν d a := by
  obtain ⟨h, hhq, h₀, hc⟩ := hq.exists_coCartesian_homotopy d (b ▷ Δ[1] ≫ indexHomotopy ν)
    (by rw [ι₀_comp_assoc, ι₀_indexHomotopy, hd])
  exact ⟨_, h, h₀, rfl, hhq, hc⟩

/-- Maps naturally equivalent over the base are pushforwards of each other along the identity. -/
theorem isPushforward_id_of_areNaturallyEquivalentOver {d d' : K ⟶ V}
    (hd : d ≫ q = b ≫ indexMap F) (h : AreNaturallyEquivalentOver q d d') :
    IsPushforward q b (𝟙 F) d d' := by
  have := h.innerFibration
  have : Quasicategory V := quasicategory_of_innerFibration q
  obtain ⟨c, c₀, c₁, cq, hci⟩ := h.exists_invertibleTransformation
  exact ⟨c, c₀, c₁, by rw [cq, hd, indexHomotopy_id, whiskerRight_fst_assoc],
    fun k => isCoCartesianEdge_of_isInvertibleEdge ‹_› (Edge.mk' _)
      ((isInvertibleEdge_iff_edge _).1 (hci k))⟩

namespace IsPushforward

variable {ν : F ⟶ G} {d a : K ⟶ V}

/-- A map naturally equivalent to a pushforward is one. -/
theorem congr_target (hq : IsCoCartesianFibration q) (h : IsPushforward q b ν d a) {a' : K ⟶ V}
    (ha : AreNaturallyEquivalentOver q a a') : IsPushforward q b ν d a' := by
  have := h.trans hq (isPushforward_id_of_areNaturallyEquivalentOver h.comp_target ha)
  rwa [Category.comp_id] at this

/-- A pushforward is one of every map naturally equivalent to its source. -/
theorem congr_source (hq : IsCoCartesianFibration q) (h : IsPushforward q b ν d a) {d' : K ⟶ V}
    (hd : AreNaturallyEquivalentOver q d' d) : IsPushforward q b ν d' a := by
  have hd' : d' ≫ q = b ≫ indexMap F := by
    obtain ⟨-, c, c₀, c₁, cq, -⟩ := hd
    rw [← h.comp_source, ← c₁, Category.assoc, cq, ι₁_fst_assoc]
  have := (isPushforward_id_of_areNaturallyEquivalentOver hd' hd).trans hq h
  rwa [Category.id_comp] at this

/-- A pushforward along the identity is naturally equivalent to its source. -/
theorem areNaturallyEquivalentOver_of_id (hq : IsCoCartesianFibration q)
    (h : IsPushforward q b (𝟙 F) d a) : AreNaturallyEquivalentOver q d a := by
  have := hq.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  exact (isPushforward_id_of_areNaturallyEquivalentOver h.comp_source
    (AreNaturallyEquivalentOver.refl_of_quasicategory q d)).unique hq h

/-- A family of maps over pointed finite sets that keeps coCartesian edges at every parameter
carries pushforwards to pushforwards. -/
theorem image {X : SSet.{u}} {r : X ⟶ NFin.{u}} {d a : K ⟶ X} (h : IsPushforward r b ν d a)
    (Ψ : X ⊗ L ⟶ V) (hΨ : Ψ ≫ q = fst X L ≫ r)
    (hΨc : ∀ e, IsCoCartesianEdge r e → ∀ l : L _⦋0⦌,
      IsCoCartesianEdge q (Ψ.app _ (e, L.σ 0 l))) :
    IsPushforward q (fst K L ≫ b) ν (d ▷ L ≫ Ψ) (a ▷ L ≫ Ψ) := by
  obtain ⟨h, h₀, h₁, hq₁, hc⟩ := h
  let T : (K ⊗ L) ⊗ Δ[1] ⟶ (K ⊗ Δ[1]) ⊗ L :=
    lift (lift (fst _ _ ≫ fst K L) (snd _ _)) (fst _ _ ≫ snd K L)
  refine ⟨T ≫ h ▷ L ≫ Ψ, ?_, ?_, ?_, fun z => ?_⟩
  · rw [← h₀]
    rfl
  · rw [← h₁]
    rfl
  · rw [Category.assoc, Category.assoc, hΨ, whiskerRight_fst_assoc, hq₁]
    rfl
  · have e : lift (SSet.const z) (𝟙 Δ[1]) ≫ T ≫ h ▷ L =
        lift (lift (SSet.const z.1) (𝟙 Δ[1]) ≫ h) (SSet.const z.2) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rfl
      · rfl
    rw [reassoc_of% e, SSet.yonedaEquiv_comp]
    have hw : (SSet.yonedaEquiv (lift (SSet.const z.1) (𝟙 Δ[1]) ≫ h), L.σ 0 z.2) =
        SSet.yonedaEquiv (lift (lift (SSet.const z.1) (𝟙 Δ[1]) ≫ h) (SSet.const z.2)) :=
      Prod.ext rfl
        (const_app_one (A := (Δ[1] : SSet.{u})) z.2 (SSet.yonedaEquiv (𝟙 Δ[1]))).symm
    exact hw ▸ hΨc _ (hc z.1) z.2

end IsPushforward

end FieldTheoryResults.DefectTriple
