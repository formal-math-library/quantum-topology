import Canon.CobordismLow.Structured.Proofs.Assembly.TwoMembers
import Canon.Lemmas.CobordismGeneral.Values.FiniteCover
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange

/-!
# Maps seen as equivalences, glued over two parts

A map between glued diagrams restricts to a weak equivalence of maps into an injectively fibrant
diagram when it does so on the two parts and on their common part.  So, given excision on both
sides, it does so over all nonzero vectors when it does over the open convex sets.

## Main results

* `CobordismGeneral.Values.isWeakEquivalence_precomp_of_isPushout`: maps of pushouts.
* `CobordismGeneral.Values.isWeakEquivalence_precomp_restrictMap_ne_zero`: from open convex sets
  of vectors to all nonzero vectors.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HomotopicalAlgebra CobordismLow
open scoped SSet.modelCategoryQuillen
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

variable {N : ℕ} {Z : Local.Diagram N}

/-- **Maps of pushouts.** A map of pushouts along monomorphisms is seen as an equivalence by an
injectively fibrant diagram when its three parts are. -/
theorem isWeakEquivalence_precomp_of_isPushout (hZ : Canon.IsInjectivelyFibrant Z)
    {P Q R S P' Q' R' S' : Local.Diagram N} {a : P ⟶ Q} {b : P ⟶ R} {c : Q ⟶ S} {d : R ⟶ S}
    {a' : P' ⟶ Q'} {b' : P' ⟶ R'} {c' : Q' ⟶ S'} {d' : R' ⟶ S'} [Mono a] [Mono a']
    (sq : IsPushout a b c d) (sq' : IsPushout a' b' c' d') {fP : P ⟶ P'} {fQ : Q ⟶ Q'}
    {fR : R ⟶ R'} {fS : S ⟶ S'} (ha : fP ≫ a' = a ≫ fQ) (hb : fP ≫ b' = b ≫ fR)
    (hc : fQ ≫ c' = c ≫ fS) (hd : fR ≫ d' = d ≫ fS)
    (hP : Canon.IsWeakEquivalence (mapSpace.precomp fP Z))
    (hQ : Canon.IsWeakEquivalence (mapSpace.precomp fQ Z))
    (hR : Canon.IsWeakEquivalence (mapSpace.precomp fR Z)) :
    Canon.IsWeakEquivalence (mapSpace.precomp fS Z) := by
  have hK : ∀ X : Local.Diagram N, SSet.KanComplex (mapSpace X Z) :=
    fun X ↦ Canon.mapSpace.kanComplex hZ
  have := Canon.mapSpace.fibration_precomp a hZ
  have := Canon.mapSpace.fibration_precomp a' hZ
  have pb := Canon.mapSpace.isPullback_precomp sq Z
  have pb' := Canon.mapSpace.isPullback_precomp sq' Z
  have w₁ : mapSpace.precomp a' Z ≫ mapSpace.precomp fP Z =
      mapSpace.precomp fQ Z ≫ mapSpace.precomp a Z := by
    rw [← Canon.mapSpace.precomp_comp, ha, Canon.mapSpace.precomp_comp]
  have w₂ : mapSpace.precomp b' Z ≫ mapSpace.precomp fP Z =
      mapSpace.precomp fR Z ≫ mapSpace.precomp b Z := by
    rw [← Canon.mapSpace.precomp_comp, hb, Canon.mapSpace.precomp_comp]
  refine (Canon.IsWeakEquivalence.comp_iff_left
    (Canon.IsWeakEquivalence.of_isIso pb.isoPullback.hom)).1 ?_
  have e : mapSpace.precomp fS Z ≫ pb.isoPullback.hom =
      pb'.isoPullback.hom ≫ pullback.map _ _ _ _ _ _ _ w₁ w₂ := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, IsPullback.isoPullback_hom_fst, pullback.lift_fst,
        IsPullback.isoPullback_hom_fst_assoc, ← Canon.mapSpace.precomp_comp,
        ← Canon.mapSpace.precomp_comp, hc]
    · rw [Category.assoc, Category.assoc, IsPullback.isoPullback_hom_snd, pullback.lift_snd,
        IsPullback.isoPullback_hom_snd_assoc, ← Canon.mapSpace.precomp_comp,
        ← Canon.mapSpace.precomp_comp, hd]
  rw [e]
  exact (Canon.IsWeakEquivalence.of_isIso _).comp
    (Canon.IsWeakEquivalence.pullback_map w₁ w₂ hQ hR hP)

variable {F G : Local.Diagram N}

/-- **A map of unions.** When an injectively fibrant diagram sees a map between two pairs of
subdiagrams and between their intersections as equivalences, and the unions as local in larger
subdiagrams, it so sees the map between these. -/
theorem isWeakEquivalence_precomp_restrictMap_union (hZ : Canon.IsInjectivelyFibrant Z)
    (φ : F ⟶ G) {s₁ s₂ s₁₂ s : Local.Sub F} {t₁ t₂ t₁₂ t : Local.Sub G}
    (hs : s₁₂ = Local.Sub.inter s₁ s₂) (ht : t₁₂ = Local.Sub.inter t₁ t₂)
    (hs' : Local.Sub.union s₁ s₂ ≤ s) (ht' : Local.Sub.union t₁ t₂ ≤ t)
    (hexs : Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.homOfLE hs') Z))
    (hext : Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.homOfLE ht') Z))
    (h₁ : Local.Sub.MapsInto φ s₁ t₁) (h₂ : Local.Sub.MapsInto φ s₂ t₂)
    (h₁₂ : Local.Sub.MapsInto φ s₁₂ t₁₂) (h : Local.Sub.MapsInto φ s t)
    (w₁ : Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.restrictMap φ s₁ t₁ h₁) Z))
    (w₂ : Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.restrictMap φ s₂ t₂ h₂) Z))
    (w₁₂ : Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.restrictMap φ s₁₂ t₁₂ h₁₂) Z)) :
    Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.restrictMap φ s t h) Z) := by
  subst hs ht
  have hu : Local.Sub.MapsInto φ (Local.Sub.union s₁ s₂) (Local.Sub.union t₁ t₂) :=
    fun z hz ↦ hz.imp (h₁ z) (h₂ z)
  have hw : Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.restrictMap φ _ _ hu) Z) :=
    isWeakEquivalence_precomp_of_isPushout hZ (Local.Sub.isPushout_union s₁ s₂)
      (Local.Sub.isPushout_union t₁ t₂) rfl rfl rfl rfl w₁₂ w₁ w₂
  refine (Canon.IsWeakEquivalence.comp_iff_left hexs).1 ?_
  rw [← Canon.mapSpace.precomp_comp, Local.Sub.homOfLE_restrictMap φ hu h hs' ht',
    Canon.mapSpace.precomp_comp]
  exact hext.comp hw

/-- **From convex sets to all nonzero vectors.** Let two families of subdiagrams indexed by sets of
vectors turn intersections into intersections, and let a map send the one family into the other.
When the maps to an injectively fibrant diagram glue over open sets on both sides and the diagram
sees the map as an equivalence over the empty set and over the open convex sets on which one
coordinate keeps a nonzero sign, it so sees the map over all nonzero vectors. -/
theorem isWeakEquivalence_precomp_restrictMap_ne_zero {ι : Type} [Fintype ι]
    (hZ : Canon.IsInjectivelyFibrant Z) (φ : F ⟶ G) (s : Set (ι → ℝ) → Local.Sub F)
    (t : Set (ι → ℝ) → Local.Sub G) (hsm : Monotone s) (htm : Monotone t)
    (hsi : ∀ U V, s (U ∩ V) = Local.Sub.inter (s U) (s V))
    (hti : ∀ U V, t (U ∩ V) = Local.Sub.inter (t U) (t V))
    (hst : ∀ U, Local.Sub.MapsInto φ (s U) (t U))
    (hexs : ∀ U V, IsOpen U → IsOpen V → Canon.IsWeakEquivalence
      (mapSpace.precomp (Local.Sub.homOfLE (show Local.Sub.union (s U) (s V) ≤ s (U ∪ V) from
        fun _ _ z hz ↦ hz.elim (hsm Set.subset_union_left z) (hsm Set.subset_union_right z))) Z))
    (hext : ∀ U V, IsOpen U → IsOpen V → Canon.IsWeakEquivalence
      (mapSpace.precomp (Local.Sub.homOfLE (show Local.Sub.union (t U) (t V) ≤ t (U ∪ V) from
        fun _ _ z hz ↦ hz.elim (htm Set.subset_union_left z) (htm Set.subset_union_right z))) Z))
    (hempty : Canon.IsWeakEquivalence
      (mapSpace.precomp (Local.Sub.restrictMap φ (s ∅) (t ∅) (hst ∅)) Z))
    (hconvex : ∀ U, IsOpen U → Convex ℝ U → U.Nonempty →
      (∃ i, (∀ b ∈ U, 0 < b i) ∨ ∀ b ∈ U, b i < 0) →
      Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.restrictMap φ (s U) (t U) (hst U)) Z)) :
    Canon.IsWeakEquivalence (mapSpace.precomp
      (Local.Sub.restrictMap φ (s {b | b ≠ 0}) (t {b | b ≠ 0}) (hst _)) Z) :=
  property_ne_zero (P := fun U ↦ Canon.IsWeakEquivalence
      (mapSpace.precomp (Local.Sub.restrictMap φ (s U) (t U) (hst U)) Z))
    hempty (fun U V hU hV w₁ w₂ w₁₂ ↦
      isWeakEquivalence_precomp_restrictMap_union hZ φ (hsi U V) (hti U V) _ _ (hexs U V hU hV)
        (hext U V hU hV) (hst U) (hst V) (hst _) (hst _) w₁ w₂ w₁₂) hconvex

end CobordismGeneral.Values
