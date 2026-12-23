/-
Frames of sections near all points of a family of bundles.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.BasicExtension
import Canon.Lemmas.FurtherProofs.BundleQuotient.LargeTwists

/-!
# Frames near all points of a family

For a family of bundles over a compact scheme the large twists of an associated bundle have frames
of sections near all points, with equally many members.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits TensorProduct
open AlgebraicGeometry ClassicalLanglands BundleQuotient
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover)

namespace Supplements

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)

/-- **Large twists have frames of one size near all points.** -/
theorem exists_setting_forall_isFrame {V : BlockRepresentation k H} (hV : (Matrix.of V.c).det = 1)
    (z : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) [CompactSpace z.base.left] :
    ∃ D : Setting C.toTwoChartCurve H, D.toBlockRepresentation = V ∧ ∀ q : z.base.left,
      ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (T : TwoChartTorsor H C.toTwoChartCurve R)
        (M : Model T) (u : M.obj ⟶ z) (w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c),
        IsOpenImmersion u.base.left ∧ q ∈ Set.range u.base.left ∧
          Function.Surjective (T.cech D.c (D.m - 1)) ∧ T.IsFrame D.c D.m w := by
  have h (q : z.base.left) : ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R)
      (T : TwoChartTorsor H C.toTwoChartCurve R) (M : Model T) (u : M.obj ⟶ z) (m₀ : ℤ),
      IsOpenImmersion u.base.left ∧ q ∈ Set.range u.base.left ∧
        ∀ m, m₀ ≤ m → Function.Surjective (T.cech V.c m) := by
    obtain ⟨R, j, hj, p, hp⟩ := Scheme.exists_Spec_apply_eq q
    obtain ⟨_, i, rfl⟩ := exists_algebra_hom (A := R) j
    obtain ⟨T, M, u, rfl⟩ := exists_model_hom C z i
    obtain ⟨m₀, hm₀⟩ := T.exists_surjective_cech V.isComatrix
    exact ⟨R, _, _, T, M, u, m₀, hj, ⟨p, hp⟩, hm₀⟩
  choose R _ _ T M u m₀ hu hq hm₀ using h
  obtain ⟨s, hs⟩ := isCompact_univ.elim_nhds_subcover (fun q => Set.range (u q).base.left)
    fun q _ => (u q).base.left.isOpenEmbedding.isOpen_range.mem_nhds (hq q)
  have := C.infinite_point
  obtain ⟨D, rfl, -, hD, -⟩ := exists_setting C.toTwoChartCurve V Set.infinite_univ
    (s.sup fun q => (m₀ q).toNat) fun _ _ => 0
  refine ⟨D, rfl, fun q => ?_⟩
  obtain ⟨q', hq', p, hp⟩ : ∃ q' ∈ s, q ∈ Set.range (u q').base.left := by
    simpa using hs.2 (Set.mem_univ q)
  have hm : m₀ q' ≤ D.m - 1 := by
    have := Finset.le_sup (f := fun q => (m₀ q).toNat) hq'
    omega
  have hT := hm₀ q' (D.m - 1) hm
  have hT' := hm₀ q' D.m (by omega)
  obtain ⟨I, hI, hloc⟩ := (T q').exists_localFrame D.isComatrix hT'
  obtain ⟨g, hg, hgp⟩ : ∃ g ∈ I, g ∉ p.asIdeal := by
    by_contra! h
    exact p.isPrime.ne_top (top_le_iff.1 (hI ▸ Ideal.span_le.2 h))
  obtain ⟨a, hloc⟩ := hloc g hg
  let f := IsScalarTower.toAlgHom k (R q') (Localization.Away g)
  obtain ⟨T', ⟨h⟩⟩ := (T q').exists_hom f
  obtain ⟨M'⟩ := nonempty_model T'
  obtain ⟨w, hw⟩ := hloc _ f T' h (IsLocalization.Away.algebraMap_isUnit g)
  have hT'' := h.surjective_cech D.isComatrix hT'
  -- the point in the chart
  obtain ⟨p', hp'⟩ : ∃ p' : PrimeSpectrum (Localization.Away g),
      PrimeSpectrum.comap (algebraMap (R q') (Localization.Away g)) p' = p :=
    (PrimeSpectrum.localization_away_comap_range (Localization.Away g) g).ge hgp
  -- the number of sections
  obtain rfl : a = D.a := by
    let K := AlgebraicClosure p'.asIdeal.ResidueField
    let e : Localization.Away g →ₐ[k] K := IsScalarTower.toAlgHom k (Localization.Away g) K
    obtain ⟨T₁, ⟨h₁⟩⟩ := T'.exists_hom e
    exact D.card_eq_of_isFrame hV (h₁.surjective_cech D.isComatrix hT'')
      (h₁.isFrame D.isComatrix hT'' hw)
  refine ⟨_, _, _, T', M', (M q').map M' h ≫ u q', w, ?_, ?_, h.surjective_cech D.isComatrix hT, hw⟩
  · have : IsOpenImmersion (algHomEquivSpec f).left :=
      inferInstanceAs (IsOpenImmersion (Spec.map (CommRingCat.ofHom
        (algebraMap (R q') (Localization.Away g)))))
    have := hu q'
    exact inferInstanceAs (IsOpenImmersion ((algHomEquivSpec f).left ≫ (u q').base.left))
  · exact ⟨p', (congrArg (u q').base.left hp').trans hp⟩

end Supplements
