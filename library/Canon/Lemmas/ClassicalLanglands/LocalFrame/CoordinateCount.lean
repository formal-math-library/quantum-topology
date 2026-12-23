import Canon.ClassicalLanglands.DModule.Dimension
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Localization
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-!
# The number of coordinates

On the part of dimension `n` of a scheme the coordinate systems have `n` members, and an affine
open of a smooth scheme with `n` coordinates lies in that part.
-/

universe u

noncomputable section

namespace DerivedGeometry

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- Near a point of the part of dimension `n` there is an affine chart which is standard smooth of
relative dimension `n`. -/
theorem exists_standardSmooth_of_mem_dimensionLocus {n : ℕ} {x : X.left}
    (hx : x ∈ dimensionLocus X n) : ∃ T : X.left.Opens, IsAffineOpen T ∧ x ∈ T ∧
      Algebra.IsStandardSmoothOfRelativeDimension n k Γ(X.left, T) := by
  obtain ⟨(W : X.left.Opens), hW, hxW⟩ := Opens.mem_sSup.1 hx
  have : SmoothOfRelativeDimension n (W.ι ≫ X.hom) := hW
  obtain ⟨U, -, V, hV, hxV, e, h⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n)
      (f := W.ι ≫ X.hom) ⟨x, hxW⟩
  obtain rfl : U = ⊤ := by
    ext y
    simp only [Opens.coe_top, Set.mem_univ, iff_true]
    rw [SetLike.mem_coe, Subsingleton.elim y ((W.ι ≫ X.hom) ⟨x, hxW⟩)]
    exact e hxV
  refine ⟨W.ι ''ᵁ V, hV.image_of_isOpenImmersion W.ι, ⟨⟨x, hxW⟩, hxV, rfl⟩, ?_⟩
  have hc : algebraMap k Γ(X.left, W.ι ''ᵁ V) =
      ((W.ι ≫ X.hom).appLE ⊤ V e).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom := by
    rw [← Scheme.Hom.appLE_comp_appLE W.ι X.hom ⊤ (W.ι ''ᵁ V) V le_top
      (W.ι.preimage_image_eq V).ge, Scheme.Opens.ι_appLE, ← CommRingCat.hom_comp]
    change (_ ≫ _ : CommRingCat.of k ⟶ _).hom = _
    exact congrArg CommRingCat.Hom.hom (congrArg (_ ≫ ·)
      ((Category.comp_id _).symm.trans (congrArg _ (X.left.presheaf.map_id _).symm)))
  have h' := RingHom.isStandardSmoothOfRelativeDimension_respectsIso.2
    ((W.ι ≫ X.hom).appLE ⊤ V e).hom (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv h
  rw [← RingHom.isStandardSmoothOfRelativeDimension_algebraMap, hc]
  exact h'

/-- On the part of dimension `n` coordinate systems have `n` members. -/
theorem coordinateSystem_card_eq {n m : ℕ} {U : X.left.Opens} (hU : IsAffineOpen U)
    (c : CoordinateSystem k Γ(X.left, U) (Fin m)) {x : X.left} (hxU : x ∈ U)
    (hx : x ∈ dimensionLocus X n) : m = n := by
  obtain ⟨T, hT, hxT, hTn⟩ := exists_standardSmooth_of_mem_dimensionLocus hx
  obtain ⟨g, h, e, hxg⟩ := exists_basicOpen_le_affine_inter hU hT x ⟨hxU, hxT⟩
  let O := X.left.basicOpen g
  have : Nonempty O := ⟨⟨x, hxg⟩⟩
  have : Nontrivial Γ(X.left, O) := inferInstance
  have hTle : O ≤ T := e.trans_le (X.left.basicOpen_le h)
  let := restrictionAlgebra X hTle
  have := isScalarTower_restriction X hTle
  have : IsLocalization (Submonoid.powers h) Γ(X.left, O) := hT.isLocalization_of_eq_basicOpen h
    (homOfLE hTle) e
  have : Nontrivial Γ(X.left, T) := (algebraMap Γ(X.left, T) Γ(X.left, O)).domain_nontrivial
  have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n (R := k)
    (S := Γ(X.left, T))
  obtain ⟨s, b⟩ := Module.Free.exists_basis (R := Γ(X.left, T))
    (M := Ω[Γ(X.left, T)⁄k]) |>.some
  have hrank := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
    (R := k) (S := Γ(X.left, T)) n
  rw [← b.mk_eq_rank''] at hrank
  have hcard := Nat.card_congr ((basicOpenCoordinates X hU g c).basis.indexEquiv
    (b.ofIsLocalizedModule Γ(X.left, O) (Submonoid.powers h)
      (KaehlerDifferential.map k k Γ(X.left, T) Γ(X.left, O))))
  rwa [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card, hrank, Cardinal.toNat_natCast]
    at hcard

/-- An open whose functions are standard smooth of relative dimension `n` and which is affine
lies in the part of dimension `n`. -/
theorem le_dimensionLocus_of_isStandardSmooth {n : ℕ} {V : X.left.Opens} (hV : IsAffineOpen V)
    [Algebra.IsStandardSmoothOfRelativeDimension n k Γ(X.left, V)] : V ≤ dimensionLocus X n := by
  refine le_sSup (show SmoothOfRelativeDimension n (V.ι ≫ X.hom) from ⟨fun y => ?_⟩)
  have : IsAffine V := hV
  refine ⟨⊤, isAffineOpen_top _, ⊤, isAffineOpen_top _, trivial, le_top, ?_⟩
  have hle : V.ι ''ᵁ ⊤ = V := V.ι.image_top_eq_opensRange.trans V.opensRange_ι
  have h : RingHom.IsStandardSmoothOfRelativeDimension n
      (algebraMap k Γ(X.left, V.ι ''ᵁ ⊤)) := by
    rw [hle]
    exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap n).2 inferInstance
  have h' := RingHom.isStandardSmoothOfRelativeDimension_respectsIso.2 _
    (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv h
  have key : ((V.ι ≫ X.hom).appLE ⊤ ⊤ le_top).hom =
      (algebraMap k Γ(X.left, V.ι ''ᵁ ⊤)).comp (Scheme.ΓSpecIso (.of k)).hom.hom := by
    rw [← Scheme.Hom.appLE_comp_appLE V.ι X.hom ⊤ (V.ι ''ᵁ ⊤) ⊤ le_top
      (V.ι.preimage_image_eq ⊤).ge, Scheme.Opens.ι_appLE]
    change _ = ((Scheme.ΓSpecIso (.of k)).hom ≫ (Scheme.ΓSpecIso (.of k)).inv ≫
      X.hom.appLE ⊤ (V.ι ''ᵁ ⊤) le_top).hom
    rw [Iso.hom_inv_id_assoc]
    exact congrArg CommRingCat.Hom.hom
      ((congrArg _ (X.left.presheaf.map_id _)).trans (Category.comp_id _))
  rw [key]
  exact h'

/-- An affine open of a smooth scheme with `n` coordinates lies in the part of dimension `n`. -/
theorem le_dimensionLocus_of_coordinateSystem {U : X.left.Opens} (hU : IsAffineOpen U)
    [Algebra.Smooth k Γ(X.left, U)] {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n)) :
    U ≤ dimensionLocus X n := by
  intro x hx
  obtain ⟨f, hf, hstd⟩ :=
    Algebra.IsSmoothAt.exists_notMem_isStandardSmooth k (hU.primeIdealOf ⟨x, hx⟩).asIdeal
  let := restrictionAlgebra X (X.left.basicOpen_le f)
  have := isScalarTower_restriction X (X.left.basicOpen_le f)
  have : IsLocalization.Away f Γ(X.left, X.left.basicOpen f) := hU.isLocalization_basicOpen f
  have hxf : x ∈ X.left.basicOpen f := by
    have hpre : hU.primeIdealOf ⟨x, hx⟩ ∈ hU.fromSpec ⁻¹ᵁ X.left.basicOpen f := by
      rw [hU.fromSpec_preimage_basicOpen f]
      exact hf
    have hmem : hU.fromSpec (hU.primeIdealOf ⟨x, hx⟩) ∈ X.left.basicOpen f := hpre
    rwa [hU.fromSpec_primeIdealOf] at hmem
  have : Nonempty (X.left.basicOpen f) := ⟨⟨x, hxf⟩⟩
  have : Nontrivial Γ(X.left, X.left.basicOpen f) := inferInstance
  have : Algebra.IsStandardSmooth k Γ(X.left, X.left.basicOpen f) :=
    .of_algEquiv ((Localization.algEquiv (Submonoid.powers f)
      Γ(X.left, X.left.basicOpen f)).restrictScalars k)
  have : Algebra.IsStandardSmoothOfRelativeDimension n k Γ(X.left, X.left.basicOpen f) := by
    rw [Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth,
      rank_eq_card_basis (basicOpenCoordinates X hU f c).basis, Fintype.card_fin]
  exact le_dimensionLocus_of_isStandardSmooth (hU.basicOpen f) hxf

end DerivedGeometry
