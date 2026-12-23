import Canon.AlgebraicGeometry.Variety.RationalMap
import Mathlib.Algebra.DualNumber

open CategoryTheory Limits

namespace AlgebraicGeometry

namespace RationalMapNonReducedSource

/-- The fat point `Spec ℚ[ε]`, `ε² = 0`.

Original citation: Milne, Abelian Varieties, §3.
See more: Stacks Project, Tag 0B28 (the setting that it leaves).

Catalogue: nt-def-rational-map. -/
noncomputable abbrev fatPoint : Scheme.{0} :=
  Spec (.of (DualNumber ℚ))

/-- The fat point lies over `Spec ℚ` by the inclusion `ℚ → ℚ[ε]`.

Original citation: Milne, Abelian Varieties, §3.
See more: Stacks Project, Tag 0B28 (the setting that it leaves).

Catalogue: nt-def-rational-map. -/
noncomputable abbrev fatPointOver : fatPoint.Over (Spec (.of ℚ)) :=
  ⟨Spec.map (CommRingCat.ofHom (algebraMap ℚ (DualNumber ℚ)))⟩

attribute [local instance] fatPointOver

/-- The ring map (a `ℚ`-algebra map) `ℚ[ε] → ℚ[ε]`, `a + bε ↦ a`.

Original citation: Milne, Abelian Varieties, §3.
See more: Stacks Project, Tag 0B28 (the setting that it leaves).

Catalogue: nt-def-rational-map. -/
noncomputable def collapseRingHom : DualNumber ℚ →+* DualNumber ℚ :=
  (algebraMap ℚ (DualNumber ℚ)).comp (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom

/-- The morphism of the fat point to itself given by `a + bε ↦ a`: it factors through the reduced
point `Spec ℚ`.

Original citation: Milne, Abelian Varieties, §3.
See more: Stacks Project, Tag 0B28 (the setting that it leaves).

Catalogue: nt-def-rational-map. -/
noncomputable def collapse : fatPoint ⟶ fatPoint :=
  Spec.map (CommRingCat.ofHom collapseRingHom)

/-- The morphism `collapse` is a morphism over `Spec ℚ`.

Original citation: Milne, Abelian Varieties, §3.
See more: Stacks Project, Tag 0B28 (the setting that it leaves).

Catalogue: nt-def-rational-map. -/
theorem collapse_isOver : collapse.IsOver (Spec (.of ℚ)) := by
  constructor
  show Spec.map (CommRingCat.ofHom collapseRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℚ (DualNumber ℚ))) =
    Spec.map (CommRingCat.ofHom (algebraMap ℚ (DualNumber ℚ)))
  rw [← Spec.map_comp]
  congr 1

/-- The fat point has at most one point: every prime of `ℚ[ε]` is the ideal `(ε)` of the `a + bε`
with
`a = 0`.

Original citation: Milne, Abelian Varieties, §3.
See more: Stacks Project, Tag 0B28 (the setting that it leaves).

Catalogue: nt-def-rational-map. -/
theorem subsingleton_fatPoint : Subsingleton fatPoint := by
  have key (p : PrimeSpectrum (DualNumber ℚ)) (x : DualNumber ℚ) :
      x ∈ p.asIdeal ↔ x.fst = 0 := by
    constructor
    · intro hx
      by_contra h
      exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx
        (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr h)))
    · intro h
      have hx : x = TrivSqZeroExt.inr x.snd := TrivSqZeroExt.ext h rfl
      apply p.isPrime.mem_of_pow_mem 2
      rw [hx, pow_two, TrivSqZeroExt.inr_mul_inr]
      exact p.asIdeal.zero_mem
  exact ⟨fun p q ↦ PrimeSpectrum.ext (Ideal.ext fun x ↦ (key p x).trans (key q x).symm)⟩

/-- The fat point `Spec ℚ[ε]` is not reduced: `ε` is a nonzero nilpotent. This is the assumption
of Milne's setting (a variety is reduced) that `Scheme.RationalMap` does not make.

Original citation: Milne, Abelian Varieties, §3.
See more: Stacks Project, Tag 01IZ (the assumption that is dropped).
Catalogue: nt-def-rational-map. -/
theorem not_isReduced_fatPoint : ¬ IsReduced fatPoint := by
  intro hX
  rw [affine_isReduced_iff] at hX
  have h0 : (DualNumber.eps : DualNumber ℚ) = 0 :=
    hX.eq_zero _ ⟨2, by rw [pow_two, DualNumber.eps_mul_eps]⟩
  have h1 := congrArg TrivSqZeroExt.snd h0
  rw [DualNumber.snd_eps, TrivSqZeroExt.snd_zero] at h1
  exact one_ne_zero h1

/-- An algebraic variety over `k` is a reduced scheme.

Original citation: Milne, Abelian Varieties.
See more: Borovoi (appendix Gagliardi), Equivariant models of spherical varieties, arXiv:1710.02471,
2.1.

Catalogue: nt-def-rational-map. -/
theorem isReduced_of_isAlgebraicVariety {k : Type} [Field k] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) [IsAlgebraicVariety f] : IsReduced X := by
  have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  exact self_of_isIntegral_of_geometrically (GeometricallyReduced.geometrically_isReduced (f := f))

/-- The fat point `Spec ℚ[ε]` over `Spec ℚ` is not an algebraic variety: Milne's rational maps do
not start from it.

Original citation: Milne, Abelian Varieties, §3.
See more: Stacks Project, Tag 01IZ (the assumption that is dropped).
Catalogue: nt-def-rational-map. -/
theorem not_isAlgebraicVariety_fatPoint :
    ¬ IsAlgebraicVariety (fatPoint ↘ Spec (.of ℚ)) := fun _ ↦
  not_isReduced_fatPoint (isReduced_of_isAlgebraicVariety (fatPoint ↘ Spec (.of ℚ)))

/-- The witness of the width: `a + bε ↦ a` is a `ℚ`-rational map `Spec ℚ[ε] ⤏ Spec ℚ[ε]` defined
on all of `Spec ℚ[ε]`, while `Spec ℚ[ε]` is not reduced, so it is no variety in Milne's sense.

Original citation: Milne, Abelian Varieties, §3.
See more: Poonen, Lectures on rational points on curves.
Catalogue: nt-def-rational-map. -/
theorem collapse_toRationalMap_isOver_domain_not_isReduced :
    collapse.toRationalMap.IsOver (Spec (.of ℚ)) ∧ collapse.toRationalMap.domain = ⊤ ∧
      ¬ IsReduced fatPoint := by
  have := collapse_isOver
  exact ⟨inferInstance, top_le_iff.mp collapse.toPartialMap.le_domain_toRationalMap,
    not_isReduced_fatPoint⟩

/-- On the fat point, the rational maps `a + bε ↦ a` and the identity differ, although both fix
its one point: Mathlib's rational maps see the nilpotent `ε`, which a map of varieties cannot.

Original citation: Milne, Abelian Varieties, §3.
See more: Poonen, Lectures on rational points on curves.
Catalogue: nt-def-rational-map. -/
theorem collapse_toRationalMap_ne_id :
    collapse.toRationalMap ≠ Scheme.Hom.toRationalMap (𝟙 fatPoint) := by
  intro h
  obtain ⟨W, hW, hWl, hWr, e⟩ := Scheme.PartialMap.toRationalMap_eq_iff.mp h
  have := subsingleton_fatPoint
  obtain rfl : W = ⊤ := by
    obtain ⟨x, hx⟩ := hW.nonempty
    exact top_unique fun y _ ↦ Subsingleton.elim x y ▸ hx
  simp only [Scheme.PartialMap.restrict_hom, Scheme.Hom.toPartialMap_hom] at e
  have e' : collapse = 𝟙 fatPoint := by
    have hid : fatPoint.homOfLE hWl = 𝟙 _ := fatPoint.homOfLE_rfl ⊤
    have hid' : fatPoint.homOfLE hWr = 𝟙 _ := fatPoint.homOfLE_rfl ⊤
    have e2 : fatPoint.homOfLE hWl ≫ fatPoint.topIso.hom ≫ collapse =
        fatPoint.homOfLE hWr ≫ fatPoint.topIso.hom := e
    rw [hid, hid'] at e2
    rw [← Iso.cancel_iso_hom_left fatPoint.topIso, Category.comp_id]
    exact (Category.id_comp _).symm.trans (e2.trans (Category.id_comp _))
  have e'' := Spec.map_injective (e'.trans (Spec.map_id _).symm)
  have h1 := congrArg (fun g : CommRingCat.of (DualNumber ℚ) ⟶ CommRingCat.of (DualNumber ℚ) ↦
    (g.hom DualNumber.eps).snd) e''
  simp [collapseRingHom] at h1

/-- The standard case given back: for `k`-varieties `X` and `Y`, two `k`-partial maps `X ⇢ Y` are
equivalent exactly when they agree on the intersection of their domains, which is Milne's
relation.

Original citation: Milne, Abelian Varieties, §3.
See more: Poonen, Lectures on rational points on curves.
Catalogue: nt-def-rational-map. -/
theorem partialMap_equiv_iff_of_isAlgebraicVariety {k : Type} [Field k] {X Y : Scheme.{0}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [IsAlgebraicVariety (X ↘ Spec (.of k))]
    [IsAlgebraicVariety (Y ↘ Spec (.of k))] {φ ψ : X.PartialMap Y} [φ.IsOver (Spec (.of k))]
    [ψ.IsOver (Spec (.of k))] :
    φ.equiv ψ ↔
      (φ.restrict _ (φ.2.inter_of_isOpen_left ψ.2 φ.domain.2) inf_le_left).hom =
      (ψ.restrict _ (φ.2.inter_of_isOpen_left ψ.2 φ.domain.2) inf_le_right).hom := by
  have := isReduced_of_isAlgebraicVariety (X ↘ Spec (.of k))
  exact Scheme.PartialMap.equiv_iff_of_isSeparated (S := Spec (.of k))

end RationalMapNonReducedSource

end AlgebraicGeometry
