import Canon.ClassicalLanglands.MapOver
import Canon.ClassicalLanglands.Torsor.Sanity
import Canon.Lemmas.AffineGrassmannian.MultiplicativeGroup
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

/-!
# Tests of maps of torsors over maps of their bases

Inverse images and identities are examples, and so is every equivariant map over a map of the
bases. A map over an identity is an isomorphism, the source is the inverse image of the target, and
for `𝔾_m` over `ℚ` the inversion of the trivial torsor is no map of torsors.
-/

namespace AlgebraicGeometry.SchemeTorsor.MapOverTests

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' : Over B}

/-- The identity of a torsor is a map over the identity of its base. -/
theorem exists_identity (P : SchemeTorsor G Y) : ∃ e : MapOver (𝟙 Y) P P, e.hom = 𝟙 P.tot :=
  ⟨⟨𝟙 _, IsPullback.of_horiz_isIso ⟨by simp⟩, by simp⟩, rfl⟩

/-- The projection of an inverse image is an example over every map. -/
theorem exists_pullbackFst (P : SchemeTorsor G Y) (f : Y' ⟶ Y) :
    ∃ e : MapOver f (P.pullback f) P, e.hom = P.pullbackFst f :=
  ⟨⟨P.pullbackFst f, P.isPullback_pullbackFst f, P.act_pullbackFst f⟩, rfl⟩

/-- Every equivariant map over `f` is a map of torsors: its square is cartesian by itself. -/
theorem exists_of_equivariant {f : Y' ⟶ Y} {Q : SchemeTorsor G Y'} {P : SchemeTorsor G Y}
    (h : Q.tot ⟶ P.tot) (w : h ≫ P.proj = Q.proj ≫ f)
    (ha : Q.act ≫ h = CartesianMonoidalCategory.lift (fst Q.tot G ≫ h) (snd Q.tot G) ≫ P.act) :
    ∃ e : MapOver f Q P, e.hom = h := by
  have hP := P.isPullback_pullbackFst f
  obtain ⟨c, hc, hc'⟩ : ∃ c : Q.tot ⟶ (P.pullback f).tot,
      c ≫ P.pullbackFst f = h ∧ c ≫ (P.pullback f).proj = Q.proj :=
    ⟨hP.lift h Q.proj w, hP.lift_fst _ _ _, hP.lift_snd _ _ _⟩
  have out : IsPullback ((Q.act ≫ c) ≫ P.pullbackFst f) (fst Q.tot G) P.proj (Q.proj ≫ f) := by
    rw [Category.assoc, hc, ha, ← w]
    exact (isPullback_map_fst h G).paste_horiz P.isPullback
  have low : IsPullback (Q.act ≫ c) (fst Q.tot G) (P.pullback f).proj Q.proj :=
    .of_right out (by rw [Category.assoc, hc', Q.act_proj]) hP
  have top : IsPullback Q.act (𝟙 _) c (Q.act ≫ c) :=
    .of_bot (by simpa [hc'] using Q.isPullback) (by simp) low
  have e := (low.map (Over.forget B)).flip
  have : IsIso ((Over.forget B).map c) :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := .isomorphisms Scheme.{u})
      (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) (top.map (Over.forget B)).flip
      ⟨⟨MorphismProperty.of_isPullback e Q.surjective, MorphismProperty.of_isPullback e Q.flat⟩,
        MorphismProperty.of_isPullback e Q.locallyOfFinitePresentation⟩
      (inferInstanceAs (IsIso ((Over.forget B).map (𝟙 _))))
  have : IsIso c := isIso_of_reflects_iso c (Over.forget B)
  have hf : IsPullback h Q.proj P.proj f := by
    simpa [hc] using
      (IsPullback.of_horiz_isIso (fst := c) (g := 𝟙 Y') ⟨by simp [hc']⟩).paste_horiz hP
  exact ⟨⟨h, hf, ha⟩, rfl⟩

/-- A map over an identity is an isomorphism of total spaces. -/
theorem isIso_hom {P Q : SchemeTorsor G Y} (e : MapOver (𝟙 Y) P Q) : IsIso e.hom :=
  IsPullback.isIso_fst_of_isIso e.isPullback inferInstance

/-- The source of a map over `f` is the inverse image of its target, compatibly with the maps. -/
theorem existsUnique_to_pullback {f : Y' ⟶ Y} {Q : SchemeTorsor G Y'} {P : SchemeTorsor G Y}
    (e : MapOver f Q P) :
    ∃! h : Q.tot ⟶ (P.pullback f).tot,
      h ≫ P.pullbackFst f = e.hom ∧ h ≫ (P.pullback f).proj = Q.proj :=
  ⟨(P.isPullback_pullbackFst f).lift e.hom Q.proj e.isPullback.w,
    ⟨IsPullback.lift_fst _ _ _ _, IsPullback.lift_snd _ _ _ _⟩,
    fun _ hh => (P.isPullback_pullbackFst f).hom_ext
      (hh.1.trans (IsPullback.lift_fst _ _ _ _).symm)
      (hh.2.trans (IsPullback.lift_snd _ _ _ _).symm)⟩

/-- A map of torsors commutes with the action of every point of the group. -/
theorem map_act_points {f : Y' ⟶ Y} {Q : SchemeTorsor G Y'} {P : SchemeTorsor G Y}
    (e : MapOver f Q P) {T : Over B} (q : T ⟶ Q.tot) (g : T ⟶ G) :
    CartesianMonoidalCategory.lift q g ≫ Q.act ≫ e.hom =
      CartesianMonoidalCategory.lift (q ≫ e.hom) g ≫ P.act := by
  rw [e.act_hom, comp_lift_assoc]
  simp

/-- The point of the base `Spec ℚ`. -/
noncomputable abbrev ratBase : Over (Spec (CommRingCat.of ℚ)) :=
  (Spec (CommRingCat.of ℚ)).asOver (Spec (CommRingCat.of ℚ))

open SchemeTorsorTests in
/-- The inversion of the trivial `𝔾_m`-torsor on `Spec ℚ` is bijective over the base and is no
map of torsors. -/
theorem no_inversion :
    ¬ ∃ e : MapOver (𝟙 ratBase) (trivial gm ratBase) (trivial gm ratBase),
      e.hom = CartesianMonoidalCategory.lift (fst _ _) (snd _ gm)⁻¹ := by
  set pt := ratBase
  rintro ⟨e, he⟩
  let p := HopfAlgebra.gmPointOfUnit ℚ ℚ (Units.mk0 2 two_ne_zero)
  let two : pt ⟶ gm := Spec.mapMulEquiv p.val
  have htwo : two⁻¹ ≠ two := fun h => by
    have e : p * p = 1 := Units.ext (Spec.mapMulEquiv.injective
      ((map_mul _ p.val p.val).trans
        (((congrArg (· * two) h.symm).trans (inv_mul_cancel two)).trans (map_one _).symm)))
    have e' := congrArg (fun q => (HopfAlgebra.gmPointValue ℚ ℚ q : ℚ)) e
    simp [p, HopfAlgebra.gmPointValue_gmPointOfUnit] at e'
    norm_num at e'
  have h := map_act_points e
    (show pt ⟶ pt ⊗ gm from CartesianMonoidalCategory.lift (𝟙 pt) 1) two
  rw [he] at h
  have h' := congrArg (fun φ => φ ≫ snd pt gm) h
  change (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (𝟙 pt) 1) _ ≫
    CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) ≫
      CartesianMonoidalCategory.lift (fst pt gm) (snd pt gm)⁻¹) ≫ snd pt gm =
    (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (𝟙 pt) 1 ≫
        CartesianMonoidalCategory.lift (fst pt gm) (snd pt gm)⁻¹) _ ≫
      CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _)) ≫
        snd pt gm at h'
  simp [MonObj.comp_mul, GrpObj.comp_inv] at h'
  exact htwo h'

open SchemeTorsorTests in
/-- The identity of the trivial torsor on `𝔾_m` is no map over the inversion of the base. -/
theorem no_identity_over_inversion :
    ¬ ∃ e : MapOver (𝟙 gm)⁻¹ (trivial gm gm) (trivial gm gm), e.hom = 𝟙 _ := by
  rintro ⟨e, he⟩
  have w := e.isPullback.w
  rw [he] at w
  have h' := congrArg (fun φ => (show gm ⟶ gm ⊗ gm from
    CartesianMonoidalCategory.lift (𝟙 gm) 1) ≫ φ) w
  change CartesianMonoidalCategory.lift (𝟙 gm) 1 ≫ 𝟙 (gm ⊗ gm) ≫ fst gm gm =
    CartesianMonoidalCategory.lift (𝟙 gm) 1 ≫ fst gm gm ≫ (𝟙 gm)⁻¹ at h'
  rw [Category.id_comp, CartesianMonoidalCategory.lift_fst_assoc,
    CartesianMonoidalCategory.lift_fst, Category.id_comp] at h'
  let p := HopfAlgebra.gmPointOfUnit ℚ ℚ (Units.mk0 2 two_ne_zero)
  let two : ratBase ⟶ gm := Spec.mapMulEquiv p.val
  have h : two⁻¹ = two := by
    have := congrArg (fun φ => two ≫ φ) h'
    simpa [GrpObj.comp_inv] using this.symm
  have e' : p * p = 1 := Units.ext (Spec.mapMulEquiv.injective
    ((map_mul _ p.val p.val).trans
      (((congrArg (· * two) h.symm).trans (inv_mul_cancel two)).trans (map_one _).symm)))
  have e'' := congrArg (fun q => (HopfAlgebra.gmPointValue ℚ ℚ q : ℚ)) e'
  simp [p, HopfAlgebra.gmPointValue_gmPointOfUnit] at e''
  norm_num at e''

end AlgebraicGeometry.SchemeTorsor.MapOverTests
