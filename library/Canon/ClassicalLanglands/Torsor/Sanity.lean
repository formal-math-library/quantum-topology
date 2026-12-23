import Canon.AlgebraicGeometry.Group.Torsor
import Canon.ClassicalLanglands.Torsor
import Canon.Lemmas.AffineGrassmannian.MultiplicativeGroup
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Equivariant
import Canon.Lemmas.ClassicalLanglands.Torsor.LocallyTrivial
import Canon.Lemmas.ClassicalLanglands.Torsor.SquareRootTwo
import Canon.Lemmas.FurtherNotions.KernelTorsor
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-!
# Tests for torsors under a group scheme

The action is simply transitive on the points over each point of the base, a torsor with a section
is trivial, torsors under a flat group of locally finite presentation are the actions that are
trivial locally for the fppf topology, on an affine base those that are trivial after a faithfully
flat map of affine schemes, and torsors over the base itself are torsors for the fpqc topology. An
inverse image is known by its equivariant map to the torsor; inverse images of trivial torsors are
trivial. The square roots of two are a torsor without a section over `ℚ`, and for `G = 𝔾_m` over
`ℚ` the identity of the point is no torsor. Squaring on `𝔾_m` is a torsor whose inverse images are
the cameral covers of `SL₂` over the regular semisimple locus.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsorTests

section General

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' Y'' T : Over B} (P : SchemeTorsor G Y)

/-- Two points of a torsor over the same point of the base differ by exactly one group element. -/
theorem existsUnique_translation (p q : T ⟶ P.tot) (h : p ≫ P.proj = q ≫ P.proj) :
    ∃! g : T ⟶ G, lift p g ≫ P.act = q := by
  refine ⟨P.isPullback.lift q p h.symm ≫ snd _ _, ?_, fun g hg => ?_⟩
  · change lift p _ ≫ P.act = q
    have h1 : lift p (P.isPullback.lift q p h.symm ≫ snd _ _) = P.isPullback.lift q p h.symm :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [h1]
    exact P.isPullback.lift_fst _ _ _
  · have h1 : lift p g = P.isPullback.lift q p h.symm :=
      P.isPullback.hom_ext (by rw [IsPullback.lift_fst]; exact hg) (by simp)
    rw [← h1, lift_snd]

/-- The group moves points of a torsor inside their fibre. -/
theorem act_mem_fibre (p : T ⟶ P.tot) (g : T ⟶ G) :
    (lift p g ≫ P.act) ≫ P.proj = p ≫ P.proj := by
  rw [Category.assoc, P.act_proj, lift_fst_assoc]

variable [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- The group multiplies the second factor of the trivial torsor on the right. -/
theorem trivial_act (y : T ⟶ Y) (g h : T ⟶ G) :
    (show T ⟶ Y ⊗ G from lift (show T ⟶ (SchemeTorsor.trivial G Y).tot from lift y g) h ≫
      (SchemeTorsor.trivial G Y).act) = lift y (g * h) := by
  change lift (lift y g) h ≫ lift _ _ = _
  apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul]

/-- In the trivial torsor `(y, a)` is carried to `(y, b)` by `a⁻¹ b` and by nothing else: the left
difference of the two coordinates, as the group acts on the right. -/
theorem trivial_translation (y : T ⟶ Y) (a b g : T ⟶ G) :
    ((show T ⟶ Y ⊗ G from lift (show T ⟶ (SchemeTorsor.trivial G Y).tot from lift y a) g ≫
      (SchemeTorsor.trivial G Y).act) = lift y b) ↔ g = a⁻¹ * b := by
  rw [trivial_act y a g]
  refine ⟨fun h => ?_, fun h => by rw [h, mul_inv_cancel_left]⟩
  have h' := congrArg (· ≫ snd Y G) h
  simp only [lift_snd] at h'
  rw [← h', inv_mul_cancel_left]

/-- An endomorphism of the trivial torsor is determined on the unit section: it sends `(y, g)` to
the image of `(y, 1)` moved by `g`. -/
theorem trivial_hom_apply (f : SchemeTorsor.Hom (SchemeTorsor.trivial G Y) (SchemeTorsor.trivial G Y))
    (y : T ⟶ Y) (g : T ⟶ G) :
    (show T ⟶ Y ⊗ G from (show T ⟶ (SchemeTorsor.trivial G Y).tot from lift y g) ≫ f.hom) =
      (show T ⟶ Y ⊗ G from
        lift ((show T ⟶ (SchemeTorsor.trivial G Y).tot from lift y 1) ≫ f.hom) g ≫
          (SchemeTorsor.trivial G Y).act) := by
  have h : (show T ⟶ (SchemeTorsor.trivial G Y).tot from lift y g) =
      lift (show T ⟶ (SchemeTorsor.trivial G Y).tot from lift y 1) g ≫
        (SchemeTorsor.trivial G Y).act :=
    ((trivial_act y 1 g).trans (by rw [one_mul])).symm
  change (show T ⟶ (SchemeTorsor.trivial G Y).tot from lift y g) ≫ f.hom = _
  rw [h, Category.assoc, f.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd]
  rfl

/-- A map of trivial torsors keeps the base point: `(y, g) ↦ (s y, g)` is equivariant, and it is no
map of torsors unless `s` is the identity. -/
theorem not_hom_moving_base (s : Y ⟶ Y) (hs : s ≠ 𝟙 Y) :
    ¬ ∃ f : SchemeTorsor.Hom (SchemeTorsor.trivial G Y) (SchemeTorsor.trivial G Y),
      (show Y ⊗ G ⟶ Y ⊗ G from f.hom) = lift (fst Y G ≫ s) (snd Y G) := by
  rintro ⟨f, hf⟩
  have h := f.hom_proj
  change (show Y ⊗ G ⟶ Y ⊗ G from f.hom) ≫ fst Y G = fst Y G at h
  rw [hf, lift_fst] at h
  exact hs (by simpa using lift (𝟙 Y) (1 : Y ⟶ G) ≫= h)

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- A torsor over a scheme with a point has a point. -/
theorem nonempty_tot [Nonempty Y.left] : Nonempty P.tot.left :=
  have := P.surjective
  ⟨(P.proj.left.surjective (Classical.arbitrary Y.left)).choose⟩

/-- A torsor with a section is trivial, by `(y, g) ↦ s(y) g`. -/
theorem nonempty_iso_trivial (s : Y ⟶ P.tot) (hs : s ≫ P.proj = 𝟙 Y) :
    Nonempty (SchemeTorsor.trivial G Y ≅ P) := by
  have hq : P.proj ≫ s ≫ P.proj = P.proj := by rw [hs, Category.comp_id]
  let e : Y ⊗ G ≅ P.tot :=
    { hom := lift (fst Y G ≫ s) (snd Y G) ≫ P.act
      inv := lift P.proj (P.isPullback.lift (𝟙 _) (P.proj ≫ s)
        (by simp [hs]) ≫ snd _ _)
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, lift_fst, P.act_proj, lift_fst_assoc, hs, Category.comp_id,
            Category.id_comp]
        · simp only [Category.assoc, lift_snd, Category.id_comp]
          have h : lift (fst Y G ≫ s) (snd Y G) ≫ P.act ≫ P.isPullback.lift (𝟙 _) (P.proj ≫ s)
              (by simp [hs]) = lift (fst Y G ≫ s) (snd Y G) := by
            apply P.isPullback.hom_ext
            · simp
            · simp only [Category.assoc, IsPullback.lift_snd, lift_fst]
              rw [reassoc_of% P.act_proj, lift_fst_assoc, Category.assoc, reassoc_of% hs]
          rw [reassoc_of% h, lift_snd]
      inv_hom_id := by
        rw [comp_lift_assoc, lift_fst_assoc, lift_snd]
        have h : lift (P.proj ≫ s) (P.isPullback.lift (𝟙 _) (P.proj ≫ s)
            (by simp [hs]) ≫ snd _ _) = P.isPullback.lift (𝟙 _) (P.proj ≫ s) (by simp [hs]) :=
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
        rw [h, IsPullback.lift_fst] }
  refine ⟨SchemeTorsor.isoMk (P := SchemeTorsor.trivial G Y) e ?_ ?_⟩
  · change (lift (fst Y G ≫ s) (snd Y G) ≫ P.act) ≫ P.proj = fst Y G
    rw [Category.assoc, P.act_proj, lift_fst_assoc, Category.assoc, hs, Category.comp_id]
  · change (lift _ _ : (Y ⊗ G) ⊗ G ⟶ Y ⊗ G) ≫ lift (fst Y G ≫ s) (snd Y G) ≫ P.act =
      lift (fst _ _ ≫ lift (fst Y G ≫ s) (snd Y G) ≫ P.act) (snd _ _) ≫ P.act
    rw [comp_lift_assoc, lift_snd, lift_fst_assoc, Category.assoc,
      GrpObj.RightAction.act_mul, comp_lift_assoc]

/-- A torsor is locally trivial for the fppf topology: it becomes trivial on its own total
space. -/
theorem exists_trivialising_cover (P : SchemeTorsor G Y) :
    ∃ (Y' : Over B) (f : Y' ⟶ Y), Flat f.left ∧ Surjective f.left ∧
      LocallyOfFinitePresentation f.left ∧
        Nonempty (SchemeTorsor.trivial G Y' ≅ P.pullback f) :=
  ⟨P.tot, P.proj, P.flat, P.surjective, P.locallyOfFinitePresentation,
    nonempty_iso_trivial _ ((P.isPullback_pullbackFst P.proj).lift (𝟙 _) (𝟙 _) rfl)
      (IsPullback.lift_snd _ _ _ _)⟩

/-- Conversely, an action preserving the fibres of `π : E → Y` that becomes equivariantly
isomorphic to `Y' × G` over an fppf cover `Y' → Y` is a torsor. -/
theorem exists_torsor_of_locally_trivial {E : Over B} (π : E ⟶ Y) (a : GrpObj.RightAction G E)
    (hπ : a.act ≫ π = fst E G ≫ π) (f : Y' ⟶ Y) [Flat f.left] [Surjective f.left]
    [LocallyOfFinitePresentation f.left] (e : Y' ⊗ G ≅ Limits.pullback π f)
    (he : e.hom ≫ pullback.snd π f = fst Y' G)
    (ha : (SchemeTorsor.trivialAction G Y').act ≫ e.hom ≫ pullback.fst π f =
      lift (fst _ _ ≫ e.hom ≫ pullback.fst π f) (snd _ _) ≫ a.act) :
    ∃ (P : SchemeTorsor G Y) (i : P.tot ≅ E), i.hom ≫ π = P.proj ∧
      P.act ≫ i.hom = lift (fst P.tot G ≫ i.hom) (snd P.tot G) ≫ a.act :=
  SchemeTorsor.exists_of_locallyTrivial hπ (e.hom ≫ pullback.fst π f)
    (IsPullback.of_iso_pullback ⟨by simp [pullback.condition, ← he]⟩ e rfl he) ha

set_option backward.isDefEq.respectTransparency.types false in
/-- An fppf cover of an affine scheme is refined by a faithfully flat map from an affine
scheme. -/
theorem exists_affine_cover {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffine Y] [Flat f] [Surjective f]
    [LocallyOfFinitePresentation f] :
    ∃ (Z : Scheme.{u}) (p : Z ⟶ X), IsAffine Z ∧ Flat (p ≫ f) ∧ Surjective (p ≫ f) := by
  obtain ⟨V : X.Opens, hV, e⟩ := f.isOpenMap.exists_opens_image_eq_of_prespectralSpace
    f.continuous (by simp) isOpen_univ isCompact_univ
  have : CompactSpace V := isCompact_iff_compactSpace.mp hV
  obtain ⟨Z, p, h₁, h₂, h₃⟩ :=
    Scheme.exists_hom_isAffine_of_isZariskiLocalAtSource (@Flat : MorphismProperty Scheme.{u}) V
  have : Surjective (V.ι ≫ f) :=
    ⟨fun x => have ⟨y, hyV, e⟩ := e.ge (Set.mem_univ x); ⟨⟨y, hyV⟩, e⟩⟩
  exact ⟨Z, p ≫ V.ι, h₃, inferInstance, by rw [Category.assoc]; infer_instance⟩

/-- On an affine base an action along the fibres of `π : E → Y` is that of a torsor exactly if
there is a faithfully flat map `Y' → Y` from an affine scheme over which `E` becomes `Y' × G`,
equivariantly. -/
theorem exists_torsor_iff [IsAffine Y.left] {E : Over B} (π : E ⟶ Y) (a : GrpObj.RightAction G E)
    (hπ : a.act ≫ π = fst E G ≫ π) :
    (∃ (P : SchemeTorsor G Y) (i : P.tot ≅ E), i.hom ≫ π = P.proj ∧
      P.act ≫ i.hom = lift (fst P.tot G ≫ i.hom) (snd P.tot G) ≫ a.act) ↔
    ∃ (Y' : Over B) (f : Y' ⟶ Y) (t : Y' ⊗ G ⟶ E), IsAffine Y'.left ∧ Flat f.left ∧
      Surjective f.left ∧ IsPullback t (fst Y' G) π f ∧
      (SchemeTorsor.trivialAction G Y').act ≫ t = lift (fst _ _ ≫ t) (snd _ _) ≫ a.act := by
  constructor
  · rintro ⟨P, i, hi, ha⟩
    have := P.flat
    have := P.surjective
    have := P.locallyOfFinitePresentation
    obtain ⟨Z, p, h₁, h₂, h₃⟩ := exists_affine_cover P.proj.left
    let Y' : Over B := Over.mk (p ≫ P.tot.hom)
    let s : Y' ⟶ P.tot := Over.homMk p
    let f : Y' ⟶ Y := s ≫ P.proj
    obtain ⟨e⟩ := nonempty_iso_trivial (P.pullback f) ((P.isPullback_pullbackFst f).lift s (𝟙 _)
      (Category.id_comp _).symm) (IsPullback.lift_snd _ _ _ _)
    let t : Y' ⊗ G ⟶ P.tot := e.hom.hom ≫ P.pullbackFst f
    have ht : (SchemeTorsor.trivialAction G Y').act ≫ t =
        lift (fst (Y' ⊗ G) G ≫ t) (snd (Y' ⊗ G) G) ≫ P.act := by
      have h := e.hom.act_hom =≫ P.pullbackFst f
      rw [Category.assoc, Category.assoc, SchemeTorsor.act_pullbackFst, comp_lift_assoc,
        lift_fst_assoc, lift_snd, Category.assoc] at h
      exact h
    have h₄ : IsPullback t (fst Y' G) P.proj f :=
      SchemeTorsor.isPullback_of_equivariant (Q := SchemeTorsor.trivial G Y') t
        (by
          change (e.hom.hom ≫ P.pullbackFst f) ≫ P.proj = (SchemeTorsor.trivial G Y').proj ≫ f
          rw [Category.assoc, SchemeTorsor.pullbackFst_proj, SchemeTorsor.Hom.hom_proj_assoc]) ht
    refine ⟨Y', f, t ≫ i.hom, h₁, h₂, h₃, ?_, ?_⟩
    · exact h₄.of_iso (Iso.refl _) i (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp [hi])
        (by simp)
    · rw [reassoc_of% ht, ha, comp_lift_assoc]
      simp
  · rintro ⟨Y', f, t, h₁, h₂, h₃, ht, hta⟩
    exact SchemeTorsor.exists_of_trivial_quasiCompact hπ t ht hta

/-- The inverse image of a trivial torsor is trivial. -/
theorem pullback_trivial (f : Y' ⟶ Y) :
    Nonempty (SchemeTorsor.trivial G Y' ≅ (SchemeTorsor.trivial G Y).pullback f) :=
  nonempty_iso_trivial _
    (((SchemeTorsor.trivial G Y).isPullback_pullbackFst f).lift
      (lift f (toUnit Y' ≫ η[G]) : Y' ⟶ Y ⊗ G) (𝟙 Y')
      (show lift f _ ≫ fst Y G = _ by simp))
    (IsPullback.lift_snd _ _ _ _)

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- A group element moves a point `(p, y)` of an inverse image to `(p g, y)`, not to
`(p g⁻¹, y)`. -/
theorem pullback_act_point (f : Y' ⟶ Y) (x : T ⟶ (P.pullback f).tot) (g : T ⟶ G) :
    lift x g ≫ (P.pullback f).act ≫ P.pullbackFst f = lift (x ≫ P.pullbackFst f) g ≫ P.act := by
  rw [P.act_pullbackFst, comp_lift_assoc]
  simp

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- A torsor `Q` on `Y'` with an equivariant map to `P` over `f : Y' → Y` is the inverse image of
`P`: exactly one isomorphism `Q ≅ f^* P` respects the maps to `P`. -/
theorem existsUnique_iso_pullback (f : Y' ⟶ Y) (Q : SchemeTorsor G Y') (q : Q.tot ⟶ P.tot)
    (hq : q ≫ P.proj = Q.proj ≫ f) (ha : Q.act ≫ q = lift (fst _ _ ≫ q) (snd _ _) ≫ P.act) :
    ∃! e : Q ≅ P.pullback f, e.hom.hom ≫ P.pullbackFst f = q := by
  refine ⟨SchemeTorsor.isoPullback q (SchemeTorsor.isPullback_of_equivariant q hq ha) ha,
    SchemeTorsor.isoPullback_hom_fst _ _ _, fun e he => Iso.ext (SchemeTorsor.hom_ext ?_)⟩
  apply (P.isPullback_pullbackFst f).hom_ext
  · rw [he, SchemeTorsor.isoPullback_hom_fst]
  · rw [e.hom.hom_proj, SchemeTorsor.Hom.hom_proj]

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- The inverse image along the identity is the torsor itself. -/
theorem exists_iso_pullback_id :
    ∃ e : P.pullback (𝟙 Y) ≅ P, e.hom.hom = P.pullbackFst (𝟙 Y) := by
  obtain ⟨e, he, -⟩ := existsUnique_iso_pullback P (𝟙 Y) P (𝟙 P.tot) (by simp) (by simp)
  refine ⟨e.symm, ?_⟩
  calc e.inv.hom = e.inv.hom ≫ e.hom.hom ≫ P.pullbackFst (𝟙 Y) := by rw [he, Category.comp_id]
    _ = (e.inv ≫ e.hom).hom ≫ P.pullbackFst (𝟙 Y) := by rw [SchemeTorsor.comp_hom, Category.assoc]
    _ = P.pullbackFst (𝟙 Y) := by rw [e.inv_hom_id, SchemeTorsor.id_hom, Category.id_comp]

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- Inverse images compose. -/
theorem exists_iso_pullback_comp (f : Y' ⟶ Y) (f' : Y'' ⟶ Y') :
    ∃ e : (P.pullback f).pullback f' ≅ P.pullback (f' ≫ f),
      e.hom.hom ≫ P.pullbackFst (f' ≫ f) = (P.pullback f).pullbackFst f' ≫ P.pullbackFst f := by
  obtain ⟨e, he, -⟩ := existsUnique_iso_pullback P (f' ≫ f) ((P.pullback f).pullback f')
    ((P.pullback f).pullbackFst f' ≫ P.pullbackFst f)
    (by rw [Category.assoc, SchemeTorsor.pullbackFst_proj, SchemeTorsor.pullbackFst_proj_assoc])
    (by rw [SchemeTorsor.act_pullbackFst_assoc, SchemeTorsor.act_pullbackFst, comp_lift_assoc]
        simp)
  exact ⟨e, he⟩

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- A torsor on the base itself is a torsor for the fpqc topology in the sense of
`Scheme.IsTorsor`. -/
theorem isTorsor_of_terminal (Q : SchemeTorsor G (Over.mk (𝟙 B))) :
    letI : RightActObj G Q.tot := ⟨Q.act, Q.action.act_one_point, Q.action.act_mul⟩
    Scheme.IsTorsor G Q.tot :=
  letI : RightActObj G Q.tot := ⟨Q.act, Q.action.act_one_point, Q.action.act_mul⟩
  { isIso_shear := by
      have hterm : ∀ {Z : Over B} (a b : Z ⟶ Over.mk (𝟙 B)), a = b := fun a b =>
        Over.OverMorphism.ext ((Category.comp_id _).symm.trans ((Over.w a).trans
          ((Over.w b).symm.trans (Category.comp_id _))))
      change IsIso (lift (fst Q.tot G) Q.act)
      refine ⟨Q.isPullback.lift (snd _ _) (fst _ _) (hterm _ _), ?_, ?_⟩
      · apply Q.isPullback.hom_ext <;> simp
      · apply CartesianMonoidalCategory.hom_ext <;> simp
    generate_mem_fpqcTopology := by
      have := Q.flat
      have := Q.surjective
      have := Q.locallyOfFinitePresentation
      have h : Q.tot.hom = Q.proj.left := ((Category.comp_id _).symm.trans (Over.w Q.proj)).symm
      rw [h]
      exact Scheme.fppfTopology_le_fpqcTopology _ (Precoverage.generate_mem_toGrothendieck
        (Scheme.Hom.singleton_mem_fppfPrecoverage Q.proj.left)) }

end General

/-- The square roots of two are a torsor under `μ₂` on `Spec ℚ` without a section; the inverse
image on `Spec ℝ` has one. -/
theorem rootsOfTwo_sections :
    (¬ ∃ s : 𝟙_ (Over (Spec (CommRingCat.of ℚ))) ⟶ SchemeTorsor.rootsOfTwo.tot,
        s ≫ SchemeTorsor.rootsOfTwo.proj = 𝟙 _) ∧
      ∃ s : SplitTorus.spec ℚ ℝ ⟶ (SchemeTorsor.rootsOfTwo.pullback (toUnit _)).tot,
        s ≫ (SchemeTorsor.rootsOfTwo.pullback (toUnit _)).proj = 𝟙 _ := by
  refine ⟨fun ⟨s, _⟩ => SchemeTorsor.isEmpty_rootsOfTwo.false s, ?_⟩
  obtain ⟨r⟩ := SchemeTorsor.exists_real_point
  exact ⟨(SchemeTorsor.rootsOfTwo.isPullback_pullbackFst (toUnit _)).lift r (𝟙 _)
    (toUnit_unique _ _), IsPullback.lift_snd _ _ _ _⟩

section Cameral

open FurtherNotions.KernelTorsor SchemeTorsor

variable {S T : Over (Spec (CommRingCat.of ℚ))} (a : S ⟶ gmRat)

/-- For `SL₂` the cover `t^rs → c^rs` is squaring on `𝔾_m`, a torsor under `W = μ₂`.  Its inverse
image along a point `a : S → c^rs`, the cameral cover of `a`, consists of the pairs `(t, s)` with
`t² = a(s)`. -/
theorem exists_point_cameralCover_iff (s : T ⟶ S) (t : T ⟶ gmRat) :
    (∃ x : T ⟶ (squares.pullback a).tot,
      x ≫ squares.pullbackFst a = t ∧ x ≫ (squares.pullback a).proj = s) ↔ t * t = s ≫ a := by
  rw [← comp_squaring]
  refine ⟨?_, fun h => ⟨(squares.isPullback_pullbackFst a).lift t s h,
    IsPullback.lift_fst _ _ _ _, IsPullback.lift_snd _ _ _ _⟩⟩
  rintro ⟨x, rfl, rfl⟩
  exact (Category.assoc _ _ _).trans
    ((congrArg (x ≫ ·) (squares.pullbackFst_proj a)).trans (Category.assoc _ _ _).symm)

/-- The element `w` of `W = μ₂` moves the point `(t, s)` of the cameral cover to `(t w, s)`. -/
theorem cameralCover_act (x : T ⟶ (squares.pullback a).tot) (w : T ⟶ Kernel squaring) :
    (lift x w ≫ (squares.pullback a).act) ≫ squares.pullbackFst a =
      (show T ⟶ gmRat from x ≫ squares.pullbackFst a) * (w ≫ kernelι squaring) := by
  rw [Category.assoc, pullback_act_point]
  exact lift_mul_kernelι squaring _ _

/-- The cameral cover of `a` has a section exactly if `a` is a square. -/
theorem exists_section_cameralCover_iff :
    (∃ σ : S ⟶ (squares.pullback a).tot, σ ≫ (squares.pullback a).proj = 𝟙 S) ↔
      ∃ b : S ⟶ gmRat, b * b = a := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨_, ((exists_point_cameralCover_iff a (𝟙 S) _).1 ⟨σ, rfl, hσ⟩).trans
      (Category.id_comp a)⟩
  · rintro ⟨b, hb⟩
    obtain ⟨σ, -, hσ⟩ := (exists_point_cameralCover_iff a (𝟙 S) b).2
      (hb.trans (Category.id_comp a).symm)
    exact ⟨σ, hσ⟩

/-- The cameral cover of the rational point two is the torsor of the square roots of two. -/
theorem nonempty_rootsOfTwo_iso_cameralCover :
    Nonempty (rootsOfTwo ≅ squares.pullback two) := by
  obtain ⟨e, -, -⟩ := existsUnique_iso_pullback squares two rootsOfTwo (pullback.fst squaring two)
    (pullback.condition.trans (congrArg (· ≫ two) (toUnit_unique _ _))) 
    ((pullback.lift_fst _ _ _).trans (lift_mul_kernelι squaring _ _).symm)
  exact ⟨e⟩

end Cameral

section MultiplicativeGroup

/-- The multiplicative group over `ℚ`. -/
abbrev gm : Over (Spec (CommRingCat.of ℚ)) :=
  (Spec (CommRingCat.of (LaurentPolynomial ℚ))).asOver (Spec (CommRingCat.of ℚ))

instance : Flat gm.hom :=
  (HasRingHomProperty.Spec_iff (P := @Flat)).2
    (RingHom.flat_algebraMap_iff.2 (inferInstanceAs (Module.Flat ℚ (LaurentPolynomial ℚ))))

instance : LocallyOfFinitePresentation gm.hom :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
    (RingHom.finitePresentation_algebraMap.2
      (Algebra.FinitePresentation.of_finiteType.1 inferInstance))

/-- The point of `𝔾_m` with coordinate `u`. -/
def gmPoint (u : ℚˣ) : Over.mk (𝟙 (Spec (CommRingCat.of ℚ))) ⟶ gm :=
  Over.homMk (Spec.map (CommRingCat.ofHom
    (AddMonoidAlgebra.lift ℚ ℚ ℤ ((Units.coeHom ℚ).comp (zpowersHom ℚˣ u))).toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_id]
    congr 1
    exact CommRingCat.hom_ext (Subsingleton.elim _ _))

theorem gmPoint_injective : Function.Injective gmPoint := fun u v h => by
  have h1 : (AddMonoidAlgebra.lift ℚ ℚ ℤ ((Units.coeHom ℚ).comp (zpowersHom ℚˣ u))).toRingHom =
      (AddMonoidAlgebra.lift ℚ ℚ ℤ ((Units.coeHom ℚ).comp (zpowersHom ℚˣ v))).toRingHom :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective (congrArg CommaMorphism.left h))
  have h2 := congrArg (fun φ => φ (LaurentPolynomial.T 1)) h1
  unfold LaurentPolynomial.T at h2
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AddMonoidAlgebra.lift_single, one_smul,
    MonoidHom.comp_apply, zpowersHom_apply, Units.coeHom_apply, toAdd_ofAdd, zpow_one] at h2
  exact Units.ext h2

/-- There is a torsor under `𝔾_m` on the point, and its projection is not an isomorphism: a group
that is not trivial cannot act simply transitively on a point. -/
theorem gm_torsor_point :
    Nonempty (SchemeTorsor gm (Over.mk (𝟙 (Spec (CommRingCat.of ℚ))))) ∧
      ∀ P : SchemeTorsor gm (Over.mk (𝟙 (Spec (CommRingCat.of ℚ)))), ¬ IsIso P.proj := by
  refine ⟨⟨SchemeTorsor.trivial gm _⟩, fun P hP => ?_⟩
  obtain ⟨g, -, hg⟩ := existsUnique_translation P (inv P.proj) (inv P.proj) rfl
  have h : ∀ u, gmPoint u = g := fun u => hg _ (by
    change lift (inv P.proj) (gmPoint u) ≫ P.act = inv P.proj
    rw [← cancel_mono P.proj]
    exact act_mem_fibre P _ _)
  have h2 := gmPoint_injective ((h 1).trans (h (-1)).symm)
  exact absurd (congrArg Units.val h2) (by norm_num)

end MultiplicativeGroup

/-- The spectrum of a `ℚ`-algebra over `Spec ℚ`. -/
abbrev overRat (R : Type) [CommRing R] [Algebra ℚ R] : Over (Spec (CommRingCat.of ℚ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ R)))

/-- No torsor under the trivial group on the thick point `Spec ℚ[ε]` has a rational point as total
space: the reduced point is not flat over the thick one. -/
theorem thickPoint_no_rational_torsor
    (P : SchemeTorsor (𝟙_ (Over (Spec (CommRingCat.of ℚ)))) (overRat (DualNumber ℚ))) :
    ¬ IsIso P.tot.hom := by
  intro hiso
  have := P.flat
  have := P.surjective
  let s : Spec (CommRingCat.of ℚ) ⟶ Spec (CommRingCat.of (DualNumber ℚ)) :=
    inv P.tot.hom ≫ P.proj.left
  have hf : Flat (Spec.map (Spec.preimage s)) := by
    rw [Spec.map_preimage]; exact inferInstanceAs (Flat (inv P.tot.hom ≫ P.proj.left))
  have hs : Surjective (Spec.map (Spec.preimage s)) := by
    rw [Spec.map_preimage]; exact inferInstanceAs (Surjective (inv P.tot.hom ≫ P.proj.left))
  have h := ((RingHom.FaithfullyFlat.iff_flat_and_comap_surjective).2
    ⟨(HasRingHomProperty.Spec_iff (P := @Flat)).1 hf, hs.surj⟩).injective
  have h2 : (Spec.preimage s).hom DualNumber.eps * (Spec.preimage s).hom DualNumber.eps = 0 := by
    rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  have h3 : DualNumber.eps = (0 : DualNumber ℚ) :=
    h ((mul_self_eq_zero.1 h2).trans (map_zero _).symm)
  exact one_ne_zero ((DualNumber.snd_eps (R := ℚ)).symm.trans (congrArg TrivSqZeroExt.snd h3))

end AlgebraicGeometry.SchemeTorsorTests

end
