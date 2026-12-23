/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.TrivialisedTorsor
import Canon.Lemmas.AffineGrassmannian.MultiplicativeGroup
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.LaurentSeries

/-!
# Tests for trivialised torsors

Two trivialisations of the trivial torsor along `j : U ⟶ Y` give the same class exactly when they
differ by a point of `G` on all of `Y`, so the classes on torsors with a section are the cosets
`G(U)/G(Y)`.  There is one class when `j` is the identity, and for `G = 𝔾_m` there are several for
`𝔾_m ⟶ Spec ℚ` and for the punctured disc in the disc.  Lifts of `j` are the same as
trivialisations of the inverse image on `U`, and classes pull back by composing the
trivialisation.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace AlgebraicGeometry.TrivialisedTorsorTests

section General

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] {U Y U' Y' : Over B} {j : U ⟶ Y} {j' : U' ⟶ Y'}

/-- The trivial torsor with the trivialisation `g`. -/
abbrev twisted (j : U ⟶ Y) (g : U ⟶ G) : TrivialisedTorsor G j where
  torsor := SchemeTorsor.trivial G Y
  triv := lift j g
  triv_proj := lift_fst _ _

/-- The trivialisation `g` of the trivial torsor gives the trivial class exactly when `g` extends
to the whole base. -/
theorem twisted_eq_trivial_iff (g : U ⟶ G) :
    (twisted j g).toClass = TrivialisedTorsor.Class.unit G j ↔ ∃ h : Y ⟶ G, j ≫ h = g := by
  refine ⟨fun h => ?_, fun ⟨h, hh⟩ => ?_⟩
  · obtain ⟨e, he⟩ := TrivialisedTorsor.toClass_eq_iff.1 h.symm
    refine ⟨lift (𝟙 Y) (1 : Y ⟶ G) ≫ (e.hom.hom : Y ⊗ G ⟶ Y ⊗ G) ≫ snd Y G, ?_⟩
    have h1 : lift j (1 : U ⟶ G) ≫ (e.hom.hom : Y ⊗ G ⟶ Y ⊗ G) = lift j g := he
    have h2 : j ≫ lift (𝟙 Y) (1 : Y ⟶ G) = lift j (1 : U ⟶ G) := by
      rw [comp_lift, Category.comp_id, MonObj.comp_one]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h2).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd Y G) h1).trans (lift_snd _ _))))
  · refine TrivialisedTorsor.toClass_eq_trivial _ (lift (𝟙 Y) h : Y ⟶ Y ⊗ G) (lift_fst _ _) ?_
    show j ≫ lift (𝟙 Y) h = lift j g
    rw [comp_lift, Category.comp_id, hh]

/-- A point of `G` over `U` trivialises the trivial torsor as the unit does exactly when it
extends to all of `Y`. -/
theorem trivialisation_eq_unit_iff (g : U ⟶ G) :
    (⟨SchemeTorsor.trivial G Y, lift j g, lift_fst _ _⟩ : TrivialisedTorsor G j).toClass =
      TrivialisedTorsor.Class.unit G j ↔ ∃ h : Y ⟶ G, j ≫ h = g :=
  twisted_eq_trivial_iff g

/-- A torsor trivialised over its whole base is the trivial one. -/
theorem class_id_eq_trivial (c : TrivialisedTorsor.Class G (𝟙 Y)) :
    c = TrivialisedTorsor.Class.unit G (𝟙 Y) := by
  obtain ⟨a, rfl⟩ := TrivialisedTorsor.exists_toClass_eq c
  exact a.toClass_eq_trivial a.triv a.triv_proj (Category.id_comp _)

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- Isomorphic trivialised torsors have the same class. -/
theorem toClass_congr (a : TrivialisedTorsor G j) {P : SchemeTorsor G Y} (e : a.torsor ≅ P) :
    a.toClass = (TrivialisedTorsor.toClass
      ⟨P, a.triv ≫ e.hom.hom, by rw [Category.assoc, SchemeTorsor.Hom.hom_proj, a.triv_proj]⟩) :=
  TrivialisedTorsor.toClass_eq_iff.2 ⟨e, rfl⟩

/-- The unit trivialisation is the twist by the unit. -/
theorem trivial_eq_twisted_one :
    TrivialisedTorsor.Class.unit G j = (twisted j (1 : U ⟶ G)).toClass :=
  ((twisted_eq_trivial_iff 1).2 ⟨1, MonObj.comp_one _⟩).symm

/-- The inverse image of the twist by `g` is the twist by the composite. -/
theorem pullback_twisted (g : U ⟶ G) (f : Y' ⟶ Y) (v : U' ⟶ U) (w : v ≫ j = j' ≫ f) :
    (twisted j g).toClass.pullback f v w = (twisted j' (v ≫ g)).toClass := by
  refine (TrivialisedTorsor.toClass_eq_pullback (a := twisted j g) (b := twisted j' (v ≫ g)) w
    (lift (fst Y' G ≫ f) (snd Y' G)) (isPullback_map_fst f G) ?_ ?_).symm
  · have h : lift (fst (Y' ⊗ G) G ≫ fst Y' G)
        ((fst (Y' ⊗ G) G ≫ snd Y' G) * snd (Y' ⊗ G) G) ≫ lift (fst Y' G ≫ f) (snd Y' G) =
        lift (fst (Y' ⊗ G) G ≫ lift (fst Y' G ≫ f) (snd Y' G)) (snd (Y' ⊗ G) G) ≫
          lift (fst (Y ⊗ G) G ≫ fst Y G) ((fst (Y ⊗ G) G ≫ snd Y G) * snd (Y ⊗ G) G) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul]
    exact h
  · have h : lift j' (v ≫ g) ≫ lift (fst Y' G ≫ f) (snd Y' G) = v ≫ lift j g := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [w]
    exact h

/-- The inverse image of the trivial class is trivial. -/
theorem pullback_trivial_class (f : Y' ⟶ Y) (v : U' ⟶ U) (w : v ≫ j = j' ≫ f) :
    (TrivialisedTorsor.Class.unit G j).pullback f v w =
      TrivialisedTorsor.Class.unit G j' :=
  TrivialisedTorsor.Class.pullback_trivial f v w

/-- A point of the trivial torsor moved by a point of `G`. -/
theorem lift_act {T : Over B} (y : T ⟶ Y) (x g : T ⟶ G) :
    lift (lift y x : T ⟶ Y ⊗ G) g ≫ (SchemeTorsor.trivial G Y).act = lift y (x * g) := by
  show lift (lift y x) g ≫
      lift (fst (Y ⊗ G) G ≫ fst Y G) ((fst (Y ⊗ G) G ≫ snd Y G) * snd (Y ⊗ G) G) = _
  apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul]

/-- Two trivialisations of the trivial torsor give the same class exactly when they differ by a
point of `G` on the whole base: the classes with trivial torsor are the cosets `G(U)/G(Y)`. -/
theorem twisted_eq_twisted_iff (g g' : U ⟶ G) :
    (twisted j g).toClass = (twisted j g').toClass ↔ ∃ h : Y ⟶ G, g' = (j ≫ h) * g := by
  refine ⟨fun hc => ?_, fun ⟨h, hh⟩ => ?_⟩
  · obtain ⟨e, he⟩ := TrivialisedTorsor.toClass_eq_iff.1 hc
    let E : Y ⊗ G ⟶ Y ⊗ G := e.hom.hom
    refine ⟨lift (𝟙 Y) (1 : Y ⟶ G) ≫ E ≫ snd Y G, ?_⟩
    have hsect : lift (𝟙 Y) (1 : Y ⟶ G) ≫ E =
        lift (𝟙 Y) (lift (𝟙 Y) (1 : Y ⟶ G) ≫ E ≫ snd Y G) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, Category.assoc]
        exact (congrArg (_ ≫ ·) e.hom.hom_proj).trans (lift_fst _ _)
      · rw [lift_snd, Category.assoc]
    let A : (Y ⊗ G) ⊗ G ⟶ Y ⊗ G := (SchemeTorsor.trivial G Y).act
    have hA : ∀ x g : U ⟶ G, lift (lift j x) g ≫ A = lift j (x * g) := lift_act j
    have hEA : A ≫ E = lift (fst (Y ⊗ G) G ≫ E) (snd (Y ⊗ G) G) ≫ A := e.hom.act_hom
    have hact := congrArg (lift (lift j (1 : U ⟶ G)) g ≫ ·) hEA
    simp only [comp_lift_assoc, lift_fst_assoc, lift_snd] at hact
    rw [← Category.assoc, hA, one_mul] at hact
    have hj : lift j (1 : U ⟶ G) ≫ E =
        lift j (j ≫ lift (𝟙 Y) (1 : Y ⟶ G) ≫ E ≫ snd Y G) := by
      have h0 : j ≫ lift (𝟙 Y) (1 : Y ⟶ G) = lift j (1 : U ⟶ G) := by
        rw [comp_lift, Category.comp_id, MonObj.comp_one]
      rw [← h0, Category.assoc, hsect, comp_lift, Category.comp_id]
    have hg : lift j g ≫ E = lift j g' := he
    rw [hj, hA, hg] at hact
    simpa using congrArg (· ≫ snd Y G) hact
  · subst hh
    let q : Y ⊗ G ⟶ Y ⊗ G := lift (fst Y G) ((fst Y G ≫ h) * snd Y G)
    let e : Y ⊗ G ≅ Y ⊗ G :=
      { hom := q
        inv := lift (fst Y G) ((fst Y G ≫ h)⁻¹ * snd Y G)
        hom_inv_id := by
          apply CartesianMonoidalCategory.hom_ext <;>
            simp [q, MonObj.comp_mul, GrpObj.comp_inv]
        inv_hom_id := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [q, MonObj.comp_mul] }
    refine TrivialisedTorsor.toClass_eq_iff.2
      ⟨SchemeTorsor.isoMk (P := SchemeTorsor.trivial G Y) (Q := SchemeTorsor.trivial G Y) e
        (lift_fst _ _) ?_, ?_⟩
    · show lift (fst (Y ⊗ G) G ≫ fst Y G) ((fst (Y ⊗ G) G ≫ snd Y G) * snd (Y ⊗ G) G) ≫ q =
        lift (fst (Y ⊗ G) G ≫ q) (snd (Y ⊗ G) G) ≫
          lift (fst (Y ⊗ G) G ≫ fst Y G) ((fst (Y ⊗ G) G ≫ snd Y G) * snd (Y ⊗ G) G)
      apply CartesianMonoidalCategory.hom_ext <;> simp [q, MonObj.comp_mul, mul_assoc]
    · show lift j g ≫ q = lift j ((j ≫ h) * g)
      apply CartesianMonoidalCategory.hom_ext <;> simp [q, MonObj.comp_mul]

/-- On a torsor with a section over the base every trivialisation is a twist of the unit one. -/
theorem exists_twisted_eq (a : TrivialisedTorsor G j) (s : Y ⟶ a.torsor.tot)
    (hs : s ≫ a.torsor.proj = 𝟙 Y) : ∃ g : U ⟶ G, a.toClass = (twisted j g).toClass := by
  let q : Y ⊗ G ⟶ a.torsor.tot := lift (fst Y G ≫ s) (snd Y G) ≫ a.torsor.act
  have hq : IsPullback q (fst Y G) a.torsor.proj (𝟙 Y) :=
    hs ▸ (isPullback_map_fst s G).paste_horiz a.torsor.isPullback
  let v : U ⟶ Y ⊗ G := hq.lift a.triv j (by rw [a.triv_proj, Category.comp_id])
  refine ⟨v ≫ snd Y G, ?_⟩
  have hv : lift j (v ≫ snd Y G) = v := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]
      exact (hq.lift_snd _ _ _).symm
    · rw [lift_snd]
  rw [← a.toClass.pullback_id (by simp)]
  refine (TrivialisedTorsor.toClass_eq_pullback (a := a) (b := twisted j (v ≫ snd Y G))
    (by simp) q hq ?_ ?_).symm
  · show lift (fst (Y ⊗ G) G ≫ fst Y G) ((fst (Y ⊗ G) G ≫ snd Y G) * snd (Y ⊗ G) G) ≫ q =
      lift (fst (Y ⊗ G) G ≫ q) (snd (Y ⊗ G) G) ≫ a.torsor.act
    simp only [q, comp_lift_assoc, lift_fst_assoc, lift_snd]
    rw [a.torsor.action.act_mul]
    simp
  · show lift j (v ≫ snd Y G) ≫ q = 𝟙 U ≫ a.triv
    rw [hv, Category.id_comp]
    exact hq.lift_fst _ _ _

/-- A lift of `j` to the total space is the same as a trivialisation of the inverse image of the
torsor on `U`, that is, an isomorphism of it with the trivial torsor. -/
def liftEquivIso (P : SchemeTorsor G Y) :
    {t : U ⟶ P.tot // t ≫ P.proj = j} ≃ (SchemeTorsor.trivial G U ≅ P.pullback j) where
  toFun t := SchemeTorsor.isoPullback (P := P) (f := j) (Q := SchemeTorsor.trivial G U)
    (lift (fst U G ≫ t.1) (snd U G) ≫ P.act)
    ((congrArg (fun v => IsPullback (lift (fst U G ≫ t.1) (snd U G) ≫ P.act) (fst U G) P.proj v)
      t.2).mp ((isPullback_map_fst t.1 G).paste_horiz P.isPullback)) (by
      show lift (fst (U ⊗ G) G ≫ fst U G) ((fst (U ⊗ G) G ≫ snd U G) * snd (U ⊗ G) G) ≫
          lift (fst U G ≫ t.1) (snd U G) ≫ P.act =
        lift (fst (U ⊗ G) G ≫ lift (fst U G ≫ t.1) (snd U G) ≫ P.act) (snd (U ⊗ G) G) ≫ P.act
      simp only [comp_lift_assoc, lift_fst_assoc, lift_snd]
      rw [P.action.act_mul]
      simp)
  invFun e := ⟨lift (𝟙 U) (1 : U ⟶ G) ≫ (show U ⊗ G ⟶ (P.pullback j).tot from e.hom.hom) ≫
      P.pullbackFst j, by
    let E : U ⊗ G ⟶ (P.pullback j).tot := e.hom.hom
    have h : E ≫ (P.pullback j).proj = fst U G := e.hom.hom_proj
    show (lift (𝟙 U) (1 : U ⟶ G) ≫ E ≫ P.pullbackFst j) ≫ P.proj = j
    simp only [Category.assoc, SchemeTorsor.pullbackFst_proj, reassoc_of% h, lift_fst_assoc,
      Category.id_comp]⟩
  left_inv t := by
    refine Subtype.ext ((congrArg (lift (𝟙 U) (1 : U ⟶ G) ≫ ·)
      (SchemeTorsor.isoPullback_hom_fst _ _ _)).trans ?_)
    show lift (𝟙 U) (1 : U ⟶ G) ≫ lift (fst U G ≫ t.1) (snd U G) ≫ P.act = t.1
    rw [comp_lift_assoc, lift_fst_assoc, lift_snd, Category.id_comp, P.action.act_one_point]
  right_inv e := by
    refine Iso.ext (SchemeTorsor.Hom.ext ((P.isPullback_pullbackFst j).hom_ext ?_ ?_))
    · refine (SchemeTorsor.isoPullback_hom_fst _ _ _).trans ?_
      let A : (U ⊗ G) ⊗ G ⟶ U ⊗ G := (SchemeTorsor.trivial G U).act
      let E : U ⊗ G ⟶ (P.pullback j).tot := e.hom.hom
      let L : U ⊗ G ⟶ (U ⊗ G) ⊗ G := lift (fst U G ≫ lift (𝟙 U) (1 : U ⟶ G)) (snd U G)
      have h1 : L ≫ A = 𝟙 (U ⊗ G) := by
        show L ≫ lift (fst (U ⊗ G) G ≫ fst U G) ((fst (U ⊗ G) G ≫ snd U G) * snd (U ⊗ G) G) = _
        apply CartesianMonoidalCategory.hom_ext <;> simp [L, MonObj.comp_mul]
      have hEA : A ≫ E = lift (fst (U ⊗ G) G ≫ E) (snd (U ⊗ G) G) ≫ (P.pullback j).act :=
        e.hom.act_hom
      have h2 := congrArg (fun z => L ≫ z ≫ P.pullbackFst j) hEA
      simp only [Category.assoc, SchemeTorsor.act_pullbackFst] at h2
      rw [reassoc_of% h1] at h2
      refine Eq.trans ?_ h2.symm
      show lift (fst U G ≫ lift (𝟙 U) (1 : U ⟶ G) ≫ E ≫ P.pullbackFst j) (snd U G) ≫ P.act = _
      simp only [L, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc]
    · exact (SchemeTorsor.Hom.hom_proj _).trans (SchemeTorsor.Hom.hom_proj _).symm

/-- Each lift `t` of `j` comes from exactly one trivialisation of the inverse image on `U`, the one
that carries the unit section to `t`; so the lifts are the source's trivialisations. -/
theorem existsUnique_iso_of_lift (P : SchemeTorsor G Y) (t : U ⟶ P.tot) (ht : t ≫ P.proj = j) :
    ∃! e : SchemeTorsor.trivial G U ≅ P.pullback j,
      lift (𝟙 U) (1 : U ⟶ G) ≫ e.hom.hom ≫ P.pullbackFst j = t :=
  ⟨liftEquivIso P ⟨t, ht⟩, congrArg Subtype.val ((liftEquivIso P).symm_apply_apply ⟨t, ht⟩),
    fun e he => ((Equiv.eq_symm_apply _).1 (Subtype.ext he.symm :
      (⟨t, ht⟩ : {t : U ⟶ P.tot // t ≫ P.proj = j}) = (liftEquivIso P).symm e)).symm⟩

end General

section MultiplicativeGroup

/-- The multiplicative group over `ℚ`. -/
abbrev gm : Over (Spec (CommRingCat.of ℚ)) :=
  (Spec (CommRingCat.of (LaurentPolynomial ℚ))).asOver (Spec (CommRingCat.of ℚ))

instance : LocallyOfFinitePresentation gm.hom :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
    (RingHom.finitePresentation_algebraMap.2
      (Algebra.FinitePresentation.of_finiteType.1 inferInstance))

/-- The point of `𝔾_m` with coordinate `u`. -/
def gmPoint (u : ℚˣ) : 𝟙_ (Over (Spec (CommRingCat.of ℚ))) ⟶ gm :=
  Over.homMk (Spec.map (CommRingCat.ofHom
    (AddMonoidAlgebra.lift ℚ ℚ ℤ ((Units.coeHom ℚ).comp (zpowersHom ℚˣ u))).toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_id]
    congr 1
    exact CommRingCat.hom_ext (Subsingleton.elim _ _))

theorem gmPoint_one_ne_neg_one : gmPoint 1 ≠ gmPoint (-1) := fun h => by
  have h1 : (AddMonoidAlgebra.lift ℚ ℚ ℤ ((Units.coeHom ℚ).comp (zpowersHom ℚˣ 1))).toRingHom =
      (AddMonoidAlgebra.lift ℚ ℚ ℤ ((Units.coeHom ℚ).comp (zpowersHom ℚˣ (-1)))).toRingHom :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective (congrArg CommaMorphism.left h))
  have h2 := congrArg (fun φ => φ (LaurentPolynomial.T 1)) h1
  unfold LaurentPolynomial.T at h2
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AddMonoidAlgebra.lift_single, one_smul,
    MonoidHom.comp_apply, zpowersHom_apply, Units.coeHom_apply, toAdd_ofAdd, zpow_one] at h2
  norm_num at h2

/-- Over `U = 𝔾_m ⟶ Spec ℚ` the identity of `𝔾_m` trivialises the trivial torsor in a second
way: the trivialisation is part of a class, and classes are not just isomorphism classes of
torsors. -/
theorem twisted_id_ne_trivial :
    (twisted (toUnit gm) (𝟙 gm)).toClass ≠
      TrivialisedTorsor.Class.unit gm (toUnit gm) := fun h => by
  obtain ⟨g, hg⟩ := (twisted_eq_trivial_iff _).1 h
  have key (u : ℚˣ) : gmPoint u = g := by
    have h1 := gmPoint u ≫= hg
    rw [Category.comp_id, ← Category.assoc, toUnit_unique (gmPoint u ≫ toUnit gm) (𝟙 _),
      Category.id_comp] at h1
    exact h1.symm
  exact gmPoint_one_ne_neg_one ((key 1).trans (key (-1)).symm)

/-- Over `U = 𝔾_m ⟶ Spec ℚ` some class is not trivial. -/
theorem exists_class_ne_trivial :
    ∃ c : TrivialisedTorsor.Class gm (toUnit gm),
      c ≠ TrivialisedTorsor.Class.unit gm (toUnit gm) :=
  ⟨_, twisted_id_ne_trivial⟩

/-- The punctured disc `Spec ℚ((t))`. -/
abbrev puncturedDisc : Over (Spec (CommRingCat.of ℚ)) :=
  (Spec (CommRingCat.of (LaurentSeries ℚ))).asOver (Spec (CommRingCat.of ℚ))

/-- The disc `Spec ℚ[[t]]`. -/
abbrev disc : Over (Spec (CommRingCat.of ℚ)) :=
  (Spec (CommRingCat.of (PowerSeries ℚ))).asOver (Spec (CommRingCat.of ℚ))

/-- The inclusion of the punctured disc. -/
def toDisc : puncturedDisc ⟶ disc :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries ℚ) (LaurentSeries ℚ)))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (Subsingleton.elim _ _)))

/-- The coordinate `t` as a unit of `ℚ((t))`. -/
def coordinateUnit : (LaurentSeries ℚ)ˣ :=
  Units.mk0 (algebraMap (PowerSeries ℚ) (LaurentSeries ℚ) PowerSeries.X) fun h =>
    PowerSeries.X_ne_zero (IsFractionRing.injective (PowerSeries ℚ) (LaurentSeries ℚ)
      (h.trans (map_zero _).symm))

/-- The coordinate as a point of `𝔾_m` over the punctured disc. -/
def coordinatePoint : puncturedDisc ⟶ gm :=
  Over.homMk (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.lift ℚ (LaurentSeries ℚ) ℤ
    ((Units.coeHom _).comp (zpowersHom _ coordinateUnit))).toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (Subsingleton.elim _ _)))

/-- On the disc the trivialisation by `t` off the centre is a class other than the trivial one. -/
theorem twisted_coordinate_ne_trivial :
    (twisted toDisc coordinatePoint).toClass ≠
      TrivialisedTorsor.Class.unit gm toDisc := fun h => by
  obtain ⟨g, hg⟩ := (twisted_eq_trivial_iff _).1 h
  have h1 := congrArg CommaMorphism.left hg
  let φ : CommRingCat.of (LaurentPolynomial ℚ) ⟶ CommRingCat.of (PowerSeries ℚ) :=
    Spec.preimage g.left
  have h2 : φ ≫ CommRingCat.ofHom (algebraMap (PowerSeries ℚ) (LaurentSeries ℚ)) =
      CommRingCat.ofHom (AddMonoidAlgebra.lift ℚ (LaurentSeries ℚ) ℤ
        ((Units.coeHom _).comp (zpowersHom _ coordinateUnit))).toRingHom := by
    refine Spec.map_injective ((Spec.map_comp _ _).trans ?_)
    exact (congrArg (_ ≫ ·) (Spec.map_preimage g.left)).trans h1
  have h3 := congrArg (fun r => r.hom (LaurentPolynomial.T 1)) h2
  have hX : φ.hom (LaurentPolynomial.T 1) = PowerSeries.X := by
    refine IsFractionRing.injective (PowerSeries ℚ) (LaurentSeries ℚ) (h3.trans ?_)
    show AddMonoidAlgebra.lift ℚ (LaurentSeries ℚ) ℤ
      ((Units.coeHom _).comp (zpowersHom _ coordinateUnit)) (LaurentPolynomial.T 1) =
        ((coordinateUnit : (LaurentSeries ℚ)ˣ) : LaurentSeries ℚ)
    unfold LaurentPolynomial.T
    rw [AddMonoidAlgebra.lift_single]
    simp only [MonoidHom.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one, Units.coeHom_apply]
    rw [Algebra.smul_def, map_one, one_mul]
  have hu := (LaurentPolynomial.isUnit_T (R := ℚ) 1).map φ.hom
  rw [hX] at hu
  simpa using PowerSeries.isUnit_iff_constantCoeff.1 hu

end MultiplicativeGroup

end AlgebraicGeometry.TrivialisedTorsorTests

end
