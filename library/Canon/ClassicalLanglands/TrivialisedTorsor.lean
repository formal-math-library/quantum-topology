/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.Torsor

/-!
# Torsors with a trivialisation along a map

For a group scheme `G` over `B` and a map `j : U ⟶ Y` of schemes over `B`, a trivialised torsor is
a torsor on `Y` together with a point of it over `U`, which is the same as a trivialisation of its
inverse image on `U`.  Their isomorphism classes pull back along commutative squares.

## Main definitions

* `AlgebraicGeometry.TrivialisedTorsor G j`: a torsor on `Y` trivialised along `j`.
* `AlgebraicGeometry.TrivialisedTorsor.Class G j`: isomorphism classes of these.
* `AlgebraicGeometry.TrivialisedTorsor.Class.pullback`: inverse image along a square.
* `AlgebraicGeometry.TrivialisedTorsor.Class.unit`: the class of the trivial torsor with its
  unit section.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace AlgebraicGeometry

variable {B : Scheme.{u}} (G : Over B) [GrpObj G]

/-- A torsor on `Y` with a trivialisation along `j : U ⟶ Y`, given by a lift of `j` to the total
space: such a lift is the same as an isomorphism of the inverse image on `U` with the trivial
torsor.

See more: zhu-intro-affine-grassmannians p.10 -/
structure TrivialisedTorsor {U Y : Over B} (j : U ⟶ Y) where
  /-- The torsor. -/
  torsor : SchemeTorsor G Y
  /-- The trivialisation, as a section over `U`. -/
  triv : U ⟶ torsor.tot
  triv_proj : triv ≫ torsor.proj = j := by cat_disch

attribute [reassoc (attr := simp)] TrivialisedTorsor.triv_proj

namespace TrivialisedTorsor

variable {G} {U Y U' Y' U'' Y'' : Over B} {j : U ⟶ Y} {j' : U' ⟶ Y'} {j'' : U'' ⟶ Y''}

/-- Two trivialised torsors are isomorphic when an isomorphism of torsors carries one
trivialisation to the other. -/
def setoid (G : Over B) [GrpObj G] (j : U ⟶ Y) : Setoid (TrivialisedTorsor G j) where
  r a b := ∃ e : a.torsor ≅ b.torsor, a.triv ≫ e.hom.hom = b.triv
  iseqv :=
    { refl := fun a => ⟨Iso.refl _, Category.comp_id _⟩
      symm := fun ⟨e, he⟩ => ⟨e.symm, by
        rw [← he, Category.assoc, Iso.symm_hom, ← SchemeTorsor.comp_hom, e.hom_inv_id,
          SchemeTorsor.id_hom, Category.comp_id]⟩
      trans := fun ⟨e, he⟩ ⟨f, hf⟩ => ⟨e ≪≫ f, by
        rw [Iso.trans_hom, SchemeTorsor.comp_hom, reassoc_of% he, hf]⟩ }

variable (G j) in
/-- The isomorphism classes of torsors with a trivialisation along `j`.

See more: zhu-intro-affine-grassmannians p.10
Convention: the set at one map `j`, which may be any map; at the punctured disc of `R` in the disc it gives the `R`-points of the affine Grassmannian, whose functor of `R` is `torsorGrassmannian`. -/
def Class : Type (u + 1) :=
  Quotient (setoid G j)

/-- The isomorphism class of a trivialised torsor. -/
def toClass (a : TrivialisedTorsor G j) : Class G j :=
  Quotient.mk _ a

theorem toClass_eq_iff {a b : TrivialisedTorsor G j} :
    a.toClass = b.toClass ↔ ∃ e : a.torsor ≅ b.torsor, a.triv ≫ e.hom.hom = b.triv :=
  Quotient.eq

theorem exists_toClass_eq (c : Class G j) : ∃ a : TrivialisedTorsor G j, a.toClass = c :=
  Quotient.exists_rep c

/-- The inverse image of a trivialised torsor along a commutative square. -/
abbrev pullback (a : TrivialisedTorsor G j) (f : Y' ⟶ Y) (g : U' ⟶ U) (w : g ≫ j = j' ≫ f) :
    TrivialisedTorsor G j' where
  torsor := a.torsor.pullback f
  triv := (a.torsor.isPullback_pullbackFst f).lift (g ≫ a.triv) j'
    (by rw [Category.assoc, a.triv_proj, w])
  triv_proj := IsPullback.lift_snd _ _ _ _

@[reassoc (attr := simp)]
theorem pullback_triv_fst (a : TrivialisedTorsor G j) (f : Y' ⟶ Y) (g : U' ⟶ U)
    (w : g ≫ j = j' ≫ f) :
    (a.pullback f g w).triv ≫ a.torsor.pullbackFst f = g ≫ a.triv :=
  IsPullback.lift_fst _ _ _ _

/-- An equivariant cartesian square compatible with the trivialisations exhibits an inverse
image. -/
theorem toClass_eq_pullback {a : TrivialisedTorsor G j} {b : TrivialisedTorsor G j'} {f : Y' ⟶ Y}
    {g : U' ⟶ U} (w : g ≫ j = j' ≫ f) (q : b.torsor.tot ⟶ a.torsor.tot)
    (hq : IsPullback q b.torsor.proj a.torsor.proj f)
    (ha : b.torsor.act ≫ q = lift (fst _ _ ≫ q) (snd _ _) ≫ a.torsor.act)
    (ht : b.triv ≫ q = g ≫ a.triv) :
    b.toClass = (a.pullback f g w).toClass := by
  refine toClass_eq_iff.2 ⟨SchemeTorsor.isoPullback q hq ha, ?_⟩
  apply (a.torsor.isPullback_pullbackFst f).hom_ext
  · exact (Category.assoc _ _ _).trans
      (((congrArg (b.triv ≫ ·) (SchemeTorsor.isoPullback_hom_fst q hq ha)).trans ht).trans
        (a.pullback_triv_fst f g w).symm)
  · exact (Category.assoc _ _ _).trans
      (((congrArg (b.triv ≫ ·) (SchemeTorsor.isoPullback q hq ha).hom.hom_proj).trans
        b.triv_proj).trans (a.pullback f g w).triv_proj.symm)

namespace Class

/-- The inverse image of an isomorphism class along a commutative square. -/
def pullback (c : Class G j) (f : Y' ⟶ Y) (g : U' ⟶ U) (w : g ≫ j = j' ≫ f) : Class G j' :=
  Quotient.liftOn c (fun a => (a.pullback f g w).toClass) fun a b ⟨e, he⟩ => by
    refine toClass_eq_iff.2 ⟨(SchemeTorsor.pullbackFunctor f).mapIso e, ?_⟩
    apply (b.torsor.isPullback_pullbackFst f).hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg ((a.pullback f g w).triv ≫ ·)
        (SchemeTorsor.pullbackMap_fst (f := f) e.hom)).trans ?_)
      exact ((a.pullback_triv_fst_assoc f g w e.hom.hom).trans (congrArg (g ≫ ·) he)).trans
        (b.pullback_triv_fst f g w).symm
    · exact (Category.assoc _ _ _).trans
        (((congrArg ((a.pullback f g w).triv ≫ ·)
            (SchemeTorsor.pullbackMap f e.hom).hom_proj).trans
          (a.pullback f g w).triv_proj).trans (b.pullback f g w).triv_proj.symm)

theorem pullback_toClass (a : TrivialisedTorsor G j) (f : Y' ⟶ Y) (g : U' ⟶ U)
    (w : g ≫ j = j' ≫ f) : a.toClass.pullback f g w = (a.pullback f g w).toClass :=
  rfl

theorem pullback_congr (c : Class G j) {f f' : Y' ⟶ Y} {g g' : U' ⟶ U} (hf : f = f') (hg : g = g')
    (w : g ≫ j = j' ≫ f) :
    c.pullback f g w = c.pullback f' g' (hf ▸ hg ▸ w) := by
  subst hf hg
  rfl

@[simp]
theorem pullback_id (c : Class G j) (w : 𝟙 U ≫ j = j ≫ 𝟙 Y) : c.pullback (𝟙 Y) (𝟙 U) w = c := by
  obtain ⟨a, rfl⟩ := exists_toClass_eq c
  exact (toClass_eq_pullback w (𝟙 _) (IsPullback.id_horiz _) (by simp) (by simp)).symm

theorem pullback_pullback (c : Class G j) (f : Y' ⟶ Y) (g : U' ⟶ U) (w : g ≫ j = j' ≫ f)
    (f' : Y'' ⟶ Y') (g' : U'' ⟶ U') (w' : g' ≫ j' = j'' ≫ f') :
    (c.pullback f g w).pullback f' g' w' = c.pullback (f' ≫ f) (g' ≫ g)
      (by rw [Category.assoc, w, reassoc_of% w']) := by
  obtain ⟨a, rfl⟩ := exists_toClass_eq c
  refine toClass_eq_pullback (a := a) (b := (a.pullback f g w).pullback f' g' w') _
    ((a.torsor.pullback f).pullbackFst f' ≫ a.torsor.pullbackFst f)
    (((a.torsor.pullback f).isPullback_pullbackFst f').paste_horiz
      (a.torsor.isPullback_pullbackFst f)) ?_ ?_
  · show ((a.torsor.pullback f).pullback f').act ≫ _ =
      lift (fst ((a.torsor.pullback f).pullback f').tot G ≫ _) (snd _ G) ≫ _
    rw [SchemeTorsor.act_pullbackFst_assoc, a.torsor.act_pullbackFst f, comp_lift_assoc]
    simp [Category.assoc]
  · refine ((a.pullback f g w).pullback_triv_fst_assoc f' g' w' _).trans ?_
    exact (congrArg (g' ≫ ·) (a.pullback_triv_fst f g w)).trans (Category.assoc _ _ _).symm

end Class

variable (G) (j) in
/-- The trivial torsor with the unit section over `U`. -/
abbrev trivial [Flat G.hom] [LocallyOfFinitePresentation G.hom] : TrivialisedTorsor G j where
  torsor := SchemeTorsor.trivial G Y
  triv := lift j 1
  triv_proj := lift_fst _ _

variable (G) (j) in
/-- The class of the trivial torsor with the unit section over `U`. -/
def Class.unit [Flat G.hom] [LocallyOfFinitePresentation G.hom] : Class G j :=
  (TrivialisedTorsor.trivial G j).toClass

theorem Class.pullback_trivial [Flat G.hom] [LocallyOfFinitePresentation G.hom] (f : Y' ⟶ Y)
    (g : U' ⟶ U) (w : g ≫ j = j' ≫ f) :
    (Class.unit G j).pullback f g w = Class.unit G j' := by
  refine (toClass_eq_pullback (a := TrivialisedTorsor.trivial G j)
    (b := TrivialisedTorsor.trivial G j') w (lift (fst Y' G ≫ f) (snd Y' G))
    (isPullback_map_fst f G) ?_ ?_).symm
  · have h : lift (fst (Y' ⊗ G) G ≫ fst Y' G)
        ((fst (Y' ⊗ G) G ≫ snd Y' G) * snd (Y' ⊗ G) G) ≫ lift (fst Y' G ≫ f) (snd Y' G) =
        lift (fst (Y' ⊗ G) G ≫ lift (fst Y' G ≫ f) (snd Y' G)) (snd (Y' ⊗ G) G) ≫
          lift (fst (Y ⊗ G) G ≫ fst Y G) ((fst (Y ⊗ G) G ≫ snd Y G) * snd (Y ⊗ G) G) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul]
    exact h
  · have h : lift j' 1 ≫ lift (fst Y' G ≫ f) (snd Y' G) = g ≫ lift j (1 : U ⟶ G) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [w, MonObj.comp_one]
    exact h

/-- A trivialisation that extends to a section over the whole base gives the trivial class. -/
theorem toClass_eq_trivial [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    (a : TrivialisedTorsor G j) (s : Y ⟶ a.torsor.tot) (hs : s ≫ a.torsor.proj = 𝟙 Y)
    (ht : j ≫ s = a.triv) : a.toClass = Class.unit G j := by
  let q : Y ⊗ G ⟶ a.torsor.tot := lift (fst Y G ≫ s) (snd Y G) ≫ a.torsor.act
  have hq : IsPullback q (fst Y G) a.torsor.proj (𝟙 Y) :=
    hs ▸ (isPullback_map_fst s G).paste_horiz a.torsor.isPullback
  rw [← a.toClass.pullback_id (by simp)]
  refine (toClass_eq_pullback (a := a) (b := TrivialisedTorsor.trivial G j) (by simp) q hq ?_
    ?_).symm
  · have h : lift (fst (Y ⊗ G) G ≫ fst Y G) ((fst (Y ⊗ G) G ≫ snd Y G) * snd (Y ⊗ G) G) ≫ q =
        lift (fst (Y ⊗ G) G ≫ q) (snd (Y ⊗ G) G) ≫ a.torsor.act := by
      simp only [q, comp_lift_assoc, lift_fst_assoc, lift_snd]
      rw [a.torsor.action.act_mul]
      simp
    exact h
  · have h : lift j (1 : U ⟶ G) ≫ q = 𝟙 U ≫ a.triv := by
      simp only [q, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.id_comp]
      rw [a.torsor.action.act_one_point, ht]
    exact h

end TrivialisedTorsor

end AlgebraicGeometry
