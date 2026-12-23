/-
The homomorphism from the Moore model to the oriented bordism bicategory.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.EmbedEssSurj
import Canon.Bridge.Proofs.Bord2.Geometry.GlueAssoc
import Canon.Bridge.Proofs.Bord2.Geometry.MarkedSlab
import Canon.Lemmas.Bicategory.UnitLawsFromAssociator
import Canon.Bordism.CobBicat

/-!
# From Moore bordisms to collared bordisms

Signed points go to oriented 0-manifolds, Moore bordisms to their slabs and 2-cells to the classes
of their squares.  This is a homomorphism of bicategories into the bicategory of collared
bordisms: a standard seam compares the slab of a composite with the gluing of the slabs, and the
slab of an identity is isomorphic to the cylinder.

## Main definitions

* `Bridge.Bord2.slabCompDiffeo M N`, `Bridge.Bord2.slabIdDiffeo X`: the comparisons.
* `Bridge.Bord2.orientedSlabFunctor`: the homomorphism.

## Main results

* `Bridge.Bord2.exists_standardSeam_slabCompDiffeo`: the comparison respects both pieces.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory

noncomputable section

namespace Bridge.Bord2

open Canon BordismB BordismB.TwoBordism Oriented

variable {X Y Z W : BordismPoints ℤˣ}

/-- The slab of a composite is isomorphic to the gluing of the slabs. -/
theorem exists_slabCompDiffeo (M : MooreBordism X Y) (N : MooreBordism Y Z) :
    ∃ (p : CollarDiffeo (orientedSlab (M.comp N)) (glue (orientedSlab M) (orientedSlab N)))
      (a b : ℝ → ℝ) (h : IsStandardSeam M N a b),
      (∀ z, p (h.left.map z) = glueL (orientedSlab M) (orientedSlab N) z) ∧
        ∀ z, p (h.right.map z) = glueR (orientedSlab M) (orientedSlab N) z := by
  obtain ⟨a, b, h⟩ := exists_isStandardSeam (M := M) (N := N)
  obtain ⟨p, h₁, h₂⟩ := (h.left.isGluing_orientedSlab h.right h.isGluing).exists_collarDiffeo
    (isGluing_glueL_glueR _ _) (CollarDiffeo.refl _) (CollarDiffeo.refl _)
  exact ⟨p, a, b, h, h₁, h₂⟩

/-- The isomorphism from the slab of a composite onto the gluing of the slabs. -/
def slabCompDiffeo (M : MooreBordism X Y) (N : MooreBordism Y Z) :
    CollarDiffeo (orientedSlab (M.comp N)) (glue (orientedSlab M) (orientedSlab N)) :=
  (exists_slabCompDiffeo M N).choose

/-- The comparison carries the pieces of a standard seam to the pieces of the gluing. -/
theorem exists_standardSeam_slabCompDiffeo (M : MooreBordism X Y) (N : MooreBordism Y Z) :
    ∃ (a b : ℝ → ℝ) (h : IsStandardSeam M N a b),
      (∀ z, slabCompDiffeo M N (h.left.map z) = glueL (orientedSlab M) (orientedSlab N) z) ∧
        ∀ z, slabCompDiffeo M N (h.right.map z) = glueR (orientedSlab M) (orientedSlab N) z :=
  (exists_slabCompDiffeo M N).choose_spec

/-- The class of a horizontal composite is the horizontal composite of the classes, conjugated by
the comparisons of the composites. -/
theorem orientedSquareClass_hcomp_slabCompDiffeo {M M' : MooreBordism X Y}
    {N N' : MooreBordism Y Z} (x : TwoCell M M') (y : TwoCell N N') :
    orientedSquareClass (x.hcomp y) = Class.vcomp (Class.ofDiffeo (slabCompDiffeo M N))
      (Class.vcomp (Class.hglue (orientedSquareClass x) (orientedSquareClass y))
        (Class.ofDiffeo (slabCompDiffeo M' N').symm)) := by
  obtain ⟨a₁, a₂, hA, hA₁, hA₂⟩ := exists_standardSeam_slabCompDiffeo M N
  obtain ⟨b₁, b₂, hB, hB₁, hB₂⟩ := exists_standardSeam_slabCompDiffeo M' N'
  have e := Class.hcomp_comm_ofDiffeo (hA.left.isGluing_orientedSlab hA.right hA.isGluing)
    (hB.left.isGluing_orientedSlab hB.right hB.isGluing) (isGluing_glueL_glueR _ _)
    (isGluing_glueL_glueR _ _) (slabCompDiffeo M N) hA₁ hA₂ (slabCompDiffeo M' N') hB₁ hB₂
    (orientedSquareClass x) (orientedSquareClass y)
  rw [← orientedSquareClass_hcomp hA hB x y] at e
  rw [← Class.vcomp_assoc, Class.hglue, ← e, Class.vcomp_assoc, Class.vcomp_ofDiffeo_symm,
    Class.vcomp_id]

/-- The class of a left whiskering. -/
theorem orientedSquareClass_whiskerLeft (M : X ⟶ Y) {N N' : Y ⟶ Z} (η : N ⟶ N') :
    orientedSquareClass (M ◁ η) = Class.vcomp (Class.ofDiffeo (slabCompDiffeo M N))
      (Class.vcomp (Class.hglue (Class.id (orientedSlab M)) (orientedSquareClass η))
        (Class.ofDiffeo (slabCompDiffeo M N').symm)) :=
  (orientedSquareClass_hcomp_slabCompDiffeo (TwoCell.mk (Canon.TwoBordism.id M)) η).trans
    (by rw [orientedSquareClass_id])

/-- The class of a right whiskering. -/
theorem orientedSquareClass_whiskerRight {M M' : X ⟶ Y} (η : M ⟶ M') (N : Y ⟶ Z) :
    orientedSquareClass (η ▷ N) = Class.vcomp (Class.ofDiffeo (slabCompDiffeo M N))
      (Class.vcomp (Class.hglue (orientedSquareClass η) (Class.id (orientedSlab N)))
        (Class.ofDiffeo (slabCompDiffeo M' N).symm)) :=
  (orientedSquareClass_hcomp_slabCompDiffeo η (TwoCell.mk (Canon.TwoBordism.id N))).trans
    (by rw [orientedSquareClass_id])

/-- The class of an identification of Moore bordisms is that of a mapping cylinder. -/
theorem exists_ofDiffeo_eqToHom {M N : X ⟶ Y} (h : M = N) :
    ∃ p : CollarDiffeo (orientedSlab M) (orientedSlab N),
      orientedSquareClass (eqToHom h) = Class.ofDiffeo p := by
  subst h
  exact ⟨CollarDiffeo.refl _, (orientedSquareClass_id M).trans (Class.ofDiffeo_refl _).symm⟩

/-- The slab of an identity is isomorphic to the cylinder. -/
theorem exists_slabIdDiffeo (X : BordismPoints ℤˣ) :
    Nonempty (CollarDiffeo (orientedSlab (MooreBordism.id X)) (cylinder (orientedPoints X))) := by
  obtain ⟨K, ⟨ψ⟩⟩ := nonempty_collarDiffeo_orientedSlab (cylinder (orientedPoints X))
  obtain ⟨q, -⟩ := exists_ofDiffeo_eqToHom (M := K.comp (MooreBordism.id X)) (N := K)
    (MooreBordism.comp_id K)
  exact ⟨((leftUnitDiffeo (orientedSlab (MooreBordism.id X)) 1 one_pos).symm.trans
    ((glueDiffeo ψ (CollarDiffeo.refl _)).trans
      ((slabCompDiffeo K (MooreBordism.id X)).symm.trans q))).trans ψ.symm⟩

/-- The isomorphism from the slab of an identity onto the cylinder. -/
def slabIdDiffeo (X : BordismPoints ℤˣ) :
    CollarDiffeo (orientedSlab (MooreBordism.id X)) (cylinder (orientedPoints X)) :=
  (exists_slabIdDiffeo X).some

/-- A point followed through five isomorphisms. -/
theorem trans_five {A B C D E F : BordismB (orientedPoints X) (orientedPoints Y)}
    (p : CollarDiffeo A B) (q : CollarDiffeo B C) (r : CollarDiffeo C D) (s : CollarDiffeo D E)
    (t : CollarDiffeo E F) {a : A.carrier} {b : B.carrier} {c : C.carrier} {d : D.carrier}
    {e : E.carrier} {f : F.carrier} (hp : p a = b) (hq : q b = c) (hr : r c = d) (hs : s d = e)
    (ht : t e = f) : p.trans (q.trans (r.trans (s.trans t))) a = f := by
  simp [hp, hq, hr, hs, ht]

/-- The class of the associator of the Moore model is the associator conjugated by the
comparisons. -/
theorem orientedSquareClass_associator (M : X ⟶ Y) (N : Y ⟶ Z) (P : Z ⟶ W) :
    orientedSquareClass (α_ M N P).hom =
      Class.vcomp (Class.ofDiffeo (slabCompDiffeo (M.comp N) P))
        (Class.vcomp (Class.hglue (Class.ofDiffeo (slabCompDiffeo M N)) (Class.id (orientedSlab P)))
          (Class.vcomp (Class.ofDiffeo
              (assocDiffeo (orientedSlab M) (orientedSlab N) (orientedSlab P)))
            (Class.vcomp
              (Class.hglue (Class.id (orientedSlab M)) (Class.ofDiffeo (slabCompDiffeo N P).symm))
              (Class.ofDiffeo (slabCompDiffeo M (N.comp P)).symm)))) := by
  obtain ⟨a, b, hab, hab₁, hab₂⟩ := exists_standardSeam_slabCompDiffeo M N
  obtain ⟨a', b', hab', hab₁', hab₂'⟩ := exists_standardSeam_slabCompDiffeo N P
  obtain ⟨c, d, hcd, hcd₁, hcd₂⟩ := exists_standardSeam_slabCompDiffeo (M.comp N) P
  obtain ⟨c', d', hcd', hcd₁', hcd₂'⟩ := exists_standardSeam_slabCompDiffeo M (N.comp P)
  obtain ⟨ψ, hψ₁, hψ₂, hψ₃, hψ⟩ := hab.exists_orientedAssoc hab' hcd hcd'
  refine hψ.symm.trans ?_
  rw [← Class.ofDiffeo_refl (orientedSlab P), ← Class.ofDiffeo_refl (orientedSlab M),
    Class.hglue_ofDiffeo, Class.hglue_ofDiffeo, Class.vcomp_ofDiffeo, Class.vcomp_ofDiffeo,
    Class.vcomp_ofDiffeo, Class.vcomp_ofDiffeo]
  refine congrArg Class.ofDiffeo (CollarDiffeo.ext fun x => ?_)
  -- follow each of the three pieces through the five isomorphisms
  rcases (hcd.left.isGluing_orientedSlab hcd.right hcd.isGluing).exists_eq x with
    ⟨w, rfl⟩ | ⟨z, rfl⟩
  · rcases (hab.left.isGluing_orientedSlab hab.right hab.isGluing).exists_eq w with
      ⟨z, rfl⟩ | ⟨z, rfl⟩
    · refine (hψ₁ z).trans (Eq.symm (trans_five _ _ _ _ _ (hcd₁ _) ((glueDiffeo_glueL _ _ _).trans
        (congrArg _ (hab₁ z))) (assocDiffeo_left _ _ _ z) (glueDiffeo_glueL _ _ z) ?_))
      exact (congrArg _ (hcd₁' z)).symm.trans (CollarDiffeo.symm_apply_apply _ _)
    · refine (hψ₂ z).trans (Eq.symm (trans_five _ _ _ _ _ (hcd₁ _) ((glueDiffeo_glueL _ _ _).trans
        (congrArg _ (hab₂ z))) (assocDiffeo_middle _ _ _ z) ((glueDiffeo_glueR _ _ _).trans
        (congrArg _ ((congrArg _ (hab₁' z)).symm.trans (CollarDiffeo.symm_apply_apply _ _)))) ?_))
      exact (congrArg _ (hcd₂' _)).symm.trans (CollarDiffeo.symm_apply_apply _ _)
  · refine (hψ₃ z).trans (Eq.symm (trans_five _ _ _ _ _ (hcd₂ z) (glueDiffeo_glueR _ _ z)
      (assocDiffeo_right _ _ _ z) ((glueDiffeo_glueR _ _ _).trans
        (congrArg _ ((congrArg _ (hab₂' z)).symm.trans (CollarDiffeo.symm_apply_apply _ _)))) ?_))
    exact (congrArg _ (hcd₂' _)).symm.trans (CollarDiffeo.symm_apply_apply _ _)

/-- The left unitor at an identity is the left unitor conjugated by the comparisons. -/
theorem orientedSquareClass_leftUnitor_id (X : BordismPoints ℤˣ) :
    orientedSquareClass (λ_ (𝟙 X)).hom =
      Class.vcomp (Class.ofDiffeo (slabCompDiffeo (MooreBordism.id X) (MooreBordism.id X)))
        (Class.vcomp
          (Class.hglue (Class.ofDiffeo (slabIdDiffeo X))
            (Class.id (orientedSlab (MooreBordism.id X))))
          (Class.ofDiffeo (leftUnitDiffeo (orientedSlab (MooreBordism.id X)) 1 one_pos))) := by
  obtain ⟨p, hp⟩ := exists_ofDiffeo_eqToHom (M := 𝟙 X ≫ 𝟙 X) (N := 𝟙 X) (MooreBordism.id_comp _)
  refine hp.trans ?_
  rw [← Class.ofDiffeo_refl, Class.hglue_ofDiffeo, Class.vcomp_ofDiffeo, Class.vcomp_ofDiffeo]
  exact ofDiffeo_eq_of_marking_oriented (N := (𝟙 X : X ⟶ X)) _ _

/-- The homomorphism from the Moore model of signed points to the oriented bordism bicategory. -/
def orientedSlabFunctor : BordismPoints ℤˣ ⥤ᵖ CobBicat 0 :=
  Pseudofunctor.ofUnitIdentity (fun X => CobBicat.of (orientedPoints X))
    (fun M => orientedSlab M) (fun x => orientedSquareClass x)
    (fun M => orientedSquareClass_id M)
    (fun x y => (isVComp_orientedSquareClass x y).eq_vcomp)
    (fun M N => CobBicat.mapCyl (slabCompDiffeo M N))
    orientedSquareClass_whiskerLeft orientedSquareClass_whiskerRight
    orientedSquareClass_associator (fun X => CobBicat.mapCyl (slabIdDiffeo X))
    orientedSquareClass_leftUnitor_id

end Bridge.Bord2
