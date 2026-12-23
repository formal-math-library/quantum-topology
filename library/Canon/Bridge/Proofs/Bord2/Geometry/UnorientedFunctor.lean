/-
The homomorphism from the Moore model to the unoriented bordism bicategory.
-/
import Canon.Bordism.Unoriented.CobBicat
import Canon.Bridge.Proofs.Bord2.Geometry.GlueAssoc
import Canon.Bridge.Proofs.Bord2.Geometry.MarkedSlab
import Canon.Lemmas.Bicategory.UnitLawsFromAssociator
import Canon.Lemmas.Bordism.Unoriented.GluingUnique

/-!
# From Moore bordisms to unoriented collared bordisms

Without orientations the slabs, the classes of squares and the comparisons by standard seams give
a homomorphism from the Moore model into the unoriented bordism bicategory, for signs of any
kind.

## Main definitions

* `Bridge.Bord2.unorientedCompDiffeo M N`, `Bridge.Bord2.unorientedIdDiffeo X`: the comparisons.
* `Bridge.Bord2.unorientedSlabFunctor`: the homomorphism.

## Main results

* `Bridge.Bord2.exists_standardSeam_unorientedCompDiffeo`: the comparison respects both pieces.
-/

open Set Manifold
open scoped Manifold ContDiff
open CategoryTheory Bicategory

noncomputable section

namespace Bridge.Bord2

open Canon Unoriented.BordismB Unoriented.BordismB.TwoBordism Unoriented
open _root_.BordismB (cylinderInCollar cylinderOutCollar cylinderInCollar_fst
  cylinderOutCollar_fst)

variable {ε : Type} [InvolutiveNeg ε] {X Y Z W : BordismPoints ε}

/-- The slab of a composite is isomorphic to the gluing of the slabs. -/
theorem exists_unorientedCompDiffeo (M : MooreBordism X Y) (N : MooreBordism Y Z) :
    ∃ (p : CollarDiffeo (slab (M.comp N)) (glue (slab M) (slab N))) (a b : ℝ → ℝ)
      (h : IsStandardSeam M N a b), (∀ z, p (h.left.map z) = glueL (slab M) (slab N) z) ∧
        ∀ z, p (h.right.map z) = glueR (slab M) (slab N) z := by
  obtain ⟨a, b, h⟩ := exists_isStandardSeam (M := M) (N := N)
  obtain ⟨p, h₁, h₂⟩ := h.isGluing.exists_collarDiffeo (isGluing_glueL_glueR _ _)
    (CollarDiffeo.refl _) (CollarDiffeo.refl _)
  exact ⟨p, a, b, h, h₁, h₂⟩

/-- The isomorphism from the slab of a composite onto the gluing of the slabs. -/
def unorientedCompDiffeo (M : MooreBordism X Y) (N : MooreBordism Y Z) :
    CollarDiffeo (slab (M.comp N)) (glue (slab M) (slab N)) :=
  (exists_unorientedCompDiffeo M N).choose

/-- The comparison carries the pieces of a standard seam to the pieces of the gluing. -/
theorem exists_standardSeam_unorientedCompDiffeo (M : MooreBordism X Y) (N : MooreBordism Y Z) :
    ∃ (a b : ℝ → ℝ) (h : IsStandardSeam M N a b),
      (∀ z, unorientedCompDiffeo M N (h.left.map z) = glueL (slab M) (slab N) z) ∧
        ∀ z, unorientedCompDiffeo M N (h.right.map z) = glueR (slab M) (slab N) z :=
  (exists_unorientedCompDiffeo M N).choose_spec

/-- The class of a horizontal composite is the horizontal composite of the classes, conjugated by
the comparisons of the composites. -/
theorem squareClass_hcomp_unorientedCompDiffeo {M M' : MooreBordism X Y}
    {N N' : MooreBordism Y Z} (x : TwoCell M M') (y : TwoCell N N') :
    squareClass (x.hcomp y) = Class.vcomp (Class.ofDiffeo (unorientedCompDiffeo M N))
      (Class.vcomp (Class.hglue (squareClass x) (squareClass y))
        (Class.ofDiffeo (unorientedCompDiffeo M' N').symm)) := by
  obtain ⟨a₁, a₂, hA, hA₁, hA₂⟩ := exists_standardSeam_unorientedCompDiffeo M N
  obtain ⟨b₁, b₂, hB, hB₁, hB₂⟩ := exists_standardSeam_unorientedCompDiffeo M' N'
  have e := Class.hcomp_comm_ofDiffeo hA.isGluing hB.isGluing (isGluing_glueL_glueR _ _)
    (isGluing_glueL_glueR _ _) (unorientedCompDiffeo M N) hA₁ hA₂ (unorientedCompDiffeo M' N')
    hB₁ hB₂ (squareClass x) (squareClass y)
  rw [← squareClass_hcomp hA hB x y] at e
  rw [← Class.vcomp_assoc, Class.hglue, ← e, Class.vcomp_assoc, Class.vcomp_ofDiffeo_symm,
    Class.vcomp_id]

/-- The class of a left whiskering. -/
theorem squareClass_whiskerLeft (M : X ⟶ Y) {N N' : Y ⟶ Z} (η : N ⟶ N') :
    squareClass (M ◁ η) = Class.vcomp (Class.ofDiffeo (unorientedCompDiffeo M N))
      (Class.vcomp (Class.hglue (Class.id (slab M)) (squareClass η))
        (Class.ofDiffeo (unorientedCompDiffeo M N').symm)) :=
  (squareClass_hcomp_unorientedCompDiffeo (TwoCell.mk (Canon.TwoBordism.id M)) η).trans
    (by rw [squareClass_id])

/-- The class of a right whiskering. -/
theorem squareClass_whiskerRight {M M' : X ⟶ Y} (η : M ⟶ M') (N : Y ⟶ Z) :
    squareClass (η ▷ N) = Class.vcomp (Class.ofDiffeo (unorientedCompDiffeo M N))
      (Class.vcomp (Class.hglue (squareClass η) (Class.id (slab N)))
        (Class.ofDiffeo (unorientedCompDiffeo M' N).symm)) :=
  (squareClass_hcomp_unorientedCompDiffeo η (TwoCell.mk (Canon.TwoBordism.id N))).trans
    (by rw [squareClass_id])

/-- The slab of an identity is isomorphic to the cylinder, by the same coordinates. -/
theorem exists_unorientedIdDiffeo (X : BordismPoints ε) :
    Nonempty (CollarDiffeo (slab (MooreBordism.id X))
      (Unoriented.BordismB.cylinder (pointManifold X))) := by
  obtain ⟨E, hE⟩ := exists_isNormaliser ((MooreBordism.id X).length + 1)
  have hn : (normalise (MooreBordism.id X)).toSubmanifold = X.toSubmanifold.cylinder := by
    rw [normalise_eq _ hE le_rfl]
    exact hE.transport_cylinder X.toSubmanifold
  set ι := fun p : Icc (0 : ℝ) 1 × X.toSubmanifold.Space => ((p.1 : ℝ), X.toSubmanifold.incl p.2)
  have hι : ∀ p, ι p ∈ slabSet (MooreBordism.id X) := fun p =>
    ⟨by rw [hn]; exact ⟨trivial, X.toSubmanifold.incl_mem p.2⟩, p.1.2, trivial⟩
  have hval : ∀ k : Slab (MooreBordism.id X), slabVal k ∈ range ι := fun k => by
    have h := (slabVal_mem k).1
    rw [hn] at h
    exact ⟨(⟨_, (slabVal_mem k).2.1⟩, X.toSubmanifold.point _ h.2), rfl⟩
  set d := domainDiffeomorph (f := _root_.id) (g := _root_.id) (A := univ) (A' := univ)
    (isSmoothDomain_Icc_prod X.toSubmanifold) (fun _ => trivial)
    (isSmoothDomain_slabVal (M := MooreBordism.id X)) (fun _ => trivial) contDiffOn_id
    contDiffOn_id (fun p => ⟨⟨_, hι p⟩, rfl⟩) (fun k => hval k) (fun _ _ => rfl) fun _ _ => rfl
  have hd : ∀ p, slabVal (d p) = ι p := fun p =>
    domainDiffeomorph_apply (f := _root_.id) (g := _root_.id) _ _ _ _ _ _ _ _ _ _ p
  obtain ⟨w, hw, hprof⟩ := exists_slabProfile_eq (MooreBordism.id X)
  refine ⟨CollarDiffeo.symm ⟨(cylinderDiffeomorph (pointManifold X)).trans d,
    ⟨w, hw, fun p hp => isSmoothDomain_slabVal.injective ((hd _).trans (Prod.ext ?_ rfl))⟩,
    ⟨w, hw, fun p hp => isSmoothDomain_slabVal.injective ((hd _).trans (Prod.ext ?_ rfl))⟩⟩⟩
  · show ((cylinderInCollar _ p).1 : ℝ) = slabProfile (MooreBordism.id X) (halfLineCoord p.1)
    rw [hprof _ (halfLineCoord_nonneg p.1) hp, cylinderInCollar_fst]
  · show ((cylinderOutCollar _ p).1 : ℝ) = 1 - slabProfile (MooreBordism.id X) (halfLineCoord p.1)
    rw [hprof _ (halfLineCoord_nonneg p.1) hp, cylinderOutCollar_fst]

/-- The isomorphism from the slab of an identity onto the cylinder. -/
def unorientedIdDiffeo (X : BordismPoints ε) :
    CollarDiffeo (slab (MooreBordism.id X)) (Unoriented.BordismB.cylinder (pointManifold X)) :=
  (exists_unorientedIdDiffeo X).some

/-- A point followed through five isomorphisms. -/
theorem trans_five_unoriented
    {A B C D E F : Unoriented.BordismB (pointManifold X) (pointManifold Y)}
    (p : CollarDiffeo A B) (q : CollarDiffeo B C) (r : CollarDiffeo C D) (s : CollarDiffeo D E)
    (t : CollarDiffeo E F) {a : A.carrier} {b : B.carrier} {c : C.carrier} {d : D.carrier}
    {e : E.carrier} {f : F.carrier} (hp : p a = b) (hq : q b = c) (hr : r c = d) (hs : s d = e)
    (ht : t e = f) : p.trans (q.trans (r.trans (s.trans t))) a = f := by
  simp [hp, hq, hr, hs, ht]

/-- The class of the associator of the Moore model is the associator conjugated by the
comparisons. -/
theorem squareClass_associator (M : X ⟶ Y) (N : Y ⟶ Z) (P : Z ⟶ W) :
    squareClass (α_ M N P).hom =
      Class.vcomp (Class.ofDiffeo (unorientedCompDiffeo (M.comp N) P))
        (Class.vcomp (Class.hglue (Class.ofDiffeo (unorientedCompDiffeo M N)) (Class.id (slab P)))
          (Class.vcomp (Class.ofDiffeo (reassociation (slab M) (slab N) (slab P)))
            (Class.vcomp
              (Class.hglue (Class.id (slab M)) (Class.ofDiffeo (unorientedCompDiffeo N P).symm))
              (Class.ofDiffeo (unorientedCompDiffeo M (N.comp P)).symm)))) := by
  obtain ⟨a, b, hab, hab₁, hab₂⟩ := exists_standardSeam_unorientedCompDiffeo M N
  obtain ⟨a', b', hab', hab₁', hab₂'⟩ := exists_standardSeam_unorientedCompDiffeo N P
  obtain ⟨c, d, hcd, hcd₁, hcd₂⟩ := exists_standardSeam_unorientedCompDiffeo (M.comp N) P
  obtain ⟨c', d', hcd', hcd₁', hcd₂'⟩ := exists_standardSeam_unorientedCompDiffeo M (N.comp P)
  obtain ⟨ψ, hψ₁, hψ₂, hψ₃, hψ⟩ := hab.exists_assoc hab' hcd hcd'
  refine hψ.symm.trans ?_
  rw [reassociation_eq, ← Class.ofDiffeo_refl (slab P), ← Class.ofDiffeo_refl (slab M),
    Class.hglue_ofDiffeo, Class.hglue_ofDiffeo, Class.vcomp_ofDiffeo, Class.vcomp_ofDiffeo,
    Class.vcomp_ofDiffeo, Class.vcomp_ofDiffeo]
  refine congrArg Class.ofDiffeo (CollarDiffeo.ext fun x => ?_)
  -- follow each of the three pieces through the five isomorphisms
  rcases hcd.isGluing.exists_eq x with ⟨w, rfl⟩ | ⟨z, rfl⟩
  · rcases hab.isGluing.exists_eq w with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · refine (hψ₁ z).trans (Eq.symm (trans_five_unoriented _ _ _ _ _ (hcd₁ _)
        ((glueDiffeo_glueL _ _ _).trans (congrArg _ (hab₁ z))) (assocDiffeo_left _ _ _ z)
        (glueDiffeo_glueL _ _ z) ?_))
      exact (congrArg _ (hcd₁' z)).symm.trans (CollarDiffeo.symm_apply_apply _ _)
    · refine (hψ₂ z).trans (Eq.symm (trans_five_unoriented _ _ _ _ _ (hcd₁ _)
        ((glueDiffeo_glueL _ _ _).trans (congrArg _ (hab₂ z))) (assocDiffeo_middle _ _ _ z)
        ((glueDiffeo_glueR _ _ _).trans (congrArg _
          ((congrArg _ (hab₁' z)).symm.trans (CollarDiffeo.symm_apply_apply _ _)))) ?_))
      exact (congrArg _ (hcd₂' _)).symm.trans (CollarDiffeo.symm_apply_apply _ _)
  · refine (hψ₃ z).trans (Eq.symm (trans_five_unoriented _ _ _ _ _ (hcd₂ z)
      (glueDiffeo_glueR _ _ z) (assocDiffeo_right _ _ _ z) ((glueDiffeo_glueR _ _ _).trans
        (congrArg _ ((congrArg _ (hab₂' z)).symm.trans (CollarDiffeo.symm_apply_apply _ _)))) ?_))
    exact (congrArg _ (hcd₂' _)).symm.trans (CollarDiffeo.symm_apply_apply _ _)

/-- The left unitor at an identity is the left unitor conjugated by the comparisons. -/
theorem squareClass_leftUnitor_id (X : BordismPoints ε) :
    squareClass (λ_ (𝟙 X)).hom =
      Class.vcomp (Class.ofDiffeo (unorientedCompDiffeo (MooreBordism.id X) (MooreBordism.id X)))
        (Class.vcomp
          (Class.hglue (Class.ofDiffeo (unorientedIdDiffeo X))
            (Class.id (slab (MooreBordism.id X))))
          (Class.ofDiffeo (squeezeIn (slab (MooreBordism.id X))))) := by
  obtain ⟨p, -, hp⟩ := exists_squareClass_ofShapeEq (M := 𝟙 X ≫ 𝟙 X) (N := 𝟙 X)
    (congrArg MooreBordism.toSubmanifold (MooreBordism.id_comp _))
  refine ((congrArg squareClass (TwoCell.eqToHom_eq_ofShapeEq (MooreBordism.id_comp _))).trans
    hp).trans ?_
  rw [← Class.ofDiffeo_refl, Class.hglue_ofDiffeo, Class.vcomp_ofDiffeo, Class.vcomp_ofDiffeo]
  exact ofDiffeo_eq_of_marking (N := (𝟙 X : X ⟶ X)) _ _

/-- The homomorphism from the Moore model to the unoriented bordism bicategory. -/
def unorientedSlabFunctor : BordismPoints ε ⥤ᵖ CobBicat 0 :=
  Pseudofunctor.ofUnitIdentity (fun X => (pointManifold X : CobBicat 0))
    (fun M => slab M) (fun x => squareClass x)
    (fun M => squareClass_id M) (fun x y => squareClass_comp x y)
    (fun M N => ⟨Class.ofDiffeo (unorientedCompDiffeo M N),
      Class.ofDiffeo (unorientedCompDiffeo M N).symm, Class.vcomp_ofDiffeo_symm _,
      Class.vcomp_ofDiffeo_symm' _⟩)
    squareClass_whiskerLeft squareClass_whiskerRight squareClass_associator
    (fun X => ⟨Class.ofDiffeo (unorientedIdDiffeo X), Class.ofDiffeo (unorientedIdDiffeo X).symm,
      Class.vcomp_ofDiffeo_symm _, Class.vcomp_ofDiffeo_symm' _⟩)
    squareClass_leftUnitor_id

end Bridge.Bord2
