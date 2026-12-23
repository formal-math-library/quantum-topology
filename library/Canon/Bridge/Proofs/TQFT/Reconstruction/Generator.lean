/-
A self-dual generator for every connected surface: its cup in weighted bordism classes.
-/
import Canon.Bridge.Proofs.Bordism.OfOther
import Canon.Bridge.Proofs.Surface.OfType
import Canon.Bridge.Proofs.TQFT.Reconstruction.BentCup
import Canon.Bridge.Proofs.TQFT.Reconstruction.Cups
import Canon.Bridge.Proofs.TQFT.Reconstruction.Dagger
import Canon.Bridge.Proofs.TQFT.Reconstruction.TheoryTransport
import Canon.Other.Proofs.Lemmas.Skein.PantsSystem.Section
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification

/-!
# Cups of extended surfaces

A surface with an orientation reversing involution has, for every Lagrangian, a cup in the
category of extended surfaces: the bent cylinder through the involution with weight zero.  It is
symmetric, its zigzag with its dagger is the identity, and its loop is the class of a bordism of
weight zero homeomorphic to the product of the surface with the circle.  Each connected surface
has such an involution, as the standard surface is invariant under a reflection of space.

## Main results

* `Canon.ExtendedSurface.cup_braiding`, `zigzag_cup`, `exists_cup_loop`;
* `Canon.ExtendedSurface.exists_cup`, `exists_generators`.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace TensorReconstruction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- For a symmetric cup and a symmetric cap the two zigzags agree. -/
theorem zigzag_eq_swap {A : C} {x : 𝟙_ C ⟶ A ⊗ A} {e : A ⊗ A ⟶ 𝟙_ C}
    (hx : x ≫ (β_ A A).hom = x) (he : (β_ A A).hom ≫ e = e) :
    zigzag x e = (λ_ A).inv ≫ x ▷ A ≫ (α_ A A A).hom ≫ A ◁ e ≫ (ρ_ A).hom := by
  have hcyc : A ◁ (β_ A A).hom ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A =
      (β_ A (A ⊗ A)).hom ≫ (α_ A A A).hom ≫ (β_ A (A ⊗ A)).hom := by
    simp only [BraidedCategory.braiding_tensor_right_hom, Category.assoc, Iso.inv_hom_id_assoc]
    rw [BraidedCategory.yang_baxter_assoc, ← whiskerLeft_comp_assoc, SymmetricCategory.symmetry,
      whiskerLeft_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
  calc _ = (ρ_ A).inv ≫ A ◁ (x ≫ (β_ A A).hom) ≫ (α_ A A A).inv ≫
        ((β_ A A).hom ≫ e) ▷ A ≫ (λ_ A).hom := by rw [hx, he]
    _ = (ρ_ A).inv ≫ A ◁ x ≫ (A ◁ (β_ A A).hom ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A) ≫
        e ▷ A ≫ (λ_ A).hom := by simp
    _ = (ρ_ A).inv ≫ (A ◁ x ≫ (β_ A (A ⊗ A)).hom) ≫ (α_ A A A).hom ≫
        ((β_ A (A ⊗ A)).hom ≫ e ▷ A) ≫ (λ_ A).hom := by rw [hcyc]; simp only [Category.assoc]
    _ = _ := by
      simp only [Category.assoc]
      rw [BraidedCategory.braiding_naturality_right_assoc,
        ← BraidedCategory.braiding_naturality_right_assoc A e, braiding_tensorUnit_right]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

end TensorReconstruction

open scoped Manifold ContDiff

namespace Canon.ExtendedSurface

open TensorReconstruction (zigzag zigzag_eq_swap)

variable (S : ExtendedSurface) (r : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
  (hr : IsOrientationPreserving S.surface.reverse.orientation S.surface.orientation r)

/-- The cup of a surface with a reflection: the bent cylinder through it, of weight zero. -/
def cup : 𝟙_ ExtendedSurface ⟶ S ⊗ S :=
  ⟨Bord.homMk (Bordism.cupBordism S.surface r hr), 0⟩

variable {S r}

/-- The cup is symmetric. -/
theorem cup_braiding (hinv : ∀ x, r (r x) = x) : cup S r hr ≫ (β_ S S).hom = cup S r hr :=
  hom_ext ((Bord.homMk_comp_ofDiffeomorph _ _ _).trans
      (Bord.homMk_sound (Bordism.isEquivalent_cupBordism_postcomp_sumComm hr hinv _)))
    (comp_ofDiffeomorph_weight (preservesLagrangian_sumComm S S) _)

/-- The cap, the dagger of the cup, is symmetric. -/
theorem braiding_dag_cup (hinv : ∀ x, r (r x) = x) :
    (β_ S S).hom ≫ dag (cup S r hr) = dag (cup S r hr) := by
  have h := congrArg dag (cup_braiding hr hinv)
  rwa [dag_comp, dag_braiding, ← SymmetricCategory.braiding_swap_eq_inv_braiding] at h

/-- The zigzag of the cup with its dagger is the identity as a class of bordisms. -/
theorem zigzag_cup_bordism (hinv : ∀ x, r (r x) = x) :
    (zigzag (cup S r hr) (dag (cup S r hr))).bordism = 𝟙 S.toBord := by
  let C₀ := Bordism.idCylinder S.surface
  let C := Bordism.cupBordism S.surface r hr
  let ρ := Diffeomorph.sumEmpty (𝓡 2) S.surface.carrier ∞
    (M' := (ClosedOrientedManifold.empty 2).carrier)
  let α := Diffeomorph.sumAssoc (𝓡 2) S.surface.carrier ∞ S.surface.carrier S.surface.carrier
  have hρ := (isOrientationPreserving_sumEmpty S.surface.orientation
    (ClosedOrientedManifold.empty 2).orientation (n := ∞) (by simp)).symm_diffeomorph
  have hα := (isOrientationPreserving_sumAssoc S.surface.orientation S.surface.orientation
    S.surface.orientation (n := ∞) (by simp)).symm_diffeomorph
  have hl := IsOrientationPreserving.trans_diffeomorph
      (X := (ClosedOrientedManifold.empty 2).disjointUnion S.surface)
      (Y := S.surface.disjointUnion (ClosedOrientedManifold.empty 2)) (Z := S.surface)
      (isOrientationPreserving_sumComm _ _ (n := ∞))
      (isOrientationPreserving_sumEmpty _ _ (n := ∞) (by simp))
  have key := Bord.homMk_sound (X := S.toBord) (Y := S.toBord)
    (Bordism.isEquivalent_zigzag_cupBordism hr hinv hρ hα hl)
  have hid : (𝟙 S.toBord : S.toBord ⟶ S.toBord) = Bord.homMk C₀ := rfl
  refine Eq.trans ?_ (key.trans ?_)
  · simp only [zigzag, comp_bordism, ← Bord.homMk_comp, ← Bord.homMk_comp_ofDiffeomorph,
      Category.assoc]
    rw [← Bord.ofDiffeomorph_comp_homMk (X := S.toBord)
      (Y := (S ⊗ 𝟙_ ExtendedSurface).toBord) (Z := (S ⊗ (S ⊗ S)).toBord)
      (C₀.sum C) ρ.symm hρ]
    exact (Category.assoc _ _ _).symm
  · have h₁ : Bord.homMk (X := S.toBord) (Y := S.toBord) (C₀.comp C₀) = 𝟙 S.toBord :=
      (Bord.homMk_comp (X := S.toBord) (Y := S.toBord) (Z := S.toBord) C₀ C₀).symm.trans
        (by rw [← hid, Category.comp_id])
    exact (Bord.homMk_comp (X := S.toBord) (Y := S.toBord) (Z := S.toBord)
      (C₀.comp C₀) (C₀.comp C₀)).symm.trans (by rw [h₁, Category.comp_id])

/-- **The zigzag of the cup with its dagger is the identity.** -/
theorem zigzag_cup (hinv : ∀ x, r (r x) = x) :
    zigzag (cup S r hr) (dag (cup S r hr)) = 𝟙 S := by
  refine hom_ext (zigzag_cup_bordism hr hinv) ?_
  have h : dag (zigzag (cup S r hr) (dag (cup S r hr))) =
      zigzag (cup S r hr) (dag (cup S r hr)) := by
    conv_rhs => rw [zigzag_eq_swap (cup_braiding hr hinv) (braiding_dag_cup hr hinv)]
    have hρ : dag (ρ_ S).inv = (ρ_ S).hom := by rw [← dag_rightUnitor, dag_dag]
    have hα : dag (α_ S S S).inv = (α_ S S S).hom := by rw [← dag_associator, dag_dag]
    simp only [zigzag, dag_comp, dag_whiskerLeft, dag_whiskerRight, dag_leftUnitor, dag_dag, hρ,
      hα, Category.assoc]
  have hw := congrArg (fun f : S ⟶ S => f.weight) h
  simp only [dag_weight] at hw
  show _ = (0 : ℤ)
  omega

/-- **The loop of the cup** is the class of a bordism of weight zero homeomorphic to the product
of the surface with the circle. -/
theorem exists_cup_loop :
    ∃ W : WeightedBordism ExtendedSurface.empty ExtendedSurface.empty,
      cup S r hr ≫ dag (cup S r hr) = W.homMk ∧ W.weight = 0 ∧
        Nonempty (W.bordism.carrier ≃ₜ S.surface.carrier × Circle) := by
  refine ⟨⟨(Bordism.cupBordism S.surface r hr).comp
    (Bordism.cupBordism S.surface r hr).reverse, 0⟩, hom_ext rfl ?_, rfl,
    Bordism.nonempty_homeomorph_cupBordism_comp_reverse hr⟩
  have h : dag (cup S r hr ≫ dag (cup S r hr)) = cup S r hr ≫ dag (cup S r hr) := by
    rw [dag_comp, dag_dag]
  have hw := congrArg (fun f : 𝟙_ ExtendedSurface ⟶ 𝟙_ ExtendedSurface => f.weight) h
  simp only [dag_weight] at hw
  show _ = (0 : ℤ)
  omega

/-- A connected closed oriented surface has an orientation reversing involution. -/
theorem exists_reflection (M : ClosedOrientedManifold 2) [ConnectedSpace M.carrier] :
    ∃ r : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier,
      IsOrientationPreserving M.reverse.orientation M.orientation r ∧ ∀ x, r (r x) = x := by
  obtain ⟨g, e, he⟩ := StandardSurface.exists_diffeomorph_standardSurface M
  let m := StandardSurface.mirrorDiffeo g
  refine ⟨(e.trans m).trans e.symm, ?_, fun x => ?_⟩
  · have h₁ : IsOrientationPreserving (-M.orientation) (-StandardCollar.orientation g) e :=
      isOrientationPreserving_neg_neg_iff.2 he
    have h₂ : IsOrientationPreserving (-StandardCollar.orientation g)
        (StandardCollar.orientation g) m := isOrientationPreserving_neg_neg_iff.1 (by
      rw [neg_neg]
      exact StandardSurface.isOrientationReversing_mirror (StandardCollar.orientation g))
    exact he.symm_diffeomorph.comp (h₂.comp h₁ (m.mdifferentiable (by simp))
      (e.mdifferentiable (by simp))) (e.symm.mdifferentiable (by simp))
      ((e.trans m).mdifferentiable (by simp))
  · refine ((congrArg (fun y => e.symm (m y)) (e.apply_symm_apply (m (e x)))).trans
      (congrArg e.symm (StandardSurface.mirror_mirror (e x)))).trans (e.symm_apply_apply x)

/-- **A cup for every connected surface, whatever its Lagrangian**: symmetric, dual to itself, with
loop of weight zero homeomorphic to the product with the circle. -/
theorem exists_cup (S : ExtendedSurface) [ConnectedSpace S.surface.carrier] :
    ∃ x : 𝟙_ ExtendedSurface ⟶ S ⊗ S,
      x ≫ (β_ S S).hom = x ∧ zigzag x (dag x) = 𝟙 S ∧
        ∃ W : WeightedBordism ExtendedSurface.empty ExtendedSurface.empty,
          x ≫ dag x = W.homMk ∧ W.weight = 0 ∧
            Nonempty (W.bordism.carrier ≃ₜ S.surface.carrier × Circle) := by
  obtain ⟨r, hr, hinv⟩ := exists_reflection S.surface
  exact ⟨cup S r hr, cup_braiding hr hinv, zigzag_cup hr hinv, exists_cup_loop hr⟩

/-- A closed class of weight zero is that of an extended bordism with the same space. -/
theorem exists_closedClass_eq (W : WeightedBordism ExtendedSurface.empty ExtendedSurface.empty)
    (hW : W.weight = 0) :
    ∃ X : BordismB.ExtendedBordismB BordismB.ExtendedSurface.empty BordismB.ExtendedSurface.empty,
      X.weight = 0 ∧ X.closedClass = W.homMk ∧
        Nonempty (X.toBordismB.carrier ≃ₜ W.bordism.carrier) := by
  let W' : Bordism BordismB.ExtendedSurface.empty.surface.toOther
      BordismB.ExtendedSurface.empty.surface.toOther := W.bordism
  refine ⟨⟨BordismB.ofOther W', 0⟩, rfl, ?_,
    ⟨(BordismB.ofOtherDiffeomorph W').toHomeomorph.symm⟩⟩
  rw [BordismB.ExtendedBordismB.closedClass_eq]
  exact hom_ext (Bord.homMk_sound (BordismB.isEquivalent_toOther_ofOther W').symm) hW.symm

/-- **Self-dual generators**: a connected surface of each genus with a Lagrangian and a cup which
is symmetric, is a duality with its dagger and has the product with the circle as loop. -/
theorem exists_generators :
    ∃ (X : ℕ → ExtendedSurface) (c : ∀ g, 𝟙_ ExtendedSurface ⟶ X g ⊗ X g), ∀ g,
      ConnectedSpace (X g).surface.carrier ∧
      Surface.IsOfType (X g).surface.carrier g 0 0 ∧
      HasEulerChar (X g).surface.carrier (2 - 2 * (g : ℤ)) ∧
      c g ≫ (β_ (X g) (X g)).hom = c g ∧ zigzag (c g) (dag (c g)) = 𝟙 (X g) ∧
      ∃ W : BordismB.ExtendedBordismB BordismB.ExtendedSurface.empty
          BordismB.ExtendedSurface.empty,
        W.weight = 0 ∧ W.closedClass = c g ≫ dag (c g) ∧
          Nonempty (W.toBordismB.carrier ≃ₜ (X g).surface.carrier × Circle) := by
  have key : ∀ g : ℕ, ∃ S : ExtendedSurface, ∃ x : 𝟙_ ExtendedSurface ⟶ S ⊗ S,
      ConnectedSpace S.surface.carrier ∧ Surface.IsOfType S.surface.carrier g 0 0 ∧
      HasEulerChar S.surface.carrier (2 - 2 * (g : ℤ)) ∧
      x ≫ (β_ S S).hom = x ∧ zigzag x (dag x) = 𝟙 S ∧
      ∃ W : BordismB.ExtendedBordismB BordismB.ExtendedSurface.empty
          BordismB.ExtendedSurface.empty,
        W.weight = 0 ∧ W.closedClass = x ≫ dag x ∧
          Nonempty (W.toBordismB.carrier ≃ₜ S.surface.carrier × Circle) := fun g => by
    have hS := Surface.isSurfaceOfType_standard g
    have := hS.compactSpace
    have := hS.connectedSpace
    let M : ClosedOrientedManifold 2 :=
      { carrier := Surface.standard g, orientation := (Surface.standardOrientation g).toOther }
    have := ClosedOrientedManifold.finiteDimensional_realFirstCohomology M
    obtain ⟨L, hL⟩ := Canon.exists_isLagrangian M.cupForm_isAlt
    obtain ⟨e, -⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType M hS
    have : ConnectedSpace (ExtendedSurface.mk M L hL).surface.carrier := hS.connectedSpace
    obtain ⟨x, hb, hz, W, hW, hW0, ⟨φ⟩⟩ := exists_cup ⟨M, L, hL⟩
    obtain ⟨W', hW', hcl, ⟨ψ⟩⟩ := exists_closedClass_eq W hW0
    exact ⟨⟨M, L, hL⟩, x, hS.connectedSpace,
      Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _),
      (StandardSurface.hasEulerChar_surface g).of_homeomorph e.toHomeomorph.symm, hb, hz, W', hW',
      hcl.trans hW.symm, ⟨ψ.trans φ⟩⟩
  choose X c hc using key
  exact ⟨X, c, hc⟩

end Canon.ExtendedSurface

end
