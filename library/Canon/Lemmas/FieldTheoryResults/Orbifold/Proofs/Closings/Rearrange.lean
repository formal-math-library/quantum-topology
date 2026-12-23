/-
Diffeomorphisms that rearrange products of vectors in two theories at once.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Closings.Lists
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Duality.Rank

/-!
# Rearrangements in two theories

A diffeomorphism of extended surfaces carries a pair of vectors of two theories to another when
one bordism of its class does so in both.  This relation composes, is symmetric, passes through
unions and holds for the coherence diffeomorphisms of unions.

## Main definitions

* `FieldTheoryResults.Orbifold.Carries`: the relation.

## Main results

* `FieldTheoryResults.Orbifold.Carries.trans`, `Carries.symm`, `Carries.sum`: its rules.
* `FieldTheoryResults.Orbifold.Carries.middle`: the exchange of the middle two of four factors.
-/

open scoped Manifold ContDiff TensorProduct
open CategoryTheory MonoidalCategory BordismB BordismB.ClosedOrientedManifold

noncomputable section

universe v

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] {obj obj' : BordismB.ExtendedSurface → ModuleCat.{v} k}
  (map : ∀ {S T : BordismB.ExtendedSurface}, ExtendedBordismB S T → (obj S ⟶ obj T))
  (map' : ∀ {S T : BordismB.ExtendedSurface}, ExtendedBordismB S T → (obj' S ⟶ obj' T))

/-- **A diffeomorphism carries a pair of vectors to another**: one bordism of its class does so
in both theories. -/
def Carries {S T : BordismB.ExtendedSurface} (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : S.surface.orientation.Preserves T.surface.orientation f) (x : obj S × obj' S)
    (y : obj T × obj' T) : Prop :=
  ∃ P : ExtendedBordismB S T, Hom.mk P.toBordismB = Hom.ofDiffeo f hf ∧
    (map P).hom x.1 = y.1 ∧ (map' P).hom x.2 = y.2

variable {map map'} {μ : ∀ S T : BordismB.ExtendedSurface, obj S ⊗ obj T ≅ obj (S.sum T)}
  {unit : 𝟙_ (ModuleCat.{v} k) ≅ obj BordismB.ExtendedSurface.empty}
  {μ' : ∀ S T : BordismB.ExtendedSurface, obj' S ⊗ obj' T ≅ obj' (S.sum T)}
  {unit' : 𝟙_ (ModuleCat.{v} k) ≅ obj' BordismB.ExtendedSurface.empty}

variable (μ μ') in
/-- The product of two pairs of vectors. -/
def pairTensor {S T : BordismB.ExtendedSurface} (p : obj S × obj' S) (q : obj T × obj' T) :
    obj (S.sum T) × obj' (S.sum T) :=
  ((μ S T).hom.hom (p.1 ⊗ₜ[k] q.1), (μ' S T).hom.hom (p.2 ⊗ₜ[k] q.2))

variable (unit unit') in
/-- The pair of the units. -/
def pairUnit : obj BordismB.ExtendedSurface.empty × obj' BordismB.ExtendedSurface.empty :=
  (unit.hom.hom (1 : k), unit'.hom.hom (1 : k))

namespace Carries

variable {S T U S' T' : BordismB.ExtendedSurface}
  {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
  {hf : S.surface.orientation.Preserves T.surface.orientation f}
  {x : obj S × obj' S} {y : obj T × obj' T}

/-- Diffeomorphisms with the same values carry the same pairs. -/
theorem congr (h : Carries map map' f hf x y)
    {g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    {hg : S.surface.orientation.Preserves T.surface.orientation g} (e : ∀ p, f p = g p) :
    Carries map map' g hg x y := by
  obtain ⟨P, hP, h₁, h₂⟩ := h
  exact ⟨P, hP.trans (Hom.ofDiffeo_congr _ _ e), h₁, h₂⟩

/-- The mapping cylinder carries a pair to its images. -/
theorem of_mappingCylinder
    (h₁ : (map (ExtendedBordismB.mappingCylinder f hf)).hom x.1 = y.1)
    (h₂ : (map' (ExtendedBordismB.mappingCylinder f hf)).hom x.2 = y.2) :
    Carries map map' f hf x y :=
  ⟨_, mk_mappingCylinder hf, h₁, h₂⟩

variable (H : IsPlainTheory obj (fun {_ _} W => map W) μ unit)
  (H' : IsPlainTheory obj' (fun {_ _} W => map' W) μ' unit')
include H H'

/-- The identity carries a pair to itself. -/
theorem refl (S : BordismB.ExtendedSurface) (x : obj S × obj' S) :
    Carries map map' (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) (preserves_refl _) x x :=
  ⟨⟨cylinder S.surface, 0⟩, (Hom.ofDiffeo_refl S.surface).symm,
    congrArg (fun F => (ModuleCat.Hom.hom F) x.1) (H.map_cylinder S),
    congrArg (fun F => (ModuleCat.Hom.hom F) x.2) (H'.map_cylinder S)⟩

/-- Composites. -/
theorem trans (h : Carries map map' f hf x y)
    {g : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ U.surface.carrier}
    {hg : T.surface.orientation.Preserves U.surface.orientation g} {z : obj U × obj' U}
    (h' : Carries map map' g hg y z) :
    Carries map map' (f.trans g) (preserves_trans hf hg) x z := by
  obtain ⟨P, hP, hP₁, hP₂⟩ := h
  obtain ⟨Q, hQ, hQ₁, hQ₂⟩ := h'
  beta_reduce at *
  obtain ⟨B, j₁, j₂, hB⟩ := exists_isGluing P.toBordismB Q.toBordismB
  have hmk : Hom.mk B = (Hom.mk P.toBordismB).comp (Hom.mk Q.toBordismB) :=
    (Hom.mk_comp_mk_eq_of_isGluing hB).symm
  let X : ExtendedBordismB S U :=
    ⟨B, P.weight + Q.weight - weightShift P.toBordismB Q.toBordismB⟩
  refine ⟨X, hmk.trans ?_, ?_, ?_⟩
  · rw [hP, hQ, Hom.ofDiffeo_comp_ofDiffeo]
  · beta_reduce
    rw [H.map_of_comp P Q X hmk rfl, ModuleCat.comp_apply, hP₁, hQ₁]
  · beta_reduce
    rw [H'.map_of_comp P Q X hmk rfl, ModuleCat.comp_apply, hP₂, hQ₂]

/-- Inverses. -/
theorem symm (h : Carries map map' f hf x y) :
    Carries map map' f.symm (Manifold.Orientation.Preserves.diffeomorph_symm hf) y x := by
  obtain ⟨P, hP, hP₁, hP₂⟩ := h
  have hf' := Manifold.Orientation.Preserves.diffeomorph_symm hf
  let B := (ExtendedBordismB.mappingCylinder (S := T) (S' := S) f.symm hf').toBordismB
  let Q : ExtendedBordismB T S := ⟨B, weightShift P.toBordismB B - P.weight⟩
  have hid : Hom.mk (cylinder S.surface) = (Hom.mk P.toBordismB).comp (Hom.mk Q.toBordismB) := by
    rw [hP, show Hom.mk Q.toBordismB = _ from mk_mappingCylinder hf',
      Hom.ofDiffeo_comp_ofDiffeo]
    exact (Hom.ofDiffeo_refl S.surface).symm.trans
      (Hom.ofDiffeo_congr _ _ fun p => (f.symm_apply_apply p).symm)
  have hw : (0 : ℤ) = P.weight + Q.weight - weightShift P.toBordismB Q.toBordismB := by
    simp [Q]
  refine ⟨Q, mk_mappingCylinder hf', ?_, ?_⟩
  · have e := congrArg (fun F => (ModuleCat.Hom.hom F) x.1)
      ((H.map_of_comp P Q ⟨cylinder S.surface, 0⟩ hid hw).symm.trans (H.map_cylinder S))
    simpa only [ModuleCat.comp_apply, hP₁, ModuleCat.hom_id, LinearMap.id_apply] using e
  · have e := congrArg (fun F => (ModuleCat.Hom.hom F) x.2)
      ((H'.map_of_comp P Q ⟨cylinder S.surface, 0⟩ hid hw).symm.trans (H'.map_cylinder S))
    simpa only [ModuleCat.comp_apply, hP₂, ModuleCat.hom_id, LinearMap.id_apply] using e

/-- Unions. -/
theorem sum (h : Carries map map' f hf x y)
    {g : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T'.surface.carrier}
    {hg : S'.surface.orientation.Preserves T'.surface.orientation g} {x' : obj S' × obj' S'}
    {y' : obj T' × obj' T'} (h' : Carries map map' g hg x' y') :
    Carries map map' (S := S.sum S') (T := T.sum T') (sumCongr f g)
      (preserves_sumCongr hf hg) (pairTensor μ μ' x x') (pairTensor μ μ' y y') := by
  obtain ⟨P, hP, hP₁, hP₂⟩ := h
  obtain ⟨Q, hQ, hQ₁, hQ₂⟩ := h'
  refine ⟨P.sum Q, ?_, ?_, ?_⟩
  · refine (Hom.mk_tensor_mk P.toBordismB Q.toBordismB).symm.trans ?_
    rw [hP, hQ]
    exact Hom.ofDiffeo_tensor_ofDiffeo f hf g hg
  · have e := congrArg (fun F => (ModuleCat.Hom.hom F) (x.1 ⊗ₜ[k] x'.1)) (H.map_sum P Q)
    simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul, hP₁, hQ₁] at e
    exact e
  · have e := congrArg (fun F => (ModuleCat.Hom.hom F) (x.2 ⊗ₜ[k] x'.2)) (H'.map_sum P Q)
    simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul, hP₂, hQ₂] at e
    exact e

/-- Reassociation. -/
theorem assoc {A B D : BordismB.ExtendedSurface} (a : obj A × obj' A) (b : obj B × obj' B)
    (d : obj D × obj' D) :
    Carries map map' (S := (A.sum B).sum D) (T := A.sum (B.sum D))
      (sumAssoc A.surface B.surface D.surface) (preserves_sumAssoc A.surface B.surface D.surface)
      (pairTensor μ μ' (pairTensor μ μ' a b) d) (pairTensor μ μ' a (pairTensor μ μ' b d)) := by
  refine of_mappingCylinder ?_ ?_
  · exact congrArg (fun F => (ModuleCat.Hom.hom F) ((a.1 ⊗ₜ[k] b.1) ⊗ₜ[k] d.1))
      (H.map_associator A B D)
  · exact congrArg (fun F => (ModuleCat.Hom.hom F) ((a.2 ⊗ₜ[k] b.2) ⊗ₜ[k] d.2))
      (H'.map_associator A B D)

/-- Exchange of two factors. -/
theorem comm {A B : BordismB.ExtendedSurface} (a : obj A × obj' A) (b : obj B × obj' B) :
    Carries map map' (S := A.sum B) (T := B.sum A) (sumComm A.surface B.surface)
      (preserves_sumComm A.surface B.surface) (pairTensor μ μ' a b) (pairTensor μ μ' b a) := by
  refine of_mappingCylinder ?_ ?_
  · exact congrArg (fun F => (ModuleCat.Hom.hom F) (a.1 ⊗ₜ[k] b.1)) (H.map_braiding A B)
  · exact congrArg (fun F => (ModuleCat.Hom.hom F) (a.2 ⊗ₜ[k] b.2)) (H'.map_braiding A B)

/-- The unit on the right. -/
theorem sumEmpty {A : BordismB.ExtendedSurface} (a : obj A × obj' A) :
    Carries map map' (S := A.sum BordismB.ExtendedSurface.empty) (T := A)
      (ClosedOrientedManifold.sumEmpty A.surface) (preserves_sumEmpty A.surface)
      (pairTensor μ μ' a (pairUnit unit unit')) a := by
  refine of_mappingCylinder ?_ ?_
  · have e := congrArg (fun F => (ModuleCat.Hom.hom F) (a.1 ⊗ₜ[k] (1 : k))) (H.map_rightUnitor A)
    exact e.symm.trans (one_smul k _)
  · have e := congrArg (fun F => (ModuleCat.Hom.hom F) (a.2 ⊗ₜ[k] (1 : k))) (H'.map_rightUnitor A)
    exact e.symm.trans (one_smul k _)

/-- The unit on the left. -/
theorem emptySum {A : BordismB.ExtendedSurface} (a : obj A × obj' A) :
    Carries map map' (S := BordismB.ExtendedSurface.empty.sum A) (T := A)
      (ClosedOrientedManifold.emptySum A.surface) (preserves_emptySum A.surface)
      (pairTensor μ μ' (pairUnit unit unit') a) a := by
  refine of_mappingCylinder ?_ ?_
  · have e := congrArg (fun F => (ModuleCat.Hom.hom F) ((1 : k) ⊗ₜ[k] a.1)) (H.map_leftUnitor A)
    exact e.symm.trans (one_smul k _)
  · have e := congrArg (fun F => (ModuleCat.Hom.hom F) ((1 : k) ⊗ₜ[k] a.2)) (H'.map_leftUnitor A)
    exact e.symm.trans (one_smul k _)

/-- **The exchange of the middle two of four factors.** -/
theorem middle {A B D E : BordismB.ExtendedSurface} (a : obj A × obj' A) (b : obj B × obj' B)
    (d : obj D × obj' D) (e : obj E × obj' E) :
    ∃ (g : ((A.sum B).sum (D.sum E)).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        ((A.sum D).sum (B.sum E)).surface.carrier)
      (hg : ((A.sum B).sum (D.sum E)).surface.orientation.Preserves
        ((A.sum D).sum (B.sum E)).surface.orientation g),
      (∀ p, g p = Equiv.sumSumSumComm A.surface.carrier B.surface.carrier D.surface.carrier
        E.surface.carrier p) ∧
      Carries map map' g hg (pairTensor μ μ' (pairTensor μ μ' a b) (pairTensor μ μ' d e))
        (pairTensor μ μ' (pairTensor μ μ' a d) (pairTensor μ μ' b e)) := by
  have h₁ := assoc H H' a b (pairTensor μ μ' d e)
  have h₂ := (refl H H' A a).sum H H' ((assoc H H' b d e).symm H H')
  have h₃ := (refl H H' A a).sum H H' ((comm H H' b d).sum H H' (refl H H' E e))
  have h₄ := (refl H H' A a).sum H H' (assoc H H' d b e)
  have h₅ := (assoc H H' a d (pairTensor μ μ' b e)).symm H H'
  refine ⟨_, _, ?_, ((((h₁.trans H H' h₂).trans H H' h₃).trans H H' h₄).trans H H' h₅)⟩
  rintro ((p | p) | (p | p)) <;> rfl

end Carries

end FieldTheoryResults.Orbifold

end
