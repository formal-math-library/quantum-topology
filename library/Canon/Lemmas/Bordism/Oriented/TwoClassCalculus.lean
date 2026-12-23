/-
The vertical and the horizontal composition of classes of oriented bordisms between bordisms as
operations, and the classes of mapping cylinders.
-/
import Canon.Lemmas.Bordism.GluingCongr
import Canon.Lemmas.Bordism.TwoMappingCylinderComp
import Canon.Lemmas.Bordism.Oriented.TwoGluingUnique

/-!
# The calculus of classes of oriented bordisms between bordisms

The vertical and the horizontal composite of classes of oriented bordisms between bordisms are
given as relations (`BordismB.TwoBordism.Class.IsVComp`, `BordismB.TwoBordism.Class.IsHComp`).
Both are graphs of operations.  This file names the operations and collects their laws in the
form in which a bicategory needs them.

## Main definitions

* `BordismB.CollarDiffeo S T`: an orientation-preserving diffeomorphism from the bordism `S` onto
  the bordism `T` which agrees with the collars of the two ends near the boundary.
* `BordismB.TwoBordism.Class.vcomp f g`: the vertical composite.
* `BordismB.TwoBordism.Class.hcomp hA hB f g`: the horizontal composite, for presentations `hA`,
  `hB` of the composite bordisms as gluings.
* `BordismB.TwoBordism.Class.ofDiffeo p`: the class of the mapping cylinder of `p`.

## Main results

* `Class.id_vcomp`, `Class.vcomp_id`, `Class.vcomp_assoc`: the classes of bordisms from `S` to
  `T`, for all `S` and `T`, are the morphisms of a category.
* `Class.ofDiffeo_refl`, `Class.vcomp_ofDiffeo`, `Class.hcomp_ofDiffeo`: the mapping cylinder is
  compatible with the compositions.
* `Class.hcomp_id_id`, `Class.hcomp_vcomp`: the horizontal composition is a functor.
* `Class.hcomp_comm_ofDiffeo`: change of the presentations of the composite bordisms.
* `Class.hcomp_assoc`: associativity of the horizontal composition.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P Q : ClosedOrientedManifold m}

/-- An orientation-preserving diffeomorphism from the bordism `S` onto the bordism `T` which
agrees with the collars of the two ends near the boundary: an isomorphism of oriented
bordisms. -/
def CollarDiffeo (S T : BordismB M N) : Type :=
  { ψ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier //
    S.orientation.Preserves T.orientation ψ ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
        ψ (S.inCollar p) = T.inCollar p) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
        ψ (S.outCollar p) = T.outCollar p }

namespace CollarDiffeo

variable {S T U : BordismB M N}

/-- The diffeomorphism of the manifolds under an isomorphism of bordisms. -/
def toDiffeomorph (p : CollarDiffeo S T) :
    S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier :=
  p.1

instance : CoeFun (CollarDiffeo S T) fun _ => S.carrier → T.carrier :=
  ⟨fun p => p.toDiffeomorph⟩

/-- An isomorphism of bordisms preserves orientation. -/
theorem preserves (p : CollarDiffeo S T) : S.orientation.Preserves T.orientation p.toDiffeomorph :=
  p.2.1

/-- An isomorphism of bordisms agrees with the collars of the incoming end near the boundary. -/
theorem inCollar (p : CollarDiffeo S T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × M.carrier, q.1.1 0 < ε →
      p.toDiffeomorph (S.inCollar q) = T.inCollar q :=
  p.2.2.1

/-- An isomorphism of bordisms agrees with the collars of the outgoing end near the boundary. -/
theorem outCollar (p : CollarDiffeo S T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × N.carrier, q.1.1 0 < ε →
      p.toDiffeomorph (S.outCollar q) = T.outCollar q :=
  p.2.2.2

/-- Two isomorphisms of bordisms with the same values are equal. -/
theorem ext {p q : CollarDiffeo S T} (h : ∀ x, p x = q x) : p = q :=
  Subtype.ext (Diffeomorph.ext h)

/-- The identity of a bordism. -/
def refl (S : BordismB M N) : CollarDiffeo S S :=
  ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _, ⟨1, one_pos, fun _ _ => rfl⟩,
    ⟨1, one_pos, fun _ _ => rfl⟩⟩

/-- The inverse of an isomorphism of bordisms. -/
def symm (p : CollarDiffeo S T) : CollarDiffeo T S :=
  ⟨p.toDiffeomorph.symm,
    p.preserves.of_inverse p.toDiffeomorph.apply_symm_apply
      (p.toDiffeomorph.mdifferentiable (by simp)) (p.toDiffeomorph.symm.mdifferentiable (by simp)),
    by
      obtain ⟨ε, hε, h⟩ := p.inCollar
      exact ⟨ε, hε, fun q hq => by rw [← h q hq, Diffeomorph.symm_apply_apply]⟩,
    by
      obtain ⟨ε, hε, h⟩ := p.outCollar
      exact ⟨ε, hε, fun q hq => by rw [← h q hq, Diffeomorph.symm_apply_apply]⟩⟩

/-- The composite of two isomorphisms of bordisms, `p` first. -/
def trans (p : CollarDiffeo S T) (q : CollarDiffeo T U) : CollarDiffeo S U :=
  ⟨p.toDiffeomorph.trans q.toDiffeomorph,
    Manifold.Orientation.Preserves.comp (f := q.toDiffeomorph) (g := p.toDiffeomorph) q.preserves
      p.preserves (q.toDiffeomorph.mdifferentiable (by simp))
      (p.toDiffeomorph.mdifferentiable (by simp)),
    by
      obtain ⟨ε, hε, h⟩ := p.inCollar
      obtain ⟨ε', hε', h'⟩ := q.inCollar
      exact ⟨min ε ε', lt_min hε hε', fun x hx => by
        change q.toDiffeomorph (p.toDiffeomorph (S.inCollar x)) = _
        rw [h x (lt_of_lt_of_le hx (min_le_left _ _)),
          h' x (lt_of_lt_of_le hx (min_le_right _ _))]⟩,
    by
      obtain ⟨ε, hε, h⟩ := p.outCollar
      obtain ⟨ε', hε', h'⟩ := q.outCollar
      exact ⟨min ε ε', lt_min hε hε', fun x hx => by
        change q.toDiffeomorph (p.toDiffeomorph (S.outCollar x)) = _
        rw [h x (lt_of_lt_of_le hx (min_le_left _ _)),
          h' x (lt_of_lt_of_le hx (min_le_right _ _))]⟩⟩

/-- The identity isomorphism of a bordism fixes every point. -/
@[simp]
theorem refl_apply (x : S.carrier) : refl S x = x := rfl

/-- The composite `p.trans q` of two isomorphisms of bordisms sends a point `x` to `q (p x)`. -/
@[simp]
theorem trans_apply (p : CollarDiffeo S T) (q : CollarDiffeo T U) (x : S.carrier) :
    p.trans q x = q (p x) := rfl

/-- The inverse of an isomorphism of bordisms undoes it: `p.symm (p x) = x`. -/
@[simp]
theorem symm_apply_apply (p : CollarDiffeo S T) (x : S.carrier) : p.symm (p x) = x :=
  p.toDiffeomorph.symm_apply_apply x

/-- An isomorphism of bordisms undoes its inverse: `p (p.symm x) = x`. -/
@[simp]
theorem apply_symm_apply (p : CollarDiffeo S T) (x : T.carrier) : p (p.symm x) = x :=
  p.toDiffeomorph.apply_symm_apply x

/-- An isomorphism of bordisms followed by its inverse is the identity isomorphism of its source. -/
theorem trans_symm (p : CollarDiffeo S T) : p.trans p.symm = refl S :=
  ext fun x => by simp

/-- The inverse of an isomorphism of bordisms followed by the isomorphism is the identity
isomorphism of its target. -/
theorem symm_trans (p : CollarDiffeo S T) : p.symm.trans p = refl T :=
  ext fun x => by simp

/-- Two bordisms are equivalent exactly when there is an isomorphism between them. -/
theorem nonempty_iff_equiv : Nonempty (CollarDiffeo S T) ↔ S.Equiv T :=
  ⟨fun ⟨p⟩ => ⟨p.toDiffeomorph, p.preserves, p.inCollar, p.outCollar⟩,
    fun ⟨ψ, h, hin, hout⟩ => ⟨⟨ψ, h, hin, hout⟩⟩⟩

end CollarDiffeo

namespace TwoBordism

variable {S S' T T' : BordismB M N}

/-- A vertical gluing stays one when the source of the lower piece and the source of the whole
are read through the same diffeomorphism `φ : S' ≃ S`. -/
theorem IsVerticalGluing.relabelSource {U : BordismB M N} {W₁ : TwoBordism S T}
    {W₂ : TwoBordism T U} {X : TwoBordism S U} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsVerticalGluing W₁ W₂ X j₁ j₂)
    (φ : S'.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ S.carrier)
    (hφ : S'.orientation.Preserves S.orientation φ)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      φ (S'.inCollar p) = S.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      φ (S'.outCollar p) = S.outCollar p) :
    IsVerticalGluing (W₁.relabelSource φ hφ hin hout) W₂ (X.relabelSource φ hφ hin hout)
      j₁ j₂ := by
  obtain ⟨hseam, ⟨ε, hε, hs⟩, ht, hside⟩ := h
  exact ⟨hseam, ⟨ε, hε, fun p hp => hs (p.1, φ p.2) hp⟩, ht, hside⟩

namespace Class

section Vertical

variable {S T U V : BordismB M N}

/-- The vertical composite of two classes of oriented bordisms between bordisms. -/
def vcomp (f : Class S T) (g : Class T U) : Class S U :=
  Classical.choose (Class.exists_isVComp f g)

/-- The vertical composite is a vertical composite. -/
theorem isVComp_vcomp (f : Class S T) (g : Class T U) : Class.IsVComp f g (vcomp f g) :=
  Classical.choose_spec (Class.exists_isVComp f g)

/-- A vertical composite is the vertical composite. -/
theorem IsVComp.eq_vcomp {f : Class S T} {g : Class T U} {x : Class S U}
    (h : Class.IsVComp f g x) : x = vcomp f g :=
  h.unique (isVComp_vcomp f g)

/-- The class of the cylinder is a left unit of the vertical composition. -/
theorem id_vcomp (f : Class S T) : vcomp (Class.id S) f = f :=
  (IsVComp.eq_vcomp (isVComp_id f).2).symm

/-- The class of the cylinder is a right unit of the vertical composition. -/
theorem vcomp_id (f : Class S T) : vcomp f (Class.id T) = f :=
  (IsVComp.eq_vcomp (isVComp_id f).1).symm

/-- The vertical composition is associative. -/
theorem vcomp_assoc (f : Class S T) (g : Class T U) (h : Class U V) :
    vcomp (vcomp f g) h = vcomp f (vcomp g h) :=
  IsVComp.eq_vcomp
    ((IsVComp.assoc_iff (isVComp_vcomp f g) (isVComp_vcomp g h)).1 (isVComp_vcomp (vcomp f g) h))

/-- The class of the mapping cylinder of an isomorphism of bordisms. -/
def ofDiffeo (p : CollarDiffeo S T) : Class S T :=
  Class.mk (mappingCylinder p.toDiffeomorph p.preserves p.inCollar p.outCollar)

/-- The class of the mapping cylinder of the identity is the class of the cylinder. -/
theorem ofDiffeo_refl (S : BordismB M N) : ofDiffeo (CollarDiffeo.refl S) = Class.id S :=
  (Class.mk_eq_mk_iff.2 ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _, 1, one_pos,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩).symm

/-- The mapping cylinder of a composite is the vertical composite of the mapping cylinders. -/
theorem vcomp_ofDiffeo (p : CollarDiffeo S T) (q : CollarDiffeo T U) :
    vcomp (ofDiffeo p) (ofDiffeo q) = ofDiffeo (p.trans q) :=
  (IsVComp.eq_vcomp (isVComp_mk_mappingCylinder p.toDiffeomorph p.preserves p.inCollar
    p.outCollar q.toDiffeomorph q.preserves q.inCollar q.outCollar (p.trans q).preserves
    (p.trans q).inCollar (p.trans q).outCollar)).symm

/-- The class of the mapping cylinder of an isomorphism is invertible: composed with the class of
the mapping cylinder of the inverse it is the class of the cylinder. -/
theorem vcomp_ofDiffeo_symm (p : CollarDiffeo S T) :
    vcomp (ofDiffeo p) (ofDiffeo p.symm) = Class.id S := by
  rw [vcomp_ofDiffeo, p.trans_symm, ofDiffeo_refl]

/-- The class of the mapping cylinder of the inverse of an isomorphism, composed with the class
of the mapping cylinder of the isomorphism, is the class of the cylinder. -/
theorem vcomp_ofDiffeo_symm' (p : CollarDiffeo S T) :
    vcomp (ofDiffeo p.symm) (ofDiffeo p) = Class.id T := by
  rw [vcomp_ofDiffeo, p.symm_trans, ofDiffeo_refl]

/-- Two isomorphisms of bordisms which differ by an isomorphism whose mapping cylinder is
equivalent to the cylinder have the same class of mapping cylinders. -/
theorem ofDiffeo_eq_of_symm_trans {p q : CollarDiffeo S T}
    (h : ofDiffeo (p.symm.trans q) = Class.id T) : ofDiffeo q = ofDiffeo p := by
  have e : q = p.trans (p.symm.trans q) := CollarDiffeo.ext fun x => by simp
  rw [e, ← vcomp_ofDiffeo, h, vcomp_id]

/-- The class of a bordism whose target is read through an isomorphism `q` is the vertical
composite of its class and the class of the mapping cylinder of `q`. -/
theorem mk_relabelTarget (W : TwoBordism S T) (q : CollarDiffeo T U) :
    Class.mk (W.relabelTarget q.toDiffeomorph q.preserves q.inCollar q.outCollar) =
      vcomp (Class.mk W) (ofDiffeo q) := by
  obtain ⟨j₁, j₂, h⟩ := W.exists_isVerticalGluing_cylinder_right
  have h' := h.relabelTarget q.toDiffeomorph q.preserves q.inCollar q.outCollar
  exact IsVComp.eq_vcomp ⟨W, mappingCylinder q.toDiffeomorph q.preserves q.inCollar q.outCollar,
    W.relabelTarget q.toDiffeomorph q.preserves q.inCollar q.outCollar, j₁, j₂, rfl, rfl, rfl, h'⟩

/-- The class of a bordism whose source is read through an isomorphism `p` is the vertical
composite of the class of the mapping cylinder of `p` and its class. -/
theorem mk_relabelSource (W : TwoBordism T U) (p : CollarDiffeo S T) :
    Class.mk (W.relabelSource p.toDiffeomorph p.preserves p.inCollar p.outCollar) =
      vcomp (ofDiffeo p) (Class.mk W) := by
  obtain ⟨j₁, j₂, h⟩ := W.exists_isVerticalGluing_cylinder_left
  have h' := h.relabelSource p.toDiffeomorph p.preserves p.inCollar p.outCollar
  exact IsVComp.eq_vcomp ⟨(cylinder T).relabelSource p.toDiffeomorph p.preserves p.inCollar
      p.outCollar, W, W.relabelSource p.toDiffeomorph p.preserves p.inCollar p.outCollar, j₁, j₂,
    Class.mk_eq_mk_iff.2 (relabelSource_cylinder_equiv p.toDiffeomorph p.preserves p.inCollar
      p.outCollar), rfl, rfl, h'⟩

end Vertical

section Horizontal

variable {S T U : BordismB M N} {S' T' U' : BordismB N P} {A B C : BordismB M P}
  {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier}
  {b₂ : T'.carrier → B.carrier} {c₁ : U.carrier → C.carrier} {c₂ : U'.carrier → C.carrier}

/-- The horizontal composite of two classes of oriented bordisms between bordisms, for
presentations of the composite bordisms `A` and `B` as gluings. -/
def hcomp (hA : IsGluing S S' A a₁ a₂) (hB : IsGluing T T' B b₁ b₂) (f : Class S T)
    (g : Class S' T') : Class A B :=
  Classical.choose (Class.exists_isHComp hA hB f g)

/-- The horizontal composite is a horizontal composite. -/
theorem isHComp_hcomp (hA : IsGluing S S' A a₁ a₂) (hB : IsGluing T T' B b₁ b₂) (f : Class S T)
    (g : Class S' T') : Class.IsHComp a₁ a₂ b₁ b₂ f g (hcomp hA hB f g) :=
  Classical.choose_spec (Class.exists_isHComp hA hB f g)

/-- A horizontal composite is the horizontal composite. -/
theorem IsHComp.eq_hcomp {f : Class S T} {g : Class S' T'} {x : Class A B}
    (h : Class.IsHComp a₁ a₂ b₁ b₂ f g x) (hA : IsGluing S S' A a₁ a₂)
    (hB : IsGluing T T' B b₁ b₂) : x = hcomp hA hB f g :=
  h.unique (isHComp_hcomp hA hB f g)

/-- The mapping cylinder of a glued isomorphism is the horizontal composite of the mapping
cylinders. -/
theorem hcomp_ofDiffeo (hA : IsGluing S S' A a₁ a₂) (hB : IsGluing T T' B b₁ b₂)
    (φ : CollarDiffeo S T) (φ' : CollarDiffeo S' T') (ψ : CollarDiffeo A B)
    (h₁ : ∀ p, ψ (a₁ p) = b₁ (φ p)) (h₂ : ∀ p, ψ (a₂ p) = b₂ (φ' p)) :
    hcomp hA hB (ofDiffeo φ) (ofDiffeo φ') = ofDiffeo ψ :=
  (IsHComp.eq_hcomp (isHComp_mk_mappingCylinder hA hB φ.toDiffeomorph φ.preserves φ.inCollar
    φ.outCollar φ'.toDiffeomorph φ'.preserves φ'.inCollar φ'.outCollar ψ.toDiffeomorph
    ψ.preserves ψ.inCollar ψ.outCollar h₁ h₂) hA hB).symm

/-- The classes of the cylinders over two bordisms compose horizontally to the class of the
cylinder over their gluing. -/
theorem hcomp_id_id (hA : IsGluing S S' A a₁ a₂) :
    hcomp hA hA (Class.id S) (Class.id S') = Class.id A := by
  rw [← ofDiffeo_refl, ← ofDiffeo_refl, ← ofDiffeo_refl]
  exact hcomp_ofDiffeo hA hA _ _ _ (fun _ => rfl) fun _ => rfl

/-- **The interchange law.**  The horizontal composite of two vertical composites is the
vertical composite of the horizontal composites. -/
theorem hcomp_vcomp (hA : IsGluing S S' A a₁ a₂) (hB : IsGluing T T' B b₁ b₂)
    (hC : IsGluing U U' C c₁ c₂) (f : Class S T) (g : Class T U) (f' : Class S' T')
    (g' : Class T' U') :
    hcomp hA hC (vcomp f g) (vcomp f' g') = vcomp (hcomp hA hB f f') (hcomp hB hC g g') :=
  (IsHComp.eq_hcomp ((IsHComp.interchange_iff (isHComp_hcomp hA hB f f')
    (isHComp_hcomp hB hC g g') (isVComp_vcomp f g) (isVComp_vcomp f' g')).1
    (isVComp_vcomp _ _)) hA hC).symm

end Horizontal

end Class

section Relabel

variable {S T : BordismB M N} {S' T' : BordismB N P} {A A' B B' : BordismB M P}
  {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier}
  {b₂ : T'.carrier → B.carrier} {W : TwoBordism S T} {W' : TwoBordism S' T'}
  {X : TwoBordism A B} {j : W.carrier → X.carrier} {j' : W'.carrier → X.carrier}

/-- A horizontal gluing whose source is read through an isomorphism `p : A' ≃ A` is a
horizontal gluing for the presentation of the source moved by the inverse of `p`. -/
theorem IsHorizontalGluing.relabelSource (h : IsHorizontalGluing W W' X a₁ a₂ b₁ b₂ j j')
    (p : CollarDiffeo A' A) :
    IsHorizontalGluing W W' (X.relabelSource p.toDiffeomorph p.preserves p.inCollar p.outCollar)
      (p.symm ∘ a₁) (p.symm ∘ a₂) b₁ b₂ j j' := by
  obtain ⟨hA, hB, hs, hin, hout, ⟨ε, hε, hsrc⟩, htgt⟩ := h
  refine ⟨hA.of_equiv_target p.symm.toDiffeomorph p.symm.preserves p.symm.inCollar
    p.symm.outCollar, hB, hs, hin, hout, ⟨ε, hε, fun t ht => ⟨fun q => ?_, fun q => ?_⟩⟩, htgt⟩
  · exact ((hsrc t ht).1 q).trans
      (congrArg (fun z => X.sourceCollar (t, z)) (p.apply_symm_apply (a₁ q)).symm)
  · exact ((hsrc t ht).2 q).trans
      (congrArg (fun z => X.sourceCollar (t, z)) (p.apply_symm_apply (a₂ q)).symm)

/-- A horizontal gluing whose target is read through an isomorphism `q : B ≃ B'` is a horizontal
gluing for the presentation of the target moved by `q`. -/
theorem IsHorizontalGluing.relabelTarget (h : IsHorizontalGluing W W' X a₁ a₂ b₁ b₂ j j')
    (q : CollarDiffeo B B') :
    IsHorizontalGluing W W' (X.relabelTarget q.toDiffeomorph q.preserves q.inCollar q.outCollar)
      a₁ a₂ (q ∘ b₁) (q ∘ b₂) j j' := by
  obtain ⟨hA, hB, hs, hin, hout, hsrc, ⟨ε, hε, htgt⟩⟩ := h
  refine ⟨hA, hB.of_equiv_target q.toDiffeomorph q.preserves q.inCollar q.outCollar, hs, hin,
    hout, hsrc, ⟨ε, hε, fun t ht => ⟨fun x => ?_, fun x => ?_⟩⟩⟩
  · exact ((htgt t ht).1 x).trans
      (congrArg (fun z => X.targetCollar (t, z)) (q.symm_apply_apply (b₁ x)).symm)
  · exact ((htgt t ht).2 x).trans
      (congrArg (fun z => X.targetCollar (t, z)) (q.symm_apply_apply (b₂ x)).symm)

end Relabel

namespace Class

section Change

variable {S T : BordismB M N} {S' T' : BordismB N P} {A A' B B' : BordismB M P}
  {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier}
  {b₂ : T'.carrier → B.carrier} {a₁' : S.carrier → A'.carrier} {a₂' : S'.carrier → A'.carrier}
  {b₁' : T.carrier → B'.carrier} {b₂' : T'.carrier → B'.carrier}

/-- **Change of presentation.**  The horizontal composites of two classes for two presentations
of the composite bordisms differ by the classes of the mapping cylinders of the isomorphisms
between the presentations. -/
theorem hcomp_comm_ofDiffeo (hA : IsGluing S S' A a₁ a₂) (hB : IsGluing T T' B b₁ b₂)
    (hA' : IsGluing S S' A' a₁' a₂') (hB' : IsGluing T T' B' b₁' b₂')
    (p : CollarDiffeo A A') (hp₁ : ∀ x, p (a₁ x) = a₁' x) (hp₂ : ∀ x, p (a₂ x) = a₂' x)
    (q : CollarDiffeo B B') (hq₁ : ∀ x, q (b₁ x) = b₁' x) (hq₂ : ∀ x, q (b₂ x) = b₂' x)
    (f : Class S T) (g : Class S' T') :
    vcomp (hcomp hA hB f g) (ofDiffeo q) = vcomp (ofDiffeo p) (hcomp hA' hB' f g) := by
  obtain ⟨W, W', X, j, j', rfl, rfl, hX, hG⟩ := isHComp_hcomp hA hB f g
  have h₂ := (hG.relabelSource p.symm).relabelTarget q
  have e₁ : (p.symm.symm ∘ a₁) = a₁' := funext hp₁
  have e₂ : (p.symm.symm ∘ a₂) = a₂' := funext hp₂
  have e₃ : (q ∘ b₁) = b₁' := funext hq₁
  have e₄ : (q ∘ b₂) = b₂' := funext hq₂
  rw [e₁, e₂, e₃, e₄] at h₂
  have e : Class.mk ((X.relabelSource p.symm.toDiffeomorph p.symm.preserves p.symm.inCollar
      p.symm.outCollar).relabelTarget q.toDiffeomorph q.preserves q.inCollar q.outCollar) =
      hcomp hA' hB' (Class.mk W) (Class.mk W') :=
    IsHComp.eq_hcomp ⟨W, W', (X.relabelSource p.symm.toDiffeomorph p.symm.preserves
      p.symm.inCollar p.symm.outCollar).relabelTarget q.toDiffeomorph q.preserves q.inCollar
      q.outCollar, j, j', rfl, rfl, rfl, h₂⟩ hA' hB'
  rw [← e, mk_relabelTarget, mk_relabelSource, hX, ← vcomp_assoc, ← vcomp_assoc]
  have hpp : vcomp (ofDiffeo p) (ofDiffeo p.symm) = Class.id A := vcomp_ofDiffeo_symm p
  rw [hpp, id_vcomp]

end Change

section Assoc

variable {S₁ T₁ : BordismB M N} {S₂ T₂ : BordismB N P} {S₃ T₃ : BordismB P Q}
  {A₁₂ B₁₂ : BordismB M P} {A₂₃ B₂₃ : BordismB N Q} {A B : BordismB M Q}
  {a₁ : S₁.carrier → A₁₂.carrier} {a₂ : S₂.carrier → A₁₂.carrier}
  {b₁ : T₁.carrier → B₁₂.carrier} {b₂ : T₂.carrier → B₁₂.carrier}
  {a₂' : S₂.carrier → A₂₃.carrier} {a₃' : S₃.carrier → A₂₃.carrier}
  {b₂' : T₂.carrier → B₂₃.carrier} {b₃' : T₃.carrier → B₂₃.carrier}
  {α₁₂ : A₁₂.carrier → A.carrier} {α₃ : S₃.carrier → A.carrier}
  {β₁₂ : B₁₂.carrier → B.carrier} {β₃ : T₃.carrier → B.carrier}

/-- **Associativity of the horizontal composition.**  The composite of three classes bracketed
to the left, for presentations of the composite bordisms bracketed to the left, is their
composite bracketed to the right for the same bordisms presented as gluings bracketed to the
right (`BordismB.IsGluing.assoc`). -/
theorem hcomp_assoc (h₁₂A : IsGluing S₁ S₂ A₁₂ a₁ a₂) (h₁₂B : IsGluing T₁ T₂ B₁₂ b₁ b₂)
    (h₂₃A : IsGluing S₂ S₃ A₂₃ a₂' a₃') (h₂₃B : IsGluing T₂ T₃ B₂₃ b₂' b₃')
    (hA : IsGluing A₁₂ S₃ A α₁₂ α₃) (hB : IsGluing B₁₂ T₃ B β₁₂ β₃) (f : Class S₁ T₁)
    (g : Class S₂ T₂) (h : Class S₃ T₃) :
    hcomp hA hB (hcomp h₁₂A h₁₂B f g) h =
      hcomp (h₁₂A.assoc h₂₃A hA) (h₁₂B.assoc h₂₃B hB) f (hcomp h₂₃A h₂₃B g h) :=
  IsHComp.eq_hcomp (IsHComp.assoc h₂₃A h₂₃B (isHComp_hcomp h₁₂A h₁₂B f g)
    (isHComp_hcomp h₂₃A h₂₃B g h) (isHComp_hcomp hA hB _ h)) _ _

end Assoc

end Class

end TwoBordism

end BordismB
