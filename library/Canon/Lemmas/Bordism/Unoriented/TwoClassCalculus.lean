/-
The vertical and the horizontal composition of classes of bordisms between bordisms as operations,
and the classes of mapping cylinders.
-/
import Canon.Bordism.Unoriented.CollarDiffeo
import Canon.Bordism.Unoriented.Glue
import Canon.Lemmas.Bordism.Unoriented.TwoCylinderGluing
import Canon.Lemmas.Bordism.Unoriented.TwoCylinderUnit
import Canon.Lemmas.Bordism.Unoriented.TwoHGlue
import Canon.Lemmas.Bordism.Unoriented.TwoHGlueAssoc
import Canon.Lemmas.Bordism.Unoriented.TwoInterchange
import Canon.Lemmas.Bordism.Unoriented.TwoMappingCylinderGluing
import Canon.Lemmas.Bordism.Unoriented.TwoMappingCylinderHGluing
import Canon.Lemmas.Bordism.Unoriented.TwoRelabel
import Canon.Lemmas.Bordism.Unoriented.TwoVGlue
import Canon.Lemmas.Bordism.Unoriented.TwoVGlueAssoc

/-!
# The calculus of classes of bordisms between bordisms

The vertical and the horizontal composite of classes of bordisms between bordisms are given as
relations (`Class.IsVComp`, `Class.IsHComp`).  Both are graphs of operations.  This file names
the operations and collects their laws in the form in which a bicategory needs them.

## Main definitions

* `Unoriented.BordismB.stdLower`, `Unoriented.BordismB.stdUpper`: one identification of two
  stacked segments with one, fixed for all vertical composites.
* `Unoriented.BordismB.TwoBordism.Class.vcomp f g`: the vertical composite.
* `Unoriented.BordismB.TwoBordism.Class.hcomp hA hB f g`: the horizontal composite, for
  presentations `hA`, `hB` of the composite bordisms as gluings.
* `Unoriented.BordismB.TwoBordism.Class.ofDiffeo p`: the class of the mapping cylinder of `p`.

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
open Set Function Manifold

namespace Unoriented

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P Q : ClosedManifold m}

/-- The map of the segment `[0, 1]` onto the lower of two stacked segments which all vertical
composites below use. -/
def stdLower : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 :=
  _root_.BordismB.stackLower (Classical.choose _root_.BordismB.exists_isCollarShift)

/-- The map of the segment `[0, 1]` onto the upper of two stacked segments which all vertical
composites below use. -/
def stdUpper : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 :=
  _root_.BordismB.stackUpper (Classical.choose _root_.BordismB.exists_isCylinderReparam)

/-- The maps `stdLower` and `stdUpper` present the cylinder over every closed manifold as two
stacked copies of itself. -/
theorem isGluing_cylinderMap_std (A : ClosedManifold m) :
    IsGluing (cylinder A) (cylinder A) (cylinder A) (cylinderMap A stdLower)
      (cylinderMap A stdUpper) :=
  isGluing_cylinder_stack A (Classical.choose_spec _root_.BordismB.exists_isCollarShift)
    (Classical.choose_spec _root_.BordismB.exists_isCylinderReparam)

/-- The shift of the line by `1`, the identity far out, by which all the squeezes of bordisms
along collars below are made. -/
def stdShift : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ :=
  Classical.choose (Manifold.exists_diffeomorph_shift_eq_id (a := 1) one_pos)

theorem strictMono_stdShift : StrictMono stdShift :=
  (Classical.choose_spec (Manifold.exists_diffeomorph_shift_eq_id (a := 1) one_pos)).1

theorem stdShift_of_le (t : ℝ) (ht : t ≤ 1) : stdShift t = t + 1 :=
  (Classical.choose_spec (Manifold.exists_diffeomorph_shift_eq_id (a := 1) one_pos)).2.1 t ht

theorem stdShift_of_le' (t : ℝ) (ht : 1 + 2 ≤ t) : stdShift t = t :=
  (Classical.choose_spec (Manifold.exists_diffeomorph_shift_eq_id (a := 1) one_pos)).2.2 t ht

/-- The reparametrisation of the segment by which all the cylinders below are put into the room
made by a squeeze. -/
def stdReparam : ℝ → ℝ :=
  Classical.choose _root_.BordismB.exists_isCylinderReparam

theorem isCylinderReparam_stdReparam : _root_.BordismB.IsCylinderReparam stdReparam :=
  Classical.choose_spec _root_.BordismB.exists_isCylinderReparam

namespace TwoBordism

namespace Class

section Vertical

variable {S T U V : BordismB M N}

/-- The vertical composition is well defined: two classes of bordisms between bordisms have one
and only one class which is their vertical composite for some, and equally for every,
identification of two stacked segments with one. -/
theorem existsUnique_vcomp (f : Class S T) (g : Class T U) :
    ∃! h : Class S U, (∃ k₁ k₂, Class.IsVComp k₁ k₂ f g h) ∧
      ∀ k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1,
        IsGluing (BordismB.cylinder M) (BordismB.cylinder M) (BordismB.cylinder M)
          (cylinderMap M k₁) (cylinderMap M k₂) →
        IsGluing (BordismB.cylinder N) (BordismB.cylinder N) (BordismB.cylinder N)
          (cylinderMap N k₁) (cylinderMap N k₂) →
        Class.IsVComp k₁ k₂ f g h := by
  obtain ⟨h, hh, hu⟩ := Class.existsUnique_isVComp (isGluing_cylinderMap_std M)
    (isGluing_cylinderMap_std N) f g
  exact ⟨h, ⟨⟨_, _, hh⟩, fun _ _ hM hN => hh.of_segments hM hN⟩,
    fun h' hh' => hu h' (hh'.2 _ _ (isGluing_cylinderMap_std M) (isGluing_cylinderMap_std N))⟩

/-- The vertical composite of two classes of bordisms between bordisms: the one class which is
the class of their vertical gluings for every identification of two stacked segments with
one. -/
def vcomp (f : Class S T) (g : Class T U) : Class S U :=
  Classical.choose (existsUnique_vcomp f g)

/-- The vertical composite is a vertical composite, for the identification `stdLower`,
`stdUpper` of two stacked segments with one. -/
theorem isVComp_vcomp (f : Class S T) (g : Class T U) :
    Class.IsVComp stdLower stdUpper f g (vcomp f g) :=
  (Classical.choose_spec (existsUnique_vcomp f g)).1.2 _ _ (isGluing_cylinderMap_std M)
    (isGluing_cylinderMap_std N)

/-- A vertical composite, for any identification of two stacked segments with one, is the
vertical composite. -/
theorem IsVComp.eq_vcomp {k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} {f : Class S T} {g : Class T U}
    {x : Class S U} (h : Class.IsVComp k₁ k₂ f g x) : x = vcomp f g :=
  (h.of_segments (isGluing_cylinderMap_std M) (isGluing_cylinderMap_std N)).unique
    (isVComp_vcomp f g)

/-- The class of the cylinder is a left unit of the vertical composition. -/
theorem id_vcomp (f : Class S T) : vcomp (Class.id S) f = f := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  obtain ⟨δ, hδ, h⟩ := W.exists_isVGluing_cylinder_left
  obtain ⟨Φ, hmono, hΦ0, hΦR⟩ := Manifold.exists_diffeomorph_shift_eq_id (a := 1) one_pos
  obtain ⟨β, hβ⟩ := _root_.BordismB.exists_isCylinderReparam
  exact (IsVComp.eq_vcomp
    ⟨_, W, W, _, _, rfl, rfl, rfl, h δ hδ le_rfl Φ hmono hΦ0 (1 + 2) hΦR β hβ⟩).symm

/-- The class of the cylinder is a right unit of the vertical composition. -/
theorem vcomp_id (f : Class S T) : vcomp f (Class.id T) = f := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  obtain ⟨δ, hδ, h⟩ := W.exists_isVGluing_cylinder_right
  obtain ⟨Φ, hmono, hΦ0, hΦR⟩ := Manifold.exists_diffeomorph_shift_eq_id (a := 1) one_pos
  obtain ⟨β, hβ⟩ := _root_.BordismB.exists_isCylinderReparam
  exact (IsVComp.eq_vcomp
    ⟨W, _, W, _, _, rfl, rfl, rfl, h δ hδ le_rfl Φ hmono hΦ0 (1 + 2) hΦR β hβ⟩).symm

/-- The vertical composition is associative. -/
theorem vcomp_assoc (f : Class S T) (g : Class T U) (h : Class U V) :
    vcomp (vcomp f g) h = vcomp f (vcomp g h) :=
  IsVComp.eq_vcomp (Class.IsVComp.assoc (isGluing_cylinderMap_std M) (isGluing_cylinderMap_std N)
    (isVComp_vcomp f g) (isVComp_vcomp g h) (isVComp_vcomp (vcomp f g) h))

/-- The class of the mapping cylinder of an isomorphism of bordisms. -/
def ofDiffeo (p : CollarDiffeo S T) : Class S T :=
  Class.mk (mappingCylinder p.toDiffeomorph p.inCollar p.outCollar)

/-- The class of the mapping cylinder of the identity is the class of the cylinder. -/
theorem ofDiffeo_refl (S : BordismB M N) : ofDiffeo (CollarDiffeo.refl S) = Class.id S :=
  (Class.mk_eq_mk_iff.2 ⟨Diffeomorph.refl _ _ _, 1, one_pos, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩).symm

/-- The mapping cylinder of a composite is the vertical composite of the mapping cylinders. -/
theorem vcomp_ofDiffeo (p : CollarDiffeo S T) (q : CollarDiffeo T U) :
    vcomp (ofDiffeo p) (ofDiffeo q) = ofDiffeo (p.trans q) :=
  (IsVComp.eq_vcomp ⟨_, _, _, _, _, rfl, rfl, rfl,
    isVGluing_mappingCylinder_stack p.toDiffeomorph p.inCollar p.outCollar q.toDiffeomorph
      q.inCollar q.outCollar (p.trans q).inCollar (p.trans q).outCollar
      (Classical.choose_spec _root_.BordismB.exists_isCollarShift)
      (Classical.choose_spec _root_.BordismB.exists_isCylinderReparam)⟩).symm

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

end Vertical

section Horizontal

variable {S T U : BordismB M N} {S' T' U' : BordismB N P} {A B C : BordismB M P}
  {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier}
  {b₂ : T'.carrier → B.carrier} {c₁ : U.carrier → C.carrier} {c₂ : U'.carrier → C.carrier}

/-- The horizontal composite of two classes of bordisms between bordisms, for presentations of
the composite bordisms `A` and `B` as gluings. -/
def hcomp (hA : IsGluing S S' A a₁ a₂) (hB : IsGluing T T' B b₁ b₂) (f : Class S T)
    (g : Class S' T') : Class A B :=
  Classical.choose (Class.existsUnique_isHComp hA hB f g)

/-- The horizontal composite is a horizontal composite. -/
theorem isHComp_hcomp (hA : IsGluing S S' A a₁ a₂) (hB : IsGluing T T' B b₁ b₂) (f : Class S T)
    (g : Class S' T') : Class.IsHComp a₁ a₂ b₁ b₂ f g (hcomp hA hB f g) :=
  (Classical.choose_spec (Class.existsUnique_isHComp hA hB f g)).1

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
  (IsHComp.eq_hcomp ⟨_, _, _, _, _, rfl, rfl, rfl,
    isHGluing_mappingCylinder hA hB φ.toDiffeomorph φ.inCollar φ.outCollar φ'.toDiffeomorph
      φ'.inCollar φ'.outCollar ψ.toDiffeomorph ψ.inCollar ψ.outCollar h₁ h₂⟩ hA hB).symm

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
  (IsHComp.eq_hcomp (Class.IsHComp.interchange (isGluing_cylinderMap_std M)
    (isGluing_cylinderMap_std N) (isGluing_cylinderMap_std P) (isHComp_hcomp hA hB f f')
    (isHComp_hcomp hB hC g g') (isVComp_vcomp f g) (isVComp_vcomp f' g')
    (isVComp_vcomp _ _)) hA hC).symm

end Horizontal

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
  have h₂ := (hG.relabelSource p.toDiffeomorph p.inCollar p.outCollar).relabelTarget
    q.toDiffeomorph q.inCollar q.outCollar
  have e₁ : (p.toDiffeomorph ∘ a₁) = a₁' := funext hp₁
  have e₂ : (p.toDiffeomorph ∘ a₂) = a₂' := funext hp₂
  have e₃ : (q.toDiffeomorph ∘ b₁) = b₁' := funext hq₁
  have e₄ : (q.toDiffeomorph ∘ b₂) = b₂' := funext hq₂
  rw [e₁, e₂, e₃, e₄] at h₂
  have e := IsHComp.eq_hcomp ⟨W, W',
    (X.relabelSource p.toDiffeomorph p.inCollar p.outCollar).relabelTarget q.toDiffeomorph
      q.inCollar q.outCollar, j, j', rfl, rfl, rfl, h₂⟩ hA' hB'
  have e₅ := IsVComp.eq_vcomp (Class.isVComp_relabelTarget (isGluing_cylinderMap_std M)
    (isGluing_cylinderMap_std P) (X.relabelSource p.toDiffeomorph p.inCollar p.outCollar)
    q.toDiffeomorph q.inCollar q.outCollar)
  have e₆ := IsVComp.eq_vcomp (Class.isVComp_relabelSource (isGluing_cylinderMap_std M)
    (isGluing_cylinderMap_std P) X p.toDiffeomorph p.inCollar p.outCollar p.symm.inCollar
    p.symm.outCollar)
  rw [← e, e₅, e₆, ← hX]
  change _ = vcomp (ofDiffeo p) (vcomp (vcomp (ofDiffeo p.symm) (Class.mk X)) (ofDiffeo q))
  rw [← vcomp_assoc, ← vcomp_assoc, vcomp_ofDiffeo_symm, id_vcomp]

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
right (`Unoriented.BordismB.IsGluing.assoc`). -/
theorem hcomp_assoc (h₁₂A : IsGluing S₁ S₂ A₁₂ a₁ a₂) (h₁₂B : IsGluing T₁ T₂ B₁₂ b₁ b₂)
    (h₂₃A : IsGluing S₂ S₃ A₂₃ a₂' a₃') (h₂₃B : IsGluing T₂ T₃ B₂₃ b₂' b₃')
    (hA : IsGluing A₁₂ S₃ A α₁₂ α₃) (hB : IsGluing B₁₂ T₃ B β₁₂ β₃) (f : Class S₁ T₁)
    (g : Class S₂ T₂) (h : Class S₃ T₃) :
    hcomp hA hB (hcomp h₁₂A h₁₂B f g) h =
      hcomp (h₁₂A.assoc h₂₃A hA) (h₁₂B.assoc h₂₃B hB) f (hcomp h₂₃A h₂₃B g h) := by
  obtain ⟨W₁, rfl⟩ := f.exists_rep
  obtain ⟨W₂, rfl⟩ := g.exists_rep
  obtain ⟨W₃, rfl⟩ := h.exists_rep
  obtain ⟨X₁₂, i₁, i₂, h₁₂⟩ := exists_isHGluing h₁₂A h₁₂B W₁ W₂
  obtain ⟨X₂₃, l₂, l₃, h₂₃⟩ := exists_isHGluing h₂₃A h₂₃B W₂ W₃
  obtain ⟨Z, k₁₂, k₃, hZ⟩ := exists_isHGluing hA hB X₁₂ W₃
  have e₁₂ := IsHComp.eq_hcomp ⟨W₁, W₂, X₁₂, i₁, i₂, rfl, rfl, rfl, h₁₂⟩ h₁₂A h₁₂B
  have e₂₃ := IsHComp.eq_hcomp ⟨W₂, W₃, X₂₃, l₂, l₃, rfl, rfl, rfl, h₂₃⟩ h₂₃A h₂₃B
  obtain ⟨d, -, -, hd⟩ := h₁₂.exists_assoc h₂₃ hZ
  rw [← IsHComp.eq_hcomp ⟨X₁₂, W₃, Z, k₁₂, k₃, e₁₂, rfl, rfl, hZ⟩ hA hB]
  exact IsHComp.eq_hcomp ⟨W₁, X₂₃, Z, _, d, rfl, e₂₃, rfl, hd⟩ _ _

end Assoc

end Class

end TwoBordism

end BordismB

end

end Unoriented
