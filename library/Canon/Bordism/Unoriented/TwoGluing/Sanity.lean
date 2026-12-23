/-
Tests for the recognition principles for gluings of bordisms between bordisms.
-/
import Canon.Bordism.Unoriented.TwoGluing
import Canon.Bordism.Unoriented.TwoMappingCylinder
import Canon.Bordism.Unoriented.Monoidal
import Canon.Bordism.Unoriented.Glue
import Canon.Bordism.TwoGluing
import Canon.Lemmas.Bordism.TwoForget
import Canon.Lemmas.Bordism.Unoriented.TwoCollar
import Canon.Lemmas.Bordism.Unoriented.TwoCylinderGluing
import Canon.Lemmas.Bordism.Unoriented.TwoCylinderUnit
import Canon.Lemmas.Bordism.Unoriented.TwoExchange
import Canon.Lemmas.Bordism.Unoriented.TwoGluingUnique
import Canon.Lemmas.Bordism.Unoriented.TwoMappingCylinderGluing
import Canon.Lemmas.Bordism.Unoriented.TwoMappingCylinderHGluing
import Canon.Lemmas.Bordism.Unoriented.TwoHGlue
import Canon.Lemmas.Bordism.Unoriented.TwoVGlue
import Canon.Lemmas.Bordism.Unoriented.TwoVGlueAssoc
import Canon.Lemmas.Bordism.Unoriented.TwoVGlueClosed
import Canon.Lemmas.Bordism.Unoriented.TwoVGlueSegments
import Canon.Lemmas.Bordism.FaceCollar

/-!
# Tests for `Canon.Bordism.Unoriented.TwoGluing`

Vertical gluings.  Example: two copies of the cylinder `[0, 1] × S` over a bordism `S`, stacked,
make the cylinder again, the first copy filling the part below the seam and the second the part
above; so the identity 2-morphism of `S` is the vertical composite of itself with itself.
Properties of every vertical gluing: the target face of the first piece is glued to the source
face of the second, point by point; the source face of the gluing lies in the first piece only
and its target face in the second only; the gluing has a point exactly when a piece has one;
when the ends have points, the sides are glued by an identification of two stacked segments with
one which sends `0` of the first segment to `0`, `1` of the second to `1`, and identifies the
end of the first with the start of the second and nothing else.
Failure: the identity maps do not present a cylinder with points as a vertical gluing of two
copies of itself.

Vertical composition.  It is single valued: two vertical composites of the same classes, for the
same identification of two stacked segments with one, are equal.  It is an operation: for one
identification which serves all dimensions and manifolds, any two classes of bordisms which
share a face have one and only one vertical composite.  Values, for this identification: the
composite of the identity 2-morphism of `S` with itself is this identity and nothing else; the
composite of the classes of the mapping cylinders of two diffeomorphisms is the class of the
mapping cylinder of their composite and nothing else.  The vertical composition does not depend
on the identification of the segments: two pairs of maps which both present the cylinders over
`M` and over `N` as gluings of two copies of themselves give the same composites, and between
closed bordisms, where there are no sides, any two pairs of maps do.  Between closed bordisms
the class of the exchange of two copies of a bordism, which is not an identity, composed with
itself is the identity.
Unit laws: the vertical composite of the identity 2-morphism of the source with a class, and of
a class with the identity 2-morphism of the target, is the class itself and nothing else.
Associativity: if `fg` is the vertical composite of `f` and `g`, and `gh` that of `g` and `h`,
the vertical composites of `fg` with `h` are the vertical composites of `f` with `gh`.
So the bordisms from `M` to `N` and the classes of bordisms between them form a category, with
the identity 2-morphisms as identities and the vertical composition as composition.

Horizontal gluings.  Example: for a gluing `A` of the bordisms `S` and `S'` along `N`, the
cylinder `[0, 1] × A` is the horizontal gluing of the cylinders over `S` and over `S'` along the
side `[0, 1] × N`; so the identity 2-morphisms of `S` and `S'` compose horizontally to the
identity 2-morphism of `A`.  The hypothesis is met: the cylinder over a closed manifold is a
gluing of two copies of itself.  Properties of every horizontal gluing: the two pieces are glued
along their sides over `N`, point by point, and the source and the target of the gluing are
gluings of the sources and of the targets.  Failure: the identity maps do not present a cylinder
with points as a horizontal gluing of two copies of itself.  Horizontal composition is single
valued as well, and it is an operation: for any presentations of gluings of the sources and of
the targets, which always exist, any two classes of bordisms have one and only one horizontal
composite.  Values: any two composable bordisms have a gluing for which the composite of the
two identities is the identity and nothing else; the composite of the classes of the mapping
cylinders of two diffeomorphisms `φ : S ≃ T` and `φ' : S' ≃ T'` is the class of the mapping
cylinder of the glued diffeomorphism and nothing else, and such gluings and such a glued
diffeomorphism always exist.

Oriented bordisms.  The gluings of oriented bordisms between bordisms,
`BordismB.TwoBordism.IsVerticalGluing` and `BordismB.TwoBordism.IsHorizontalGluing`, lie over
the gluings here: a vertical gluing of the underlying bordisms whose maps preserve orientation
is a vertical gluing of oriented bordisms, and a horizontal one a horizontal gluing; between closed
bordisms the classes under a vertical gluing of oriented bordisms compose vertically; the classes
under a horizontal gluing of oriented bordisms compose horizontally.
-/

namespace Unoriented

namespace BordismB.TwoGluingSanity

open scoped Manifold ContDiff
open Set Function Manifold _root_.BordismB TwoBordism

variable {m : ℕ} {M N P : ClosedManifold m}

/-! ### Vertical gluings -/

section Vertical

variable {S T U : BordismB M N} {k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
  {W₁ : TwoBordism S T} {W₂ : TwoBordism T U} {X : TwoBordism S U}
  {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- Two copies of the cylinder over a bordism `S`, stacked, make the cylinder: the maps
`(u, p) ↦ (stackLower σ u, p)` and `(u, p) ↦ (stackUpper β u, p)`, for a collar shift `σ` and a
cylinder reparametrisation `β`, present `[0, 1] × S` as a vertical gluing of two copies of
itself, whose sides are glued by `stackLower σ` and `stackUpper β`. -/
theorem isVGluing_cylinder_stack (S : BordismB M N) {σ β : ℝ → ℝ} (hσ : IsCollarShift σ)
    (hβ : IsCylinderReparam β) :
    IsVGluing (stackLower σ) (stackUpper β) (TwoBordism.cylinder S) (TwoBordism.cylinder S)
      (TwoBordism.cylinder S) (Prod.map (stackLower σ) id) (Prod.map (stackUpper β) id) :=
  ⟨⟨continuous_prodMap_stackLower (𝓡∂ (m + 1)) hσ, continuous_prodMap_stackUpper hβ⟩,
    ⟨injective_prodMap_stackLower hσ, injective_prodMap_stackUpper hβ⟩,
    ⟨range_prodMap_stackLower_union hσ hβ, prodMap_stackLower_eq_prodMap_stackUpper_iff hσ hβ⟩,
    fun _ hw => isLocalDiffeomorphAt_prodMap_stackLower (𝓡∂ (m + 1)) hσ hw,
    fun _ hw => isLocalDiffeomorphAt_prodMap_stackUpper (𝓡∂ (m + 1)) hβ hw,
    isLocalDiffeomorphAt_stackBicollar (𝓡∂ (m + 1)) hσ hβ,
    ⟨1, one_pos, fun p _ => prodMap_stackLower_cylinderInCollar σ p⟩,
    ⟨1 / 14, by norm_num, fun p hp => prodMap_stackUpper_cylinderOutCollar hβ p hp.le⟩,
    isGluing_cylinder_stack M hσ hβ, isGluing_cylinder_stack N hσ hβ,
    1, one_pos, fun p _ => prodMap_cylinder_inCollar S (stackLower σ) p,
    fun p _ => prodMap_cylinder_inCollar S (stackUpper β) p,
    fun p _ => prodMap_cylinder_outCollar S (stackLower σ) p,
    fun p _ => prodMap_cylinder_outCollar S (stackUpper β) p⟩

/-- The cylinder over a bordism is a vertical gluing of two copies of itself, for some
identification of two stacked segments with one. -/
theorem exists_isVGluing_cylinder (S : BordismB M N) :
    ∃ (k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1)
      (j₁ j₂ : (TwoBordism.cylinder S).carrier → (TwoBordism.cylinder S).carrier),
      IsVGluing k₁ k₂ (TwoBordism.cylinder S) (TwoBordism.cylinder S) (TwoBordism.cylinder S)
        j₁ j₂ := by
  obtain ⟨σ, hσ⟩ := exists_isCollarShift
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  exact ⟨_, _, _, _, isVGluing_cylinder_stack S hσ hβ⟩

/-- The identity 2-morphism of a bordism is the vertical composite of itself with itself, for
the identification of two stacked segments with one given by a collar shift `σ` and a cylinder
reparametrisation `β`. -/
theorem isVComp_id_id (S : BordismB M N) {σ β : ℝ → ℝ} (hσ : IsCollarShift σ)
    (hβ : IsCylinderReparam β) :
    Class.IsVComp (stackLower σ) (stackUpper β) (Class.id S) (Class.id S) (Class.id S) :=
  ⟨TwoBordism.cylinder S, TwoBordism.cylinder S, TwoBordism.cylinder S, _, _, rfl, rfl, rfl,
    isVGluing_cylinder_stack S hσ hβ⟩

/-- Vertical composition of classes is single valued: two vertical composites of the same two
classes, for the same identification of two stacked segments with one, are equal. -/
theorem isVComp_unique {f : Class S T} {g : Class T U} {h h' : Class S U}
    (H : Class.IsVComp k₁ k₂ f g h) (H' : Class.IsVComp k₁ k₂ f g h') : h = h' :=
  H.unique H'

/-- The vertical composite of the identity 2-morphism of a bordism with itself is this identity
and nothing else. -/
theorem isVComp_id_id_iff (S : BordismB M N) {σ β : ℝ → ℝ} (hσ : IsCollarShift σ)
    (hβ : IsCylinderReparam β) (h : Class S S) :
    Class.IsVComp (stackLower σ) (stackUpper β) (Class.id S) (Class.id S) h ↔ h = Class.id S :=
  ⟨fun H => H.unique (isVComp_id_id S hσ hβ), fun e => e ▸ isVComp_id_id S hσ hβ⟩

/-- The vertical composite of the classes of the mapping cylinders of two diffeomorphisms of
bordisms `φ : S ≃ T` and `χ : T ≃ U` is the class of the mapping cylinder of `χ ∘ φ` and
nothing else. -/
theorem isVComp_mappingCylinder_iff {σ β : ℝ → ℝ} (hσ : IsCollarShift σ)
    (hβ : IsCylinderReparam β)
    (φ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier)
    (hφin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      φ (S.inCollar p) = T.inCollar p)
    (hφout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      φ (S.outCollar p) = T.outCollar p)
    (χ : T.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ U.carrier)
    (hχin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      χ (T.inCollar p) = U.inCollar p)
    (hχout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      χ (T.outCollar p) = U.outCollar p)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      (φ.trans χ) (S.inCollar p) = U.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      (φ.trans χ) (S.outCollar p) = U.outCollar p) (h : Class S U) :
    Class.IsVComp (stackLower σ) (stackUpper β)
        (Class.mk (TwoBordism.mappingCylinder φ hφin hφout))
        (Class.mk (TwoBordism.mappingCylinder χ hχin hχout)) h ↔
      h = Class.mk (TwoBordism.mappingCylinder (φ.trans χ) hin hout) := by
  have H : Class.IsVComp (stackLower σ) (stackUpper β)
      (Class.mk (TwoBordism.mappingCylinder φ hφin hφout))
      (Class.mk (TwoBordism.mappingCylinder χ hχin hχout))
      (Class.mk (TwoBordism.mappingCylinder (φ.trans χ) hin hout)) :=
    ⟨_, _, _, _, _, rfl, rfl, rfl,
      isVGluing_mappingCylinder_stack φ hφin hφout χ hχin hχout hin hout hσ hβ⟩
  exact ⟨fun H' => H'.unique H, fun e => e ▸ H⟩

/-- Vertical composition is an operation on classes, for the identification of two stacked
segments with one given by a collar shift `σ` and a cylinder reparametrisation `β`: any two
classes of bordisms between bordisms which share a face, with or without sides, have one and
only one vertical composite. -/
theorem existsUnique_isVComp {σ β : ℝ → ℝ} (hσ : IsCollarShift σ) (hβ : IsCylinderReparam β)
    (f : Class S T) (g : Class T U) :
    ∃! h : Class S U, Class.IsVComp (stackLower σ) (stackUpper β) f g h :=
  Class.existsUnique_isVComp (isGluing_cylinder_stack M hσ hβ) (isGluing_cylinder_stack N hσ hβ)
    f g

/-- There is an identification of two stacked segments with one, the same in every dimension
and over all manifolds, for which the vertical composition is an operation with the values
above: any two classes which share a face have one and only one composite; the composite of the
identity 2-morphism of a bordism with itself is this identity and nothing else; and the
composite of the classes of the mapping cylinders of two diffeomorphisms `φ : S ≃ T` and
`χ : T ≃ U` is the class of the mapping cylinder of `χ ∘ φ` and nothing else. -/
theorem exists_segments_isVComp :
    ∃ k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1,
      (∀ (m : ℕ) (M N : ClosedManifold m) (S T U : BordismB M N) (f : Class S T)
        (g : Class T U), ∃! h : Class S U, Class.IsVComp k₁ k₂ f g h) ∧
      (∀ (m : ℕ) (M N : ClosedManifold m) (S : BordismB M N) (h : Class S S),
        Class.IsVComp k₁ k₂ (Class.id S) (Class.id S) h ↔ h = Class.id S) ∧
      ∀ (m : ℕ) (M N : ClosedManifold m) (S T U : BordismB M N)
        (φ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier)
        (hφin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
          φ (S.inCollar p) = T.inCollar p)
        (hφout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
          φ (S.outCollar p) = T.outCollar p)
        (χ : T.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ U.carrier)
        (hχin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
          χ (T.inCollar p) = U.inCollar p)
        (hχout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
          χ (T.outCollar p) = U.outCollar p)
        (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
          (φ.trans χ) (S.inCollar p) = U.inCollar p)
        (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
          (φ.trans χ) (S.outCollar p) = U.outCollar p) (h : Class S U),
        Class.IsVComp k₁ k₂ (Class.mk (TwoBordism.mappingCylinder φ hφin hφout))
            (Class.mk (TwoBordism.mappingCylinder χ hχin hχout)) h ↔
          h = Class.mk (TwoBordism.mappingCylinder (φ.trans χ) hin hout) := by
  obtain ⟨σ, hσ⟩ := exists_isCollarShift
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  exact ⟨stackLower σ, stackUpper β, fun m M N S T U f g => existsUnique_isVComp hσ hβ f g,
    fun m M N S h => isVComp_id_id_iff S hσ hβ h,
    fun m M N S T U φ hφin hφout χ hχin hχout hin hout h =>
      isVComp_mappingCylinder_iff hσ hβ φ hφin hφout χ hχin hχout hin hout h⟩

/-- Between closed bordisms the vertical composition is an operation: for empty `M` and `N`,
two classes of bordisms which share a face have one and only one vertical composite, whatever
the maps of the segment are. -/
theorem existsUnique_isVComp_of_isEmpty [IsEmpty M.carrier] [IsEmpty N.carrier]
    (k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) (f : Class S T) (g : Class T U) :
    ∃! h : Class S U, Class.IsVComp k₁ k₂ f g h := by
  obtain ⟨h, H⟩ := Class.exists_isVComp_of_isEmpty k₁ k₂ f g
  exact ⟨h, H, fun h' H' => H'.unique H⟩

/-- Between closed bordisms the vertical composition does not depend on the identification of
two stacked segments with one: for empty `M` and `N` there are no sides to be glued. -/
theorem isVComp_iff_of_isEmpty [IsEmpty M.carrier] [IsEmpty N.carrier]
    (k₁ k₂ k₁' k₂' : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) (f : Class S T) (g : Class T U)
    (h : Class S U) : Class.IsVComp k₁ k₂ f g h ↔ Class.IsVComp k₁' k₂' f g h :=
  ⟨fun H => H.of_isEmpty k₁' k₂', fun H => H.of_isEmpty k₁ k₂⟩

/-- The vertical composite does not depend on the identification of two stacked segments with
one, with or without sides: if the pairs `k₁`, `k₂` and `k₁'`, `k₂'` both present the cylinders
over `M` and over `N` as gluings of two copies of themselves, a class is the vertical composite
of `f` and `g` for the first pair exactly when it is for the second. -/
theorem isVComp_iff_of_isGluing {k₁' k₂' : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
    (hM : IsGluing (BordismB.cylinder M) (BordismB.cylinder M) (BordismB.cylinder M)
      (cylinderMap M k₁) (cylinderMap M k₂))
    (hN : IsGluing (BordismB.cylinder N) (BordismB.cylinder N) (BordismB.cylinder N)
      (cylinderMap N k₁) (cylinderMap N k₂))
    (hM' : IsGluing (BordismB.cylinder M) (BordismB.cylinder M) (BordismB.cylinder M)
      (cylinderMap M k₁') (cylinderMap M k₂'))
    (hN' : IsGluing (BordismB.cylinder N) (BordismB.cylinder N) (BordismB.cylinder N)
      (cylinderMap N k₁') (cylinderMap N k₂'))
    (f : Class S T) (g : Class T U) (h : Class S U) :
    Class.IsVComp k₁ k₂ f g h ↔ Class.IsVComp k₁' k₂' f g h :=
  Class.isVComp_iff_of_isGluing hM hN hM' hN' f g h

/-- The identifications of two stacked segments with one given by collar shifts `σ`, `σ'` and
cylinder reparametrisations `β`, `β'` give the same vertical composites. -/
theorem isVComp_stack_iff {σ β σ' β' : ℝ → ℝ} (hσ : IsCollarShift σ) (hβ : IsCylinderReparam β)
    (hσ' : IsCollarShift σ') (hβ' : IsCylinderReparam β') (f : Class S T) (g : Class T U)
    (h : Class S U) :
    Class.IsVComp (stackLower σ) (stackUpper β) f g h ↔
      Class.IsVComp (stackLower σ') (stackUpper β') f g h :=
  Class.isVComp_iff_of_isGluing (isGluing_cylinder_stack M hσ hβ)
    (isGluing_cylinder_stack N hσ hβ) (isGluing_cylinder_stack M hσ' hβ')
    (isGluing_cylinder_stack N hσ' hβ') f g h

/-- **Left unit law.**  The identity 2-morphism of the source is a unit of the vertical
composition: for an identification `k₁`, `k₂` of two stacked segments with one which presents
the cylinders over `M` and over `N` as gluings of two copies of themselves, the vertical
composite of the identity of `S` with a class `f` of bordisms from `S` to `T` is `f` and nothing
else. -/
theorem isVComp_id_left_iff
    (hM : IsGluing (BordismB.cylinder M) (BordismB.cylinder M) (BordismB.cylinder M)
      (cylinderMap M k₁) (cylinderMap M k₂))
    (hN : IsGluing (BordismB.cylinder N) (BordismB.cylinder N) (BordismB.cylinder N)
      (cylinderMap N k₁) (cylinderMap N k₂))
    (f g : Class S T) : Class.IsVComp k₁ k₂ (Class.id S) f g ↔ g = f := by
  have key : Class.IsVComp k₁ k₂ (Class.id S) f f := by
    obtain ⟨W, rfl⟩ := f.exists_rep
    obtain ⟨δ, hδ, h⟩ := W.exists_isVGluing_cylinder_left
    obtain ⟨Φ, hmono, hΦ0, hΦR⟩ := Manifold.exists_diffeomorph_shift_eq_id (a := 1) one_pos
    obtain ⟨β, hβ⟩ := exists_isCylinderReparam
    exact Class.IsVComp.of_segments
      ⟨_, W, W, _, _, rfl, rfl, rfl, h δ hδ le_rfl Φ hmono hΦ0 (1 + 2) hΦR β hβ⟩ hM hN
  exact ⟨fun h => h.unique key, fun h => h ▸ key⟩

/-- **Right unit law.**  The identity 2-morphism of the target is a unit of the vertical
composition: for an identification `k₁`, `k₂` of two stacked segments with one which presents
the cylinders over `M` and over `N` as gluings of two copies of themselves, the vertical
composite of a class `f` of bordisms from `S` to `T` with the identity of `T` is `f` and nothing
else. -/
theorem isVComp_id_right_iff
    (hM : IsGluing (BordismB.cylinder M) (BordismB.cylinder M) (BordismB.cylinder M)
      (cylinderMap M k₁) (cylinderMap M k₂))
    (hN : IsGluing (BordismB.cylinder N) (BordismB.cylinder N) (BordismB.cylinder N)
      (cylinderMap N k₁) (cylinderMap N k₂))
    (f g : Class S T) : Class.IsVComp k₁ k₂ f (Class.id T) g ↔ g = f := by
  have key : Class.IsVComp k₁ k₂ f (Class.id T) f := by
    obtain ⟨W, rfl⟩ := f.exists_rep
    obtain ⟨δ, hδ, h⟩ := W.exists_isVGluing_cylinder_right
    obtain ⟨Φ, hmono, hΦ0, hΦR⟩ := Manifold.exists_diffeomorph_shift_eq_id (a := 1) one_pos
    obtain ⟨β, hβ⟩ := exists_isCylinderReparam
    exact Class.IsVComp.of_segments
      ⟨W, _, W, _, _, rfl, rfl, rfl, h δ hδ le_rfl Φ hmono hΦ0 (1 + 2) hΦR β hβ⟩ hM hN
  exact ⟨fun h => h.unique key, fun h => h ▸ key⟩

/-- For the identification of two stacked segments with one given by a collar shift `σ` and a
cylinder reparametrisation `β`, the identity 2-morphisms are units of the vertical composition
on both sides. -/
theorem isVComp_stack_id {σ β : ℝ → ℝ} (hσ : IsCollarShift σ) (hβ : IsCylinderReparam β)
    (f : Class S T) :
    Class.IsVComp (stackLower σ) (stackUpper β) (Class.id S) f f ∧
      Class.IsVComp (stackLower σ) (stackUpper β) f (Class.id T) f :=
  ⟨(isVComp_id_left_iff (isGluing_cylinder_stack M hσ hβ) (isGluing_cylinder_stack N hσ hβ)
      f f).2 rfl,
    (isVComp_id_right_iff (isGluing_cylinder_stack M hσ hβ) (isGluing_cylinder_stack N hσ hβ)
      f f).2 rfl⟩

/-- **Vertical composition is associative.**  For an identification `k₁`, `k₂` of two stacked
segments with one which presents the cylinders over `M` and over `N` as gluings of two copies of
themselves, let `fg` be the vertical composite of `f` and `g`, and `gh` that of `g` and `h`.
Then the vertical composites of `fg` with `h` are the vertical composites of `f` with `gh`. -/
theorem isVComp_assoc {V : BordismB M N}
    (hM : IsGluing (BordismB.cylinder M) (BordismB.cylinder M) (BordismB.cylinder M)
      (cylinderMap M k₁) (cylinderMap M k₂))
    (hN : IsGluing (BordismB.cylinder N) (BordismB.cylinder N) (BordismB.cylinder N)
      (cylinderMap N k₁) (cylinderMap N k₂))
    (f : Class S T) (g : Class T U) (h : Class U V) (fg : Class S U) (gh : Class T V)
    (hfg : Class.IsVComp k₁ k₂ f g fg) (hgh : Class.IsVComp k₁ k₂ g h gh) (x : Class S V) :
    Class.IsVComp k₁ k₂ fg h x ↔ Class.IsVComp k₁ k₂ f gh x := by
  refine ⟨fun hx => Class.IsVComp.assoc hM hN hfg hgh hx, fun hx => ?_⟩
  obtain ⟨y, hy⟩ := Class.exists_isVComp hM hN fg h
  rw [hx.unique (Class.IsVComp.assoc hM hN hfg hgh hy)]
  exact hy

/-- **The morphism categories of the bordism bicategory.**  The bordisms from `M` to `N` are
the objects of a category whose morphisms from `S` to `T` are the classes of bordisms from `S`
to `T`: its identities are the identity 2-morphisms, and its composition is the vertical
composition, for every identification of two stacked segments with one which presents the
cylinders over `M` and over `N` as gluings of two copies of themselves. -/
theorem exists_category_isVComp (M N : ClosedManifold m) :
    ∃ (C : CategoryTheory.Category.{1, 1} (BordismB M N))
      (e : ∀ S T : BordismB M N, C.Hom S T ≃ Class S T),
      (∀ S : BordismB M N, e S S (C.id S) = Class.id S) ∧
      ∀ k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1,
        IsGluing (BordismB.cylinder M) (BordismB.cylinder M) (BordismB.cylinder M)
          (cylinderMap M k₁) (cylinderMap M k₂) →
        IsGluing (BordismB.cylinder N) (BordismB.cylinder N) (BordismB.cylinder N)
          (cylinderMap N k₁) (cylinderMap N k₂) →
        ∀ (S T U : BordismB M N) (f : C.Hom S T) (g : C.Hom T U),
          Class.IsVComp k₁ k₂ (e S T f) (e T U g) (e S U (C.comp f g)) := by
  obtain ⟨σ, hσ⟩ := exists_isCollarShift
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  have hM := isGluing_cylinder_stack M hσ hβ
  have hN := isGluing_cylinder_stack N hσ hβ
  have hcomp : ∀ {S T U : BordismB M N} (f : Class S T) (g : Class T U),
      Class.IsVComp (stackLower σ) (stackUpper β) f g (Class.exists_isVComp hM hN f g).choose :=
    fun f g => (Class.exists_isVComp hM hN f g).choose_spec
  refine ⟨{ Hom := fun S T => Class S T
            id := fun S => Class.id S
            comp := fun f g => (Class.exists_isVComp hM hN f g).choose
            id_comp := fun f => (isVComp_id_left_iff hM hN f _).1 (hcomp _ f)
            comp_id := fun f => (isVComp_id_right_iff hM hN f _).1 (hcomp f _)
            assoc := fun f g h =>
              (Class.IsVComp.assoc hM hN (hcomp f g) (hcomp g h) (hcomp _ h)).unique
                (hcomp f _) },
    fun S T => _root_.Equiv.refl _, fun S => rfl, fun k₁ k₂ hM' hN' S T U f g => ?_⟩
  exact (hcomp f g).of_segments hM' hN'

/-- Over two copies of a closed manifold `S` with a point, the class of the mapping cylinder of
the exchange of the two copies is not the identity 2-morphism. -/
theorem mk_mappingCylinder_sumComm_ne_id (S : BordismB M N) [IsEmpty M.carrier]
    [IsEmpty N.carrier] [Nonempty S.carrier] :
    Class.mk (TwoBordism.mappingCylinder (S := S.sum S) (T := S.sum S)
        (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier) (sumComm_inCollar_of_isEmpty S)
        (sumComm_outCollar_of_isEmpty S)) ≠ Class.id (S.sum S) :=
  Class.mk_mappingCylinder_sumComm_ne_id S

/-- Over two copies of a closed manifold `S`, the class of the mapping cylinder of the exchange
of the two copies, composed vertically with itself, is the identity 2-morphism and nothing
else, whatever the maps of the segment are: the exchange is its own inverse. -/
theorem isVComp_sumComm_sumComm_iff (S : BordismB M N) [IsEmpty M.carrier] [IsEmpty N.carrier]
    (k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) (h : Class (S.sum S) (S.sum S)) :
    Class.IsVComp k₁ k₂
        (Class.mk (TwoBordism.mappingCylinder (S := S.sum S) (T := S.sum S)
          (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier)
          (sumComm_inCollar_of_isEmpty S) (sumComm_outCollar_of_isEmpty S)))
        (Class.mk (TwoBordism.mappingCylinder (S := S.sum S) (T := S.sum S)
          (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier)
          (sumComm_inCollar_of_isEmpty S) (sumComm_outCollar_of_isEmpty S))) h ↔
      h = Class.id (S.sum S) := by
  have hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (M.sum M).carrier, p.1.1 0 < ε →
      ((Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier).trans
        (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier)) ((S.sum S).inCollar p) =
          (S.sum S).inCollar p :=
    ⟨1, one_pos, fun p _ => by rcases p.2 with y | y <;> exact isEmptyElim y⟩
  have hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (N.sum N).carrier, p.1.1 0 < ε →
      ((Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier).trans
        (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier)) ((S.sum S).outCollar p) =
          (S.sum S).outCollar p :=
    ⟨1, one_pos, fun p _ => by rcases p.2 with y | y <;> exact isEmptyElim y⟩
  have e : Class.mk (TwoBordism.mappingCylinder (S := S.sum S) (T := S.sum S)
      ((Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier).trans
        (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier)) hin hout) =
        Class.id (S.sum S) :=
    Class.mk_eq_mk_iff.2 ⟨Diffeomorph.refl _ _ _, 1, one_pos, fun _ _ => rfl,
      fun p _ => congrArg (fun q => (TwoBordism.cylinder (S.sum S)).targetCollar (p.1, q))
        (by rcases p.2 with x | x <;> rfl), fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨σ, hσ⟩ := exists_isCollarShift
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  have hM : IsEmpty (M.sum M).carrier := (inferInstance : IsEmpty (M.carrier ⊕ M.carrier))
  have hN : IsEmpty (N.sum N).carrier := (inferInstance : IsEmpty (N.carrier ⊕ N.carrier))
  exact (isVComp_iff_of_isEmpty k₁ k₂ (stackLower σ) (stackUpper β) _ _ h).trans
    ((isVComp_mappingCylinder_iff (S := S.sum S) (T := S.sum S) (U := S.sum S) hσ hβ
      (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier) (sumComm_inCollar_of_isEmpty S)
      (sumComm_outCollar_of_isEmpty S) (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier)
      (sumComm_inCollar_of_isEmpty S) (sumComm_outCollar_of_isEmpty S) hin hout h).trans
        ⟨fun H => H.trans e, fun H => H.trans e.symm⟩)

/-- In a vertical gluing, the target face of the first piece is glued to the source face of the
second, point by point. -/
theorem targetCollar_zero_eq_sourceCollar_zero (h : IsVGluing k₁ k₂ W₁ W₂ X j₁ j₂)
    (q : T.carrier) :
    j₁ (W₁.targetCollar (halfLineMk 0, q)) = j₂ (W₂.sourceCollar (halfLineMk 0, q)) :=
  (h.2.2.1.2 _ _).2 ⟨q, rfl, rfl⟩

/-- In a vertical gluing, the two pieces meet in the middle bordism only: a point of the first
piece which is also in the second lies on the target face of the first piece. -/
theorem mem_range_targetCollar_of_eq (h : IsVGluing k₁ k₂ W₁ W₂ X j₁ j₂) {w₁ : W₁.carrier}
    {w₂ : W₂.carrier} (hw : j₁ w₁ = j₂ w₂) : w₁ ∈ W₁.targetCollar '' {p | p.1.1 0 = 0} := by
  obtain ⟨q, rfl, -⟩ := (h.2.2.1.2 _ _).1 hw
  exact ⟨(halfLineMk 0, q), by simp [halfLineMk], rfl⟩

/-- The source face of a vertical gluing lies in the first piece only. -/
theorem sourceCollar_zero_notMem_range (h : IsVGluing k₁ k₂ W₁ W₂ X j₁ j₂) (p : S.carrier) :
    X.sourceCollar (halfLineMk 0, p) ∈ range j₁ ∧ X.sourceCollar (halfLineMk 0, p) ∉ range j₂ := by
  obtain ⟨ε, hε, hs⟩ := h.2.2.2.2.2.2.1
  have h0 : j₁ (W₁.sourceCollar (halfLineMk 0, p)) = X.sourceCollar (halfLineMk 0, p) :=
    hs _ (by simpa [halfLineMk] using hε)
  refine ⟨⟨_, h0⟩, ?_⟩
  rintro ⟨w₂, hw₂⟩
  obtain ⟨q, hq, -⟩ := (h.2.2.1.2 _ _).1 (h0.trans hw₂.symm)
  exact Set.disjoint_left.1 W₁.disjoint_range_sourceCollar_targetCollar ⟨_, rfl⟩ ⟨_, hq.symm⟩

/-- The target face of a vertical gluing lies in the second piece only. -/
theorem targetCollar_zero_notMem_range (h : IsVGluing k₁ k₂ W₁ W₂ X j₁ j₂) (p : U.carrier) :
    X.targetCollar (halfLineMk 0, p) ∈ range j₂ ∧ X.targetCollar (halfLineMk 0, p) ∉ range j₁ := by
  obtain ⟨ε, hε, ht⟩ := h.2.2.2.2.2.2.2.1
  have h0 : j₂ (W₂.targetCollar (halfLineMk 0, p)) = X.targetCollar (halfLineMk 0, p) :=
    ht _ (by simpa [halfLineMk] using hε)
  refine ⟨⟨_, h0⟩, ?_⟩
  rintro ⟨w₁, hw₁⟩
  obtain ⟨q, -, hq⟩ := (h.2.2.1.2 _ _).1 (hw₁.trans h0.symm)
  exact Set.disjoint_left.1 W₂.disjoint_range_sourceCollar_targetCollar ⟨_, hq.symm⟩ ⟨_, rfl⟩

/-- A vertical gluing has a point exactly when one of the two pieces has one. -/
theorem nonempty_iff_of_isVGluing (h : IsVGluing k₁ k₂ W₁ W₂ X j₁ j₂) :
    Nonempty X.carrier ↔ Nonempty W₁.carrier ∨ Nonempty W₂.carrier := by
  constructor
  · rintro ⟨x⟩
    have hx : x ∈ range j₁ ∪ range j₂ := by rw [h.2.2.1.1]; exact mem_univ x
    rcases hx with ⟨w, -⟩ | ⟨w, -⟩
    · exact Or.inl ⟨w⟩
    · exact Or.inr ⟨w⟩
  · rintro (hw | hw)
    · exact hw.map j₁
    · exact hw.map j₂

/-- The collar of the end `{0} × X` of the cylinder `[0, 1] × X` starts at the points
`(0, x)`. -/
theorem cylinderInCollar_halfLineMk_zero (X : Type) (x : X) :
    cylinderInCollar X (halfLineMk 0, x) = (0, x) := by
  have h : halfLineCoord (halfLineMk 0) = 0 := by simp [halfLineCoord, halfLineMk]
  simp [cylinderInCollar, h, collarProfile_zero]

/-- The collar of the end `{1} × X` of the cylinder `[0, 1] × X` starts at the points
`(1, x)`. -/
theorem cylinderOutCollar_halfLineMk_zero (X : Type) (x : X) :
    cylinderOutCollar X (halfLineMk 0, x) = (1, x) := by
  have h : halfLineCoord (halfLineMk 0) = 0 := by simp [halfLineCoord, halfLineMk]
  simp [cylinderOutCollar, h, collarProfile_zero]

/-- Maps `k₁`, `k₂` of the segment which present the cylinder over a manifold with a point as a
gluing of two copies of itself identify two stacked segments with one as the source asks: the
first segment starts at `0`, the second ends at `1`, and `k₁ u = k₂ u'` exactly when `u = 1`
and `u' = 0`, the end of the first segment and the start of the second. -/
theorem segment_ends_of_isGluing_cylinderMap [Nonempty M.carrier]
    (h : IsGluing (BordismB.cylinder M) (BordismB.cylinder M) (BordismB.cylinder M)
      (cylinderMap M k₁) (cylinderMap M k₂)) :
    k₁ 0 = 0 ∧ k₂ 1 = 1 ∧ ∀ u u', k₁ u = k₂ u' ↔ u = 1 ∧ u' = 0 := by
  obtain ⟨x⟩ := ‹Nonempty M.carrier›
  obtain ⟨-, -, ⟨-, heq⟩, -, -, -, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩ := h
  refine ⟨?_, ?_, fun u u' => ?_⟩
  · have h0 := hin (halfLineMk 0, x) (halfLineMk_zero_lt hε x)
    have e0 : (BordismB.cylinder M).inCollar (halfLineMk 0, x) = ((0 : Icc (0 : ℝ) 1), x) :=
      cylinderInCollar_halfLineMk_zero M.carrier x
    rw [e0] at h0
    exact congrArg Prod.fst h0
  · have h1 := hout (halfLineMk 0, x) (halfLineMk_zero_lt hδ x)
    have e1 : (BordismB.cylinder M).outCollar (halfLineMk 0, x) = ((1 : Icc (0 : ℝ) 1), x) :=
      cylinderOutCollar_halfLineMk_zero M.carrier x
    rw [e1] at h1
    exact congrArg Prod.fst h1
  · have key := heq ((u, x) : Icc (0 : ℝ) 1 × M.carrier) ((u', x) : Icc (0 : ℝ) 1 × M.carrier)
    constructor
    · intro e
      obtain ⟨y, h1, h2⟩ := key.1 (Prod.ext e rfl)
      have h1' : ((u, x) : Icc (0 : ℝ) 1 × M.carrier) = (1, y) :=
        h1.trans (cylinderOutCollar_halfLineMk_zero M.carrier y)
      have h2' : ((u', x) : Icc (0 : ℝ) 1 × M.carrier) = (0, y) :=
        h2.trans (cylinderInCollar_halfLineMk_zero M.carrier y)
      exact ⟨congrArg Prod.fst h1', congrArg Prod.fst h2'⟩
    · rintro ⟨rfl, rfl⟩
      exact congrArg Prod.fst (key.2 ⟨x, (cylinderOutCollar_halfLineMk_zero M.carrier x).symm,
        (cylinderInCollar_halfLineMk_zero M.carrier x).symm⟩)

/-- Maps `k₁`, `k₂` of the segment which present the cylinder over a manifold with a point as a
gluing of two copies of itself are injective, and their images cover the segment. -/
theorem segments_cover_of_isGluing_cylinderMap [Nonempty M.carrier]
    (h : IsGluing (BordismB.cylinder M) (BordismB.cylinder M) (BordismB.cylinder M)
      (cylinderMap M k₁) (cylinderMap M k₂)) :
    Injective k₁ ∧ Injective k₂ ∧ range k₁ ∪ range k₂ = univ := by
  obtain ⟨x⟩ := ‹Nonempty M.carrier›
  obtain ⟨-, ⟨hi₁, hi₂⟩, ⟨hr, -⟩, -⟩ := h
  refine ⟨fun u u' e => ?_, fun u u' e => ?_, ?_⟩
  · exact congrArg Prod.fst (@hi₁ ((u, x) : Icc (0 : ℝ) 1 × M.carrier) (u', x) (Prod.ext e rfl))
  · exact congrArg Prod.fst (@hi₂ ((u, x) : Icc (0 : ℝ) 1 × M.carrier) (u', x) (Prod.ext e rfl))
  · ext u
    simp only [mem_union, mem_univ, iff_true]
    have hu : ((u, x) : Icc (0 : ℝ) 1 × M.carrier) ∈
        range (cylinderMap M k₁) ∪ range (cylinderMap M k₂) := by rw [hr]; exact mem_univ _
    rcases hu with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact Or.inl ⟨_, congrArg Prod.fst hc⟩
    · exact Or.inr ⟨_, congrArg Prod.fst hc⟩

/-- In a vertical gluing of bordisms between bordisms from `M` to `N`, where `M` has a point,
the sides are glued by an identification of two stacked segments with one of the source's kind:
`k₁ 0 = 0`, `k₂ 1 = 1`, and `k₁ u = k₂ u'` exactly when `u = 1` and `u' = 0`. -/
theorem segment_ends_of_isVGluing [Nonempty M.carrier] (h : IsVGluing k₁ k₂ W₁ W₂ X j₁ j₂) :
    k₁ 0 = 0 ∧ k₂ 1 = 1 ∧ ∀ u u', k₁ u = k₂ u' ↔ u = 1 ∧ u' = 0 :=
  segment_ends_of_isGluing_cylinderMap h.2.2.2.2.2.2.2.2.1

/-- A vertical composite of classes of bordisms between bordisms from `M` to `N`, where `M` has
a point, exists only for an identification of two stacked segments with one of the source's
kind: `k₁ 0 = 0`, `k₂ 1 = 1`, and `k₁ u = k₂ u'` exactly when `u = 1` and `u' = 0`. -/
theorem segment_ends_of_isVComp [Nonempty M.carrier] {f : Class S T} {g : Class T U}
    {h : Class S U} (H : Class.IsVComp k₁ k₂ f g h) :
    k₁ 0 = 0 ∧ k₂ 1 = 1 ∧ ∀ u u', k₁ u = k₂ u' ↔ u = 1 ∧ u' = 0 := by
  obtain ⟨W₁, W₂, X, j₁, j₂, -, -, -, hg⟩ := H
  exact segment_ends_of_isVGluing hg

/-- The identity maps do not present a cylinder with points as a vertical gluing of two copies
of itself: the two copies would meet everywhere, not only along the seam. -/
theorem not_isVGluing_cylinder_id (S : BordismB M N) [Nonempty S.carrier]
    (k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) :
    ¬ IsVGluing k₁ k₂ (TwoBordism.cylinder S) (TwoBordism.cylinder S) (TwoBordism.cylinder S)
      id id := by
  intro h
  obtain ⟨p⟩ := ‹Nonempty S.carrier›
  obtain ⟨q, hq, hq'⟩ := (h.2.2.1.2 ((TwoBordism.cylinder S).sourceCollar (halfLineMk 0, p))
    ((TwoBordism.cylinder S).sourceCollar (halfLineMk 0, p))).1 rfl
  exact Set.disjoint_left.1 (TwoBordism.cylinder S).disjoint_range_sourceCollar_targetCollar
    ⟨_, rfl⟩ ⟨_, hq.symm⟩

/-- The identity of two copies of a bordism, composed vertically with itself, is not the mapping
cylinder of the exchange of the two copies: in a vertical composite of two identities the first
copy of the source is joined to the first copy of the target, through the seam, while the
mapping cylinder of the exchange joins it to the second. -/
theorem not_isVComp_id_id_mappingCylinder_sumComm (S : BordismB M N) [Nonempty S.carrier]
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (M.sum M).carrier, p.1.1 0 < ε →
      Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier ((S.sum S).inCollar p) =
        (S.sum S).inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (N.sum N).carrier, p.1.1 0 < ε →
      Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier ((S.sum S).outCollar p) =
        (S.sum S).outCollar p) (k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) :
    ¬ Class.IsVComp k₁ k₂ (Class.id (S.sum S)) (Class.id (S.sum S))
      (Class.mk (TwoBordism.mappingCylinder (S := S.sum S) (T := S.sum S)
        (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier) hin hout)) := by
  rintro ⟨W₁, W₂, X, j₁, j₂, h1, h2, h3, hg⟩
  obtain ⟨x⟩ := ‹Nonempty S.carrier›
  obtain ⟨ψ₁, hs₁, ht₁, -, -⟩ := (Class.mk_eq_mk_iff.1 h1.symm).exists_homeomorph
  obtain ⟨ψ₂, hs₂, ht₂, -, -⟩ := (Class.mk_eq_mk_iff.1 h2.symm).exists_homeomorph
  obtain ⟨ψ, hs, ht, -, -⟩ := (Class.mk_eq_mk_iff.1 h3).exists_homeomorph
  obtain ⟨ε, hε, hsrc⟩ := hg.2.2.2.2.2.2.1
  obtain ⟨ε', hε', htgt⟩ := hg.2.2.2.2.2.2.2.1
  have hbot : (TwoBordism.cylinder (S.sum S)).sourceCollar (halfLineMk 0, Sum.inl x) =
      (⊥, Sum.inl x) :=
    Prod.ext (Subtype.ext ((cylinderInCollar_fst_eq_zero_iff _).2
      (halfLineCoord_mk_of_nonneg le_rfl))) rfl
  have htop : (TwoBordism.cylinder (S.sum S)).targetCollar (halfLineMk 0, Sum.inl x) =
      (⊤, Sum.inl x) :=
    Prod.ext (Subtype.ext ((cylinderOutCollar_fst_eq_one_iff _).2
      (halfLineCoord_mk_of_nonneg le_rfl))) rfl
  let side : Icc (0 : ℝ) 1 × (S.carrier ⊕ S.carrier) → Bool := fun q => q.2.isLeft
  have hside : Continuous side :=
    (continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩ :
      Continuous (Sum.isLeft : S.carrier ⊕ S.carrier → Bool)).comp continuous_snd
  have hχ : Continuous fun w : X.carrier => side (ψ w) := hside.comp ψ.continuous
  have hline : Continuous fun u : Icc (0 : ℝ) 1 =>
      ((u, Sum.inl x) : (TwoBordism.cylinder (S.sum S)).carrier) :=
    Continuous.prodMk_left (Sum.inl x : S.carrier ⊕ S.carrier)
  have c1 : side (ψ (j₁ (ψ₁ (⊥, Sum.inl x)))) = side (ψ (j₁ (ψ₁ (⊤, Sum.inl x)))) :=
    PreconnectedSpace.constant inferInstance
      (hχ.comp (hg.1.1.comp (ψ₁.continuous.comp hline)))
  have c2 : side (ψ (j₂ (ψ₂ (⊥, Sum.inl x)))) = side (ψ (j₂ (ψ₂ (⊤, Sum.inl x)))) :=
    PreconnectedSpace.constant inferInstance
      (hχ.comp (hg.1.2.comp (ψ₂.continuous.comp hline)))
  have e1 : j₁ (ψ₁ (⊥, Sum.inl x)) = X.sourceCollar (halfLineMk 0, Sum.inl x) :=
    (congrArg (fun w => j₁ (ψ₁ w)) hbot.symm).trans
      ((congrArg j₁ (hs₁ (Sum.inl x))).trans (hsrc _ (by simpa [halfLineMk] using hε)))
  have e2 : j₁ (ψ₁ (⊤, Sum.inl x)) = j₂ (ψ₂ (⊥, Sum.inl x)) :=
    (congrArg (fun w => j₁ (ψ₁ w)) htop.symm).trans
      ((congrArg j₁ (ht₁ (Sum.inl x))).trans
        (((hg.2.2.1.2 _ _).2 ⟨Sum.inl x, rfl, rfl⟩).trans
          ((congrArg j₂ (hs₂ (Sum.inl x))).symm.trans (congrArg (fun w => j₂ (ψ₂ w)) hbot))))
  have e3 : j₂ (ψ₂ (⊤, Sum.inl x)) = X.targetCollar (halfLineMk 0, Sum.inl x) :=
    (congrArg (fun w => j₂ (ψ₂ w)) htop.symm).trans
      ((congrArg j₂ (ht₂ (Sum.inl x))).trans (htgt _ (by simpa [halfLineMk] using hε')))
  have c3 : side (ψ (X.sourceCollar (halfLineMk 0, Sum.inl x))) =
      side (ψ (X.targetCollar (halfLineMk 0, Sum.inl x))) :=
    (congrArg (fun w => side (ψ w)) e1).symm.trans (c1.trans
      ((congrArg (fun w => side (ψ w)) e2).trans (c2.trans (congrArg (fun w => side (ψ w)) e3))))
  have c4 : true = false :=
    (congrArg side (hs (Sum.inl x))).symm.trans (c3.trans (congrArg side (ht (Sum.inl x))))
  exact Bool.noConfusion c4

end Vertical

/-! ### Horizontal gluings -/

section Horizontal

variable {S T : BordismB M N} {S' T' : BordismB N P} {A B : BordismB M P}
  {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier}
  {b₂ : T'.carrier → B.carrier} {W : TwoBordism S T} {W' : TwoBordism S' T'}
  {X : TwoBordism A B} {j : W.carrier → X.carrier} {j' : W'.carrier → X.carrier}

/-- For a gluing `A` of the bordisms `S` and `S'` along `N`, with the maps `a₁` and `a₂`, the
cylinder over `A` is the horizontal gluing of the cylinders over `S` and over `S'`, with the maps
`(u, p) ↦ (u, a₁ p)` and `(u, p') ↦ (u, a₂ p')`. -/
theorem isHGluing_cylinder (h : IsGluing S S' A a₁ a₂) :
    IsHGluing (TwoBordism.cylinder S) (TwoBordism.cylinder S') (TwoBordism.cylinder A)
      a₁ a₂ a₁ a₂ (Prod.map id a₁) (Prod.map id a₂) :=
  ⟨⟨h, h⟩, ⟨continuous_id.prodMap h.continuous_left, continuous_id.prodMap h.continuous_right⟩,
    ⟨injective_id.prodMap h.injective_left, injective_id.prodMap h.injective_right⟩,
    ⟨range_prodMap_union_of_isGluing h, prodMap_eq_prodMap_iff_of_isGluing h⟩,
    isLocalDiffeomorphAt_prodMap_left_of_isGluing h,
    isLocalDiffeomorphAt_prodMap_right_of_isGluing h,
    isLocalDiffeomorphAt_bicollar_prodMap_of_isGluing h,
    ⟨1, one_pos, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
    exists_prodMap_inCollar_of_isGluing h, exists_prodMap_outCollar_of_isGluing h⟩

/-- The identity 2-morphisms of two bordisms compose horizontally to the identity 2-morphism of
a gluing of the two bordisms. -/
theorem isHComp_id_id (h : IsGluing S S' A a₁ a₂) :
    Class.IsHComp a₁ a₂ a₁ a₂ (Class.id S) (Class.id S') (Class.id A) :=
  ⟨TwoBordism.cylinder S, TwoBordism.cylinder S', TwoBordism.cylinder A, _, _, rfl, rfl, rfl,
    isHGluing_cylinder h⟩

/-- Horizontal composition of classes is single valued: two horizontal composites of the same
two classes, for the same presentations of the composite bordisms, are equal. -/
theorem isHComp_unique {f : Class S T} {g : Class S' T'} {h h' : Class A B}
    (H : Class.IsHComp a₁ a₂ b₁ b₂ f g h) (H' : Class.IsHComp a₁ a₂ b₁ b₂ f g h') : h = h' :=
  H.unique H'

/-- Horizontal composition is an operation on classes: for any presentations of `A` as a gluing
of `S` and `S'` and of `B` as a gluing of `T` and `T'`, any two classes of bordisms between
bordisms, from `S` to `T` and from `S'` to `T'`, have one and only one horizontal composite. -/
theorem existsUnique_isHComp (hA : IsGluing S S' A a₁ a₂) (hB : IsGluing T T' B b₁ b₂)
    (f : Class S T) (g : Class S' T') :
    ∃! h : Class A B, Class.IsHComp a₁ a₂ b₁ b₂ f g h :=
  Class.existsUnique_isHComp hA hB f g

/-- Any two classes of bordisms between bordisms with a common side can be composed
horizontally: their sources and their targets have gluings `A` and `B`, and for any
presentations of such gluings the two classes have one and only one horizontal composite. -/
theorem exists_existsUnique_isHComp (f : Class S T) (g : Class S' T') :
    ∃ (A B : BordismB M P) (a₁ : S.carrier → A.carrier) (a₂ : S'.carrier → A.carrier)
      (b₁ : T.carrier → B.carrier) (b₂ : T'.carrier → B.carrier),
      IsGluing S S' A a₁ a₂ ∧ IsGluing T T' B b₁ b₂ ∧
        ∃! h : Class A B, Class.IsHComp a₁ a₂ b₁ b₂ f g h := by
  obtain ⟨A, a₁, a₂, hA⟩ := exists_isGluing S S'
  obtain ⟨B, b₁, b₂, hB⟩ := exists_isGluing T T'
  exact ⟨A, B, a₁, a₂, b₁, b₂, hA, hB, existsUnique_isHComp hA hB f g⟩

/-- The horizontal composite of the identity 2-morphisms of two bordisms is the identity
2-morphism of their gluing and nothing else. -/
theorem isHComp_id_id_iff (h : IsGluing S S' A a₁ a₂) (c : Class A A) :
    Class.IsHComp a₁ a₂ a₁ a₂ (Class.id S) (Class.id S') c ↔ c = Class.id A :=
  ⟨fun H => H.unique (isHComp_id_id h), fun e => e ▸ isHComp_id_id h⟩

/-- Any two composable bordisms `S` and `S'` have a gluing `A` for which the identity
2-morphisms of `S` and `S'` compose horizontally to the identity 2-morphism of `A` and to
nothing else. -/
theorem exists_isHComp_id_id_iff (S : BordismB M N) (S' : BordismB N P) :
    ∃ (A : BordismB M P) (a₁ : S.carrier → A.carrier) (a₂ : S'.carrier → A.carrier),
      IsGluing S S' A a₁ a₂ ∧ ∀ c : Class A A,
        Class.IsHComp a₁ a₂ a₁ a₂ (Class.id S) (Class.id S') c ↔ c = Class.id A := by
  obtain ⟨A, a₁, a₂, h⟩ := exists_isGluing S S'
  exact ⟨A, a₁, a₂, h, isHComp_id_id_iff h⟩

/-- The horizontal composite of the classes of the mapping cylinders of two diffeomorphisms of
bordisms `φ : S ≃ T` and `φ' : S' ≃ T'` is the class of the mapping cylinder of the
diffeomorphism `ψ : A ≃ B` of the gluings which is `φ` on `S` and `φ'` on `S'`, and nothing
else. -/
theorem isHComp_mappingCylinder_iff (h : IsGluing S S' A a₁ a₂) (h' : IsGluing T T' B b₁ b₂)
    (φ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier)
    (hφin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      φ (S.inCollar p) = T.inCollar p)
    (hφout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      φ (S.outCollar p) = T.outCollar p)
    (φ' : S'.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T'.carrier)
    (hφ'in : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      φ' (S'.inCollar p) = T'.inCollar p)
    (hφ'out : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < ε →
      φ' (S'.outCollar p) = T'.outCollar p)
    (ψ : A.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ B.carrier)
    (hψin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ (A.inCollar p) = B.inCollar p)
    (hψout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < ε →
      ψ (A.outCollar p) = B.outCollar p)
    (h₁ : ∀ p, ψ (a₁ p) = b₁ (φ p)) (h₂ : ∀ p, ψ (a₂ p) = b₂ (φ' p)) (c : Class A B) :
    Class.IsHComp a₁ a₂ b₁ b₂ (Class.mk (TwoBordism.mappingCylinder φ hφin hφout))
        (Class.mk (TwoBordism.mappingCylinder φ' hφ'in hφ'out)) c ↔
      c = Class.mk (TwoBordism.mappingCylinder ψ hψin hψout) := by
  have H : Class.IsHComp a₁ a₂ b₁ b₂ (Class.mk (TwoBordism.mappingCylinder φ hφin hφout))
      (Class.mk (TwoBordism.mappingCylinder φ' hφ'in hφ'out))
      (Class.mk (TwoBordism.mappingCylinder ψ hψin hψout)) :=
    ⟨_, _, _, _, _, rfl, rfl, rfl,
      isHGluing_mappingCylinder h h' φ hφin hφout φ' hφ'in hφ'out ψ hψin hψout h₁ h₂⟩
  exact ⟨fun H' => H'.unique H, fun e => e ▸ H⟩

/-- The classes of the mapping cylinders of any two diffeomorphisms of bordisms `φ : S ≃ T` and
`φ' : S' ≃ T'` compose horizontally: there are gluings `A` of `S` and `S'` and `B` of `T` and
`T'` and a diffeomorphism `ψ : A ≃ B` which is `φ` on `S` and `φ'` on `S'`, and the class of the
mapping cylinder of `ψ` is the horizontal composite, and the only one. -/
theorem exists_isHComp_mappingCylinder_iff
    (φ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier)
    (hφin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      φ (S.inCollar p) = T.inCollar p)
    (hφout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      φ (S.outCollar p) = T.outCollar p)
    (φ' : S'.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T'.carrier)
    (hφ'in : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      φ' (S'.inCollar p) = T'.inCollar p)
    (hφ'out : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < ε →
      φ' (S'.outCollar p) = T'.outCollar p) :
    ∃ (A B : BordismB M P) (a₁ : S.carrier → A.carrier) (a₂ : S'.carrier → A.carrier)
      (b₁ : T.carrier → B.carrier) (b₂ : T'.carrier → B.carrier)
      (ψ : A.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ B.carrier)
      (hψin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
        ψ (A.inCollar p) = B.inCollar p)
      (hψout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < ε →
        ψ (A.outCollar p) = B.outCollar p),
      (∀ p, ψ (a₁ p) = b₁ (φ p)) ∧ (∀ p, ψ (a₂ p) = b₂ (φ' p)) ∧ ∀ c : Class A B,
        Class.IsHComp a₁ a₂ b₁ b₂ (Class.mk (TwoBordism.mappingCylinder φ hφin hφout))
            (Class.mk (TwoBordism.mappingCylinder φ' hφ'in hφ'out)) c ↔
          c = Class.mk (TwoBordism.mappingCylinder ψ hψin hψout) := by
  obtain ⟨A, a₁, a₂, h⟩ := exists_isGluing S S'
  obtain ⟨B, b₁, b₂, h'⟩ := exists_isGluing T T'
  obtain ⟨ψ, hψin, hψout, h₁, h₂⟩ := h.exists_diffeomorph h' φ hφin hφout φ' hφ'in hφ'out
  exact ⟨A, B, a₁, a₂, b₁, b₂, ψ, hψin, hψout, h₁, h₂,
    isHComp_mappingCylinder_iff h h' φ hφin hφout φ' hφ'in hφ'out ψ hψin hψout h₁ h₂⟩

/-- A horizontal gluing exists: the cylinder over the cylinder over a closed manifold `M` is a
horizontal gluing of two copies of itself. -/
theorem exists_isHGluing_cylinder_cylinder (M : ClosedManifold m) :
    ∃ (a₁ a₂ : (BordismB.cylinder M).carrier → (BordismB.cylinder M).carrier)
      (j j' : (TwoBordism.cylinder (BordismB.cylinder M)).carrier →
        (TwoBordism.cylinder (BordismB.cylinder M)).carrier),
      IsHGluing (TwoBordism.cylinder (BordismB.cylinder M))
        (TwoBordism.cylinder (BordismB.cylinder M)) (TwoBordism.cylinder (BordismB.cylinder M))
        a₁ a₂ a₁ a₂ j j' := by
  obtain ⟨σ, hσ⟩ := exists_isCollarShift
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  exact ⟨_, _, _, _, isHGluing_cylinder (isGluing_cylinder_stack M hσ hβ)⟩

/-- In a horizontal gluing, the side over `N` of the first piece is glued to the side over `N`
of the second, point by point. -/
theorem outCollar_zero_eq_inCollar_zero (h : IsHGluing W W' X a₁ a₂ b₁ b₂ j j')
    (c : (BordismB.cylinder N).carrier) :
    j (W.outCollar (halfLineMk 0, c)) = j' (W'.inCollar (halfLineMk 0, c)) :=
  (h.2.2.2.1.2 _ _).2 ⟨c, rfl, rfl⟩

/-- The source and the target of a horizontal gluing are gluings of the sources and of the
targets of the two pieces, with points exactly when these have points. -/
theorem nonempty_source_iff_of_isHGluing
    (h : IsHGluing W W' X a₁ a₂ b₁ b₂ j j') :
    Nonempty A.carrier ↔ Nonempty S.carrier ∨ Nonempty S'.carrier := by
  constructor
  · rintro ⟨x⟩
    have hx : x ∈ range a₁ ∪ range a₂ := by rw [h.1.1.range_union]; exact mem_univ x
    rcases hx with ⟨w, -⟩ | ⟨w, -⟩
    · exact Or.inl ⟨w⟩
    · exact Or.inr ⟨w⟩
  · rintro (hw | hw)
    · exact hw.map a₁
    · exact hw.map a₂

/-- The side over `M` of a horizontal gluing lies in the first piece only. -/
theorem inCollar_zero_notMem_range (h : IsHGluing W W' X a₁ a₂ b₁ b₂ j j')
    (c : (BordismB.cylinder M).carrier) :
    X.inCollar (halfLineMk 0, c) ∈ range j ∧ X.inCollar (halfLineMk 0, c) ∉ range j' := by
  obtain ⟨ε, hε, hs⟩ := h.2.2.2.2.2.2.2.2.1
  have h0 : j (W.inCollar (halfLineMk 0, c)) = X.inCollar (halfLineMk 0, c) :=
    hs _ (by simpa [halfLineMk] using hε)
  refine ⟨⟨_, h0⟩, ?_⟩
  rintro ⟨w', hw'⟩
  obtain ⟨c', hc', -⟩ := (h.2.2.2.1.2 _ _).1 (h0.trans hw'.symm)
  exact Set.disjoint_left.1 W.disjoint_range_inCollar_outCollar ⟨_, rfl⟩ ⟨_, hc'.symm⟩

/-- The identity maps do not present a cylinder with points as a horizontal gluing of two copies
of itself. -/
theorem not_isHGluing_cylinder_id (S : BordismB M M) [Nonempty S.carrier] :
    ¬ IsHGluing (TwoBordism.cylinder S) (TwoBordism.cylinder S) (TwoBordism.cylinder S)
      id id id id id id := by
  intro h
  obtain ⟨p⟩ := ‹Nonempty S.carrier›
  obtain ⟨c, hc, hc'⟩ := (h.2.2.2.1.2 ((TwoBordism.cylinder S).sourceCollar (halfLineMk 0, p))
    ((TwoBordism.cylinder S).sourceCollar (halfLineMk 0, p))).1 rfl
  exact Set.disjoint_left.1 (TwoBordism.cylinder S).disjoint_range_inCollar_outCollar
    ⟨_, hc'.symm⟩ ⟨_, hc.symm⟩

/-- The identity of two copies of a bordism, composed horizontally with any 2-morphism, is not
the mapping cylinder of the exchange of the two copies: in a horizontal composite with an
identity the image of the first copy of the source is joined to the image of the first copy of
the target. -/
theorem not_isHComp_id_mappingCylinder_sumComm (S : BordismB M N) [Nonempty S.carrier]
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (M.sum M).carrier, p.1.1 0 < ε →
      Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier ((S.sum S).inCollar p) =
        (S.sum S).inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (N.sum N).carrier, p.1.1 0 < ε →
      Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier ((S.sum S).outCollar p) =
        (S.sum S).outCollar p)
    {S' : BordismB (N.sum N) (N.sum N)} {a₁ : (S.sum S).carrier → (S.sum S).carrier}
    {a₂ : S'.carrier → (S.sum S).carrier} (g : Class S' S') :
    ¬ Class.IsHComp a₁ a₂ a₁ a₂ (Class.id (S.sum S)) g
      (Class.mk (TwoBordism.mappingCylinder (S := S.sum S) (T := S.sum S)
        (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier) hin hout)) := by
  rintro ⟨W, W', X, j, j', h1, -, h3, hg⟩
  obtain ⟨x⟩ := ‹Nonempty S.carrier›
  obtain ⟨ψ₁, hs₁, ht₁, -, -⟩ := (Class.mk_eq_mk_iff.1 h1.symm).exists_homeomorph
  obtain ⟨ψ, hs, ht, -, -⟩ := (Class.mk_eq_mk_iff.1 h3).exists_homeomorph
  obtain ⟨ε, hε, hsrc, -, htgt, -⟩ := hg.2.2.2.2.2.2.2.1
  have hbot : (TwoBordism.cylinder (S.sum S)).sourceCollar (halfLineMk 0, Sum.inl x) =
      (⊥, Sum.inl x) :=
    Prod.ext (Subtype.ext ((cylinderInCollar_fst_eq_zero_iff _).2
      (halfLineCoord_mk_of_nonneg le_rfl))) rfl
  have htop : (TwoBordism.cylinder (S.sum S)).targetCollar (halfLineMk 0, Sum.inl x) =
      (⊤, Sum.inl x) :=
    Prod.ext (Subtype.ext ((cylinderOutCollar_fst_eq_one_iff _).2
      (halfLineCoord_mk_of_nonneg le_rfl))) rfl
  let side : Icc (0 : ℝ) 1 × (S.carrier ⊕ S.carrier) → Bool := fun q => q.2.isLeft
  have hside : Continuous side :=
    (continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩ :
      Continuous (Sum.isLeft : S.carrier ⊕ S.carrier → Bool)).comp continuous_snd
  have hχ : Continuous fun w : X.carrier => side (ψ w) := hside.comp ψ.continuous
  have hline : Continuous fun u : Icc (0 : ℝ) 1 =>
      ((u, Sum.inl x) : (TwoBordism.cylinder (S.sum S)).carrier) :=
    Continuous.prodMk_left (Sum.inl x : S.carrier ⊕ S.carrier)
  have c1 : side (ψ (j (ψ₁ (⊥, Sum.inl x)))) = side (ψ (j (ψ₁ (⊤, Sum.inl x)))) :=
    PreconnectedSpace.constant inferInstance
      (hχ.comp (hg.2.1.1.comp (ψ₁.continuous.comp hline)))
  have e1 : j (ψ₁ (⊥, Sum.inl x)) = X.sourceCollar (halfLineMk 0, a₁ (Sum.inl x)) :=
    (congrArg (fun w => j (ψ₁ w)) hbot.symm).trans
      ((congrArg j (hs₁ (Sum.inl x))).trans (hsrc _ (by simpa [halfLineMk] using hε)))
  have e2 : j (ψ₁ (⊤, Sum.inl x)) = X.targetCollar (halfLineMk 0, a₁ (Sum.inl x)) :=
    (congrArg (fun w => j (ψ₁ w)) htop.symm).trans
      ((congrArg j (ht₁ (Sum.inl x))).trans (htgt _ (by simpa [halfLineMk] using hε)))
  have c3 : side (ψ (X.sourceCollar (halfLineMk 0, a₁ (Sum.inl x)))) =
      side (ψ (X.targetCollar (halfLineMk 0, a₁ (Sum.inl x)))) :=
    (congrArg (fun w => side (ψ w)) e1).symm.trans
      (c1.trans (congrArg (fun w => side (ψ w)) e2))
  have hne : ∀ q : S.carrier ⊕ S.carrier, q.isLeft ≠
      ((Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier).symm q).isLeft := by
    rintro (q | q) <;> exact Bool.noConfusion
  exact hne (a₁ (Sum.inl x)) ((congrArg side (hs (a₁ (Sum.inl x)))).symm.trans
    (c3.trans (congrArg side (ht (a₁ (Sum.inl x))))))

end Horizontal

/-! ### Oriented bordisms -/

section Oriented

variable {M N P : ClosedOrientedManifold m}

/-- A vertical gluing of the bordisms under the oriented bordisms `W₁`, `W₂` and `X`, whose two
maps preserve the orientations off the seam, is a vertical gluing of oriented bordisms,
`BordismB.TwoBordism.IsVerticalGluing`: the oriented relation adds the two clauses on the
orientations and keeps of `k₁`, `k₂` only that they exist. -/
theorem isVerticalGluing_of_isVGluing_forget {S T U : _root_.BordismB M N}
    {W₁ : _root_.BordismB.TwoBordism S T} {W₂ : _root_.BordismB.TwoBordism T U}
    {X : _root_.BordismB.TwoBordism S U} {k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    (h : IsVGluing k₁ k₂ W₁.forget W₂.forget X.forget j₁ j₂)
    (h₁ : ∀ a, a ∉ W₁.targetCollar '' {p | p.1.1 0 = 0} →
      W₁.orientation.PreservesAt X.orientation j₁ a)
    (h₂ : ∀ b, b ∉ W₂.sourceCollar '' {p | p.1.1 0 = 0} →
      W₂.orientation.PreservesAt X.orientation j₂ b) :
    _root_.BordismB.TwoBordism.IsVerticalGluing W₁ W₂ X j₁ j₂ := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, -, -, ε, hε, hM₁, hM₂, hN₁, hN₂⟩ := h
  exact ⟨⟨c1, c2, c3, fun a ha => ⟨c4 a ha, h₁ a ha⟩, fun b hb => ⟨c5 b hb, h₂ b hb⟩, c6,
      _root_.BordismB.TwoBordism.isFaceCollar_targetCollar _,
      _root_.BordismB.TwoBordism.isFaceCollar_sourceCollar _⟩,
    c7, c8, k₁, k₂, ε, hε,
    fun t u x ht => ⟨hM₁ (t, (_root_.BordismB.cylinderDiffeomorph M).symm (u, x)) ht,
      hM₂ (t, (_root_.BordismB.cylinderDiffeomorph M).symm (u, x)) ht⟩,
    fun t u y ht => ⟨hN₁ (t, (_root_.BordismB.cylinderDiffeomorph N).symm (u, y)) ht,
      hN₂ (t, (_root_.BordismB.cylinderDiffeomorph N).symm (u, y)) ht⟩⟩

/-- Between closed oriented bordisms, a vertical gluing of oriented bordisms
(`BordismB.TwoBordism.IsVerticalGluing`) lies over a vertical gluing: the classes of the
bordisms under its pieces compose vertically to the class of the bordism under it, for every
pair of maps of the segment. -/
theorem isVComp_forget_of_isVerticalGluing [IsEmpty M.carrier] [IsEmpty N.carrier]
    {S T U : _root_.BordismB M N} {W₁ : _root_.BordismB.TwoBordism S T}
    {W₂ : _root_.BordismB.TwoBordism T U} {X : _root_.BordismB.TwoBordism S U}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    (h : _root_.BordismB.TwoBordism.IsVerticalGluing W₁ W₂ X j₁ j₂)
    (k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) :
    Class.IsVComp k₁ k₂ (Class.mk W₁.forget) (Class.mk W₂.forget) (Class.mk X.forget) := by
  have : IsEmpty M.forget.carrier := ‹IsEmpty M.carrier›
  have : IsEmpty N.forget.carrier := ‹IsEmpty N.carrier›
  obtain ⟨⟨c1, c2, c3, c4, c5, c6, -⟩, c7, c8, -⟩ := h
  exact ⟨W₁.forget, W₂.forget, X.forget, j₁, j₂, rfl, rfl, rfl, c1, c2, c3,
    fun a ha => (c4 a ha).1, fun b hb => (c5 b hb).1, c6, c7, c8,
    isGluing_cylinder_of_isEmpty M.forget _ _, isGluing_cylinder_of_isEmpty N.forget _ _,
    1, one_pos, fun p => (isEmpty_cylinder_carrier M.forget).elim p.2,
    fun p => (isEmpty_cylinder_carrier M.forget).elim p.2,
    fun p => (isEmpty_cylinder_carrier N.forget).elim p.2,
    fun p => (isEmpty_cylinder_carrier N.forget).elim p.2⟩

/-- A horizontal gluing of oriented bordisms (`BordismB.TwoBordism.IsHorizontalGluing`) lies
over a horizontal gluing: the classes of the bordisms under its pieces compose horizontally to
the class of the bordism under it, for the same presentations of the source and of the
target. -/
theorem isHComp_forget_of_isHorizontalGluing {S T : _root_.BordismB M N}
    {S' T' : _root_.BordismB N P} {A B : _root_.BordismB M P}
    {W : _root_.BordismB.TwoBordism S T} {W' : _root_.BordismB.TwoBordism S' T'}
    {X : _root_.BordismB.TwoBordism A B} {a₁ : S.carrier → A.carrier}
    {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier} {b₂ : T'.carrier → B.carrier}
    {j : W.carrier → X.carrier} {j' : W'.carrier → X.carrier}
    (h : _root_.BordismB.TwoBordism.IsHorizontalGluing W W' X a₁ a₂ b₁ b₂ j j') :
    Class.IsHComp (S := S.forget) (T := T.forget) (S' := S'.forget) (T' := T'.forget)
      (A := A.forget) (B := B.forget) a₁ a₂ b₁ b₂ (Class.mk W.forget) (Class.mk W'.forget)
      (Class.mk X.forget) := by
  obtain ⟨hA, hB, ⟨c1, c2, c3, c4, c5, c6, -⟩, hin, hout, ⟨ε₁, hε₁, hs⟩, ε₂, hε₂, ht⟩ := h
  exact ⟨W.forget, W'.forget, X.forget, j, j', rfl, rfl, rfl, ⟨hA.forget, hB.forget⟩, c1, c2,
    c3, fun a ha => (c4 a ha).1, fun b hb => (c5 b hb).1, c6,
    ⟨min ε₁ ε₂, lt_min hε₁ hε₂,
      fun p hp => (hs p.1 (lt_of_lt_of_le hp (min_le_left _ _))).1 p.2,
      fun p hp => (hs p.1 (lt_of_lt_of_le hp (min_le_left _ _))).2 p.2,
      fun p hp => (ht p.1 (lt_of_lt_of_le hp (min_le_right _ _))).1 p.2,
      fun p hp => (ht p.1 (lt_of_lt_of_le hp (min_le_right _ _))).2 p.2⟩, hin, hout⟩

/-- A horizontal gluing of the bordisms under the oriented bordisms `W`, `W'` and `X`, whose two
maps preserve the orientations off the seam, for presentations of `A` and `B` as gluings of
oriented bordisms, is a horizontal gluing of oriented bordisms,
`BordismB.TwoBordism.IsHorizontalGluing`. -/
theorem isHorizontalGluing_of_isHGluing_forget {S T : _root_.BordismB M N}
    {S' T' : _root_.BordismB N P} {A B : _root_.BordismB M P}
    {W : _root_.BordismB.TwoBordism S T} {W' : _root_.BordismB.TwoBordism S' T'}
    {X : _root_.BordismB.TwoBordism A B} {a₁ : S.carrier → A.carrier}
    {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier} {b₂ : T'.carrier → B.carrier}
    {j : W.carrier → X.carrier} {j' : W'.carrier → X.carrier}
    (hA : _root_.BordismB.IsGluing S S' A a₁ a₂) (hB : _root_.BordismB.IsGluing T T' B b₁ b₂)
    (h : IsHGluing (S := S.forget) (T := T.forget) (S' := S'.forget) (T' := T'.forget)
      (A := A.forget) (B := B.forget) W.forget W'.forget X.forget a₁ a₂ b₁ b₂ j j')
    (h₁ : ∀ a, a ∉ W.outCollar '' {p | p.1.1 0 = 0} → W.orientation.PreservesAt X.orientation j a)
    (h₂ : ∀ b, b ∉ W'.inCollar '' {p | p.1.1 0 = 0} →
      W'.orientation.PreservesAt X.orientation j' b) :
    _root_.BordismB.TwoBordism.IsHorizontalGluing W W' X a₁ a₂ b₁ b₂ j j' := by
  obtain ⟨-, c1, c2, c3, c4, c5, c6, ⟨ε, hε, hs₁, hs₂, ht₁, ht₂⟩, hin, hout⟩ := h
  exact ⟨hA, hB, ⟨c1, c2, c3, fun a ha => ⟨c4 a ha, h₁ a ha⟩, fun b hb => ⟨c5 b hb, h₂ b hb⟩, c6,
      _root_.BordismB.TwoBordism.isFaceCollar_outCollar _,
      _root_.BordismB.TwoBordism.isFaceCollar_inCollar _⟩, hin, hout,
    ⟨ε, hε, fun t h => ⟨fun p => hs₁ (t, p) h, fun p => hs₂ (t, p) h⟩⟩,
    ⟨ε, hε, fun t h => ⟨fun p => ht₁ (t, p) h, fun p => ht₂ (t, p) h⟩⟩⟩

end Oriented

end BordismB.TwoGluingSanity

end Unoriented
