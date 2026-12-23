/-
Bases of the coupling spaces of the pointed category of a bicharacter, and its colourings.
-/
import Canon.CraneYetter.Colouring
import Canon.Lemmas.TensorCat.PointedClasses

/-!
# Bases and colourings for a pointed category

In the pointed category of a bicharacter on an abelian group `G` over a field, with the object
of degree `g` on the label `g`, every morphism is a scalar and every non-zero morphism is an
isomorphism.  A basis of a coupling space therefore has one member when the degrees add up and
none otherwise, and a colouring of a complex is a 2-cocycle on its triangles.

* `CraneYetter.isIso_of_ne_zero_pointed`, `CraneYetter.subsingleton_index_pointed`: morphisms
  and bases of the pointed category.
* `CraneYetter.add_eq_of_index_pointed`, `CraneYetter.nonempty_index_pointed`: the bases of the
  coupling spaces.
* `CraneYetter.eq_of_face_eq_pointed`, `CraneYetter.face_add_face_pointed`: colourings.
-/

namespace CraneYetter

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex

universe v u

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] {b : Bicharacter G k}

/-- A non-zero morphism of the pointed category is an isomorphism. -/
theorem isIso_of_ne_zero_pointed {x y : Pointed b} {f : x ⟶ y} (hf : f ≠ 0) : IsIso f := by
  have hs : Pointed.scalar f ≠ 0 := fun h => hf (Pointed.hom_ext h)
  have hdeg : x.deg = y.deg := by
    by_contra h
    exact hs (Pointed.scalar_eq_zero f h)
  exact ⟨Pointed.ofScalar (Pointed.scalar f)⁻¹ hdeg.symm, Pointed.hom_ext (by simp [hs]),
    Pointed.hom_ext (by simp [hs])⟩

/-- A basis of a space of morphisms of the pointed category has at most one member. -/
theorem subsingleton_index_pointed {x y : Pointed b} {ι : Type*}
    (B : Module.Basis ι k (x ⟶ y)) : Subsingleton ι := by
  refine ⟨fun i j => ?_⟩
  by_contra hij
  have heq : Pointed.scalar (B j) • B i = Pointed.scalar (B i) • B j :=
    Pointed.hom_ext (by simp [mul_comm])
  have h := congrArg (fun f => B.repr f i) heq
  have h0 : (Finsupp.single j (1 : k)) i = 0 := by
    classical
    rw [Finsupp.single_apply, if_neg fun h' => hij h'.symm]
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one, h0, mul_zero] at h
  exact B.ne_zero j (Pointed.hom_ext h)

section Family

variable {ι : G → G → G → Type*}
  (B : ∀ x y z : G, Module.Basis (ι x y z) k
    ((Pointed.mk x : Pointed b) ⊗ Pointed.mk y ⟶ Pointed.mk z))
  {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

include B in
/-- A basis of a coupling space of the pointed category has a member only when the degrees
add up. -/
theorem add_eq_of_index_pointed {x y z : G} (i : ι x y z) : x + y = z := by
  by_contra h
  exact (B x y z).ne_zero i (Pointed.eq_zero_of_deg_ne _ h)

include B in
/-- A basis of a coupling space of the pointed category has a member when the degrees add
up. -/
theorem nonempty_index_pointed {x y z : G} (h : x + y = z) : Nonempty (ι x y z) := by
  subst h
  have : Nontrivial ((Pointed.mk x : Pointed b) ⊗ Pointed.mk y ⟶ Pointed.mk (x + y)) :=
    ⟨⟨0, Pointed.ofScalar 1 rfl, fun h0 => zero_ne_one (congrArg Pointed.scalar h0)⟩⟩
  exact (B x y (x + y)).index_nonempty

include B in
/-- A colouring for the pointed category is determined by its labels on the triangles. -/
theorem eq_of_face_eq_pointed {c c' : Colouring K G ι} (h : c.face = c'.face) : c = c' := by
  have := fun x y z => subsingleton_index_pointed (B x y z)
  obtain ⟨f, t, p, m⟩ := c
  obtain ⟨f', t', p', m'⟩ := c'
  obtain rfl : f = f' := h
  obtain rfl : t = t' := funext fun τ =>
    (add_eq_of_index_pointed B (p τ)).symm.trans (add_eq_of_index_pointed B (p' τ))
  congr <;> funext τ <;> exact Subsingleton.elim _ _

include B in
/-- A colouring for the pointed category is a 2-cocycle: on a tetrahedron `w < x < y < z`
the labels satisfy `g(xyz) + g(wxz) = g(wyz) + g(wxy)`. -/
theorem face_add_face_pointed (c : Colouring K G ι) (τ : K.OrdTetrahedron) :
    c.face τ.face0 + c.face τ.face2 = c.face τ.face1 + c.face τ.face3 :=
  (add_eq_of_index_pointed B (c.plus τ)).trans (add_eq_of_index_pointed B (c.minus τ)).symm

end Family

end CraneYetter
