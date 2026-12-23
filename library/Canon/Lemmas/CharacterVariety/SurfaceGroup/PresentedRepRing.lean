/-
The universal representation ring of a presented group, by generators and equations.
-/
import Canon.CharacterVariety.CharRing
import Canon.Lemmas.CharacterVariety.SurfaceGroup.Equations
import Mathlib.GroupTheory.PresentedGroup

/-!
# The representation ring of a presented group

The universal `SL₂` representation ring `RepRing k Γ` has one generic matrix for every element of
`Γ`. For a presented group `Γ = ⟨α | rels⟩` the matrices of the generators are enough: the ring
is the quotient of the polynomial ring on the entries of one matrix for each generator by the
equations `CharacterVariety.presentedRelations k rels`, which say that every generator has
determinant `1` and that the matrix of every relator is the identity.

## Main results

* `CharacterVariety.map_relatorMatrix`: a ring homomorphism which carries the generic matrices
  of the generators to the values of a representation of the free group in `SL₂` carries the
  matrix of every word to the value of the representation on it.
* `CharacterVariety.RepRing.presentedRep k rels`: the representation of `⟨α | rels⟩` in `SL₂` of
  the quotient by the equations, by the classes of the generic matrices.
* `CharacterVariety.RepRing.presentedEquiv k rels`: the isomorphism of `RepRing k ⟨α | rels⟩`
  with the quotient by the equations.
* `CharacterVariety.RepRing.nonempty_algEquiv_quotient_presentedRelations`: the two rings are
  isomorphic.
-/

namespace CharacterVariety

open Matrix

variable (k : Type*) [CommRing k] {α : Type*} [DecidableEq α]

/-- A ring homomorphism `f` which carries the generic matrix of every generator to the value of a
representation `ρ` of the free group in `SL₂` carries the matrix of every word to the value of
`ρ` on the word. -/
theorem map_relatorMatrix {B : Type*} [CommRing B]
    (f : MvPolynomial (α × Fin 2 × Fin 2) k →+* B) (ρ : FreeGroup α →* SpecialLinearGroup (Fin 2) B)
    (h : ∀ a, (generatorMatrix k a).map f = (ρ (FreeGroup.of a)).1) (w : FreeGroup α) :
    (relatorMatrix k w).map f = (ρ w).1 := by
  have key : ∀ L : List (α × Bool),
      ((L.map fun p : α × Bool => if p.2 then generatorMatrix k p.1
        else (generatorMatrix k p.1).adjugate).prod).map f = (ρ (FreeGroup.mk L)).1 := by
    intro L
    induction L with
    | nil =>
      rw [List.map_nil, List.prod_nil, Matrix.map_one _ (map_zero f) (map_one f)]
      exact (congrArg Subtype.val (map_one ρ)).symm
    | cons p L ih =>
      have hp : FreeGroup.mk (p :: L) = FreeGroup.mk [p] * FreeGroup.mk L := rfl
      rw [List.map_cons, List.prod_cons, Matrix.map_mul, ih, hp, map_mul,
        SpecialLinearGroup.coe_mul]
      congr 1
      obtain ⟨a, b⟩ := p
      cases b with
      | true => exact h a
      | false =>
        have h1 : FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ := rfl
        rw [h1, map_inv, SpecialLinearGroup.coe_inv, ← h a]
        simpa using f.map_adjugate (generatorMatrix k a)
  rw [relatorMatrix, key, FreeGroup.mk_toWord]

variable (rels : Set (FreeGroup α))

namespace RepRing

/-- The class in the quotient by the equations of the presentation of the generic matrix of a
generator has determinant `1`. -/
theorem det_map_generatorMatrix (a : α) :
    ((generatorMatrix k a).map
      (Ideal.Quotient.mk (Ideal.span (presentedRelations k rels)))).det = 1 := by
  have h : Ideal.Quotient.mk (Ideal.span (presentedRelations k rels))
      ((generatorMatrix k a).det - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Or.inl ⟨a, rfl⟩))
  rw [map_sub, map_one, sub_eq_zero] at h
  rw [← h, ← RingHom.mapMatrix_apply, ← RingHom.map_det]

/-- The class of the generic matrix of a generator, as an element of `SL₂` of the quotient by the
equations of the presentation. -/
noncomputable def generatorClass (a : α) : SpecialLinearGroup (Fin 2)
    (MvPolynomial (α × Fin 2 × Fin 2) k ⧸ Ideal.span (presentedRelations k rels)) :=
  ⟨(generatorMatrix k a).map (Ideal.Quotient.mk _), det_map_generatorMatrix k rels a⟩

/-- The representation of the free group which sends every generator to the class of its generic
matrix sends every word to the class of its matrix. -/
theorem coe_lift_generatorClass (w : FreeGroup α) :
    (FreeGroup.lift (generatorClass k rels) w).1 = (relatorMatrix k w).map
      (Ideal.Quotient.mk (Ideal.span (presentedRelations k rels))) :=
  (map_relatorMatrix k _ (FreeGroup.lift (generatorClass k rels))
    (fun a => by rw [FreeGroup.lift_apply_of]; rfl) w).symm

/-- The representation of the free group which sends every generator to the class of its generic
matrix sends every relator to the identity. -/
theorem lift_generatorClass_eq_one {r : FreeGroup α} (hr : r ∈ rels) :
    FreeGroup.lift (generatorClass k rels) r = 1 := by
  refine Subtype.ext ?_
  rw [coe_lift_generatorClass, SpecialLinearGroup.coe_one]
  ext i j
  have h : Ideal.Quotient.mk (Ideal.span (presentedRelations k rels))
      ((relatorMatrix k r - 1) i j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Or.inr ⟨r, hr, i, j, rfl⟩))
  rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h
  rw [Matrix.map_apply, h, ← Matrix.map_apply (f := Ideal.Quotient.mk _),
    Matrix.map_one _ (map_zero _) (map_one _)]

/-- The representation of the presented group in `SL₂` of the quotient by the equations of the
presentation: a generator goes to the class of its generic matrix. -/
noncomputable def presentedRep : PresentedGroup rels →* SpecialLinearGroup (Fin 2)
    (MvPolynomial (α × Fin 2 × Fin 2) k ⧸ Ideal.span (presentedRelations k rels)) :=
  PresentedGroup.toGroup (f := generatorClass k rels) fun _ hr =>
    lift_generatorClass_eq_one k rels hr

/-- The representation `presentedRep` sends a generator to the class of its generic matrix. -/
theorem coe_presentedRep_of (a : α) :
    (presentedRep k rels (PresentedGroup.of a)).1 =
      (generatorMatrix k a).map (Ideal.Quotient.mk (Ideal.span (presentedRelations k rels))) := by
  rw [presentedRep, PresentedGroup.toGroup.of]
  rfl

/-- The evaluation of the coordinates of the generators at the entries of their universal
matrices. -/
noncomputable def evalGenerators :
    MvPolynomial (α × Fin 2 × Fin 2) k →ₐ[k] RepRing k (PresentedGroup rels) :=
  MvPolynomial.aeval fun x : α × Fin 2 × Fin 2 =>
    univMatrix k (PresentedGroup rels) (PresentedGroup.of x.1) x.2.1 x.2.2

omit [DecidableEq α] in
/-- The evaluation at the universal matrices of the generators carries the generic matrix of a
generator to the universal matrix of its class. -/
theorem map_evalGenerators_generatorMatrix (a : α) :
    (generatorMatrix k a).map (evalGenerators k rels) =
      univMatrix k (PresentedGroup rels) (PresentedGroup.of a) := by
  ext i j
  simp [generatorMatrix, evalGenerators]

/-- The evaluation at the universal matrices of the generators carries the matrix of a word to the
universal matrix of its class. -/
theorem map_evalGenerators_relatorMatrix (w : FreeGroup α) :
    (relatorMatrix k w).map (evalGenerators k rels) =
      univMatrix k (PresentedGroup rels) (PresentedGroup.mk rels w) :=
  map_relatorMatrix k (evalGenerators k rels : MvPolynomial (α × Fin 2 × Fin 2) k →+* _)
    ((univRep k (PresentedGroup rels)).comp (PresentedGroup.mk rels))
    (map_evalGenerators_generatorMatrix k rels) w

/-- The evaluation at the universal matrices of the generators vanishes on the ideal generated by
the equations of the presentation. -/
theorem evalGenerators_eq_zero (p : MvPolynomial (α × Fin 2 × Fin 2) k)
    (hp : p ∈ Ideal.span (presentedRelations k rels)) : evalGenerators k rels p = 0 := by
  have hle : Ideal.span (presentedRelations k rels) ≤
      RingHom.ker (evalGenerators k rels).toRingHom := by
    rw [Ideal.span_le]
    rintro q (⟨a, rfl⟩ | ⟨r, hr, i, j, rfl⟩)
    · have h : evalGenerators k rels (generatorMatrix k a).det = 1 := by
        rw [← AlgHom.coe_toRingHom, RingHom.map_det, RingHom.mapMatrix_apply,
          AlgHom.coe_toRingHom, map_evalGenerators_generatorMatrix, det_univMatrix]
      show evalGenerators k rels ((generatorMatrix k a).det - 1) = 0
      rw [map_sub, h, map_one, sub_self]
    · have h : ((relatorMatrix k r - 1).map (evalGenerators k rels)) i j = 0 := by
        rw [Matrix.map_sub (evalGenerators k rels) (map_sub _),
          map_evalGenerators_relatorMatrix, PresentedGroup.one_of_mem hr, univMatrix_one,
          Matrix.map_one _ (map_zero _) (map_one _), sub_self, Matrix.zero_apply]
      exact h
  exact hle hp

/-- The map from the quotient by the equations of the presentation to the universal
representation ring: the class of the coordinate `(a, i, j)` goes to the `(i, j)` entry of the
universal matrix of the generator `a`. -/
noncomputable def ofPresented :
    (MvPolynomial (α × Fin 2 × Fin 2) k ⧸ Ideal.span (presentedRelations k rels)) →ₐ[k]
      RepRing k (PresentedGroup rels) :=
  Ideal.Quotient.liftₐ (Ideal.span (presentedRelations k rels)) (evalGenerators k rels)
    (evalGenerators_eq_zero k rels)

/-- The map from the quotient by the equations carries the value of the representation
`presentedRep` on an element of the group to the universal matrix of the element. -/
theorem map_ofPresented_presentedRep (γ : PresentedGroup rels) :
    (presentedRep k rels γ).1.map (ofPresented k rels) = univMatrix k (PresentedGroup rels) γ := by
  have h : (SpecialLinearGroup.map (ofPresented k rels : _ →+* _)).comp (presentedRep k rels) =
      univRep k (PresentedGroup rels) := by
    refine PresentedGroup.ext fun a => Subtype.ext ?_
    show (presentedRep k rels (PresentedGroup.of a)).1.map (ofPresented k rels) =
      univMatrix k (PresentedGroup rels) (PresentedGroup.of a)
    rw [coe_presentedRep_of, ← map_evalGenerators_generatorMatrix]
    ext i j
    rfl
  exact congrArg Subtype.val (DFunLike.congr_fun h γ)

/-- The universal representation ring of a presented group is the quotient of the polynomial ring
on the entries of the generators by the equations of the presentation: the entries of the
universal matrix of a generator correspond to the classes of its coordinates. -/
noncomputable def presentedEquiv : RepRing k (PresentedGroup rels) ≃ₐ[k]
    (MvPolynomial (α × Fin 2 × Fin 2) k ⧸ Ideal.span (presentedRelations k rels)) :=
  AlgEquiv.ofAlgHom (liftHom (presentedRep k rels)) (ofPresented k rels)
    (by
      refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun x => ?_)
      show liftHom (presentedRep k rels) (evalGenerators k rels (MvPolynomial.X x)) =
        Ideal.Quotient.mk _ (MvPolynomial.X x)
      rw [evalGenerators, MvPolynomial.aeval_X]
      exact congrFun (congrFun ((map_liftHom_univMatrix (k := k) (presentedRep k rels)
        (PresentedGroup.of x.1)).trans (coe_presentedRep_of k rels x.1)) x.2.1) x.2.2)
    (by
      refine algHom_ext_univMatrix k _ fun γ => ?_
      ext i j
      have h := congrFun (congrFun (map_ofPresented_presentedRep k rels γ) i) j
      rw [← map_liftHom_univMatrix (k := k) (presentedRep k rels) γ] at h
      simpa using h)

/-- The universal representation ring of a presented group is the quotient of the polynomial ring
on the entries of the generators by the equations of the presentation. -/
theorem nonempty_algEquiv_quotient_presentedRelations :
    Nonempty (RepRing k (PresentedGroup rels) ≃ₐ[k]
      (MvPolynomial (α × Fin 2 × Fin 2) k ⧸ Ideal.span (presentedRelations k rels))) :=
  ⟨presentedEquiv k rels⟩

end RepRing

end CharacterVariety
