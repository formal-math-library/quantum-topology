import Canon.AlgebraicGeometry.Spectral.FormalGroup.Completion
import Canon.AlgebraicTopology.ComplexOriented.QuillenFormalGroup.Sanity

universe u

open CategoryTheory AlgebraicGeometry TopCat

namespace FlatCocommCoalgCat

variable {R : Type u} [CommRing R] (R' : Type u) [CommRing R'] [Algebra R R']

/-- Agreement: base change keeps the rank, `rank_{R'}(R' ⊗_R C) = rank_R(C)` for `C` free.
Catalogue: ht-con-base-change-functor-for-smooth-coalgebras-over-commutative-r. -/
theorem finrank_baseChange_obj [StrongRankCondition R] [StrongRankCondition R']
    (C : FlatCocommCoalgCat.{u, u} R) [Module.Free R C.obj] :
    Module.finrank R' ((baseChange R').obj C).obj = Module.finrank R C.obj :=
  Module.finrank_baseChange

/-- Degenerate: base change to the zero ring is the zero coalgebra.
Catalogue: ht-con-base-change-functor-for-smooth-coalgebras-over-commutative-r. -/
theorem subsingleton_baseChange_obj [Subsingleton R'] (C : FlatCocommCoalgCat.{u, u} R) :
    Subsingleton ((baseChange R').obj C).obj :=
  Module.subsingleton R' _

end FlatCocommCoalgCat

namespace EInfinityRingSpace

variable {P : Operad.EInfinityPair.{u}}

/-- Characterisation: a point whose class squares to zero, `[a]² = [0]`, lies in `Ĝ(A)`, even
when `[a] ≠ [0]` (`Ĝ` is the fibre over `Nil(π₀A)`, not over `0`).
Catalogue: ht-con-formal-completion-of-the-underlying-spectrum-functor-of-a-co. -/
theorem exists_formalCompletionAffineLine_of_sq_eq_zero (R : EInfinityRingSpace P) (A : Under R)
    (a : A.right.carrier) (h : A.right.pi0Mul (.mk a) (.mk a) = A.right.pi0Zero) :
    ∃ b : (formalCompletionAffineLineSpace R).obj A, b.1 = a :=
  ⟨⟨a, 1, h⟩, rfl⟩

/-- Degenerate: the component of `0` lies in `Ĝ(A)` (the identity of the formal group).
Catalogue: ht-con-formal-completion-of-the-underlying-spectrum-functor-of-a-co. -/
theorem exists_formalCompletionAffineLine_of_eq_zero (R : EInfinityRingSpace P) (A : Under R)
    (a : A.right.carrier) (h : (ZerothHomotopy.mk a : ZerothHomotopy A.right.carrier) =
      A.right.pi0Zero) :
    ∃ b : (formalCompletionAffineLineSpace R).obj A, b.1 = a :=
  ⟨⟨a, 0, h⟩, rfl⟩

/-- Non-instance: a point whose class `[a]` is nonzero and not a zero divisor of `π₀A`
(`[a]·x ≠ [0]` for `x ≠ [0]`; for instance a unit of a nonzero `π₀A`) is not in `Ĝ(A)`, since no
power `[a]ⁿ⁺¹` vanishes.
Catalogue: ht-con-formal-completion-of-the-underlying-spectrum-functor-of-a-co. -/
theorem not_exists_formalCompletionAffineLineSpace_of_regular (R : EInfinityRingSpace P)
    (A : Under R) (a : A.right.carrier)
    (hne : (ZerothHomotopy.mk a : ZerothHomotopy A.right.carrier) ≠ A.right.pi0Zero)
    (hreg : ∀ x, x ≠ A.right.pi0Zero → A.right.pi0Mul (.mk a) x ≠ A.right.pi0Zero) :
    ¬ ∃ b : (formalCompletionAffineLineSpace R).obj A, b.1 = a := by
  rintro ⟨⟨b, n, hn⟩, rfl⟩
  have key : ∀ m : ℕ, (A.right.pi0Mul (.mk b))^[m] (.mk b) ≠ A.right.pi0Zero := by
    intro m
    induction m with
    | zero => exact hne
    | succ m ih => rw [Function.iterate_succ_apply']; exact hreg _ ih
  exact key n hn

end EInfinityRingSpace

namespace AlgebraicGeometry.Scheme

variable {R : CommRingCat.{u}}

/-- Degenerate: on a reduced algebra `B` the formal completion is trivial, `Ĝ(B) = 1`.
Catalogue: ht-def-algebroid-formal-group. -/
theorem subsingleton_formalCompletion_obj_of_isReduced (G : Over (Spec R)) [GrpObj G]
    (B : CommAlgCat.{u} R) [_root_.IsReduced B] : Subsingleton ((formalCompletion G).obj B) := by
  let r : CommAlgCat.of R (B ⧸ _root_.nilradical B) ⟶ B := CommAlgCat.ofHom
    (Ideal.Quotient.liftₐ (_root_.nilradical B) (AlgHom.id R B) fun b hb =>
      (mem_nilradical.1 hb).eq_zero)
  have hr : nilReduction B ≫ r = 𝟙 B := by ext b; rfl
  have key : ∀ z : (formalCompletion G).obj B, z.1 = 1 := by
    rintro ⟨w, hw⟩
    calc w = ((groupPoints G).map (nilReduction B ≫ r)).hom w := by
          rw [hr, CategoryTheory.Functor.map_id, GrpCat.hom_id, MonoidHom.id_apply]
      _ = ((groupPoints G).map r).hom (((groupPoints G).map (nilReduction B)).hom w) := by
          rw [CategoryTheory.Functor.map_comp, GrpCat.hom_comp, MonoidHom.comp_apply]
      _ = 1 := by rw [MonoidHom.mem_ker.1 hw, map_one]
  exact ⟨fun x y => Subtype.ext ((key x).trans (key y).symm)⟩

/-- Characterisation: a point `g ∈ G(B)` lies in `Ĝ(B)` exactly when it is the identity modulo the
nilradical, i.e. in `G(B/Nil(B))`.
Catalogue: ht-def-algebroid-formal-group. -/
theorem exists_formalCompletion_val_eq_iff (G : Over (Spec R)) [GrpObj G] (B : CommAlgCat.{u} R)
    (g : (groupPoints G).obj B) :
    (∃ z : (formalCompletion G).obj B, z.1 = g) ↔
      ((groupPoints G).map (nilReduction B)).hom g = 1 :=
  ⟨by rintro ⟨z, rfl⟩; exact MonoidHom.mem_ker.1 z.2, fun h => ⟨⟨g, MonoidHom.mem_ker.2 h⟩, rfl⟩⟩

/-- Characterisation: the germ on `Ĝ` of the constant function `1` is `1`.
Catalogue: ht-con-equivariant-cohomology-of-a-point-via-an-algebraic-group-lif. -/
theorem formalGerm_one_app (G : Over (Spec R)) [GrpObj G] (B : CommAlgCat.{u} R)
    (g : (formalCompletion G).obj B) : (formalGerm G 1).app B g = (1 : B) := by
  show (ΓSpecIso (CommRingCat.of B)).hom (Hom.appTop _ 1) = 1
  rw [map_one, map_one]

/-- Characterisation: the germ is multiplicative pointwise, `(st)|_Ĝ (g) = s|_Ĝ (g) · t|_Ĝ (g)`.
Catalogue: ht-con-equivariant-cohomology-of-a-point-via-an-algebraic-group-lif. -/
theorem formalGerm_mul_app (G : Over (Spec R)) [GrpObj G] (s t : Γ(G.left, ⊤))
    (B : CommAlgCat.{u} R) (g : (formalCompletion G).obj B) :
    ((formalGerm G (s * t)).app B g : B) = (formalGerm G s).app B g * (formalGerm G t).app B g := by
  show (ΓSpecIso (CommRingCat.of B)).hom (Hom.appTop _ (s * t)) = _
  rw [map_mul, map_mul]
  rfl

/-- Characterisation: the germ is additive pointwise, `(s + t)|_Ĝ (g) = s|_Ĝ (g) + t|_Ĝ (g)`.
Catalogue: ht-con-equivariant-cohomology-of-a-point-via-an-algebraic-group-lif. -/
theorem formalGerm_add_app (G : Over (Spec R)) [GrpObj G] (s t : Γ(G.left, ⊤))
    (B : CommAlgCat.{u} R) (g : (formalCompletion G).obj B) :
    ((formalGerm G (s + t)).app B g : B) = (formalGerm G s).app B g + (formalGerm G t).app B g := by
  show (ΓSpecIso (CommRingCat.of B)).hom (Hom.appTop _ (s + t)) = _
  rw [map_add, map_add]
  rfl

/-- Characterisation: the germ of a function `r` pulled back from the base `Spec R` is the constant
`algebraMap r ∈ B` at every formal point.
Catalogue: ht-con-equivariant-cohomology-of-a-point-via-an-algebraic-group-lif. -/
theorem formalGerm_structure (G : Over (Spec R)) [GrpObj G] (r : R) (B : CommAlgCat.{u} R)
    (x : (formalCompletion G).obj B) :
    ((formalGerm G (G.hom.appTop ((ΓSpecIso R).inv r))).app B x : B) = algebraMap R B r := by
  have hw := Over.w (x.1 : (algSpec R).obj (Opposite.op B) ⟶ G)
  unfold formalGerm
  dsimp
  rw [← CommRingCat.comp_apply, ← Hom.comp_appTop, hw]
  change (ΓSpecIso (CommRingCat.of B)).hom
      ((Spec.map (CommRingCat.ofHom (algebraMap R B))).appTop ((ΓSpecIso R).inv r)) = _
  rw [← CommRingCat.comp_apply, ΓSpecIso_naturality, CommRingCat.comp_apply]
  change algebraMap R B ((ΓSpecIso R).hom ((ΓSpecIso R).inv r)) = _
  rw [Iso.inv_hom_id_apply]

end AlgebraicGeometry.Scheme

namespace FormalGroup

open MonoidalCategory

/-- Degenerate: over the zero ring every formal group law is algebroid,
witnessed by the trivial group scheme `𝟙 : Spec R → Spec R`, whose finite-type conditions
(locally of finite type, quasi-compact) are supplied explicitly.
Catalogue: ht-def-algebroid-formal-group. -/
theorem isAlgebroid_of_subsingleton {R : CommRingCat.{u}} [Subsingleton R] (F : FormalGroup R) :
    F.IsAlgebroid := by
  refine ⟨𝟙_ (Over (Spec R)), inferInstance, ?_, ?_, ?_⟩
  · show LocallyOfFiniteType (𝟙 _)
    infer_instance
  · show QuasiCompact (𝟙 _)
    infer_instance
  · have hB : ∀ B : CommAlgCat.{u} R, Subsingleton B := fun B =>
      subsingleton_of_zero_eq_one (by
        rw [← map_zero (algebraMap R B), ← map_one (algebraMap R B),
          Subsingleton.elim (0 : R) 1])
    have hG : ∀ B : CommAlgCat.{u} R,
        Subsingleton ((Scheme.formalCompletion (𝟙_ (Over (Spec R)))).obj B) := fun B =>
      ⟨fun a b => Subtype.ext (CartesianMonoidalCategory.toUnit_unique _ _)⟩
    have hN : ∀ B : CommAlgCat.{u} R, Subsingleton (F.nilpotentPointFunctor.obj B) := by
      intro B
      have := hB B
      unfold FormalGroup.nilpotentPointFunctor
      dsimp
      unfold FormalGroup.NilpotentPoint
      infer_instance
    refine ⟨⟨NatIso.ofComponents (fun B => Equiv.toIso
      (@equivOfSubsingletonOfSubsingleton _ _ (hN B) (hG B)
        (fun _ => (1 : (Scheme.formalCompletion (𝟙_ (Over (Spec R)))).obj B))
        (fun _ => (0 : F.nilpotentPointFunctor.obj B)))) ?_, ?_⟩⟩
    · intro B B' f
      ext x
      exact (hG B').elim _ _
    · intro B x y
      exact (hG B).elim _ _

end FormalGroup

namespace MultiplicativeCohomologyTheory

variable {T : MultiplicativeCohomologyTheory.{u}}
  {μ : TopCat.of (infiniteComplexProjectiveSpace.{u} × infiniteComplexProjectiveSpace.{u}) ⟶
    infiniteComplexProjectiveSpace.{u}} {Q : T.ClassicalQuillenFormalGroup μ}

/-- Characterisation (K-theory case): for `G` affine, `G ≅ Spec A_{S¹}(∗)`, so `G` is recovered
from the ring `A_{S¹}(∗) = Γ(G, O_G)`.
Catalogue: ht-con-equivariant-cohomology-of-a-point-via-an-algebraic-group-lif. -/
theorem AlgebraicGroupLift.nonempty_spec_equivariantCohomologyPoint_iso
    (L : AlgebraicGroupLift Q) [IsAffine L.group.left] :
    Nonempty (Spec L.equivariantCohomologyPoint ≅ L.group.left) :=
  ⟨L.group.left.isoSpec.symm⟩

/-- Degenerate witness: the zero spectrum with its trivial classical Quillen formal group over the
Segre map (`QuillenFormalGroupSanity.zeroQuillenSegre`), lifted by the trivial group scheme
`𝟙 : Spec 0 → Spec 0` (`π₀A = 0`, so both `Ĝ` and `Spf A⁰(ℂP^∞)` are a point).
Catalogue: ht-con-equivariant-cohomology-of-a-point-via-an-algebraic-group-lif. -/
noncomputable def zeroAlgebraicGroupLift :
    AlgebraicGroupLift QuillenFormalGroupSanity.zeroQuillenSegre where
  isEvenPeriodic := QuillenFormalGroupSanity.zeroTheory_isEvenPeriodic
  group := MonoidalCategoryStruct.tensorUnit _
  locallyOfFiniteType := by
    show LocallyOfFiniteType (𝟙 _)
    infer_instance
  quasiCompact := by
    show QuasiCompact (𝟙 _)
    infer_instance
  formalIso := NatIso.ofComponents (fun B => Equiv.toIso
    { toFun := fun _ => 1
      invFun := fun _ => 0
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext (CartesianMonoidalCategory.toUnit_unique _ _) })
    (fun _ => by ext; exact Subtype.ext (CartesianMonoidalCategory.toUnit_unique _ _))
  formalIso_add _ _ _ := Subtype.ext (CartesianMonoidalCategory.toUnit_unique _ _)

end MultiplicativeCohomologyTheory

