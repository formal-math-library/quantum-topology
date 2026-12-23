import Canon.AlgebraicTopology.ComplexOriented.QuillenFormalGroup
import Canon.RingTheory.Coalgebra.Smooth
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.RingTheory.Coalgebra.TensorProduct
import Mathlib.RingTheory.Flat.Stability

noncomputable section

universe u

open CategoryTheory Opposite TensorProduct AlgebraicGeometry TopCat

namespace FlatCocommCoalgCat
variable {R : Type u} [CommRing R] (R' : Type u) [CommRing R'] [Algebra R R']

/-- The base change functor `f^* : cCAlg^♭_R → cCAlg^♭_{R'}` along `f : R → R'` (an `R`-algebra
structure on `R'`): extension of scalars `C ↦ R' ⊗_R C`, a flat cocommutative `R'`-coalgebra with
`Δ(r ⊗ c) = Σ (r ⊗ c₁) ⊗ (1 ⊗ c₂)` and `ε(r ⊗ c) = r f(ε c)`, and `g ↦ id ⊗ g` on morphisms.
See more: Lurie, Elliptic cohomology II, §1.1.3, unnumbered, prose before Proposition 1.1.19, p. 21.
Catalogue: ht-con-base-change-functor-for-smooth-coalgebras-over-commutative-r. -/
def baseChange : FlatCocommCoalgCat.{u, u} R ⥤ FlatCocommCoalgCat.{u, u} R' where
  obj C :=
    haveI := C.property.1
    haveI := C.property.2
    ⟨CoalgCat.of R' (R' ⊗[R] C.obj), inferInstanceAs (Module.Flat R' (R' ⊗[R] C.obj)),
      inferInstanceAs (Coalgebra.IsCocomm R' (R' ⊗[R] C.obj))⟩
  map g := ObjectProperty.homMk (CoalgCat.ofHom
    (Coalgebra.TensorProduct.map (CoalgHom.id R' R') g.hom.toCoalgHom))
  map_id C := by
    ext x
    induction x using TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul r c => rfl
    | add x y hx hy => exact (map_add _ x y).trans (by rw [hx, hy]; rfl)
  map_comp f g := by
    ext x
    induction x using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | tmul r c => rfl
    | add x y hx hy => exact (map_add _ x y).trans (by rw [hx, hy]; exact (map_add _ _ _).symm)
end FlatCocommCoalgCat

namespace EInfinityRingSpace
variable {P : Operad.EInfinityPair.{u}}

/-- Auxiliary: the underlying-space functor `A ↦ Ω^∞Ĝ(A) = A ×_{π₀A} Nil(π₀A)` of the formal
completion `Ĝ` of the underlying-spectrum functor `G : CAlg^cn_R → Sp^cn`, `G(A) = A`: the points
`a` of `A` whose component `[a] ∈ π₀A` is nilpotent, `[a]ⁿ⁺¹ = [0]` for some `n`, topologised as a
subspace; a map `A → B` under `R` acts by restriction.
See more: Lurie, Elliptic cohomology II: orientations, §1.6.4, unnumbered, prose, p. 63.
Catalogue: ht-con-formal-completion-of-the-underlying-spectrum-functor-of-a-co. -/
def formalCompletionAffineLineSpace (R : EInfinityRingSpace P) : Under R ⥤ TopCat.{u} where
  obj A := TopCat.of {a : A.right.carrier //
    ∃ n : ℕ, (A.right.pi0Mul (.mk a))^[n] (.mk a) = A.right.pi0Zero}
  map {A B} g :=
    have pres : ∀ a : A.right.carrier,
        (∃ n : ℕ, (A.right.pi0Mul (.mk a))^[n] (.mk a) = A.right.pi0Zero) →
          ∃ n : ℕ, (B.right.pi0Mul (.mk (g.right.toContinuousMap a)))^[n]
            (.mk (g.right.toContinuousMap a)) = B.right.pi0Zero := by
      rintro a ⟨n, hn⟩; refine ⟨n, ?_⟩
      obtain ⟨φ, hφm⟩ : ∃ φ : ZerothHomotopy A.right.carrier → ZerothHomotopy B.right.carrier,
          ∀ x, φ (.mk x) = .mk (g.right.toContinuousMap x) :=
        ⟨Quotient.map g.right.toContinuousMap fun _ _ h => h.map g.right.toContinuousMap.continuous,
          fun _ => rfl⟩
      have hφ : ∀ x y, φ (A.right.pi0Mul x y) = B.right.pi0Mul (φ x) (φ y) := by
        intro x y
        induction x using ZerothHomotopy.rec
        induction y using ZerothHomotopy.rec
        rw [hφm, hφm]
        exact (hφm _).trans (congrArg ZerothHomotopy.mk ((g.right.isHom_mul _ _).trans
          (congrArg _ (funext fun i => by fin_cases i <;> rfl))))
      have h0 : φ A.right.pi0Zero = B.right.pi0Zero := (hφm _).trans (congrArg ZerothHomotopy.mk
        ((g.right.isHom_add _ _).trans (congrArg _ (funext fun i => Fin.elim0 i))))
      have key : ∀ m : ℕ, φ ((A.right.pi0Mul (.mk a))^[m] (.mk a)) =
          (B.right.pi0Mul (.mk (g.right.toContinuousMap a)))^[m]
            (.mk (g.right.toContinuousMap a)) := by
        intro m; induction m with
        | zero => exact hφm a
        | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hφ, ih, hφm]
      rw [← key, hn, h0]
    TopCat.ofHom ⟨fun a => ⟨g.right.toContinuousMap a.1, pres a.1 a.2⟩,
      (g.right.toContinuousMap.continuous.comp continuous_subtype_val).subtype_mk _⟩
  map_id _ := rfl
  map_comp _ _ := rfl
end EInfinityRingSpace

namespace AlgebraicGeometry.Scheme
variable {R : CommRingCat.{u}}

/-- The functor of points `B ↦ G(B) = Hom_{Spec R}(Spec B, G)` of a group scheme `G` over
`Spec R`, with the group structure of `G`.
See more: Hazewinkel, Formal groups and applications, (E.4.7), unnumbered, p. 426.
Catalogue: ht-def-algebroid-formal-group. -/
abbrev groupPoints (G : Over (Spec R)) [GrpObj G] : CommAlgCat.{u} R ⥤ GrpCat.{u} :=
  (algSpec R).rightOp ⋙ yonedaGrpObj G

/-- The reduction map `B → B_red = B/Nil(B)` of an `R`-algebra.
See more: Hazewinkel, Formal groups and applications, (E.4.7), unnumbered, p. 426.
Catalogue: ht-def-algebroid-formal-group. -/
abbrev nilReduction (B : CommAlgCat.{u} R) : B ⟶ CommAlgCat.of R (B ⧸ nilradical B) :=
  CommAlgCat.ofHom (Ideal.Quotient.mkₐ R (nilradical B))

/-- The formal completion `Ĝ` of a group scheme `G` over `Spec R` at the identity section:
`Ĝ(B) = ker(G(B) → G(B/Nil(B)))`, the `B`-points of `G` that are the identity modulo nilpotents.
See more: Hazewinkel, Formal groups and applications, (E.4.7), unnumbered, p. 426.
See more: Lurie, A survey of elliptic cohomology, §1, unnumbered (prose), p. 11.
Catalogue: ht-def-algebroid-formal-group. -/
def formalCompletion (G : Over (Spec R)) [GrpObj G] : CommAlgCat.{u} R ⥤ GrpCat.{u} where
  obj B := GrpCat.of ((groupPoints G).map (nilReduction B)).hom.ker
  map {B C} f := GrpCat.ofHom ((((groupPoints G).map f).hom.comp
      ((groupPoints G).map (nilReduction B)).hom.ker.subtype).codRestrict
        ((groupPoints G).map (nilReduction C)).hom.ker fun x => by
    have hsq : f ≫ nilReduction C = nilReduction B ≫
          CommAlgCat.ofHom (Ideal.quotientMapₐ (nilradical C) f.hom fun b hb =>
            Ideal.mem_comap.2 (mem_nilradical.2 ((mem_nilradical.1 hb).map f.hom))) := by
      ext b; rfl
    have h := congrArg (fun φ => ((groupPoints G).map φ).hom x.1) hsq
    simp only [Functor.map_comp, GrpCat.hom_comp, MonoidHom.comp_apply] at h
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype, h, MonoidHom.mem_ker.1 x.2,
      map_one])
  map_id B := by ext x; exact congrArg (fun φ => (φ.hom x.1 : _)) ((groupPoints G).map_id B)
  map_comp f g := by ext x; exact congrArg (fun φ => (φ.hom x.1 : _)) ((groupPoints G).map_comp f g)

/-- An identification of a monoid-valued functor `H` on `R`-algebras with the formal completion
`Ĝ` of a group scheme `G`: a natural bijection `H(B) ≅ Ĝ(B)` carrying the sum to the product.
See more: Hazewinkel, Formal groups and applications, (E.4.7), unnumbered, p. 426.
Catalogue: ht-def-algebroid-formal-group. -/
structure FormalCompletionEquiv (H : CommAlgCat.{u} R ⥤ AddMonCat.{u}) (G : Over (Spec R))
    [GrpObj G] where
  /-- The natural bijection `H(B) ≅ Ĝ(B)`. -/
  iso : H ⋙ CategoryTheory.forget AddMonCat ≅ formalCompletion G ⋙ CategoryTheory.forget GrpCat
  /-- The bijection carries the sum `x + y` of `H(B)` to the product in `Ĝ(B)`. -/
  map_add (B : CommAlgCat.{u} R) (x y : H.obj B) :
    (iso.hom.app B (x + y) : (formalCompletion G).obj B) =
      (iso.hom.app B x : (formalCompletion G).obj B) * iso.hom.app B y

/-- The germ on `Ĝ` of a global function `s ∈ Γ(G, O_G)`: a point `g : Spec B → G` of `Ĝ(B)`
goes to `g^*s ∈ Γ(Spec B, O) = B`; it is natural in `B`, a function on the formal group `Ĝ`.
See more: Lurie, A survey of elliptic cohomology, §1, unnumbered (prose), p. 11.
Catalogue: ht-con-equivariant-cohomology-of-a-point-via-an-algebraic-group-lif. -/
def formalGerm (G : Over (Spec R)) [GrpObj G] (s : Γ(G.left, ⊤)) :
    formalCompletion G ⋙ CategoryTheory.forget GrpCat ⟶
      CategoryTheory.forget (CommAlgCat.{u} R) where
  app B := TypeCat.ofHom fun g => (ΓSpecIso (CommRingCat.of B)).hom (g.1.left.appTop s)
  naturality B C f := by
    have key : ∀ y : (algSpec R).obj (op B) ⟶ G,
        (ΓSpecIso (CommRingCat.of C)).hom (((algSpec R).map f.op ≫ y).left.appTop s) =
          f ((ΓSpecIso (CommRingCat.of B)).hom (y.left.appTop s)) := by
      intro y
      rw [Over.comp_left, Hom.comp_appTop, algSpec_map_left]
      exact ConcreteCategory.congr_hom (ΓSpecIso_naturality _) _
    ext g
    exact key g.1
end AlgebraicGeometry.Scheme

/-- A formal group law `F` over `R` is *algebroid* if it is the formal completion of an algebraic
group scheme: a group scheme `G → Spec R` of finite type with `Ĝ(B) ≅ (Nil(B), +_F)` naturally.
See more: Hazewinkel, Formal groups and applications, (E.4.7), unnumbered, p. 426.
Catalogue: ht-def-algebroid-formal-group. -/
def FormalGroup.IsAlgebroid {R : CommRingCat.{u}} (F : FormalGroup R) : Prop :=
  ∃ (G : Over (Spec R)) (_ : GrpObj G), LocallyOfFiniteType G.hom ∧ QuasiCompact G.hom ∧
    Nonempty (Scheme.FormalCompletionEquiv F.nilpotentPointFunctor G)

namespace MultiplicativeCohomologyTheory
variable {T : MultiplicativeCohomologyTheory.{u}}
  {μ : TopCat.of (infiniteComplexProjectiveSpace.{u} × infiniteComplexProjectiveSpace.{u}) ⟶
    infiniteComplexProjectiveSpace.{u}}

/-- An algebraic group lifting the formal group of an even periodic `A`: a group scheme `G` of
finite type over `π₀A` with its formal completion identified with `Ĝ = Spf A⁰(ℂP^∞)` as groups.
See more: Lurie, A survey of elliptic cohomology, §1, unnumbered (prose), p. 11.
Catalogue: ht-con-equivariant-cohomology-of-a-point-via-an-algebraic-group-lif. -/
structure AlgebraicGroupLift (Q : T.ClassicalQuillenFormalGroup μ) where
  /-- The theory `A` is even periodic. -/
  isEvenPeriodic : T.IsEvenPeriodic
  /-- The algebraic group `G` over `Spec π₀A`. -/
  group : Over (Spec (CommRingCat.of (T.coeff 0)))
  [grpObj : GrpObj group]
  /-- The structure map `G → Spec π₀A` is locally of finite type. -/
  locallyOfFiniteType : LocallyOfFiniteType group.hom
  /-- The structure map `G → Spec π₀A` is quasi-compact (with the above: `G` is of finite type). -/
  quasiCompact : QuasiCompact group.hom
  /-- `Ĝ ≅ Spf A⁰(ℂP^∞)` on points. -/
  formalIso : Q.toFunctor ⋙ forget AddCommGrpCat ≅ Scheme.formalCompletion group ⋙ forget GrpCat
  /-- The identification carries the formal group law of `Spf A⁰(ℂP^∞)` to the group law of `Ĝ`. -/
  formalIso_add (B : CommAlgCat.{u} (T.coeff 0)) (x y : Q.toFunctor.obj B) :
    (formalIso.hom.app B (x + y) : (Scheme.formalCompletion group).obj B) =
      (formalIso.hom.app B x : (Scheme.formalCompletion group).obj B) * formalIso.hom.app B y

attribute [instance] AlgebraicGroupLift.grpObj

variable {Q : T.ClassicalQuillenFormalGroup μ}

/-- The (conjectural) equivariant cohomology of a point `A_{S¹}(∗) = Γ(G, O_G)`, the ring of
global functions on the algebraic group `G` lifting `Ĝ`.
See more: Lurie, A survey of elliptic cohomology, §1, unnumbered (prose), p. 11.
Catalogue: ht-con-equivariant-cohomology-of-a-point-via-an-algebraic-group-lif. -/
def AlgebraicGroupLift.equivariantCohomologyPoint (L : AlgebraicGroupLift Q) : CommRingCat.{u} :=
  Γ(L.group.left, ⊤)

/-- The completion map `A_{S¹}(∗) = Γ(G, O_G) → A(ℂP^∞)`: a function on `G` goes to its germ on
`Ĝ ≅ Spf A⁰(ℂP^∞)`, a function on `Spf A⁰(ℂP^∞)`, i.e. an element of the completed `A⁰(ℂP^∞)`.
See more: Lurie, A survey of elliptic cohomology, §1, unnumbered (prose), p. 11.
Catalogue: ht-con-equivariant-cohomology-of-a-point-via-an-algebraic-group-lif. -/
def AlgebraicGroupLift.completionMap (L : AlgebraicGroupLift Q) (s : Γ(L.group.left, ⊤)) :
    T.formalSpectrum _ (complexProjectiveLineBase ≫ complexProjectiveLineIncl) ⟶
      forget (CommAlgCat.{u} (T.coeff 0)) :=
  Q.iso.inv ≫ L.formalIso.hom ≫ Scheme.formalGerm L.group s

end MultiplicativeCohomologyTheory
