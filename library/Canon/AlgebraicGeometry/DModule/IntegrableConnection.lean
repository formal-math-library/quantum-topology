import Canon.Geometry.Manifold.VectorBundle.FlatConnection.Basic
import Canon.AlgebraicGeometry.DModule.Basic
import Canon.Topology.Sheaves.LocalSystem
import Canon.AlgebraicGeometry.Stack.LocalSystem.Moduli

open CategoryTheory TensorProduct

universe u

noncomputable section

namespace Algebra

variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]

/-- The multiplication operators `O_X → D_X`, `a ↦ (b ↦ a b)`, on `X = Spec A` (order `0`).
See more: Miličić, Lectures on algebraic theory of D-modules, §2, unnumbered, p. 134.
Catalogue: rt-def-algebraic-vector-bundle-flat-connection. -/
def multiplicationDiffOp : A →ₐ[k] diffOp k A :=
  (Algebra.lmul k A).codRestrict (diffOp k A) fun a => by
    change LinearMap.mulLeft k a ∈ diffOpAlong (AlgHom.id k A)
    refine Submodule.mem_iSup_of_mem 1 <| (mem_diffOpOrderLT_succ _ _ _).2 fun b => ?_
    rw [diffOpOrderLT_zero, Submodule.mem_bot]
    ext x
    simp only [diffOpCommutator, AlgHom.coe_id, id_eq, LinearMap.sub_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.mulLeft_apply, mul_left_comm, sub_self, LinearMap.zero_apply]

/-- A connection (Miličić) on `X = Spec A`: a `D_X`-module that is coherent, i.e. finitely
generated, as an `O_X`-module, `O_X` acting through the multiplication operators.
See more: Miličić, Lectures on algebraic theory of D-modules, §2, unnumbered, p. 134.
Catalogue: rt-def-algebraic-vector-bundle-flat-connection. -/
def IsConnectionDModule (M : Type*) [AddCommGroup M] [Module (diffOp k A) M] : Prop :=
  letI := Module.compHom M (multiplicationDiffOp k A).toRingHom
  Module.Finite A M

end Algebra

namespace AlgebraicGeometry

variable {k : Type u} [CommRing k]

/-- Two `R`-points `α, β` of `X` are infinitely close when they agree on `Spec R_red`, i.e. in
`X(R ⧸ nil R)`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.8.2, unnumbered.
Catalogue: rt-def-stratification-4. -/
def InfinitelyClose (X : CommAlgCat.{u} k ⥤ Type u) {R : CommAlgCat.{u} k} (α β : X.obj R) :
    Prop :=
  X.map (toReduction.app R) α = X.map (toReduction.app R) β

/-- A stratification (Grothendieck connection) along `X` on `p : Z → X`: bijections
`φ_αβ : Mor_α(S, Z) ≃ Mor_β(S, Z)` for infinitely close `α, β : S → X`, `S = Spec R`, functorial in
`S`, with `φ_βγ φ_αβ = φ_αγ`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.8.2, unnumbered.
Catalogue: rt-def-stratification-4. -/
structure Stratification {X Z : CommAlgCat.{u} k ⥤ Type u} (p : Z ⟶ X) where
  /-- `φ_αβ`, between the fibres of `Z(R) → X(R)` over `α` and `β`. -/
  equiv : ∀ {R : CommAlgCat.{u} k} (α β : X.obj R), InfinitelyClose X α β →
    {z : Z.obj R // p.app R z = α} ≃ {z : Z.obj R // p.app R z = β}
  /-- Functoriality in `S`. -/
  natural : ∀ {R R' : CommAlgCat.{u} k} (f : R ⟶ R') (α β : X.obj R)
    (h : InfinitelyClose X α β) (h' : InfinitelyClose X (X.map f α) (X.map f β))
    (z : {z : Z.obj R // p.app R z = α}),
    (equiv _ _ h' ⟨Z.map f z.1, (NatTrans.naturality_apply p f z.1).trans
      (congrArg (X.map f) z.2)⟩).1 = Z.map f (equiv α β h z).1
  /-- The cocycle condition `φ_βγ φ_αβ = φ_αγ`. -/
  cocycle : ∀ {R : CommAlgCat.{u} k} (α β γ : X.obj R) (hαβ : InfinitelyClose X α β)
    (hβγ : InfinitelyClose X β γ) (hαγ : InfinitelyClose X α γ)
    (z : {z : Z.obj R // p.app R z = α}), equiv β γ hβγ (equiv α β hαβ z) = equiv α γ hαγ z

end AlgebraicGeometry

namespace TopCat.Sheaf.Transport
variable {X : TopCat.{u}} {k : Type u} [CommRing k] {F : X.Sheaf (ModuleCat.{u} k)}

/-- The monodromy of a flat bundle along a loop `γ` at `x₀`: the automorphism of the fibre at `x₀`
(the stalk of the local system of horizontal sections) given by parallel transport along `γ`; it
depends only on the homotopy class of `γ`, with inverse the transport along `γ⁻¹`.
See more: Frenkel, Langlands correspondence for loop groups, §1.2.2, unnumbered, p. 27.
Catalogue: rt-def-monodromy. -/
def monodromyAlong (T : F.Transport) {x₀ : X} (γ : Path x₀ x₀) :
    F.presheaf.stalk x₀ ≃ₗ[k] F.presheaf.stalk x₀ :=
  LinearEquiv.ofLinearMap (T.map (Path.Homotopic.Quotient.mk γ))
    (T.map (Path.Homotopic.Quotient.mk γ.symm))
    (by rw [← T.map_trans, Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.symm_trans,
      T.map_refl])
    (by rw [← T.map_trans, Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm,
      T.map_refl])

end TopCat.Sheaf.Transport
section Framed
variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] [Algebra A R]
  (M W : Type*) [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup W] [Module R W]

/-- A flat bundle framed at a point `x` (Simpson): a vector bundle `E` (finitely generated
projective over `A = C^∞(X)`) with a flat connection and an identification `E_x ≅ V_x` of its fibre.
See more: Simpson, Higgs bundles and local systems, §1, p. 11-12, prose.
Catalogue: rt-def-local-system-flat-connection-correspondence. -/
structure FramedFlatKoszulBundle [IsScalarTower R A R] [Module.Finite A M] [Module.Projective A M]
    extends FlatKoszulConnection R A M where
  /-- The identification of the fibre `E_x = R ⊗[A] E` with `V_x`. -/
  frame : R ⊗[A] M ≃ₗ[R] W

end Framed
namespace AlgebraicGeometry

variable {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
  (X : CommAlgCat.{u} k ⥤ Type u)
/-- A classifying map from families of `G`-bundles with flat connection to a `k`-scheme `Y`: an
`R`-point of `Y` for each family over `R`, constant on isomorphism classes, natural in `R`.
See more: Simpson, Moduli of representations of the fundamental group I, p. 48, prose (Introduction).
See more: Simpson, Moduli of representations of the fundamental group II, p. 5, prose (Introduction).
Catalogue: rt-def-de-rham-moduli-space. -/
structure DeRhamLocalSystem.Classifier (Y : Scheme.{u}) (s : Y ⟶ Spec (.of k)) where
  /-- The point of `Y` classifying a family. -/
  map : ∀ R : CommAlgCat.{u} k, DeRhamLocalSystem G X R → (Spec (.of R) ⟶ Y)
  /-- The point lies over `Spec k`. -/
  map_comp : ∀ R L, map R L ≫ s = Spec.map (CommRingCat.ofHom (algebraMap k R))
  /-- Isomorphic families have the same point. -/
  map_eq_of_iso : ∀ R (L L' : DeRhamLocalSystem G X R), Nonempty (L ≅ L') → map R L = map R L'
  /-- Naturality in `R`. -/
  map_baseChange : ∀ {R R' : CommAlgCat.{u} k} (v : R ⟶ R') (L : DeRhamLocalSystem G X R),
    map R' ((DeRhamLocalSystem.baseChange v).obj L) =
      Spec.map (CommRingCat.ofHom v.hom.toRingHom) ≫ map R L

/-- The de Rham moduli space `M_DR`: a `k`-scheme with a classifying map through which every
classifying map to a `k`-scheme factors uniquely (it corepresents the moduli functor).
See more: Simpson, Moduli of representations of the fundamental group I, p. 48, prose (Introduction).
See more: Simpson, Moduli of representations of the fundamental group II, p. 5, prose (Introduction).
Catalogue: rt-def-de-rham-moduli-space. -/
structure DeRhamModuliSpace where
  /-- The scheme `M_DR`. -/
  space : Scheme.{u}
  /-- Its structure morphism to `Spec k`. -/
  toBase : space ⟶ Spec (.of k)
  /-- The classifying map. -/
  classifier : DeRhamLocalSystem.Classifier G X space toBase
  /-- Universality among classifying maps to `k`-schemes. -/
  universal : ∀ (Y : Scheme.{u}) (s : Y ⟶ Spec (.of k)) (c : DeRhamLocalSystem.Classifier G X Y s),
    ∃! f : space ⟶ Y, f ≫ s = toBase ∧ ∀ R L, classifier.map R L ≫ f = c.map R L

end AlgebraicGeometry
