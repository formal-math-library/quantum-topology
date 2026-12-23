import Canon.FieldTheory.Galois.Cohomology
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Sites.Hypercover.Zero
import Mathlib.CategoryTheory.Sites.Point.Category
import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech

universe w' w v u
open CategoryTheory Limits Opposite

/-- A *`G_k`-module*: a discrete abelian group with a continuous action of `G_k = Gal(k_s/k)`
(Krull topology). Here it is a discrete representation of `ks ≃ₐ[k] ks` over `ULift ℤ`;
compare Poonen's definition. `ks` is a separable closure of `k` (the binder
`[IsSepClosure k ks]` records the usual setting and is not used by the body), so that
`ks ≃ₐ[k] ks` is `G_k`. It is *finite* if its carrier is `Finite`. The coefficients `ULift ℤ`
are `ℤ` moved to the universe of `k` and `k_s`.
Original citation: Poonen, Rational Points on Varieties, §5.8.
See more: Weibel, The K-book, Chapter III, 6.10.
Catalogue: nt-def-galois-module. -/
abbrev GaloisModule (k ks : Type u) [Field k] [Field ks] [Algebra k ks] [IsSepClosure k ks] :=
  DiscreteRep (ULift.{u} ℤ) (ks ≃ₐ[k] ks)

/-- A *`G_k`-group*: a group with an action of `G_k = Gal(k_s/k)` by automorphisms
(a `MulDistribMulAction` of `ks ≃ₐ[k] ks` on the carrier) that is continuous when the group
carries the discrete topology; compare Poonen's definition. `ks` is a separable
closure of `k` (the binder `[IsSepClosure k ks]` records the usual setting and is not
used by any field), so that `ks ≃ₐ[k] ks` is `G_k`. It is *finite* if its carrier is `Finite`.
Original citation: Poonen, Rational Points on Varieties, §5.8.
See more: Weibel, The K-book, Chapter III, 6.10.
Catalogue: nt-def-galois-module. -/
structure GaloisGrp (k ks : Type u) [Field k] [Field ks] [Algebra k ks] [IsSepClosure k ks] where
  /-- The underlying group. -/
  carrier : Type u
  [group : Group carrier]
  [action : MulDistribMulAction (ks ≃ₐ[k] ks) carrier]
  /-- The action map is continuous when the group carries the discrete topology. -/
  continuous_smul : letI : TopologicalSpace carrier := ⊥
    Continuous fun p : (ks ≃ₐ[k] ks) × carrier => p.1 • p.2

attribute [instance] GaloisGrp.group GaloisGrp.action

namespace AlgebraicGeometry.Scheme

variable {k ks : Type u} [Field k] [Field ks] [Algebra k ks] [IsSepClosure k ks]

attribute [local instance] IsSepClosure.sep_closed

/-- The automorphism `Spec σ` of the geometric point `Spec k_s → Spec k` in `Over (Spec k)`.
Original citation: Poonen, Rational Points on Varieties, Definition 6.4.4.
See more: Stacks Project, Tag 04JQ; Nguyễn, Non-abelian descent types, arXiv:2401.00340.
Original citation: Milne, Lectures on Étale Cohomology, §6.
See more: Stacks Project, Tags 04JK and 03QT.
Catalogue: nt-con-discrete-galois-module-m-f-of-an-tale-sheaf-on-a-field. -/
noncomputable def sepClosureOverHom (σ : ks ≃ₐ[k] ks) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k ks))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k ks))) :=
  Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom))
    (by dsimp only [Over.mk_hom]; rw [← Spec.map_comp]; congr 1; ext x; exact σ.commutes x)

/-- The automorphism `ξ ↦ Spec σ ≫ ξ` of the point `Spec k_s → Spec k` of `(Spec k)_et`, for
`ks` a separable closure of `k` (the binder `[IsSepClosure k ks]`; the point needs only the
separable closedness of `ks` that it gives).
Original citation: Poonen, Rational Points on Varieties, Definition 6.4.4.
See more: Stacks Project, Tag 04JQ; Nguyễn, Non-abelian descent types, arXiv:2401.00340.
Original citation: Milne, Lectures on Étale Cohomology, §6.
See more: Stacks Project, Tags 04JK and 03QT.
Catalogue: nt-con-discrete-galois-module-m-f-of-an-tale-sheaf-on-a-field. -/
noncomputable def sepClosurePointHom (σ : ks ≃ₐ[k] ks) :
    pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap k ks))) ⟶
      pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap k ks))) :=
  ⟨Functor.whiskerLeft (Etale.forget _) (coyoneda.map (sepClosureOverHom σ).op)⟩

variable (k ks) in
/-- The `G_k`-object `F(k_s) = colim F(X)` of a sheaf `F` on `(Spec k)_et`, over the étale
neighbourhoods `(X, ξ : Spec k_s → X)`; `σ` acts by `[x, ξ] ↦ [x, Spec σ ≫ ξ]`. For `A = Type`
it is Poonen's `G_k`-set, for abelian groups Milne's discrete `G`-module `M_F`. `ks` is a
separable closure of `k` (the binder `[IsSepClosure k ks]`; the bodies use only the separable
closedness of `ks` that it gives), so that the acting group `ks ≃ₐ[k] ks` is `G_k`: a separably
closed `ks` that is not algebraic over `k` (`ℂ` over `ℚ`) is not admitted.
Original citation: Poonen, Rational Points on Varieties, Definition 6.4.4.
See more: Stacks Project, Tag 04JQ; Nguyễn, Non-abelian descent types, arXiv:2401.00340.
Original citation: Milne, Lectures on Étale Cohomology, §6.
See more: Stacks Project, Tag 04JK; Nguyễn, Non-abelian descent types, arXiv:2401.00340.
Catalogue: nt-con-discrete-galois-module-m-f-of-an-tale-sheaf-on-a-field. -/
noncomputable def galoisStalk (A : Type*) [Category A] [HasColimitsOfSize.{u, u} A]
    (F : Sheaf (smallEtaleTopology (Spec (.of k))) A) : Action A (ks ≃ₐ[k] ks) where
  V := (pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap k ks)))).sheafFiber.obj F
  ρ :=
    { toFun σ := (sepClosurePointHom σ).sheafFiber.app F
      map_one' := by
        have : sepClosurePointHom (1 : ks ≃ₐ[k] ks) = 𝟙 _ := by
          refine GrothendieckTopology.Point.hom_ext (NatTrans.ext (funext fun X => ?_))
          ext x
          change sepClosureOverHom 1 ≫ x = x
          rw [show sepClosureOverHom (1 : ks ≃ₐ[k] ks) = 𝟙 _ from
            Over.OverMorphism.ext (Spec.map_id _)]
          exact Category.id_comp _
        rw [this, GrothendieckTopology.Point.Hom.sheafFiber_id]; rfl
      map_mul' σ τ := by
        have : sepClosurePointHom (σ * τ) = sepClosurePointHom σ ≫ sepClosurePointHom τ := by
          refine GrothendieckTopology.Point.hom_ext (NatTrans.ext (funext fun X => ?_))
          ext x
          change sepClosureOverHom (σ * τ) ≫ x = sepClosureOverHom σ ≫ sepClosureOverHom τ ≫ x
          rw [show sepClosureOverHom (σ * τ) = sepClosureOverHom σ ≫ sepClosureOverHom τ from
            Over.OverMorphism.ext (Spec.map_comp (CommRingCat.ofHom τ.toRingHom)
              (CommRingCat.ofHom σ.toRingHom))]
          exact Category.assoc _ _ _
        rw [this, GrothendieckTopology.Point.Hom.sheafFiber_comp]; rfl }

end AlgebraicGeometry.Scheme

namespace CategoryTheory.PreZeroHypercover

variable {C : Type u} [Category.{v} C] [HasFiniteWidePullbacks C] {S : C}

/-- A family `{Uᵢ → S}` as the formal coproduct `∐ᵢ (Uᵢ → S)` in `Over S`.
Original citation: Poonen, Rational Points on Varieties, §6.4.4.
See more: Stacks Project, Tag 03AL, Tag 03AM and Tag 03F4.
Catalogue: nt-con-ech-complex-2. -/
def toFormalCoproduct : PreZeroHypercover.{w} S ⥤ FormalCoproduct.{w} (Over S) where
  obj E := ⟨E.I₀, fun i => Over.mk (E.f i)⟩
  map φ := ⟨φ.s₀, fun i => Over.homMk (φ.h₀ i) (φ.w₀ i)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable (S) in
/-- The Čech complexes `C^•(𝒰, F)` of all families `𝒰` over `S`, contravariant in refinements.
Original citation: Poonen, Rational Points on Varieties, §6.4.4.
See more: Stacks Project, Tag 03AL, Tag 03AM and Tag 03F4.
Catalogue: nt-con-ech-complex-2. -/
noncomputable def cechComplexDiagram (F : Cᵒᵖ ⥤ AddCommGrpCat.{w}) :
    (PreZeroHypercover.{w} S)ᵒᵖ ⥤ CochainComplex AddCommGrpCat.{w} ℕ :=
  (toFormalCoproduct ⋙ FormalCoproduct.cechFunctor ⋙
    (Functor.whiskeringRight _ _ _).obj
      ((FormalCoproduct.evalOp _ _).obj ((Over.forget S).op ⋙ F)).rightOp ⋙
    (Functor.opUnopEquiv _ _).inverse ⋙ (AlgebraicTopology.alternatingCofaceMapComplex _).op).leftOp

/-- The Čech complex `C^•(𝒰, F)` of a family `𝒰 = {Uᵢ → S}` with coefficients in an abelian
presheaf `F`: `C^p = ∏_{(i₀,…,i_p) ∈ I^{p+1}} F(U_{i₀} ×_S ⋯ ×_S U_{i_p})`, with
`d^p = Σ_j (-1)^j (pr_ĵ)^*`. Its elements in degree `q` are the Čech `q`-cochains.
Original citation: Poonen, Rational Points on Varieties, §6.4.4.
See more: Stacks Project, Tag 03AL, Tag 03AM and Tag 03F4.
Catalogue: nt-con-ech-complex-2. -/
noncomputable def cechComplex (E : PreZeroHypercover.{w} S) (F : Cᵒᵖ ⥤ AddCommGrpCat.{w}) :
    CochainComplex AddCommGrpCat.{w} ℕ :=
  (cechComplexDiagram S F).obj (op E)

/-- The Čech `q`-cocycles `ker(d^q) ⊆ C^q(𝒰, F)`.
Original citation: Poonen, Rational Points on Varieties, Definition 6.4.7.
See more: Stacks Project, Cohomology on Sites, (8.0.1) and Definition 8.1; Nicolaescu, Lectures on the
Geometry of Manifolds; Robbin–Salamon, Introduction to Differential Topology.
Catalogue: nt-def-ech-cochain-cocycle-coboundary. -/
noncomputable def cechCocycles (E : PreZeroHypercover.{w} S) (F : Cᵒᵖ ⥤ AddCommGrpCat.{w})
    (q : ℕ) : AddSubgroup ((E.cechComplex F).X q) :=
  ((E.cechComplex F).dFrom q).hom.ker

/-- The Čech `q`-coboundaries `im(d^{q-1}) ⊆ C^q(𝒰, F)`, which is `0` for `q = 0`.
Original citation: Poonen, Rational Points on Varieties, Definition 6.4.7.
See more: Stacks Project, Cohomology on Sites, (8.0.1) and Definition 8.1; Nicolaescu, Lectures on the
Geometry of Manifolds; Robbin–Salamon, Introduction to Differential Topology.
Catalogue: nt-def-ech-cochain-cocycle-coboundary. -/
noncomputable def cechCoboundaries (E : PreZeroHypercover.{w} S) (F : Cᵒᵖ ⥤ AddCommGrpCat.{w})
    (q : ℕ) : AddSubgroup ((E.cechComplex F).X q) :=
  ((E.cechComplex F).dTo q).hom.range

/-- The Čech cohomology `Ȟ^q(𝒰, F) = ker(d^q) / im(d^{q-1})` of a fixed family `𝒰`.
Original citation: Poonen, Rational Points on Varieties, §6.4.4.
See more: Stacks Project, Tag 03AM; Robbin–Salamon, Introduction to Differential Topology, 6.5.3.
Catalogue: nt-def-ech-cohomology-of-a-covering. -/
noncomputable def cechCohomology (E : PreZeroHypercover.{w} S) (F : Cᵒᵖ ⥤ AddCommGrpCat.{w})
    (q : ℕ) : AddCommGrpCat.{w} :=
  (E.cechComplex F).homology q

/-- `𝒰 = {Uᵢ → S}` *refines* `𝒱 = {Vⱼ → S}`: there are `π : I → J` and `Uᵢ → V_{π(i)}` over `S`.
Original citation: Poonen, Rational Points on Varieties, Definition 6.4.9.
See more: Stacks Project, Tag 00VT; Vistoli, Notes on Grothendieck topologies, arXiv:math/0412512.
Catalogue: nt-def-refinement-of-a-covering-2. -/
def Refines (E : PreZeroHypercover.{w} S) (E' : PreZeroHypercover.{w'} S) : Prop :=
  Nonempty (E.Hom E')

/-- The morphism `Ȟ^q(𝒱, F) → Ȟ^q(𝒰, F)` induced by a refinement datum `𝒰 ⟶ 𝒱`.
Original citation: Poonen, Rational Points on Varieties, §6.4.4.
See more: Stacks Project, Tag 03F4; Wedhorn, Adic spaces, arXiv:1910.05934; Bauer, Characteristic
classes, Theorem 4.1.3.
Catalogue: nt-con-refinement-induced-morphism-on-ech-cohomology. -/
noncomputable def Hom.cechCohomologyMap {E E' : PreZeroHypercover.{w} S} (φ : E.Hom E')
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{w}) (q : ℕ) : E'.cechCohomology F q ⟶ E.cechCohomology F q :=
  HomologicalComplex.homologyMap ((cechComplexDiagram S F).map (show E ⟶ E' from φ).op) q

end CategoryTheory.PreZeroHypercover

namespace CategoryTheory.Precoverage

variable {C : Type u} [Category.{v} C] [HasFiniteWidePullbacks C]

/-- The diagram `𝒰 ↦ Ȟ^q(𝒰, F)` on the `K`-coverings of `S` and refinement data.
Original citation: Poonen, Rational Points on Varieties, Definition 6.4.10.
See more: Stacks Project, Tag 03P0; Bauer, Characteristic classes.
Catalogue: nt-def-ech-cohomology-2. -/
noncomputable def cechCohomologyDiagram (K : Precoverage C) (S : C)
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{w}) (q : ℕ) :
    (K.ZeroHypercover.{w} S)ᵒᵖ ⥤ AddCommGrpCat.{max u v (w + 1)} :=
  ({ obj E := E.toPreZeroHypercover, map f := f } :
      K.ZeroHypercover.{w} S ⥤ PreZeroHypercover.{w} S).op ⋙
    PreZeroHypercover.cechComplexDiagram S F ⋙ HomologicalComplex.homologyFunctor _ _ q ⋙
    AddCommGrpCat.uliftFunctor.{max u v (w + 1), w}

/-- The Čech cohomology `Ȟ^q(S, F) = colim_𝒰 Ȟ^q(𝒰, F)` over the `K`-coverings `𝒰` of `S`.
Original citation: Poonen, Rational Points on Varieties, Definition 6.4.10.
See more: Stacks Project, Tag 03P0; Bauer, Characteristic classes.
Catalogue: nt-def-ech-cohomology-2. -/
noncomputable def cechCohomology (K : Precoverage C) (S : C) (F : Cᵒᵖ ⥤ AddCommGrpCat.{w})
    (q : ℕ) : AddCommGrpCat.{max u v (w + 1)} :=
  colimit (K.cechCohomologyDiagram S F q)

end CategoryTheory.Precoverage
