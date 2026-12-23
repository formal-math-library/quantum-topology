import Canon.CategoryTheory.Linear.DifferentialGraded.Simpson

universe w v v' u u'

namespace CategoryTheory
open TensorProduct DGCategory

namespace DGCategory

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [DGCategory k C]

/-- The Koszul swap `a ⊠ b ↦ (-1)^{|a||b|} b ⊠ a` of `V ⊠ V` on Hom modules (with `a` split into
its even and odd parts): the action on morphisms of the swap functor `V ⊠ V → V ⊠ V`.
See more: Simpson, Higgs bundles and local systems, p. 40-41, prose.
Catalogue: rt-def-monoidal-differential-graded-category. -/
noncomputable def extTensorSwap (U U' V V' : C) :
    ExtTensorHom k U U' V V' →ₗ[k] ExtTensorHom k U' U V' V :=
  TensorProduct.lift
    ((TensorProduct.mk k (U' ⟶ V') (U ⟶ V)).flip ∘ₗ
        (LinearMap.id - gradedScale (fun i => if Even i then 0 else 1) U V) +
      ((TensorProduct.mk k (U' ⟶ V') (U ⟶ V)).flip.compl₂ (parity U' V')) ∘ₗ
        gradedScale (fun i => if Even i then 0 else 1) U V)

end DGCategory

variable (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [DGCategory k C]

/-- The data of a d.g.t.c. before the coherence axioms: a functor of d.g.c.'s `⊗ : V ⊠ V → V`
(`k`-linear on `Hom(U, V) ⊗ Hom(U', V')`, degree-preserving, commuting with `d`, sending
`𝟙 ⊠ 𝟙` to `𝟙` and the Koszul-signed composite of `V ⊠ V` to the composite), an associativity
constraint `α : (U ⊗ V) ⊗ W ≅ U ⊗ (V ⊗ W)` and a commutativity constraint `φ : U ⊗ V ≅ V ⊗ U`,
both closed of degree `0`; `α` is natural, and `φ` is natural from `⊗` to `⊗ ∘ swap`, the swap
carrying the Koszul sign.
See more: Simpson, Higgs bundles and local systems, p. 40-41, prose.
Catalogue: rt-def-monoidal-differential-graded-category. -/
structure DGTensorConstraints where
  tensorObj : C → C → C
  tensorHom : ∀ {U U' V V' : C}, ExtTensorHom k U U' V V' →ₗ[k] (tensorObj U U' ⟶ tensorObj V V')
  tensorHom_mem : ∀ {U U' V V' : C} {n : ℕ} {x : ExtTensorHom k U U' V V'},
    x ∈ extTensorHomDeg U U' V V' n → tensorHom x ∈ homDeg _ _ n
  tensorHom_d : ∀ {U U' V V' : C} (x : ExtTensorHom k U U' V V'),
    tensorHom (extTensorD U U' V V' x) = d _ _ (tensorHom x)
  tensorHom_id : ∀ U U' : C, tensorHom (𝟙 U ⊗ₜ[k] 𝟙 U') = 𝟙 (tensorObj U U')
  tensorHom_comp : ∀ {U U' V V' W W' : C} (x : ExtTensorHom k U U' V V')
    (y : ExtTensorHom k V V' W W'),
    tensorHom (extTensorComp U U' V V' W W' x y) = tensorHom x ≫ tensorHom y
  assoc : ∀ U V W : C, tensorObj (tensorObj U V) W ≅ tensorObj U (tensorObj V W)
  assoc_mem : ∀ U V W : C, (assoc U V W).hom ∈ cycles 0 _ _
  assoc_naturality : ∀ {U V W U' V' W' : C} (a : U ⟶ U') (b : V ⟶ V') (c : W ⟶ W'),
    tensorHom (tensorHom (a ⊗ₜ[k] b) ⊗ₜ[k] c) ≫ (assoc U' V' W').hom =
      (assoc U V W).hom ≫ tensorHom (a ⊗ₜ[k] tensorHom (b ⊗ₜ[k] c))
  comm : ∀ U V : C, tensorObj U V ≅ tensorObj V U
  comm_mem : ∀ U V : C, (comm U V).hom ∈ cycles 0 _ _
  comm_naturality : ∀ {U U' V V' : C} (x : ExtTensorHom k U U' V V'),
    tensorHom x ≫ (comm V V').hom = (comm U U').hom ≫ tensorHom (extTensorSwap U U' V V' x)

namespace DGTensorConstraints

variable {k C}

/-- The canonical axioms on the constraints `α`, `φ` of a d.g.t.c.: the pentagon for `α`, the
hexagon relating `α` and `φ`, and `φ_{V,U} φ_{U,V} = 1`. (Mac Lane's coherence theorem turns these
into Simpson's formulation: every canonically built automorphism is the identity.)
See more: Simpson, Higgs bundles and local systems, §6, p. 67, prose.
Catalogue: rt-def-coherence-axioms. -/
structure CoherenceAxioms (T : DGTensorConstraints k C) : Prop where
  pentagon : ∀ W X Y Z : C,
    T.tensorHom ((T.assoc W X Y).hom ⊗ₜ[k] 𝟙 Z) ≫ (T.assoc W (T.tensorObj X Y) Z).hom ≫
        T.tensorHom (𝟙 W ⊗ₜ[k] (T.assoc X Y Z).hom) =
      (T.assoc (T.tensorObj W X) Y Z).hom ≫ (T.assoc W X (T.tensorObj Y Z)).hom
  hexagon : ∀ X Y Z : C,
    (T.assoc X Y Z).hom ≫ (T.comm X (T.tensorObj Y Z)).hom ≫ (T.assoc Y Z X).hom =
      T.tensorHom ((T.comm X Y).hom ⊗ₜ[k] 𝟙 Z) ≫ (T.assoc Y X Z).hom ≫
        T.tensorHom (𝟙 Y ⊗ₜ[k] (T.comm X Z).hom)
  symmetry : ∀ X Y : C, (T.comm X Y).hom ≫ (T.comm Y X).hom = 𝟙 _

/-- A unit object: an object `1` with isomorphisms `λ_U : 1 ⊗ U ≅ U`, closed of degree `0` and
natural in `U` for morphisms of all degrees, satisfying the triangle axiom
`α_{X,1,Y} ≫ (𝟙 ⊗ λ_Y) = ρ_X ⊗ 𝟙` with `ρ_X = φ_{X,1} ≫ λ_X`.
See more: Simpson, Higgs bundles and local systems, §6, p. 67, prose.
Catalogue: rt-def-unit-object. -/
structure Unit (T : DGTensorConstraints k C) where
  obj : C
  leftUnitor : ∀ U : C, T.tensorObj obj U ≅ U
  leftUnitor_mem : ∀ U : C, (leftUnitor U).hom ∈ cycles 0 _ _
  leftUnitor_naturality : ∀ {U V : C} (a : U ⟶ V),
    T.tensorHom (𝟙 obj ⊗ₜ[k] a) ≫ (leftUnitor V).hom = (leftUnitor U).hom ≫ a
  triangle : ∀ X Y : C,
    (T.assoc X obj Y).hom ≫ T.tensorHom (𝟙 X ⊗ₜ[k] (leftUnitor Y).hom) =
      T.tensorHom (((T.comm X obj).hom ≫ (leftUnitor X).hom) ⊗ₜ[k] 𝟙 Y)

end DGTensorConstraints

/-- A *differential graded tensor category* (d.g.t.c.): a d.g.c. with a tensor functor of d.g.c.'s
`V ⊠ V → V`, associativity and (Koszul-signed) commutativity constraints satisfying the canonical
axioms, and a unit object.
See more: Simpson, Higgs bundles and local systems, p. 40-41, prose.
Catalogue: rt-def-monoidal-differential-graded-category. -/
class DGTensorCategory extends DGTensorConstraints k C where
  coherence : toDGTensorConstraints.CoherenceAxioms
  unit : toDGTensorConstraints.Unit

variable (D : Type u') [Category.{v'} D] [Preadditive D] [Linear k D] [DGCategory k D]

/-- A *tensor functor* `V → Q` of d.g.t.c.'s: a functor of d.g.c.'s `F` with isomorphisms
`τ : F(U ⊗ V) ≅ F U ⊗ F V` closed of degree `0` and natural, compatible with the associativity
constraints (and the further compatibilities recorded in the fields below), together with
an isomorphism `F(1) ≅ 1` closed of degree `0` compatible with the left unitors.
See more: Simpson, Higgs bundles and local systems, p. 41, prose.
Catalogue: rt-def-monoidal-functor. -/
structure DGTensorFunctor [T : DGTensorCategory k C] [T' : DGTensorCategory k D]
    extends DGFunctor k C D where
  tensorIso : ∀ U V : C, obj (T.tensorObj U V) ≅ T'.tensorObj (obj U) (obj V)
  tensorIso_mem : ∀ U V : C, (tensorIso U V).hom ∈ cycles 0 _ _
  tensorIso_naturality : ∀ {U U' V V' : C} (a : U ⟶ U') (b : V ⟶ V'),
    map (T.tensorHom (a ⊗ₜ[k] b)) ≫ (tensorIso U' V').hom =
      (tensorIso U V).hom ≫ T'.tensorHom (map a ⊗ₜ[k] map b)
  map_assoc : ∀ U V W : C,
    map (T.assoc U V W).hom ≫ (tensorIso U (T.tensorObj V W)).hom ≫
        T'.tensorHom (𝟙 _ ⊗ₜ[k] (tensorIso V W).hom) =
      (tensorIso (T.tensorObj U V) W).hom ≫ T'.tensorHom ((tensorIso U V).hom ⊗ₜ[k] 𝟙 _) ≫
        (T'.assoc _ _ _).hom
  map_comm : ∀ U V : C,
    map (T.comm U V).hom ≫ (tensorIso V U).hom = (tensorIso U V).hom ≫ (T'.comm _ _).hom
  unitIso : obj T.unit.obj ≅ T'.unit.obj
  unitIso_mem : unitIso.hom ∈ cycles 0 _ _
  map_leftUnitor : ∀ U : C,
    map (T.unit.leftUnitor U).hom =
      (tensorIso _ U).hom ≫ T'.tensorHom (unitIso.hom ⊗ₜ[k] 𝟙 _) ≫ (T'.unit.leftUnitor _).hom

end CategoryTheory
