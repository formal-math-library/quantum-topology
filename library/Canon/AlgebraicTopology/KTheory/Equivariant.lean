import Canon.AlgebraicTopology.Spectrum.EInfinityRing.RingSpace
import Canon.AlgebraicTopology.Spectrum.GammaSpace.KTheory
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RepresentationTheory.Submodule
import Mathlib.RepresentationTheory.Subrepresentation

open CategoryTheory MonoidalCategory Limits
open scoped TensorProduct

noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G]

namespace FDRep

/-- A finite-dimensional complex representation `V` of a topological group `G` is continuous: every
matrix coefficient `g ↦ φ(g · v)` (`v ∈ V`, `φ ∈ V^*`) is continuous on `G`.
See more: Gepner–Meier, On equivariant topological modular forms, p. 20, unnumbered (prose, recalled).
Catalogue: ht-con-equivariant-k-theory. -/
def IsContinuousComplex (V : FDRep ℂ G) : Prop :=
  ∀ (v : V) (φ : Module.Dual ℂ V), Continuous fun g : G => φ (V.ρ g v)

end FDRep

variable (G) in
/-- `Rep_G`: the category of finite-dimensional continuous complex representations of `G` and
`G`-linear maps, the full subcategory of `FDRep ℂ G` on the continuous representations.
See more: Gepner–Meier, On equivariant topological modular forms, p. 20, unnumbered (prose, recalled).
Catalogue: ht-con-equivariant-k-theory. -/
abbrev ContinuousFDRep := ObjectProperty.FullSubcategory (FDRep.IsContinuousComplex (G := G))

namespace ContinuousFDRep

/-- `⊗` on `Rep_G`: the trivial representation and tensor products of continuous representations
are continuous, so `Rep_G` is a monoidal (and symmetric monoidal, preadditive) full subcategory of
`FDRep ℂ G`.
See more: Gepner–Meier, On equivariant topological modular forms, p. 20, unnumbered (prose, recalled).
Catalogue: ht-con-equivariant-k-theory. -/
instance : ObjectProperty.IsMonoidal (C := FDRep ℂ G) FDRep.IsContinuousComplex where
  prop_unit v φ := (continuous_const : Continuous fun _ : G => φ v)
  prop_tensor V W hV hW := by
    have key : ∀ (x : TensorProduct ℂ V W) (φ : Module.Dual ℂ (TensorProduct ℂ V W)),
        Continuous fun g : G => φ (TensorProduct.map (V.ρ g) (W.ρ g) x) := by
      intro x φ
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero]; exact continuous_const
      | tmul v w =>
        let bV := Module.finBasis ℂ V
        let bW := Module.finBasis ℂ W
        have h : ∀ g : G, φ (TensorProduct.map (V.ρ g) (W.ρ g) (v ⊗ₜ w)) = ∑ j, ∑ i,
            bV.repr (V.ρ g v) i * bW.repr (W.ρ g w) j * φ (bV i ⊗ₜ bW j) := by
          intro g
          rw [TensorProduct.map_tmul]
          conv_lhs => rw [← bV.sum_repr (V.ρ g v), ← bW.sum_repr (W.ρ g w)]
          simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul,
            map_sum, map_smul, smul_eq_mul]
        simp only [h]
        exact continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ =>
          ((hV v (bV.coord i)).mul (hW w (bW.coord j))).mul continuous_const
      | add x y hx hy => simp only [map_add]; exact hx.add hy
    exact fun x φ => key x φ

/-- `⊕` on `Rep_G`: the biproduct in `FDRep ℂ G` of two continuous representations is continuous,
so `Rep_G` has binary biproducts, computed in `FDRep ℂ G`.
See more: Gepner–Meier, On equivariant topological modular forms, p. 20, unnumbered (prose, recalled).
Catalogue: ht-con-equivariant-k-theory. -/
instance : HasBinaryBiproducts (ContinuousFDRep G) where
  has_binary_biproduct X Y := by
    have : HasBinaryBiproducts (FDRep ℂ G) := .of_hasBinaryProducts
    have comm {V W : FDRep ℂ G} (f : V ⟶ W) (g : G) (v : V) :
        f.hom.hom.hom (V.ρ g v) = W.ρ g (f.hom.hom.hom v) :=
      congrArg (fun h => h.hom.hom v) (f.comm g)
    have hpt : (X.obj ⊞ Y.obj).IsContinuousComplex := by
      intro x φ
      have hx : x = (biprod.inl : X.obj ⟶ X.obj ⊞ Y.obj).hom.hom.hom
          ((biprod.fst : X.obj ⊞ Y.obj ⟶ X.obj).hom.hom.hom x) +
          (biprod.inr : Y.obj ⟶ X.obj ⊞ Y.obj).hom.hom.hom
          ((biprod.snd : X.obj ⊞ Y.obj ⟶ Y.obj).hom.hom.hom x) := by
        have := congrArg (fun h : X.obj ⊞ Y.obj ⟶ X.obj ⊞ Y.obj => h.hom.hom.hom x)
          (biprod.total (X := X.obj) (Y := Y.obj))
        exact this.symm
      have h : ∀ g : G, φ ((X.obj ⊞ Y.obj).ρ g x) =
          (φ ∘ₗ (biprod.inl : X.obj ⟶ X.obj ⊞ Y.obj).hom.hom.hom)
            (X.obj.ρ g ((biprod.fst : X.obj ⊞ Y.obj ⟶ X.obj).hom.hom.hom x)) +
          (φ ∘ₗ (biprod.inr : Y.obj ⟶ X.obj ⊞ Y.obj).hom.hom.hom)
            (Y.obj.ρ g ((biprod.snd : X.obj ⊞ Y.obj ⟶ Y.obj).hom.hom.hom x)) := by
        intro g
        rw [LinearMap.comp_apply, LinearMap.comp_apply, comm, comm, ← map_add, ← map_add, ← hx]
      simp only [h]
      exact (X.property _ _).add (Y.property _ _)
    exact HasBinaryBiproduct.mk
      { bicone :=
          { pt := ⟨X.obj ⊞ Y.obj, hpt⟩
            fst := ObjectProperty.homMk biprod.fst
            snd := ObjectProperty.homMk biprod.snd
            inl := ObjectProperty.homMk biprod.inl
            inr := ObjectProperty.homMk biprod.inr
            inl_fst := ObjectProperty.hom_ext _ biprod.inl_fst
            inl_snd := ObjectProperty.hom_ext _ biprod.inl_snd
            inr_fst := ObjectProperty.hom_ext _ biprod.inr_fst
            inr_snd := ObjectProperty.hom_ext _ biprod.inr_snd }
        isBilimit := isBinaryBilimitOfTotal _ (ObjectProperty.hom_ext _ biprod.total) }

end ContinuousFDRep

variable (G) in
/-- A unitary representation of `G`: a complex inner product space `U` (not necessarily complete)
with an action of `G` by linear isometric equivalences, strongly continuous (`g ↦ g · u` is
continuous for each `u`).
See more: Gepner–Meier, On equivariant topological modular forms, p. 20, unnumbered (prose, recalled).
Catalogue: ht-con-equivariant-k-theory. -/
structure UnitaryRepresentation where
  /-- The underlying space `U`. -/
  carrier : Type
  /-- The norm of `U`. -/
  [normedAddCommGroup : NormedAddCommGroup carrier]
  /-- The complex inner product of `U`. -/
  [innerProductSpace : InnerProductSpace ℂ carrier]
  /-- The action `g ↦ (u ↦ g · u)` by linear isometric equivalences. -/
  act : G →* (carrier ≃ₗᵢ[ℂ] carrier)
  /-- The action is strongly continuous. -/
  continuous_act : ∀ u : carrier, Continuous fun g : G => act g u

attribute [instance] UnitaryRepresentation.normedAddCommGroup
  UnitaryRepresentation.innerProductSpace

namespace UnitaryRepresentation

variable (𝒰 : UnitaryRepresentation G)

/-- The representation of `G` on `U` underlying `𝒰`: `g ↦ (u ↦ g · u)` as a linear map.
See more: Gepner–Meier, On equivariant topological modular forms, p. 20, unnumbered (prose, recalled).
Catalogue: ht-con-equivariant-k-theory. -/
def toRepresentation : Representation ℂ G 𝒰.carrier where
  toFun g := (𝒰.act g).toLinearEquiv.toLinearMap
  map_one' := LinearMap.ext fun _ => by
    simp only [map_one, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearIsometryEquiv.coe_one, id_eq, Module.End.one_apply]
  map_mul' _ _ := LinearMap.ext fun _ => by
    simp only [map_mul, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearIsometryEquiv.coe_mul, Function.comp_apply, Module.End.mul_apply]

/-- A subspace `W ⊆ U` is `G`-invariant: `g · W ⊆ W` for every `g ∈ G`, i.e. `W` belongs to
Mathlib's lattice `Representation.invtSubmodule` of invariant submodules of `𝒰.toRepresentation`.
See more: Gepner–Meier, On equivariant topological modular forms, p. 20, unnumbered (prose, recalled).
Catalogue: ht-con-equivariant-k-theory. -/
abbrev IsInvariant (W : Submodule ℂ 𝒰.carrier) : Prop :=
  W ∈ 𝒰.toRepresentation.invtSubmodule

/-- `U` is a complete complex `G`-universe: every finite-dimensional unitary representation `V` of
`G` has a `G`-equivariant linear isometric embedding `V → U` (so every irreducible occurs in `U`
with infinite multiplicity).
See more: Gepner–Meier, On equivariant topological modular forms, p. 20, unnumbered (prose, recalled).
Catalogue: ht-con-equivariant-k-theory. -/
def IsCompleteUniverse : Prop :=
  ∀ V : UnitaryRepresentation G, FiniteDimensional ℂ V.carrier →
    ∃ f : V.carrier →ₗᵢ[ℂ] 𝒰.carrier, ∀ (g : G) (v : V.carrier), f (V.act g v) = 𝒰.act g (f v)

/-- The representation of `G` on a `G`-invariant subspace `W ⊆ U`, by restricting the action:
Mathlib's `Subrepresentation.toRepresentation` of the subrepresentation `W` of
`𝒰.toRepresentation`.
See more: Gepner–Meier, On equivariant topological modular forms, p. 20, unnumbered (prose, recalled).
Catalogue: ht-con-equivariant-k-theory. -/
abbrev restrict {W : Submodule ℂ 𝒰.carrier} (hW : 𝒰.IsInvariant W) : Representation ℂ G W :=
  Subrepresentation.toRepresentation (ρ := 𝒰.toRepresentation)
    ⟨W, fun g _ hx => (𝒰.toRepresentation.mem_invtSubmodule.1 hW g) hx⟩

end UnitaryRepresentation

namespace GammaSpace

open FinBasedSet

/-- The Γ-space `F_G` of `G`-invariant orthogonal subspace tuples of a unitary representation `U`:
`F_G(A) ⊆ F_U(A)` the `A`-tuples `(V_a)` of pairwise orthogonal finite-dimensional subspaces of `U`
with every `V_a` `G`-invariant (subspace topology), `F_G(α)(V)_b = ⊕_{α(a) = b} V_a`.
See more: Gepner–Meier, On equivariant topological modular forms, p. 20, unnumbered (prose, recalled).
Catalogue: ht-con-equivariant-k-theory. -/
def invariantSubspaces (𝒰 : UnitaryRepresentation G) : GammaSpace.{0} :=
  ⟨{ obj A := TopCat.of {E : SubspaceTuple 𝒰.carrier A // ∀ a, 𝒰.IsInvariant (E.space a)}
     map {A B} α := TopCat.ofHom
      { toFun E := ⟨E.1.map α.hom.toFun, fun b =>
          (Representation.mem_invtSubmodule _).2 fun g => by
            rw [Module.End.mem_invtSubmodule]
            dsimp only [OrthogonalConfiguration.map]
            split_ifs
            · exact bot_le
            · exact iSup_le fun a => (𝒰.toRepresentation.mem_invtSubmodule.1 (E.2 a.1) g).trans
                (Submodule.comap_mono
                  (le_iSup (fun a : {a // α.hom.toFun a = b} => E.1.space a.1) a))⟩
        continuous_toFun := (((orthogonalSubspaces 𝒰.carrier).obj.map α).hom.continuous.comp
          continuous_subtype_val).subtype_mk _ }
     map_id A := ConcreteCategory.hom_ext _ _ fun E => Subtype.ext
      (ConcreteCategory.congr_hom ((orthogonalSubspaces 𝒰.carrier).obj.map_id A) E.1)
     map_comp α β := ConcreteCategory.hom_ext _ _ fun E => Subtype.ext
      (ConcreteCategory.congr_hom ((orthogonalSubspaces 𝒰.carrier).obj.map_comp α β) E.1) },
    ⟨⟨⟨⟨OrthogonalConfiguration.empty, fun _ =>
      (Representation.mem_invtSubmodule _).2 fun _ => (Module.End.mem_invtSubmodule _).2 bot_le⟩⟩,
      fun E => Subtype.ext (OrthogonalConfiguration.ext (funext fun a => by
        cases a with
        | none => exact E.1.space_basepoint
        | some i => exact i.elim0))⟩⟩⟩

/-- The object of `Rep_G` at a point `E` of `F_G(1₊)`: the representation of `G` on the invariant
subspace `E_1 ⊆ U`, continuous because the action on `U` is strongly continuous.
See more: Gepner–Meier, On equivariant topological modular forms, p. 20, unnumbered (prose, recalled).
Catalogue: ht-con-equivariant-k-theory. -/
def invariantSubspaces.toContinuousFDRep {𝒰 : UnitaryRepresentation G}
    (E : (invariantSubspaces 𝒰).obj.obj (plus 1)) : ContinuousFDRep G :=
  haveI := E.1.finiteDimensional_iSup
  haveI : FiniteDimensional ℂ (E.1.space (some 0)) :=
    Submodule.finiteDimensional_of_le (le_iSup E.1.space _)
  ⟨FDRep.of (𝒰.restrict (E.2 (some 0))), fun v φ =>
    (LinearMap.continuous_of_finiteDimensional φ).comp ((𝒰.continuous_act v.1).subtype_mk _)⟩

/-- `ku^{BG}`, the connective K-theory of `Rep_G` for a compact topological group `G`, by its Segal
Γ-space: the Γ-space of `G`-invariant orthogonal subspace tuples of a complete complex `G`-universe.
Compactness makes every object of `Rep_G` unitarisable, hence a subspace of the universe. For `G`
trivial it is the Γ-space `kTheory` of `ku` (with `U = ℂ^∞`).
See more: Gepner–Meier, On equivariant topological modular forms, p. 20, unnumbered (prose, recalled).
Catalogue: ht-con-equivariant-k-theory. -/
abbrev equivariantKTheory [IsTopologicalGroup G] [CompactSpace G]
    (𝒰 : {𝒰 : UnitaryRepresentation G // 𝒰.IsCompleteUniverse}) : GammaSpace.{0} :=
  invariantSubspaces 𝒰.1

end GammaSpace
