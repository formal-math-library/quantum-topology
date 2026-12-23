import Canon.Algebra.Category.LieAlgCat.Basic
import Canon.AlgebraicTopology.FactorizationHomology.DiskAlgebra
import Canon.Topology.ConfigurationSpace.Basic
import Mathlib.Algebra.Lie.Ideal
import Mathlib.Algebra.Lie.Prod
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.Topology.Compactification.OnePoint.Basic

open CategoryTheory Limits MonoidalCategory Opposite Topology unitInterval
open scoped OnePoint

noncomputable section

universe v u w

/-- The pointwise bracket on `ι → L`, the product of copies of `L`.
See more: Ayala–Francis, A factorization homology primer, §5.3, unnumbered (p. 33).
Catalogue: qt-con-cotensoring-of-lie-algebras-over-spaces. -/
instance Pi.instLieRing {ι L : Type*} [LieRing L] : LieRing (ι → L) where
  toAddCommGroup := inferInstance
  bracket f g i := ⁅f i, g i⁆
  add_lie _ _ _ := funext fun _ ↦ add_lie _ _ _
  lie_add _ _ _ := funext fun _ ↦ lie_add _ _ _
  lie_self _ := funext fun _ ↦ lie_self _
  leibniz_lie _ _ _ := funext fun _ ↦ leibniz_lie _ _ _

/-- The product `ι → L` of copies of a Lie algebra `L` is a Lie algebra.
See more: Ayala–Francis, A factorization homology primer, §5.3, unnumbered (p. 33).
Catalogue: qt-con-cotensoring-of-lie-algebras-over-spaces. -/
instance Pi.instLieAlgebra {R ι L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] :
    LieAlgebra R (ι → L) where
  toModule := inferInstance
  lie_smul _ _ _ := funext fun _ ↦ lie_smul _ _ _

/-- `Sing(M⁺)`, the singular simplicial set of the one-point compactification. -/
local notation "Sing⁺" M => TopCat.toSSet.obj (TopCat.of (OnePoint M))

namespace LieAlgebra

variable (k : Type u) [CommRing k] (L : Type v) [LieRing L] [LieAlgebra k L]
include L

/-- The cotensor `g^X = lim(X → * ↦ {g})`, presented by the cosimplicial Lie algebra
`[p] ↦ Map(X_p, g)` of cochains `C^p(X; g)`, with the coface and codegeneracy maps induced by `X`.
See more: Ayala–Francis, A factorization homology primer, §5.3, unnumbered (p. 33).
Catalogue: qt-con-cotensoring-of-lie-algebras-over-spaces. -/
def cotensor (X : SSet.{w}) : CosimplicialObject (LieAlgCat.{max w v} k) where
  obj p := LieAlgCat.of k (X.obj (op p) → L)
  map θ := LieAlgCat.ofHom
    { toFun := fun f ↦ f ∘ X.map θ.op
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := rfl }
  map_id _ := LieAlgCat.hom_ext <| LieHom.ext fun f ↦ funext fun s ↦
    congrArg f (X.map_id_apply _ s)
  map_comp θ θ' := LieAlgCat.hom_ext <| LieHom.ext fun f ↦ funext fun s ↦
    congrArg f (X.map_comp_apply θ'.op θ.op s)

/-- The cotensor as a functor `X ↦ g^X` from `SSet^op`, with `cotensor k L` as object map: a map
`φ : X → Y` of simplicial sets acts by precomposition `g^Y → g^X`, `f ↦ f ∘ φ_p`.
See more: Ayala–Francis, A factorization homology primer, §5.3, unnumbered (p. 33).
Catalogue: qt-con-cotensoring-of-lie-algebras-over-spaces. -/
def cotensorFunctor : SSet.{w}ᵒᵖ ⥤ CosimplicialObject (LieAlgCat.{max w v} k) where
  obj X := cotensor k L X.unop
  map φ :=
    { app := fun p ↦ LieAlgCat.ofHom
        { toFun := fun f ↦ f ∘ φ.unop.app (op p)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          map_lie' := rfl }
      naturality := fun _ _ θ ↦ LieAlgCat.hom_ext <| LieHom.ext fun f ↦ funext fun s ↦
        congrArg f (NatTrans.naturality_apply φ.unop θ.op s).symm }

/-- `Map_c(M, g) = fib(ev_∞ : g^{M⁺} → g)`: levelwise the cochains on `Sing(M⁺)` vanishing on the
constant simplex at `∞`, i.e. the compactly supported cochains `C^*_c(M; g)`.
See more: Ayala–Francis, A factorization homology primer, §5.3, unnumbered (p. 34).
See more: Ayala–Francis, Factorization homology of topological manifolds, §5.3, unnumbered (p. 35).
Catalogue: qt-def-compactly-supported-mapping-space-map-c-m-g. -/
def compactlySupportedMaps (M : Type) [TopologicalSpace M] :
    CosimplicialObject (LieAlgCat.{v} k) where
  obj p := LieAlgCat.of k ↥(LieHom.ker ({
      toLinearMap := LinearMap.proj ((TopCat.toSSetObjEquiv (TopCat.of (OnePoint M)) (op p)).symm
        (ContinuousMap.const _ ∞))
      map_lie' := rfl } : ((Sing⁺ M).obj (op p) → L) →ₗ⁅k⁆ L))
  map θ := LieAlgCat.ofHom
    { toFun := fun f ↦ ⟨f.1 ∘ (Sing⁺ M).map θ.op, LieHom.mem_ker.2 (LieHom.mem_ker.1 f.2)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := rfl }
  map_id _ := LieAlgCat.hom_ext <| LieHom.ext fun f ↦ Subtype.ext <| funext fun s ↦
    congrArg f.1 ((Sing⁺ M).map_id_apply _ s)
  map_comp θ θ' := LieAlgCat.hom_ext <| LieHom.ext fun f ↦ Subtype.ext <| funext fun s ↦
    congrArg f.1 ((Sing⁺ M).map_comp_apply θ'.op θ.op s)

end LieAlgebra

namespace LieAlgCat

variable (k : Type u) [CommRing k]

/-- The cotensoring bifunctor `(g, X) ↦ g^X`, `Alg_Lie(Mod_k) × Spaces^op → Alg_Lie(Mod_k)` in
curried form: `LieAlgebra.cotensorFunctor` in `X`, and postcomposition `f ↦ ψ ∘ f` for a Lie
algebra map `ψ : g → g'`.
See more: Ayala–Francis, A factorization homology primer, §5.3, unnumbered (p. 33).
Catalogue: qt-con-cotensoring-of-lie-algebras-over-spaces. -/
def cotensor : LieAlgCat.{v} k ⥤ SSet.{w}ᵒᵖ ⥤ CosimplicialObject (LieAlgCat.{max w v} k) where
  obj L := LieAlgebra.cotensorFunctor k L
  map ψ :=
    { app := fun X ↦
        { app := fun p ↦ ofHom
            { toFun := fun f ↦ ψ.hom ∘ f
              map_add' := fun _ _ ↦ funext fun _ ↦ map_add ψ.hom _ _
              map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul ψ.hom _ _
              map_lie' := funext fun _ ↦ LieHom.map_lie ψ.hom _ _ } } }

end LieAlgCat

open Classical in
/-- The collapse `Y⁺ → X⁺` of an open embedding `f : X ↪ Y`: `f(x) ↦ x`, all else to `∞`.
See more: Ayala–Francis, A factorization homology primer, §5.3, unnumbered (p. 34).
Catalogue: qt-def-the-disk-n-algebra-n-g. -/
def OnePoint.collapse {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} (hf : IsOpenEmbedding f) : C(OnePoint Y, OnePoint X) where
  toFun y := y.elim ∞ (Function.extend f (↑) fun _ ↦ ∞)
  continuous_toFun := by
    set E : Y → OnePoint X := Function.extend f (↑) fun _ ↦ ∞ with hEdef
    refine continuous_def.2 fun s hs ↦ ?_
    obtain ⟨hK, hU⟩ := OnePoint.isOpen_def.1 hs
    have hE (y : Y) : E y ∈ s ↔ y ∈ f '' ((↑) ⁻¹' s) ∨ (∞ ∈ s ∧ ¬∃ a, f a = y) := by
      by_cases hy : ∃ a, f a = y
      · obtain ⟨a, rfl⟩ := hy
        rw [hEdef, hf.injective.extend_apply, hf.injective.mem_set_image]
        simp only [Set.mem_preimage, exists_apply_eq_apply, not_true_eq_false, and_false,
          or_false]
      · rw [hEdef, Function.extend_apply' _ _ _ hy]
        exact ⟨fun h ↦ .inr ⟨h, hy⟩, fun h ↦ h.elim (fun ⟨a, _, ha⟩ ↦ (hy ⟨a, ha⟩).elim) And.left⟩
    by_cases h : (∞ : OnePoint X) ∈ s
    · have e : {y | E y ∈ s} = (f '' ((↑) ⁻¹' s)ᶜ)ᶜ := Set.ext fun y ↦ (hE y).trans <| by
        rw [Set.mem_compl_iff]
        constructor
        · rintro (⟨a, ha, rfl⟩ | ⟨-, hy⟩) ⟨b, hb, hab⟩
          exacts [hb (hf.injective hab ▸ ha), hy ⟨b, hab⟩]
        · intro hy
          by_cases hy' : ∃ a, f a = y
          · obtain ⟨a, rfl⟩ := hy'
            exact .inl ⟨a, not_not.1 fun ha ↦ hy ⟨a, ha, rfl⟩, rfl⟩
          · exact .inr ⟨h, hy'⟩
      have hc := (hK h).image hf.continuous
      exact OnePoint.isOpen_def.2 ⟨fun _ ↦ show IsCompact {y | E y ∈ s}ᶜ by
        rw [e, compl_compl]; exact hc, show IsOpen {y | E y ∈ s} from e ▸ hc.isClosed.isOpen_compl⟩
    · have e : {y | E y ∈ s} = f '' ((↑) ⁻¹' s) :=
        Set.ext fun y ↦ (hE y).trans (or_iff_left fun h' ↦ h h'.1)
      exact OnePoint.isOpen_def.2
        ⟨fun h' ↦ (h h').elim, show IsOpen {y | E y ∈ s} from e ▸ hf.isOpenMap _ hU⟩

/-- The inclusion `X⁺ → Y⁺` of a closed embedding `f : X → Y`, extended by `∞ ↦ ∞`; for the
summands of `U ⊔ V` it restricts cochains on `(U ⊔ V)⁺` to `U⁺` and `V⁺`.
See more: Ayala–Francis, A factorization homology primer, §5.3, unnumbered (p. 34).
Catalogue: qt-def-the-disk-n-algebra-n-g. -/
def OnePoint.mapOfIsClosedEmbedding {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsClosedEmbedding f) : C(OnePoint X, OnePoint Y) where
  toFun := OnePoint.map f
  continuous_toFun := OnePoint.continuous_map hf.continuous <|
    (Filter.hasBasis_coclosedCompact.tendsto_iff Filter.hasBasis_coclosedCompact).2
      fun s ⟨hs, hk⟩ ↦ ⟨f ⁻¹' s, ⟨hs.preimage hf.continuous, hf.isCompact_preimage hk⟩,
        fun _ hx ↦ hx⟩

namespace LieAlgebra

variable (k : Type u) [CommRing k] (L : Type v) [LieRing L] [LieAlgebra k L]
include L

/-- Restriction `Map_c(N, g) → Map_c(M, g)` along a closed embedding `f : M → N`: precomposition
with `Sing` of `M⁺ → N⁺`. For the summands of `U ⊔ V` these are the two components of the
comparison `Ωⁿg(U ⊔ V) → Ωⁿg(U) × Ωⁿg(V)`.
See more: Ayala–Francis, A factorization homology primer, §5.3, unnumbered (p. 34).
Catalogue: qt-def-the-disk-n-algebra-n-g. -/
def compactlySupportedMapsRestrict {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {f : M → N} (hf : IsClosedEmbedding f) :
    compactlySupportedMaps k L N ⟶ compactlySupportedMaps k L M where
  app p := LieAlgCat.ofHom
    { toFun := fun x ↦ ⟨x.1 ∘ (TopCat.toSSet.map (TopCat.ofHom
        (OnePoint.mapOfIsClosedEmbedding hf))).app (op p), LieHom.mem_ker.2 (LieHom.mem_ker.1 x.2)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := rfl }
  naturality _ _ θ := LieAlgCat.hom_ext <| LieHom.ext fun x ↦ Subtype.ext <| funext fun s ↦
    congrArg x.1 (NatTrans.naturality_apply (TopCat.toSSet.map (TopCat.ofHom
      (OnePoint.mapOfIsClosedEmbedding hf))) θ.op s).symm

end LieAlgebra
