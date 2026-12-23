import Canon.AlgebraicTopology.Spectrum.Orthogonal.Basic
import Canon.AlgebraicTopology.Spectrum.Symmetric.Basic
import Canon.CategoryTheory.FintypeCat.Bimonoidal
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.CompactOpen

open CategoryTheory MonoidalCategory OnePoint Topology
open scoped Matrix

universe u

noncomputable section

namespace ShiftSwap

/-- The sphere `Sⁿ` for an integer `n`: `OnePoint ℝⁿ` based at `∞` for `n ≥ 0` (`S⁰` has two
points), and the point `{∞}` for `n < 0`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §4, p. 11, prose.
Catalogue: ht-def-category-i-of-finite-dimensional-real-inner-product-spaces-a. -/
abbrev OnePoint.intSphere (n : ℤ) : Type := {p : OnePoint (Fin n.toNat → ℝ) // 0 ≤ n ∨ p = ∞}

/-- The category `I`: finite-dimensional real inner product spaces; morphisms below are the
linear isometric isomorphisms (so `I(V, W) = ∅` unless `dim V = dim W`). The unit is `{0}`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.4.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §3, unnumbered (p. 8).
Catalogue: ht-def-category-i-of-finite-dimensional-real-inner-product-spaces-a. -/
structure LinearIsometryEquivCat : Type (u + 1) where
  /-- The underlying type of the inner product space. -/
  carrier : Type u
  [normedAddCommGroup : NormedAddCommGroup carrier]
  [innerProductSpace : InnerProductSpace ℝ carrier]
  [finiteDimensional : FiniteDimensional ℝ carrier]

attribute [instance] LinearIsometryEquivCat.normedAddCommGroup
  LinearIsometryEquivCat.innerProductSpace LinearIsometryEquivCat.finiteDimensional

namespace LinearIsometryEquivCat

/-- Morphisms of `I` are linear isometric isomorphisms, composed as maps (`f ≫ g = g ∘ f`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.4.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §3, unnumbered (p. 8).
Catalogue: ht-def-category-i-of-finite-dimensional-real-inner-product-spaces-a. -/
instance : Category LinearIsometryEquivCat.{u} where
  Hom V W := V.carrier ≃ₗᵢ[ℝ] W.carrier
  id V := LinearIsometryEquiv.refl ℝ V.carrier
  comp f g := f.trans g
  id_comp _ := LinearIsometryEquiv.ext fun _ => rfl
  comp_id _ := LinearIsometryEquiv.ext fun _ => rfl
  assoc _ _ _ := LinearIsometryEquiv.ext fun _ => rfl

/-- The direct sum `V ⊕ W = WithLp 2 (V × W)`, unit `{0} = PUnit`, with the `L²` reassociation
and unit isometries.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.4.
Catalogue: ht-def-category-i-of-finite-dimensional-real-inner-product-spaces-a. -/
instance : MonoidalCategoryStruct LinearIsometryEquivCat.{u} where
  tensorObj V W := ⟨WithLp 2 (V.carrier × W.carrier)⟩
  whiskerLeft _ _ _ f := LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ _) f
  whiskerRight f _ := LinearIsometryEquiv.withLpProdCongr 2 f (LinearIsometryEquiv.refl ℝ _)
  tensorHom f g := LinearIsometryEquiv.withLpProdCongr 2 f g
  tensorUnit := ⟨PUnit.{u + 1}⟩
  associator U V W := ⟨LinearIsometryEquiv.withLpProdAssoc 2 ℝ U.carrier V.carrier W.carrier,
    (LinearIsometryEquiv.withLpProdAssoc 2 ℝ _ _ _).symm, LinearIsometryEquiv.self_trans_symm _,
    LinearIsometryEquiv.symm_trans_self _⟩
  leftUnitor V := ⟨LinearIsometryEquiv.withLpUniqueProd 2 ℝ PUnit V.carrier,
    (LinearIsometryEquiv.withLpUniqueProd 2 ℝ _ _).symm, LinearIsometryEquiv.self_trans_symm _,
    LinearIsometryEquiv.symm_trans_self _⟩
  rightUnitor V := ⟨LinearIsometryEquiv.withLpProdUnique 2 ℝ V.carrier PUnit,
    (LinearIsometryEquiv.withLpProdUnique 2 ℝ _ _).symm, LinearIsometryEquiv.self_trans_symm _,
    LinearIsometryEquiv.symm_trans_self _⟩

/-- The underlying-set functor `I ⥤ Type`; it is faithful and carries `⊕` to `×`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.4.
Catalogue: ht-def-category-i-of-finite-dimensional-real-inner-product-spaces-a. -/
def forget : LinearIsometryEquivCat.{u} ⥤ Type u where
  obj V := V.carrier
  map {V W} f := TypeCat.ofHom (DFunLike.coe (F := V.carrier ≃ₗᵢ[ℝ] W.carrier) f)

/-- Linear isometric isomorphisms are determined by their values.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.4.
Catalogue: ht-def-category-i-of-finite-dimensional-real-inner-product-spaces-a. -/
instance : forget.{u}.Faithful where
  map_injective h := LinearIsometryEquiv.ext (types_congr_hom h)

/-- The topology of `I(V, W)`: induced from the operator-norm topology of `V →L[ℝ] W` along
`e ↦ e`, so that `I(ℝⁿ, ℝⁿ)` is the space `O(n)`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.4.
Catalogue: ht-def-category-i-of-finite-dimensional-real-inner-product-spaces-a. -/
instance (V W : LinearIsometryEquivCat.{u}) : TopologicalSpace (V ⟶ W) :=
  TopologicalSpace.induced
    (fun e : V.carrier ≃ₗᵢ[ℝ] W.carrier => (e.toContinuousLinearEquiv : V.carrier →L[ℝ] W.carrier))
    inferInstance

/-- `forget` carries `⊕` to `×` (`WithLp.equiv`) and `{0}` to the point.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.4.
Catalogue: ht-def-category-i-of-finite-dimensional-real-inner-product-spaces-a. -/
def inducingFunctorData : Monoidal.InducingFunctorData forget.{u} where
  μIso V W := (WithLp.equiv 2 (V.carrier × W.carrier)).symm.toIso
  whiskerLeft_eq _ _ _ _ := rfl
  whiskerRight_eq _ _ := rfl
  tensorHom_eq _ _ := rfl
  εIso := Iso.refl _
  associator_eq _ _ _ := rfl
  leftUnitor_eq _ := rfl
  rightUnitor_eq _ := by ext; rfl

/-- `I` is monoidal under `⊕`, induced along `forget`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.4.
Catalogue: ht-def-category-i-of-finite-dimensional-real-inner-product-spaces-a. -/
instance : MonoidalCategory LinearIsometryEquivCat.{u} := Monoidal.induced _ inducingFunctorData

/-- `forget` is monoidal.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.4.
Catalogue: ht-def-category-i-of-finite-dimensional-real-inner-product-spaces-a. -/
instance : forget.{u}.Monoidal := Monoidal.fromInducedMonoidal _ inducingFunctorData

/-- The braiding `V ⊕ W ≅ W ⊕ V`, `(v, w) ↦ (w, v)`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.4.
Catalogue: ht-def-category-i-of-finite-dimensional-real-inner-product-spaces-a. -/
instance : BraidedCategory LinearIsometryEquivCat.{u} :=
  .ofFaithful forget
    (fun V W => ⟨LinearIsometryEquiv.withLpProdComm 2 ℝ V.carrier W.carrier,
      (LinearIsometryEquiv.withLpProdComm 2 ℝ _ _).symm, LinearIsometryEquiv.self_trans_symm _,
      LinearIsometryEquiv.symm_trans_self _⟩)
    fun _ _ => ConcreteCategory.hom_ext _ _ fun ⟨_, _⟩ => rfl

/-- `forget` is braided: it carries the braiding of `I` to the symmetry of `×`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.4.
Catalogue: ht-def-category-i-of-finite-dimensional-real-inner-product-spaces-a. -/
instance : forget.{u}.Braided where
  braided _ _ := ConcreteCategory.hom_ext _ _ fun ⟨_, _⟩ => rfl

/-- `I` is symmetric monoidal (`forget` is braided).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.4.
Catalogue: ht-def-category-i-of-finite-dimensional-real-inner-product-spaces-a. -/
instance : SymmetricCategory LinearIsometryEquivCat.{u} :=
  .ofFaithful forget

/-- The sphere functor `S_I : I → T`, `V ↦ S^V = OnePoint V`, an isometry `e` acting by its
one-point extension (which fixes `∞`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §4, p. 11, prose.
Catalogue: ht-def-category-i-of-finite-dimensional-real-inner-product-spaces-a. -/
def sphereFunctor : LinearIsometryEquivCat.{u} ⥤ TopCat.{u} where
  obj V := TopCat.of (OnePoint V.carrier)
  map e := TopCat.ofHom ((LinearIsometryEquiv.toHomeomorph e).onePointCongr : C(_, _))
  map_id _ := ConcreteCategory.hom_ext _ _ fun p => by cases p <;> rfl
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun p => by cases p <;> rfl

end LinearIsometryEquivCat

namespace CategoryTheory.PermutationCategory

/-- The sphere functor `S_Σ : Σ → T`, `n ↦ Sⁿ`; a bijection `e` moves coordinate `i` to place
`e i` (`v ↦ v ∘ e⁻¹`), fixing `∞`. `S_N` is `ofDiscreteNat ⋙ sphereFunctor`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §4, p. 11, prose.
Catalogue: ht-def-category-i-of-finite-dimensional-real-inner-product-spaces-a. -/
def sphereFunctor : PermutationCategory ⥤ TopCat.{0} where
  obj n := TopCat.of (sphere n.len)
  map e := TopCat.ofHom
    ((Homeomorph.piCongrLeft (Y := fun _ => ℝ) e.symm).symm.onePointCongr : C(_, _))
  map_id _ := ConcreteCategory.hom_ext _ _ fun p => by cases p <;> rfl
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun p => by cases p <;> rfl

/-- The faithful functor `ι : Σ → I`, `n ↦ ℝⁿ = EuclideanSpace ℝ (Fin n)`, a bijection acting by
the permutation isometry `v ↦ v ∘ e⁻¹` (`Σₙ ⊆ O(n)`); `S_Σ = S_I ∘ ι`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.4.
Catalogue: ht-def-category-i-of-finite-dimensional-real-inner-product-spaces-a. -/
def toLinearIsometryEquivCat : PermutationCategory ⥤ LinearIsometryEquivCat.{0} where
  obj n := ⟨EuclideanSpace ℝ (Fin n.len)⟩
  map e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  map_id _ := LinearIsometryEquiv.ext fun _ => rfl
  map_comp _ _ := LinearIsometryEquiv.ext fun _ => rfl

/-- `ι` is faithful: a bijection is recovered from where its isometry sends the basis vectors.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.4.
Catalogue: ht-def-category-i-of-finite-dimensional-real-inner-product-spaces-a. -/
instance : toLinearIsometryEquivCat.Faithful where
  map_injective {m n} {e e' : Fin m.len ≃ Fin n.len} h := Equiv.ext fun i => by
    have h1 : LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e (EuclideanSpace.single i (1 : ℝ)) (e i) =
        LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e' (EuclideanSpace.single i 1) (e i) :=
      congrArg (fun f : EuclideanSpace ℝ (Fin m.len) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n.len) =>
        f (EuclideanSpace.single i 1) (e i)) h
    rw [LinearIsometryEquiv.piLpCongrLeft_single, LinearIsometryEquiv.piLpCongrLeft_single,
      PiLp.single_apply, PiLp.single_apply, if_pos rfl] at h1
    exact of_not_not fun hne => one_ne_zero (h1.trans (if_neg hne))

/-- The isometry `ℝᵐ ⊕ ℝⁿ ≅ ℝ^{m+n}`, `(v, w) ↦ v ++ w`, through `finSumFinEquiv`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.4.
Catalogue: ht-def-category-i-of-finite-dimensional-real-inner-product-spaces-a. -/
def finAddIsometry (m n : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (m + n)) :=
  (PiLp.sumPiLpEquivProdLpPiLp 2 fun _ => ℝ).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv)

/-- Evaluates `finAddIsometry`, the `L²` structure isometries and the structure bijections of `Σ`
on the coordinates `Fin.castAdd _ i`, `Fin.natAdd _ j`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.4.
Catalogue: ht-def-category-i-of-finite-dimensional-real-inner-product-spaces-a. -/
local macro "iota_simp" : tactic => `(tactic| simp only [finAddIsometry,
  LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.piLpCongrLeft_apply,
  Equiv.piCongrLeft'_apply,
  PiLp.sumPiLpEquivProdLpPiLp_symm_apply_ofLp, Equiv.symm_trans_apply, Equiv.sumCongr_symm,
  Equiv.sumCongr_apply, Equiv.symm_symm, Equiv.refl_symm, Equiv.coe_refl, id_eq,
  finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Sum.map_inl, Sum.map_inr,
  finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Sum.elim_inl, Sum.elim_inr,
  LinearIsometryEquiv.withLpProdCongr_apply, LinearIsometryEquiv.coe_refl, WithLp.toLp_fst,
  WithLp.toLp_snd,
  Equiv.sumAssoc_apply_inl_inl, Equiv.sumAssoc_apply_inl_inr, Equiv.sumAssoc_apply_inr,
  Equiv.sumAssoc_symm_apply_inl, Equiv.sumAssoc_symm_apply_inr_inl,
  Equiv.sumAssoc_symm_apply_inr_inr, Equiv.sumEmpty_apply_inl, Equiv.emptySum_apply_inr,
  Equiv.sumEmpty_symm_apply, Equiv.emptySum_symm_apply, WithLp.ofLp_toLp,
  LinearIsometryEquiv.withLpProdAssoc_apply, LinearIsometryEquiv.withLpUniqueProd_apply,
  LinearIsometryEquiv.withLpProdUnique_apply, Equiv.symm_apply_apply])

/-- The isometry `{0} ≅ ℝ⁰` (both spaces are the zero space).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.4.
Catalogue: ht-def-category-i-of-finite-dimensional-real-inner-product-spaces-a. -/
def zeroIsometry : PUnit.{1} ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 0) :=
  { LinearEquiv.ofSubsingleton _ _ with
    norm_map' := fun x => (congrArg norm (Subsingleton.elim _ 0)).trans
      (norm_zero.trans (congrArg norm (Subsingleton.elim x 0)).symm) }

/-- `ι` is strong monoidal: `μ = finAddIsometry : ℝᵐ ⊕ ℝⁿ ≅ ℝ^{m+n}` (from `finSumFinEquiv`) and
`ε = zeroIsometry : {0} ≅ ℝ⁰`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.4.
Catalogue: ht-def-category-i-of-finite-dimensional-real-inner-product-spaces-a. -/
def toLinearIsometryEquivCatCoreMonoidal : toLinearIsometryEquivCat.CoreMonoidal where
  εIso := ⟨zeroIsometry, zeroIsometry.symm, LinearIsometryEquiv.self_trans_symm _,
    LinearIsometryEquiv.symm_trans_self _⟩
  μIso m n := ⟨finAddIsometry m.len n.len, (finAddIsometry m.len n.len).symm,
    LinearIsometryEquiv.self_trans_symm _, LinearIsometryEquiv.symm_trans_self _⟩
  μIso_hom_natural_left {X Y} f Z := by
    change (LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ f)
      (LinearIsometryEquiv.refl ℝ _)).trans (finAddIsometry Y.len Z.len) =
      (finAddIsometry X.len Z.len).trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (finSumFinEquiv.symm.trans ((Equiv.sumCongr f (Equiv.refl _)).trans finSumFinEquiv)))
    refine LinearIsometryEquiv.ext fun v => PiLp.ext fun k => ?_
    induction k using Fin.addCases <;> iota_simp
  μIso_hom_natural_right {X Y} Z f := by
    change (LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ _)
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ f)).trans (finAddIsometry Z.len Y.len) =
      (finAddIsometry Z.len X.len).trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl _) f).trans finSumFinEquiv)))
    refine LinearIsometryEquiv.ext fun v => PiLp.ext fun k => ?_
    induction k using Fin.addCases <;> iota_simp
  associativity X Y Z := by
    change (LinearIsometryEquiv.withLpProdCongr 2 (finAddIsometry X.len Y.len)
      (LinearIsometryEquiv.refl ℝ _)).trans ((finAddIsometry (X.len + Y.len) Z.len).trans
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSumFinEquiv.symm.trans
          ((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl (Fin Z.len))).trans
            ((Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl (Fin X.len))
              finSumFinEquiv).trans finSumFinEquiv)))))) =
      (LinearIsometryEquiv.withLpProdAssoc 2 ℝ _ _ _).trans
        ((LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ _)
          (finAddIsometry Y.len Z.len)).trans (finAddIsometry X.len (Y.len + Z.len)))
    refine LinearIsometryEquiv.ext fun v => PiLp.ext fun k => ?_
    induction k using Fin.addCases with
    | left i => iota_simp
    | right i => induction i using Fin.addCases <;> iota_simp
  left_unitality X := by
    change LinearIsometryEquiv.withLpUniqueProd 2 ℝ PUnit _ =
      (LinearIsometryEquiv.withLpProdCongr 2 zeroIsometry (LinearIsometryEquiv.refl ℝ _)).trans
        ((finAddIsometry 0 X.len).trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (λ_ X).hom))
    refine LinearIsometryEquiv.ext fun v => PiLp.ext fun k => ?_
    dsimp only [MonoidalCategoryStruct.leftUnitor]
    iota_simp
  right_unitality X := by
    change LinearIsometryEquiv.withLpProdUnique 2 ℝ _ PUnit =
      (LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ _) zeroIsometry).trans
        ((finAddIsometry X.len 0).trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (ρ_ X).hom))
    refine LinearIsometryEquiv.ext fun v => PiLp.ext fun k => ?_
    dsimp only [MonoidalCategoryStruct.rightUnitor]
    iota_simp

/-- `ι : Σ → I` is strong monoidal.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.4.
Catalogue: ht-def-category-i-of-finite-dimensional-real-inner-product-spaces-a. -/
instance : toLinearIsometryEquivCat.Monoidal :=
  toLinearIsometryEquivCatCoreMonoidal.toMonoidal

/-- `ι : Σ → I` is braided, hence strong symmetric monoidal: it carries the shuffle `finAddFlip`
to the swap `ℝᵐ ⊕ ℝⁿ ≅ ℝⁿ ⊕ ℝᵐ`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.4.
Catalogue: ht-def-category-i-of-finite-dimensional-real-inner-product-spaces-a. -/
instance : toLinearIsometryEquivCat.Braided where
  braided X Y := by
    change (finAddIsometry X.len Y.len).trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finAddFlip) =
      (LinearIsometryEquiv.withLpProdComm 2 ℝ _ _).trans (finAddIsometry Y.len X.len)
    refine LinearIsometryEquiv.ext fun v => PiLp.ext fun k => ?_
    induction k using Fin.addCases with
    | left j =>
      have h : finAddFlip.symm (Fin.castAdd X.len j) = Fin.natAdd X.len j :=
        finAddFlip.symm_apply_eq.2 (finAddFlip_apply_natAdd j X.len).symm
      iota_simp
      rw [h]
      iota_simp
      rfl
    | right j =>
      have h : finAddFlip.symm (Fin.natAdd Y.len j) = Fin.castAdd Y.len j :=
        finAddFlip.symm_apply_eq.2 (finAddFlip_apply_castAdd j Y.len).symm
      iota_simp
      rw [h]
      iota_simp
      rfl

/-- The smash power `A^{∧n}`: `(Aⁿ)₊` with the fat wedge (some coordinate at `a₀`) and the added
point collapsed to the basepoint; `A^{∧0} = S⁰` (two points), the unit of `∧`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.3.
Catalogue: ht-con-the-functors-s-a-t-and-s-a-modules. -/
def smashPow {A : Type u} (a₀ : A) (n : ℕ) : Type u :=
  Quot fun x y : (Fin n → A) ⊕ PUnit.{u + 1} =>
    Sum.elim (fun v => ∃ i, v i = a₀) (fun _ => True) x ∧
      Sum.elim (fun v => ∃ i, v i = a₀) (fun _ => True) y

/-- The quotient topology on `A^{∧n}`. The tuples `Fin n → A` carry the plain product topology,
not the compactly generated product of `T`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.3.
Catalogue: ht-con-the-functors-s-a-t-and-s-a-modules. -/
instance {A : Type u} [TopologicalSpace A] (a₀ : A) (n : ℕ) : TopologicalSpace (smashPow a₀ n) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The functor `S_A : Σ → T`, `n ↦ A^{∧n}`, a bijection `e` permuting the smash factors
(`v ↦ v ∘ e⁻¹`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.3.
Catalogue: ht-con-the-functors-s-a-t-and-s-a-modules. -/
def smashPowFunctor {A : Type u} [TopologicalSpace A] (a₀ : A) : PermutationCategory ⥤ TopCat.{u}
    where
  obj n := TopCat.of (smashPow a₀ n.len)
  map {m n} (e : Fin m.len ≃ Fin n.len) := TopCat.ofHom ⟨Quot.map (Sum.map (fun v => v ∘ e.symm) id)
    fun x y h => by
      obtain ⟨hx, hy⟩ := h
      refine ⟨?_, ?_⟩ <;> [cases x; cases y] <;>
        first | trivial |
          (obtain ⟨i, hi⟩ := ‹∃ i, _›; exact ⟨e i, (congrArg _ (e.symm_apply_apply i)).trans hi⟩),
    continuous_quot_lift _ (continuous_quot_mk.comp
      ((continuous_pi fun _ => continuous_apply _).sumMap continuous_id))⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun q => by
    induction q using Quot.ind with | mk x => cases x <;> rfl
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun q => by
    induction q using Quot.ind with | mk x => cases x <;> rfl

/-- The concatenation `A^{∧m} ∧ A^{∧n} → A^{∧(m+n)}`, `(a₁ ∧ ⋯ ∧ aₘ, b₁ ∧ ⋯ ∧ bₙ) ↦ a₁ ∧ ⋯ ∧ bₙ`
(`Fin.append`), basepoint to basepoint.
Given on points as a map out of `A^{∧m} × A^{∧n}` sending the wedge to the basepoint; its
continuity is on the compactly generated product of `T`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.3.
Catalogue: ht-con-the-functors-s-a-t-and-s-a-modules. -/
def smashPowConcat {A : Type u} (a₀ : A) (m n : ℕ) :
    smashPow a₀ m × smashPow a₀ n → smashPow a₀ (m + n) :=
  let f : (Fin m → A) ⊕ PUnit.{u + 1} → (Fin n → A) ⊕ PUnit.{u + 1} → smashPow a₀ (m + n) :=
    fun x y => Sum.elim (fun v => Sum.elim (fun w => Quot.mk _ (.inl (Fin.append v w)))
      (fun _ => Quot.mk _ (.inr PUnit.unit)) y) (fun _ => Quot.mk _ (.inr PUnit.unit)) x
  have hl : ∀ x y, Sum.elim (fun v => ∃ i, v i = a₀) (fun _ => True) x →
      f x y = Quot.mk _ (.inr PUnit.unit) := by
    rintro (v | ⟨⟩) (w | ⟨⟩) hx
    · obtain ⟨i, hi⟩ := hx
      exact Quot.sound ⟨⟨Fin.castAdd n i, by rw [Fin.append_left, hi]⟩, trivial⟩
    all_goals rfl
  have hr : ∀ x y, Sum.elim (fun v => ∃ i, v i = a₀) (fun _ => True) y →
      f x y = Quot.mk _ (.inr PUnit.unit) := by
    rintro (v | ⟨⟩) (w | ⟨⟩) hy
    · obtain ⟨i, hi⟩ := hy
      exact Quot.sound ⟨⟨Fin.natAdd m i, by rw [Fin.append_right, hi]⟩, trivial⟩
    all_goals rfl
  fun p => Quot.lift₂ f (fun x _ _ h => (hr x _ h.1).trans (hr x _ h.2).symm)
    (fun _ _ y h => (hl _ y h.1).trans (hl _ y h.2).symm) p.1 p.2

/-- The unit `S⁰ ≅ A^{∧0}` of `S_A`: `∞ ↦ ∗` and the other point of `S⁰` to the empty smash.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.3.
Catalogue: ht-con-the-functors-s-a-t-and-s-a-modules. -/
def smashPowUnit {A : Type u} [TopologicalSpace A] (a₀ : A) : sphere 0 ≃ₜ smashPow a₀ 0 where
  toFun p := p.elim (Quot.mk _ (.inr PUnit.unit)) fun _ => Quot.mk _ (.inl Fin.elim0)
  invFun := Quot.lift (Sum.elim (fun _ => ((0 : Fin 0 → ℝ) : sphere 0)) fun _ => ∞)
    fun x y h => by
      rcases x with v | ⟨⟩ <;> rcases y with w | ⟨⟩
      exacts [h.1.elim fun i _ => i.elim0, h.1.elim fun i _ => i.elim0,
        h.2.elim fun i _ => i.elim0, rfl]
  left_inv p := by
    rcases p with _ | x
    · rfl
    · exact congrArg OnePoint.some (Subsingleton.elim _ _)
  right_inv q := by
    induction q using Quot.ind with
    | mk x =>
      rcases x with v | ⟨⟩
      · exact congrArg (fun v => Quot.mk _ (Sum.inl v)) (Subsingleton.elim _ _)
      · rfl
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_quot_lift _ (continuous_sum_dom.2 ⟨continuous_const,
    continuous_const⟩)

end CategoryTheory.PermutationCategory

/-- The iterated structure map `σᵐ : Xₙ ∧ A^{∧m} → Xₙ₊ₘ` on tuples: `σ⁰(x, ()) = x` and
`σᵐ⁺¹(x, a) = σ(σᵐ(x, (a₁, …, aₘ)), aₘ₊₁)`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.3.
Catalogue: ht-con-the-functors-s-a-t-and-s-a-modules. -/
def SmashPowModule.iter {A : Type u} {X : ℕ → Type u} (σ : ∀ n, X n → A → X (n + 1)) (n : ℕ) :
    ∀ m, X n → (Fin m → A) → X (n + m)
  | 0, x, _ => x
  | m + 1, x, a => σ (n + m) (iter σ n m x (Fin.init a)) (a (Fin.last m))

/-- An `S_A`-module (a `Σ`-spectrum over `S_A`): based spaces `Xₙ`, based continuous
`Σₙ`-actions, based structure maps `σ : Xₙ ∧ A → Xₙ₊₁` whose iterates `σᵐ : Xₙ ∧ A^{∧m} → Xₙ₊ₘ`
are `Σₙ × Σₘ`-equivariant (`τ · a = a ∘ τ⁻¹`, block sum on `Xₙ₊ₘ`). `A = S¹`: symmetric spectra.
`continuous_σ` asks continuity on the plain product `X n × A`, with arbitrary topological spaces
as levels; the source forms products in `T` as compactly generated products.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.3.
Catalogue: ht-con-the-functors-s-a-t-and-s-a-modules. -/
structure SmashPowModule {A : Type u} [TopologicalSpace A] (a₀ : A) where
  X : ℕ → Type u
  [top : ∀ n, TopologicalSpace (X n)]
  base : ∀ n, X n
  act : ∀ n, Equiv.Perm (Fin n) →* (X n ≃ₜ X n)
  act_base : ∀ n γ, act n γ (base n) = base n
  σ : ∀ n, X n → A → X (n + 1)
  continuous_σ : ∀ n, Continuous fun p : X n × A => σ n p.1 p.2
  σ_base : ∀ n a, σ n (base n) a = base (n + 1)
  σ_basepoint : ∀ n x, σ n x a₀ = base (n + 1)
  equivariant : ∀ n m (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) x (a : Fin m → A),
    SmashPowModule.iter σ n m (act n γ x) (a ∘ τ.symm) =
      act (n + m) (Equiv.Perm.blockSum n m (γ, τ)) (SmashPowModule.iter σ n m x a)

attribute [instance] SmashPowModule.top

/-- A map of `S_A`-modules: based continuous `Σₙ`-equivariant maps `fₙ : Xₙ → Yₙ` commuting with
the structure maps, `fₙ₊₁ ∘ σ = σ ∘ (fₙ ∧ A)`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.3.
Catalogue: ht-con-the-functors-s-a-t-and-s-a-modules. -/
@[ext]
structure SmashPowModule.Hom {A : Type u} [TopologicalSpace A] {a₀ : A}
    (X Y : SmashPowModule a₀) where
  f : ∀ n, X.X n → Y.X n
  continuous_f : ∀ n, Continuous (f n)
  f_base : ∀ n, f n (X.base n) = Y.base n
  f_act : ∀ n γ x, f n (X.act n γ x) = Y.act n γ (f n x)
  f_σ : ∀ n x a, f (n + 1) (X.σ n x a) = Y.σ n (f n x) a

/-- The category of `S_A`-modules, composing levelwise.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.3.
Catalogue: ht-con-the-functors-s-a-t-and-s-a-modules. -/
instance {A : Type u} [TopologicalSpace A] (a₀ : A) : Category (SmashPowModule a₀) where
  Hom := SmashPowModule.Hom
  id _ := ⟨fun _ => id, fun _ => continuous_id, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  comp φ ψ := ⟨fun n => ψ.f n ∘ φ.f n, fun n => (ψ.continuous_f n).comp (φ.continuous_f n),
    fun n => (congrArg (ψ.f n) (φ.f_base n)).trans (ψ.f_base n),
    fun n γ x => (congrArg (ψ.f n) (φ.f_act n γ x)).trans (ψ.f_act n γ _),
    fun n x a => (congrArg (ψ.f (n + 1)) (φ.f_σ n x a)).trans (ψ.f_σ n _ a)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

namespace MatrixGroupSpectrum

variable (G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ))

/-- `N` as matrix groups: the trivial groups `{1} ⊆ Mₙ(ℝ)`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.1.
Catalogue: ht-con-shift-desuspension-smash-product-and-morphism-category-for-n. -/
abbrev natGroup (n : ℕ) : Submonoid (Matrix (Fin n) (Fin n) ℝ) := ⊥

/-- `Σ` as matrix groups: `Σₙ ⊆ O(n)` as the permutation matrices.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.2.
Catalogue: ht-con-shift-desuspension-smash-product-and-morphism-category-for-s. -/
abbrev permGroup (n : ℕ) : Submonoid (Matrix (Fin n) (Fin n) ℝ) :=
  MonoidHom.mrange (Matrix.permMatrixHom (n := Fin n) (R := ℝ))

/-- `{1} ⊆ Mₙ(ℝ)` is locally compact (a point, hence discrete), so the `G`-space packagings
`shiftDesuspSpace`, `indexHomSpace` and `MatrixGroupSpace.smashSpace` apply to `N`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.1.
Catalogue: ht-con-shift-desuspension-smash-product-and-morphism-category-for-n. -/
instance instLocallyCompactSpaceNatGroup (n : ℕ) : LocallyCompactSpace (natGroup n) :=
  have : Subsingleton (natGroup n) := ⟨fun a b => Subtype.ext
    ((Submonoid.mem_bot.1 a.2).trans (Submonoid.mem_bot.1 b.2).symm)⟩
  have : DiscreteTopology (natGroup n) := Subsingleton.discreteTopology
  inferInstance

end MatrixGroupSpectrum

/-- `O(n)` is compact: it is closed (`Aᵀ A = 1`) and its entries lie in `[-1, 1]`. Hence it is
locally compact, so the `G`-space packagings `shiftDesuspSpace`, `indexHomSpace` and
`MatrixGroupSpace.smashSpace` apply to the skeleton `{ℝⁿ}` of `I`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.4.
Catalogue: ht-con-shift-desuspension-smash-product-and-morphism-category-for-o. -/
instance Matrix.instCompactSpaceOrthogonalGroup (n : ℕ) :
    CompactSpace (Matrix.orthogonalGroup (Fin n) ℝ) := by
  have hc : IsClosed (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
    have e : (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) =
        (fun A : Matrix (Fin n) (Fin n) ℝ => Aᵀ * A) ⁻¹' {1} :=
      Set.ext fun _ => Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ
    rw [e]
    exact isClosed_singleton.preimage (by fun_prop)
  have hb : (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) ⊆
      Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1 := by
    intro A hA i _ j _
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 hA) j) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
    have hle : A i j * A i j ≤ 1 := h ▸ Finset.single_le_sum
      (f := fun k => A k j * A k j) (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
    exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2 hle)
  exact isCompact_iff_compactSpace.1 ((isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_Icc).of_isClosed_subset hc hb)

namespace MatrixGroupSpectrum

variable (G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ))

/-- The block matrix `A ⊕ B` of `A ∈ Mₚ`, `B ∈ M_q`, read in `Mₙ` along `h : p + q = n`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Examples 4.1, 4.2, 4.4.
Catalogue: ht-con-shift-desuspension-smash-product-and-morphism-category-for-n,
ht-con-shift-desuspension-smash-product-and-morphism-category-for-s,
ht-con-shift-desuspension-smash-product-and-morphism-category-for-o. -/
abbrev blockMatrix {p q n : ℕ} (h : p + q = n) (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Matrix (Fin q) (Fin q) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.reindex (finSumFinEquiv.trans (finCongr h)) (finSumFinEquiv.trans (finCongr h))
    (Matrix.fromBlocks A 0 0 B)

/-- The shift desuspension `(F_m A)(n) = G(n)₊ ∧_{G(n-m)} (A ∧ S^{n-m})` (`∗` for `n < m`):
`(γ(1 ⊕ B), a, v) ∼ (γ, a, Bv)`, points with `a = a₀` or `v = ∞` collapsed. For `G = {1}`:
`A ∧ S^{n-m}`; `Σₙ₊ ∧_{Σ_{n-m}} (A ∧ S^{n-m})`; `O(n)₊ ∧_{O(n-m)} (A ∧ S^{n-m})` (`ℝᵐ ⊆ ℝⁿ`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Examples 4.1, 4.2, 4.4.
Catalogue: ht-con-shift-desuspension-smash-product-and-morphism-category-for-n,
ht-con-shift-desuspension-smash-product-and-morphism-category-for-s,
ht-con-shift-desuspension-smash-product-and-morphism-category-for-o. -/
abbrev shiftDesusp {A : Type u} [TopologicalSpace A] (a₀ : A) (m n : ℕ) : Type u :=
  Quot fun x y : Subtype (fun _ : G n × A × OnePoint (Fin (n - m) → ℝ) => m ≤ n) ⊕
      PUnit.{u + 1} =>
    (Sum.elim (fun t => t.1.2.1 = a₀ ∨ t.1.2.2 = ∞) (fun _ => True) x ∧
      Sum.elim (fun t => t.1.2.1 = a₀ ∨ t.1.2.2 = ∞) (fun _ => True) y) ∨
    ∃ (t : Subtype fun _ : G n × A × OnePoint (Fin (n - m) → ℝ) => m ≤ n) (B : G (n - m))
      (C : G n),
      (C : Matrix (Fin n) (Fin n) ℝ) = blockMatrix (Nat.sub_add_cancel t.2) B 1 ∧
      x = .inl ⟨(t.1.1 * C, t.1.2), t.2⟩ ∧
      y = .inl ⟨(t.1.1, t.1.2.1, OnePoint.map ((B : Matrix _ _ ℝ) *ᵥ ·) t.1.2.2), t.2⟩

/-- The morphism space `D_S(m, n) = (F_m S⁰)(n) = G(n)₊ ∧_{G(n-m)} S^{n-m}` of the category `D_S`
whose spaces are the `D`-spectra: `N_S(m, n) = S^{n-m}`, `Σ_S(m, n) = Σₙ₊ ∧_{Σ_{n-m}} S^{n-m}`,
`I_S(ℝᵐ, ℝⁿ) = O(n)₊ ∧_{O(n-m)} S^{n-m}`; `∗` for `n < m`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Examples 4.1, 4.2, 4.4.
Catalogue: ht-con-shift-desuspension-smash-product-and-morphism-category-for-n,
ht-con-shift-desuspension-smash-product-and-morphism-category-for-s,
ht-con-shift-desuspension-smash-product-and-morphism-category-for-o. -/
abbrev indexHom (m n : ℕ) : Type := shiftDesusp G (∞ : sphere 0) m n

end MatrixGroupSpectrum

/-- A `G`-space (an `N`-, `Σ`- or `I`-space, `I` on its skeleton `{ℝⁿ}`): based spaces `X n`
with based continuous `G n`-actions.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Examples 4.1, 4.2, 4.4.
Catalogue: ht-con-shift-desuspension-smash-product-and-morphism-category-for-n,
ht-con-shift-desuspension-smash-product-and-morphism-category-for-s,
ht-con-shift-desuspension-smash-product-and-morphism-category-for-o. -/
structure MatrixGroupSpace (G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)) where
  X : ℕ → Type u
  [top : ∀ n, TopologicalSpace (X n)]
  base : ∀ n, X n
  act : ∀ n, G n → X n → X n
  act_one : ∀ n x, act n 1 x = x
  act_mul : ∀ n (A B : G n) x, act n (A * B) x = act n A (act n B x)
  act_base : ∀ n A, act n A (base n) = base n
  continuous_act : ∀ n, Continuous fun p : G n × X n => act n p.1 p.2

attribute [instance] MatrixGroupSpace.top

/-- The smash product `(X ∧ Y)(n) = ⋁_{p ≤ n} G(n)₊ ∧_{G(p) × G(n-p)} X(p) ∧ Y(n-p)`:
`(p, γ(A ⊕ B), x, y) ∼ (p, γ, Ax, By)`, points with `x` or `y` at the basepoint collapsed. For
`G = {1}`: `⋁ₚ Xₚ ∧ Y_{n-p}` (of `N`-spaces); for `Σ` and `O`, Examples 4.2 and 4.4.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Examples 4.1, 4.2, 4.4.
Catalogue: ht-con-shift-desuspension-smash-product-and-morphism-category-for-n,
ht-con-shift-desuspension-smash-product-and-morphism-category-for-s,
ht-con-shift-desuspension-smash-product-and-morphism-category-for-o. -/
abbrev MatrixGroupSpace.smash {G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)}
    (X Y : MatrixGroupSpace.{u} G) (n : ℕ) : Type u :=
  Quot fun x y : (Σ p : Fin (n + 1), G n × X.X p × Y.X (n - p)) ⊕ PUnit.{u + 1} =>
    (Sum.elim (fun s => s.2.2.1 = X.base s.1 ∨ s.2.2.2 = Y.base _) (fun _ => True) x ∧
      Sum.elim (fun s => s.2.2.1 = X.base s.1 ∨ s.2.2.2 = Y.base _) (fun _ => True) y) ∨
    ∃ (p : Fin (n + 1)) (γ : G n) (A : G p) (B : G (n - p)) (C : G n) (x' : X.X p)
      (y' : Y.X (n - p)), (C : Matrix (Fin n) (Fin n) ℝ) =
        MatrixGroupSpectrum.blockMatrix (Nat.add_sub_cancel' (Nat.le_of_lt_succ p.2)) A B ∧
      x = .inl ⟨p, γ * C, x', y'⟩ ∧ y = .inl ⟨p, γ, X.act p A x', Y.act (n - p) B y'⟩

namespace MatrixGroupSpectrum

variable (G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ))

/-- The `G(n)`-action on `(F_m A)(n)`: `g · [γ, a, v] = [gγ, a, v]` and `g · ∗ = ∗` (well defined:
left multiplication preserves the collapse and commutes with the balancing `γ(1 ⊕ B)`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Examples 4.1, 4.2, 4.4.
Catalogue: ht-con-shift-desuspension-smash-product-and-morphism-category-for-n,
ht-con-shift-desuspension-smash-product-and-morphism-category-for-s,
ht-con-shift-desuspension-smash-product-and-morphism-category-for-o. -/
def shiftDesuspAct {A : Type u} [TopologicalSpace A] (a₀ : A) (m n : ℕ) (g : G n) :
    shiftDesusp G a₀ m n → shiftDesusp G a₀ m n :=
  Quot.map (Sum.map (fun t => ⟨(g * t.1.1, t.1.2), t.2⟩) id) fun x y h => by
    rcases h with ⟨hx, hy⟩ | ⟨t, B, C, hC, rfl, rfl⟩
    · exact Or.inl ⟨by rcases x with x | x <;> exact hx, by rcases y with y | y <;> exact hy⟩
    · exact Or.inr ⟨⟨(g * t.1.1, t.1.2), t.2⟩, B, C, hC,
        congrArg Sum.inl (Subtype.ext (Prod.ext (mul_assoc g t.1.1 C).symm rfl)), rfl⟩

/-- `F_m A` as a `G`-space: the levels `(F_m A)(n)` with the left `G(n)`-action, based at `∗`
(continuity of the action on the quotient uses that `G(n)` is locally compact, as `{1}`, `Σₙ` and
`O(n)` are). `D_S(m, -) = F_m S⁰` is `indexHomSpace`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Examples 4.1, 4.2, 4.4.
Catalogue: ht-con-shift-desuspension-smash-product-and-morphism-category-for-n,
ht-con-shift-desuspension-smash-product-and-morphism-category-for-s,
ht-con-shift-desuspension-smash-product-and-morphism-category-for-o. -/
def shiftDesuspSpace [∀ n, LocallyCompactSpace (G n)] {A : Type u} [TopologicalSpace A]
    (a₀ : A) (m : ℕ) : MatrixGroupSpace.{u} G where
  X := shiftDesusp G a₀ m
  base _ := Quot.mk _ (.inr PUnit.unit)
  act := shiftDesuspAct G a₀ m
  act_one n x := by
    induction x using Quot.ind with
    | mk x =>
      rcases x with ⟨⟨γ, r⟩, h⟩ | ⟨⟩
      · exact congrArg (Quot.mk _) (congrArg Sum.inl (Subtype.ext (Prod.ext (one_mul γ) rfl)))
      · rfl
  act_mul n g g' x := by
    induction x using Quot.ind with
    | mk x =>
      rcases x with ⟨⟨γ, r⟩, h⟩ | ⟨⟩
      · exact congrArg (Quot.mk _)
          (congrArg Sum.inl (Subtype.ext (Prod.ext (mul_assoc g g' γ) rfl)))
      · rfl
  act_base _ _ := rfl
  continuous_act n := by
    refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
    have e : (fun p : G n × ((Subtype fun _ : G n × A × OnePoint (Fin (n - m) → ℝ) => m ≤ n) ⊕
        PUnit.{u + 1}) => shiftDesuspAct G a₀ m n p.1 (Quot.mk _ p.2)) = fun p =>
        Quot.mk _ (Sum.elim (fun q => Sum.inl ⟨(q.1 * q.2.1.1, q.2.1.2), q.2.2⟩)
          (fun q => Sum.inr q.2) (Homeomorph.prodSumDistrib p)) :=
      funext fun ⟨_, x⟩ => by rcases x with x | x <;> rfl
    rw [e]
    refine continuous_quot_mk.comp (((continuous_inl.comp ?_).sumElim
      (continuous_inr.comp continuous_snd)).comp (Homeomorph.continuous _))
    exact ((continuous_fst.mul (continuous_subtype_val.comp continuous_snd).fst).prodMk
      (continuous_subtype_val.comp continuous_snd).snd).subtype_mk _

/-- The `G`-space `D_S(m, -) = F_m S⁰` of the morphism spaces out of `m` in `D_S`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Examples 4.1, 4.2, 4.4.
Catalogue: ht-con-shift-desuspension-smash-product-and-morphism-category-for-n,
ht-con-shift-desuspension-smash-product-and-morphism-category-for-s,
ht-con-shift-desuspension-smash-product-and-morphism-category-for-o. -/
abbrev indexHomSpace [∀ n, LocallyCompactSpace (G n)] (m : ℕ) : MatrixGroupSpace.{0} G :=
  shiftDesuspSpace G (∞ : sphere 0) m

end MatrixGroupSpectrum

namespace MatrixGroupSpace

variable {G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)}

/-- The `G(n)`-action on `(X ∧ Y)(n)`: `g · [p, γ, x, y] = [p, gγ, x, y]` and `g · ∗ = ∗` (well
defined: left multiplication commutes with the block balancing `γ(A ⊕ B)`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Examples 4.1, 4.2, 4.4.
Catalogue: ht-con-shift-desuspension-smash-product-and-morphism-category-for-n,
ht-con-shift-desuspension-smash-product-and-morphism-category-for-s,
ht-con-shift-desuspension-smash-product-and-morphism-category-for-o. -/
def smashAct (X Y : MatrixGroupSpace.{u} G) (n : ℕ) (g : G n) : X.smash Y n → X.smash Y n :=
  Quot.map (Sum.map (fun s => ⟨s.1, g * s.2.1, s.2.2⟩) id) fun x y h => by
    rcases h with ⟨hx, hy⟩ | ⟨p, γ, A, B, C, x', y', hC, rfl, rfl⟩
    · exact Or.inl ⟨by rcases x with x | x <;> exact hx, by rcases y with y | y <;> exact hy⟩
    · exact Or.inr ⟨p, g * γ, A, B, C, x', y', hC,
        congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Prod.ext (mul_assoc g γ C).symm rfl))), rfl⟩

/-- The smash product `X ∧ Y` of `G`-spaces as a `G`-space: levels `(X ∧ Y)(n)`, the left
`G(n)`-action, based at `∗` (`G(n)` locally compact, as for `shiftDesuspSpace`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Examples 4.1, 4.2, 4.4.
Catalogue: ht-con-shift-desuspension-smash-product-and-morphism-category-for-n,
ht-con-shift-desuspension-smash-product-and-morphism-category-for-s,
ht-con-shift-desuspension-smash-product-and-morphism-category-for-o. -/
def smashSpace [∀ n, LocallyCompactSpace (G n)] (X Y : MatrixGroupSpace.{u} G) :
    MatrixGroupSpace.{u} G where
  X := X.smash Y
  base _ := Quot.mk _ (.inr PUnit.unit)
  act := smashAct X Y
  act_one n x := by
    induction x using Quot.ind with
    | mk x =>
      rcases x with ⟨p, γ, r⟩ | ⟨⟩
      · exact congrArg (Quot.mk _)
          (congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Prod.ext (one_mul γ) rfl))))
      · rfl
  act_mul n g g' x := by
    induction x using Quot.ind with
    | mk x =>
      rcases x with ⟨p, γ, r⟩ | ⟨⟩
      · exact congrArg (Quot.mk _)
          (congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Prod.ext (mul_assoc g g' γ) rfl))))
      · rfl
  act_base _ _ := rfl
  continuous_act n := by
    refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
    let ψ : (Σ p : Fin (n + 1), (G n × X.X p × Y.X (n - p)) × G n) →
        Σ p : Fin (n + 1), G n × X.X p × Y.X (n - p) := fun s => ⟨s.1, s.2.2 * s.2.1.1, s.2.1.2⟩
    have e : (fun p : G n × ((Σ p : Fin (n + 1), G n × X.X p × Y.X (n - p)) ⊕ PUnit.{u + 1}) =>
        smashAct X Y n p.1 (Quot.mk _ p.2)) = fun p =>
        Quot.mk _ (Sum.elim (fun q => Sum.inl (ψ (Homeomorph.sigmaProdDistrib (q.2, q.1))))
          (fun q => Sum.inr q.2) (Homeomorph.prodSumDistrib p)) :=
      funext fun ⟨_, x⟩ => by rcases x with x | x <;> rfl
    rw [e]
    refine continuous_quot_mk.comp (((continuous_inl.comp ?_).sumElim
      (continuous_inr.comp continuous_snd)).comp (Homeomorph.continuous _))
    refine (continuous_sigma (f := ψ) fun i => continuous_sigmaMk.comp ?_).comp
      ((Homeomorph.continuous _).comp continuous_swap)
    exact (continuous_snd.mul continuous_fst.fst).prodMk continuous_fst.snd

end MatrixGroupSpace

end ShiftSwap

end
