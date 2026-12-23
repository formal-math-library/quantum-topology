import Canon.AlgebraicGeometry.Prestack.Placid
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.AdjoinRoot

universe u

open CategoryTheory Limits Opposite Polynomial TensorProduct

namespace AlgebraicGeometry

/-- The formal spectrum `Spf R = ⸢lim→⸣ Spec R_α` of a pro-algebra `R = lim R_α`: the functor on
commutative `k`-algebras `B ↦ colim_α Hom(R_α, B)`, the ind-affine ind-scheme of `R`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
Example 7.11.2(i).
Catalogue: rt-con-formal-spectrum-spf. -/
noncomputable def ProAlgebra.spf {k : Type u} [CommRing k] (A : ProAlgebra k) :
    CommAlgCat.{u} k ⥤ Type u :=
  colimit (A.sys.rightOp ⋙ coyoneda)

/-- A morphism `p : X → Y` is an affine bundle: every point of `Y` has an open neighbourhood `U`
over which `p` is isomorphic to the projection `𝔸ⁿ_U → U` for some `n`.
See more: Ginzburg, Perverse sheaves on a loop group and Langlands' duality, §6.1(i)-(iv), unnumbered.
Catalogue: rt-def-formal-combinatorial-data-ind-pro-algebraic-variety. -/
def IsAffineBundle {X Y : Scheme.{u}} (p : X ⟶ Y) : Prop :=
  ∀ y : Y, ∃ (U : Y.Opens) (n : ℕ), y ∈ U ∧
    ∃ e : (p ⁻¹ᵁ U).toScheme ≅ 𝔸(ULift.{u} (Fin n); U.toScheme),
      e.hom ≫ (𝔸(ULift.{u} (Fin n); U.toScheme) ↘ U.toScheme) = p ∣_ U

/-- For `α ≤ β`, the inclusion `{μ ≥ β} ⊆ {μ ≥ α}`, on opposite categories.
See more: Ginzburg, Perverse sheaves on a loop group and Langlands' duality, §6.1(i)-(iv), unnumbered.
Catalogue: rt-def-formal-combinatorial-data-ind-pro-algebraic-variety. -/
def iciRestrict {D : Type u} [PartialOrder D] {α β : D} (h : α ≤ β) :
    (Set.Ici β)ᵒᵖ ⥤ (Set.Ici α)ᵒᵖ :=
  (Monotone.functor (f := fun μ : Set.Ici β => (⟨μ.1, h.trans μ.2⟩ : Set.Ici α))
    fun _ _ hμ => hμ).op

variable (k : Type u) [Field k] (D : Type u) [PartialOrder D]

/-- Ginzburg's formal combinatorial data over a directed poset `D`: smooth varieties `M_{μ/λ}`
over `k` (`λ ≤ μ`), affine-bundle projections `p_{ν,μ} : M_{ν/λ} → M_{μ/λ}` (the maps of the
tower `tower λ`), Zariski-open imbeddings `j_{α,β} : M_{γ/α} → M_{γ/β}`, with
`j_{α,γ} = j_{β,γ} ∘ j_{α,β}`, `p_{ν,λ} = p_{μ,λ} ∘ p_{ν,μ}` (functoriality) and cartesian squares
formed by `j_{α,β}` and `p_{μ,λ}`.
See more: Ginzburg, Perverse sheaves on a loop group and Langlands' duality, §6.1(i)-(iv), unnumbered.
Catalogue: rt-def-formal-combinatorial-data-ind-pro-algebraic-variety. -/
structure IndProData where
  /-- `D` is directed. -/
  directed : IsDirected D (· ≤ ·)
  /-- `μ ↦ M_{μ/λ}` on `μ ≥ λ`, with the projections `p_{ν,μ}`. -/
  tower (l : D) : (Set.Ici l)ᵒᵖ ⥤ Over (Spec (CommRingCat.of k))
  smooth (l : D) (μ) : Smooth ((tower l).obj μ).hom
  locallyOfFiniteType (l : D) (μ) : LocallyOfFiniteType ((tower l).obj μ).hom
  quasiCompact (l : D) (μ) : QuasiCompact ((tower l).obj μ).hom
  isSeparated (l : D) (μ) : IsSeparated ((tower l).obj μ).hom
  isAffineBundle (l : D) {μ ν : (Set.Ici l)ᵒᵖ} (f : μ ⟶ ν) : IsAffineBundle ((tower l).map f).left
  /-- The imbeddings `j_{α,β} : M_{μ/α} → M_{μ/β}`, natural in `μ ≥ β`. -/
  j {α β : D} (h : α ≤ β) : iciRestrict h ⋙ tower α ⟶ tower β
  isOpenImmersion {α β : D} (h : α ≤ β) (μ) : IsOpenImmersion ((j h).app μ).left
  j_refl (α : D) (h : α ≤ α) (μ) : (j h).app μ = 𝟙 _
  j_trans {α β γ : D} (h₁ : α ≤ β) (h₂ : β ≤ γ) (h₃ : α ≤ γ) (μ) :
    (j h₃).app μ = (j h₁).app ((iciRestrict h₂).obj μ) ≫ (j h₂).app μ
  isPullback {α β : D} (h : α ≤ β) {μ ν : (Set.Ici β)ᵒᵖ} (f : μ ⟶ ν) :
    IsPullback ((j h).app μ).left ((iciRestrict h ⋙ tower α).map f).left
      ((tower β).map f).left ((j h).app ν).left

namespace IndProData

variable {k D} (d : IndProData k D)

/-- The pro-algebraic variety `M̂_α = lim_{μ ≥ α} M_{μ/α}`, as a presheaf on `k`-schemes.
See more: Ginzburg, Perverse sheaves on a loop group and Langlands' duality, §6.1, unnumbered
(following 6.1(iv), and diagram (6.1.3)).
Catalogue: rt-con-ind-pro-algebraic-variety-m. -/
noncomputable abbrev proLimit (α : D) : (Over (Spec (CommRingCat.of k)))ᵒᵖ ⥤ Type u :=
  limit (d.tower α ⋙ yoneda)

/-- The open imbedding `M̂_α → M̂_β` (`α ≤ β`) induced by the `j_{α,β} : M_{μ/α} → M_{μ/β}`.
See more: Ginzburg, Perverse sheaves on a loop group and Langlands' duality, §6.1, unnumbered
(following 6.1(iv), and diagram (6.1.3)).
Catalogue: rt-con-ind-pro-algebraic-variety-m. -/
noncomputable def proLimitMap {α β : D} (h : α ≤ β) : d.proLimit α ⟶ d.proLimit β :=
  limit.lift (d.tower β ⋙ yoneda)
    { pt := limit (d.tower α ⋙ yoneda)
      π :=
        { app := fun μ => limit.π (d.tower α ⋙ yoneda) ((iciRestrict h).obj μ) ≫
            yoneda.map ((d.j h).app μ)
          naturality := fun μ ν f => by
            have hw := limit.w (d.tower α ⋙ yoneda) ((iciRestrict h).map f)
            have hn := congrArg yoneda.map ((d.j h).naturality f)
            simp only [Functor.comp_obj, Functor.comp_map, Functor.map_comp] at hw hn
            simp only [Functor.const_obj_obj, Functor.const_obj_map, Functor.comp_map,
              Category.id_comp, Category.assoc, ← hn]
            simp only [← Category.assoc, hw] } }

/-- The direct system `α ↦ M̂_α` of open imbeddings.
See more: Ginzburg, Perverse sheaves on a loop group and Langlands' duality, §6.1, unnumbered
(following 6.1(iv), and diagram (6.1.3)).
Catalogue: rt-con-ind-pro-algebraic-variety-m. -/
noncomputable def indSystem : D ⥤ ((Over (Spec (CommRingCat.of k)))ᵒᵖ ⥤ Type u) where
  obj := d.proLimit
  map f := d.proLimitMap (leOfHom f)
  map_id α := limit.hom_ext fun μ => by
    simp only [proLimitMap, limit.lift_π, d.j_refl, Category.id_comp]
    exact (congrArg (fun x => limit.π (d.tower α ⋙ yoneda) _ ≫ x) (yoneda.map_id _)).trans
      (Category.comp_id _)
  map_comp f g := limit.hom_ext fun μ => by
    simp only [Functor.comp_obj, proLimitMap, Functor.const_obj_obj, limit.lift_π,
      d.j_trans (leOfHom f) (leOfHom g) (leOfHom (f ≫ g)), Category.assoc, limit.lift_π_assoc]
    exact congrArg (fun x => limit.π _ _ ≫ x) (yoneda.map_comp _ _)

/-- The ind-pro-algebraic variety `M̂ = lim→_α M̂_α`, as a presheaf on `k`-schemes.
See more: Ginzburg, Perverse sheaves on a loop group and Langlands' duality, §6.1, unnumbered
(following 6.1(iv), and diagram (6.1.3)).
Catalogue: rt-con-ind-pro-algebraic-variety-m. -/
noncomputable def indPro : (Over (Spec (CommRingCat.of k)))ᵒᵖ ⥤ Type u := colimit d.indSystem

end IndProData

end AlgebraicGeometry

/-- The polynomial functions `V ↦ Sym(V*)` on `k`-modules, contravariant in `V`.
See more: Frenkel, Langlands correspondence for loop groups, §3.3.3, p. 79, prose, unnumbered.
Catalogue: rt-con-g-t-inverse-limit-finite-dimensional-spaces-ring-functions. -/
noncomputable def ModuleCat.polynomialFunctions (k : Type u) [CommRing k] :
    (ModuleCat.{u} k)ᵒᵖ ⥤ CommAlgCat.{u} k where
  obj V := CommAlgCat.of k (SymmetricAlgebra k (Module.Dual k V.unop))
  map f := CommAlgCat.ofHom
    (SymmetricAlgebra.lift (SymmetricAlgebra.ι k _ ∘ₗ f.unop.hom.dualMap))
  map_id V := by
    ext1
    simp only [unop_id, hom_id, LinearMap.dualMap_id, LinearMap.comp_id, SymmetricAlgebra.lift_ι,
      CommAlgCat.ofHom_id, CommAlgCat.hom_id]
  map_comp f g := by
    ext1
    refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun φ => ?_)
    simp only [unop_comp, hom_comp, ConcreteCategory.hom_ofHom, SymmetricAlgebra.lift_comp_ι,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.dualMap_apply', CommAlgCat.hom_comp,
      LinearMap.coe_coe, AlgHom.coe_comp, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_assoc]

namespace LieAlgebra.FormalLoopAlgebra

variable (k : Type u) [Field k] (g : Type u) [AddCommGroup g] [Module k g]

/-- The truncation `k[t]/(tᴹ) → k[t]/(tᴺ)`, `t ↦ t`, for `N ≤ M`.
See more: Frenkel, Langlands correspondence for loop groups, §3.3.3, p. 79, prose, unnumbered.
Catalogue: rt-con-g-t-inverse-limit-finite-dimensional-spaces-ring-functions. -/
noncomputable def truncationHom {N M : ℕ} (h : N ≤ M) :
    AdjoinRoot (X ^ M : k[X]) →ₐ[k] AdjoinRoot (X ^ N : k[X]) :=
  AdjoinRoot.liftAlgHom (X ^ M) (Algebra.ofId k _) (AdjoinRoot.root (X ^ N)) (by
    have h0 : AdjoinRoot.root (X ^ N : k[X]) ^ N = 0 := by
      rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]
    rw [eval₂_X_pow, ← Nat.sub_add_cancel h, pow_add, h0, mul_zero])

/-- The projective system `N ↦ 𝔤* ⊗ k[[t]]/(tᴺ)` of finite-dimensional spaces.
See more: Frenkel, Langlands correspondence for loop groups, §3.3.3, p. 79, prose, unnumbered.
Catalogue: rt-con-g-t-inverse-limit-finite-dimensional-spaces-ring-functions. -/
noncomputable def dualTruncationSystem : ℕᵒᵖ ⥤ ModuleCat.{u} k where
  obj N := ModuleCat.of k (Module.Dual k g ⊗[k] AdjoinRoot (X ^ N.unop : k[X]))
  map f := ModuleCat.ofHom ((truncationHom k (leOfHom f.unop)).toLinearMap.lTensor _)
  map_id N := by
    have key (h : N.unop ≤ N.unop) : truncationHom k h = AlgHom.id k _ :=
      AdjoinRoot.algHom_ext (by
        simp only [truncationHom, AdjoinRoot.liftAlgHom_root, AlgHom.coe_id, id_eq])
    ext1
    simp only [key, AlgHom.toLinearMap_id, LinearMap.lTensor_id, ModuleCat.ofHom_id,
      ModuleCat.hom_id]
  map_comp {N M P} f f' := by
    have key : truncationHom k (leOfHom (f ≫ f').unop) =
        (truncationHom k (leOfHom f'.unop)).comp (truncationHom k (leOfHom f.unop)) :=
      AdjoinRoot.algHom_ext (by
        simp only [truncationHom, AdjoinRoot.liftAlgHom_root, AlgHom.coe_comp,
          Function.comp_apply])
    ext1
    simp only [key, AlgHom.comp_toLinearMap, LinearMap.lTensor_comp, ConcreteCategory.hom_ofHom,
      ModuleCat.hom_comp]

/-- `𝔤*[[t]] = lim_N 𝔤* ⊗ k[[t]]/(tᴺ)`.
See more: Frenkel, Langlands correspondence for loop groups, §3.3.3, p. 79, prose, unnumbered.
Catalogue: rt-con-g-t-inverse-limit-finite-dimensional-spaces-ring-functions. -/
noncomputable def dualCurrents : ModuleCat.{u} k := limit (dualTruncationSystem k g)

/-- `Fun 𝔤*[[t]] = lim→_N Fun(𝔤* ⊗ k[[t]]/(tᴺ))`, the direct limit of the polynomial algebras.
See more: Frenkel, Langlands correspondence for loop groups, §3.3.3, p. 79, prose, unnumbered.
Catalogue: rt-con-g-t-inverse-limit-finite-dimensional-spaces-ring-functions. -/
noncomputable def funDualCurrents : CommAlgCat.{u} k :=
  colimit ((dualTruncationSystem k g).rightOp ⋙ ModuleCat.polynomialFunctions k)

end LieAlgebra.FormalLoopAlgebra

namespace AlgebraicGeometry.AffineSpace

variable (k : Type u) [CommRing k] (A : Type u)

/-- The polynomial ring `k[y_{a,n}]_{a ∈ A, n ≥ N}` of `U ⊗ tᴺ k[[t]]`, `U` with coordinates `A`.
See more: Frenkel, Langlands correspondence for loop groups, §5.3.1, unnumbered, prose.
Catalogue: rt-def-ring-functions-fun-lu-loop-space. -/
abbrev loopCoordinateRing (N : ℤ) : Type u := MvPolynomial (A × Set.Ici N) k

/-- The surjection `s_{N,M}`: `y_{a,n} ↦ y_{a,n}` for `n ≥ M`, `y_{a,n} ↦ 0` for `n < M`.
See more: Frenkel, Langlands correspondence for loop groups, §5.3.1, unnumbered, prose.
Catalogue: rt-def-ring-functions-fun-lu-loop-space. -/
noncomputable def loopTruncation (N M : ℤ) :
    loopCoordinateRing k A N →ₐ[k] loopCoordinateRing k A M :=
  MvPolynomial.aeval fun y => if hy : M ≤ (y.2 : ℤ) then MvPolynomial.X (y.1, ⟨y.2, hy⟩) else 0

/-- `Fun LU = lim_{N → -∞} k[y_{a,n}]_{n ≥ N}`: the compatible families under the `s_{N,M}`.
See more: Frenkel, Langlands correspondence for loop groups, §5.3.1, unnumbered, prose.
Catalogue: rt-def-ring-functions-fun-lu-loop-space. -/
def loopFunctions : Subalgebra k (∀ N : ℤ, loopCoordinateRing k A N) where
  carrier := {x | ∀ N M : ℤ, N ≤ M → loopTruncation k A N M (x N) = x M}
  mul_mem' {a b} ha hb N M h := by simp only [Pi.mul_apply, map_mul, ha N M h, hb N M h]
  add_mem' {a b} ha hb N M h := by simp only [Pi.add_apply, map_add, ha N M h, hb N M h]
  algebraMap_mem' c N M _ := by simp only [Pi.algebraMap_apply, AlgHom.commutes]

/-- The inverse-limit topology on `Fun LU`: the kernels of the projections to the (discrete)
`k[y_{a,n}]_{n ≥ N}` form a basis of neighbourhoods of `0`.
See more: Frenkel, Langlands correspondence for loop groups, §5.3.1, unnumbered, prose.
Catalogue: rt-def-ring-functions-fun-lu-loop-space. -/
instance : TopologicalSpace (loopFunctions k A) :=
  ⨅ N : ℤ, TopologicalSpace.induced (fun x : loopFunctions k A => x.1 N) ⊥

end AlgebraicGeometry.AffineSpace
