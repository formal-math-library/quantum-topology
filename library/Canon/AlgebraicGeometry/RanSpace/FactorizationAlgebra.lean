import Canon.CategoryTheory.Monoidal.TensorCategory.Semigroup.Functor
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Ideal.Quotient.Operations

universe u

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct

namespace AlgebraicGeometry
variable (k R : Type u) [CommRing k] [CommRing R] [Algebra k R]

/-- A *flat connection along `X = Spec R`* on the `R`-algebra `A`, i.e. a `D_X`-scheme structure on
`Spec A` (affine over `X`; `A` a commutative `D_X`-algebra): vector fields `θ` lift `R`-linearly to
derivations `∇_θ` of `A` with `∇_θ r = θ r` and `∇_{[θ, η]} = [∇_θ, ∇_η]`. The `k`-structure of
`A` is a parameter compatible with `k → R → A`, so at `k = R` it is the `R`-structure itself.
This is Mathlib's morphism of Lie–Rinehart algebras `Der_k(R) → Der_k(A)` over `R → A`:
`map_smul_apply'` is `R`-linearity and `apply_lie'` is `∇_θ r = θ r`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
section 2.6.1.
Catalogue: rt-def-d-scheme. -/
abbrev FlatConnection (A : Type u) [CommRing A] [Algebra R A] [Algebra k A]
    [IsScalarTower k R A] :=
  LieRinehartAlgebra.Hom (IsScalarTower.toAlgHom k R A) (Derivation k R R) (Derivation k A A)

variable {k R}

/-- `Spec J → Spec B` (on rings `ι : B → J`, `c` the connection of `J`) is the *jet scheme*
`J(Spec B)`: every `X`-map `Spec A → Spec B` from a `D_X`-scheme `(A, c')` factors uniquely through
a horizontal `Spec A → Spec J` (so `J` is the value at `Spec B` of the right adjoint of the
forgetful functor from `D_X`-schemes to `X`-schemes).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
section 2.6.3, end, p. 29.
Catalogue: rt-con-jet-scheme-functor. -/
def FlatConnection.IsJetScheme (B : Type u) [CommRing B] [Algebra R B] {J : Type u} [CommRing J]
    [Algebra R J] [Algebra k J] [IsScalarTower k R J] (c : FlatConnection k R J)
    (ι : B →ₐ[R] J) : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra R A] [Algebra k A] [IsScalarTower k R A]
    (c' : FlatConnection k R A) (φ : B →ₐ[R] A), ∃! ψ : J →ₐ[R] A,
    (∀ θ a, ψ (c θ a) = c' θ (ψ a)) ∧ ψ.comp ι = φ

variable (k) in
/-- A *commutative unital factorization algebra* over the discrete Ran space of `P`: algebras
`A_S` (`S ⊆ P` finite), unital maps `A_S → A_T` (`S ⊆ T`), `A_∅ = k`, and
`A_S ⊗ A_T ≅ A_{S ⊔ T}` (`S ∩ T = ∅`).
See more: GLC II (Kac–Moody localization and the FLE), §B.10.2.
Catalogue: rt-con-factorization-envelope. -/
structure CommFactorizationAlgebra (P : Type u) [DecidableEq P] where
  /-- `S ↦ A_S`, with the unital maps. -/
  toFunctor : Finset P ⥤ CommAlgCat.{u} k
  /-- The unit: `A_∅` is initial, i.e. `A_∅ = k`. -/
  isInitial_empty : IsInitial (toFunctor.obj ∅)
  /-- Factorization: for disjoint `S` and `T`, `A_{S ∪ T}` is the coproduct `A_S ⊗ A_T` via the
  unital maps. -/
  factorization (S T : Finset P) (h : Disjoint S T) : IsColimit
    (BinaryCofan.mk (toFunctor.map (homOfLE (Finset.subset_union_left (s₂ := T))))
      (toFunctor.map (homOfLE (Finset.subset_union_right (s₁ := S)))))

namespace CommFactorizationAlgebra
variable {P : Type u} [DecidableEq P]

/-- Morphisms of commutative factorization algebras: natural transformations `A_S → B_S` of the
underlying functors (compatible with the unital and hence the factorization maps).
See more: GLC II (Kac–Moody localization and the FLE), §B.10.2.
Catalogue: rt-con-factorization-envelope. -/
instance : Category.{u} (CommFactorizationAlgebra k P) where
  Hom A B := A.toFunctor ⟶ B.toFunctor
  id A := 𝟙 A.toFunctor
  comp f g := f ≫ g
  id_comp f := Category.id_comp (obj := Finset P ⥤ CommAlgCat.{u} k) f
  comp_id f := Category.comp_id (obj := Finset P ⥤ CommAlgCat.{u} k) f
  assoc f g h := Category.assoc (obj := Finset P ⥤ CommAlgCat.{u} k) f g h

variable (k P) in
/-- Restriction along `X → Ran`, `x ↦ {x}`, as a functor: `A ↦ (A_{x})_{x ∈ P}`.
See more: GLC II (Kac–Moody localization and the FLE), §B.10.2.
Catalogue: rt-con-factorization-envelope. -/
def restrict : CommFactorizationAlgebra k P ⥤ (P → CommAlgCat.{u} k) where
  obj A x := A.toFunctor.obj {x}
  map f x := NatTrans.app f {x}

end CommFactorizationAlgebra

/-- The *factorization envelope* `Fact(A)` of a family of commutative algebras `A_x` (`x ∈ P`):
`Fact(A)_S = ⨂_{x ∈ S} A_x`, the coproduct; restricting back to points recovers `A`.
See more: GLC II (Kac–Moody localization and the FLE), §B.10.2.
Catalogue: rt-con-factorization-envelope. -/
noncomputable def factorizationEnvelopeObj {P : Type u} [DecidableEq P]
    (A : P → CommAlgCat.{u} k) : CommFactorizationAlgebra k P where
  toFunctor :=
    { obj S := ∐ fun x : S => A x
      map {S T} f := Sigma.desc (f := fun x : ↥S => A x) fun x =>
        Sigma.ι (fun y : ↥T => A y) ⟨x, leOfHom f x.2⟩
      map_id S := Sigma.hom_ext _ _ fun x => by simp only [SetLike.eta, colimit.ι_desc,
          Cofan.mk_pt, Cofan.mk_ι_app, Category.comp_id]
      map_comp f g := Sigma.hom_ext _ _ fun x => by simp only [colimit.ι_desc, Cofan.mk_pt,
          Cofan.mk_ι_app, colimit.ι_desc_assoc, Discrete.functor_obj_eq_as] }
  isInitial_empty := IsInitial.ofUniqueHom
    (fun _ => Sigma.desc fun x => (Finset.notMem_empty _ x.2).elim) fun _ _ =>
      Sigma.hom_ext _ _ fun x => (Finset.notMem_empty _ x.2).elim
  factorization S T h := BinaryCofan.isColimitMk
    (fun s => Sigma.desc (f := fun y : ↥(S ∪ T) => A y) fun y => if hy : (y : P) ∈ S then
      Sigma.ι (fun x : ↥S => A x) ⟨y, hy⟩ ≫ s.inl else Sigma.ι (fun x : ↥T => A x)
        ⟨y, (Finset.mem_union.1 y.2).resolve_left hy⟩ ≫ s.inr)
    (fun s => Sigma.hom_ext _ _ fun x => by simp only [colimit.ι_desc_assoc,
        Discrete.functor_obj_eq_as, Cofan.mk_pt, Cofan.mk_ι_app, colimit.ι_desc, x.2, ↓reduceDIte,
        Finset.coe_union, Set.subset_union_left, Set.coe_inclusion, SetLike.eta])
    (fun s => Sigma.hom_ext _ _ fun x => by simp only [colimit.ι_desc_assoc,
        Discrete.functor_obj_eq_as, Cofan.mk_pt, Cofan.mk_ι_app, colimit.ι_desc,
        Finset.disjoint_right.1 h x.2, ↓reduceDIte, Finset.coe_union, Set.subset_union_right,
        Set.coe_inclusion, SetLike.eta])
    fun s m hl hr => Sigma.hom_ext (f := fun y : ↥(S ∪ T) => A y) _ _ fun y => by
      simp only [← hl, colimit.ι_desc_assoc, Discrete.functor_obj_eq_as, Cofan.mk_pt,
          Cofan.mk_ι_app, SetLike.eta, ← hr, dite_eq_ite, ite_self, colimit.ι_desc]

variable (k) in
/-- The *factorization envelope* as a functor `A ↦ Fact(A)` from families of commutative algebras
to commutative factorization algebras, `Fact(f)_S = ⨂_{x ∈ S} f_x`; it is a right inverse of
`CommFactorizationAlgebra.restrict`.
See more: GLC II (Kac–Moody localization and the FLE), §B.10.2.
Catalogue: rt-con-factorization-envelope. -/
noncomputable def factorizationEnvelope (P : Type u) [DecidableEq P] :
    (P → CommAlgCat.{u} k) ⥤ CommFactorizationAlgebra k P where
  obj := factorizationEnvelopeObj
  map {A B} f :=
    ({ app S := Limits.Sigma.map fun x : ↥S => f x
       naturality S T g := Sigma.hom_ext _ _ fun x => by simp only [factorizationEnvelopeObj,
           homOfLE_leOfHom, colimit.ι_desc_assoc, Discrete.functor_obj_eq_as, Cofan.mk_pt,
           Cofan.mk_ι_app, Sigma.ι_map, Sigma.ι_map_assoc, colimit.ι_desc] } :
      (factorizationEnvelopeObj A).toFunctor ⟶ (factorizationEnvelopeObj B).toFunctor)
  map_id A := NatTrans.ext (funext fun S => Sigma.hom_ext _ _ fun x => by
    simp only [CategoryTheory.Pi.id_apply, Sigma.map_id]; rfl)
  map_comp f g := NatTrans.ext (funext fun S => Sigma.hom_ext _ _ fun x => by
    simp only [Pi.comp_apply]; erw [NatTrans.comp_app]
    erw [Sigma.ι_map, Sigma.ι_map_assoc]; dsimp only
    erw [Sigma.ι_map]; rw [Category.assoc]; rfl)

variable (k) in
/-- A commutative factorization algebra over the discrete Ran space of `P` in `Rep(G)^{⊗ Ran}`:
`G^S` acts on `A_S` by algebra automorphisms, naturally in `S`. Naturality along `S, T ⊆ S ∪ T`
makes the action on `A_{S ∪ T} = A_S ⊗ A_T` the product of the two actions (compatibility with
the factorization maps), and along `∅ ⊆ S` with the unit.
See more: GLC II (Kac–Moody localization and the FLE), §E.9.2.
Catalogue: rt-def-regular-representation-r-h-commutative-factorization-algebra. -/
structure EquivariantCommFactorizationAlgebra (G : Type u) [Group G] (P : Type u) [DecidableEq P]
    extends CommFactorizationAlgebra k P where
  /-- The action of `G^S` on `A_S` by algebra automorphisms. -/
  act (S : Finset P) : (S → G) →* Aut (toFunctor.obj S)
  act_naturality {S T : Finset P} (h : S ⊆ T) (g : T → G) :
    toFunctor.map (homOfLE h) ≫ (act T g).hom =
      (act S fun x => g ⟨x, h x.2⟩).hom ≫ toFunctor.map (homOfLE h)

end AlgebraicGeometry

namespace Representation
variable (k H : Type u) [CommRing k] [Group H]

/-- The *regular representation* `R_H = (H → k)` (all `k`-valued functions) of `H × H` for an
abstract group `H`; it is `O(H)` only for `H` finite, as a constant group;
`((g₁, g₂) · f)(x) = f(g₁⁻¹ x g₂)`.
See more: GLC II (Kac–Moody localization and the FLE), §E.9.2.
Catalogue: rt-def-regular-representation-r-h-commutative-factorization-algebra. -/
def regularBimodule : Representation k (H × H) (H → k) where
  toFun g := LinearMap.funLeft k k fun x => g.1⁻¹ * x * g.2
  map_one' := by ext; simp only [Prod.fst_one, inv_one, one_mul, Prod.snd_one, mul_one,
      LinearMap.funLeft_apply, Module.End.one_apply]
  map_mul' g g' := by ext; simp only [Prod.fst_mul, mul_inv_rev, mul_assoc, Prod.snd_mul,
      LinearMap.funLeft_apply, Module.End.mul_apply]

/-- `H × H` acts on the commutative algebra `H → k` (`O(H)` when `H` is finite) by algebra
automorphisms through
`regularBimodule` (`f ↦ f(g₁⁻¹ · g₂)` preserves products).
See more: GLC II (Kac–Moody localization and the FLE), §E.9.2.
Catalogue: rt-def-regular-representation-r-h-commutative-factorization-algebra. -/
def regularAlgAut : H × H →* ((H → k) ≃ₐ[k] (H → k)) where
  toFun g := AlgEquiv.ofLinearEquiv (LinearEquiv.ofLinearMap (regularBimodule k H g)
      (regularBimodule k H g⁻¹)
      (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl)
      (by rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl))
    rfl fun _ _ => rfl
  map_one' := AlgEquiv.ext fun f => LinearMap.congr_fun (map_one (regularBimodule k H)) f
  map_mul' g g' := AlgEquiv.ext fun f => LinearMap.congr_fun (map_mul (regularBimodule k H) g g') f

/-- `R_H` as a commutative factorization algebra in Rep(H)⊗Rep(H) over the Ran space of `P`: the
envelope of the constant family `H → k`, with `(H × H)^S` acting on the fibre `⨂_{x ∈ S} O(H)`
factorwise by `regularAlgAut`. No finiteness of `H` is assumed; `H → k` is `O(H)` only for `H`
finite.
See more: GLC II (Kac–Moody localization and the FLE), §E.9.2.
Catalogue: rt-def-regular-representation-r-h-commutative-factorization-algebra. -/
noncomputable def regularFactorizationAlgebra (P : Type u) [DecidableEq P] :
    AlgebraicGeometry.EquivariantCommFactorizationAlgebra k (H × H) P where
  toCommFactorizationAlgebra :=
    AlgebraicGeometry.factorizationEnvelopeObj fun _ => CommAlgCat.of k (H → k)
  act S :=
    { toFun g := Sigma.mapIso fun x : ↥S => CommAlgCat.isoMk (regularAlgAut k H (g x))
      map_one' := Iso.ext (Sigma.hom_ext _ _ fun x => by
        simp only [_root_.Pi.one_apply, map_one, Sigma.ι_mapIso_hom, CommAlgCat.isoMk_hom]; rfl)
      map_mul' g g' := Iso.ext (show _ = (Sigma.mapIso fun x : ↥S =>
          CommAlgCat.isoMk (regularAlgAut k H (g' x))).hom ≫ (Sigma.mapIso fun x : ↥S =>
          CommAlgCat.isoMk (regularAlgAut k H (g x))).hom from
        Sigma.hom_ext _ _ fun x => by simp only [Pi.mul_apply, map_mul, Sigma.ι_mapIso_hom,
            CommAlgCat.isoMk_hom, Sigma.ι_mapIso_hom_assoc]; rfl) }
  act_naturality {S T} h g := Sigma.hom_ext _ _ fun x => by
    change Sigma.ι (fun _ : ↥S => CommAlgCat.of k (H → k)) x ≫
        Sigma.desc (fun y : ↥S => Sigma.ι (fun _ : ↥T => CommAlgCat.of k (H → k)) ⟨y, h y.2⟩) ≫
        (Sigma.mapIso fun y : ↥T => CommAlgCat.isoMk (regularAlgAut k H (g y))).hom =
      Sigma.ι (fun _ : ↥S => CommAlgCat.of k (H → k)) x ≫ (Sigma.mapIso fun y : ↥S =>
        CommAlgCat.isoMk (regularAlgAut k H (g ⟨y, h y.2⟩))).hom ≫
        Sigma.desc (fun y : ↥S => Sigma.ι (fun _ : ↥T => CommAlgCat.of k (H → k)) ⟨y, h y.2⟩)
    simp only [colimit.ι_desc_assoc, Discrete.functor_obj_eq_as, Cofan.mk_pt, Cofan.mk_ι_app,
        Sigma.ι_mapIso_hom, CommAlgCat.isoMk_hom, Sigma.ι_mapIso_hom_assoc, colimit.ι_desc]

variable {k H} {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The middle copy of `H` acting on `V ⊗ W` for `V, W ∈ Rep(H) ⊗ Rep(H)`: on the right factor of
`V` and the left factor of `W`.
See more: GLC II (Kac–Moody localization and the FLE), §E.9.6.
Catalogue: rt-con-convolution-monoidal-structure-rep-rep-induced-monoidal-stru. -/
noncomputable def convolutionMiddle (ρV : Representation k (H × H) V)
    (ρW : Representation k (H × H) W) : Representation k H (V ⊗[k] W) :=
  tprod (ρV.comp (MonoidHom.inr H H)) (ρW.comp (MonoidHom.inl H H))

/-- The *convolution* `V ⋆ W = (V ⊗ W)^H` in Rep(H)⊗Rep(H) (invariants of the middle `H`), with
`H × H` acting on the left factor of `V` and the right factor of `W`; its unit is `R_H`.
See more: GLC II (Kac–Moody localization and the FLE), §E.9.6.
Catalogue: rt-con-convolution-monoidal-structure-rep-rep-induced-monoidal-stru. -/
noncomputable def convolution (ρV : Representation k (H × H) V) (ρW : Representation k (H × H) W) :
    Representation k (H × H) (convolutionMiddle ρV ρW).invariants :=
  let σ := tprod (ρV.comp ((MonoidHom.inl H H).comp (MonoidHom.fst H H)))
    (ρW.comp ((MonoidHom.inr H H).comp (MonoidHom.snd H H)))
  have comm (g : H × H) (h : H) (x : V ⊗[k] W) :
      convolutionMiddle ρV ρW h (σ g x) = σ g (convolutionMiddle ρV ρW h x) := by
    have hV : ρV (1, h) * ρV (g.1, 1) = ρV (g.1, 1) * ρV (1, h) := by simp only [← map_mul,
        Prod.mk_mul_mk, one_mul, mul_one]
    have hW : ρW (h, 1) * ρW (1, g.2) = ρW (1, g.2) * ρW (h, 1) := by simp only [← map_mul,
        Prod.mk_mul_mk, mul_one, one_mul]
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul v w => simpa only [convolutionMiddle, tprod_apply, MonoidHom.coe_comp,
        Function.comp_apply, MonoidHom.inr_apply, MonoidHom.inl_apply, MonoidHom.coe_fst,
        MonoidHom.coe_snd, TensorProduct.map_tmul, Module.End.mul_apply, σ] using
        congr_arg₂ (· ⊗ₜ[k] ·) (LinearMap.congr_fun hV v) (LinearMap.congr_fun hW w)
    | add x y hx hy => simp only [map_add, hx, hy]
  { toFun g := (σ g).restrict fun v hv h => (comm g h v).trans
      (congrArg (σ g) ((mem_invariants _ v).1 hv h))
    map_one' := LinearMap.ext fun v => Subtype.ext (by simp only [map_one,
        LinearMap.coe_restrict_apply, Module.End.one_apply])
    map_mul' g g' := LinearMap.ext fun v => Subtype.ext (by simp only [map_mul,
        LinearMap.coe_restrict_apply, Module.End.mul_apply]; rfl) }

variable {V' W' : Type u} [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']

/-- The convolution `f ⋆ g` of maps of representations of `H × H`: `f ⊗ g` on the invariants.
See more: GLC II (Kac–Moody localization and the FLE), §E.9.6.
Catalogue: rt-con-convolution-monoidal-structure-rep-rep-induced-monoidal-stru. -/
noncomputable def convolutionMap {ρV : Representation k (H × H) V}
    {ρV' : Representation k (H × H) V'} {ρW : Representation k (H × H) W}
    {ρW' : Representation k (H × H) W'} (f : IntertwiningMap ρV ρV')
    (g : IntertwiningMap ρW ρW') : IntertwiningMap (convolution ρV ρW) (convolution ρV' ρW') :=
  have comm (a b : H × H) (x : V ⊗[k] W) : TensorProduct.map f.toLinearMap g.toLinearMap
      (TensorProduct.map (ρV a) (ρW b) x) =
      TensorProduct.map (ρV' a) (ρW' b) (TensorProduct.map f.toLinearMap g.toLinearMap x) := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
      ← TensorProduct.map_comp, f.isIntertwining', g.isIntertwining']
  { toLinearMap := (TensorProduct.map f.toLinearMap g.toLinearMap).restrict fun x hx =>
      (mem_invariants _ _).2 fun h => (comm (1, h) (h, 1) x).symm.trans
        (congrArg _ ((mem_invariants _ x).1 hx h))
    isIntertwining' a := LinearMap.ext fun x => Subtype.ext (comm (a.1, 1) (1, a.2) x) }

variable (k H) in
/-- The *convolution bifunctor* `(V, W) ↦ V ⋆ W` on Rep(H)⊗Rep(H) = Rep(H × H).
See more: GLC II (Kac–Moody localization and the FLE), §E.9.6.
Catalogue: rt-con-convolution-monoidal-structure-rep-rep-induced-monoidal-stru. -/
noncomputable def convolutionFunctor :
    Rep.{u} k (H × H) ⥤ Rep.{u} k (H × H) ⥤ Rep.{u} k (H × H) :=
  Functor.curry.obj
    { obj VW := Rep.of (convolution VW.1.ρ VW.2.ρ)
      map fg := Rep.ofHom (convolutionMap fg.1.hom fg.2.hom)
      map_id VW := Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun x => Subtype.ext (by
        simp only [convolutionMap, prod_id_fst, Rep.hom_id, IntertwiningMap.toLinearMap_id,
            prod_id_snd, TensorProduct.map_id, ConcreteCategory.hom_ofHom,
            LinearMap.coe_restrict_apply, LinearMap.id_coe, id_eq])))
      map_comp f g := Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun x => Subtype.ext (by
        simp only [convolutionMap, prod_comp, Rep.hom_comp, IntertwiningMap.comp_toLinearMap,
            ConcreteCategory.hom_ofHom, LinearMap.coe_restrict_apply, LinearMap.coe_comp,
            Function.comp_apply, TensorProduct.map_map]))) }

/-- The *left unitor* `R_H ⋆ W ≅ W` of convolution (`H` finite): `t ↦ (ev₁ ⊗ 1) t`, inverse
`w ↦ ∑ₓ δₓ ⊗ (x⁻¹, 1) · w`.
See more: GLC II (Kac–Moody localization and the FLE), §E.9.6.
Catalogue: rt-con-convolution-monoidal-structure-rep-rep-induced-monoidal-stru. -/
noncomputable def convolutionLeftUnitor [Finite H] (W : Rep.{u} k (H × H)) :
    ((convolutionFunctor k H).obj (Rep.of (regularBimodule k H))).obj W ≅ W := by
  classical
  letI := Fintype.ofFinite H
  have hone : W.ρ (1, 1) = 1 := by rw [← Prod.one_eq_mk, map_one]
  let ev (x : H) : (H → k) ⊗[k] W →ₗ[k] W :=
    TensorProduct.lift ((LinearMap.lsmul k W).comp (LinearMap.proj x))
  have ev_tmul (x : H) (f : H → k) (w : W) : ev x (f ⊗ₜ w) = f x • w := by simp only
      [TensorProduct.lift.tmul, LinearMap.coe_comp, LinearMap.coe_proj, Function.comp_apply,
      Function.eval, LinearMap.lsmul_apply, ev]
  let s : W →ₗ[k] (H → k) ⊗[k] W :=
    ∑ x, (TensorProduct.mk k (H → k) W (Pi.single x 1)).comp (W.ρ (x⁻¹, 1))
  have hδ (h x : H) : regularBimodule k H (1, h) (Pi.single x 1) = Pi.single (x * h⁻¹) 1 := by
    ext y
    simp only [regularBimodule, MonoidHom.coe_mk, OneHom.coe_mk, inv_one, one_mul,
        LinearMap.funLeft_apply, Pi.single_apply, eq_mul_inv_iff_mul_eq]
  have hs (w : W) : s w ∈ (convolutionMiddle (regularBimodule k H) W.ρ).invariants := fun h => by
    simp only [s, LinearMap.sum_apply, LinearMap.comp_apply, TensorProduct.mk_apply, map_sum]
    refine Fintype.sum_equiv (Equiv.mulRight h⁻¹) _ _ fun x => ?_
    change TensorProduct.map (regularBimodule k H (1, h)) (W.ρ (h, 1)) _ = _
    rw [TensorProduct.map_tmul, hδ, ← Module.End.mul_apply, ← map_mul]
    simp only [Prod.mk_mul_mk, mul_one, Equiv.coe_mulRight, mul_inv_rev, inv_inv]
  have hev (x : H) (t : (H → k) ⊗[k] W)
      (ht : t ∈ (convolutionMiddle (regularBimodule k H) W.ρ).invariants) :
      ev x t = W.ρ (x⁻¹, 1) (ev 1 t) := by
    have h1 : ev 1 ∘ₗ convolutionMiddle (regularBimodule k H) W.ρ x = W.ρ (x, 1) ∘ₗ ev x :=
      TensorProduct.ext' fun f w => by simp only [convolutionMiddle, regularBimodule, tprod_apply,
          MonoidHom.coe_comp, MonoidHom.coe_mk, OneHom.coe_mk, Function.comp_apply,
          MonoidHom.inr_apply, inv_one, one_mul, MonoidHom.inl_apply, LinearMap.coe_comp,
          TensorProduct.map_tmul, ev_tmul, LinearMap.funLeft_apply, map_smul]
    have h2 := LinearMap.congr_fun h1 t
    rw [LinearMap.comp_apply, (mem_invariants _ t).1 ht x] at h2
    rw [h2, LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul]
    simp only [Prod.mk_mul_mk, inv_mul_cancel, mul_one, hone, Module.End.one_apply]
  have hexp (t : (H → k) ⊗[k] W) : ∑ x, Pi.single x 1 ⊗ₜ[k] ev x t = t := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.tmul_zero, Finset.sum_const_zero]
    | tmul f w =>
      simp only [ev_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul]
      congr 1
      exact (Finset.univ_sum_single f ▸ Finset.sum_congr rfl fun x _ => by ext y; simp only
          [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero])
    | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hx, hy]
  refine Rep.mkIso (Representation.Equiv.mk (LinearEquiv.ofLinearMap
    (ev 1 ∘ₗ Submodule.subtype _) (LinearMap.codRestrict _ s hs) ?_ ?_) ?_)
  · refine LinearMap.ext fun w => ?_
    simp only [LinearMap.coe_comp, Submodule.coe_subtype, Function.comp_apply,
        LinearMap.codRestrict_apply, LinearMap.coe_sum, Finset.sum_apply, TensorProduct.mk_apply,
        map_sum, ev_tmul, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, inv_one, hone, Module.End.one_apply, LinearMap.id_coe, id_eq,
        s]
  · refine LinearMap.ext fun t => Subtype.ext ?_
    simp only [LinearMap.comp_apply, LinearMap.codRestrict_apply, Submodule.subtype_apply,
      LinearMap.id_apply, s, LinearMap.sum_apply, TensorProduct.mk_apply]
    conv_rhs => rw [← hexp t.1]
    exact Finset.sum_congr rfl fun x _ => by rw [hev x t.1 t.2]
  · intro g
    refine LinearMap.ext fun t => ?_
    have h1 : ev 1 ∘ₗ TensorProduct.map (regularBimodule k H (g.1, 1)) (W.ρ (1, g.2)) =
        W.ρ (1, g.2) ∘ₗ ev g.1⁻¹ :=
      TensorProduct.ext' fun f w => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul, ev_tmul, ev_tmul,
          map_smul]
        simp only [regularBimodule, MonoidHom.coe_mk, OneHom.coe_mk, mul_one,
            LinearMap.funLeft_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_ofLinearMap,
      Submodule.subtype_apply]
    rw [show ((convolution (regularBimodule k H) W.ρ g t : (H → k) ⊗[k] W)) =
      TensorProduct.map (regularBimodule k H (g.1, 1)) (W.ρ (1, g.2)) t.1 from rfl,
      ← LinearMap.comp_apply, h1, LinearMap.comp_apply, hev _ t.1 t.2, inv_inv]
    simp only [← Module.End.mul_apply, ← map_mul, Prod.mk_mul_mk, one_mul, mul_one, Prod.mk.eta]

/-- The *right unitor* `W ⋆ R_H ≅ W` of convolution (`H` finite): `t ↦ (1 ⊗ ev₁) t`, inverse
`w ↦ ∑ₓ (1, x) · w ⊗ δₓ`.
See more: GLC II (Kac–Moody localization and the FLE), §E.9.6.
Catalogue: rt-con-convolution-monoidal-structure-rep-rep-induced-monoidal-stru. -/
noncomputable def convolutionRightUnitor [Finite H] (W : Rep.{u} k (H × H)) :
    ((convolutionFunctor k H).obj W).obj (Rep.of (regularBimodule k H)) ≅ W := by
  classical
  letI := Fintype.ofFinite H
  have hone : W.ρ (1, 1) = 1 := by rw [← Prod.one_eq_mk, map_one]
  let ev (x : H) : W ⊗[k] (H → k) →ₗ[k] W :=
    TensorProduct.lift ((LinearMap.lsmul k W).comp (LinearMap.proj x)).flip
  have ev_tmul (x : H) (w : W) (f : H → k) : ev x (w ⊗ₜ f) = f x • w := by simp only
      [TensorProduct.lift.tmul, LinearMap.flip_apply, LinearMap.coe_comp, LinearMap.coe_proj,
      Function.comp_apply, Function.eval, LinearMap.lsmul_apply, ev]
  let s : W →ₗ[k] W ⊗[k] (H → k) :=
    ∑ x, (TensorProduct.mk k W (H → k)).flip (Pi.single x 1) ∘ₗ W.ρ (1, x)
  have hδ (h x : H) : regularBimodule k H (h, 1) (Pi.single x 1) = Pi.single (h * x) 1 := by
    ext y
    simp only [regularBimodule, MonoidHom.coe_mk, OneHom.coe_mk, mul_one, LinearMap.funLeft_apply,
        Pi.single_apply, inv_mul_eq_iff_eq_mul]
  have hs (w : W) : s w ∈ (convolutionMiddle W.ρ (regularBimodule k H)).invariants := fun h => by
    simp only [s, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      TensorProduct.mk_apply, map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun x => ?_
    change TensorProduct.map (W.ρ (1, h)) (regularBimodule k H (h, 1)) _ = _
    rw [TensorProduct.map_tmul, hδ, ← Module.End.mul_apply, ← map_mul]
    simp only [Prod.mk_mul_mk, mul_one, Equiv.coe_mulLeft]
  have hev (x : H) (t : W ⊗[k] (H → k))
      (ht : t ∈ (convolutionMiddle W.ρ (regularBimodule k H)).invariants) :
      ev x t = W.ρ (1, x) (ev 1 t) := by
    have h1 : ev 1 ∘ₗ convolutionMiddle W.ρ (regularBimodule k H) x⁻¹ = W.ρ (1, x⁻¹) ∘ₗ ev x :=
      TensorProduct.ext' fun w f => by simp only [convolutionMiddle, regularBimodule, tprod_apply,
          MonoidHom.coe_comp, Function.comp_apply, MonoidHom.inr_apply, MonoidHom.coe_mk,
          OneHom.coe_mk, MonoidHom.inl_apply, inv_inv, mul_one, LinearMap.coe_comp,
          TensorProduct.map_tmul, ev_tmul, LinearMap.funLeft_apply, map_smul]
    have h2 := LinearMap.congr_fun h1 t
    rw [LinearMap.comp_apply, (mem_invariants _ t).1 ht x⁻¹] at h2
    rw [h2, LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul]
    simp only [Prod.mk_mul_mk, mul_one, mul_inv_cancel, hone, Module.End.one_apply]
  have hexp (t : W ⊗[k] (H → k)) : ∑ x, ev x t ⊗ₜ[k] Pi.single x 1 = t := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.zero_tmul, Finset.sum_const_zero]
    | tmul w f =>
      simp only [ev_tmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum]
      congr 1
      exact (Finset.univ_sum_single f ▸ Finset.sum_congr rfl fun x _ => by ext y; simp only
          [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero])
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hx, hy]
  refine Rep.mkIso (Representation.Equiv.mk (LinearEquiv.ofLinearMap
    (ev 1 ∘ₗ Submodule.subtype _) (LinearMap.codRestrict _ s hs) ?_ ?_) ?_)
  · refine LinearMap.ext fun w => ?_
    simp only [LinearMap.coe_comp, Submodule.coe_subtype, Function.comp_apply,
        LinearMap.codRestrict_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.flip_apply,
        TensorProduct.mk_apply, map_sum, ev_tmul, Pi.single_apply, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hone, Module.End.one_apply,
        LinearMap.id_coe, id_eq, s]
  · refine LinearMap.ext fun t => Subtype.ext ?_
    simp only [LinearMap.comp_apply, LinearMap.codRestrict_apply, Submodule.subtype_apply,
      LinearMap.id_apply, s, LinearMap.sum_apply, LinearMap.flip_apply,
      TensorProduct.mk_apply]
    conv_rhs => rw [← hexp t.1]
    exact Finset.sum_congr rfl fun x _ => by rw [hev x t.1 t.2]
  · intro g
    refine LinearMap.ext fun t => ?_
    have h1 : ev 1 ∘ₗ TensorProduct.map (W.ρ (g.1, 1)) (regularBimodule k H (1, g.2)) =
        W.ρ (g.1, 1) ∘ₗ ev g.2 :=
      TensorProduct.ext' fun w f => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul, ev_tmul, ev_tmul,
          map_smul]
        simp only [regularBimodule, MonoidHom.coe_mk, OneHom.coe_mk, inv_one, one_mul,
            LinearMap.funLeft_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_ofLinearMap,
      Submodule.subtype_apply]
    rw [show ((convolution W.ρ (regularBimodule k H) g t : W ⊗[k] (H → k))) =
      TensorProduct.map (W.ρ (g.1, 1)) (regularBimodule k H (1, g.2)) t.1 from rfl,
      ← LinearMap.comp_apply, h1, LinearMap.comp_apply, hev _ t.1 t.2]
    simp only [← Module.End.mul_apply, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul, Prod.mk.eta]

/-- The component `(U ⋆ V) ⋆ W ≅ U ⋆ (V ⋆ W)` of the associator of convolution (`H` finite, `|H|`
invertible in `k`): both sides sit in `U ⊗ V ⊗ W` as the vectors fixed by the two middle copies of
`H`; `t ↦ (1 ⊗ e_{V,W}) t` with inverse `t ↦ (e_{U,V} ⊗ 1) t`, `e` the averaging projections onto
invariants.
See more: GLC II (Kac–Moody localization and the FLE), §E.9.6.
Catalogue: rt-con-convolution-monoidal-structure-rep-rep-induced-monoidal-stru. -/
noncomputable def convolutionAssociatorIso [Fintype H] [Invertible (Fintype.card H : k)]
    (U V W : Rep.{u} k (H × H)) :
    (((bifunctorComp₁₂ (convolutionFunctor k H) (convolutionFunctor k H)).obj U).obj V).obj W ≅
      (((bifunctorComp₂₃ (convolutionFunctor k H) (convolutionFunctor k H)).obj U).obj V).obj
        W := by
  have hone (U : Rep.{u} k (H × H)) : U.ρ (1, 1) = LinearMap.id := by
    rw [← Prod.one_eq_mk, map_one]; rfl
  have hLR (U : Rep.{u} k (H × H)) (a b : H) :
      U.ρ (a, 1) ∘ₗ U.ρ (1, b) = U.ρ (1, b) ∘ₗ U.ρ (a, 1) := by
    rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul, Prod.mk_mul_mk,
      Prod.mk_mul_mk, one_mul, mul_one, one_mul, mul_one]
  have avg (V W : Rep.{u} k (H × H)) (g : H × H) (y : V ⊗[k] W) :
      averageMap (convolutionMiddle V.ρ W.ρ) (TensorProduct.map (V.ρ (g.1, 1)) (W.ρ (1, g.2)) y) =
        TensorProduct.map (V.ρ (g.1, 1)) (W.ρ (1, g.2))
          (averageMap (convolutionMiddle V.ρ W.ρ) y) := by
    simp only [averageMap, GroupAlgebra.average, map_smul, map_sum, asAlgebraHom_of,
      LinearMap.smul_apply, LinearMap.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    change TensorProduct.map (V.ρ (1, h)) (W.ρ (h, 1)) (TensorProduct.map (V.ρ (g.1, 1))
        (W.ρ (1, g.2)) y) =
      TensorProduct.map (V.ρ (g.1, 1)) (W.ρ (1, g.2))
        (TensorProduct.map (V.ρ (1, h)) (W.ρ (h, 1)) y)
    rw [TensorProduct.map_map, TensorProduct.map_map, hLR V g.1 h, hLR W h g.2]
  let π (V W : Rep.{u} k (H × H)) : V ⊗[k] W →ₗ[k] (convolutionMiddle V.ρ W.ρ).invariants :=
    LinearMap.codRestrict _ (averageMap (convolutionMiddle V.ρ W.ρ)) (averageMap_invariant _)
  have hπι (V W : Rep.{u} k (H × H)) :
      π V W ∘ₗ (convolutionMiddle V.ρ W.ρ).invariants.subtype = LinearMap.id :=
    LinearMap.ext fun x => Subtype.ext (averageMap_id _ _ x.2)
  have hιπ (V W : Rep.{u} k (H × H)) :
      (convolutionMiddle V.ρ W.ρ).invariants.subtype ∘ₗ π V W =
        averageMap (convolutionMiddle V.ρ W.ρ) := rfl
  have hπσ (V W : Rep.{u} k (H × H)) (g : H × H) (y : V ⊗[k] W) :
      π V W (TensorProduct.map (V.ρ (g.1, 1)) (W.ρ (1, g.2)) y) =
        convolution V.ρ W.ρ g (π V W y) :=
    Subtype.ext (avg V W g y)
  let F₀ : (convolutionMiddle U.ρ V.ρ).invariants ⊗[k] W →ₗ[k]
      U ⊗[k] (convolutionMiddle V.ρ W.ρ).invariants :=
    TensorProduct.map LinearMap.id (π V W) ∘ₗ (_root_.TensorProduct.assoc k U V W).toLinearMap ∘ₗ
      TensorProduct.map (Submodule.subtype _) LinearMap.id
  let G₀ : U ⊗[k] (convolutionMiddle V.ρ W.ρ).invariants →ₗ[k]
      (convolutionMiddle U.ρ V.ρ).invariants ⊗[k] W :=
    TensorProduct.map (π U V) LinearMap.id ∘ₗ
      (_root_.TensorProduct.assoc k U V W).symm.toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id (Submodule.subtype _)
  have hF (x : (convolutionMiddle U.ρ V.ρ).invariants ⊗[k] W) :
      F₀ x ∈ (convolutionMiddle U.ρ (convolution V.ρ W.ρ)).invariants := fun h => by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a w =>
      change TensorProduct.map (U.ρ (1, h)) (convolution V.ρ W.ρ (h, 1))
          (TensorProduct.map LinearMap.id (π V W) (_root_.TensorProduct.assoc k U V W (a.1 ⊗ₜ w))) =
        TensorProduct.map LinearMap.id (π V W) (_root_.TensorProduct.assoc k U V W (a.1 ⊗ₜ w))
      conv_rhs => rw [← a.2 h]
      generalize a.1 = y
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.zero_tmul]
      | add y z hy hz => simp only [map_add, TensorProduct.add_tmul, hy, hz]
      | tmul u v =>
        change TensorProduct.map (U.ρ (1, h)) (convolution V.ρ W.ρ (h, 1))
            (TensorProduct.map LinearMap.id (π V W) (u ⊗ₜ (v ⊗ₜ w))) =
          TensorProduct.map LinearMap.id (π V W) (U.ρ (1, h) u ⊗ₜ (V.ρ (h, 1) v ⊗ₜ w))
        rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
          LinearMap.id_apply, LinearMap.id_apply, ← hπσ, TensorProduct.map_tmul, hone]
        rfl
  have hG (y : U ⊗[k] (convolutionMiddle V.ρ W.ρ).invariants) :
      G₀ y ∈ (convolutionMiddle (convolution U.ρ V.ρ) W.ρ).invariants := fun h => by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul u b =>
      change TensorProduct.map (convolution U.ρ V.ρ (1, h)) (W.ρ (h, 1))
          (TensorProduct.map (π U V) LinearMap.id
            ((_root_.TensorProduct.assoc k U V W).symm (u ⊗ₜ b.1))) =
        TensorProduct.map (π U V) LinearMap.id
          ((_root_.TensorProduct.assoc k U V W).symm (u ⊗ₜ b.1))
      conv_rhs => rw [← b.2 h]
      generalize b.1 = y
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.tmul_zero]
      | add y z hy hz => simp only [map_add, TensorProduct.tmul_add, hy, hz]
      | tmul v w =>
        change TensorProduct.map (convolution U.ρ V.ρ (1, h)) (W.ρ (h, 1))
            (TensorProduct.map (π U V) LinearMap.id ((u ⊗ₜ v) ⊗ₜ w)) =
          TensorProduct.map (π U V) LinearMap.id ((u ⊗ₜ V.ρ (1, h) v) ⊗ₜ W.ρ (h, 1) w)
        rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
          LinearMap.id_apply, LinearMap.id_apply, ← hπσ, TensorProduct.map_tmul, hone]
        rfl
  have hGF (x : (convolutionMiddle U.ρ V.ρ).invariants ⊗[k] W)
      (hx : x ∈ (convolutionMiddle (convolution U.ρ V.ρ) W.ρ).invariants) : G₀ (F₀ x) = x := by
    have key : (_root_.TensorProduct.assoc k U V W).symm (TensorProduct.map LinearMap.id
        (averageMap (convolutionMiddle V.ρ W.ρ)) (_root_.TensorProduct.assoc k U V W
          (TensorProduct.map (Submodule.subtype _) LinearMap.id x))) =
        TensorProduct.map (Submodule.subtype _) LinearMap.id x := by
      have hz (h : H) : TensorProduct.map (TensorProduct.map LinearMap.id (V.ρ (1, h))) (W.ρ (h, 1))
          (TensorProduct.map (Submodule.subtype _) LinearMap.id x) =
          TensorProduct.map (Submodule.subtype _) LinearMap.id x := by
        conv_rhs => rw [← hx h]
        have e1 : TensorProduct.map LinearMap.id (V.ρ (1, h)) ∘ₗ
            (convolutionMiddle U.ρ V.ρ).invariants.subtype =
            (convolutionMiddle U.ρ V.ρ).invariants.subtype ∘ₗ
              (convolution U.ρ V.ρ (1, h)) := LinearMap.ext fun a => by
          change TensorProduct.map LinearMap.id (V.ρ (1, h)) a.1 =
            TensorProduct.map (U.ρ (1, 1)) (V.ρ (1, h)) a.1
          rw [hone]
        change _ = TensorProduct.map (Submodule.subtype _) LinearMap.id
          (TensorProduct.map (convolution U.ρ V.ρ (1, h)) (W.ρ (h, 1)) x)
        rw [TensorProduct.map_map, TensorProduct.map_map, e1, LinearMap.comp_id,
          LinearMap.id_comp]
      generalize TensorProduct.map (Submodule.subtype _) LinearMap.id x = z at hz ⊢
      have hsum (s : H → V ⊗[k] W →ₗ[k] V ⊗[k] W) : TensorProduct.map (LinearMap.id (M := U))
          (∑ h, s h) = ∑ h, TensorProduct.map LinearMap.id (s h) :=
        TensorProduct.ext' fun u y => by simp only [TensorProduct.map_tmul, LinearMap.sum_apply,
          LinearMap.id_apply, TensorProduct.tmul_sum]
      simp only [averageMap, GroupAlgebra.average, map_smul, map_sum, asAlgebraHom_of,
        TensorProduct.map_smul_right, hsum, LinearMap.smul_apply, LinearMap.sum_apply]
      have hz' : ⅟(Fintype.card H : k) • ∑ _h : H, z = z := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
          invOf_mul_self, one_smul]
      conv_rhs => rw [← hz']
      congr 1
      refine Finset.sum_congr rfl fun h _ => ?_
      change (_root_.TensorProduct.assoc k U V W).symm (TensorProduct.map LinearMap.id
        (TensorProduct.map (V.ρ (1, h)) (W.ρ (h, 1))) (_root_.TensorProduct.assoc k U V W z)) = z
      rw [← TensorProduct.map_map_assoc_symm, LinearEquiv.symm_apply_apply, hz]
    change TensorProduct.map (π U V) LinearMap.id ((_root_.TensorProduct.assoc k U V W).symm
      (TensorProduct.map LinearMap.id (Submodule.subtype _) (TensorProduct.map LinearMap.id
        (π V W) (_root_.TensorProduct.assoc k U V W
          (TensorProduct.map (Submodule.subtype _) LinearMap.id x))))) = x
    rw [TensorProduct.map_map, LinearMap.id_comp, hιπ, key, TensorProduct.map_map, hπι,
      LinearMap.id_comp, TensorProduct.map_id, LinearMap.id_apply]
  have hFG (y : U ⊗[k] (convolutionMiddle V.ρ W.ρ).invariants)
      (hy : y ∈ (convolutionMiddle U.ρ (convolution V.ρ W.ρ)).invariants) : F₀ (G₀ y) = y := by
    have key : _root_.TensorProduct.assoc k U V W (TensorProduct.map
        (averageMap (convolutionMiddle U.ρ V.ρ)) LinearMap.id
          ((_root_.TensorProduct.assoc k U V W).symm
            (TensorProduct.map LinearMap.id (Submodule.subtype _) y))) =
        TensorProduct.map LinearMap.id (Submodule.subtype _) y := by
      have hz (h : H) : TensorProduct.map (U.ρ (1, h)) (TensorProduct.map (V.ρ (h, 1)) LinearMap.id)
          (TensorProduct.map LinearMap.id (Submodule.subtype _) y) =
          TensorProduct.map LinearMap.id (Submodule.subtype _) y := by
        conv_rhs => rw [← hy h]
        have e2 : TensorProduct.map (V.ρ (h, 1)) LinearMap.id ∘ₗ
            (convolutionMiddle V.ρ W.ρ).invariants.subtype =
            (convolutionMiddle V.ρ W.ρ).invariants.subtype ∘ₗ
              (convolution V.ρ W.ρ (h, 1)) := LinearMap.ext fun b => by
          change TensorProduct.map (V.ρ (h, 1)) LinearMap.id b.1 =
            TensorProduct.map (V.ρ (h, 1)) (W.ρ (1, 1)) b.1
          rw [hone]
        change _ = TensorProduct.map LinearMap.id (Submodule.subtype _)
          (TensorProduct.map (U.ρ (1, h)) (convolution V.ρ W.ρ (h, 1)) y)
        rw [TensorProduct.map_map, TensorProduct.map_map, e2, LinearMap.comp_id,
          LinearMap.id_comp]
      generalize TensorProduct.map LinearMap.id (Submodule.subtype _) y = z at hz ⊢
      have hsum (s : H → U ⊗[k] V →ₗ[k] U ⊗[k] V) : TensorProduct.map (∑ h, s h)
          (LinearMap.id (M := W)) = ∑ h, TensorProduct.map (s h) LinearMap.id :=
        TensorProduct.ext' fun y w => by simp only [TensorProduct.map_tmul, LinearMap.sum_apply,
          LinearMap.id_apply, TensorProduct.sum_tmul]
      simp only [averageMap, GroupAlgebra.average, map_smul, map_sum, asAlgebraHom_of,
        TensorProduct.map_smul_left, hsum, LinearMap.smul_apply, LinearMap.sum_apply]
      have hz' : ⅟(Fintype.card H : k) • ∑ _h : H, z = z := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
          invOf_mul_self, one_smul]
      conv_rhs => rw [← hz']
      congr 1
      refine Finset.sum_congr rfl fun h _ => ?_
      change _root_.TensorProduct.assoc k U V W (TensorProduct.map
        (TensorProduct.map (U.ρ (1, h)) (V.ρ (h, 1))) LinearMap.id
          ((_root_.TensorProduct.assoc k U V W).symm z)) = z
      rw [TensorProduct.map_map_assoc_symm, LinearEquiv.apply_symm_apply, hz]
    change TensorProduct.map LinearMap.id (π V W) (_root_.TensorProduct.assoc k U V W
      (TensorProduct.map (Submodule.subtype _) LinearMap.id (TensorProduct.map (π U V)
        LinearMap.id ((_root_.TensorProduct.assoc k U V W).symm
          (TensorProduct.map LinearMap.id (Submodule.subtype _) y))))) = y
    rw [TensorProduct.map_map, LinearMap.id_comp, hιπ, key, TensorProduct.map_map, hπι,
      LinearMap.id_comp, TensorProduct.map_id, LinearMap.id_apply]
  have hFint (g : H × H) (x : (convolutionMiddle U.ρ V.ρ).invariants ⊗[k] W) :
      F₀ (TensorProduct.map (convolution U.ρ V.ρ (g.1, 1)) (W.ρ (1, g.2)) x) =
        TensorProduct.map (U.ρ (g.1, 1)) (convolution V.ρ W.ρ (1, g.2)) (F₀ x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a w =>
      change TensorProduct.map LinearMap.id (π V W) (_root_.TensorProduct.assoc k U V W
          (TensorProduct.map (U.ρ (g.1, 1)) (V.ρ (1, 1)) a.1 ⊗ₜ W.ρ (1, g.2) w)) =
        TensorProduct.map (U.ρ (g.1, 1)) (convolution V.ρ W.ρ (1, g.2))
          (TensorProduct.map LinearMap.id (π V W) (_root_.TensorProduct.assoc k U V W (a.1 ⊗ₜ w)))
      generalize a.1 = y
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.zero_tmul]
      | add y z hy hz => simp only [map_add, TensorProduct.add_tmul, hy, hz]
      | tmul u v =>
        simp only [TensorProduct.map_tmul, TensorProduct.assoc_tmul, LinearMap.id_apply]
        rw [← hπσ, TensorProduct.map_tmul]
  exact Rep.mkIso (Representation.Equiv.mk (LinearEquiv.ofLinearMap
    (LinearMap.codRestrict _ (F₀ ∘ₗ Submodule.subtype _) fun x => hF x.1)
    (LinearMap.codRestrict _ (G₀ ∘ₗ Submodule.subtype _) fun y => hG y.1)
    (LinearMap.ext fun y => Subtype.ext (hFG y.1 y.2))
    (LinearMap.ext fun x => Subtype.ext (hGF x.1 x.2)))
    fun g => LinearMap.ext fun x => Subtype.ext (hFint g x.1))

/-- The *associator* `(U ⋆ V) ⋆ W ≅ U ⋆ (V ⋆ W)` of convolution, natural in `U`, `V` and `W`
(`H` finite, `|H|` invertible in `k`), with components `convolutionAssociatorIso`: both sides sit
in `U ⊗ V ⊗ W` as the vectors fixed by the two middle copies of `H`; `t ↦ (1 ⊗ e_{V,W}) t` with
inverse `t ↦ (e_{U,V} ⊗ 1) t`, `e` the averaging projections onto invariants.
See more: GLC II (Kac–Moody localization and the FLE), §E.9.6.
Catalogue: rt-con-convolution-monoidal-structure-rep-rep-induced-monoidal-stru. -/
noncomputable def convolutionAssociator [Fintype H] [Invertible (Fintype.card H : k)] :
    bifunctorComp₁₂ (convolutionFunctor k H) (convolutionFunctor k H) ≅
      bifunctorComp₂₃ (convolutionFunctor k H) (convolutionFunctor k H) := by
  let π (V W : Rep.{u} k (H × H)) : V ⊗[k] W →ₗ[k] (convolutionMiddle V.ρ W.ρ).invariants :=
    LinearMap.codRestrict _ (averageMap (convolutionMiddle V.ρ W.ρ)) (averageMap_invariant _)
  let F₀ (U V W : Rep.{u} k (H × H)) :
      (convolutionMiddle U.ρ V.ρ).invariants ⊗[k] W →ₗ[k]
        U ⊗[k] (convolutionMiddle V.ρ W.ρ).invariants :=
    TensorProduct.map LinearMap.id (π V W) ∘ₗ (_root_.TensorProduct.assoc k U V W).toLinearMap ∘ₗ
      TensorProduct.map (Submodule.subtype _) LinearMap.id
  have avg {V V' W W' : Rep.{u} k (H × H)} (g : V ⟶ V') (h : W ⟶ W') (y : V ⊗[k] W) :
      averageMap (convolutionMiddle V'.ρ W'.ρ)
        (TensorProduct.map g.hom.toLinearMap h.hom.toLinearMap y) =
        TensorProduct.map g.hom.toLinearMap h.hom.toLinearMap
          (averageMap (convolutionMiddle V.ρ W.ρ) y) := by
    simp only [averageMap, GroupAlgebra.average, map_smul, map_sum, asAlgebraHom_of,
      LinearMap.smul_apply, LinearMap.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    change TensorProduct.map (V'.ρ (1, a)) (W'.ρ (a, 1))
        (TensorProduct.map g.hom.toLinearMap h.hom.toLinearMap y) =
      TensorProduct.map g.hom.toLinearMap h.hom.toLinearMap
        (TensorProduct.map (V.ρ (1, a)) (W.ρ (a, 1)) y)
    rw [TensorProduct.map_map, TensorProduct.map_map, ← g.hom.isIntertwining' (1, a),
      ← h.hom.isIntertwining' (a, 1)]
  have hnat {U U' V V' W W' : Rep.{u} k (H × H)} (f : U ⟶ U') (g : V ⟶ V') (h : W ⟶ W')
      (φ : (convolutionMiddle U.ρ V.ρ).invariants →ₗ[k] (convolutionMiddle U'.ρ V'.ρ).invariants)
      (hφ : ∀ a, (φ a : U' ⊗[k] V') =
        TensorProduct.map f.hom.toLinearMap g.hom.toLinearMap a.1)
      (ψ : (convolutionMiddle V.ρ W.ρ).invariants →ₗ[k] (convolutionMiddle V'.ρ W'.ρ).invariants)
      (hψ : ∀ b, (ψ b : V' ⊗[k] W') =
        TensorProduct.map g.hom.toLinearMap h.hom.toLinearMap b.1)
      (x : (convolutionMiddle U.ρ V.ρ).invariants ⊗[k] W) :
      F₀ U' V' W' (TensorProduct.map φ h.hom.toLinearMap x) =
        TensorProduct.map f.hom.toLinearMap ψ (F₀ U V W x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a w =>
      change TensorProduct.map LinearMap.id (π V' W') (_root_.TensorProduct.assoc k U' V' W'
          ((φ a : U' ⊗[k] V') ⊗ₜ h.hom w)) =
        TensorProduct.map f.hom.toLinearMap ψ
          (TensorProduct.map LinearMap.id (π V W) (_root_.TensorProduct.assoc k U V W (a.1 ⊗ₜ w)))
      rw [hφ]
      generalize a.1 = y
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.zero_tmul]
      | add y z hy hz => simp only [map_add, TensorProduct.add_tmul, hy, hz]
      | tmul u v =>
        simp only [TensorProduct.map_tmul, TensorProduct.assoc_tmul, LinearMap.id_apply]
        congr 1
        refine Subtype.ext ?_
        rw [hψ]
        change averageMap (convolutionMiddle V'.ρ W'.ρ) (g.hom v ⊗ₜ h.hom w) =
          TensorProduct.map g.hom.toLinearMap h.hom.toLinearMap
            (averageMap (convolutionMiddle V.ρ W.ρ) (v ⊗ₜ w))
        rw [← avg g h, TensorProduct.map_tmul]
        rfl
  refine NatIso.ofComponents (fun U => NatIso.ofComponents (fun V => NatIso.ofComponents
    (fun W => convolutionAssociatorIso U V W) fun {W W'} h => ?_) fun {V V'} g => ?_)
    fun {U U'} f => ?_
  · exact Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun x => Subtype.ext
      (hnat (𝟙 U) (𝟙 V) h _ (fun a =>
        (DFunLike.congr_fun TensorProduct.map_id a.1).symm) _ (fun _ => rfl) x.1)))
  · exact NatTrans.ext (funext fun W => Rep.hom_ext (IntertwiningMap.ext
      (LinearMap.ext fun x => Subtype.ext (hnat (𝟙 U) g (𝟙 W) _ (fun _ => rfl) _
        (fun _ => rfl) x.1))))
  · exact NatTrans.ext (funext fun V => NatTrans.ext (funext fun W => Rep.hom_ext
      (IntertwiningMap.ext (LinearMap.ext fun x => Subtype.ext (hnat f (𝟙 V) (𝟙 W) _
        (fun _ => rfl) _ (fun b => (DFunLike.congr_fun TensorProduct.map_id b.1).symm) x.1)))))

end Representation

namespace Rep
/-- The *monoidal functor* `Rep(Ǧ) → Rep(Ǧ)_{Ran(X)}` at a point `x`: a left adjoint of the
restriction `res : Rep(Ǧ)_{Ran(X)} → Rep(Ǧ)` to `x` with isomorphisms `F(V) ⋆ F(W) ≅ F(V ⊗ W)`,
natural and compatible with the associativity constraints. The convolution `⋆` of
`Rep(Ǧ)_{Ran(X)}` has no unit once `X` has two points, so nothing is said about units.
The category `Rep(Ǧ)_{Ran(X)}` with its convolution and the functor `res` are parameters, and all
categories here are ordinary ones, where the source has differential graded categories.
See more: Gaitsgory, Outline of the proof of the geometric Langlands conjecture, §4.6.3.
Catalogue: rt-con-monoidal-functor-rep-rep-ran. -/
structure ToRan (k G : Type u) [CommRing k] [Monoid G] (C : Type*) [Category C]
    [SemigroupCategory C] (res : C ⥤ Rep.{u} k G) where
  /-- The functor `Rep(Ǧ) → Rep(Ǧ)_{Ran(X)}`. -/
  functor : Rep.{u} k G ⥤ C
  /-- The isomorphisms `F(V) ⋆ F(W) ≅ F(V ⊗ W)`. -/
  [monoidal : ComplementaryLemmas.SemigroupFunctor functor]
  /-- `functor ⊣ res`. -/
  adj : functor ⊣ res
end Rep
