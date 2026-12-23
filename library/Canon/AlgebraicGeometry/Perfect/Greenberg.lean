import Canon.AlgebraicGeometry.Perfect.Basic
import Canon.NumberTheory.ArithmeticDuality.CompactSupport
import Canon.RingTheory.WittVector.PTypical
import Canon.AlgebraicGeometry.Variety.RationalMapDomain
import Mathlib.Algebra.Category.CommAlgCat.Monoidal
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Homology.Functor
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Norm.Basic

universe u

open CategoryTheory Limits Opposite MonObj
open scoped TensorProduct

/-- Abelian sheaves with values in the universe of a site form a Grothendieck abelian category, so
they have injective resolutions. -/
instance ComplementaryLemmas.isGrothendieckAbelian_sheaf {C : Type (u + 1)} [Category.{u} C]
    (J : GrothendieckTopology C) :
    IsGrothendieckAbelian.{u + 1} (Sheaf J AddCommGrpCat.{u + 1}) :=
  have : EssentiallySmall.{u + 1} C := inferInstance
  Sheaf.isGrothendieckAbelian_of_essentiallySmall J _

namespace TruncatedWittVector

variable (p : ℕ) [Fact p.Prime] {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]

/-- `W_n(f) : W_n(R) → W_n(S)`, `(a_0, …, a_{n-1}) ↦ (f a_0, …, f a_{n-1})`, induced by `W(f)`.
See more: Milne, Arithmetic duality theorems, §4, p.258 (pdf p.266), prose.
Catalogue: nt-con-greenberg-realization. -/
noncomputable def map (f : R →+* S) : TruncatedWittVector p n R →+* TruncatedWittVector p n S :=
  (WittVector.truncate n).liftOfSurjective (WittVector.truncate_surjective p n R)
    ⟨(WittVector.truncate n).comp (WittVector.map f), fun x hx => by
      rw [WittVector.mem_ker_truncate] at hx
      rw [RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker, WittVector.mem_ker_truncate]
      intro i hi
      rw [WittVector.map_coeff, hx i hi, map_zero]⟩

/-- `W_n(f)` commutes with the truncation `W → W_n`.
See more: Milne, Arithmetic duality theorems, §4, p.258 (pdf p.266), prose.
Catalogue: nt-con-greenberg-realization. -/
@[simp]
theorem map_truncate (f : R →+* S) (x : WittVector p R) :
    map p f (WittVector.truncate n x) = WittVector.truncate n (WittVector.map f x) :=
  RingHom.liftOfRightInverse_comp_apply _ _ _ _ _

end TruncatedWittVector

namespace WittVector

variable (p : ℕ) [Fact p.Prime] (k : Type u) [CommRing k]

/-- `Γ ↦ W_i(Γ)`, a `W(k)`-algebra through `W(k) → W(Γ) → W_i(Γ)`, on `k`-algebras.
See more: Milne, Arithmetic duality theorems, §4, p.258 (pdf p.266), prose.
Catalogue: nt-con-greenberg-realization. -/
noncomputable def truncatedFunctor (i : ℕ) :
    CommAlgCat.{u} k ⥤ Under (CommRingCat.of (WittVector p k)) where
  obj Γ := Under.mk (CommRingCat.ofHom ((truncate i).comp (map (algebraMap k Γ))))
  map f := Under.homMk (CommRingCat.ofHom (TruncatedWittVector.map p f.hom.toRingHom)) (by
    ext x
    refine TruncatedWittVector.ext (p := p) fun j => ?_
    simp only [CommRingCat.ofHom_comp, Under.mk_right, Under.mk_hom, AlgHom.toRingHom_eq_coe,
      Category.assoc, CommRingCat.hom_comp, ConcreteCategory.hom_ofHom, RingHom.coe_comp,
      Function.comp_apply, TruncatedWittVector.map_truncate, coeff_truncate, map_coeff,
      RingHom.coe_coe, AlgHom.commutes])
  map_id Γ := by
    ext x
    obtain ⟨x, rfl⟩ := truncate_surjective p i Γ x
    refine TruncatedWittVector.ext (p := p) fun j => ?_
    simp only [CommRingCat.ofHom_comp, Under.mk_right, CommAlgCat.hom_id, AlgHom.toRingHom_eq_coe,
      AlgHom.id_toRingHom, Under.homMk_right, ConcreteCategory.hom_ofHom,
      TruncatedWittVector.map_truncate, map_id, RingHom.id_apply, coeff_truncate, Under.id_right,
      CommRingCat.hom_id, RingHomCompTriple.comp_apply]
  map_comp f g := by
    ext x
    obtain ⟨x, rfl⟩ := truncate_surjective p i _ x
    refine TruncatedWittVector.ext (p := p) fun j => ?_
    simp only [CommRingCat.ofHom_comp, Under.mk_right, CommAlgCat.hom_comp, AlgHom.toRingHom_eq_coe,
      Under.homMk_right, ConcreteCategory.hom_ofHom, TruncatedWittVector.map_truncate,
      coeff_truncate, map_coeff, RingHom.coe_coe, AlgHom.coe_comp, Function.comp_apply,
      Under.comp_right, CommRingCat.hom_comp, RingHom.coe_comp]

/-- The tower `⋯ → W_{i+1} → W_i → ⋯ → W_0 = 0` of truncations.
See more: Milne, Arithmetic duality theorems, §4, p.258-259 (pdf p.266-267), prose.
Catalogue: nt-con-the-group-scheme-g-i-y-its-perfection-i-y-and-the-pro-system. -/
noncomputable def truncatedTower :
    ℕᵒᵖ ⥤ (CommAlgCat.{u} k ⥤ Under (CommRingCat.of (WittVector p k))) :=
  Functor.ofOpSequence (X := fun i => truncatedFunctor p k i) fun i =>
    { app Γ := Under.homMk
        (CommRingCat.ofHom (TruncatedWittVector.truncate (p := p) (R := Γ) (Nat.le_succ i))) (by
          ext x
          simp only [truncatedFunctor, CommRingCat.ofHom_comp, AlgHom.toRingHom_eq_coe,
            Under.mk_right, Under.mk_hom, Category.assoc, CommRingCat.hom_comp,
            ConcreteCategory.hom_ofHom, TruncatedWittVector.truncate_comp_wittVector_truncate])
      naturality Γ Γ' f := by
        ext x
        obtain ⟨x, rfl⟩ := truncate_surjective p (i + 1) Γ x
        change TruncatedWittVector.truncate (p := p) (R := Γ') (Nat.le_succ i)
            (TruncatedWittVector.map p f.hom.toRingHom (truncate (i + 1) x)) =
          TruncatedWittVector.map p f.hom.toRingHom
            (TruncatedWittVector.truncate (p := p) (R := Γ) (Nat.le_succ i) (truncate (i + 1) x))
        simp only [Nat.succ_eq_add_one, AlgHom.toRingHom_eq_coe, TruncatedWittVector.map_truncate,
          TruncatedWittVector.truncate_wittVector_truncate] }

end WittVector

/-- `R_i = R/𝔪^{i+1}` with the quotient maps `R_{i+1} → R_i`, as `R`-algebras.
See more: Milne, Arithmetic duality theorems, §10, prose, subsection 'Finite group schemes'.
Catalogue: nt-con-greenberg-functor. -/
noncomputable def IsLocalRing.truncationTower (R : Type u) [CommRing R] [IsLocalRing R] :
    ℕᵒᵖ ⥤ Under (CommRingCat.of R) :=
  Functor.ofOpSequence (X := fun i =>
      Under.mk (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ (i + 1)))))
    fun i => Under.homMk (CommRingCat.ofHom
      (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (i + 1))))) (by ext; rfl)

namespace AlgebraicGeometry

/-- The functor of points `A ↦ Y(A) = Hom_B(Spec A, Y)` of a scheme `Y` over `Spec B`.
See more: Milne, Arithmetic duality theorems, §4, p.258 (pdf p.266), prose.
Catalogue: nt-con-greenberg-realization. -/
noncomputable def pointsFunctor {B : CommRingCat.{u}} (Y : Over (Spec B)) : Under B ⥤ Type u :=
  (commAlgCatEquivUnder B).inverse ⋙ (algSpec B).rightOp ⋙ yoneda.obj Y

/-- The norm `N_{R'/R}` on `A`-points of `Res_{R'/R} 𝔾_m`, `(A ⊗_R R')ˣ → Aˣ`, as `Algebra.norm A`.
No finite-free hypothesis on `R'` is carried here. When `A ⊗_R R'` has no finite `A`-basis,
`Algebra.norm` takes Mathlib's default value `1`, so this map is trivial and is not a norm.
It is the norm when `R'` is finite free over `R`.
See more: Milne, Arithmetic duality theorems, §4, p.262 (pdf p.270), prose,
  'The reciprocity isomorphism'.
Catalogue: nt-con-the-groups-u-k-v-k-v-k-and-their-exact-sequence. -/
noncomputable def normUnits (R R' A : Type u) [CommRing R] [CommRing R'] [Algebra R R']
    [CommRing A] [Algebra R A] : (A ⊗[R] R')ˣ →* Aˣ :=
  Units.map (Algebra.norm A)

/-- `𝔾_{m,R}` on `R`-algebras: `A ↦ Aˣ`.
See more: Milne, Arithmetic duality theorems, §4, p.262 (pdf p.270), prose,
  'The reciprocity isomorphism'.
Catalogue: nt-con-the-groups-u-k-v-k-v-k-and-their-exact-sequence. -/
noncomputable def unitsFunctor (R : Type u) [CommRing R] : CommAlgCat.{u} R ⥤ CommGrpCat.{u} :=
  forget₂ (CommAlgCat.{u} R) CommRingCat.{u} ⋙ forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units

/-- `Res_{R'/R} 𝔾_{m,R'}` on `R`-algebras: `A ↦ (A ⊗_R R')ˣ`.
See more: Milne, Arithmetic duality theorems, §4, p.262 (pdf p.270), prose,
  'The reciprocity isomorphism'.
Catalogue: nt-con-the-groups-u-k-v-k-v-k-and-their-exact-sequence. -/
noncomputable def restrictScalarsUnits (R R' : Type u) [CommRing R] [CommRing R'] [Algebra R R'] :
    CommAlgCat.{u} R ⥤ CommGrpCat.{u} :=
  MonoidalCategory.tensorRight (CommAlgCat.of R R') ⋙ unitsFunctor R

section Norm

variable (R R' : Type u) [CommRing R] [CommRing R'] [Algebra R R']

variable [Module.Free R R'] [Module.Finite R R']

/-- The norm `N_{R'/R} : Res_{R'/R} 𝔾_{m,R'} → 𝔾_{m,R}` as a natural transformation
(`R'` finite free over `R`).
See more: Milne, Arithmetic duality theorems, §4, p.262 (pdf p.270), prose,
  'The reciprocity isomorphism'.
Catalogue: nt-con-the-groups-u-k-v-k-v-k-and-their-exact-sequence. -/
noncomputable def normNatTrans : restrictScalarsUnits R R' ⟶ unitsFunctor R where
  app A := CommGrpCat.ofHom (normUnits R R' A)
  naturality A B f := by
    classical
    let b := Module.Free.chooseBasis R R'
    have hrepr (y : A ⊗[R] R') (i : Module.Free.ChooseBasisIndex R R') :
        (b.baseChange B).repr (Algebra.TensorProduct.map f.hom (AlgHom.id R R') y) i =
          f.hom ((b.baseChange A).repr y i) := by
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
      | tmul a r =>
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
          Module.Basis.baseChange_repr_tmul, map_smul]
      | add x y hx hy => simp only [map_add, Finsupp.coe_add, Pi.add_apply, hx, hy]
    have hnorm (y : A ⊗[R] R') : Algebra.norm B (Algebra.TensorProduct.map f.hom
        (AlgHom.id R R') y) = f.hom (Algebra.norm A y) := by
      rw [Algebra.norm_eq_matrix_det (b.baseChange B), Algebra.norm_eq_matrix_det (b.baseChange A),
        AlgHom.map_det]
      congr 1
      ext i j
      rw [AlgHom.mapMatrix_apply, Matrix.map_apply]
      simp only [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, Algebra.coe_lmul_eq_mul,
        LinearMap.mul_apply', Module.Basis.baseChange_apply]
      rw [← hrepr]
      congr 2
      simp only [map_mul, Algebra.TensorProduct.map_tmul, map_one, AlgHom.coe_id, id_eq]
    ext x
    exact Units.ext (hnorm x.1)

/-- The kernel of `N_{R'/R}` on `A`-points, `A ↦ ker((A ⊗_R R')ˣ → Aˣ)`.
See more: Milne, Arithmetic duality theorems, §4, p.262 (pdf p.270), prose,
  'The reciprocity isomorphism'.
Catalogue: nt-con-the-groups-u-k-v-k-v-k-and-their-exact-sequence. -/
noncomputable def normKernelFunctor : CommAlgCat.{u} R ⥤ CommGrpCat.{u} where
  obj A := CommGrpCat.of (normUnits R R' A).ker
  map {A B} f := CommGrpCat.ofHom ((((restrictScalarsUnits R R').map f).hom.comp
    (normUnits R R' A).ker.subtype).codRestrict _ fun x =>
      MonoidHom.mem_ker.2 ((ConcreteCategory.congr_hom ((normNatTrans R R').naturality f) x.1).trans
        ((congrArg ((unitsFunctor R).map f).hom (MonoidHom.mem_ker.1 x.2)).trans (map_one _))))
  map_id A := CommGrpCat.ext fun x =>
    Subtype.ext (by exact ConcreteCategory.congr_hom ((restrictScalarsUnits R R').map_id A) x.1)
  map_comp f g := CommGrpCat.ext fun x =>
    Subtype.ext (by exact ConcreteCategory.congr_hom ((restrictScalarsUnits R R').map_comp f g) x.1)

/-- The inclusion of the kernel of `N_{R'/R}` into `Res_{R'/R} 𝔾_{m,R'}`.
See more: Milne, Arithmetic duality theorems, §4, p.262 (pdf p.270), prose,
  'The reciprocity isomorphism'.
Catalogue: nt-con-the-groups-u-k-v-k-v-k-and-their-exact-sequence. -/
noncomputable def normKernelι : normKernelFunctor R R' ⟶ restrictScalarsUnits R R' where
  app A := CommGrpCat.ofHom (normUnits R R' A).ker.subtype

end Norm

section Mixed

variable (p : ℕ) [Fact p.Prime] (k : Type u) [CommRing k]

/-- The Greenberg realization of level `i`, `Green_i(Y) : Γ ↦ Y(W_i(Γ))`, of `Y` over `W(k)`.
See more: Milne, Arithmetic duality theorems, §4, p.258 (pdf p.266), prose.
Catalogue: nt-con-greenberg-realization. -/
noncomputable def greenbergRealization (i : ℕ) (Y : Over (Spec (.of (WittVector p k)))) :
    CommAlgCat.{u} k ⥤ Type u :=
  WittVector.truncatedFunctor p k i ⋙ pointsFunctor Y

/-- The `k`-scheme `G` is `Green_i(Y)`: its functor of points is `Γ ↦ Y(W_i(Γ))`.
See more: Milne, Arithmetic duality theorems, §4, p.258 (pdf p.266), prose.
Catalogue: nt-con-greenberg-realization. -/
def IsGreenbergRealization (i : ℕ) (Y : Over (Spec (.of (WittVector p k))))
    (G : Over (Spec (.of k))) : Prop :=
  Nonempty ((commAlgCatEquivUnder (.of k)).functor ⋙ pointsFunctor G ≅
    greenbergRealization p k i Y)

variable (R : Type u) [CommRing R] [Algebra (WittVector p k) R]

/-- The pro-system `G(Y) = (G_i(Y))_i`, `G_i(Y)(Γ) = Y(R ⊗_{W(k)} W_i(Γ))`, for `Y` over `R`.
See more: Milne, Arithmetic duality theorems, §4, p.258-259 (pdf p.266-267), prose.
Catalogue: nt-con-the-group-scheme-g-i-y-its-perfection-i-y-and-the-pro-system. -/
noncomputable def greenbergSystem (Y : Over (Spec (.of R))) : ℕᵒᵖ ⥤ (CommAlgCat.{u} k ⥤ Type u) :=
  WittVector.truncatedTower p k ⋙ (Functor.whiskeringRight _ _ _).obj
    (Under.pushout (CommRingCat.ofHom (algebraMap (WittVector p k) R)) ⋙ pointsFunctor Y)

/-- Perfect `k`-algebras: those of characteristic `p` (`(p : Γ) = 0`) on which `x ↦ xᵖ` is
bijective (`PerfectRing Γ p`), as for `Scheme.IsPerfect`. For `k` of characteristic `p` the first
condition is automatic.
See more: Milne, Arithmetic duality theorems, §4, p.258-259 (pdf p.266-267), prose.
See more: Milne, Arithmetic duality theorems, p. 225, prose.
Catalogue: nt-con-the-group-scheme-g-i-y-its-perfection-i-y-and-the-pro-system. -/
abbrev PerfectCommAlgCat : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun Γ : CommAlgCat.{u} k => (p : Γ) = 0 ∧ PerfectRing Γ p

/-- The perfect pro-system `𝔊(Y) = (𝔊_i(Y))_i`: `G(Y)` on perfect `k`-algebras.
See more: Milne, Arithmetic duality theorems, §4, p.258-259 (pdf p.266-267), prose.
See more: Milne, Arithmetic duality theorems, §4, p.261 (pdf p.269), prose,
  'The algebraic structure on H^1(K,N)'.
Catalogue: nt-con-the-group-scheme-g-i-y-its-perfection-i-y-and-the-pro-system. -/
noncomputable def perfectGreenbergSystem (Y : Over (Spec (.of R))) :
    ℕᵒᵖ ⥤ (PerfectCommAlgCat p k ⥤ Type u) :=
  greenbergSystem p k R Y ⋙ (Functor.whiskeringLeft _ _ _).obj (ObjectProperty.ι _)

/-- The `k`-scheme `P` is `𝔊_i(Y)`: `P` is perfect and `P(Γ) = Y(R ⊗ W_i(Γ))` for perfect `Γ`.
See more: Milne, Arithmetic duality theorems, §4, p.258-259 (pdf p.266-267), prose.
Catalogue: nt-con-the-group-scheme-g-i-y-its-perfection-i-y-and-the-pro-system. -/
def IsPerfectGreenberg (i : ℕ) (Y : Over (Spec (.of R))) (P : Over (Spec (.of k))) : Prop :=
  P.left.IsPerfect p ∧ Nonempty (ObjectProperty.ι _ ⋙ (commAlgCatEquivUnder (.of k)).functor ⋙
    pointsFunctor P ≅ (perfectGreenbergSystem p k R Y).obj (op i))

/-- `V_{K'}` at level `i` and `Γ`: the kernel of `N_{R'/R}` on `(A ⊗_R R')ˣ → Aˣ`, where
`A = R ⊗_{W(k)} W_i(Γ)` and `(A ⊗_R R')ˣ = U_{K'}(Γ)_i`, `Aˣ = U_K(Γ)_i`.
No finite-free hypothesis on `R'` is carried here: when `A ⊗_R R'` has no finite `A`-basis,
`normUnits` is trivial (`Algebra.norm` is `1`) and this kernel is the whole unit group. It is
`V_{K'}` at `(i, Γ)` when `R'` is finite free over `R`.
See more: Milne, Arithmetic duality theorems, §4, p.262 (pdf p.270), prose,
  'The reciprocity isomorphism'.
Catalogue: nt-con-the-groups-u-k-v-k-v-k-and-their-exact-sequence. -/
noncomputable def greenbergNormKernel (R' : Type u) [CommRing R'] [Algebra R R'] (i : ℕ)
    (Γ : CommAlgCat.{u} k) : Subgroup ((((commAlgCatEquivUnder (.of R)).inverse.obj
      ((Under.pushout (CommRingCat.ofHom (algebraMap (WittVector p k) R))).obj
        ((WittVector.truncatedFunctor p k i).obj Γ))) ⊗[R] R')ˣ) :=
  (normUnits R R' _).ker

/-- `(i, Γ) ↦ R ⊗_{W(k)} W_i(Γ)` on perfect `k`-algebras `Γ`, as `R`-algebras.
See more: Milne, Arithmetic duality theorems, §4, p.262 (pdf p.270), prose,
  'The reciprocity isomorphism'.
Catalogue: nt-con-the-groups-u-k-v-k-v-k-and-their-exact-sequence. -/
noncomputable def greenbergAlgebra : ℕᵒᵖ ⥤ PerfectCommAlgCat p k ⥤ CommAlgCat.{u} R :=
  WittVector.truncatedTower p k ⋙ (Functor.whiskeringRight _ _ _).obj
    (Under.pushout (CommRingCat.ofHom (algebraMap (WittVector p k) R)) ⋙
      (commAlgCatEquivUnder (.of R)).inverse) ⋙
    (Functor.whiskeringLeft _ _ _).obj (ObjectProperty.ι _)

variable (R' : Type u) [CommRing R'] [Algebra R R']

/-- `U_{K'} = 𝔊(Res_{R'/R} 𝔾_{m,R'})`: `(i, Γ) ↦ ((R ⊗_{W(k)} W_i(Γ)) ⊗_R R')ˣ` on perfect `Γ`.
`U_K = 𝔊(𝔾_{m,R})` is `greenbergAlgebra p k R ⋙ (whiskeringRight …).obj (unitsFunctor R)`.
See more: Milne, Arithmetic duality theorems, §4, p.262 (pdf p.270), prose,
  'The reciprocity isomorphism'.
Catalogue: nt-con-the-groups-u-k-v-k-v-k-and-their-exact-sequence. -/
noncomputable def greenbergUnits : ℕᵒᵖ ⥤ PerfectCommAlgCat p k ⥤ CommGrpCat.{u} :=
  greenbergAlgebra p k R ⋙ (Functor.whiskeringRight _ _ _).obj (restrictScalarsUnits R R')

variable [Module.Free R R'] [Module.Finite R R']

/-- The norm `U_{K'} → U_K` induced by `N_{R'/R}`, as a natural transformation.
See more: Milne, Arithmetic duality theorems, §4, p.262 (pdf p.270), prose,
  'The reciprocity isomorphism'.
Catalogue: nt-con-the-groups-u-k-v-k-v-k-and-their-exact-sequence. -/
noncomputable def greenbergNorm : greenbergUnits p k R R' ⟶
    greenbergAlgebra p k R ⋙ (Functor.whiskeringRight _ _ _).obj (unitsFunctor R) :=
  Functor.whiskerLeft _ ((Functor.whiskeringRight _ _ _).map (normNatTrans R R'))

/-- `V_{K'} = ker(U_{K'} → U_K)`, the kernel subfunctor of `greenbergNorm`. Its value at `(i, Γ)`
is `greenbergNormKernel p k R R' i Γ.obj`.
See more: Milne, Arithmetic duality theorems, §4, p.262 (pdf p.270), prose,
  'The reciprocity isomorphism'.
Catalogue: nt-con-the-groups-u-k-v-k-v-k-and-their-exact-sequence. -/
noncomputable def greenbergNormKer : ℕᵒᵖ ⥤ PerfectCommAlgCat p k ⥤ CommGrpCat.{u} :=
  greenbergAlgebra p k R ⋙ (Functor.whiskeringRight _ _ _).obj (normKernelFunctor R R')

/-- The inclusion `V_{K'} → U_{K'}`.
See more: Milne, Arithmetic duality theorems, §4, p.262 (pdf p.270), prose,
  'The reciprocity isomorphism'.
Catalogue: nt-con-the-groups-u-k-v-k-v-k-and-their-exact-sequence. -/
noncomputable def greenbergNormKerι : greenbergNormKer p k R R' ⟶ greenbergUnits p k R R' :=
  Functor.whiskerLeft _ ((Functor.whiskeringRight _ _ _).map (normKernelι R R'))

end Mixed

/-- `G(T) = 𝔊(𝕋)` for the Néron model `𝕋` of `T` over `K = Frac R` (Canon's `NeronModel`):
the perfect pro-system `(i, Γ) ↦ 𝕋(R ⊗_{W(k)} W_i(Γ))`, that is
`perfectGreenbergSystem p k R (Over.mk N.toBase)`. Milne takes `T` a torus
(`AlgebraicGeometry.IsTorus`); the definition needs no such hypothesis.
See more: Milne, Arithmetic duality theorems, §4, p.261 (pdf p.269), prose,
  'The algebraic structure on H^1(K,N)'.
Catalogue: nt-con-n-ron-model-2. -/
noncomputable def NeronModel.perfectGreenbergSystem (p : ℕ) [Fact p.Prime] (k : Type u)
    [CommRing k] {R K : Type u} [CommRing R] [Algebra (WittVector p k) R] [Field K] [Algebra R K]
    [IsFractionRing R K] {T : Scheme.{u}} {t : T ⟶ Spec (.of K)} (N : NeronModel R K t) :
    ℕᵒᵖ ⥤ (PerfectCommAlgCat p k ⥤ Type u) :=
  _root_.AlgebraicGeometry.perfectGreenbergSystem p k R (Over.mk N.toBase)

/-- A commutative `k`-group scheme is pro-étale: the limit of a cofiltered diagram of étale ones.
See more: Milne, Arithmetic duality theorems, §10, prose, before Lemma 10.2.
Catalogue: nt-con-maximal-tale-quotient-functor-0-and-its-left-derived-functor. -/
def GroupScheme.IsProEtale (k : Type u) [CommRing k] (E : CommGrp (Over (Spec (.of k)))) :
    Prop :=
  ∃ (I : Type u) (_ : SmallCategory I) (_ : IsCofiltered I)
    (D : I ⥤ CommGrp (Over (Spec (.of k)))) (π : (Functor.const I).obj E ⟶ D),
    (∀ i, Etale (D.obj i).X.hom) ∧ Nonempty (IsLimit ((CommGrp.forget _).mapCone (Cone.mk E π)))

/-- `q : G → E` is the maximal étale quotient `π_0(G)`: `E` is pro-étale and every homomorphism
from `G` to a pro-étale group factors uniquely through `q`.
See more: Milne, Arithmetic duality theorems, §10, prose, before Lemma 10.2.
Catalogue: nt-con-maximal-tale-quotient-functor-0-and-its-left-derived-functor. -/
def GroupScheme.IsMaximalEtaleQuotient (k : Type u) [CommRing k]
    {G E : CommGrp (Over (Spec (.of k)))} (q : G ⟶ E) : Prop :=
  IsProEtale k E ∧ ∀ E' : CommGrp (Over (Spec (.of k))), IsProEtale k E' →
    Function.Bijective fun f : E ⟶ E' => q ≫ f

attribute [local instance] Over.ConstructProducts.over_binaryProduct_of_pullback

section Equichar

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]
  [IsLocalRing R]

/-- The Greenberg functor in equal characteristic, `G(G) = (G_i(G))_i` for `G` over `R`:
`G_i(G) = Res_{X_i/k} G`, `G_i(G)(Γ) = G(R_i ⊗_k Γ)`, `R_i = R/𝔪^{i+1}`.
See more: Milne, Arithmetic duality theorems, §10, prose, subsection 'Finite group schemes'.
Catalogue: nt-con-greenberg-functor. -/
noncomputable def greenbergSystemEquichar (G : Over (Spec (.of R))) :
    ℕᵒᵖ ⥤ (CommAlgCat.{u} k ⥤ Type u) :=
  IsLocalRing.truncationTower R ⋙ coprod.functor ⋙ (Functor.whiskeringLeft _ _ _).obj
    ((commAlgCatEquivUnder (.of k)).functor ⋙ Under.pushout (CommRingCat.ofHom (algebraMap k R))) ⋙
    (Functor.whiskeringRight _ _ _).obj (pointsFunctor G)

variable {k}

/-- `R^r α̂_* F = lim_i R^r α_{i*}(F|X_i)`, `α_i : X_i = Spec R_i → Spec k`; `R^r α_{i*}` is the
sheaf on `(Spec k)_pf` of `S' ↦ H^r(X_i ×_k S', F)`, for `F` on `(Spec R)_fl`. As in
`higherDirectImagePerfect`, `H^r(X, -)` is the derived functor of `F ↦ F(X)`, and the values of `F`
lie in the universe in which the big flat site is small.
See more: Milne, Arithmetic duality theorems, §10, prose, before Lemma 10.3.
Catalogue: nt-con-the-functor-r-r-and-its-identification-with-the-greenberg-co. -/
noncomputable def completedHigherDirectImage
    (F : Sheaf (Scheme.fppfTopology.over (Spec (.of R))) AddCommGrpCat.{u + 1}) (r : ℕ) :
    Sheaf (PerfectSite.topology p k) AddCommGrpCat.{u + 1} :=
  limit (((((IsLocalRing.truncationTower R).rightOp ⋙ (commAlgCatEquivUnder (.of R)).inverse.op ⋙
      algSpec (.of R)) ⋙ prod.functor ⋙ (Functor.whiskeringLeft _ _ _).obj
        (ObjectProperty.ι (Scheme.IsPerfectAlgebraic p k) ⋙
          Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k R))))).op ⋙
    Functor.opHom _ _ ⋙
      (Functor.whiskeringRight _ _ _).obj (((sheafToPresheaf _ _).rightDerived r).obj F)) ⋙
    presheafToSheaf _ _)

end Equichar

section Curve

variable (p : ℕ) [Fact p.Prime] {k : Type u} [Field k] {U : Scheme.{u}} (π : U ⟶ Spec (.of k))

/-- `R^r π_* N`: the sheaf on `(Spec k)_pf` associated with `S' ↦ H^r(U_{S'}, N)`. Here `H^r(X, -)`
is the `r`-th right derived functor of `N ↦ N(X)`. The big flat site of `U` is small only in the
next universe, and `N` takes its values there; a sheaf with values in `AddCommGrpCat.{u}`, such as
that of a group scheme over `U`, is sent there by `AddCommGrpCat.uliftFunctor`.
See more: Milne, Arithmetic duality theorems, p. 304, prose (before Theorem 11.1).
Catalogue: nt-con-sheaves-r-r-n-and-r-r-n-on-the-perfect-site-of-s-for-a-finit. -/
noncomputable def higherDirectImagePerfect
    (N : Sheaf (Scheme.fppfTopology.over U) AddCommGrpCat.{u + 1}) (r : ℕ) :
    Sheaf (PerfectSite.topology p k) AddCommGrpCat.{u + 1} :=
  (presheafToSheaf _ _).obj ((ObjectProperty.ι (Scheme.IsPerfectAlgebraic p k) ⋙
    Over.pullback π).op ⋙ ((sheafToPresheaf _ _).rightDerived r).obj N)

variable {N : Sheaf (Scheme.fppfTopology.over U) AddCommGrpCat.{u + 1}} (I : InjectiveResolution N)
  {Z : PerfectSite p k ⥤ Over U}
  (i : Z ⟶ ObjectProperty.ι (Scheme.IsPerfectAlgebraic p k) ⋙ Over.pullback π)

/-- `S' ↦ Hc^•(U_{S'}, N)` up to shift: the cone of `Γ(U_{S'}, I^•) → Γ(Z''_{S'}, I^•)`. Here
`i : Z''_{S'} → U_{S'}` is the punctured neighbourhood of the missing points in the family, which is
formed anew over each `S'`: for a smooth completion `X` of `U`, the henselisation of `X_{S'}` along
`(X ∖ U)_{S'}`, without `(X ∖ U)_{S'}`. It is not the product with `S'` of the one over `Spec k`.
See more: Milne, Arithmetic duality theorems, p. 304, prose (before Theorem 11.1).
Catalogue: nt-con-sheaves-r-r-n-and-r-r-n-on-the-perfect-site-of-s-for-a-finit. -/
noncomputable def compactSupportConePresheaf :
    (PerfectSite p k)ᵒᵖ ⥤ CochainComplex AddCommGrpCat.{u + 1} ℤ :=
  let sec := (((sheafToPresheaf _ _).mapHomologicalComplex _).obj I.cochainComplex).asFunctor
  { obj S := HomologicalComplex.homotopyCofiber (sec.map (i.app S.unop).op)
    map g := HomologicalComplex.homotopyCofiber.mapArrowHom _ _ (fun j => ⟨j - 1, by
      simp only [ComplexShape.up_Rel, sub_add_cancel]⟩)
      (Arrow.homMk (sec.map ((ObjectProperty.ι _ ⋙ Over.pullback π).map g.unop).op)
        (sec.map (Z.map g.unop).op) (by
          dsimp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom]
          rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, i.naturality]))
    map_id S := by
      refine (congrArg (HomologicalComplex.homotopyCofiber.mapArrowHom _ _ _) ?_).trans
        (HomologicalComplex.homotopyCofiber.mapArrowHom_id _ _)
      ext <;> simp only [Arrow.mk_left, Arrow.mk_right, unop_id, CategoryTheory.Functor.map_id,
        op_id, Arrow.homMk_left, Arrow.homMk_right, HomologicalComplex.id_f, AddCommGrpCat.hom_id,
        AddMonoidHom.id_apply, Arrow.id_left, Arrow.id_right]
    map_comp f g := by
      refine (congrArg (HomologicalComplex.homotopyCofiber.mapArrowHom _ _ _) ?_).trans
        (HomologicalComplex.homotopyCofiber.mapArrowHom_comp _ _ _ _ _ _)
      ext <;> simp only [Arrow.mk_left, Arrow.mk_right, unop_comp, Functor.map_comp, op_comp,
        Arrow.homMk_left, Arrow.homMk_right, HomologicalComplex.comp_f, AddCommGrpCat.hom_comp,
        AddMonoidHom.coe_comp, Function.comp_apply, Arrow.comp_left, Arrow.comp_right] }

/-- `R^r π_! N`: the sheaf on `(Spec k)_pf` associated with `S' ↦ H^r_c(U_{S'}, N)`, with Milne's
`H^r_c`. Over `Spec k` the local part `Z''` is `⊔_{v ∉ U} Spec K_v^h → U`; over `S'` it is the
punctured neighbourhood described at `compactSupportConePresheaf`. As in `higherDirectImagePerfect`,
`N` takes its values in the universe in which the big flat site of `U` is small; there it has an
injective resolution `I`.
See more: Milne, Arithmetic duality theorems, p. 304, prose (before Theorem 11.1).
Catalogue: nt-con-sheaves-r-r-n-and-r-r-n-on-the-perfect-site-of-s-for-a-finit. -/
noncomputable def compactSupportDirectImagePerfect (r : ℤ) :
    Sheaf (PerfectSite.topology p k) AddCommGrpCat.{u + 1} :=
  (presheafToSheaf _ _).obj (compactSupportConePresheaf p π I i ⋙
    shiftFunctor _ (-1 : ℤ) ⋙ HomologicalComplex.homologyFunctor _ _ r)

end Curve

end AlgebraicGeometry
