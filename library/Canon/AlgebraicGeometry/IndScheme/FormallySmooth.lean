import Canon.AlgebraicGeometry.IndScheme.Basic
import Canon.AlgebraicGeometry.IndScheme.LoopSpace
import Canon.AlgebraicGeometry.IndCoh.Placid
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Topology.QuasiSeparated

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- The points `Y(A) = Y(Spec A)` of a prestack, as a functor of the commutative
ring `A`.
See more: beilinson-drinfeld-hitchin, §7.11.1, unnumbered.
Catalogue: rt-def-formal-smoothness. -/
noncomputable abbrev ringPoints (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) :
    CommRingCat.{u} ⥤ Type u :=
  AffineScheme.Spec.rightOp ⋙ Y

/-- A prestack `Y` is formally smooth with respect to nilpotent ideals if for every commutative
ring `A` and every nilpotent ideal `I ⊆ A` the map `Y(A) → Y(A/I)` is surjective.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.11.1, unnumbered.
Catalogue: rt-def-formal-smoothness. -/
def IsFormallySmoothPrestackNilpotent (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) : Prop :=
  ∀ (A : CommRingCat.{u}) (I : Ideal A), IsNilpotent I →
    Function.Surjective ((ringPoints Y).map (CommRingCat.ofHom (Ideal.Quotient.mk I)))

namespace ConnectiveCommAlgebraModel

variable {k : Type u} [Field k] (M : ConnectiveCommAlgebraModel k)

/-- A DG prestack `Y` (e.g. a DG indscheme) is formally smooth if every
`Y(τ^{≥-n-1}A) → Y(τ^{≥-n}A)` is surjective, and its classical truncation is formally
smooth: `Y(A) → Y(B)` is surjective for a map `A → B` of classical algebras that is
surjective with nilpotent kernel.
See more: gaitsgory-sheaves-of-categories, §2.4, prose.
Catalogue: rt-def-formally-smooth-dg-indscheme. -/
def IsFormallySmooth (Y : M.Alg ⥤ Type u) : Prop :=
  (∀ (n : ℕ) (A : M.Alg), Function.Surjective (Y.map (M.truncMap n A))) ∧
    ∀ ⦃A B : M.Coconn 0⦄ (f : A ⟶ B),
      Function.Surjective (M.H0.map ((M.ι 0).map f)).right.hom →
      IsNilpotent (RingHom.ker (M.H0.map ((M.ι 0).map f)).right.hom) →
        Function.Surjective (Y.map ((M.ι 0).map f))

end ConnectiveCommAlgebraModel

/-- A classical prestack `Y` is `ℵ₀`: a colimit `Y = colim_{n ∈ ℕ} Y_n` of
quasi-compact quasi-separated schemes along closed embeddings.
See more: gaitsgory-sheaves-of-categories, §2.4, prose.
Catalogue: rt-def-weakly-0-dg-indscheme. -/
def IsWeaklyAlephZero (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) : Prop :=
  ∃ X : IndPresentation Scheme.affinePoints Y, Nonempty (X.I ≌ ULift.{u} ℕ) ∧
    ∀ i, CompactSpace (X.X.obj i) ∧ QuasiSeparatedSpace (X.X.obj i)

namespace ConnectiveCommAlgebraModel

variable {k : Type u} [Field k] (M : ConnectiveCommAlgebraModel k)

/-- The classical truncation `^{cl}Y` of a DG prestack `Y`, as an absolute classical
prestack: `Spec R ↦ ⊔_{f : k → R} Y(R_f)`, `R_f` the classical `k`-algebra `(R, f)` as a
`0`-coconnective algebra (through the inverse of `H^0`).
See more: gaitsgory-sheaves-of-categories, §2.4, prose.
Catalogue: rt-def-weakly-0-dg-indscheme. -/
noncomputable def classicalTruncation (Y : M.Alg ⥤ Type u) :
    _root_.AlgebraicGeometry.AffineScheme.{u}ᵒᵖ ⥤ Type u :=
  haveI := M.isEquivalence_H0_coconn_zero
  _root_.AlgebraicGeometry.AffineScheme.Γ ⋙
  { obj R := Σ f : CommRingCat.of k ⟶ R,
      Y.obj ((M.ι 0).obj ((M.ι 0 ⋙ M.H0).inv.obj (Under.mk f)))
    map g := TypeCat.ofHom fun y => ⟨y.1 ≫ g,
      Y.map ((M.ι 0).map ((M.ι 0 ⋙ M.H0).inv.map
        (Under.homMk g : Under.mk y.1 ⟶ Under.mk (y.1 ≫ g)))) y.2⟩
    map_id R := by
      refine ConcreteCategory.hom_ext _ _ fun x => ?_
      obtain ⟨f, y⟩ := x
      have h : (Under.homMk (𝟙 R) : Under.mk f ⟶ Under.mk (f ≫ 𝟙 R)) =
          𝟙 (Under.mk f) := by
        ext; rfl
      refine Sigma.ext (Category.comp_id f) (heq_of_eq ?_)
      change Y.map ((M.ι 0).map ((M.ι 0 ⋙ M.H0).inv.map
        (Under.homMk (𝟙 R) : Under.mk f ⟶ Under.mk (f ≫ 𝟙 R)))) y = y
      rw [h, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id]
      rfl
    map_comp g g' := by
      refine ConcreteCategory.hom_ext _ _ fun x => ?_
      obtain ⟨f, y⟩ := x
      change (⟨f ≫ g ≫ g', _⟩ : Σ _, _) = ⟨(f ≫ g) ≫ g', _⟩
      have h : (Under.homMk (g ≫ g') : Under.mk f ⟶ Under.mk (f ≫ g ≫ g')) =
          (Under.homMk g : Under.mk f ⟶ Under.mk (f ≫ g)) ≫
            (Under.homMk g' : Under.mk (f ≫ g) ⟶ Under.mk ((f ≫ g) ≫ g')) := by
        ext; rfl
      rw [h, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
        CategoryTheory.Functor.map_comp]
      rfl }

/-- A DG indscheme `Y` is weakly `ℵ₀` if its classical truncation `^{cl}Y` is `ℵ₀`: a
colimit `^{cl}Y = colim_{n ∈ ℕ} Y_n` of quasi-compact quasi-separated schemes along closed
embeddings.
See more: gaitsgory-sheaves-of-categories, §2.4, prose.
Catalogue: rt-def-weakly-0-dg-indscheme. -/
def IsWeaklyAlephZero (Y : M.Alg ⥤ Type u) : Prop :=
  _root_.AlgebraicGeometry.IsWeaklyAlephZero (M.classicalTruncation Y)

end ConnectiveCommAlgebraModel

variable (k : Type u) [CommRing k]

/-- The loop space `X_F` of `X = Spec A`, as the functor `R ↦ X(R((t))) = Hom_k(A, R((t)))`
on commutative `k`-algebras, with `ψ : R → R'` acting on coefficients.
See more: ben-zvi-sakellaridis-venkatesh-relative, §7.2.1, unnumbered.
Catalogue: rt-def-loop-space. -/
noncomputable def loopSpace (A : Type u) [CommRing A] [Algebra k A] :
    CommAlgCat.{u} k ⥤ Type u where
  obj R := A →ₐ[k] LaurentSeries R
  map ψ := TypeCat.ofHom fun φ => (LaurentSeries.mapAlgHom ψ.hom).comp φ
  map_id R := by
    ext φ a n
    rfl
  map_comp ψ ψ' := by
    ext φ a n
    rfl

/-- The truncation `X^l(R) ⊆ X_F(R)` for the embedding `X ↪ V` with coordinates
`e : σ → A`: the loops lying in `t^{-l}V[[t]]`, i.e. every coordinate `φ(e s)` has no terms
below `t^{-l}`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §7.2.1, unnumbered.
Catalogue: rt-def-loop-space. -/
def loopSpaceTruncation {A : Type u} [CommRing A] [Algebra k A] {σ : Type*} (e : σ → A)
    (l : ℤ) (R : Type u) [CommRing R] [Algebra k R] : Set (A →ₐ[k] LaurentSeries R) :=
  {φ | ∀ s n, n < -l → (φ (e s)).coeff n = 0}

/-- The filtration `F_0 = R·1`, `F_{m+1} = Δ⁻¹(F_m ⊗ U + U ⊗ F_0)` of a Hopf
algebra `U`; `Spec U` is unipotent when it is exhaustive.
See more: ben-zvi-sakellaridis-venkatesh-relative, §7.3.1, prose.
Catalogue: rt-def-placid-case-x-f-g-o. -/
def _root_.HopfAlgebra.unipotentFiltration (R U : Type*) [CommRing R] [CommRing U]
    [HopfAlgebra R U] : ℕ → Submodule R U
  | 0 => Submodule.span R {1}
  | m + 1 => (LinearMap.range (TensorProduct.map (unipotentFiltration R U m).subtype
      (LinearMap.id : U →ₗ[R] U)) ⊔
    LinearMap.range (TensorProduct.map (LinearMap.id : U →ₗ[R] U)
      (Submodule.span R {(1 : U)}).subtype)).comap (Coalgebra.comul (R := R) (A := U))

/-- The points `lim_n Hom_k(B_n, R)` of `lim_n Spec B_n`, for a tower `B_n → B_{n+1}`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §7.3.1, prose.
Catalogue: rt-def-placid-case-x-f-g-o. -/
def proPoints (B : ℕ → Type u) [∀ n, CommRing (B n)] [∀ n, Algebra k (B n)]
    [∀ n, Algebra (B n) (B (n + 1))] [∀ n, IsScalarTower k (B n) (B (n + 1))] (R : Type u)
    [CommRing R] [Algebra k R] : Type u :=
  {x : ∀ n, B n →ₐ[k] R // ∀ n, (x (n + 1)).comp (IsScalarTower.toAlgHom k _ _) = x n}

/-- `lim_n Hom_k(B_n, R) → lim_n Hom_k(B_n, R')`, composition with `ψ : R → R'`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §7.3.1, prose.
Catalogue: rt-def-placid-case-x-f-g-o. -/
def proPoints.map (B : ℕ → Type u) [∀ n, CommRing (B n)] [∀ n, Algebra k (B n)]
    [∀ n, Algebra (B n) (B (n + 1))] [∀ n, IsScalarTower k (B n) (B (n + 1))]
    {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    (ψ : R →ₐ[k] R') (x : proPoints k B R) : proPoints k B R' :=
  ⟨fun n => ψ.comp (x.1 n), fun n => by rw [AlgHom.comp_assoc, x.2 n]⟩

/-- `R[[t]]/t^N → R'[[t]]/t^N`, `ψ : R → R'` on coefficients; it induces
`G_N(R) → G_N(R')` for `G_N = G(-[t]/t^N)`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §7.3.1, prose.
Catalogue: rt-def-placid-case-x-f-g-o. -/
noncomputable def truncatedArcMap (N : ℕ) {R R' : Type u} [CommRing R] [Algebra k R]
    [CommRing R'] [Algebra k R'] (ψ : R →ₐ[k] R') :
    PowerSeries R ⧸ Ideal.span {(PowerSeries.X : PowerSeries R) ^ N} →ₐ[k]
      PowerSeries R' ⧸ Ideal.span {(PowerSeries.X : PowerSeries R') ^ N} :=
  Ideal.quotientMapₐ _ (PowerSeries.mapAlgHom ψ) (Ideal.span_le.2 fun _ h => by
    rw [Set.mem_singleton_iff.1 h, SetLike.mem_coe, Ideal.mem_comap, map_pow,
      PowerSeries.mapAlgHom_apply, PowerSeries.map_X]
    exact Ideal.subset_span rfl)

variable {k} {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- `X = Spec A` with the right action `ρ` of `G = Spec H` is in the placid case: `X_F(R)` is
exhausted by increasing `X^l(R) = lim_n X^l_n(R)`, naturally in `R`, each `X^l` closed in
`X^{l+1}` (cut out by functions on the `X^{l+1}_n`), `X^l_n = Spec B^l_n` of
finite type, `X^l_{n+1} → X^l_n` a torsor for a unipotent group scheme `Spec U^l_n` over
`X^l_n`, and each `X^l` is `G_O`-stable with `G_O` acting on `X^l_n` through a (right)
action of `G_N = G(R[t]/t^N)`, natural in `R`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §7.3.1, prose.
Catalogue: rt-def-placid-case-x-f-g-o. -/
structure PlacidCase {A : Type u} [CommRing A] [Algebra k A] (ρ : RightCoaction k H A) where
  /-- The algebras `B^l_n` of the `X^l_n`. -/
  B : ℕ → ℕ → Type u
  [ring : ∀ l n, CommRing (B l n)]
  [alg : ∀ l n, Algebra k (B l n)]
  /-- The transition `X^l_{n+1} → X^l_n`, dually `B^l_n → B^l_{n+1}`. -/
  [trans : ∀ l n, Algebra (B l n) (B l (n + 1))]
  [tower : ∀ l n, IsScalarTower k (B l n) (B l (n + 1))]
  finiteType : ∀ l n, Algebra.FiniteType k (B l n)
  /-- The unipotent group scheme `Spec U^l_n` over `X^l_n`. -/
  U : ℕ → ℕ → Type u
  [uRing : ∀ l n, CommRing (U l n)]
  [hopf : ∀ l n, HopfAlgebra (B l n) (U l n)]
  unipotent : ∀ l n (x : U l n), ∃ m, x ∈ HopfAlgebra.unipotentFiltration (B l n) (U l n) m
  /-- Its action on `X^l_{n+1}`. -/
  coact : ∀ l n, RightCoaction (B l n) (U l n) (B l (n + 1))
  faithfullyFlat : ∀ l n, Module.FaithfullyFlat (B l n) (B l (n + 1))
  /-- The torsor condition `X^l_{n+1} ×_{X^l_n} U ≅ X^l_{n+1} ×_{X^l_n} X^l_{n+1}`. -/
  isTorsor : ∀ l n, Function.Bijective
    (Algebra.TensorProduct.productMap Algebra.TensorProduct.includeLeft (coact l n).coact)
  /-- The inclusion `X^l(R) ⊆ X_F(R)`. -/
  incl : ∀ l (R : CommAlgCat.{u} k), proPoints k (B l) R → (A →ₐ[k] LaurentSeries R)
  /-- `X^l → X_F` is a map of functors of `R`. -/
  incl_natural : ∀ l {R R' : CommAlgCat.{u} k} (ψ : R ⟶ R') (x : proPoints k (B l) R),
    (LaurentSeries.mapAlgHom ψ.hom).comp (incl l R x) =
      incl l R' (proPoints.map k (B l) ψ.hom x)
  incl_injective : ∀ l (R : CommAlgCat.{u} k), Function.Injective (incl l R)
  incl_mono : ∀ l (R : CommAlgCat.{u} k), Set.range (incl l R) ⊆ Set.range (incl (l + 1) R)
  /-- `X^l ⊆ X^{l+1}` is closed: cut out in `X^{l+1}(R)` by functions `S n ⊆ B^{l+1}_n`, the
  same for every `R`. -/
  incl_closed : ∀ l, ∃ S : ∀ n, Set (B (l + 1) n), ∀ (R : CommAlgCat.{u} k)
    (y : proPoints k (B (l + 1)) R),
    incl (l + 1) R y ∈ Set.range (incl l R) ↔ ∀ n, ∀ s ∈ S n, y.1 n s = 0
  exhaustive : ∀ (R : CommAlgCat.{u} k) (x : A →ₐ[k] LaurentSeries R),
    ∃ l, x ∈ Set.range (incl l R)
  /-- The level `N` with `G_O` acting on `X^l_n` through `G_N`. -/
  level : ℕ → ℕ → ℕ
  /-- The action of `G_N(R)` on `X^l_n(R)`. -/
  act : ∀ l n (R : CommAlgCat.{u} k),
    HopfAlgebra.Points k H
        (PowerSeries R ⧸ Ideal.span {(PowerSeries.X : PowerSeries R) ^ level l n}) →
      (B l n →ₐ[k] R) → (B l n →ₐ[k] R)
  /-- The action is natural in `R`: `G_N × X^l_n → X^l_n` is a map of functors. -/
  act_natural : ∀ l n {R R' : CommAlgCat.{u} k} (ψ : R ⟶ R') g (x : B l n →ₐ[k] R),
    act l n R' (HopfAlgebra.pointsMap k H (truncatedArcMap k (level l n) ψ.hom) g)
      (ψ.hom.comp x) = ψ.hom.comp (act l n R g x)
  /-- `x·1 = x`. -/
  act_one : ∀ l n (R : CommAlgCat.{u} k) (x : B l n →ₐ[k] R), act l n R 1 x = x
  /-- `x·(gh) = (x·g)·h`, a right action as `ρ` is. -/
  act_mul : ∀ l n (R : CommAlgCat.{u} k) g h (x : B l n →ₐ[k] R),
    act l n R (g * h) x = act l n R h (act l n R g x)
  /-- `X^l` is `G_O`-stable, `G_O` acting on `X^l_n` through `G_O → G_N`. -/
  incl_act : ∀ l (R : CommAlgCat.{u} k) (g : ArcGroup k H R) (x : proPoints k (B l) R), ∃ y,
    incl l R y = ρ.act (incl l R x) (ArcGroup.toLoopGroup k H R g) ∧
      ∀ n, y.1 n = act l n R (HopfAlgebra.pointsMap k H (Ideal.Quotient.mkₐ k _) g) (x.1 n)

attribute [instance] PlacidCase.ring PlacidCase.alg PlacidCase.trans PlacidCase.tower
  PlacidCase.uRing PlacidCase.hopf

namespace IndPresentation

variable {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u} (P : IndPresentation Scheme.affinePoints Y)
  {𝒟 : Type*} [Category 𝒟]

/-- `QCoh^co(W) = colim_i QCoh(W^i)` for an ind-scheme `W = colim_i W^i`, the colimit along the
direct images `QCoh(W^i) → QCoh(W^j)`.
See more: glc-iv-ambidexterity, Example 5.4.5.
Catalogue: rt-def-qcoh-co-ind-scheme-functor-w-indcoh-qcoh-co. -/
noncomputable def qcohCo (QCoh : Scheme.{u} ⥤ 𝒟) [HasColimit (P.X ⋙ QCoh)] : 𝒟 :=
  colimit (P.X ⋙ QCoh)

/-- `Ψ_W : IndCoh(W) = colim_i IndCoh(W^i) → colim_i QCoh(W^i) = QCoh^co(W)`, induced by the
`Ψ_{W^i}`, compatible with direct images (a natural transformation `Ψ : IndCoh ⟶ QCoh`).
See more: glc-iv-ambidexterity, Example 5.4.5.
Catalogue: rt-def-qcoh-co-ind-scheme-functor-w-indcoh-qcoh-co. -/
noncomputable def indCohToQCohCo {IndCoh QCoh : Scheme.{u} ⥤ 𝒟} (Ψ : IndCoh ⟶ QCoh)
    [HasColimit (P.X ⋙ IndCoh)] [HasColimit (P.X ⋙ QCoh)] :
    colimit (P.X ⋙ IndCoh) ⟶ colimit (P.X ⋙ QCoh) :=
  colimMap (Functor.whiskerLeft P.X Ψ)

end IndPresentation

end AlgebraicGeometry
