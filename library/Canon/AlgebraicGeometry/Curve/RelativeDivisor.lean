import Canon.AlgebraicGeometry.Divisor.LinearSystem
import Canon.AlgebraicGeometry.AbelianVariety.Dual
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

universe u
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite

namespace AlgebraicGeometry

variable {k : Type u} [Field k]

namespace Scheme

variable {X T : Scheme.{u}}

/-- A closed subscheme `D` (ideal sheaf `I`) of `X` is a relative effective Cartier divisor on
`π : X ⟶ T` if near every point `I` is generated on an affine open by a non-zero-divisor and
`D ⟶ T` is flat.
See more: Stacks Project, Tag 062T; Edixhoven, van der Geer, Moonen, Abelian Varieties; Kleiman, The
Picard scheme, arXiv:math/0504020, 3.
Catalogue: nt-def-relative-effective-cartier-divisor. -/
def IdealSheafData.IsRelativeEffectiveCartier (π : X ⟶ T) (I : X.IdealSheafData) : Prop :=
  (∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
    ∃ g ∈ nonZeroDivisors Γ(X, U.1), I.ideal U = Ideal.span {g}) ∧ Flat (I.subschemeι ≫ π)

/-- The relative effective Cartier divisors on `X/T`, as their ideal sheaves.
See more: Stacks Project, Tag 062T; Edixhoven, van der Geer, Moonen, Abelian Varieties; Kleiman, The
Picard scheme, arXiv:math/0504020, 3.
Catalogue: nt-def-relative-effective-cartier-divisor. -/
def Hom.RelativeEffectiveCartierDivisor (π : X ⟶ T) : Type u :=
  {I : X.IdealSheafData // I.IsRelativeEffectiveCartier π}

namespace Hom.RelativeEffectiveCartierDivisor

variable {π : X ⟶ T}

/-- `D ≤ D'` if `D ⊆ D'` as subschemes of `X`, i.e. `I(D) ⊇ I(D')`.
Original citation: Milne, Abelian Varieties, §3.
See more: Kleiman, The Picard scheme, arXiv:math/0504020.
Catalogue: nt-not-order-relation-d-d-on-relative-effective-divisors. -/
instance : PartialOrder π.RelativeEffectiveCartierDivisor :=
  PartialOrder.lift (fun D ↦ OrderDual.toDual D.1) fun _ _ h ↦
    Subtype.ext (OrderDual.toDual.injective h)

/-- `D` has degree `r`: every fibre `D_t ⊆ X_t` has `dim_{κ(t)} Γ(D_t, 𝒪_{D_t}) = r`; for a family
of curves `D_t` is an effective divisor `Σ n_i P_i` and this is `Σ n_i [κ(P_i) : κ(t)]`.
Original citation: Milne, Abelian Varieties, §3.
See more: Kleiman, The Picard scheme, arXiv:math/0504020.
Catalogue: nt-def-degree-of-a-relative-divisor. -/
def HasDegree (D : π.RelativeEffectiveCartierDivisor) (r : ℕ) : Prop :=
  ∀ t : T, letI := ((ΓSpecIso (T.residueField t)).inv ≫
      ((D.1.subschemeι ≫ π).fiberToSpecResidueField t).appTop).hom.toAlgebra
    Module.rank (T.residueField t) Γ((D.1.subschemeι ≫ π).fiber t, ⊤) = r

/-- `D` is split if it is a sum of sections of `π`, `D = Σ_i s_i(T)`: the ideal of `D` is the
product of the ideals of the closed subschemes `s_i(T)`, equal `s_i` giving the multiplicities.
Convention: Milne asks only that the support of `D` is the union of the `s_i(T)`, and his
Proposition 3.11 draws the sum from it. Over a base with nilpotents the support does not suffice
(`x² = ε` on the line over `k[ε]` has the support of the zero section, but is no sum of sections),
so the sum is asked here. On the line over an integral domain both say the same.
Original citation: Milne, Abelian Varieties, §3.
See more: Kleiman, The Picard scheme, arXiv:math/0504020.
Catalogue: nt-def-split-divisor. -/
def IsSplit (D : π.RelativeEffectiveCartierDivisor) : Prop :=
  ∃ (n : ℕ) (s : Fin n → (T ⟶ X)), (∀ i, s i ≫ π = 𝟙 T) ∧ D.1 = ∏ i, (s i).ker

end Hom.RelativeEffectiveCartierDivisor

/-- Original citation: Milne, Abelian Varieties, §1. See more: Stacks Project, Tag 0AYR; Tag 0C1Z (proof); García Barroso, González Pérez,
Popescu-Pampu, The combinatorics of plane curve singularities, arXiv:1909.06974, Definition 2.26.
Catalogue: nt-def-degree-of-a-line-bundle-on-a-curve. -/
noncomputable def Modules.degree (C : Over (Spec (.of k)))
    [EnoughInjectives (SheafOfModules.{u} C.left.ringCatSheaf)] (L : C.left.Modules) : ℤ :=
  Modules.eulerChar C L - Modules.eulerChar C (SheafOfModules.unit _)

/-- `Pic⁰(C)`: the classes of invertible sheaves of degree zero.
Original citation: Milne, Abelian Varieties, §1.
See more: Stacks Project, Tag 0AYR; Tag 0C1Z (proof); García Barroso, González Pérez, Popescu-Pampu,
The combinatorics of plane curve singularities, arXiv:1909.06974, Definition 2.26.
Catalogue: nt-def-degree-of-a-line-bundle-on-a-curve. -/
def picDegreeZero (C : Over (Spec (.of k)))
    [EnoughInjectives (SheafOfModules.{u} C.left.ringCatSheaf)] : Set C.left.Pic :=
  {c | ∃ (L : C.left.Modules) (hL : L.IsInvertible), c = Pic.mk L hL ∧ Modules.degree C L = 0}

end Scheme

/-- The symmetric power `C^(r) = C^r / S_r`: a `k`-scheme with a quotient map `C^r ⟶ C^(r)` for
the action of `S_r` permuting the factors (`pr_i ∘ σ = pr_{σ⁻¹ i}`); its points are the
effective divisors `Σ P_i` of degree `r`.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version), Ch. XIV §2
opening, (14.8).
See more: Frenkel–Gaitsgory–Kazhdan–Vilonen, Geometric realization of Whittaker functions, §3.3.
See more: Gaitsgory, Recent progress in geometric Langlands theory, §1.1.1.
Original citation: Gaitsgory, On a vanishing conjecture appearing in the geometric Langlands correspondence.
See more: Gaitsgory, On a vanishing conjecture appearing in the geometric Langlands, §4.9.
Catalogue: nt-con-symmetric-power-of-a-curve. -/
structure CurveSymmetricPower (C : Over (Spec (.of k))) (r : ℕ) where
  /-- The scheme `C^(r)`. -/ obj : Over (Spec (.of k))
  /-- `S_r` acting on `C^r`. -/ action : Equiv.Perm (Fin r) →* Aut (∏ᶜ fun _ : Fin r ↦ C)
  /-- `σ` permutes the factors. -/ action_π (σ : Equiv.Perm (Fin r)) (i : Fin r) :
    (action σ).hom ≫ Pi.π _ i = Pi.π (fun _ : Fin r ↦ C) (σ⁻¹ i)
  /-- The quotient map `(P_i) ↦ Σ P_i`. -/ quotient : (∏ᶜ fun _ : Fin r ↦ C) ⟶ obj
  /-- `C^(r)` is the quotient. -/ isGroupQuotient :
    IsGroupQuotient (f := (∏ᶜ fun _ : Fin r ↦ C).hom) (g := obj.hom) action quotient

/-- The universal divisor `D_can` on `C × C^(r) / C^(r)`: its pullback to `C × C^r` is
`Σ_i s_i(C^r)` (product of ideals), `s_i(P_1, …, P_r) = (P_i, P_1, …, P_r)`.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version), (14.8)-(14.9),
(14.17)-(14.18).
Catalogue: nt-con-universal-tautological-divisor-on-the-symmetric-power-of-a-c. -/
structure CurveSymmetricPower.UniversalDivisor {C : Over (Spec (.of k))} {r : ℕ}
    (S : CurveSymmetricPower C r) where
  /-- The divisor `D_can`. -/ divisor : (snd C S.obj).left.RelativeEffectiveCartierDivisor
  /-- Its pullback to `C × C^r` is `Σ_i s_i(C^r)`. -/ comap_eq :
    divisor.1.comap (C ◁ S.quotient).left =
      ∏ i : Fin r, (lift (Pi.π (fun _ : Fin r ↦ C) i) (𝟙 _)).left.ker

/-- Original citation: Milne, Abelian Varieties, §3. See more: Kleiman, The Picard scheme, arXiv:math/0504020, Definition 3.6; Exercise 3.8; Stacks
Project, Tag 0B9C.
Catalogue: nt-not-divisor-functor-div-r-c. -/
structure DivisorFunctor (C : Over (Spec (.of k))) (r : ℕ) where
  /-- The functor. -/ functor : (Over (Spec (.of k)))ᵒᵖ ⥤ Type (u + 1)
  /-- Its values. -/ equiv (T : Over (Spec (.of k))) :
    functor.obj (op T) ≃ {D : (snd C T).left.RelativeEffectiveCartierDivisor // D.HasDegree r}
  /-- Pullback. -/ comap_equiv {T T' : Over (Spec (.of k))} (g : T' ⟶ T) (x : functor.obj (op T)) :
    (equiv T' (functor.map g.op x)).1.1 = (equiv T x).1.1.comap (C ◁ g).left

/-- The subfunctor `Div^E_C ⊆ Div^r_C` (the linear system `|E|`): `D` with `D_t ∼ E` for all `t`,
in Milne's global form `L(D) ≅ p^*L(E) ⊗ q^*M` for an invertible `𝒪_T`-module `M` (`p`, `q` the
projections of `C × T`, `L(-)` a line bundle with canonical section; it agrees with the fibrewise
`L(D_t) ≅ L(E)_t` on reduced `T`). `E` is any effective divisor on `C`, of any degree.
Original citation: Milne, Abelian Varieties, Exercise 3.14.
See more: Kleiman, The Picard scheme, arXiv:math/0504020, Definition 3.12; Looijenga, Riemann
Surfaces, Definition 5.4 (`∼`).
Catalogue: nt-not-linear-system-as-a-subfunctor-of-the-divisor-functor. -/
structure DivisorFunctor.LinearSystem {C : Over (Spec (.of k))} {r : ℕ} (F : DivisorFunctor C r)
    (E : C.hom.RelativeEffectiveCartierDivisor) where
  /-- The subfunctor. -/ subfunctor : Subfunctor F.functor
  /-- Its values. -/ obj_eq (T : Over (Spec (.of k))) : subfunctor.obj (op T) =
    {x | ∃ (LD : (F.equiv T x).1.1.LineBundleWithSection) (LE : E.1.LineBundleWithSection)
      (M : T.left.Modules), M.IsInvertible ∧ Nonempty (LD.L ≅ Scheme.Modules.tensorObj
        ((Scheme.Modules.pullback (fst C T).left).obj LE.L)
        ((Scheme.Modules.pullback (snd C T).left).obj M))}

variable [∀ X : Scheme.{u}, EnoughInjectives (SheafOfModules.{u} X.ringCatSheaf)]

/-- The degree `deg(L_t)` of the fibre over `t ∈ T` of an `𝒪`-module `L` on `C × T`.
Original citation: Milne, Abelian Varieties, §4.
See more: Stacks Project, Tag 0AYQ.
Catalogue: nt-not-relative-picard-functor-pic-r-c. -/
noncomputable def Scheme.Modules.fiberDegree {C T : Over (Spec (.of k))}
    (L : (C ⊗ T).left.Modules) (t : T.left) : ℤ :=
  Scheme.Modules.degree (Over.mk ((snd C T).left.fiberToSpecResidueField t))
    ((Scheme.Modules.pullback ((snd C T).left.fiberι t)).obj L)

/-- `Pic^r_C(T)`: invertible `L` on `C × T` with `deg(L_t) = r` for all `t`, modulo
`L ~ L' ⊗ q^*M` for invertible `M` on `T`.
See more: Kleiman, The Picard scheme, arXiv:math/0504020, Definition 2.2; Exercise 6.21 (degree m);
Definition 4.6 (Abel map); Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-not-relative-picard-functor-pic-r-c. -/
def CurvePicardClasses (C : Over (Spec (.of k))) (r : ℤ) (T : Over (Spec (.of k))) :
    Type (u + 1) :=
  Quot fun L L' : {L : (C ⊗ T).left.Modules // L.IsInvertible ∧ ∀ t, L.fiberDegree t = r} ↦
    ∃ M : T.left.Modules, M.IsInvertible ∧ Nonempty (L.1 ≅
      Scheme.Modules.tensorObj L'.1 ((Scheme.Modules.pullback (snd C T).left).obj M))

/-- See more: Kleiman, The Picard scheme, arXiv:math/0504020, Definition 2.2; Exercise 6.21 (degree
m); Definition 4.6 (Abel map); Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-not-relative-picard-functor-pic-r-c. -/
structure CurvePicardFunctor (C : Over (Spec (.of k))) (r : ℤ) where
  /-- The functor. -/ functor : (Over (Spec (.of k)))ᵒᵖ ⥤ Type (u + 1)
  /-- Its values. -/ equiv (T : Over (Spec (.of k))) : functor.obj (op T) ≃ CurvePicardClasses C r T
  /-- Pullback. -/ map_mk {T T' : Over (Spec (.of k))} (g : T' ⟶ T) (L) : ∃ L',
    equiv T' (functor.map g.op ((equiv T).symm (Quot.mk _ L))) = Quot.mk _ L' ∧
      Nonempty (L'.1 ≅ (Scheme.Modules.pullback (C ◁ g).left).obj L.1)

/-- `P⁰_C`: families of degree-zero invertible sheaves modulo trivial families, a functor to
abelian groups, the sum represented by the tensor product.
See more: Kleiman, The Picard scheme, arXiv:math/0504020, Definition 2.2; Exercise 6.21 (m = 0);
Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-def-the-functor-p-0-c-of-families-of-degree-zero-invertible-shea. -/
structure DegreeZeroPicardFunctor (C : Over (Spec (.of k))) extends CurvePicardFunctor C 0 where
  /-- The group law. -/ [addCommGroup (T : Over (Spec (.of k))) : AddCommGroup (functor.obj (op T))]
  /-- Pullback is additive. -/ map_add {T T' : Over (Spec (.of k))} (g : T' ⟶ T)
    (x y : functor.obj (op T)) : functor.map g.op (x + y) = functor.map g.op x + functor.map g.op y
  /-- The sum is the tensor product. -/ equiv_add (T : Over (Spec (.of k)))
    (x y : functor.obj (op T)) (L L') : equiv T x = Quot.mk _ L → equiv T y = Quot.mk _ L' →
      ∃ L'', equiv T (x + y) = Quot.mk _ L'' ∧ Nonempty (L''.1 ≅ Scheme.Modules.tensorObj L.1 L'.1)

attribute [instance] DegreeZeroPicardFunctor.addCommGroup

/-- The natural transformation `Div^r_C ⟶ Pic^r_C`, `D ↦ [L(D)]`.
See more: Kleiman, The Picard scheme, arXiv:math/0504020, Definition 2.2; Exercise 6.21 (degree m);
Definition 4.6 (Abel map); Edixhoven, van der Geer, Moonen, Abelian Varieties.
Catalogue: nt-con-natural-transformation-from-the-divisor-functor-to-the-picar. -/
structure DivisorFunctor.ToPicard {C : Over (Spec (.of k))} {r : ℕ} (F : DivisorFunctor C r)
    (P : CurvePicardFunctor C r) where
  /-- The transformation. -/ app : F.functor ⟶ P.functor
  /-- `D ↦ [L(D)]`. -/ app_equiv (T : Over (Spec (.of k))) (x : F.functor.obj (op T))
    (LD : (F.equiv T x).1.1.LineBundleWithSection) :
    ∃ L, P.equiv T (app.app (op T) x) = Quot.mk _ L ∧ Nonempty (L.1 ≅ LD.L)

end AlgebraicGeometry
