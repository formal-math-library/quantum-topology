import Canon.AlgebraicTopology.Quasicategory.Deformation.SquareZero
import Canon.AlgebraicTopology.Spectrum.RingSpectrum.Algebra
import Canon.AlgebraicTopology.Quasicategory.TStructure
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Kaehler.Basic

universe w u u' v'

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Pretriangulated

noncomputable section

namespace SSet

variable {C : SSet.{u}} (q : C ⟶ assNerve.{u}) (H : Type u') [Category.{v'} H] [Preadditive H]
  [HasZeroObject H] [HasShift H ℤ] [∀ n : ℤ, (shiftFunctor H n).Additive] [Pretriangulated H]

/-- The standing hypotheses of HA 7.4.1.18: a monoidal ∞-category `q : C^⊗ ⟶ N(Assoc^⊗)` whose
underlying `C` is stable and presentable, `⊗` preserving small colimits separately in each
variable, and a t-structure `t` on a pretriangulated `H` with an equivalence `hC ⥤ H` carrying
fiber squares to distinguished triangles, such that `1 ∈ C≥0` and `C≥0 ⊗ C≥0 ⊆ C≥0`.
See more: Lurie, Higher Algebra, Definition 7.4.1.18.
Catalogue: ht-def-n-connective-extension. -/
structure StableMonoidalTStructure where
  isMonoidal : IsMonoidalInfinityCategory q
  /-- The unit `1` and the tensor product `⊗`. -/
  tensorUnit : MonoidalTensorUnit q
  isStable : IsStableCategory (monoidalUnderlying q)
  isPresentable : IsPresentable.{w} (monoidalUnderlying q)
  preservesColimits : PreservesSmallColimitsSeparately.{w} tensorUnit.tensor
  /-- The identification `hC ⥤ H`. -/
  toHo : hoFunctor.obj (monoidalUnderlying q) ⥤ H
  isEquivalence : toHo.IsEquivalence
  distinguished ⦃x y z : (monoidalUnderlying q) _⦋0⦌⦄ (k : Edge x y) (f : Edge y z) :
    IsFiberOf k.edge f.edge → ∃ δ : toHo.obj (hoObj z) ⟶ (toHo.obj (hoObj x))⟦(1 : ℤ)⟧,
      Triangle.mk (toHo.map (Truncated.HomotopyCategory.homMk k.toTruncated))
        (toHo.map (Truncated.HomotopyCategory.homMk f.toTruncated)) δ ∈ distTriang H
  /-- The t-structure, on `H ≃ hC`, in Mathlib's cohomological indexing. -/
  t : Triangulated.TStructure H
  unit_le : t.le 0 (toHo.obj (hoObj tensorUnit.unit))
  tensor_le (x y : (monoidalUnderlying q) _⦋0⦌) : t.le 0 (toHo.obj (hoObj x)) →
    t.le 0 (toHo.obj (hoObj y)) → t.le 0 (toHo.obj (hoObj (tensorUnit.tensor.app _ (x, y))))

variable {q H} (E : StableMonoidalTStructure.{w} q H)

/-- `x ∈ C≥n` (homological indexing): the image of `x` in `H` lies in `t.le (-n)`.
See more: Lurie, Higher Algebra, Definition 7.4.1.18.
Catalogue: ht-def-n-connective-extension. -/
def StableMonoidalTStructure.homologicalGE (n : ℤ) (x : (monoidalUnderlying q) _⦋0⦌) : Prop :=
  E.t.le (-n) (E.toHo.obj (hoObj x))

/-- `x ∈ C≤n` (homological indexing): the image of `x` in `H` lies in `t.ge (-n)`.
See more: Lurie, Higher Algebra, Definition 7.4.1.18.
Catalogue: ht-def-n-small-extension. -/
def StableMonoidalTStructure.homologicalLE (n : ℤ) (x : (monoidalUnderlying q) _⦋0⦌) : Prop :=
  E.t.ge (-n) (E.toHo.obj (hoObj x))

/-- A map `f : A ⟶ B` of `Alg(C)` is an *`n`-connective extension*: `A ∈ C≥0` and
`fib(f) ∈ C≥n` (a fiber of `θ(f)` in `C`).
See more: Lurie, Higher Algebra, Definition 7.4.1.18.
Catalogue: ht-def-n-connective-extension. -/
def StableMonoidalTStructure.IsNConnectiveExtension (n : ℕ)
    (f : (assocAlgebras q : SSet.{u}) _⦋1⦌) : Prop :=
  E.homologicalGE 0 ((assocAlgebraForget q).app _ ((assocAlgebras q : SSet.{u}).δ 1 f)) ∧
    ∃ j, IsFiberOf j ((assocAlgebraForget q).app _ f) ∧
      E.homologicalGE n ((monoidalUnderlying q).δ 1 j)

/-- An *`n`-small extension*: `A ∈ C≥0`, `fib(f) ∈ C≥n ∩ C≤2n`, and the multiplication
`I ⊗ I ⟶ I` of the fiber `I = A ×_B 0` in `Alg^nu(C)` (along the restriction `f|nu`) is
nullhomotopic: `m_I` is a coCartesian `c` over `[0, 1]` followed by `g` with `[g] = 0` in `H`.
See more: Lurie, Higher Algebra, Definition 7.4.1.18.
Catalogue: ht-def-n-small-extension. -/
def StableMonoidalTStructure.IsNSmallExtension (n : ℕ)
    (f : (assocAlgebras q : SSet.{u}) _⦋1⦌) : Prop :=
  E.homologicalGE 0 ((assocAlgebraForget q).app _ ((assocAlgebras q : SSet.{u}).δ 1 f)) ∧
  (∃ j, IsFiberOf j ((assocAlgebraForget q).app _ f) ∧
    E.homologicalGE n ((monoidalUnderlying q).δ 1 j) ∧
      E.homologicalLE (2 * n) ((monoidalUnderlying q).δ 1 j)) ∧
  ∃ (I A' Z B' : (nonunitalAssocAlgebras q : SSet.{u}) _⦋0⦌) (i : Edge I A') (f' : Edge A' B')
    (z : Edge I Z) (g : Edge Z B') (h : Edge I B') (τ₁ : Edge.CompStruct z g h)
    (τ₂ : Edge.CompStruct i f' h),
    IsZeroVertex _ Z ∧ IsPullbackSquare τ₁ τ₂ ∧
    ((nonunitalAssocAlgebras q).ι ≫ pullback.fst _ _).app _ f'.edge =
      ((assocAlgebras q).ι ≫ pullback.fst _ _ ≫
        (pre (nonunitalSuboperad (𝟙 assNerve.{u} ≫ assProj)).ι).app C).app _ f ∧
    ∃ (e : (nonunitalSuboperad (𝟙 assNerve.{u} ≫ assProj) : SSet.{u}) _⦋1⦌) (c : C _⦋1⦌)
      (m : (monoidalUnderlying q) _⦋1⦌) (σ : C _⦋2⦌),
      e.1 = assEdge (Ass.ofOrdering (m := 2) [0, 1] (by decide)) ∧ IsCocartesianEdge q c ∧
      q.app _ c = assEdge (Ass.ofOrdering (m := 2) [0, 1] (by decide)) ∧ C.δ 2 σ = c ∧
      C.δ 0 σ = (monoidalι q).app _ m ∧ C.δ 1 σ = (relativeFunctorSpace.toHom I.1).app _ e ∧
      E.toHo.map (Truncated.HomotopyCategory.homMk (Edge.mk' m).toTruncated) = 0

/-- `Fun^{n-con}(Δ¹, Alg(C))`: the full subcategory of `Fun(Δ¹, Alg(C))` on the `n`-connective
extensions.
See more: Lurie, Higher Algebra, §7.4.1, unnumbered, immediately following Definition 7.4.1.18.
Catalogue: ht-con-categories-of-n-connective-and-n-small-extensions. -/
def StableMonoidalTStructure.nConnectiveExtensions (n : ℕ) :
    ((ihom Δ[1]).obj (assocAlgebras q : SSet.{u})).Subcomplex :=
  fullSubcomplex _ fun v => E.IsNConnectiveExtension n (edgeOfArrowVertex v)

/-- `Fun^{n-sm}(Δ¹, Alg(C))`: the full subcategory on the `n`-small extensions (contained in
`Fun^{n-con}(Δ¹, Alg(C))`).
See more: Lurie, Higher Algebra, §7.4.1, unnumbered, immediately following Definition 7.4.1.18.
Catalogue: ht-con-categories-of-n-connective-and-n-small-extensions. -/
def StableMonoidalTStructure.nSmallExtensions (n : ℕ) :
    ((ihom Δ[1]).obj (assocAlgebras q : SSet.{u})).Subcomplex :=
  fullSubcomplex _ fun v => E.IsNSmallExtension n (edgeOfArrowVertex v)

/-- The derivation `d = (A, η)` ends at `X ∈ T` over `A` with `P(G(X))`, where
`G(X) = (A ⊕ M[1] ⟶ A)` is the arrow of `T ⟶ Fun(Δ¹, X)`.
See more: Lurie, Higher Algebra, Notation 7.4.1.22.
Catalogue: ht-def-der-n-con-connective-derivations. -/
def IsDerivationModule {X T : SSet.{u}} {G : T ⟶ (ihom Δ[1]).obj X}
    (hG : IsTangentBundle.{w} X G) (d : (derivations hG) _⦋0⦌) (P : X _⦋1⦌ → Prop) : Prop :=
  let m : Σ σ : Δ[0] ⟶ Δ[1], (tangentCorrespondencePresheaf X G).toFunctor.obj (.op (Over.mk σ)) :=
    (homOfVertex ((pullback.fst ((ihom Δ[1]).map (tangentCorrespondence.proj X G hG))
      (curry (𝟙 (Δ[1] ⊗ X)))).app _ d)).app _ (stdSimplex.obj₀Equiv.symm 1)
  ∃ x : (fiberOverOne m.1 : SSet.{u}) _⦋0⦌,
    P (edgeOfArrowVertex (G.app _ ((show (fiberOverOne m.1 : SSet.{u}) ⟶ T from m.2.1.2).app _ x)))

variable {T : SSet.{u}} {G : T ⟶ (ihom Δ[1]).obj (assocAlgebras q : SSet.{u})}
  (hG : IsTangentBundle.{w} _ G)

/-- `Der^{n-con} ⊆ Der(Alg(C))`: the derivations `(A, η : L_A ⟶ M[1])` with `A ∈ C≥0` and
`M ∈ C≥n`, i.e. `M[1] = fib(θ(G(X))) ∈ C≥n+1`.
See more: Lurie, Higher Algebra, Notation 7.4.1.22.
Catalogue: ht-def-der-n-con-connective-derivations. -/
def StableMonoidalTStructure.connectiveDerivations (n : ℕ) : (derivations hG).Subcomplex :=
  fullSubcomplex _ fun d => E.homologicalGE 0 ((assocAlgebraForget q).app _
    ((pullback.snd ((ihom Δ[1]).map (tangentCorrespondence.proj _ G hG))
      (curry (𝟙 (Δ[1] ⊗ _)))).app _ d)) ∧ IsDerivationModule hG d fun e =>
    ∃ j, IsFiberOf j ((assocAlgebraForget q).app _ e) ∧
      E.homologicalGE (n + 1) ((monoidalUnderlying q).δ 1 j)

/-- `Der^{n-sm} ⊆ Der^{n-con}`: moreover `M ∈ C≤2n`, i.e. `M[1] ∈ C≤2n+1`.
See more: Lurie, Higher Algebra, Notation 7.4.1.22.
Catalogue: ht-def-der-n-con-connective-derivations. -/
def StableMonoidalTStructure.smallDerivations (n : ℕ) : (derivations hG).Subcomplex :=
  fullSubcomplex _ fun d => E.homologicalGE 0 ((assocAlgebraForget q).app _
    ((pullback.snd ((ihom Δ[1]).map (tangentCorrespondence.proj _ G hG))
      (curry (𝟙 (Δ[1] ⊗ _)))).app _ d)) ∧ IsDerivationModule hG d fun e =>
    ∃ j, IsFiberOf j ((assocAlgebraForget q).app _ e) ∧
      E.homologicalGE (n + 1) ((monoidalUnderlying q).δ 1 j) ∧
        E.homologicalLE (2 * n + 1) ((monoidalUnderlying q).δ 1 j)

variable (Tc : LittleCubesTower.{u}) {k : ℕ∞} (qk : C ⟶ Tc.ekOperad k) (hk : ((1 : ℕ) : ℕ∞) ≤ k)

/-- `Assoc^⊗ →s E_1^⊗ → E_k^⊗`, along which `θ : Alg^{(k)}(C) → Alg(C)` restricts.
See more: Lurie, Higher Algebra, Notation 7.4.1.25.
Catalogue: ht-con-ek-algebra-objects-alg-k-c-forgetful-functor-and-n-small-ext. -/
def LittleCubesTower.assToEk : assNerve.{u} ⟶ Tc.ekOperad k := Tc.assSection ≫ (Tc.ekMap hk).1

/-- `Alg^{(k)}(C) = Alg_{/E_k}(C)`: the sections of `qk : C^⊗ ⟶ E_k^⊗` preserving inert edges.
See more: Lurie, Higher Algebra, Notation 7.4.1.25.
Catalogue: ht-con-ek-algebra-objects-alg-k-c-forgetful-functor-and-n-small-ext. -/
def ekAlgebraObjects : (relativeFunctorSpace (𝟙 (Tc.ekOperad k)) qk).Subcomplex :=
  edgePreservingFunctors (𝟙 (Tc.ekOperad k)) qk (IsInertOver (Tc.ekProj k))
    (IsInertOver (qk ≫ Tc.ekProj k))

/-- The monoidal ∞-category `C'^⊗ = C^⊗ ×_{E_k^⊗} Assoc^⊗ ⟶ N(Assoc^⊗)` underlying `qk`, whose
`Alg(C')` is `Alg_{E_1/E_k}(C)`.
See more: Lurie, Higher Algebra, Notation 7.4.1.25.
Catalogue: ht-con-ek-algebra-objects-alg-k-c-forgetful-functor-and-n-small-ext. -/
abbrev ekAssocRestriction : pullback qk (Tc.assToEk hk) ⟶ assNerve.{u} := pullback.snd _ _

/-- `θ(a) = a'`: the `m`-simplex `a'` of `Alg(C')` is the restriction of `a` along
`Assoc^⊗ ⟶ E_k^⊗` (equal underlying functors `Assoc^⊗ ⟶ C^⊗`).
See more: Lurie, Higher Algebra, Notation 7.4.1.25.
Catalogue: ht-con-ek-algebra-objects-alg-k-c-forgetful-functor-and-n-small-ext. -/
def IsEkForget {m : ℕ} (a : (ekAlgebraObjects Tc qk : SSet.{u}) _⦋m⦌)
    (a' : (assocAlgebras (ekAssocRestriction Tc qk hk) : SSet.{u}) _⦋m⦌) : Prop :=
  ((assocAlgebras (ekAssocRestriction Tc qk hk)).ι ≫ pullback.fst _ _ ≫
      (ihom assNerve.{u}).map (pullback.fst qk (Tc.assToEk hk))).app _ a' =
    ((ekAlgebraObjects Tc qk).ι ≫ pullback.fst _ _ ≫ (pre (Tc.assToEk hk)).app C).app _ a

variable {Tc qk hk} (E' : StableMonoidalTStructure.{w} (ekAssocRestriction Tc qk hk) H)

/-- A map `f` of `Alg^{(k)}(C)` is an *`n`-small extension* if `θ(f)` is one in `Alg(C)`.
See more: Lurie, Higher Algebra, Notation 7.4.1.25.
Catalogue: ht-con-ek-algebra-objects-alg-k-c-forgetful-functor-and-n-small-ext. -/
def StableMonoidalTStructure.IsEkNSmallExtension (n : ℕ)
    (f : (ekAlgebraObjects Tc qk : SSet.{u}) _⦋1⦌) : Prop :=
  ∃ f', IsEkForget Tc qk hk f f' ∧ E'.IsNSmallExtension n f'

/-- `Fun^{n-sm}(Δ¹, Alg^{(k)}(C))`: the full subcategory on the `n`-small extensions.
See more: Lurie, Higher Algebra, Notation 7.4.1.25.
Catalogue: ht-con-ek-algebra-objects-alg-k-c-forgetful-functor-and-n-small-ext. -/
def StableMonoidalTStructure.ekNSmallExtensions (n : ℕ) :
    ((ihom Δ[1]).obj (ekAlgebraObjects Tc qk : SSet.{u})).Subcomplex :=
  fullSubcomplex _ fun v => E'.IsEkNSmallExtension n (edgeOfArrowVertex v)

/-- `Der^{(k)}_{n-sm} ⊆ Der^{(k)} = Der(Alg^{(k)}(C))`: `(A, η : L^{(k)}_A ⟶ M[1])` with `θ(A)`
connective and `M ∈ C≥n ∩ C≤2n` (`M[1] = fib(θ(G(X))) ∈ C≥n+1 ∩ C≤2n+1`).
See more: Lurie, Higher Algebra, Notation 7.4.1.25.
Catalogue: ht-con-ek-cotangent-complex-l-a-k-der-k-and-der-k-n-sm. -/
def StableMonoidalTStructure.ekSmallDerivations (n : ℕ)
    {G : T ⟶ (ihom Δ[1]).obj (ekAlgebraObjects Tc qk : SSet.{u})}
    (hG : IsTangentBundle.{w} _ G) :
    (derivations hG).Subcomplex :=
  fullSubcomplex _ fun d => (∃ a, IsEkForget Tc qk hk ((pullback.snd ((ihom Δ[1]).map
      (tangentCorrespondence.proj _ G hG)) (curry (𝟙 (Δ[1] ⊗ _)))).app _ d) a ∧
      E'.homologicalGE 0 ((assocAlgebraForget _).app _ a)) ∧
    IsDerivationModule hG d fun e => ∃ e', IsEkForget Tc qk hk e e' ∧
      ∃ j, IsFiberOf j ((assocAlgebraForget _).app _ e') ∧
        E'.homologicalGE (n + 1) ((monoidalUnderlying _).δ 1 j) ∧
          E'.homologicalLE (2 * n + 1) ((monoidalUnderlying _).δ 1 j)

end SSet

namespace KaehlerDifferential

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
  [IsCentralScalar R M]

/-- The square-zero extension `R̃ = M̃ ×_{Ω_R} R` of `R` attached to an extension
`0 → M → M̃ →π Ω_R → 0` (a class in `Ext¹_R(Ω_R, M)`): the pairs `(r, m̃)` with `π m̃ = d r`,
a subring of `R ⊕ M̃` with `(r, m̃)(r', m̃') = (rr', r m̃' + r' m̃)`.
See more: Lurie, Higher Algebra, §7.4.1, unnumbered.
See more: Lurie, Higher Algebra, p. 1335-1336, prose.
Catalogue: ht-con-square-zero-extension-of-r-by-m-associated-to-a-class-in-ext. -/
def squareZeroPullback (π : M →ₗ[R] Ω[R⁄ℤ]) : Subring (TrivSqZeroExt R M) where
  carrier := {x | π x.snd = D ℤ R x.fst}
  mul_mem' {a b} (ha : π _ = _) (hb : π _ = _) := show π _ = _ by
    rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul, op_smul_eq_smul, map_add, map_smul,
      map_smul, ha, hb, Derivation.leibniz]
  one_mem' := show π _ = _ by
    simp only [TrivSqZeroExt.snd_one, map_zero, TrivSqZeroExt.fst_one, Derivation.map_one_eq_zero]
  add_mem' {a b} (ha : π _ = _) (hb : π _ = _) := show π _ = _ by
    simp only [TrivSqZeroExt.snd_add, map_add, ha, hb, TrivSqZeroExt.fst_add]
  zero_mem' := show π _ = _ by
    simp only [TrivSqZeroExt.snd_zero, map_zero, TrivSqZeroExt.fst_zero]
  neg_mem' {a} (ha : π _ = _) := show π _ = _ by
    simp only [TrivSqZeroExt.snd_neg, map_neg, ha, TrivSqZeroExt.fst_neg]

end KaehlerDifferential
