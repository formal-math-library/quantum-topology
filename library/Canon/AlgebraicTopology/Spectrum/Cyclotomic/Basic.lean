import Canon.AlgebraicTopology.CellularHomology.Basic
import Canon.AlgebraicTopology.HomotopyColimit.Basic
import Canon.AlgebraicTopology.Spectrum.Tate.Diagonal
import Canon.AlgebraicTopology.Theta.Enrichment
import Canon.CategoryTheory.Endofunctor.Coalgebra
import Mathlib.Analysis.Complex.Circle
import Mathlib.GroupTheory.Torsion

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

noncomputable section

namespace SSet

/-- The hom-categories of the homotopy 2-category `QCat`.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.1.1(i).
Catalogue: ht-def-cyclotomic-spectrum-2. -/
local instance homCategoryQCatCyclotomic (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

/-- `C_{p^∞} ⊆ T`, the `p`-power torsion of the circle (the Prüfer group `ℚ_p/ℤ_p`).
See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.1.1(ii).
Catalogue: ht-def-p-cyclotomic-spectrum. -/
abbrev primeTorsionCircle (p : ℕ) : Type u := ULift.{u} (CommGroup.primaryComponent Circle p)

/-- `Bθ : BC_{p^∞} ⟶ BC_{p^∞}` for the `p`-th power map `θ`, `C_{p^∞}/C_p ≅ C_{p^∞}`.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.1.1(ii).
Catalogue: ht-def-p-cyclotomic-spectrum. -/
abbrev primeTorsionCircle.frobMap (p : ℕ) :
    nerve (SingleObj (primeTorsionCircle.{u} p)) ⟶ nerve (SingleObj (primeTorsionCircle.{u} p)) :=
  nerveMap (SingleObj.mapHom _ _ (powMonoidHom p))

/-- The circle datum: a Kan complex `BT ≃ K(ℤ, 2)` (its realisation is connected and simply
connected with `π₂ ≅ ℤ` and `πₙ = 0` for `n ≥ 3`), for each prime `p` the map
`Bθ_p : BT ⟶ B(T/C_p) ≅ BT`, multiplication by `p` on `π₂`, and a mono `BC_{p^∞} ↪ BT`
intertwining the `p`-th power maps, the square over `Bθ_p` being a homotopy pullback.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition 1.3.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.1.1(i).
See more: Hesselholt–Nikolaus, Topological cyclic homology, Definition 1.1.1.
Catalogue: ht-def-cyclotomic-spectrum-2. -/
structure CircleDatum where
  /-- The classifying space `BT`. -/
  B : SSet.{u}
  kan : KanComplex B
  base : B _⦋0⦌
  frob : Nat.Primes → (B ⟶ B)
  incl (p : Nat.Primes) : nerve (SingleObj (primeTorsionCircle.{u} p)) ⟶ B
  incl_mono (p : Nat.Primes) : Mono (incl p)
  incl_frob (p : Nat.Primes) : incl p ≫ frob p = primeTorsionCircle.frobMap p ≫ incl p
  /-- `|BT|` is path connected. -/
  pi_zero (x : SSet.toTop.obj B) : Subsingleton (HomotopyGroup (Fin 0) (SSet.toTop.obj B) x)
  /-- `π₁ |BT| = 0`. -/
  pi_one (x : SSet.toTop.obj B) : Subsingleton (HomotopyGroup (Fin 1) (SSet.toTop.obj B) x)
  /-- `π₂ |BT| ≅ ℤ`. -/
  pi_two (x : SSet.toTop.obj B) :
    Nonempty (HomotopyGroup (Fin 2) (SSet.toTop.obj B) x ≃* Multiplicative ℤ)
  /-- `πₙ |BT| = 0` for `n ≥ 3`. -/
  pi_ge_three (x : SSet.toTop.obj B) (n : ℕ) (hn : 3 ≤ n) :
    Subsingleton (HomotopyGroup (Fin n) (SSet.toTop.obj B) x)
  /-- `Bθ_p` is multiplication by `p` on `π₂ ≅ ℤ`. -/
  frob_pi_two (p : Nat.Primes) (x : SSet.toTop.obj B) :
    ∃ (e₁ : HomotopyGroup.Pi 2 (SSet.toTop.obj B) x ≃* Multiplicative ℤ)
      (e₂ : HomotopyGroup.Pi 2 (SSet.toTop.obj B) ((SSet.toTop.map (frob p)).hom x) ≃*
        Multiplicative ℤ),
      ∀ γ, e₂ (HomotopyGroup.mapHom (SSet.toTop.map (frob p)).hom rfl 1 γ) = e₁ γ ^ (p : ℕ)
  /-- `BC_{p^∞} ⟶ BT` over `Bθ_p` is a homotopy pullback square. -/
  incl_frob_isHomotopyPullback (p : Nat.Primes) :
    IsWeakEquivalence (toHomotopyPullback (incl_frob p))

/-- The Beck–Chevalley mate `incl^* f_* ⟶ f'_* incl^*` of the square
`incl ≫ Bθ_p = Bθ ≫ incl` (`hsq`, its image under restriction of local systems), built from the
adjunctions `f^* ⊣ f_*` along `f = Bθ_p` and `f'^* ⊣ f'_*` along `f' = Bθ` on `BC_{p^∞}`.
See more: Nikolaus–Scholze, On topological cyclic homology, Example II.1.2(iii).
Catalogue: ht-con-restriction-of-a-cyclotomic-spectrum-to-a-p-cyclotomic-spect. -/
def CircleDatum.frobBaseChange (T : CircleDatum.{u}) (p : Nat.Primes) {C : QCat.{u}}
    (P : LocalSystemPushforward (T.frob p) C)
    (P' : LocalSystemPushforward (primeTorsionCircle.frobMap p) C)
    (hsq : localSystemPullback (T.frob p) C ≫ localSystemPullback (T.incl p) C =
      localSystemPullback (T.incl p) C ≫ localSystemPullback (primeTorsionCircle.frobMap p) C) :
    P.pushRight ≫ localSystemPullback (T.incl p) C ⟶
      localSystemPullback (T.incl p) C ≫ P'.pushRight :=
  Bicategory.mateEquiv P.rightAdj P'.rightAdj (eqToHom hsq.symm)

/-- The left Beck–Chevalley mate `f'_! incl^* ⟶ incl^* f_!` of the same square (`hsq`),
built from the adjunctions `f_! ⊣ f^*` along `f = Bθ_p` and `f'_! ⊣ f'^*` along `f' = Bθ`; its
inverse (the square being a homotopy pullback) is the left-side comparison `bc_!` of the norm
sequences.
See more: Nikolaus–Scholze, On topological cyclic homology, Example II.1.2(iii).
Catalogue: ht-con-restriction-of-a-cyclotomic-spectrum-to-a-p-cyclotomic-spect. -/
def CircleDatum.frobBaseChangeLeft (T : CircleDatum.{u}) (p : Nat.Primes) {C : QCat.{u}}
    (P : LocalSystemPushforward (T.frob p) C)
    (P' : LocalSystemPushforward (primeTorsionCircle.frobMap p) C)
    (hsq : localSystemPullback (T.frob p) C ≫ localSystemPullback (T.incl p) C =
      localSystemPullback (T.incl p) C ≫ localSystemPullback (primeTorsionCircle.frobMap p) C) :
    localSystemPullback (T.incl p) C ≫ P'.pushLeft ⟶
      P.pushLeft ≫ localSystemPullback (T.incl p) C :=
  (Bicategory.mateEquiv P.leftAdj P'.leftAdj).symm (eqToHom hsq)

/-- `β` is the map of apices induced out of the colimit cocone `c` to the cocone `d` under
the same diagram: `c` is a colimit and `β` is the apex component of an edge `c ⟶ d` of the cocone
∞-category (so `β` is unique up to homotopy once `c` and `d` are fixed).
See more: Nikolaus–Scholze, On topological cyclic homology, Example II.1.2(iii).
Catalogue: ht-con-restriction-of-a-cyclotomic-spectrum-to-a-p-cyclotomic-spect. -/
def IsInducedCoconeMap {K X : SSet.{u}} {p : K ⟶ X} (c d : (coconeSpace p) _⦋0⦌)
    (β : X _⦋1⦌) : Prop :=
  IsColimitCocone c ∧ ∃ e : Edge c d, (pullback.snd _ _ : coconeSpace p ⟶ X).app _ e.edge = β

variable {C : QCat.{u}} {B : SSet.{u}}

/-- `can : f_* ⟶ (-)^{tC_p}`, an edge of `Fun(Fun(B, C), Fun(B, C))`, is the cofiber map of the
relative norm `Nm : f_! ⟶ f_*` along any `f : B ⟶ B` (the norm data of
`IsRelativeTateCanonicalMap`, with `BG` and `Bθ` replaced by `B` and `f`): `Nm` is represented by
a homotopy `T` from `f_!` to `f_*` on the nose, and `can` is the edge out of `f_*` of ONE pushout
square in the functor ∞-category on the edge `curry T` with zero corner (as `IsTateCanonicalMap`).
See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.1.1(i).
Catalogue: ht-def-cyclotomic-spectrum-2. -/
def IsResidualTateCanonicalMap (f : B ⟶ B) (P : LocalSystemPushforward f C)
    (can : ((ihom (localSystems B C).obj).obj (localSystems B C).obj) _⦋1⦌) : Prop :=
  IsStableCategory C.obj ∧
    ∃ (W : SSet.{u}) (p₀ p₁ : W ⟶ B) (hπ : p₀ ≫ f = p₁ ≫ f)
      (hsq : localSystemPullback f C ≫ localSystemPullback p₀ C =
        localSystemPullback f C ≫ localSystemPullback p₁ C)
      (δ : B ⟶ W) (hδ₀ : δ ≫ p₀ = 𝟙 B) (hδ₁ : δ ≫ p₁ = 𝟙 B)
      (D : LocalSystemPushforward δ C) (Nmδ : D.pushLeft ≅ D.pushRight)
      (P' : SSet.{u}) (ι : P' ⟶ (ihom Δ[1]).obj B) (c : P' ⟶ B)
      (hι : ι ≫ (ihom Δ[1]).map f = c ≫ curry (snd Δ[1] B)) (e : P' ⟶ W)
      (E : LocalSystemPushforward e C) (Nme : E.pushLeft ≅ E.pushRight)
      (ρ : localSystemPullback p₀ C ≫ localSystemPullback e C ⟶
        localSystemPullback p₁ C ≫ localSystemPullback e C)
      (Nm : P.pushLeft ⟶ P.pushRight)
      (T : (localSystems B C).obj ⊗ Δ[1] ⟶ (localSystems B C).obj),
      Nonempty (IsLimit (PullbackCone.mk ι c hι)) ∧
      e ≫ p₀ = ι ≫ pathFibration B ≫ fst B B ∧ e ≫ p₁ = ι ≫ pathFibration B ≫ snd B B ∧
      IsAmbidexterityTransformationAlong C e (localSystemPullback e C) E.leftAdj E.rightAdj
        Nme.inv ∧ IsHomotopyClassOf ρ (pathTransport B C ≫ (pre ι).app C.obj) ∧
      IsNormMap f P.leftAdj P.rightAdj hπ hsq hδ₀ hδ₁ D Nmδ Nm ∧
      localSystemNormMate P.leftAdj P.rightAdj hsq Nm = E.integral Nme.inv ρ ∧
      IsHomotopyClassOf Nm T ∧
      lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0 : Δ[1] _⦋0⦌)) ≫ T = P.pushLeft.hom ∧
      lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1 : Δ[1] _⦋0⦌)) ≫ T = P.pushRight.hom ∧
      ∃ (hc : _ = _) (y'' : _) (f'' : Edge _ y'') (g : Edge y'' _) (h : Edge _ _)
        (τ₁ : Edge.CompStruct f'' g h)
        (τ₂ : Edge.CompStruct (Edge.mk' (yonedaEquiv (curry T))) (Edge.mk can hc rfl) h),
        IsZeroVertex _ y'' ∧ IsPushoutSquare τ₁ τ₂

/-- The Tate construction `(-)^{tC_p} : Fun(B, C) ⟶ Fun(B, C)` with its residual action along
`f = Bθ`: an edge `can : f_* ⟶ τ` of `Fun(Fun(B, C), Fun(B, C))`, the cofiber map of the
relative norm `f_! ⟶ f_*` in the functor ∞-category.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.1.1(i).
Catalogue: ht-def-cyclotomic-spectrum-2. -/
structure ResidualTate (C : QCat.{u}) {B : SSet.{u}} (f : B ⟶ B) where
  push : LocalSystemPushforward f C
  can : ((ihom (localSystems B C).obj).obj (localSystems B C).obj) _⦋1⦌
  can_src : faceOf 1 can = yonedaEquiv (curry (fst _ Δ[0] ≫ push.pushRight.hom))
  isCan : IsResidualTateCanonicalMap f push can

/-- The functor `X ↦ X^{tC_p}` (residual action) of a `ResidualTate`.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.1.1(i).
Catalogue: ht-def-cyclotomic-spectrum-2. -/
def ResidualTate.functor {f : B ⟶ B} (τ : ResidualTate C f) :
    (localSystems B C).obj ⟶ (localSystems B C).obj :=
  homOfVertex (faceOf 0 τ.can)

/-- An object `X` of `Fun(B, C)` with Frobenius maps `φ_i : X ⟶ X^{tC_{p_i}}` into the
residual Tate constructions `τ i`, no compatibility between different `i`. The common carrier of
`CyclotomicSpectrum`, `PCyclotomicSpectrum` and `PCyclotomicSpectrumWithCircleAction`, not itself a
notion of the sources: `ι`, `B` and `f` are free (at `ι = Empty` it is a bare object of
`Fun(B, C)`). The cyclotomic spectra of Definition II.1.1(i) are read as
`CyclotomicSpectrum T τ` (`ι` the primes, `B = T.B`, `f = T.frob`; the source takes `C = Sp`).
See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.1.1(i) (auxiliary; the
printed notion is CyclotomicSpectrum).
Catalogue: ht-def-cyclotomic-spectrum-2. -/
structure FrobeniusSpectrum {ι : Type} {f : ι → (B ⟶ B)} (τ : ∀ i, ResidualTate C (f i)) where
  obj : (localSystems B C).obj _⦋0⦌
  frob (i : ι) : Edge obj ((τ i).functor.app _ obj)

/-- A *cyclotomic spectrum*: `X ∈ Fun(BT, C)` with `T ≅ T/C_p`-equivariant `φ_p : X ⟶ X^{tC_p}`
for every prime `p`.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition 1.3.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.1.1(i).
See more: Hesselholt–Nikolaus, Topological cyclic homology, Definition 1.1.1.
Catalogue: ht-def-cyclotomic-spectrum-2. -/
abbrev CyclotomicSpectrum (T : CircleDatum.{u}) (τ : ∀ p, ResidualTate C (T.frob p)) :=
  FrobeniusSpectrum τ

/-- A *`p`-cyclotomic spectrum*: `X ∈ Fun(BC_{p^∞}, C)` with a `C_{p^∞}`-equivariant
`φ_p : X ⟶ X^{tC_p}`, the target's action through `C_{p^∞}/C_p ≅ C_{p^∞}` (`p`-th power).
See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.1.1(ii).
Catalogue: ht-def-p-cyclotomic-spectrum. -/
abbrev PCyclotomicSpectrum (p : Nat.Primes) (τ : ResidualTate C (primeTorsionCircle.frobMap p)) :=
  FrobeniusSpectrum (ι := Unit) fun _ => τ

/-- A *`p`-cyclotomic spectrum with `T`-action*: `X ∈ Fun(BT, C)` with a `T ≅ T/C_p`-equivariant
`φ_p : X ⟶ X^{tC_p}` (the pre-[BM15] notion).
See more: Nikolaus–Scholze, On topological cyclic homology, Remark II.1.3.
Catalogue: ht-def-p-cyclotomic-spectrum-with-t-action-alternative-notion. -/
abbrev PCyclotomicSpectrumWithCircleAction (T : CircleDatum.{u}) (p : Nat.Primes)
    (τ : ResidualTate C (T.frob p)) :=
  FrobeniusSpectrum (ι := Unit) fun _ => τ

/-- `Y` is the restriction along `C_{p^∞} ⊆ T` of the Frobenius `φ_i` of `X`, a Frobenius spectrum
over `BT` whose `i`-th Frobenius is along `Bθ_p`, `p = P i` (a cyclotomic spectrum at `i = p`, or
a `p`-cyclotomic spectrum with `T`-action): `Y = incl^* X`, and `φ^Y` is `incl^*(φ_i^X)` followed
by an equivalence `β : incl^*(X^{tC_p}) ≃ (incl^* X)^{tC_p}` under which `incl^*(can)` and `can`
agree after the Beck–Chevalley map `bc : incl^* f_* X ⟶ f'_* incl^* X`, the component at `X` of
the mate of `incl ≫ Bθ_p = Bθ ≫ incl` (an equivalence, the square being a homotopy pullback).
`β` is the canonical identification, the map induced on cofibres by the map of norm sequences:
`bc_! : incl^* f_! X ⟶ f'_! incl^* X` is inverse to the component at `X` of the left mate
`frobBaseChangeLeft`, a 2-simplex pair `η` exhibits `Nm'_Y ∘ bc_! ≃ bc ∘ incl^*(Nm_X)`, where
`incl^*(Nm_X)` is the fiber of `incl^*(can_X)` in the pushout square `c₀` (zero corner, a colimit
in `Fun(BC_{p^∞}, C)`: `incl^*` of the cofiber square of `X`) and `Nm'_Y` the fiber of `can_Y` in
`Y`'s cofiber square; the cocone `c₁` under `c₀`'s span with apex `(incl^* X)^{tC_p}` is `Y`'s
square precomposed with `(bc_!, bc)` and pasted along `η` (four 3-simplices `Θ`, the cube of a
map of squares), and `β` is the apex of an edge `c₀ ⟶ c₁` (`IsInducedCoconeMap`).
See more: Nikolaus–Scholze, On topological cyclic homology, Example II.1.2(iii).
Catalogue: ht-con-restriction-of-a-cyclotomic-spectrum-to-a-p-cyclotomic-spect. -/
def IsPrimeTorsionRestriction {T : CircleDatum.{u}} {ι : Type} {P : ι → Nat.Primes}
    {τ : ∀ i, ResidualTate C (T.frob (P i))} (X : FrobeniusSpectrum τ) (i : ι)
    {τ' : ResidualTate C (primeTorsionCircle.frobMap (P i))}
    (Y : PCyclotomicSpectrum (P i) τ') : Prop :=
  let r := (localSystemPullback (T.incl (P i)) C).hom
  let L := (localSystems (nerve (SingleObj (primeTorsionCircle.{u} (P i)))) C).obj
  Y.obj = r.app _ X.obj ∧ ∃ (β bc d : L _⦋1⦌) (σ σ₁ σ₂ : L _⦋2⦌)
    (hsq : localSystemPullback (T.frob (P i)) C ≫ localSystemPullback (T.incl (P i)) C =
      localSystemPullback (T.incl (P i)) C ≫
        localSystemPullback (primeTorsionCircle.frobMap (P i)) C)
    (Tbc : (localSystems T.B C).obj ⊗ Δ[1] ⟶ L),
    IsEquivalenceEdge β ∧ IsEquivalenceEdge bc ∧
    IsHomotopyClassOf (T.frobBaseChange (P i) (τ i).push τ'.push hsq) Tbc ∧
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0 : Δ[1] _⦋0⦌)) ≫ Tbc =
      ((τ i).push.pushRight ≫ localSystemPullback (T.incl (P i)) C).hom ∧
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1 : Δ[1] _⦋0⦌)) ≫ Tbc =
      (localSystemPullback (T.incl (P i)) C ≫ τ'.push.pushRight).hom ∧
    bc = yonedaEquiv (lift (const X.obj) (𝟙 Δ[1]) ≫ Tbc) ∧
    faceOf 2 σ = r.app _ (X.frob i).edge ∧ faceOf 0 σ = β ∧ faceOf 1 σ = (Y.frob ()).edge ∧
    faceOf 2 σ₁ = r.app _ ((evalAt _ X.obj).app _ (τ i).can) ∧ faceOf 0 σ₁ = β ∧
    faceOf 1 σ₁ = d ∧ faceOf 2 σ₂ = bc ∧ faceOf 0 σ₂ = (evalAt _ Y.obj).app _ τ'.can ∧
    faceOf 1 σ₂ = d ∧
    ∃ (Tbl : (localSystems T.B C).obj ⊗ Δ[1] ⟶ L) (mbc bc₁ : L _⦋1⦌) (ι₁ : L _⦋2⦌),
    IsHomotopyClassOf (T.frobBaseChangeLeft (P i) (τ i).push τ'.push hsq) Tbl ∧
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0 : Δ[1] _⦋0⦌)) ≫ Tbl =
      (localSystemPullback (T.incl (P i)) C ≫ τ'.push.pushLeft).hom ∧
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1 : Δ[1] _⦋0⦌)) ≫ Tbl =
      ((τ i).push.pushLeft ≫ localSystemPullback (T.incl (P i)) C).hom ∧
    mbc = yonedaEquiv (lift (const X.obj) (𝟙 Δ[1]) ≫ Tbl) ∧ IsEquivalenceEdge mbc ∧
    faceOf 2 ι₁ = mbc ∧ faceOf 0 ι₁ = bc₁ ∧ faceOf 1 ι₁ = L.σ 0 (faceOf 1 mbc) ∧
    ∃ (a x z a' x' z' w' : L _⦋0⦌) (nm : Edge a x) (fz : Edge a z) (nmY : Edge a' x')
      (fzY : Edge a' z') (gY : Edge z' w') (cY : Edge x' w') (hY : Edge a' w')
      (τY₁ : Edge.CompStruct fzY gY hY) (τY₂ : Edge.CompStruct nmY cY hY)
      (c₀ c₁ : (coconeSpace (hornSpan nm fz)) _⦋0⦌) (τ₀ τ₀' σd ρd η₁ η₂ μ ν : L _⦋2⦌)
      (Θ₁ Θ₂ Θ₃ Θ₄ : L _⦋3⦌),
    a = r.app _ ((τ i).push.pushLeft.hom.app _ X.obj) ∧
    x = r.app _ ((τ i).push.pushRight.hom.app _ X.obj) ∧ IsZeroVertex L z ∧
    faceOf 2 τ₀ = nm.edge ∧ faceOf 0 τ₀ = r.app _ ((evalAt _ X.obj).app _ (τ i).can) ∧
    faceOf 2 τ₀' = fz.edge ∧ faceOf 1 τ₀' = faceOf 1 τ₀ ∧
    squareTriangle (coconeSquare c₀ horn₂₀.ι₀₁) 1 = τ₀ ∧
    squareTriangle (coconeSquare c₀ horn₂₀.ι₀₁) 0 = L.σ 1 (faceOf 1 τ₀) ∧
    squareTriangle (coconeSquare c₀ horn₂₀.ι₀₂) 1 = τ₀' ∧
    squareTriangle (coconeSquare c₀ horn₂₀.ι₀₂) 0 = L.σ 1 (faceOf 1 τ₀) ∧
    a' = τ'.push.pushLeft.hom.app _ Y.obj ∧ cY.edge = (evalAt _ Y.obj).app _ τ'.can ∧
    IsZeroVertex L z' ∧ IsPushoutSquare τY₁ τY₂ ∧
    faceOf 2 η₁ = bc₁ ∧ faceOf 2 η₂ = nm.edge ∧ faceOf 0 η₂ = bc ∧
    faceOf 3 Θ₁ = η₁ ∧ faceOf 0 Θ₁ = τY₂.simplex ∧ faceOf 1 Θ₁ = μ ∧
    faceOf 3 Θ₂ = η₂ ∧ faceOf 1 Θ₂ = μ ∧ faceOf 2 Θ₂ = σd ∧
    faceOf 0 Θ₃ = τY₁.simplex ∧ faceOf 2 Θ₃ = faceOf 2 Θ₁ ∧ faceOf 1 Θ₃ = ν ∧
    faceOf 1 Θ₄ = ν ∧ faceOf 2 Θ₄ = ρd ∧
    squareTriangle (coconeSquare c₁ horn₂₀.ι₀₁) 1 = σd ∧
    squareTriangle (coconeSquare c₁ horn₂₀.ι₀₁) 0 = L.σ 1 (faceOf 1 σd) ∧
    squareTriangle (coconeSquare c₁ horn₂₀.ι₀₂) 1 = ρd ∧
    squareTriangle (coconeSquare c₁ horn₂₀.ι₀₂) 0 = L.σ 1 (faceOf 1 σd) ∧
    IsInducedCoconeMap c₀ c₁ β

/-- The ∞-category `CycSp = LEq(Fun(BT, C) ⇉ ∏_p Fun(BT, C))` of `id` and `(-)^{tC_p}`.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.1.6(i).
See more: Hesselholt–Nikolaus, Topological cyclic homology, p. 7, prose (unnumbered, following
Definition 1.1.1).
Catalogue: ht-def-category-of-cyclotomic-spectra-cycsp. -/
abbrev cyclotomicSpectra (T : CircleDatum.{u}) (τ : ∀ p, ResidualTate C (T.frob p)) : SSet.{u} :=
  inserter (Pi.lift fun _ : Nat.Primes => 𝟙 (localSystems T.B C).obj)
    (Pi.lift fun p => (τ p).functor)

/-- The ∞-category `CycSp_p = LEq(id, (-)^{tC_p} : Fun(BC_{p^∞}, C) ⇉ Fun(BC_{p^∞}, C))`.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.1.6(ii).
Catalogue: ht-def-category-of-p-cyclotomic-spectra. -/
abbrev pCyclotomicSpectra (p : Nat.Primes) (τ : ResidualTate C (primeTorsionCircle.frobMap p)) :
    SSet.{u} :=
  Endofunctor.coalgebras τ.functor

/-- `X` is the *trivial* Frobenius spectrum `x^triv`: `X = const x`, and each `φ_i` is the unit
`x ⟶ f_* f^* x = x^{hC_p}` (pullback along `BC_p ⟶ *`) followed by `can : x^{hC_p} ⟶ x^{tC_p}`.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 130, prose.
Catalogue: ht-con-trivial-cyclotomic-spectrum. -/
def IsTrivialFrobenius {ι : Type} {f : ι → (B ⟶ B)} {τ : ∀ i, ResidualTate C (f i)}
    (X : FrobeniusSpectrum τ) (x : C.obj _⦋0⦌) : Prop :=
  X.obj = (constLocalSystem B C).hom.app _ x ∧ ∀ i, ∃ (Tu : (localSystems B C).obj ⊗ Δ[1] ⟶ _)
    (σ : (localSystems B C).obj _⦋2⦌), IsHomotopyClassOf (τ i).push.rightAdj.unit Tu ∧
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0 : Δ[1] _⦋0⦌)) ≫ Tu = 𝟙 _ ∧
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1 : Δ[1] _⦋0⦌)) ≫ Tu =
      (localSystemPullback (f i) C ≫ (τ i).push.pushRight).hom ∧
    faceOf 2 σ = yonedaEquiv (lift (const X.obj) (𝟙 Δ[1]) ≫ Tu) ∧
    faceOf 0 σ = (evalAt _ ((localSystemPullback (f i) C).hom.app _ X.obj)).app _ (τ i).can ∧
    faceOf 1 σ = (X.frob i).edge

/-- `X` is the *cyclotomic sphere* `𝕊^triv`: the trivial Frobenius spectrum on a unit `𝕊` of `q`.
See more: Nikolaus–Scholze, On topological cyclic homology, Example II.1.2(ii).
See more: Hesselholt–Nikolaus, Topological cyclic homology, §1.1.2, prose (unnumbered).
Catalogue: ht-con-cyclotomic-sphere. -/
def IsCyclotomicSphere {O : SSet.{u}} (q : O ⟶ finPointedNerve.{u})
    [(underlyingCategory q).Quasicategory] {ι : Type} {f : ι → (B ⟶ B)}
    {τ : ∀ i, ResidualTate (underlyingQCat q) (f i)} (X : FrobeniusSpectrum τ) : Prop :=
  ∃ e one, IsTensorUnit q e one ∧ IsTrivialFrobenius X one

/-- `Y = sh_p X` for a connective `X` (`ge`: connective objects): `cov : Y ⟶ X^{tC_p}` exhibits
`Y = τ_{≥0}(X^{tC_p})`, `φ_l^Y` (`l ≠ p`) factors through zero, and `φ_p^Y ≃ (φ̃)^{tC_p} ∘ cov`
for the factorization `φ_p^X ≃ cov ∘ φ̃` (`φ̃ : X ⟶ sh_p X` is the natural map).
See more: Nikolaus–Scholze, On topological cyclic homology, Construction IV.4.15.
Catalogue: ht-con-the-shift-sh-p-of-a-connective-cyclotomic-spectrum. -/
def IsShift {T : CircleDatum.{u}} {τ : ∀ p, ResidualTate C (T.frob p)} (ge : C.obj _⦋0⦌ → Prop)
    (p : Nat.Primes) (X Y : CyclotomicSpectrum T τ) : Prop :=
  let at₀ := (evalAt C.obj T.base).app _
  ge (at₀ X.obj) ∧ ge (at₀ Y.obj) ∧ ∃ cov : Edge Y.obj ((τ p).functor.app _ X.obj),
    (∀ Z, ge (at₀ Z) → Function.Bijective fun g : hoObj Z ⟶ hoObj Y.obj =>
      g ≫ Truncated.HomotopyCategory.homMk cov.toTruncated) ∧
    (∀ l, l ≠ p → ∃ (z : _) (a : Edge Y.obj z) (b : Edge z _), IsZeroVertex _ z ∧
      Nonempty (Edge.CompStruct a b (Y.frob l))) ∧
    ∃ φ' : Edge X.obj Y.obj, Nonempty (Edge.CompStruct φ' cov (X.frob p)) ∧
      Nonempty (Edge.CompStruct cov (φ'.map (τ p).functor) (Y.frob p))

end SSet
