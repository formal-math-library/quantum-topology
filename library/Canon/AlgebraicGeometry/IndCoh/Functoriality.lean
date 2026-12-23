import Canon.AlgebraicGeometry.IndCoh.Basic
import Canon.AlgebraicGeometry.IndCoh.EventuallyCoconnective
import Canon.AlgebraicGeometry.Prestack.OneAffineness
import Canon.AlgebraicGeometry.Prestack.Truncatable
import Canon.AlgebraicGeometry.DModule.ShiftedDifferential
import Canon.AlgebraicGeometry.Prestack.QuasiCoherent.Pushforward

universe w w' v u u' u₁ u₂ u₃ v₁ v₂ v₃

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite Simplicial SSet

noncomputable section

namespace AlgebraicGeometry

namespace AffineQCoh

variable {V : SSet.{u + 1}} {μ : V.MonoidalData} (Q : AffineQCoh.{w} V μ) (k : Type u) [Field k]
  [∀ Y : AffineScheme.{u}ᵒᵖ ⥤ Type u, (Q.qcoh Y).Quasicategory]

/-- The functor on `Sch^aft` sending `X` to `QCoh(X)` and
`f ↦ (f^* : QCoh(X') → QCoh(X), f_* : QCoh(X) → QCoh(X'))`: `QCoh_{Sch^aft}` (`f_*` the continuous
right adjoint of `f^*`) with each `f_*` a map of `QCoh(X')`-modules: the canonical
projection-formula mate `F ⊗ f_*(-) → f_*(f^*F ⊗ -)` of `f^*(F ⊗ -) = f^*F ⊗ f^*(-)` under
`f^* ⊣ f_*` is invertible, so that `f` lands in the adjointable subcategory.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.2.2–2.2.3,
eq. (2.3)–(2.6).
Catalogue: rt-con-functor-schemes. -/
structure QCohStarStarSchAft extends Q.QCohSchAft k where
  isIso_projectionFormula {X X' : SchAft k} (f : X ⟶ X')
    (F : Q.qcoh (Scheme.toPrestack.obj X'.left) _⦋0⦌) :
    @IsIso _ (Bicategory.homCategory _ _) _ _ (Pushforward.projectionFormula
      (⟨(right f.op).hom, adj f.op⟩ : Q.Pushforward (Scheme.toPrestack.map f.left)) F)

end AffineQCoh

namespace AffineQCohAction

variable {V : SSet.{u + 1}} {μ : V.MonoidalData} {Q : AffineQCoh.{w} V μ}
  {D : AffineIndCoh.{w} AffineScheme.{u} V μ} (A : AffineQCohAction Q D)

/-- `Υ_X : QCoh(X) → IndCoh(X)`, `F ↦ F ⊗ ω_X`, for a scheme `X`: the action of `QCoh(X)` on
`IndCoh(X)` applied to the dualizing sheaf `ω_X`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.1.2, unnumbered.
Catalogue: rt-con-functor-relating-qcoh-indcoh. -/
def upsilonScheme (ω : D.DualizingSheaf) (X : Scheme.{u}) :
    Q.qcoh (Scheme.toPrestack.obj X) ⟶ D.qcohShriek (Scheme.toPrestack.obj X) :=
  A.upsilon _ ω

end AffineQCohAction

namespace SheafCategories

variable {C : Type u} [Category.{v} C] {V : SSet.{u'}} {μ : V.MonoidalData}
  (S : SheafCategories.{w'} C V μ)

/-- `f^{IndCoh,*} : IndCoh(Y₂) → IndCoh(Y₁)` for `f : Y₁ → Y₂` (`f : Y₂ ⟶ Y₁` in `Cᵒᵖ`), locally
of finite Tor-dimension: a continuous exact functor sending `Coh(Y₂)` to `Coh(Y₁)` with
`Ψ_{Y₁} ∘ f^{IndCoh,*} ≃ f^* ∘ Ψ_{Y₂}`, the ind-extension of `f^*|_{Coh}`.
See more: Gaitsgory, Outline of the proof of the geometric Langlands conjecture for GL(2), §2.7.5,
end, unnumbered.
Catalogue: rt-con-functor-f-indcoh-finite-tor-dimension-maps. -/
structure IndCohStarPullback {Y₂ Y₁ : Cᵒᵖ} (f : Y₂ ⟶ Y₁) where
  /-- `f^{IndCoh,*}`. -/
  functor : (S.indCoh Y₂).carrier ⟶ (S.indCoh Y₁).carrier
  continuousExact : SSet.IsContinuousExact.{w'} functor
  psi_comp : IsNatEquiv (functor ≫ S.psi Y₁) (S.psi Y₂ ≫ S.pullback f)
  isCoh_app {F : (S.indCoh Y₂).carrier _⦋0⦌} : S.isCoh F → S.isCoh (functor.app _ F)

/-- `QC(X)` as an object of `SSet.QCat`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §0.2.1, unnumbered.
Catalogue: rt-con-functor-gamma-indcoh-spec-gcheck. -/
abbrev qcQCat (X : Cᵒᵖ) : QCat.{u'} := ⟨(S.qc X).carrier, (S.qc X).isStable.1⟩

/-- `IndCoh(X)` as an object of `SSet.QCat`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §0.2.1, unnumbered.
Catalogue: rt-con-functor-gamma-indcoh-spec-gcheck. -/
abbrev indCohQCat (X : Cᵒᵖ) : QCat.{u'} := ⟨(S.indCoh X).carrier, (S.indCoh X).isStable.1⟩

/-- A DG category as an object of `SSet.QCat`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §0.2.1, unnumbered.
Catalogue: rt-con-functor-gamma-indcoh-spec-gcheck. -/
abbrev dgQCat (D : SSet.DGCat.{w'} V μ) : QCat.{u'} := ⟨D.carrier, D.isStable.1⟩

/-- The pullback `f^* : QC(X) → QC(Y)` as a 1-cell of `SSet.QCat`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II, §17.6.2, p. 220.
Catalogue: rt-con-functor-gamma-indcoh-spec-gcheck. -/
abbrev pullbackQCat {X Y : Cᵒᵖ} (f : X ⟶ Y) : S.qcQCat X ⟶ S.qcQCat Y :=
  ObjectProperty.homMk (S.pullback f)

/-- The functor of ind-coherent spectral sections `Γ^{spec,IndCoh} : IndCoh(LS_Ǧ) → Rep(Ǧ)_x` at a
finite set `x` of points of the curve: `Ψ : IndCoh(LS_Ǧ) → QC(LS_Ǧ)`, followed by the direct image
`ev_*` along the restriction `ev : LS_Ǧ → LS^reg_{Ǧ,x}` of local systems to the discs around `x`
(`ev : LSreg ⟶ LS` in `Cᵒᵖ`). Quasi-coherent sheaves on `LS^reg_{Ǧ,x}` are the representations
`Rep(Ǧ)_x`, and `ev_*` is the right adjoint of `ev^*`. The composite is written for every map `ev`
of spaces with such sheaves: no group and no curve enters. The version over the Ran space, in which
`x` moves, is not treated.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II, §17.6.2 and §17.6.4,
p. 220.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §0.2.1, unnumbered.
Catalogue: rt-con-functor-gamma-indcoh-spec-gcheck. -/
def SpectralLocalization.gammaIndCoh {LSreg LS : Cᵒᵖ} (ev : LSreg ⟶ LS)
    [Bicategory.IsLeftAdjoint (S.pullbackQCat ev)] : S.indCohQCat LS ⟶ S.qcQCat LSreg :=
  ObjectProperty.homMk (S.psi LS) ≫ Bicategory.rightAdjoint (S.pullbackQCat ev)

end SheafCategories

/-- The correspondence `T*𝒫 ←pr₁− T*𝒫 ×_𝒫 ℬ −i→ T*ℬ` on bounded derived categories of coherent
sheaves: `A = D^b(Coh(T*𝒫))`, `Z = D^b(Coh(T*𝒫 ×_𝒫 ℬ))`, `B = D^b(Coh(T*ℬ))`, with `pr₁^*`,
`pr₁_*`, `i_*`, `i^*`, the twist `O(ρ) ⊗ - : B ≌ B` (inverse `O(-ρ) ⊗ -`) and the relative
dualizing twist `ω_{pr₁}[d] ⊗ - : Z ≌ Z` (`d = dim P/B`, the relative dimension of `pr₁`),
with the adjunctions `pr₁^* ⊣ pr₁_*`, `i^* ⊣ i_*` and Grothendieck duality
`pr₁_*(ω_{pr₁}[d] ⊗ -) ⊣ pr₁^*` for the smooth proper `pr₁`.
See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime characteristic
and noncommutative Springer resolution, §4.1, unnumbered (before the Proposition).
Catalogue: rt-con-functor-left-adjoint-between-coh-coh. -/
structure CotangentParabolicCorrespondence (A : Type u₁) (Z : Type u₂) (B : Type u₃)
    [Category.{v₁} A] [Category.{v₂} Z] [Category.{v₃} B] where
  /-- `pr₁^*`. -/
  pr₁Pullback : A ⥤ Z
  /-- `pr₁_*`. -/
  pr₁Pushforward : Z ⥤ A
  /-- `i_*`. -/
  iPushforward : Z ⥤ B
  /-- `i^*`. -/
  iPullback : B ⥤ Z
  /-- `O(ρ) ⊗ -`. -/
  twist : B ≌ B
  /-- `ω_{pr₁}[d] ⊗ -`. -/
  relDualizing : Z ≌ Z
  /-- `pr₁^* ⊣ pr₁_*`. -/
  pr₁Adj : pr₁Pullback ⊣ pr₁Pushforward
  /-- `i^* ⊣ i_*`. -/
  iAdj : iPullback ⊣ iPushforward
  /-- Grothendieck duality: `pr₁_*(ω_{pr₁}[d] ⊗ -) ⊣ pr₁^*`. -/
  pr₁LeftAdj : relDualizing.functor ⋙ pr₁Pushforward ⊣ pr₁Pullback

namespace CotangentParabolicCorrespondence

variable {A : Type u₁} {Z : Type u₂} {B : Type u₃} [Category.{v₁} A] [Category.{v₂} Z]
  [Category.{v₃} B] (K : CotangentParabolicCorrespondence A Z B)

/-- `π^* : D^b(Coh(T*𝒫)) → D^b(Coh(T*ℬ))`, `π^*F = i_* pr₁^*(F) ⊗ O(ρ)`.
See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime characteristic
and noncommutative Springer resolution, §4.1, unnumbered (before the Proposition).
Catalogue: rt-con-functor-left-adjoint-between-coh-coh. -/
def piStar : A ⥤ B := K.pr₁Pullback ⋙ K.iPushforward ⋙ K.twist.functor

/-- `π_⋆ : D^b(Coh(T*ℬ)) → D^b(Coh(T*𝒫))`, `π_⋆G = pr₁_*(i^*(G(-ρ)) ⊗ ω_{pr₁}[d])`, the left
adjoint of `π^*` (the source's `pr₁_* i^*(G(-ρ))` with the relative dualizing twist that makes it
one).
See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime characteristic
and noncommutative Springer resolution, §4.1, unnumbered (before the Proposition).
Catalogue: rt-con-functor-left-adjoint-between-coh-coh. -/
def piLowerStar : B ⥤ A :=
  K.twist.inverse ⋙ K.iPullback ⋙ K.relDualizing.functor ⋙ K.pr₁Pushforward

end CotangentParabolicCorrespondence

namespace StackDModules

variable {V : SSet.{u}} {μ : SSet.MonoidalData V}

/-- The contraction `D(X × X) × D(X)^∨ → D(X)`, `(K, ξ) ↦ (id ⊗ ev)(K ⊠ ξ)`, continuous in
`ξ` and in `K`, with `(F ⊠ G, ξ) ↦ ξ(G) · F` (`ev` of the duality datum `δ` of `D(X)`).
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §0.1.1, unnumbered.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §8.7.1, unnumbered.
Catalogue: rt-def-miraculous-functor. -/
structure KernelContraction (X : StackDModules.{w} V μ) (δ : X.dmod.DualityDatum) where
  /-- `(K, ξ) ↦ (id ⊗ ev)(K ⊠ ξ)`. -/
  contract : X.dmodSq.carrier ⊗ δ.dual.carrier ⟶ X.dmod.carrier
  continuous_contract (K : X.dmodSq.carrier _⦋0⦌) :
    PreservesSmallColimits.{w} (lift (const K) (𝟙 δ.dual.carrier) ≫ contract)
  continuous_contract_kernel (ξ : δ.dual.carrier _⦋0⦌) :
    PreservesSmallColimits.{w} (lift (𝟙 X.dmodSq.carrier) (const ξ) ≫ contract)
  boxtimes_contract : IsNatEquiv (X.boxtimes ▷ δ.dual.carrier ≫ contract)
    (lift (lift (snd (X.dmod.carrier ⊗ X.dmod.carrier) δ.dual.carrier)
      (fst (X.dmod.carrier ⊗ X.dmod.carrier) δ.dual.carrier ≫ snd X.dmod.carrier X.dmod.carrier) ≫
        δ.ev)
      (fst (X.dmod.carrier ⊗ X.dmod.carrier) δ.dual.carrier ≫ fst X.dmod.carrier X.dmod.carrier) ≫
      X.dmod.action.act)

/-- `Δ_! π^* k ∈ D(X × X)`, the `!`-extension along the diagonal of the constant sheaf
`k_X = π^* k`, where both partial left adjoints are defined.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §0.1.1, unnumbered.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §8.7.1, unnumbered.
Catalogue: rt-def-miraculous-functor. -/
def diagShriekConstant (X : StackDModules.{w} V μ)
    (hk : (SSet.hoFunctor.map X.deRham).toFunctor.leftAdjointObjIsDefined
      ((SSet.hoFunctor.obj.equiv V).symm μ.unit))
    (hΔ : (SSet.hoFunctor.map X.diagShriek).toFunctor.leftAdjointObjIsDefined
      ((SSet.hoFunctor.map X.deRham).toFunctor.partialLeftAdjointObj ⟨_, hk⟩)) :
    X.dmodSq.carrier _⦋0⦌ :=
  SSet.hoFunctor.obj.equiv _
    ((SSet.hoFunctor.map X.diagShriek).toFunctor.partialLeftAdjointObj ⟨_, hΔ⟩)

/-- The *miraculous functor* `Ps-Id_! : D(X)_co = D(X)^∨ → D(X)`, the functor with kernel
`Δ_! π^* k ∈ D(X × X) = D(X) ⊗ D(X)`: `ξ ↦ (id ⊗ ev)(Δ_! k_X ⊠ ξ)`. `X` is miraculous when it is
an equivalence.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §0.1.1, unnumbered.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §8.7.1, unnumbered.
Catalogue: rt-def-miraculous-functor. -/
def miraculousFunctor (X : StackDModules.{w} V μ) (δ : X.dmod.DualityDatum)
    (κ : X.KernelContraction δ)
    (hk : (SSet.hoFunctor.map X.deRham).toFunctor.leftAdjointObjIsDefined
      ((SSet.hoFunctor.obj.equiv V).symm μ.unit))
    (hΔ : (SSet.hoFunctor.map X.diagShriek).toFunctor.leftAdjointObjIsDefined
      ((SSet.hoFunctor.map X.deRham).toFunctor.partialLeftAdjointObj ⟨_, hk⟩)) :
    δ.dual.carrier ⟶ X.dmod.carrier :=
  lift (const (X.diagShriekConstant hk hΔ)) (𝟙 _) ≫ κ.contract

end StackDModules

end AlgebraicGeometry
