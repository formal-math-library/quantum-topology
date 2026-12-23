import Canon.AlgebraicGeometry.Spectral.AbelianVariety.FourierMukai
import Canon.AlgebraicGeometry.Spectral.Picard
import Canon.AlgebraicTopology.Quasicategory.Basic
import Canon.AlgebraicTopology.Quasicategory.GeometricRealization
import Canon.InfinityCat.FullyFaithful
import Canon.InfinityCat.UnitTransformation
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.Data.ENat.Defs
import Canon.AlgebraicTopology.Quasicategory.CommMon
import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.InfinityCat.OppositeEdge

universe w u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial SSet

noncomputable section

namespace AlgebraicGeometry.Spectral

namespace QCohStacks

variable (Q : QCohStacks.{w})

/-- The *Picard stack* `Pic_Z` of `Z`, classifying line bundles on `Z` with no trivialization: its
value `Pic(Z_A)` at `A`, the line bundles on `Z_A` and the equivalences between them.
See more: Lurie, Elliptic Cohomology I, p. 91, prose (proof of Proposition 5.4.3).
Catalogue: ht-con-picard-stack-of-a-variety-without-trivialization. -/
def picardStack (Z : Q.dmStacks _⦋0⦌) : (Q.qcoh Z).Subcomplex :=
  Q.lineBundles Z

/-- The *relative Picard functor* `Pic^e_X` at `e : S → X`, `S = Spét A`: the homotopy fibre of
`e^* : Pic(X) → Pic(S)` over `O_S`, pairs of a line bundle `L` on `X` and a path `e^*L ≃ O_S` in
`Pic(S)` (the pullback of `(L ↦ e^*L, O_S)` and `(ev₀, ev₁) : Pic(S)^{Δ¹} → QCoh(S)²`).
See more: Lurie, Elliptic Cohomology I, Notation 5.4.1.
Catalogue: ht-def-relative-picard-functor. -/
def relativePicard {S X : Q.dmStacks _⦋0⦌} (e : Edge S X) : SSet.{w} :=
  Limits.pullback (lift ((Q.picardStack X).ι ≫ Q.pullback e) (const (Q.structureSheaf S)))
    (lift (evalAt _ (stdSimplex.obj₀Equiv.symm 0 : Δ[1] _⦋0⦌) ≫ (Q.picardStack S).ι)
      (evalAt _ (stdSimplex.obj₀Equiv.symm 1 : Δ[1] _⦋0⦌) ≫ (Q.picardStack S).ι))

/-- The projection `Pic^e_X → Pic(X)`, `(L, e^*L ≃ O_S) ↦ L`.
See more: Lurie, Elliptic Cohomology I, Notation 5.4.1.
Catalogue: ht-def-relative-picard-functor. -/
def relativePicardπ {S X : Q.dmStacks _⦋0⦌} (e : Edge S X) :
    Q.relativePicard e ⟶ (Q.picardStack X : SSet.{w}) :=
  Limits.pullback.fst _ _

/-- Two pointed stacks `(X, e)`, `(Y, e')` over `S` (`q e = id`, `q' e' = id`), their product
`P = X ×_S Y` (a pullback square of `q`, `q'`), their wedge `W = X ⊔_S Y` (a pushout square of
`e`, `e'`), and the maps the two squares induce, with their coherence 2-cells recorded as data:
`e_X = (id, e' q) : X → P`, `e_Y = (e q', id) : Y → P`, `(e, e') : S → P`, the gluing
`e_X e ≃ (e, e') ≃ e_Y e'`, and `j : W → P` restricting to `e_X` and `e_Y`. Each 2-cell is tied to
the sections and the squares by 3-simplices, so that `j` is the map of the universal properties.
See more: Lurie, Elliptic Cohomology I, Construction 5.4.2.
Catalogue: ht-con-picard-functor-of-line-bundles-trivialized-along-two-pointed. -/
structure PointedPair where
  {base X Y prod wedge : Q.dmStacks _⦋0⦌}
  e : Edge base X
  e' : Edge base Y
  q : Edge X base
  q' : Edge Y base
  section_e : Edge.CompStruct e q (Edge.id base)
  section_e' : Edge.CompStruct e' q' (Edge.id base)
  fst : Edge prod X
  snd : Edge prod Y
  diag : Edge prod base
  fst_q : Edge.CompStruct fst q diag
  snd_q' : Edge.CompStruct snd q' diag
  isPullback : IsPullbackSquare fst_q snd_q'
  inl : Edge X wedge
  inr : Edge Y wedge
  pt : Edge base wedge
  e_inl : Edge.CompStruct e inl pt
  e'_inr : Edge.CompStruct e' inr pt
  isPushout : IsPushoutSquare e_inl e'_inr
  /-- `c_X = e' q : X → Y`, with `q' c_X ≃ q` built from `q' e' ≃ id`. -/
  cX : Edge X Y
  q_e'_cX : Edge.CompStruct q e' cX
  coneX : Edge.CompStruct cX q' q
  coneX_coh : ∃ ρ : Q.dmStacks _⦋3⦌, Q.dmStacks.δ 3 ρ = q_e'_cX.simplex ∧
    Q.dmStacks.δ 0 ρ = section_e'.simplex ∧ Q.dmStacks.δ 2 ρ = Q.dmStacks.σ 1 q.edge ∧
    Q.dmStacks.δ 1 ρ = coneX.simplex
  /-- `e c_X ≃ e'`, built from `q e ≃ id`. -/
  etaX : Edge.CompStruct e cX e'
  etaX_coh : ∃ ρ : Q.dmStacks _⦋3⦌, Q.dmStacks.δ 3 ρ = section_e.simplex ∧
    Q.dmStacks.δ 0 ρ = q_e'_cX.simplex ∧ Q.dmStacks.δ 1 ρ = Q.dmStacks.σ 0 e'.edge ∧
    Q.dmStacks.δ 2 ρ = etaX.simplex
  /-- `c_Y = e q' : Y → X`, with `q c_Y ≃ q'` built from `q e ≃ id`. -/
  cY : Edge Y X
  q'_e_cY : Edge.CompStruct q' e cY
  coneY : Edge.CompStruct cY q q'
  coneY_coh : ∃ ρ : Q.dmStacks _⦋3⦌, Q.dmStacks.δ 3 ρ = q'_e_cY.simplex ∧
    Q.dmStacks.δ 0 ρ = section_e.simplex ∧ Q.dmStacks.δ 2 ρ = Q.dmStacks.σ 1 q'.edge ∧
    Q.dmStacks.δ 1 ρ = coneY.simplex
  /-- `e' c_Y ≃ e`, built from `q' e' ≃ id`. -/
  etaY : Edge.CompStruct e' cY e
  etaY_coh : ∃ ρ : Q.dmStacks _⦋3⦌, Q.dmStacks.δ 3 ρ = section_e'.simplex ∧
    Q.dmStacks.δ 0 ρ = q'_e_cY.simplex ∧ Q.dmStacks.δ 1 ρ = Q.dmStacks.σ 0 e.edge ∧
    Q.dmStacks.δ 2 ρ = etaY.simplex
  /-- `e_X = (id, c_X)`: a map of cones into the pullback (two 3-simplices over `fst`, `snd`
  sharing the face `X → P → S`). -/
  inclX : Edge X prod
  inclX_fst : Edge.CompStruct inclX fst (Edge.id X)
  inclX_snd : Edge.CompStruct inclX snd cX
  inclX_diag : Edge.CompStruct inclX diag q
  inclX_coh : (∃ τ : Q.dmStacks _⦋3⦌, Q.dmStacks.δ 3 τ = inclX_fst.simplex ∧
      Q.dmStacks.δ 0 τ = fst_q.simplex ∧ Q.dmStacks.δ 1 τ = Q.dmStacks.σ 0 q.edge ∧
      Q.dmStacks.δ 2 τ = inclX_diag.simplex) ∧
    ∃ τ : Q.dmStacks _⦋3⦌, Q.dmStacks.δ 3 τ = inclX_snd.simplex ∧
      Q.dmStacks.δ 0 τ = snd_q'.simplex ∧ Q.dmStacks.δ 1 τ = coneX.simplex ∧
      Q.dmStacks.δ 2 τ = inclX_diag.simplex
  /-- `e_Y = (c_Y, id)`: a map of cones into the pullback. -/
  inclY : Edge Y prod
  inclY_fst : Edge.CompStruct inclY fst cY
  inclY_snd : Edge.CompStruct inclY snd (Edge.id Y)
  inclY_diag : Edge.CompStruct inclY diag q'
  inclY_coh : (∃ τ : Q.dmStacks _⦋3⦌, Q.dmStacks.δ 3 τ = inclY_fst.simplex ∧
      Q.dmStacks.δ 0 τ = fst_q.simplex ∧ Q.dmStacks.δ 1 τ = coneY.simplex ∧
      Q.dmStacks.δ 2 τ = inclY_diag.simplex) ∧
    ∃ τ : Q.dmStacks _⦋3⦌, Q.dmStacks.δ 3 τ = inclY_snd.simplex ∧
      Q.dmStacks.δ 0 τ = snd_q'.simplex ∧ Q.dmStacks.δ 1 τ = Q.dmStacks.σ 0 q'.edge ∧
      Q.dmStacks.δ 2 τ = inclY_diag.simplex
  /-- `(e, e') : S → P`: a map of cones into the pullback, from the cone of the sections. -/
  pair : Edge base prod
  pair_fst : Edge.CompStruct pair fst e
  pair_snd : Edge.CompStruct pair snd e'
  pair_diag : Edge.CompStruct pair diag (Edge.id base)
  pair_coh : (∃ τ : Q.dmStacks _⦋3⦌, Q.dmStacks.δ 3 τ = pair_fst.simplex ∧
      Q.dmStacks.δ 0 τ = fst_q.simplex ∧ Q.dmStacks.δ 1 τ = section_e.simplex ∧
      Q.dmStacks.δ 2 τ = pair_diag.simplex) ∧
    ∃ τ : Q.dmStacks _⦋3⦌, Q.dmStacks.δ 3 τ = pair_snd.simplex ∧
      Q.dmStacks.δ 0 τ = snd_q'.simplex ∧ Q.dmStacks.δ 1 τ = section_e'.simplex ∧
      Q.dmStacks.δ 2 τ = pair_diag.simplex
  /-- The gluing `e_X e ≃ (e, e')`, compatible with `fst`, `snd` and `diag`. -/
  glueX : Edge.CompStruct e inclX pair
  glueX_coh : (∃ τ : Q.dmStacks _⦋3⦌, Q.dmStacks.δ 3 τ = glueX.simplex ∧
      Q.dmStacks.δ 0 τ = inclX_fst.simplex ∧ Q.dmStacks.δ 1 τ = pair_fst.simplex ∧
      Q.dmStacks.δ 2 τ = Q.dmStacks.σ 1 e.edge) ∧
    (∃ τ : Q.dmStacks _⦋3⦌, Q.dmStacks.δ 3 τ = glueX.simplex ∧
      Q.dmStacks.δ 0 τ = inclX_snd.simplex ∧ Q.dmStacks.δ 1 τ = pair_snd.simplex ∧
      Q.dmStacks.δ 2 τ = etaX.simplex) ∧
    ∃ τ : Q.dmStacks _⦋3⦌, Q.dmStacks.δ 3 τ = glueX.simplex ∧
      Q.dmStacks.δ 0 τ = inclX_diag.simplex ∧ Q.dmStacks.δ 1 τ = pair_diag.simplex ∧
      Q.dmStacks.δ 2 τ = section_e.simplex
  /-- The gluing `e_Y e' ≃ (e, e')`, compatible with `fst`, `snd` and `diag`. -/
  glueY : Edge.CompStruct e' inclY pair
  glueY_coh : (∃ τ : Q.dmStacks _⦋3⦌, Q.dmStacks.δ 3 τ = glueY.simplex ∧
      Q.dmStacks.δ 0 τ = inclY_fst.simplex ∧ Q.dmStacks.δ 1 τ = pair_fst.simplex ∧
      Q.dmStacks.δ 2 τ = etaY.simplex) ∧
    (∃ τ : Q.dmStacks _⦋3⦌, Q.dmStacks.δ 3 τ = glueY.simplex ∧
      Q.dmStacks.δ 0 τ = inclY_snd.simplex ∧ Q.dmStacks.δ 1 τ = pair_snd.simplex ∧
      Q.dmStacks.δ 2 τ = Q.dmStacks.σ 1 e'.edge) ∧
    ∃ τ : Q.dmStacks _⦋3⦌, Q.dmStacks.δ 3 τ = glueY.simplex ∧
      Q.dmStacks.δ 0 τ = inclY_diag.simplex ∧ Q.dmStacks.δ 1 τ = pair_diag.simplex ∧
      Q.dmStacks.δ 2 τ = section_e'.simplex
  /-- `j : W → P`: a map of cocones out of the pushout (two 3-simplices over `e`, `e'` sharing
  the face `S → W → P`). -/
  incl : Edge wedge prod
  inl_incl : Edge.CompStruct inl incl inclX
  inr_incl : Edge.CompStruct inr incl inclY
  pt_incl : Edge.CompStruct pt incl pair
  incl_coh : (∃ τ : Q.dmStacks _⦋3⦌, Q.dmStacks.δ 3 τ = e_inl.simplex ∧
      Q.dmStacks.δ 0 τ = inl_incl.simplex ∧ Q.dmStacks.δ 1 τ = pt_incl.simplex ∧
      Q.dmStacks.δ 2 τ = glueX.simplex) ∧
    ∃ τ : Q.dmStacks _⦋3⦌, Q.dmStacks.δ 3 τ = e'_inr.simplex ∧
      Q.dmStacks.δ 0 τ = inr_incl.simplex ∧ Q.dmStacks.δ 1 τ = pt_incl.simplex ∧
      Q.dmStacks.δ 2 τ = glueY.simplex

variable {Q} in
/-- `Pic^Δ_{X,Y}`: line bundles on `X ×_S Y` with trivializations along `X` and along `Y` that
agree at `(e, e')`, i.e. trivialized along the wedge: `fib(j^* : Pic(X ×_S Y) → Pic(X ⊔_S Y))`.
See more: Lurie, Elliptic Cohomology I, Construction 5.4.2.
Catalogue: ht-con-picard-functor-of-line-bundles-trivialized-along-two-pointed. -/
def PointedPair.trivializedPicard (T : Q.PointedPair) : SSet.{w} :=
  Q.relativePicard T.incl

end QCohStacks

end AlgebraicGeometry.Spectral

namespace ComplementaryLemmas.Spectral

open AlgebraicGeometry.Spectral

/-- Let `a t : Z t → X t` and `b t : Z t → Y t` be maps in an ∞-category for the points `t` of `T`,
and `φ t : X t → Y t`. Then `b t` is the composite `φ t ∘ a t`, naturally in `t`. -/
def IsComposite {D T : SSet.{w}} (a b : T ⟶ edgewiseSubdivision.obj D) (φ : T ⊗ Δ[1] ⟶ D) : Prop :=
  ∃ H : SSet.Homotopy a b,
    H.h ≫ D.twistedDiagonal = lift (fst _ _ ≫ a ≫ D.twistedDiagonal ≫ fst _ _) φ

end ComplementaryLemmas.Spectral
