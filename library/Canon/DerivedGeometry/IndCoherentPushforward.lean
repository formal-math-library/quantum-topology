import Canon.DerivedGeometry.IndCoherentSheaves
import Canon.DerivedGeometry.PrestackFibreProduct
import Canon.DerivedGeometry.UnderlyingScheme
import Canon.InfinityCat.ExchangeMap
import Canon.InfinityCat.ExtensionSquare
import Canon.InfinityCat.FilteredExtension
import Canon.InfinityCat.IndCompletionPredicate
import Canon.InfinityCat.TStructure
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Pushforward of ind-coherent sheaves

The functor `Ψ : IndCoh(X) ⟶ QCoh(X)` extends the inclusion of the coherent sheaves.  The
pushforward `f_* : IndCoh(X) ⟶ IndCoh(Y)` is the continuous left t-exact functor that lies over the
pushforward of quasi-coherent sheaves.  On a fibre product the two composite pushforwards are
identified by the isomorphism that lies over that of quasi-coherent sheaves.  For proper maps it
gives the base change map of their right adjoints.

## Main definitions

* `DerivedGeometry.Prestack.IsIndCoherentPushforward f jX jY F`: `F` is the pushforward along `f`
  of ind-coherent sheaves.
* `DerivedGeometry.Prestack.IsPushforwardTransformation`: the isomorphism between the composite
  pushforwards of ind-coherent sheaves around a fibre product.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X Y Y' : Prestack k}

/-- Pullback of quasi-coherent sheaves along `f`, a functor `QCoh(Y) ⟶ QCoh(X)` of
infinity-categories. -/
noncomputable abbrev qcohPullback (f : X ⟶ Y) :
    (⟨(QCoh Y : SSet.{u + 1}), quasicategory_qcoh Y⟩ : SSet.QCat.{u + 1}) ⟶
      ⟨(QCoh X : SSet.{u + 1}), quasicategory_qcoh X⟩ :=
  ObjectProperty.homMk (underlyingPullback f)

/-- A pushforward of quasi-coherent sheaves along `f`: a right adjoint of pullback. -/
def QCohPushforward (f : X ⟶ Y) : Type (u + 1) :=
  (G : _) × InfinityCat.Adjunction (qcohPullback f) G

/-- Ind-coherent sheaves form a quasicategory. -/
theorem quasicategory_indCoherentSheaves (X : Prestack k) :
    SSet.Quasicategory (indCoherentSheaves X : SSet.{u + 1}) := by
  by_cases hX : IsSchemeAlmostFiniteType X
  · rw [indCoherentSheaves_eq hX]
    have (Y Z : ObjectProperty.FullSubcategory SSet.KanComplex.{u}) :
        SSet.KanComplex (SimplicialCategory.sHom Y Z) :=
      have := Z.property
      inferInstanceAs (SSet.KanComplex ((ihom Y.obj).obj Z.obj))
    have : SSet.kanComplexNerve.{u}.Quasicategory :=
      CoherentNerve.quasicategory_simplicialNerve
    have h : ∀ P : (SSet.presheaves.{u} (coherentSheaves X)) _⦋0⦌ → Prop,
      SSet.fullSubcomplex _ P = InfinityCat.fullSubcomplex _ {F | P F} := fun _ => rfl
    rw [SSet.indCategory, h]
    exact InfinityCat.quasicategory_fullSubcomplex _
  · have h : indCoherentSheaves X = ⊥ := if_neg hX
    exact ⟨fun n i σ _ _ => (h.le _ (σ.app (Opposite.op ⦋0⦌)
      (SSet.horn.const n i i (Opposite.op ⦋0⦌))).2).elim⟩

/-- A functor of ind-coherent sheaves, as functor of infinity-categories. -/
noncomputable abbrev indCohFunctor
    (F : (indCoherentSheaves X : SSet.{u + 1}) ⟶ (indCoherentSheaves Y : SSet.{u + 1})) :
    (⟨(indCoherentSheaves X : SSet.{u + 1}), quasicategory_indCoherentSheaves X⟩ :
        SSet.QCat.{u + 1}) ⟶
      ⟨(indCoherentSheaves Y : SSet.{u + 1}), quasicategory_indCoherentSheaves Y⟩ :=
  ObjectProperty.homMk F

section Over

variable {IX IY : SSet.{u + 1}}

/-- `j` exhibits `IX` as the Ind-completion of the coherent sheaves on `X`, and `Ψ` is the
ind-extension of their inclusion in the quasi-coherent sheaves. -/
def IsIndExtension (j : coherentSheaves X ⟶ IX) (Ψ : IX ⟶ (QCoh X : SSet.{u + 1})) : Prop :=
  InfinityCat.IsIndCompletion.{u} j ∧
    InfinityCat.IsFilteredExtension.{u} j (coherentSheavesIncl X) Ψ

/-- Let `ΨX` and `ΨY` be functors to the quasi-coherent sheaves on `X` and `Y`.  The functor `F` is
continuous and left t-exact: it preserves small colimits and keeps the coconnective objects, which
are right orthogonal to those that `ΨX` and `ΨY` send to connective sheaves. -/
def IsContinuousLeftExact (ΨX : IX ⟶ (QCoh X : SSet.{u + 1})) (ΨY : IY ⟶ (QCoh Y : SSet.{u + 1}))
    (F : IX ⟶ IY) : Prop :=
  SSet.PreservesSmallColimits.{u} F ∧
    ∀ x ∈ InfinityCat.rightOrthogonal IX {x | ΨX.app _ x ∈ connectiveSheaves X},
      F.app _ x ∈ InfinityCat.rightOrthogonal IY {y | ΨY.app _ y ∈ connectiveSheaves Y}

/-- The functor `F` is continuous, left t-exact and lies over the pushforward `f_*` of
quasi-coherent sheaves, the right adjoint of pullback: `F` followed by `ΨY` is `ΨX` followed by
`f_*`. -/
def IsPushforwardOver (f : X ⟶ Y) (ΨX : IX ⟶ (QCoh X : SSet.{u + 1}))
    (ΨY : IY ⟶ (QCoh Y : SSet.{u + 1})) (F : IX ⟶ IY) : Prop :=
  ∃ fqc, Nonempty (InfinityCat.Adjunction (qcohPullback f) fqc) ∧ IsContinuousLeftExact ΨX ΨY F ∧
    InfinityCat.AreNaturallyEquivalent (ΨX ≫ fqc.hom) (F ≫ ΨY)

/-- The natural equivalences from `F` to `G`. -/
def NaturalEquivalence (F G : IX ⟶ IY) : Type (u + 1) :=
  {θ : IX ⊗ Δ[1] ⟶ IY // SSet.ι₀ ≫ θ = F ∧ SSet.ι₁ ≫ θ = G ∧
    InfinityCat.IsInvertibleTransformation θ}

end Over

/-- Let `f : X ⟶ Y` be a map of schemes almost of finite type.  The functor
`F : IndCoh(X) ⟶ IndCoh(Y)` is the *pushforward of ind-coherent sheaves* along `f`: it is continuous
and left t-exact, and `F` followed by `Ψ` is `Ψ` followed by the pushforward of quasi-coherent
sheaves, the right adjoint of pullback.  Here `jX` and `jY` are the inclusions of the coherent
sheaves, whose ind-extensions are the functors `Ψ`.  If the pushforward of quasi-coherent sheaves
carries coherent sheaves to coherent ones, as for proper `f`, these are the extensions of its
restriction to the coherent sheaves that preserve filtered colimits
(`DerivedGeometry.Prestack.isIndCoherentPushforward_iff`).  Along every map of schemes almost of
finite type there is such a functor (`DerivedGeometry.Prestack.exists_isIndCoherentPushforward`),
and any two are naturally equivalent
(`DerivedGeometry.Prestack.IsIndCoherentPushforward.areNaturallyEquivalent`).

See more: gaitsgory-rozenblyum-vol1 p.221 ; gaitsgory-rozenblyum-vol1 p.233
Convention: IndCoh is Ind(Coh) through jX and jY, any maps that exhibit it so, in the source the Yoneda embeddings; F is unique up to equivalence, so it is given as a condition; k is any commutative ring that contains ℚ, in the source a field; linearity over complexes, which follows, is not recorded; continuous means that small colimits are preserved. -/
def IsIndCoherentPushforward (f : X ⟶ Y)
    (jX : coherentSheaves X ⟶ (indCoherentSheaves X : SSet.{u + 1}))
    (jY : coherentSheaves Y ⟶ (indCoherentSheaves Y : SSet.{u + 1}))
    (F : (indCoherentSheaves X : SSet.{u + 1}) ⟶ (indCoherentSheaves Y : SSet.{u + 1})) : Prop :=
  ∃ ΨX ΨY, IsIndExtension jX ΨX ∧ IsIndExtension jY ΨY ∧ IsPushforwardOver f ΨX ΨY F

/-- Let `P` be the fibre product of `g : Y' ⟶ Y` and `f : X ⟶ Y`, with projections `p` to `Y'`
and `q` to `X`.  The functors `Fq`, `Ff`, `Fp`, `Fg` are the pushforwards of ind-coherent sheaves
along `q`, `f`, `p`, `g`, and `α` is *the isomorphism of functors* from `q_*` followed by `f_*` to
`p_*` followed by `g_*`: for identifications of the four functors with the pushforwards of
quasi-coherent sheaves, the functors `Ψ` take it to the isomorphism of the latter.  One choice
`pick` gives a functor `Ψ` for each scheme, a right adjoint of pullback for each map and an
identification for each pushforward.  For proper `f`, with right adjoints `p^!` and `f^!` of `p_*`
and `f_*`, the isomorphism gives rise to the base change map from `p^!` followed by `q_*` to `g_*`
followed by `f^!`, its exchange map.  As for these pushforwards, `k` is any commutative ring that
contains `ℚ`, in the source a field, and `jX`, `jY`, `jY'` and `jP` are any maps that exhibit the
ind-coherent sheaves as Ind-completions.

See more: gaitsgory-rozenblyum-vol1 p.234 ; gaitsgory-rozenblyum-vol1 p.222
Convention: the four functors are the pushforwards of ind-coherent sheaves, for which the choices of adjunctions and identifications do not matter up to automorphisms of them; α is the isomorphism of the source's functor IndCoh for some identifications with QCoh, one for each functor; (5.1) is its exchange map; through the identifications, which the source's functors carry, a unique equivalence to these takes α to the source's isomorphism; another choice of them changes α by automorphisms of the four functors, not the invertibility of (5.1); α exists for all f and g, proper or not. -/
def IsPushforwardTransformation (g : Y' ⟶ Y) (f : X ⟶ Y)
    (jX : coherentSheaves X ⟶ (indCoherentSheaves X : SSet.{u + 1}))
    (jY : coherentSheaves Y ⟶ (indCoherentSheaves Y : SSet.{u + 1}))
    (jY' : coherentSheaves Y' ⟶ (indCoherentSheaves Y' : SSet.{u + 1}))
    (jP : coherentSheaves (fibreProduct g f) ⟶
      (indCoherentSheaves (fibreProduct g f) : SSet.{u + 1}))
    (Fq : (indCoherentSheaves (fibreProduct g f) : SSet.{u + 1}) ⟶
      (indCoherentSheaves X : SSet.{u + 1}))
    (Ff : (indCoherentSheaves X : SSet.{u + 1}) ⟶ (indCoherentSheaves Y : SSet.{u + 1}))
    (Fp : (indCoherentSheaves (fibreProduct g f) : SSet.{u + 1}) ⟶
      (indCoherentSheaves Y' : SSet.{u + 1}))
    (Fg : (indCoherentSheaves Y' : SSet.{u + 1}) ⟶ (indCoherentSheaves Y : SSet.{u + 1}))
    (α : (indCoherentSheaves (fibreProduct g f) : SSet.{u + 1}) ⊗ Δ[1] ⟶
      (indCoherentSheaves Y : SSet.{u + 1})) : Prop :=
  (IsIndCoherentPushforward (fibreProduct.snd g f) jP jX Fq ∧ IsIndCoherentPushforward f jX jY Ff ∧
      IsIndCoherentPushforward (fibreProduct.fst g f) jP jY' Fp ∧
      IsIndCoherentPushforward g jY' jY Fg) ∧
    InfinityCat.IsInvertibleTransformation α ∧
    (∃ (pick : ∀ {T : Type (u + 1)}, Nonempty T → T) (hX : Nonempty {Ψ // IsIndExtension jX Ψ})
      (hY : Nonempty {Ψ // IsIndExtension jY Ψ}) (hY' : Nonempty {Ψ // IsIndExtension jY' Ψ})
      (hP : Nonempty {Ψ // IsIndExtension jP Ψ})
      (hq : Nonempty (QCohPushforward (fibreProduct.snd g f))) (hf : Nonempty (QCohPushforward f))
      (hp : Nonempty (QCohPushforward (fibreProduct.fst g f))) (hg : Nonempty (QCohPushforward g))
      (θq : Nonempty (NaturalEquivalence ((pick hP).1 ≫ (pick hq).1.hom) (Fq ≫ (pick hX).1)))
      (θf : Nonempty (NaturalEquivalence ((pick hX).1 ≫ (pick hf).1.hom) (Ff ≫ (pick hY).1)))
      (θp : Nonempty (NaturalEquivalence ((pick hP).1 ≫ (pick hp).1.hom) (Fp ≫ (pick hY').1)))
      (θg : Nonempty (NaturalEquivalence ((pick hY').1 ≫ (pick hg).1.hom) (Fg ≫ (pick hY).1)))
      (γ : _) (β : _),
      InfinityCat.IsExchangeMap (pick hf).2 (pick hp).2 (qcohPullback g)
          (qcohPullback (fibreProduct.snd g f)) (fibreProduct.pullbackTransformation g f) γ ∧
        InfinityCat.IsExchangeMap (pick hq).2 (pick hg).2 (pick hf).1 (pick hp).1 γ β ∧
        InfinityCat.IsExtensionOfSquare (pick hP).1 (pick hX).1 (pick hY').1 (pick hY).1 Fq Ff Fp Fg
          (pick hq).1.hom (pick hf).1.hom (pick hp).1.hom (pick hg).1.hom (pick θq).1 (pick θf).1
          (pick θp).1 (pick θg).1 α β) ∧
    (IsProperMap f.hom → ∀ Gp Gf (Ap : InfinityCat.Adjunction (indCohFunctor Fp) Gp)
      (Af : InfinityCat.Adjunction (indCohFunctor Ff) Gf),
      ∃ δ, InfinityCat.IsExchangeMap Ap Af (indCohFunctor Fq) (indCohFunctor Fg) α δ)

end DerivedGeometry.Prestack
