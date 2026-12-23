import Canon.AlgebraicTopology.Quasicategory.Operad.Algebra
import Canon.AlgebraicTopology.Quasicategory.Operad.MonoidalStructure
import Canon.AlgebraicTopology.Quasicategory.Operad.Preoperad
import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Discrete
import Canon.AlgebraicTopology.Spectrum.ModuleSpectrum.Connective
import Canon.AlgebraicTopology.Spectrum.RingSpectrum.Ek
/-!
# Modules and algebras over ring spectra

The monoidal ∞-category of left modules over an `E_{k+1}`-ring, the `E_k`-algebras and the
commutative algebras over such a ring, and the connective and the discrete ones among the algebras.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

noncomputable section

namespace AdditionalLemmas

open SSet

/-- The colour of `E_k^⊗`, its only object over `⟨1⟩`. For `k = ∞` it is `⟨1⟩` itself. -/
def ekColour (T : LittleCubesTower.{u}) (k : ℕ∞) : (T.ekOperad k) _⦋0⦌ :=
  @ENat.recTopCoe (fun k => (T.ekOperad k) _⦋0⦌) (finStarVertex 1) T.colour k

/-- A *product of little cubes*: a bifunctor of ∞-operads `E_1^⊗ × E_k^⊗ ⟶ E_{k+1}^⊗`. For little
cubes it is the product of an interval with a `k`-dimensional cube. A tower of little cubes
∞-operads has only the inclusions of `E_k^⊗` in `E_{k+1}^⊗`, so the product is given besides. -/
structure CubeProduct (T : LittleCubesTower.{u}) (k : ℕ∞) where
  /-- The bifunctor. -/
  map : T.operad 1 ⊗ T.ekOperad k ⟶ T.ekOperad (k + 1)
  /-- It lies over the smash product `⟨m⟩ ∧ ⟨n⟩ = ⟨mn⟩` of pointed finite sets. -/
  map_proj : map ≫ T.ekProj (k + 1) = (T.proj 1 ⊗ₘ T.ekProj k) ≫ Preoperad.finPointedSmash
  map_inert : ∀ e e', IsInertOver (T.proj 1) e → IsInertOver (T.ekProj k) e' →
    IsInertOver (T.ekProj (k + 1)) (map.app _ (e, e'))
  /-- The product with the colour of `E_k^⊗` is the inclusion of `E_1^⊗` in `E_{k+1}^⊗`. -/
  map_colour : lift (𝟙 _) (const (ekColour T k)) ≫ map =
    (T.ekMap (k' := ((1 : ℕ) : ℕ∞)) (k := k + 1) (by simp)).1

section Families

variable {E C : SSet.{u}} (p : E ⟶ finPointedNerve.{u}) (q : C ⟶ finPointedNerve.{u})
  (A : assNerve.{u} ⊗ E ⟶ C)

/-- The functors `LM^⊗ ⟶ C` over `x ↦ x ∧ e`, for objects `e` of `E`, that restrict to `A(-, e)` on
`Assoc^⊗`, and families of these over the simplices of `E`. -/
abbrev leftModuleFunctors : SSet.{u} :=
  pullback (lift ((ihom lmNerve.{u}).map q) ((pre assToLM).app C))
    (lift (curry ((lmProj ⊗ₘ p) ≫ Preoperad.finPointedSmash)) (curry A))

/-- The functor `LM^⊗ ⟶ C` of a vertex of `leftModuleFunctors`. -/
def leftModuleFunctors.functor (v : (leftModuleFunctors p q A) _⦋0⦌) : lmNerve.{u} ⟶ C :=
  homOfVertex ((pullback.fst _ _ : leftModuleFunctors p q A ⟶ _).app _ v)

/-- The *left modules over a family of associative algebras* `A(-, e)` in `C`, for `e` in `E`: the
functors `LM^⊗ ⟶ C` of `leftModuleFunctors` that carry inert edges to inert edges.
See more: Lurie, Higher Algebra, Construction 3.2.4.1 and Notation 7.1.2.5. -/
def leftModulesOver : (leftModuleFunctors p q A).Subcomplex :=
  Subcomplex.largestWith _ 0 fun v =>
    ∀ e, IsInertOver lmProj e → IsInertOver q ((leftModuleFunctors.functor p q A v).app _ e)

/-- The map that sends a left module over `A(-, e)` to `e`. -/
def leftModulesOver.proj : (leftModulesOver p q A : SSet.{u}) ⟶ E :=
  (leftModulesOver p q A).ι ≫ pullback.snd _ _

theorem lift_const_const_finPointedSmash {X : SSet.{u}} (a b : ℕ) :
    lift (const (X := X) (finStarVertex a)) (const (finStarVertex b)) ≫
      Preoperad.finPointedSmash = const (finStarVertex (a * b)) :=
  (const_comp (X := X) (Y := finPointedNerve.{u} ⊗ finPointedNerve.{u})
    (finStarVertex a, finStarVertex b) Preoperad.finPointedSmash).trans
      (congrArg const (ULift.ext _ _ (ComposableArrows.ext₀ rfl)))

/-- The value at `x` of a functor of `leftModuleFunctors` over `e` lies over `x ∧ e`. -/
theorem leftModuleFunctors.eval_proj (x : LM) :
    (pullback.fst _ _ : leftModuleFunctors p q A ⟶ _) ≫
        (lift (const (lmVertex x)) (𝟙 _) ≫ (ihom.ev lmNerve.{u}).app C) ≫ q =
      pullback.snd _ _ ≫ lift (const (lmProj.app _ (lmVertex x))) p ≫
        Preoperad.finPointedSmash := by
  have h := congrArg (· ≫ fst _ _) (pullback.condition
    (f := lift ((ihom lmNerve.{u}).map q) ((pre assToLM).app C))
    (g := lift (curry ((lmProj ⊗ₘ p) ≫ Preoperad.finPointedSmash)) (curry A)))
  simp only [Category.assoc, lift_fst] at h
  rw [Category.assoc, ← ihom.ev_naturality, lift_whiskerLeft_assoc, Category.id_comp,
    comp_lift_assoc, comp_const, h, ← Category.id_comp (_ ≫ curry _), ← lift_whiskerLeft_assoc,
    whiskerLeft_comp_assoc, whiskerLeft_curry_ihom_ev_app, lift_whiskerLeft_assoc, Category.id_comp,
    lift_map_assoc, const_comp, comp_lift_assoc, comp_const]

/-- The forgetful functor: the value of a left module at the module colour `m`, for the left modules
over `⟨1⟩`. -/
def leftModulesOver.forget :
    underlyingCategory (proj p q A ≫ p) ⟶ underlyingCategory q :=
  pullback.lift (pullback.fst _ _ ≫ (leftModulesOver p q A).ι ≫ pullback.fst _ _ ≫
      lift (const (lmVertex (LM.ofColor .m))) (𝟙 _) ≫ (ihom.ev lmNerve.{u}).app C)
    (pullback.snd _ _) (by
      have e := pullback.condition (f := proj p q A ≫ p) (g := const (X := Δ[0]) (finStarVertex 1))
      have h := leftModuleFunctors.eval_proj p q A (LM.ofColor .m)
      rw [Category.assoc] at h
      simp only [Category.assoc]
      rw [h, ← Category.assoc (leftModulesOver p q A).ι, ← Category.assoc (pullback.fst _ _)]
      change (pullback.fst _ _ ≫ proj p q A) ≫ _ = _
      rw [comp_lift_assoc]
      exact (congrArg₂ (fun a b => lift a b ≫ Preoperad.finPointedSmash) (comp_const _ _)
        ((Category.assoc _ _ _).trans (e.trans (comp_const _ _)))).trans
          ((lift_const_const_finPointedSmash 1 1).trans (comp_const _ _).symm))

end Families

/-- The family of associative algebras of spectra, indexed by `E_k^⊗`, of an `E_{k+1}`-ring `R`: the
composite `Assoc^⊗ × E_k^⊗ ⟶ E_1^⊗ × E_k^⊗ ⟶ E_{k+1}^⊗ ⟶ Sp^⊗`.
See more: Lurie, Higher Algebra, Notation 7.1.2.5. -/
def algebraFamily {T : LittleCubesTower.{u + 1}} {Sp : SmashProductSpectra.{u}} {k : ℕ∞}
    (P : CubeProduct T k) (R : (ekRings T Sp (k + 1)) _⦋0⦌) :
    assNerve.{u + 1} ⊗ T.ekOperad k ⟶ Sp.tensorCat :=
  T.assSection ▷ T.ekOperad k ≫ P.map ≫ relativeFunctorSpace.toHom R.1

end AdditionalLemmas

namespace SSet

open AdditionalLemmas

variable (T : LittleCubesTower.{u + 1}) (Sp : SmashProductSpectra.{u})

/-- The `E_k`-monoidal ∞-category `LMod_R^⊗ ⟶ E_k^⊗` of left modules over an `E_{k+1}`-ring `R`.
Its total space is built from `R` through a product of little cubes: it consists of the left modules
over the family of associative algebras that `R` gives, indexed by `E_k^⊗`. The source proves that
the map to `E_k^⊗` is an `E_k`-monoidal ∞-category; here this is a condition.
See more: Lurie, Higher Algebra, Definition 7.1.3.5.
Catalogue: ht-def-ek-algebra-over-a-ring-spectrum. -/
structure LeftModuleMonoidalCategory (k : ℕ∞) (R : (ekRings T Sp (k + 1)) _⦋0⦌) where
  /-- The product of little cubes. -/
  product : CubeProduct T k
  isOMonoidal : IsOMonoidal (T.ekProj k)
    (leftModulesOver.proj (T.ekProj k) Sp.proj (algebraFamily product R))

variable {T Sp} {k : ℕ∞} {R : (ekRings T Sp (k + 1)) _⦋0⦌}

/-- The total ∞-category `LMod_R^⊗`. -/
abbrev LeftModuleMonoidalCategory.tensorCat (L : LeftModuleMonoidalCategory T Sp k R) :
    SSet.{u + 1} :=
  leftModulesOver (T.ekProj k) Sp.proj (algebraFamily L.product R)

/-- The structure map `LMod_R^⊗ ⟶ E_k^⊗`. -/
abbrev LeftModuleMonoidalCategory.proj (L : LeftModuleMonoidalCategory T Sp k R) :
    L.tensorCat ⟶ T.ekOperad k :=
  leftModulesOver.proj _ _ _

/-- The forgetful functor `LMod_R ⟶ Sp`: the underlying object of a left module, then
`Sp^⊗_⟨1⟩ ≃ Sp`.
See more: Lurie, Higher Algebra, Definition 7.1.3.5.
Catalogue: ht-def-ek-algebra-over-a-ring-spectrum. -/
def LeftModuleMonoidalCategory.forget (L : LeftModuleMonoidalCategory T Sp k R) :
    underlyingCategory (L.proj ≫ T.ekProj k) ⟶ infinityCategoryOfSpectra.{u} :=
  leftModulesOver.forget _ _ _ ≫ Sp.toSpectra

/-- `Alg^{(k)}_R = Alg_{E_k}(LMod_R)`, the ∞-category of `E_k`-algebras over the `E_{k+1}`-ring `R`:
the sections `E_k^⊗ → LMod_R^⊗` of `proj` carrying inert edges to inert edges.
See more: Lurie, Higher Algebra, Definition 7.1.3.5.
Catalogue: ht-def-ek-algebra-over-a-ring-spectrum. -/
abbrev ekAlgebrasOverRing (L : LeftModuleMonoidalCategory T Sp k R) : SSet.{u + 1} :=
  edgePreservingFunctors (𝟙 (T.ekOperad k)) L.proj (IsInertOver (T.ekProj k))
    (IsInertOver (L.proj ≫ T.ekProj k))

/-- The underlying functor of an `E_k`-algebra `A` over `R`: `A` restricted to the underlying
∞-categories, `E_k = E_k^⊗_⟨1⟩ → LMod_R`; at the colour it is the underlying left `R`-module of `A`.
See more: Lurie, Higher Algebra, Definition 7.1.3.5.
Catalogue: ht-def-ek-algebra-over-a-ring-spectrum. -/
def ekAlgebrasOverRing.underlying {L : LeftModuleMonoidalCategory T Sp k R}
    (A : (ekAlgebrasOverRing L) _⦋0⦌) :
    underlyingCategory (T.ekProj k) ⟶ underlyingCategory (L.proj ≫ T.ekProj k) :=
  pullback.lift (pullback.fst _ _ ≫ relativeFunctorSpace.toHom A.1) (pullback.snd _ _) (by
    have key : ∀ {K S D : SSet.{u + 1}} {f : K ⟶ S} {q : D ⟶ S}
        (v : (relativeFunctorSpace f q) _⦋0⦌), relativeFunctorSpace.toHom v ≫ q = f :=
      fun {K S D f q} v => by
        have hc := congrArg (fun φ => yonedaEquiv.symm v ≫ φ) (pullback.condition
          (f := (ihom K).map q) (g := const (X := Δ[0]) (yonedaEquiv (curry (fst K Δ[0] ≫ f)))))
        simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp, comp_const] at hc
        rw [relativeFunctorSpace.toHom, homOfVertex, Category.assoc, ← uncurry_natural_right,
          SSet.yonedaEquiv_symm_comp, hc, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
          uncurry_curry, lift_fst_assoc, Category.id_comp]
    have hA := key A.1
    have h : relativeFunctorSpace.toHom A.1 ≫ L.proj ≫ T.ekProj k = T.ekProj k :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ T.ekProj k) hA).trans (Category.id_comp (T.ekProj k)))
    exact (Category.assoc _ _ _).trans
      ((congrArg (pullback.fst (T.ekProj k) _ ≫ ·) h).trans pullback.condition))

/-- `CAlg_R = CAlg(Mod_R)`, the ∞-category of `E_∞`-algebras over an `E_∞`-ring `R`: the sections
of `Mod_R^⊗ → N(Fin∗)` that carry inert edges to inert edges. This is Definition 7.1.3.5 at
`k = ∞`, where `E_∞^⊗ = N(Fin∗)`.
See more: Lurie, Higher Algebra, Variant 7.1.3.8.
Catalogue: ht-def-e-algebra-over-a-ring-spectrum. -/
abbrev commAlgebrasOverRing {R : (ekRings T Sp (⊤ + 1)) _⦋0⦌}
    (L : LeftModuleMonoidalCategory T Sp ⊤ R) : SSet.{u + 1} :=
  operadAlgebras (𝟙 finPointedNerve.{u + 1}) L.proj

/-- The levels `E(i, i)`, `i ∈ ℤ`, of a spectrum `E` of `Sp = Sp(S_*)`
(`infinityCategoryOfSpectra`): the Kan complex underlying the pointed space `E(i, i)`, read as
`ekRings.IsDiscrete` reads them.
See more: Lurie, Higher Algebra, Remark 7.1.0.3.
Catalogue: ht-def-connective-algebra. -/
def spectrumLevels (E : infinityCategoryOfSpectra.{u} _⦋0⦌) (i : ℤ) : SSet.{u} :=
  ((show kanComplexNerve.{u} _⦋0⦌ from
    (stabilizationEval infinityCategoryOfPointedSpaces.{u} i ≫
      pointedObjectCategory.forget infinityCategoryOfSpaces.{u}).app _ E).obj ⟨⟨0⟩⟩).obj

/-- Levels `K i ≃ Ω K (i + 1)` are *connective*: every `K (m + 1)`, `m ≥ 0`, is
connected, i.e. `π_{-m - 1} ≃ 0`.
See more: Lurie, Higher Algebra, §7.1.3, unnumbered prose preceding Lemma 7.1.3.10.
Catalogue: ht-def-connective-algebra. -/
def IsConnectiveLevels (K : ℤ → SSet.{u}) : Prop :=
  ∀ m : ℕ, Subsingleton (π₀ (K (m + 1)))

/-- Levels `K i ≃ Ω K (i + 1)` are *coconnective* (`0`-truncated): `K 0` has trivial
`π_n` (`n ≥ 1`) at every vertex, i.e. `π_n ≃ 0` for `n > 0`.
See more: Lurie, Higher Algebra, Definition 7.1.3.17.
Catalogue: ht-def-discrete-algebra. -/
def IsCoconnectiveLevels (K : ℤ → SSet.{u}) : Prop :=
  ∀ (n : ℕ) (x : (K 0) _⦋0⦌) (f : SSet.PtSimplex (K 0) (n + 1) x),
    Nonempty (SSet.PtSimplex.RelStruct f .const 0)

/-- An `E_k`-algebra `A` over `R` is *connective* if its underlying spectrum, the one at the colour
of `E_k^⊗`, has `π_n A = 0` for `n < 0`.
See more: Lurie, Higher Algebra, §7.1.3, unnumbered prose preceding Lemma 7.1.3.10.
See more: Lurie, Higher Algebra, p. 1216, unnumbered (following Warning 7.1.3.9).
Catalogue: ht-def-connective-algebra. -/
def IsConnectiveAlgebra (L : LeftModuleMonoidalCategory T Sp k R)
    (A : (ekAlgebrasOverRing L) _⦋0⦌) : Prop :=
  ∀ c : Color (T.ekProj k),
    IsConnectiveLevels (spectrumLevels (L.forget.app _ ((ekAlgebrasOverRing.underlying A).app _ c)))

/-- `Alg^{(k),cn}_R`, the full subcategory of `Alg^{(k)}_R` on the connective `E_k`-algebras over
`R`.
See more: Lurie, Higher Algebra, §7.1.3, unnumbered prose preceding Lemma 7.1.3.10.
See more: Lurie, Higher Algebra, p. 1216, unnumbered (following Warning 7.1.3.9).
Catalogue: ht-def-connective-algebra. -/
abbrev connectiveAlgebras (L : LeftModuleMonoidalCategory T Sp k R) :
    (ekAlgebrasOverRing L).Subcomplex :=
  fullSubcomplex _ (IsConnectiveAlgebra L)

/-- An `E_k`-algebra `A` over `R` is *discrete* if it is connective and `0`-truncated: its
underlying spectrum has `π_n A = 0` for all `n ≠ 0`.
See more: Lurie, Higher Algebra, Definition 7.1.3.17.
Catalogue: ht-def-discrete-algebra. -/
def IsDiscreteAlgebra (L : LeftModuleMonoidalCategory T Sp k R)
    (A : (ekAlgebrasOverRing L) _⦋0⦌) : Prop :=
  IsConnectiveAlgebra L A ∧ ∀ c : Color (T.ekProj k),
    IsCoconnectiveLevels
      (spectrumLevels (L.forget.app _ ((ekAlgebrasOverRing.underlying A).app _ c)))

/-- `Alg^{(k),disc}_R`, the full subcategory of `Alg^{(k)}_R` on the discrete `E_k`-algebras over
`R`.
See more: Lurie, Higher Algebra, Definition 7.1.3.17.
Catalogue: ht-def-discrete-algebra. -/
abbrev discreteAlgebras (L : LeftModuleMonoidalCategory T Sp k R) :
    (ekAlgebrasOverRing L).Subcomplex :=
  fullSubcomplex _ (IsDiscreteAlgebra L)

end SSet
