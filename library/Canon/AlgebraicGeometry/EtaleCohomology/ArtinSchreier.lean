import Canon.AlgebraicGeometry.Group.FiniteFlat.Order
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Group.AddChar
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.LocallyConstant.Algebra

universe u

open CategoryTheory Limits Polynomial

noncomputable section

namespace ArtinSchreier

variable (p : ℕ) {A : Type u} [CommRing A] (a : A)

/-- The coordinate ring `A[T]/(T^p - T - a)` of the Artin–Schreier cover of `Spec A`, the
`AdjoinRoot` of Canon's `Polynomial.artinSchreier p a`; for `A = k[T]` its `cover` is
`AlgebraicGeometry.artinSchreierCovering` (nt-con-artin-schreier-covering).
See more: Deligne, La conjecture de Weil. I, §8, unnumbered (between (8.4) and (8.5)).
Catalogue: nt-con-artin-schreier-cover. -/
abbrev CoverRing : Type u := AdjoinRoot (artinSchreier p a)

variable [Fact p.Prime] [Algebra (ZMod p) A]

/-- The `A`-algebra map `T ↦ T + i` of `A[T]/(T^p - T - a)`, `i ∈ 𝔽_p` (`(T+i)^p - (T+i) = T^p-T`).
See more: Deligne, La conjecture de Weil. I, §8, unnumbered (between (8.4) and (8.5)).
Catalogue: nt-con-artin-schreier-cover. -/
def translateHom (i : ZMod p) : CoverRing p a →ₐ[A] CoverRing p a :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId A _)
    (AdjoinRoot.root _ + algebraMap (ZMod p) (CoverRing p a) i) <| by
    have h1 (x : CoverRing p a) : x ^ p = FiniteField.frobeniusAlgHom (ZMod p) _ x := by
      rw [FiniteField.coe_frobeniusAlgHom, ZMod.card]
    have hr : eval₂ (AdjoinRoot.of (artinSchreier p a)) (AdjoinRoot.root _) (X ^ p - X - C a) = 0 :=
      AdjoinRoot.eval₂_root _
    show eval₂ _ _ (X ^ p - X - C a) = 0
    simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C, Algebra.toRingHom_ofId,
      AdjoinRoot.algebraMap_eq] at hr ⊢
    rw [h1, map_add, AlgHom.commutes, ← h1]
    linear_combination hr

/-- The Galois action of `ℤ/p = 𝔽_p` on the Artin–Schreier cover: `i` acts by `T ↦ T + i`.
See more: Deligne, La conjecture de Weil. I, §8, unnumbered (between (8.4) and (8.5)).
Catalogue: nt-con-artin-schreier-cover. -/
def translate : Multiplicative (ZMod p) →* (CoverRing p a ≃ₐ[A] CoverRing p a) :=
  have comp (i j : ZMod p) :
      (translateHom p a i).comp (translateHom p a j) = translateHom p a (i + j) :=
    AdjoinRoot.algHom_ext (by
      simp only [translateHom, IsScalarTower.algebraMap_apply (ZMod p) A (CoverRing p a),
        AdjoinRoot.algebraMap_eq, AlgHom.coe_comp, Function.comp_apply,
        AdjoinRoot.liftAlgHom_root, map_add, AdjoinRoot.liftAlgHom_of, AlgHom.map_algebraMap,
        add_assoc])
  have zero : translateHom p a 0 = AlgHom.id A _ := AdjoinRoot.algHom_ext (by
    simp only [translateHom, map_zero, add_zero, AdjoinRoot.liftAlgHom_root, AlgHom.coe_id, id_eq])
  { toFun := fun i => AlgEquiv.ofAlgHom (translateHom p a i.toAdd) (translateHom p a (-i.toAdd))
      (by rw [comp, add_neg_cancel, zero]) (by rw [comp, neg_add_cancel, zero])
    map_one' := AlgEquiv.ext fun x => by
      show translateHom p a (Multiplicative.toAdd 1) x = x
      rw [toAdd_one, zero]; rfl
    map_mul' := fun i j => AlgEquiv.ext fun x => by
      show translateHom p a (Multiplicative.toAdd (i * j)) x =
        translateHom p a i.toAdd (translateHom p a j.toAdd x)
      rw [toAdd_mul, ← comp]; rfl }

end ArtinSchreier

namespace AlgebraicGeometry.ArtinSchreier

variable (p : ℕ) {A : Type u} [CommRing A] (a : A)

/-- The Artin–Schreier cover `π : X = Spec A[T]/(T^p - T - a) ⟶ Spec A`.
See more: Deligne, La conjecture de Weil. I, §8, unnumbered (between (8.4) and (8.5)).
Catalogue: nt-con-artin-schreier-cover. -/
def cover : Spec (.of (ArtinSchreier.CoverRing p a)) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A _))

/-- Deligne's `π : X₀ ⟶ A₀ = 𝔸ⁿ_{𝔽_p}`, `X₀ = Spec 𝔽_p[x₁, …, xₙ, T]/(T^p - T - Q)`.
See more: Deligne, La conjecture de Weil. I, §8, unnumbered (between (8.4) and (8.5)).
Catalogue: nt-con-artin-schreier-cover. -/
def coverAffineSpace (n : ℕ) (Q : MvPolynomial (Fin n) (ZMod p)) :
    Spec (.of (ArtinSchreier.CoverRing p Q)) ⟶ 𝔸(Fin n; Spec (.of (ZMod p))) :=
  cover p Q ≫ (AffineSpace.SpecIso (Fin n) (.of (ZMod p))).inv

/-- For `f : U ⟶ V` étale over `Spec A`, the map `U ×_A X ⟶ V ×_A X`.
See more: Deligne, La conjecture de Weil. I, §8, unnumbered (between (8.4) and (8.5)).
Catalogue: nt-con-artin-schreier-cover. -/
def baseChangeMap {U V : (Spec (.of A)).Etale} (f : U ⟶ V) :
    pullback U.hom (cover p a) ⟶ pullback V.hom (cover p a) :=
  pullback.map _ _ _ _ f.left (𝟙 _) (𝟙 _) (by
    simpa only [Functor.id_obj, Functor.const_obj_obj, Category.comp_id] using
      (MorphismProperty.Over.w f).symm)
    (by simp only [Functor.const_obj_obj, Category.comp_id, Category.id_comp])

variable [Fact p.Prime] [Algebra (ZMod p) A]

/-- The deck transformation `σ_i : (x, T) ↦ (x, T + i)` of `X` over `Spec A`, `i ∈ ℤ/p`.
See more: Deligne, La conjecture de Weil. I, §8, unnumbered (between (8.4) and (8.5)).
Catalogue: nt-con-artin-schreier-cover. -/
def deck (i : ZMod p) :
    Spec (.of (ArtinSchreier.CoverRing p a)) ⟶ Spec (.of (ArtinSchreier.CoverRing p a)) :=
  Spec.map (CommRingCat.ofHom (ArtinSchreier.translate p a (.ofAdd i)).toAlgHom.toRingHom)

/-- The base change `1 × σ_i` of the deck transformation `σ_i` to `U ×_A X`.
See more: Deligne, La conjecture de Weil. I, §8, unnumbered (between (8.4) and (8.5)).
Catalogue: nt-con-artin-schreier-cover. -/
def deckBaseChange (U : (Spec (.of A)).Etale) (i : ZMod p) :
    pullback U.hom (cover p a) ⟶ pullback U.hom (cover p a) :=
  pullback.map _ _ _ _ (𝟙 _) (deck p a i) (𝟙 _)
    (by simp only [Functor.id_obj, Functor.const_obj_obj, Category.comp_id, Category.id_comp]) <| by
    rw [Category.comp_id, deck, cover, ← Spec.map_comp]
    congr 1; ext x; exact ((ArtinSchreier.translate p a _).commutes x).symm

variable {R : Type u} [CommRing R] (ψ : AddChar (ZMod p) R) (M : Type u) [AddCommGroup M]
  [Module R M]

/-- Sections over `U` étale over `Spec A` of `e_{j,ψ}`, the local system attached to `ψ(-j ·)`:
the locally constant `s : U ×_A X → M` with `σ_i^* s = ψ(j i) s` for all `i ∈ ℤ/p`.
See more: Deligne, La conjecture de Weil. I, §8, unnumbered (between (8.4) and (8.5)); (8.4.3).
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, Definition 10.5.1.
See more: Deligne, La conjecture de Weil II, (3.7.2), unnumbered.
See more: Frenkel–Gaitsgory–Kazhdan–Vilonen, Geometric realization of Whittaker functions, §3.4.
See more: Frenkel–Gaitsgory–Kazhdan–Vilonen, Geometric realization of Whittaker functions, §7.1.
See more: Frenkel–Gaitsgory–Vilonen, Whittaker patterns in the geometry of moduli spaces, §3.1.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence, §20.12, unnumbered.
See more: Gaitsgory, On a vanishing conjecture appearing in the geometric Langlands, §4.5.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), §1.1.3 (after (1.1.3.6)).
Catalogue: nt-con-artin-schreier-sheaf. -/
def sections (j : ZMod p) (U : (Spec (.of A)).Etale) :
    Submodule R (LocallyConstant ↥(pullback U.hom (cover p a)) M) :=
  ⨅ i : ZMod p, LinearMap.eqLocus (LocallyConstant.comapₗ R (deckBaseChange p a U i).base.hom)
    (ψ (j * i) • LinearMap.id)

/-- The presheaf `U ↦ sections p a ψ M j U` on `(Spec A)_ét`, restriction by pullback.
See more: Deligne, La conjecture de Weil. I, §8, unnumbered (between (8.4) and (8.5)); (8.4.3).
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, Definition 10.5.1.
See more: Deligne, La conjecture de Weil II, (3.7.2), unnumbered.
See more: Frenkel–Gaitsgory–Kazhdan–Vilonen, Geometric realization of Whittaker functions, §3.4.
See more: Frenkel–Gaitsgory–Kazhdan–Vilonen, Geometric realization of Whittaker functions, §7.1.
See more: Frenkel–Gaitsgory–Vilonen, Whittaker patterns in the geometry of moduli spaces, §3.1.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence, §20.12, unnumbered.
See more: Gaitsgory, On a vanishing conjecture appearing in the geometric Langlands, §4.5.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), §1.1.3 (after (1.1.3.6)).
Catalogue: nt-con-artin-schreier-sheaf. -/
def presheaf (j : ZMod p) : (Spec (.of A)).Etaleᵒᵖ ⥤ ModuleCat.{u} R where
  obj U := ModuleCat.of R (sections p a ψ M j U.unop)
  map {U V} f := ModuleCat.ofHom <|
    (LocallyConstant.comapₗ R (baseChangeMap p a f.unop).base.hom).restrict fun s hs => by
      simp only [sections, Submodule.mem_iInf, LinearMap.mem_eqLocus] at hs ⊢
      intro i
      have key : deckBaseChange p a V.unop i ≫ baseChangeMap p a f.unop =
          baseChangeMap p a f.unop ≫ deckBaseChange p a U.unop i := by
        simp only [deckBaseChange, baseChangeMap]
        rw [pullback.map_comp, pullback.map_comp]
        congr 1
      ext y
      have hk := congrArg (fun g => g.base.hom y) key
      have h := LocallyConstant.congr_fun (hs i) ((baseChangeMap p a f.unop).base.hom y)
      simp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.comp_apply] at hk
      simpa [hk] using h
  map_id U := by
    have h : baseChangeMap p a (𝟙 U.unop) = 𝟙 _ := by
      simp only [baseChangeMap]; exact pullback.map_id
    ext s y
    simp only [Functor.id_obj, Functor.const_obj_obj, unop_id, h, Scheme.Hom.id_base,
      TopCat.hom_id, ConcreteCategory.hom_ofHom, LinearMap.coe_restrict_apply,
      LocallyConstant.comapₗ_apply_apply, ContinuousMap.id_apply, ModuleCat.hom_id,
      LinearMap.id_coe, id_eq]
  map_comp f g := by
    have h : baseChangeMap p a (g.unop ≫ f.unop) =
        baseChangeMap p a g.unop ≫ baseChangeMap p a f.unop := by
      simp only [baseChangeMap]
      rw [pullback.map_comp]
      congr 1
    ext s y
    simp only [Functor.id_obj, Functor.const_obj_obj, unop_comp, h, Scheme.Hom.comp_base,
      TopCat.hom_comp, ConcreteCategory.hom_ofHom, LinearMap.coe_restrict_apply,
      LocallyConstant.comapₗ_apply_apply, ContinuousMap.comp_apply, ModuleCat.hom_comp,
      LinearMap.coe_comp, Function.comp_apply]

/-- The Artin–Schreier sheaf `e_{j,ψ}` on `(Spec A)_ét`, `j ∈ ℤ/p`: the local system with fibre
`M` (of rank one for `M = R`) attached to the composite of the monodromy `π₁ → ℤ/p` of `π` with
`ψ(-j ·)`, the sheafification of `presheaf p a ψ M j`; `e_{0,ψ}` is the constant sheaf `M`.
See more: Deligne, La conjecture de Weil. I, §8, unnumbered (between (8.4) and (8.5)); (8.4.3).
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, Definition 10.5.1.
See more: Deligne, La conjecture de Weil II, (3.7.2), unnumbered.
See more: Frenkel–Gaitsgory–Kazhdan–Vilonen, Geometric realization of Whittaker functions, §3.4.
See more: Frenkel–Gaitsgory–Kazhdan–Vilonen, Geometric realization of Whittaker functions, §7.1.
See more: Frenkel–Gaitsgory–Vilonen, Whittaker patterns in the geometry of moduli spaces, §3.1.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence, §20.12, unnumbered.
See more: Gaitsgory, On a vanishing conjecture appearing in the geometric Langlands, §4.5.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), §1.1.3 (after (1.1.3.6)).
Catalogue: nt-con-artin-schreier-sheaf. -/
def eigensheaf (j : ZMod p) : Sheaf (Spec (.of A)).smallEtaleTopology (ModuleCat.{u} R) :=
  (presheafToSheaf _ _).obj (presheaf p a ψ M j)

variable {M} {M' : Type u} [AddCommGroup M'] [Module R M'] (f : M →ₗ[R] M')

/-- The map `sections p a ψ M j U → sections p a ψ M' j U`, `s ↦ f ∘ s`, of an `R`-linear
`f : M → M'` (`f` commutes with the scalar `ψ(j i)`).
See more: Deligne, La conjecture de Weil. I, §8, unnumbered (between (8.4) and (8.5)); (8.4.3).
Catalogue: nt-con-artin-schreier-sheaf. -/
def sectionsMap (j : ZMod p) (U : (Spec (.of A)).Etale) :
    sections p a ψ M j U →ₗ[R] sections p a ψ M' j U :=
  (LocallyConstant.mapₗ R f).restrict fun s hs => by
    simp only [sections, Submodule.mem_iInf, LinearMap.mem_eqLocus] at hs ⊢
    intro i
    ext y
    have h := LocallyConstant.congr_fun (hs i) y
    simp only [LocallyConstant.comapₗ_apply_apply, LinearMap.smul_apply, LinearMap.id_coe,
      id_eq, LocallyConstant.coe_smul, Pi.smul_apply] at h ⊢
    exact (congrArg f h).trans (map_smul f _ _)

/-- The map of presheaves `presheaf p a ψ M j ⟶ presheaf p a ψ M' j` of an `R`-linear
`f : M → M'`, by `sectionsMap` on each `U`.
See more: Deligne, La conjecture de Weil. I, §8, unnumbered (between (8.4) and (8.5)); (8.4.3).
Catalogue: nt-con-artin-schreier-sheaf. -/
def presheafMap (j : ZMod p) : presheaf p a ψ M j ⟶ presheaf p a ψ M' j where
  app U := ModuleCat.ofHom (sectionsMap p a ψ f j U.unop)
  naturality U V g := by
    ext s
    rfl

/-- The map of Artin–Schreier sheaves `e_{j,ψ}(M) ⟶ e_{j,ψ}(M')` of an `R`-linear
`f : M → M'`; the transition maps of the `λ`-adic system of levels `M = 𝒪_λ/λ^{n+1}`.
See more: Deligne, La conjecture de Weil. I, §8, unnumbered (between (8.4) and (8.5)); (8.4.3).
Catalogue: nt-con-artin-schreier-sheaf. -/
def eigensheafMap (j : ZMod p) : eigensheaf p a ψ M j ⟶ eigensheaf p a ψ M' j :=
  (presheafToSheaf _ _).map (presheafMap p a ψ f _)

end AlgebraicGeometry.ArtinSchreier
