import Canon.AlgebraicTopology.Quasicategory.TangentCorrespondence
import Canon.AlgebraicTopology.Quasicategory.CotangentComplex.Augmented

/-!
# Derivations and square-zero extensions

Let `G` be a tangent bundle of `C` in the sense of `SSet.IsTangentBundle`.  The file defines
derivations, edges of the tangent correspondence from an object of `C` to an object of the fibre of
the tangent bundle over it; extended derivations, pullback squares that contain a derivation as an
edge and a zero object as a corner; and square-zero extensions, edges of `C` that agree, up to an
invertible edge at the source, with the one that such a square gives.  At the end stand square-zero
extensions of commutative rings.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

noncomputable section

namespace SSet

variable {C T : SSet.{u}} {G : T ⟶ (ihom Δ[1]).obj C}

/-- A *derivation* of `A` into `M`: an edge `f : Δ¹ ⟶ MT(C)` with `π ∘ f` the inclusion
`Δ¹ × {A} ⊆ Δ¹ × C`; its source is `A ∈ C` and its target `M` lies in `T_C ×_C {A}`.
See more: Lurie, Higher Algebra, Definition 7.4.1.1.
See more: Lurie, Higher Algebra, §7.3, unnumbered.
See more: Lurie, Higher Algebra, p. 1279, prose.
Catalogue: ht-def-derivation. -/
def IsDerivation (hG : IsTangentBundle.{w} C G) (f : Δ[1] ⟶ tangentCorrespondence C G hG)
    (A : C _⦋0⦌) : Prop :=
  f ≫ tangentCorrespondence.proj C G hG = lift (𝟙 Δ[1]) (const A)

/-- The ∞-category of derivations `Der(C) = Fun(Δ¹, MT(C)) ×_{Fun(Δ¹, Δ¹ × C)} C`, with
`C ⟶ Fun(Δ¹, Δ¹ × C)` the map `A ↦ (t ↦ (t, A))`.
See more: Lurie, Higher Algebra, Definition 7.4.1.1.
See more: Lurie, Higher Algebra, §7.3, unnumbered.
See more: Lurie, Higher Algebra, p. 1279, prose.
Catalogue: ht-def-derivation. -/
abbrev derivations (hG : IsTangentBundle.{w} C G) : SSet.{u} :=
  pullback ((ihom Δ[1]).map (tangentCorrespondence.proj C G hG)) (curry (𝟙 (Δ[1] ⊗ C)))

/-- A derivation in cotangent form: a map `d : L_A ⟶ M` in the fibre `T_C ×_C {A}`, an edge of
`T_C` from `L_A` to `M` whose image under `p = τ ≫ ev₁` is the degenerate edge at `A`. The
cotangent complex `L` is assumed to be a strict section of `p` (`hL : L ≫ p = 𝟙`), so that `L_A`
lies in the strict fibre over `A`; every `L` is equivalent to such a strict section.
See more: Lurie, Higher Algebra, Remark 7.4.1.2.
Catalogue: ht-not-identifying-a-derivation-with-a-map-out-of-the-cotangent-com. -/
def CotangentDerivation {𝒞 𝒯 : QCat.{u}} {τ : 𝒯.obj ⟶ (ihom Δ[1]).obj 𝒞.obj}
    (R : RelativeCotangentComplex.{w} 𝒞 𝒯 τ)
    (_hL : R.cotangent.hom ≫ τ ≫ evalAt 𝒞.obj (stdSimplex.obj₀Equiv.symm 1) = 𝟙 𝒞.obj)
    (A : 𝒞.obj _⦋0⦌) (M : 𝒯.obj _⦋0⦌) : Type u :=
  {d : Edge (R.cotangent.hom.app _ A) M //
    (τ ≫ evalAt 𝒞.obj (stdSimplex.obj₀Equiv.symm 1)).app _ d.edge = 𝒞.obj.σ 0 A}

/-- A square `s : Δ¹ × Δ¹ ⟶ X` is a *pullback square*: its triangles
`(0,0) ⟶ (0,1) ⟶ (1,1)` and `(0,0) ⟶ (1,0) ⟶ (1,1)` form a `SSet.IsPullbackSquare`, `s(0,0)`
being the limit of the cospan `s(1,0) ⟶ s(1,1) ⟵ s(0,1)`.
See more: Lurie, Higher Algebra, Definition 7.4.1.3.
Catalogue: ht-def-extended-derivation-and-the-category-of-extended-derivations. -/
def IsPullbackSquareMap {X : SSet.{u}} (s : Δ[1] ⊗ Δ[1] ⟶ X) : Prop :=
  ∃ (x'' x y'' y : X _⦋0⦌) (f'' : Edge x'' y'') (g : Edge y'' y) (g'' : Edge x'' x)
    (f : Edge x y) (h : Edge x'' y) (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h),
    τ₁.simplex = squareTriangle s 1 ∧ τ₂.simplex = squareTriangle s 0 ∧ IsPullbackSquare τ₁ τ₂

/-- The map `e : Δ¹ × Δ¹ ⟶ Δ¹` with `e⁻¹{0} = {(0, 0)}`, the larger of the two coordinates.
See more: Lurie, Higher Algebra, Definition 7.4.1.3. -/
def derivationCollapse : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] where
  app _ := ↾fun x => stdSimplex.objMk (stdSimplex.asOrderHom x.1 ⊔ stdSimplex.asOrderHom x.2)
  naturality _ _ _ := rfl

/-- An *extended derivation*: a pullback square `σ` (`Ã ⟶ A` over `0 ⟶ M`) in `MT(C)` lying
over `(pr₂, f ∘ e) : Δ¹ × Δ¹ ⟶ Δ¹ × C`, where `f : Ã ⟶ A` and `e` is `derivationCollapse`: the
corner `(0, 0)` lies over `Ã`, the other three lie over `A`. The corner `0 = σ(0, 1)` is a zero
object of the fibre of `π` over `(1, A)`, i.e. of `T_C ×_C {A}` (a `π`-initial vertex).
See more: Lurie, Higher Algebra, Definition 7.4.1.3.
Catalogue: ht-def-extended-derivation-and-the-category-of-extended-derivations. -/
def IsExtendedDerivation (hG : IsTangentBundle.{w} C G)
    (σ : Δ[1] ⊗ Δ[1] ⟶ tangentCorrespondence C G hG) (f : Δ[1] ⟶ C) : Prop :=
  σ ≫ tangentCorrespondence.proj C G hG = lift (snd Δ[1] Δ[1]) (derivationCollapse ≫ f) ∧
  (∃ z : (fiber (tangentCorrespondence.proj C G hG)
      ((tangentCorrespondence.proj C G hG).app _ (σ.app _ (squareVertex 0 1)))) _⦋0⦌,
    (pullback.fst (tangentCorrespondence.proj C G hG) (const (X := Δ[0])
      ((tangentCorrespondence.proj C G hG).app _ (σ.app _ (squareVertex 0 1))))).app _ z =
        σ.app _ (squareVertex 0 1) ∧ IsZeroVertex _ z) ∧
  IsPullbackSquareMap σ

/-- `Fun(Δ¹, C) ⟶ Fun(Δ¹ × Δ¹, Δ¹ × C)`, `f ↦ (pr₂, f ∘ e)`, with `e` the map
`derivationCollapse`.
See more: Lurie, Higher Algebra, Definition 7.4.1.3.
Catalogue: ht-def-extended-derivation-and-the-category-of-extended-derivations. -/
def extendedDerivationBase (C : SSet.{u}) :
    (ihom Δ[1]).obj C ⟶ (ihom (Δ[1] ⊗ Δ[1])).obj (Δ[1] ⊗ C) :=
  curry (lift (fst _ _ ≫ snd Δ[1] Δ[1]) (derivationCollapse ▷ _ ≫ (ihom.ev Δ[1]).app C))

/-- The ∞-category of extended derivations `Der~(C)`: the extended derivations `(σ, f)`, with all
the simplices between them in the fibre product of `Fun(Δ¹ × Δ¹, MT(C))` and `Fun(Δ¹, C)`.
See more: Lurie, Higher Algebra, Definition 7.4.1.3.
Catalogue: ht-def-extended-derivation-and-the-category-of-extended-derivations. -/
def extendedDerivations (hG : IsTangentBundle.{w} C G) :
    (pullback ((ihom (Δ[1] ⊗ Δ[1])).map (tangentCorrespondence.proj C G hG))
      (extendedDerivationBase C)).Subcomplex :=
  fullSubcomplex _ fun x => IsExtendedDerivation hG
    (homOfVertex ((pullback.fst ((ihom (Δ[1] ⊗ Δ[1])).map (tangentCorrespondence.proj C G hG))
      (extendedDerivationBase C)).app _ x))
    (homOfVertex ((pullback.snd ((ihom (Δ[1] ⊗ Δ[1])).map (tangentCorrespondence.proj C G hG))
      (extendedDerivationBase C)).app _ x))

/-- The restriction `ψ : Der~(C) ⟶ Der(C)`, `σ ↦ (η : A ⟶ M)`: the right edge `t ↦ σ(1, t)`
and the vertex `A = f(1)`.
See more: Lurie, Higher Algebra, Definition 7.4.1.3.
Catalogue: ht-def-extended-derivation-and-the-category-of-extended-derivations. -/
def extendedDerivationRestrict (hG : IsTangentBundle.{w} C G) :
    (extendedDerivations hG : SSet.{u}) ⟶ derivations hG :=
  pullback.lift ((extendedDerivations hG).ι ≫ pullback.fst _ _ ≫
      (pre (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]))).app _)
    ((extendedDerivations hG).ι ≫ pullback.snd _ _ ≫ evalAt C (stdSimplex.obj₀Equiv.symm 1)) (by
      have key : extendedDerivationBase C ≫
          (pre (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]))).app _ =
            evalAt C (stdSimplex.obj₀Equiv.symm 1) ≫ curry (𝟙 _) := by
        have h : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ derivationCollapse.{u} =
            const (stdSimplex.obj₀Equiv.symm 1) :=
          NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x =>
            stdSimplex.ext _ _ fun i => max_eq_left (Fin.le_last (stdSimplex.asOrderHom x i)))
        rw [extendedDerivationBase, curry_pre_app, ← curry_natural_left, Category.comp_id]
        refine congrArg curry (CartesianMonoidalCategory.hom_ext _ _ rfl ?_)
        simp only [Category.assoc, lift_snd, whiskerLeft_snd]
        rw [← comp_whiskerRight_assoc, h]
        rfl
      simp only [Category.assoc]
      rw [← (pre (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]))).naturality,
        pullback.condition_assoc, key])

/-- The extension functor `Φ : Der(C) ⟶ Fun(Δ¹, C)` is built from a section `sec` of the trivial
Kan fibration `ψ : Der~(C) ⟶ Der(C)` (HA 7.4.1.4), carried as data.
See more: Lurie, Higher Algebra, Notation 7.4.1.5.
Catalogue: ht-con-the-functor-der-c-fun-c-associating-to-a-derivation-its-exte. -/
structure DerivationExtension (hG : IsTangentBundle.{w} C G) where
  /-- A section of `ψ`. -/
  sec : derivations hG ⟶ (extendedDerivations hG : SSet.{u})
  sec_comp : sec ≫ extendedDerivationRestrict hG = 𝟙 _

/-- `Φ : Der(C) ⟶ Fun(Δ¹, C)`, `η ↦ (A^η ⟶ A)`: `sec` followed by restriction to the upper edge
`Δ¹ × {0}`, which lies in `C ⊆ MT(C)` and is the `Fun(Δ¹, C)`-component `f`.
See more: Lurie, Higher Algebra, Notation 7.4.1.5.
Catalogue: ht-con-the-functor-der-c-fun-c-associating-to-a-derivation-its-exte. -/
def DerivationExtension.functor {hG : IsTangentBundle.{w} C G} (E : DerivationExtension hG) :
    derivations hG ⟶ (ihom Δ[1]).obj C :=
  E.sec ≫ (extendedDerivations hG).ι ≫ pullback.snd _ _

/-- An edge `f : Ã ⟶ A` of `C` is a *square-zero extension* if for some derivation `η` of `A`
there is an equivalence `u : Ã ≃ A^η` over `A`: a 2-simplex `(u, Φ(η), f)` with `u` invertible.
See more: Lurie, Higher Algebra, Definition 7.4.1.6.
Catalogue: ht-def-square-zero-extension-3. -/
def IsSquareZeroExtension {hG : IsTangentBundle.{w} C G} (E : DerivationExtension hG)
    {A' A : C _⦋0⦌} (f : Edge A' A) : Prop :=
  ∃ (η : (derivations hG) _⦋0⦌) (B : C _⦋0⦌) (u : Edge A' B) (g : Edge B A),
    g.edge = yonedaEquiv (homOfVertex (E.functor.app _ η)) ∧
    IsIso (Truncated.HomotopyCategory.homMk u.toTruncated) ∧ Nonempty (Edge.CompStruct u g f)

end SSet

/-- A *square-zero extension* of a commutative ring `R`: a surjection `φ : R̃ ⟶ R` of commutative
rings such that the product of any two elements of its kernel is zero.
See more: Lurie, Higher Algebra, §7.4.1, unnumbered.
See more: Lurie, Higher Algebra, p. 1335, prose.
Catalogue: ht-def-square-zero-extension-4. -/
def RingHom.IsSquareZeroExtension {S R : Type*} [CommRing S] [CommRing R] (φ : S →+* R) : Prop :=
  Function.Surjective φ ∧ ∀ x y : S, φ x = 0 → φ y = 0 → x * y = 0

/-- A square-zero extension `φ : R̃ ⟶ R` is *trivial* if `φ` has a ring section.
See more: Lurie, Higher Algebra, §7.4.1, unnumbered.
See more: Lurie, Higher Algebra, p. 1335, prose.
Catalogue: ht-def-trivial-square-zero-extension. -/
def RingHom.IsTrivialSquareZeroExtension {S R : Type*} [CommRing S] [CommRing R]
    (φ : S →+* R) : Prop :=
  φ.IsSquareZeroExtension ∧ ∃ s : R →+* S, φ.comp s = RingHom.id R
