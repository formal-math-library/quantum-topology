import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet

variable {C E E' Ek L P S : SSet.{u}}

section AlgSq

variable (π : P ⟶ E) (IP : P _⦋1⦌ → Prop) (q : C ⟶ E ⊗ S) (pE : E ⟶ finPointedNerve.{u})

/-- The functor of a simplex of `Fun_{E₁^⊗}(P, C^⊗) ×_{Fun(P, S)} S` lands in the fibre over its
point of `S`: its composite with `C^⊗ → S` is the constant functor at that point.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem familyFunctorSpace_fst_snd :
    (pullback.fst _ _ : familyFunctorSpace π q ⟶ (ihom P).obj C) ≫ (ihom P).map (q ≫ snd E S) =
      (pullback.snd _ _ : familyFunctorSpace π q ⟶ S) ≫ curry (snd P S) := by
  rw [Functor.map_comp, ← Category.assoc, pullback.condition, Category.assoc,
    ← curry_natural_right, tensorHom_snd, Category.comp_id]

/-- An edge inert in the fibre `C^⊗_s` lies over the degenerate edge at `s`.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem IsInertInFibre.lies_over {s : S _⦋0⦌} {f : C _⦋1⦌} (hf : IsInertInFibre q pE s f) :
    ∃ y : Δ[0] _⦋1⦌, (q ≫ snd E S).app _ f = (const (X := Δ[0]) s).app _ y := by
  obtain ⟨f', rfl, -⟩ := hf
  exact ⟨(pullback.snd (q ≫ snd E S) (const (X := Δ[0]) s)).app _ f', congrArg (fun φ => φ.app _ f')
    (pullback.condition (f := q ≫ snd E S) (g := const (X := Δ[0]) s))⟩

/-- With no marked edges, every vertex of the ambient lies in `familyAlgebras`: the inertness
condition is imposed on the marked edges only.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem familyAlgebras_eq_top_of_no_marked (hIP : ∀ e, ¬ IP e) : familyAlgebras π IP q pE = ⊤ :=
  top_le_iff.mp (le_sSup fun _ _ e he => (hIP e he).elim)

/-- Over the empty base `S = ∅`, `Alg²(C)` and `RMod²(C)` have no objects.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem familyAlgebras_isEmpty [IsEmpty (S _⦋0⦌)] :
    IsEmpty ((familyAlgebras π IP q pE : SSet.{u}) _⦋0⦌) :=
  ⟨fun v => isEmptyElim ((pullback.snd ((ihom P).map q) (curry (π ⊗ₘ 𝟙 S))).app _ v.1)⟩

end AlgSq

section RModOver

variable (π : P ⟶ E) (πL : L ⟶ E) (IL : L _⦋1⦌ → Prop) (j : P ⟶ L) (q : C ⟶ Ek)
  (pEk : Ek ⟶ finPointedNerve.{u}) (pE : E ⟶ finPointedNerve.{u}) (box : E ⊗ E' ⟶ Ek)
  (A : (edgePreservingFunctors (𝟙 Ek) q (IsInertOver pEk) (IsInertOver (q ≫ pEk)) :
    SSet.{u}) _⦋0⦌)

/-- Composition with `A`: the `C^⊗`-component of the section of `A` at `(p, t)` is
`A(π p ⊠ t)`.
Catalogue: ht-con-rmod-2-a-c-for-an-ek-algebra-a. -/
theorem ekAlgebraSection_fst :
    ekAlgebraSection π q pEk box A ≫ pullback.fst q box =
      (π ⊗ₘ 𝟙 E') ≫ box ≫ relativeFunctorSpace.toHom A.1 :=
  pullback.lift_fst _ _ _

/-- The section of `A` at `(p, t)` lies over `(π p, t) ∈ E₁^⊗ × E_{k-1}^⊗`: it is a section of
`Fun_{E₁^⊗}(P, D^⊗) ×_{Fun(P, E_{k-1}^⊗)} E_{k-1}^⊗ → E_{k-1}^⊗`.
Catalogue: ht-con-rmod-2-a-c-for-an-ek-algebra-a. -/
theorem ekAlgebraSection_snd :
    ekAlgebraSection π q pEk box A ≫ pullback.snd q box = π ⊗ₘ 𝟙 E' :=
  pullback.lift_snd _ _ _

/-- `RMod²_A(C)` is a simplicial subset of `RMod²(D)`: a module over `t` is determined by its
underlying object of `RMod²(D)`, the section of `A` being split by the projection to `E_{k-1}^⊗`.
Catalogue: ht-con-rmod-2-a-c-for-an-ek-algebra-a. -/
theorem rmodSqOver_mono_snd :
    Mono (pullback.snd _ _ : rmodSqOver π πL IL j q pEk pE box A ⟶
      (familyAlgebras πL IL (pullback.snd q box) pE : SSet.{u})) := by
  have : Mono (lift (curry (ekAlgebraSection π q pEk box A)) (𝟙 E')) :=
    mono_of_mono_fac (lift_snd _ _)
  infer_instance

/-- In `RMod²_A(C)` the point `t ∈ E_{k-1}^⊗` is the base point of the right module: the fibre
product is over `E_{k-1}^⊗` as well as over `Fun(Assoc², D^⊗)`.
Catalogue: ht-con-rmod-2-a-c-for-an-ek-algebra-a. -/
theorem rmodSqOver_fst_eq :
    (pullback.fst _ _ : rmodSqOver π πL IL j q pEk pE box A ⟶ E') =
      (pullback.snd _ _ : rmodSqOver π πL IL j q pEk pE box A ⟶
        (familyAlgebras πL IL (pullback.snd q box) pE : SSet.{u})) ≫
        (familyAlgebras πL IL (pullback.snd q box) pE).ι ≫ pullback.snd _ _ := by
  have h := congrArg (· ≫ snd _ _) (pullback.condition
    (f := lift (curry (ekAlgebraSection π q pEk box A)) (𝟙 E'))
    (g := lift ((familyAlgebras πL IL (pullback.snd q box) pE).ι ≫ pullback.fst _ _ ≫
      (pre j).app _) ((familyAlgebras πL IL (pullback.snd q box) pE).ι ≫ pullback.snd _ _)))
  simpa only [Category.assoc, lift_snd, Category.comp_id] using h

/-- The restriction to `Assoc²` of a module in `RMod²_A(C)` over `t` is the algebra `A` along
`Assoc² × {t} → E₁^⊗ × E_{k-1}^⊗ → E_k^⊗`.
Catalogue: ht-con-rmod-2-a-c-for-an-ek-algebra-a. -/
theorem rmodSqOver_restrict_eq :
    (pullback.fst _ _ : rmodSqOver π πL IL j q pEk pE box A ⟶ E') ≫
        curry (ekAlgebraSection π q pEk box A) =
      (pullback.snd _ _ : rmodSqOver π πL IL j q pEk pE box A ⟶
        (familyAlgebras πL IL (pullback.snd q box) pE : SSet.{u})) ≫
        (familyAlgebras πL IL (pullback.snd q box) pE).ι ≫ pullback.fst _ _ ≫ (pre j).app _ := by
  have h := congrArg (· ≫ fst _ _) (pullback.condition
    (f := lift (curry (ekAlgebraSection π q pEk box A)) (𝟙 E'))
    (g := lift ((familyAlgebras πL IL (pullback.snd q box) pE).ι ≫ pullback.fst _ _ ≫
      (pre j).app _) ((familyAlgebras πL IL (pullback.snd q box) pE).ι ≫ pullback.snd _ _)))
  simpa only [Category.assoc, lift_fst] using h

/-- Over the empty `E_{k-1}^⊗`, `RMod²_A(C)` has no objects.
Catalogue: ht-con-rmod-2-a-c-for-an-ek-algebra-a. -/
theorem rmodSqOver_isEmpty [IsEmpty (E' _⦋0⦌)] :
    IsEmpty ((rmodSqOver π πL IL j q pEk pE box A) _⦋0⦌) :=
  ⟨fun v => isEmptyElim ((pullback.fst _ _ : rmodSqOver π πL IL j q pEk pE box A ⟶ E').app _ v)⟩

end RModOver

/-- `γ(l, t)` evaluated at `i ∈ Δ¹` is `h(l, i) ⊠ t`: source `h(l, 0) ⊠ t`, target `h(l, 1) ⊠ t`.
Catalogue: ht-con-the-comparison-functor-mod-ek-a-c-ek-e-k-1-rmod-2-a-c. -/
theorem ekModuleArrow_evalArrow (h : L ⊗ Δ[1] ⟶ E) (box : E ⊗ E' ⟶ Ek) (i : Fin 2) :
    ekModuleArrow h box ≫ evalArrow Ek i =
      (lift (𝟙 L) (const (stdSimplex.obj₀Equiv.symm i)) ▷ E') ≫ (h ▷ E') ≫ box := by
  have key : ∀ {Z : SSet.{u}} (g : Δ[1] ⊗ Z ⟶ Ek),
      curry g ≫ evalArrow Ek i = lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Z) ≫ g := by
    intro Z g
    rw [evalArrow, ← Category.assoc, comp_lift, comp_const, Category.comp_id,
      ← Category.id_comp (curry g), ← lift_whiskerLeft, Category.assoc,
      whiskerLeft_curry_ihom_ev_app]
  rw [ekModuleArrow, key]
  simp only [← Category.assoc]
  congr 2

/-- `γ` of a homotopy `h` constant in `Δ¹` is the degenerate arrow at `g(l) ⊠ t`.
Catalogue: ht-con-the-comparison-functor-mod-ek-a-c-ek-e-k-1-rmod-2-a-c. -/
theorem ekModuleArrow_fst_comp (g : L ⟶ E) (box : E ⊗ E' ⟶ Ek) :
    ekModuleArrow (fst L Δ[1] ≫ g) box = (g ▷ E') ≫ box ≫ curry (snd Δ[1] Ek) := by
  rw [ekModuleArrow, ← curry_natural_left, ← curry_natural_left]
  congr 1

end SSet
