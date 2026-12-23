import Canon.AlgebraicGeometry.Spectral.AbelianVariety.Biextension

universe u w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial SSet
open ComplementaryLemmas.Spectral

noncomputable section

namespace AlgebraicGeometry.Spectral

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞]

/-- The *Fourier–Mukai transform with kernel* `κ : 𝟙 ⟶ A ⊗ B`: the morphism `Aᘁ ⟶ B` that `κ`
corresponds to under the duality of `A` and `Aᘁ`, `Aᘁ ≅ Aᘁ ⊗ 𝟙 → Aᘁ ⊗ (A ⊗ B) → (Aᘁ ⊗ A) ⊗ B → B`.
See more: Lurie, Elliptic Cohomology I, Construction 4.7.3.
Catalogue: ht-con-fourier-mukai-transform. -/
def fourierMukaiOfKernel {A B : 𝒞} [HasRightDual A] (κ : 𝟙_ 𝒞 ⟶ A ⊗ B) : Aᘁ ⟶ B :=
  (ρ_ _).inv ≫ Aᘁ ◁ κ ≫ (α_ _ _ _).inv ≫ ε_ A Aᘁ ▷ B ≫ (λ_ B).hom

/-- The *transposed Fourier–Mukai transform* `Bᘁ ⟶ A` of `κ : 𝟙 ⟶ A ⊗ B`: the transform of
`κ ≫ β_{A,B} : 𝟙 ⟶ B ⊗ A`, the kernel with its factors exchanged.
See more: Lurie, Elliptic Cohomology I, Remark 4.7.4.
Catalogue: ht-con-fourier-mukai-transform-2. -/
def fourierMukaiTransposeOfKernel [BraidedCategory 𝒞] {A B : 𝒞} [HasRightDual B]
    (κ : 𝟙_ 𝒞 ⟶ A ⊗ B) : Bᘁ ⟶ A :=
  fourierMukaiOfKernel (κ ≫ (β_ A B).hom)

/-- `κ : 𝟙 ⟶ A ⊗ B` *exhibits `A` as a dual of `B`*: it is the coevaluation of an exact pairing.
See more: Lurie, Elliptic Cohomology I, Definition 5.1.1.
Catalogue: ht-def-perfect-biextension-of-abelian-varieties-duality-of-abelian. -/
def IsPerfectKernel {A B : 𝒞} (κ : 𝟙_ 𝒞 ⟶ A ⊗ B) : Prop :=
  ∃ P : ExactPairing A B, P.coevaluation' = κ

namespace QCohStacks

variable (Q : QCohStacks.{w})

/-- `F ↦ M ⊗ F` on `QCoh(X)`.
See more: Lurie, Elliptic Cohomology I, Remark 5.2.4.
Catalogue: ht-con-adjoint-fourier-mukai-transform. -/
def tensorWith {X : Q.dmStacks _⦋0⦌} (M : Q.qcoh X _⦋0⦌) : Q.qcoh X ⟶ Q.qcoh X :=
  lift (const M) (𝟙 _) ≫ Q.tensor X

/-- A right adjoint `f^! : QCoh(X) → QCoh(U)` of the pushforward `f_*`, on homotopy categories.
See more: Lurie, Elliptic Cohomology I, Notation 5.2.1.
Catalogue: ht-def-relative-dualizing-sheaf. -/
structure Exceptional {U X : Q.dmStacks _⦋0⦌} {f : Edge U X} (π : Q.Pushforward f) where
  functor : Q.qcoh X ⟶ Q.qcoh U
  adj : (hoFunctor.map π.functor).toFunctor ⊣ (hoFunctor.map functor).toFunctor

/-- The *relative dualizing sheaf* `ω_{U/X} = f^! O_X` of `f : U → X`.
See more: Lurie, Elliptic Cohomology I, Notation 5.2.1.
Catalogue: ht-def-relative-dualizing-sheaf. -/
def relativeDualizingSheaf {U X : Q.dmStacks _⦋0⦌} {f : Edge U X} {π : Q.Pushforward f}
    (E : Q.Exceptional π) : Q.qcoh U _⦋0⦌ :=
  E.functor.app _ (Q.structureSheaf X)

/-- The integral transform `F ↦ π'_*(L ⊗ π^*F)`, `QCoh(X) → QCoh(Y)`, along `π : P → X` and
`π' : P → Y`: `FMuk_μ` for `P = X ×_R Y` and `L = L_μ` (Remark 4.7.6).
See more: Lurie, Elliptic Cohomology I, Remark 5.2.4.
Catalogue: ht-con-adjoint-fourier-mukai-transform. -/
def integralTransform {P X Y : Q.dmStacks _⦋0⦌} (p : Edge P X) {p' : Edge P Y}
    (L : Q.qcoh P _⦋0⦌) (π' : Q.Pushforward p') : Q.qcoh X ⟶ Q.qcoh Y :=
  Q.pullback p ≫ Q.tensorWith L ≫ π'.functor

/-- The *adjoint Fourier–Mukai transform* `F ↦ π_*(L^{-1} ⊗ (π^*ω_X ⊗ π'^*F))`, `QCoh(Y) → QCoh(X)`.
See more: Lurie, Elliptic Cohomology I, Remark 5.2.4.
Catalogue: ht-con-adjoint-fourier-mukai-transform. -/
def adjointFourierMukai {P X Y : Q.dmStacks _⦋0⦌} {p : Edge P X} (p' : Edge P Y)
    (L : Q.qcoh P _⦋0⦌) (ω : Q.qcoh X _⦋0⦌) (π : Q.Pushforward p) : Q.qcoh Y ⟶ Q.qcoh X :=
  Q.pullback p' ≫ Q.tensorWith ((Q.pullback p).app _ ω) ≫ Q.tensorWith (Q.dual P L) ≫ π.functor

/-- The *root* `ρ_μ : e_*(ω_X°)^{-1} → π_*L_μ` (`e : Spét R → X`, `π : X ×_R Y → X`,
`e_Y : Y → X ×_R Y`, `q : Y → Spét R`): the transpose under `e_* ⊣ (ω_X°)^{-1} ⊗ e^*` of
`(ω_X°)^{-1} ⊗ u`, `u : O → q_*q^*O ≃ q_*O_Y ≃ q_*e_Y^*L_μ ≃ e^*π_*L_μ` (`t` trivialises
`e_Y^*L_μ`, `bc` is base change). `ρ'_μ` is the construction with `X` and `Y` exchanged.
See more: Lurie, Elliptic Cohomology I, Construction 5.2.6.
Catalogue: ht-con-roots-of-a-biextension. -/
def root {S X Y P : Q.dmStacks _⦋0⦌} {e : Edge S X} {p : Edge P X} {q : Edge Y S} (eY : Edge Y P)
    (L : Q.qcoh P _⦋0⦌) (ω : Q.qcoh S _⦋0⦌) (πe : Q.Pushforward e) (πp : Q.Pushforward p)
    (πq : Q.Pushforward q) (adj : (hoFunctor.map πe.functor).toFunctor ⊣
      (hoFunctor.map (Q.pullback e ≫ Q.tensorWith (Q.dual S ω))).toFunctor)
    (bc : hoObj ((Q.pullback e).app _ (πp.functor.app _ L)) ≅
      hoObj (πq.functor.app _ ((Q.pullback eY).app _ L)))
    (t : hoObj ((Q.pullback eY).app _ L) ≅ hoObj (Q.structureSheaf Y)) :
    (hoFunctor.map πe.functor).toFunctor.obj (hoObj (Q.dual S ω)) ⟶ hoObj (πp.functor.app _ L) :=
  (adj.homEquiv _ _).symm ((Q.tensor_structureSheaf S (Q.dual S ω)).some.inv ≫
    eqToHom (congrArg (fun m => hoObj ((Q.tensor S).app _ (m, Q.structureSheaf S))) (by
      change _ = (Q.qcoh S).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (Q.dual S ω)
      rw [SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]
      simp only [op_id, CategoryTheory.Functor.map_id, id_apply])) ≫
    (hoFunctor.map (Q.tensorWith (Q.dual S ω))).toFunctor.map
      (πq.adj.unit.app (hoObj (Q.structureSheaf S)) ≫ (hoFunctor.map πq.functor).toFunctor.map
        ((Q.pullback_structureSheaf q).some.hom ≫ t.inv) ≫ bc.inv))

end QCohStacks

end AlgebraicGeometry.Spectral
