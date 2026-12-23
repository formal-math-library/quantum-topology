/-
The statement of the foamation theorem of Queffelec and Rose.
-/
import Canon.FoamCategories.Foamation

/-!
# The foamation 2-functor

The 2-functor from the categorified quantum group of `gl_m` to `sl_n` foams and the functor of
quantum skew Howe duality that it gives on split Grothendieck groups.
-/

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody FurtherTheory.Foamation
open CategoryTheory.Limits (IsZero)

namespace FoamCat

/-- For `n ≥ 2` and `m ≥ 1` there is a foamation 2-functor `Φ` over `ℚ`: a linear,
degree-preserving 2-functor from the categorified quantum group of `gl_m` to `nFoam` that sends an
`n`-bounded weight to its sequence of labels and every other weight to the zero object, whose
identity 1-morphism is zero, the 1-morphisms `E_i 1_λ`, `F_i 1_λ` to ladders with one rung, empty
sums when one of their two weights is not `n`-bounded, and the generating diagrams to the foams of
Queffelec and Rose. On split Grothendieck groups, with `q` the grading shift and scalars extended
to `ℚ(q)`, it gives `ℚ(q)`-linear maps `γ` on `U̇_q(gl_m)` that take each word in `E_i`, `F_i` to
the class of its image, and these are the functor `S` of quantum skew Howe duality followed by the
passage from `sl_n` webs to classes in `nFoam`, which takes each composite of ladders to the class
of the same web.

Catalogue: qt-thm-w-foamation-2-functor-from-categorified-quantum-gl
Convention: a pseudofunctor between the 2-categories of formal sums of shifted 1-morphisms, no idempotents split, the generators' images pinned by `IsFoamationTwoFunctor`; every weight of `gl_m` lies in one copy of `sl_m`; recovering `S` is `LiftsSkewHowe`.
First proved or stated (we believe): Queffelec, Rose (2014), The sl_n foam 2-category. -/
theorem exists_foamation (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ∃ Φ : Pseudofunctor (CategorifiedGl ℚ m) (NFoam ℚ n), IsFoamationTwoFunctor n Φ ∧
      (∀ lam, ¬ IsBounded n lam → IsZero (𝟙 (Φ.obj (glWeight ℚ lam)))) ∧
      ∃ S : SkewHoweFunctor n m,
      ∃ γ : ∀ lam mu : Fin m → ℤ,
        GlUdotHom lam mu →ₗ[RatFunc ℚ]
          FoamK0Rat ℚ (Φ.obj (glWeight ℚ lam)) (Φ.obj (glWeight ℚ mu)),
        IsDecategorification Φ γ ∧ LiftsSkewHowe Φ γ S :=
  sorry

end FoamCat
