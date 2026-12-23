import Canon.Lemmas.Checks.PointedMorita.CellFaces
import Canon.Lemmas.Checks.PointedMorita.FlagConstructible
import Canon.Lemmas.Checks.PointedMorita.Morphisms

/-!
# The chains of 1-morphisms of a Morita category are chains of bimodules

Let `B` be a Morita `Γ`-object of the rows `π`, with `n ≥ 1` multiplications.  Every composite algebra
of shape `([N], [0], …, [0])` in the row at `(0, …, 0)`, that is a chain of `N` bimodules with their
relative tensor products, gives a chain of `N` composable 1-morphisms of `B⟨1⟩`.  For this shape globular
morphisms are morphisms.

## Main definitions and results

* `FactorizationHomology.ofGlobular`: the morphism of a globular morphism.
* `Checks.PointedMorita.edgeIndex`: the edge of a chain along a monotone map from `[1]` to `[N]`.
* `Checks.PointedMorita.exists_isCellOf_chain`: every composite algebra gives a chain of 1-morphisms.
* `Checks.PointedMorita.IsCellOf.edge`: the 1-morphisms of a chain that is given by an algebra.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat HigherCat ComparisonTheorems.TCPresentation
open FactorizationHomology

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {K : Fin n → SimplexCategory}

/-- Over a shape that has sides only in the first direction globular morphisms are morphisms. -/
def globularHom (hK : ∀ d : Fin n, 0 < (d : ℕ) → K d = ⦋0⦌) {J : (DeltaN.{u} n)ᵒᵖ} :
    (globularMaps.{u} K).obj J → (J.unop ⟶ DeltaN.of.{u} K) :=
  Quotient.lift id fun f g h => h.elim id fun ⟨d, h, _⟩ => funext fun i => by
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
    · exact h i (Fin.le_def.2 (hi.trans_le (Nat.zero_le _)))
    · have : Subsingleton (J.unop.shape i ⟶ K i) := by
        rw [hK i hi]
        infer_instance
      exact this.elim _ _

theorem comp_globularHom (hK : ∀ d : Fin n, 0 < (d : ℕ) → K d = ⦋0⦌) {J J' : (DeltaN.{u} n)ᵒᵖ}
    (f : J ⟶ J') (x : (globularMaps.{u} K).obj J) :
    f.unop ≫ globularHom hK x = globularHom hK ((globularMaps K).map f x) := by
  induction x using Quotient.ind with | _ g =>
  rfl

/-- The functor that sends a globular morphism to the morphism. -/
def ofGlobular (hK : ∀ d : Fin n, 0 < (d : ℕ) → K d = ⦋0⦌) :
    Globular.{u} K ⥤ (Over (DeltaN.of.{u} K))ᵒᵖ where
  obj X := op (Over.mk (globularHom hK X.2))
  map f := (Over.homMk f.1.unop
    ((comp_globularHom hK _ _).trans (congrArg (globularHom hK) f.2))).op

end FactorizationHomology

namespace Checks.PointedMorita

variable {N : ℕ}

/-- The edge of a chain of `N` composable 1-morphisms along a monotone map from `[1]` to `[N]`, as a map
of multi-indices of length `a`. -/
def edgeIndex (φ : ⦋1⦌ ⟶ ⦋N⦌) (a : ℕ) : flagIndex a 1 ⟶ chainIndex N a := fun i =>
  if h : (i : ℕ) = 0 then eqToHom (if_pos (Nat.lt_one_iff.2 h)) ≫ φ ≫ eqToHom (if_pos h).symm
  else eqToHom ((if_neg (mt Nat.lt_one_iff.1 h)).trans (if_neg h).symm)

variable {m n : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {Y B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}
  {ι : Y ⟶ rowsAmbient 𝒱 n} {i : Y ⋙ underlyingSegal (n + 1 + m) ⟶ B}

/-- Every composite algebra of shape `([N], [0], …, [0])` in the row at `(0, …, 0)` gives a chain of
`N` composable 1-morphisms of the Morita category. -/
theorem exists_isCellOf_chain (hι : IsAlgRowsEmbedding π ι)
    (i : Y ⋙ underlyingSegal (n + 1 + m) ⟶ B) (hn : 0 < n) {K : Fin n → SimplexCategory}
    (hK : chainIndex N n = K)
    {X : NDelta.over.{u} K ⟶ (deltaPower (π.app (op (zeroIndex m))) n (1 : ℕ) : SSet.{u})}
    (hX : DeltaAlg.IsComposite (deltaPower.proj (π.app (op (zeroIndex m))) n (1 : ℕ)) _ X) :
    ∃ f : ((B.obj (1 : ℕ)).obj (op (chainIndex N (n + 1 + m)))) _⦋0⦌,
      IsCellOf (K := chainIndex N (n + 1 + m)) ι i ((NDelta.overFunctor.{u} n).map (eqToHom hK) ≫
        X ≫ evalOne (π.app (op (zeroIndex m))) n) f := by
  subst hK
  obtain ⟨f, hf⟩ := exists_isCellOf (K := chainIndex N (n + 1 + m)) hι i
    (fun _ hi => if_neg (hn.trans_le hi).ne')
    (X := nerveMap (ofGlobular fun _ h => if_neg h.ne') ≫ X) hX
  exact ⟨f, (congrArg (fun M => IsCellOf (K := chainIndex N (n + 1 + m)) ι i M f)
    ((congrArg (· ≫ _) ((NDelta.overFunctor.{u} n).map_id _)).trans (Category.id_comp _))).mpr hf⟩

/-- The 1-morphisms of a chain that is given by an algebra are given by the restrictions of this
algebra. -/
theorem IsCellOf.edge {M : NDelta.over.{u} (chainIndex N n) ⟶ 𝒱.obj (op (zeroIndex m))}
    {f : ((B.obj (1 : ℕ)).obj (op (chainIndex N (n + 1 + m)))) _⦋0⦌}
    (h : IsCellOf (K := chainIndex N (n + 1 + m)) ι i M f) (hn : 0 < n) (φ : ⦋1⦌ ⟶ ⦋N⦌) :
    IsCellOf (K := flagIndex (n + 1 + m) 1) ι i
      ((NDelta.overFunctor.{u} n).map (edgeIndex φ n) ≫ M)
      (((B.obj (1 : ℕ)).map (edgeIndex φ _).op).app (op ⦋0⦌) f) :=
  h.map (edgeIndex φ _) <| by
    have e : (takeFunctor (n + 1) m).obj (chainIndex N (n + 1 + m)) (Fin.last n) = ⦋0⦌ :=
      if_neg hn.ne'
    exact Fin.ext (Nat.lt_one_iff.1 ((Fin.is_lt _).trans_eq
      (congrArg (fun k => SimplexCategory.len k + 1) e)))

end Checks.PointedMorita
