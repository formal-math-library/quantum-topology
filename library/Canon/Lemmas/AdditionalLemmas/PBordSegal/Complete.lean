import Canon.HigherCat.InftyCategory
import Canon.Lemmas.AdditionalLemmas.PBordSegal.StrictSegal
import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.Lemmas.HigherCat.OrderedBar

/-!
# Embedded bordisms are complete in every direction

The intervals along a composite of embedded bordisms increase. If the composite is an identity,
then its first and last interval agree, so that both bordisms are identities: an embedded bordism
with an inverse is an identity. Hence the bordisms embedded in `ℝ^r × ℝ^d`, with discrete levels,
satisfy the completeness condition in each of their `d` directions, and with one direction they form
an `(∞, 1)`-category.

## Main results

* `AdditionalLemmas.PBordSegal.exists_σ_eq_of_isInvertible`: invertible embedded bordisms are identities.
* `AdditionalLemmas.PBordSegal.satisfiesCSS_vertices`: completeness in every direction.
* `AdditionalLemmas.PBordSegal.isInftyNCategory_vertices`: with one direction, an `(∞, 1)`-category.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord

namespace AdditionalLemmas.PBordSegal

variable {r n d l : ℕ}

/-- Selecting intervals again that are the given ones changes nothing. -/
theorem reindex_eq_self {k : Fin d → ℕ} (σ : PBordSimplex r n d k l)
    (g : ∀ j, Fin (k j + 1) →o Fin (k j + 1)) (h : ∀ j, (σ.I j).reindex (g j) = σ.I j) :
    σ.reindex g = σ := by
  refine PBordSimplex.ext (funext h) (Set.inter_eq_left.2 fun x hx => ?_)
  change x.2 ∈ boxFamily fun j => (σ.I j).reindex (g j)
  rw [funext h]
  exact σ.subset_box x hx

/-- If the first and the last of three increasing intervals agree, then all three agree. -/
theorem reindex_loop {F : SimplexCategory ⥤ SimplexCategory} (hF : F = 𝟭 _)
    (J : IntSimplex (F.obj ⦋2⦌).len l) (v : IntSimplex (F.obj ⦋0⦌).len l)
    (h : J.reindex (F.map (SimplexCategory.δ 1)).toOrderHom =
      v.reindex (F.map (SimplexCategory.σ 0)).toOrderHom) :
    (J.reindex (F.map (SimplexCategory.δ 2)).toOrderHom).reindex
        ((F.map (SimplexCategory.δ 1)).toOrderHom.comp (F.map (SimplexCategory.σ 0)).toOrderHom) =
      J.reindex (F.map (SimplexCategory.δ 2)).toOrderHom := by
  subst hF
  have ha : ∀ s, J.a 0 s = J.a 2 s := fun s =>
    (congrArg (fun K : IntSimplex 1 l => K.a 0 s) h).trans
      (congrArg (fun K : IntSimplex 1 l => K.a 1 s) h).symm
  have hb : ∀ s, J.b 0 s = J.b 2 s := fun s =>
    (congrArg (fun K : IntSimplex 1 l => K.b 0 s) h).trans
      (congrArg (fun K : IntSimplex 1 l => K.b 1 s) h).symm
  have hx : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  refine IntSimplex.ext (funext₂ fun x s => ?_) (funext₂ fun x s => ?_)
  · obtain rfl | rfl := hx x
    · rfl
    · exact (J.a_mono 0 1 (Fin.zero_le _) s).antisymm
        ((J.a_mono 1 2 (by decide) s).trans (ha s).ge)
  · obtain rfl | rfl := hx x
    · rfl
    · exact (J.b_mono 0 1 (Fin.zero_le _) s).antisymm
        ((J.b_mono 1 2 (by decide) s).trans (hb s).ge)

/-- In a direction that is fixed, selecting intervals changes nothing. -/
theorem reindex_fixed {F : SimplexCategory ⥤ SimplexCategory} {a : SimplexCategory}
    (hF : F = (Functor.const _).obj a) (J : IntSimplex (F.obj ⦋1⦌).len l) :
    J.reindex
        ((F.map (SimplexCategory.δ 1)).toOrderHom.comp (F.map (SimplexCategory.σ 0)).toOrderHom) =
      J := by
  subst hF
  rfl

/-- The embedded bordisms without parameters whose number of intervals varies in the direction `i`
alone, as a simplicial set. -/
abbrev rowVertices (r n : ℕ) (i : Fin d) (k : Fin d → SimplexCategory) : SSet.{0} :=
  row r n i k ⋙ (evaluation _ _).obj (op ⦋0⦌)

/-- An embedded bordism with an inverse is an identity. -/
theorem exists_σ_eq_of_isInvertible (i : Fin d) (k : Fin d → SimplexCategory)
    (e : (rowVertices r n i k) _⦋1⦌) (h : IsInvertible (rowVertices r n i k ⋙ discrete) e) :
    ∃ v, (rowVertices r n i k).σ (0 : Fin 1) v = e := by
  obtain ⟨⟨g, ⟨c⟩⟩, -⟩ := (isInvertible_comp_discrete_iff_exists_compStruct _ e).1 h
  obtain ⟨v, h₁⟩ : ∃ v, (rowVertices r n i k).δ 1 c.simplex =
      (rowVertices r n i k).σ (0 : Fin 1) v := ⟨_, c.d₁⟩
  have h₂ : (rowVertices r n i k).δ 2 c.simplex = e := c.d₂
  refine ⟨(rowVertices r n i k).δ (1 : Fin 2) e, (PBordSimplex.reindex_comp _ _ e).trans
    (reindex_eq_self e _ fun j => ?_)⟩
  by_cases hj : j = i
  · rw [← h₂]
    exact reindex_loop (if_pos hj) (PBordSimplex.I c.simplex j) (PBordSimplex.I v j)
      (congrFun (congrArg PBordSimplex.I h₁) j)
  · exact reindex_fixed (if_neg hj) _

/-- The embedded bordisms without parameters satisfy the completeness condition in every
direction. -/
theorem satisfiesCSS_vertices (r n : ℕ) (i : Fin d) : SatisfiesCSS (vertices r n d) i := fun k => by
  let X : SSet.{0} := rowVertices r n i (zeroAfter i k)
  have : X.IsStrictSegal := isStrictSegal_of_existsUnique_glue fun p y z h =>
    existsUnique_slice i (zeroAfter i k) p 1 (op ⦋0⦌) y z h
  refine (isCompleteSegalSpace_comp_discrete_iff_forall_isInvertible X).2
    ⟨this, fun e => ⟨exists_σ_eq_of_isInvertible i _ e, ?_⟩⟩
  rintro ⟨v, rfl⟩
  exact isInvertible_degenerate (X ⋙ discrete) v

/-- The `n`-dimensional bordisms embedded in `ℝ^r × ℝ`, with the cuts over closed intervals as
objects, form an `(∞, 1)`-category. -/
theorem isInftyNCategory_vertices (r n : ℕ) : IsInftyNCategory (vertices r n 1) :=
  ⟨⟨isNUpleSegal_vertices r n 1, fun i k => by
    obtain rfl : i = Fin.last 0 := Subsingleton.elim _ _
    exact isEssentiallyConstant_freeze_last _ k⟩,
    fun _ => discrete_kanComplex _, satisfiesCSS_vertices r n⟩

end AdditionalLemmas.PBordSegal
