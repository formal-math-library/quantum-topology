import Canon.Lemmas.ComplementaryLemmas.PairDiagrams.Ingressive
import Canon.Lemmas.InfinityCat.CatElements.FibreEquivalence
import Canon.Lemmas.InfinityCat.CatElements.TransportEdges
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.EquivalenceOverFibration

/-!
# Fibrations of pairs with the same diagram are equivalent

An edge of the elements of a diagram that lies over an equivalence is, up to equivalences at its
ends, an edge of a value.  So the ingressive edges of a fibration of pairs over a minimal pair are
determined by those of the values of the diagram that classifies it.

## Main results

* `ComplementaryLemmas.exists_valueEdge`: edges over equivalences come from values.
* `ComplementaryLemmas.exists_isEquivalenceOver_of_diagram`: fibrations with the same diagram and the same
  ingressive edges of values.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat

namespace ComplementaryLemmas

variable {K : SSet.{u}} [Quasicategory K] {p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}}

/-- An edge of the elements of a diagram over an equivalence of the base is, up to equivalences,
an edge of the value at its end. -/
theorem exists_valueEdge (a : (catElements p) _⦋1⦌)
    (ha : K.IsInvertibleEdge ((catElements.proj p).app _ a)) :
    ∃ (s : K _⦋0⦌) (b : (CatInfty.obj (p.app _ ⟨s⟩)).obj _⦋1⦌),
      ∀ {C : SSet.{u}} [Quasicategory C] (P : PairStructure C) (e : catElements p ⟶ C),
        P.mem (e.app _ a) ↔ P.mem (e.app _ ((catElements.inclusion p s).app _ b)) := by
  have hq := isCoCartesianFibration_catElementsProj p
  let η := (catElements.proj p).app _ a
  obtain ⟨c, hc, hcη, hcc⟩ := hq.2 ((catElements p).δ 1 a) η (δ_naturality_apply _ 1 a).symm
  have hci := hcc.isInvertibleEdge_of_base hq.1 (Edge.mk' c) (hcη ▸ ha)
  obtain ⟨w, hw₂, hw₁, hw⟩ := hcc.exists_two_simplex a hc.symm (K.σ 1 η)
    ((δ_comp_σ_succ_apply (i := (1 : Fin 2)) η).trans hcη.symm)
    (δ_comp_σ_self_apply (i := (1 : Fin 2)) η)
  let s := K.δ 0 η
  have hb : (catElements.proj p).app _ ((catElements p).δ 0 w) = K.σ 0 s := by
    rw [δ_naturality_apply, hw]
    exact δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl η
  let b : (fibre (catElements.proj p) s : SSet.{u}) _⦋1⦌ :=
    ⟨(catElements p).δ 0 w, mem_fibre_of_app_eq (SimplexCategory.σ 0) hb⟩
  obtain ⟨-, -, G, -, hG⟩ := isEquivalence_fibreInclusion p s
  have := hq.1
  have : Quasicategory (catElements p) := quasicategory_of_innerFibration (catElements.proj p)
  refine ⟨s, G.app _ b, fun {C} _ P e => ?_⟩
  have h₂ := (ingressive_app_iff P (hG.comp_right ((fibre (catElements.proj p) s).ι ≫ e)) b).symm
  refine Iff.trans ?_ h₂
  change P.mem (e.app _ a) ↔ P.mem (e.app _ ((catElements p).δ 0 w))
  clear h₂ b hb hw
  obtain ⟨_, _, _, e₀₁, e₁₂, e₀₂, t, rfl⟩ := Edge.CompStruct.exists_of_simplex w
  rw [t.d₂] at hw₂
  rw [t.d₁] at hw₁
  subst hw₁ hw₂
  rw [t.d₀]
  exact (ingressive_right_iff P ⟨t.map e⟩ (((isInvertibleEdge_iff_edge e₀₁).2 hci).map e)).symm

/-- **Fibrations of pairs with the same diagram are equivalent** over the base, by an equivalence
that matches the ingressive edges, if their ingressive edges lie over equivalences and are the same
on values. -/
theorem exists_isEquivalenceOver_of_diagram {X X' : SSet.{u}} {q : X ⟶ K} {q' : X' ⟶ K}
    {f : catElements p ⟶ X} {f' : catElements p ⟶ X'} (hf : IsClassifyingEquivalence p q f)
    (hf' : IsClassifyingEquivalence p q' f') (P : PairStructure X) (P' : PairStructure X')
    (hP : ∀ a, P.mem a → K.IsInvertibleEdge (q.app _ a))
    (hP' : ∀ a, P'.mem a → K.IsInvertibleEdge (q'.app _ a))
    (h : ∀ s b, P.mem (f.app _ ((catElements.inclusion p s).app _ b)) ↔
      P'.mem (f'.app _ ((catElements.inclusion p s).app _ b))) :
    ∃ g : X ⟶ X', IsEquivalenceOver q q' g ∧ ∀ a, P.mem a ↔ P'.mem (g.app _ a) := by
  have := hf.1.1
  have := hf'.1.1
  have : Quasicategory X := quasicategory_of_innerFibration q
  have : Quasicategory X' := quasicategory_of_innerFibration q'
  obtain ⟨g, hg, -, h₂⟩ := hf.2.exists_inverse (isCoCartesianFibration_catElementsProj p)
  have hgf := hg.comp hf'.2 hf.1
  refine ⟨g ≫ f', hgf, fun a => ?_⟩
  have hq : q'.app _ (f'.app _ (g.app _ a)) = q.app _ a :=
    congrArg (fun φ : X ⟶ K => φ.app _ a) ((Category.assoc _ _ _).symm.trans hgf.1)
  have hq₀ : (catElements.proj p).app _ (g.app _ a) = q.app _ a :=
    congrArg (fun φ : X ⟶ K => φ.app _ a) hg.1
  by_cases ha : K.IsInvertibleEdge (q.app _ a)
  · obtain ⟨s, b, hb⟩ := exists_valueEdge (g.app _ a) (hq₀ ▸ ha)
    exact (ingressive_app_iff P h₂.areNaturallyEquivalent a).trans
      ((hb P f).trans ((h s b).trans (hb P' f').symm))
  · exact ⟨fun h => absurd (hP a h) ha, fun h => absurd (hq ▸ hP' _ h) ha⟩

end ComplementaryLemmas
