/-
Actions on the standard small families.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SmallSkeleton
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Transport
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SplitCoCartesian

/-!
# Actions on the standard small families

An inert morphism of standard small families goes to the empty family, is an identity, or is one
of the two projections of the pair.  So a map on standard families is an action on `b` when the
two projections are coCartesian, its values at the algebra colour and the empty family are
algebra vertices and it is `b` at the module colour.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.standardActions`: the actions on standard families.
* `FieldTheoryResults.DefectTriple.StandardFamily.inert_induction`: the inert morphisms.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- The members of standard families, as pointed sets. -/
abbrev standardEnvelope : nerve StandardFamily.{u} ⟶ NFin.{u} :=
  nerveMap standardInclusion ≫ smallEnvelope

variable {V : SSet.{u}} (q : V ⟶ NFin.{u}) (Alg : Set (V _⦋0⦌)) (b : V _⦋0⦌)

/-- A map on standard families is an action when it keeps inert edges and takes families of
algebra colours to algebra vertices. -/
def IsStandardAction (g : nerve StandardFamily.{u} ⟶ V) : Prop :=
  (∀ e, IsCoCartesianEdge moduleEnvelope
      ((nerveMap (standardInclusion ⋙ isSmall.ι ⋙ splitInclusion)).app _ e) →
    IsCoCartesianEdge q (g.app _ e)) ∧
  ∀ X : StandardFamily.{u}, IsAlgebraFamily X.obj.obj → g.app (op ⦋0⦌) (nerveEquiv.symm X) ∈ Alg

/-- The actions on `b` on standard families. -/
abbrev standardActions : ((ihom (nerve StandardFamily.{u})).obj V).Subcomplex :=
  relativeSections q standardEnvelope (IsStandardAction q Alg)
    (SSet.const (nerveEquiv.symm StandardFamily.module) : Δ[0] ⟶ nerve StandardFamily.{u})
    (SSet.const b)

namespace StandardFamily

/-- The projection of the pair to the module colour. -/
abbrev projection : pair.{u} ⟶ module :=
  ObjectProperty.homMk SmallFamily.projection

/-- The projection of the pair to the algebra colour. -/
abbrev toAlgebra : pair.{u} ⟶ algebra :=
  ObjectProperty.homMk SmallFamily.toAlgebra

/-- Morphisms of standard families agree when they agree at algebra points. -/
theorem hom_ext_of_algebra {X Y : StandardFamily.{u}} {f g : X ⟶ Y}
    (h : ∀ i, i ∉ (SmallFamily.points X.obj).2 →
      (SmallFamily.onPoints f.hom).map i = (SmallFamily.onPoints g.hom).map i) : f = g :=
  ObjectProperty.hom_ext _ (SmallFamily.hom_ext_of_algebra h)

/-- **The inert morphisms of standard families**: those to the empty family, the identities and
the two projections of the pair. -/
theorem inert_induction {P : ∀ {X Y : StandardFamily.{u}}, (X ⟶ Y) → Prop}
    (hempty : ∀ {X : StandardFamily.{u}} (f : X ⟶ empty), P f) (hid : ∀ X, P (𝟙 X))
    (hproj : P projection.{u}) (halg : P toAlgebra.{u}) {X Y : StandardFamily.{u}} (f : X ⟶ Y)
    (hf : IsCoCartesianEdge moduleEnvelope
      (ComposableArrows.mk₁ ((standardInclusion ⋙ isSmall.ι ⋙ splitInclusion).map f))) : P f := by
  obtain ⟨ι, hι⟩ := exists_fibre_singleton _ hf
  let φ := SmallFamily.onPoints f.hom
  have hfib : ∀ j, φ.fibre j = [ι j] := hι
  have hmap : ∀ j, φ.map (ι j) = some j := fun j =>
    (φ.mem_fibre _ j).1 (hfib j ▸ List.mem_singleton_self _)
  have hsing : ∀ i j, φ.map i = some j → i = ι j := fun i j h =>
    List.mem_singleton.1 (hfib j ▸ (φ.mem_fibre i j).2 h)
  have hmod : ∀ j, j ∈ (SmallFamily.points Y.obj).2 → ι j ∈ (SmallFamily.points X.obj).2 :=
    fun j hj => by
      obtain ⟨l, s, hl, hs, -⟩ := φ.exists_fibre_eq hj
      have : s ∈ φ.fibre j := hl ▸ List.mem_append_right l List.mem_cons_self
      rw [hfib j] at this
      exact List.mem_singleton.1 this ▸ hs
  have halg' : ∀ j, j ∉ (SmallFamily.points Y.obj).2 → ι j ∉ (SmallFamily.points X.obj).2 :=
    fun j hj h => hj (φ.mem_of_map_eq h (hmap j))
  rcases eq_cases Y with rfl | rfl | rfl | rfl
  · exact hempty f
  · rcases eq_cases X with rfl | rfl | rfl | rfl
    · exact Fin.elim0 (ι (0 : Fin 1))
    · refine (hom_ext_of_algebra (f := f) (g := 𝟙 _) fun i _ => ?_).symm ▸ hid _
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact (congrArg φ.map (Subsingleton.elim (α := Fin 1) _ _)).trans (hmap (0 : Fin 1))
    · exact absurd (Set.mem_univ _) (halg' (0 : Fin 1) (Set.notMem_empty _))
    · refine (hom_ext_of_algebra (f := f) (g := toAlgebra) fun i hi => ?_).symm ▸ halg
      change Fin 2 at i
      obtain rfl : i = ι (0 : Fin 1) :=
        SmallFamily.pair.{u}.property i _ (iff_of_false hi (halg' _ (Set.notMem_empty _)))
      refine (hmap (0 : Fin 1)).trans ?_
      rcases Fin.exists_fin_two.1 ⟨(ι (0 : Fin 1) : Fin 2), rfl⟩ with h | h
      · rw [h]; rfl
      · exact absurd (h ▸ Set.mem_singleton _) hi
  · rcases eq_cases X with rfl | rfl | rfl | rfl
    · exact Fin.elim0 (ι (0 : Fin 1))
    · exact absurd (hmod (0 : Fin 1) (Set.mem_univ _)) (Set.notMem_empty _)
    · exact (hom_ext_of_isWithoutAlgebra isWithoutAlgebra_module f (𝟙 _)).symm ▸ hid _
    · refine (hom_ext_of_algebra (f := f) (g := projection) fun i hi => ?_).symm ▸ hproj
      change Fin 2 at i
      obtain rfl : i = 0 := by
        rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
        · rfl
        · exact absurd (Set.mem_singleton _) hi
      refine Eq.trans ?_ (rfl : (none : Option (Fin 1)) = _)
      rcases hm : φ.map (0 : Fin 2) with _ | (j : Fin 1)
      · rfl
      · exact absurd (hsing _ j hm ▸ hmod j (Set.mem_univ _)) hi
  · rcases eq_cases X with rfl | rfl | rfl | rfl
    · exact Fin.elim0 (ι (0 : Fin 2))
    · exact absurd (hmod (1 : Fin 2) (Set.mem_singleton _)) (Set.notMem_empty _)
    · exact absurd (Set.mem_univ _) (halg' (0 : Fin 2)
        fun h => absurd (Set.mem_singleton_iff.1 h) (zero_ne_one (α := Fin 2)))
    · refine (hom_ext_of_algebra (f := f) (g := 𝟙 _) fun i hi => ?_).symm ▸ hid _
      change Fin 2 at i
      have h₀ : (0 : Fin 2) ∉ ({1} : Set (Fin 2)) := fun h =>
        absurd (Set.mem_singleton_iff.1 h) (zero_ne_one (α := Fin 2))
      obtain rfl : i = ι (0 : Fin 2) :=
        SmallFamily.pair.{u}.property i _ (iff_of_false hi (halg' _ h₀))
      have hi' : (ι (0 : Fin 2) : Fin 2) = (0 : Fin 2) := by
        rcases Fin.exists_fin_two.1 ⟨(ι (0 : Fin 2) : Fin 2), rfl⟩ with h | h
        · exact h
        · exact absurd (h ▸ Set.mem_singleton _) hi
      exact (hmap (0 : Fin 2)).trans (congrArg some hi'.symm)

end StandardFamily

/-- A map on standard families is an action when the projections of the pair are coCartesian and
the algebra colour and the empty family go to algebra vertices. -/
theorem isStandardAction_of_projections {q : V ⟶ NFin.{u}} {Alg : Set (V _⦋0⦌)}
    (g : nerve StandardFamily.{u} ⟶ V)
    (hid : ∀ X : StandardFamily.{u},
      IsCoCartesianEdge q (g.app _ (ComposableArrows.mk₁ (𝟙 X))))
    (hproj : IsCoCartesianEdge q (g.app _ (ComposableArrows.mk₁ StandardFamily.projection)))
    (halg : IsCoCartesianEdge q (g.app _ (ComposableArrows.mk₁ StandardFamily.toAlgebra)))
    (hempty : ∀ {X : StandardFamily.{u}} (f : X ⟶ StandardFamily.empty),
      IsCoCartesianEdge q (g.app _ (ComposableArrows.mk₁ f)))
    (hA : g.app (op ⦋0⦌) (nerveEquiv.symm StandardFamily.algebra) ∈ Alg)
    (hO : g.app (op ⦋0⦌) (nerveEquiv.symm StandardFamily.empty) ∈ Alg) :
    IsStandardAction q Alg g := by
  refine ⟨fun e he => ?_, fun X hX => ?_⟩
  · obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    rw [nerveMap_app_mk₁] at he
    exact StandardFamily.inert_induction (P := fun f => IsCoCartesianEdge q
      (g.app _ (ComposableArrows.mk₁ f))) hempty hid hproj halg f he
  · rcases StandardFamily.eq_cases X with rfl | rfl | rfl | rfl
    · exact hO
    · exact hA
    · exact absurd (Set.mem_univ _) (hX (0 : Fin 1))
    · exact absurd (Set.mem_singleton _) (hX (1 : Fin 2))

end FieldTheoryResults.DefectTriple

end
