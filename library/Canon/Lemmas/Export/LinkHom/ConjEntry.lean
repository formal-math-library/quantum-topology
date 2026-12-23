/-
Formal entries carried through two comparisons.
-/
import Canon.Lemmas.Export.LinkHom.FormalComparison
import Canon.Lemmas.Export.LinkHom.LiftDegree

/-!
# Conjugate entries

A morphism between formal smoothings, oriented alternately and carried through comparisons of the
two diagrams, is a morphism between their states.  Entries that commute with the edges of the
formal cubes and keep the degree are carried to the entries of a chain map.

## Main definition

* `Export.conjEntry`.

## Main result

* `Export.exists_hom_conj`: the chain map with conjugate entries.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory BarNatan ClarkMorrisonWalker

namespace Export

variable {R : Type} [CommRing R] {ω : Rˣ} {X Y Z : OrientedTangleDiagram []}

/-- The seamless reading of formal cobordisms over `R` is additive. -/
instance toDotted_alternatingFunctor_additive :
    (Cob3l.toDotted R 0 ⋙ alternatingFunctor R ω).Additive :=
  LinkHom.seamlessCob_additive R ω

/-- A morphism of formal smoothings carried through two comparisons. -/
def conjEntry (κ : FormalComparison R ω X) (κ' : FormalComparison R ω Y) (a : X.State)
    (b : Y.State) :
    (Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing b)) →+
      (stateObject R ω X a ⟶ stateObject R ω Y b) where
  toFun f := (κ.iso a).inv ≫ (Cob3l.toDotted R 0 ⋙ alternatingFunctor R ω).map f ≫ (κ'.iso b).hom
  map_zero' := by
    rw [Functor.map_zero, Limits.zero_comp, Limits.comp_zero]
  map_add' f g := by
    rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

/-- Conjugates compose. -/
theorem conjEntry_comp (κ : FormalComparison R ω X) (κ' : FormalComparison R ω Y)
    (κ'' : FormalComparison R ω Z) {a : X.State} {b : Y.State} {c : Z.State}
    (f : Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing b))
    (g : Cob3l.of (Y.smoothing b) ⟶ Cob3l.of (Z.smoothing c)) :
    conjEntry κ κ'' a c (f ≫ g) = conjEntry κ κ' a b f ≫ conjEntry κ' κ'' b c g := by
  simp [conjEntry]

/-- A comparison carries the edges of the formal cube to those of the disoriented one. -/
theorem conjEntry_cubeEdge (κ : FormalComparison R ω X) (s t : X.State) :
    conjEntry κ κ s t (cubeEdge X.cubeEdgeMap inferInstance s t) =
      X.toCode.1.edgeMap X.toCode.2 R ω s t := by
  have h : cubeEdge X.cubeEdgeMap Fin.instLinearOrder s t =
      (Cob3l.quotient 0).map (cubeEdge X.cubeFreeMap Fin.instLinearOrder s t) :=
    (map_cubeEdge X.cubeFreeMap (Cob3l.quotient 0) Fin.instLinearOrder s t).symm
  refine (congrArg (conjEntry κ κ s t) h).trans ?_
  refine Eq.trans (congrArg ((κ.iso s).inv ≫ ·) (κ.comm_all s t)) ?_
  exact (κ.iso s).inv_hom_id_assoc _

/-- A comparison carries identities to identities. -/
theorem conjEntry_cubeDelta (κ : FormalComparison R ω X) (s t : X.State) :
    conjEntry κ κ s t (cubeDelta (fun v => Cob3l.of (X.smoothing v)) s t) =
      chainEntry (𝟙 (recordComplex R ω X)) s t := by
  by_cases h : s = t
  · subst h
    rw [cubeDelta_self, chainEntry_id_self]
    exact ((congrArg (fun z => (κ.iso s).inv ≫ z ≫ (κ.iso s).hom)
      ((Cob3l.toDotted R 0 ⋙ alternatingFunctor R ω).map_id _)).trans
        ((congrArg ((κ.iso s).inv ≫ ·) (Category.id_comp _)).trans (κ.iso s).inv_hom_id))
  · rw [cubeDelta_of_ne _ h, map_zero, chainEntry_id_of_ne h]

/-- Formal entries that commute with the edges and keep the degree are, conjugated and multiplied
by a scalar, the entries of a chain map. -/
theorem exists_hom_conj (κ : FormalComparison R ω X) (κ' : FormalComparison R ω Y) (u : R)
    (g : ∀ (a : X.State) (b : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing b))
    (hg : IsChainMap X Y g)
    (hsupp : ∀ a b, (cubeHeight a : ℤ) - X.numNegative ≠ cubeHeight b - Y.numNegative →
      g a b = 0) :
    ∃ φ : recordComplex R ω X ⟶ recordComplex R ω Y,
      ∀ a b, chainEntry φ a b = u • conjEntry κ κ' a b (g a b) := by
  have hedge : ∀ {Z : OrientedTangleDiagram []} (p q : Z.State),
      Z.toCode.1.stateHeight Z.toCode.2 q ≠ Z.toCode.1.stateHeight Z.toCode.2 p + 1 →
        Z.toCode.1.edgeMap Z.toCode.2 R ω p q = 0 :=
    fun {Z} p q h => edgeMap_eq_zero fun ⟨c, hc, e⟩ =>
      h (e ▸ Z.toCode.1.stateHeight_update Z.toCode.2 p c hc)
  let F : ∀ a b, stateObject R ω X a ⟶ stateObject R ω Y b :=
    fun a b => u • conjEntry κ κ' a b (g a b)
  have hF : ∀ a b, Y.toCode.1.stateHeight Y.toCode.2 b ≠ X.toCode.1.stateHeight X.toCode.2 a →
      F a b = 0 := fun a b h => by
    show u • conjEntry κ κ' a b (g a b) = 0
    rw [hsupp a b fun e => h (by rw [stateHeight_toCode, stateHeight_toCode, e]), map_zero,
      smul_zero]
  have hsq : ∀ r (s : X.toCode.1.StateLayer X.toCode.2 r)
      (t : Y.toCode.1.StateLayer Y.toCode.2 (r + 1)),
      ∑ b : Y.toCode.1.StateLayer Y.toCode.2 r,
          F s.1 b.1 ≫ Y.toCode.1.edgeMap Y.toCode.2 R ω b.1 t.1 =
        ∑ a : X.toCode.1.StateLayer X.toCode.2 (r + 1),
          X.toCode.1.edgeMap X.toCode.2 R ω s.1 a.1 ≫ F a.1 t.1 := by
    rintro r ⟨s, hs⟩ ⟨t, ht⟩
    refine (sum_layer (fun b => F s b ≫ Y.toCode.1.edgeMap Y.toCode.2 R ω b t)
      fun b hb => ?_).trans (Eq.trans ?_ (sum_layer
        (fun a => X.toCode.1.edgeMap X.toCode.2 R ω s a ≫ F a t) fun a ha => ?_).symm)
    · show F s b ≫ _ = 0
      rw [hF s b fun e => hb (e.trans hs), Limits.zero_comp]
    rotate_left
    · show _ ≫ F a t = 0
      rw [hedge s a fun e => ha (e.trans (by rw [hs])), Limits.zero_comp]
    have h := hg r s ((mem_cubeLayer_iff _ _ _).2 (by have := stateHeight_toCode s; omega)) t
      ((mem_cubeLayer_iff _ _ _).2 (by have := stateHeight_toCode t; omega))
    have h' := ((map_sum (conjEntry κ κ' s t) _ _).symm.trans
      (congrArg (conjEntry κ κ' s t) h)).trans (map_sum (conjEntry κ κ' s t) _ _)
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_)
      ((Finset.smul_sum (r := u)).symm.trans ((congrArg (u • ·) h').trans
        (Finset.smul_sum.trans (Finset.sum_congr rfl fun a _ => ?_))))
    · rw [conjEntry_comp κ κ' κ', conjEntry_cubeEdge]
      exact Linear.smul_comp _ _ _ _ _ _
    · rw [conjEntry_comp κ κ κ', conjEntry_cubeEdge]
      exact (Linear.comp_smul _ _ _ _ _ _).symm
  refine ⟨{ f := fun _ s s' => F s.1 s'.1, comm' := fun r r' hrr => ?_ }, fun a b => ?_⟩
  · simp only [ComplexShape.up_Rel] at hrr
    subst hrr
    refine Eq.trans (congrArg _ (CochainComplex.of_d _ _ _)) (Eq.trans ?_
      (congrArg (· ≫ _) (CochainComplex.of_d _ _ _)).symm)
    funext s t
    erw [Mat_.comp_apply, Mat_.comp_apply]
    exact hsq r s t
  · by_cases h : Y.toCode.1.stateHeight Y.toCode.2 b = X.toCode.1.stateHeight X.toCode.2 a
    · exact dif_pos h
    · exact (chainEntry_eq_zero _ h).trans (hF a b h).symm

/-- Chain maps of disoriented complexes with the same entries are equal. -/
theorem hom_ext_chainEntry {φ ψ : recordComplex R ω X ⟶ recordComplex R ω Y}
    (h : ∀ a b, chainEntry φ a b = chainEntry ψ a b) : φ = ψ := by
  ext r : 1
  funext s t
  rw [← chainEntry_eq_f, ← chainEntry_eq_f, h]

end Export
