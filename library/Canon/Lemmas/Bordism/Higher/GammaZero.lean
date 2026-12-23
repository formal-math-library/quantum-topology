import Canon.Bordism.Higher.Gamma
import Canon.HigherCat.DwyerKan
import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.HigherCat.ConstDiscreteObj
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.TerminalLevels

/-!
# The empty tuples of bordisms and discrete targets

The value at `⟨0⟩` of the `Γ`-object of embedded bordisms consists of the empty tuples, which
carry their intervals only, so each of its levels is weakly contractible.  A map from a weakly
contractible simplicial set to a discrete one is constant on vertices; hence no map from the
value at `⟨0⟩` to the constant uple space at the two-point discrete space is a Dwyer–Kan
equivalence.
-/

open CategoryTheory Opposite Simplicial HigherCat MonoidalCategory CartesianMonoidalCategory

namespace HigherBord

/-- A map from a weakly contractible simplicial set to a discrete one takes the same value at
all vertices. -/
theorem app_eq_of_isWeakEquivalence_toUnit {A : SSet.{0}} {S : Type}
    (hA : IsWeakEquivalence (toUnit A)) (φ : A ⟶ discrete.obj S) (x y : A _⦋0⦌) :
    φ.app _ x = φ.app _ y := by
  have hsub : Subsingleton (SSet.π₀ (𝟙_ SSet.{0})) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
    rw [(subsingleton_vertices_of_isTerminal isTerminalTensorUnit).elim a b]
  have h : SSet.π₀.mk x = SSet.π₀.mk y := hA.bijective_mapπ₀.1 (hsub.elim _ _)
  exact congrArg (discreteHomEquiv φ) h

/-- Every level of the value at `⟨0⟩` of the `Γ`-object of embedded bordisms is weakly
contractible: an empty tuple is determined by its intervals. -/
theorem PBordGamma.isWeakEquivalence_toUnit_zero (n d : ℕ) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (toUnit (((PBordGamma n d).obj (0 : ℕ)).obj K)) := by
  let s : ((PBordGamma n d).obj (0 : ℕ)).obj K ⟶ (IntN d).obj K :=
    { app := fun L => TypeCat.ofHom fun p => p.1.1
      naturality := fun L L' f => by
        ext p : 3
        rfl }
  let r : (IntN d).obj K ⟶ ((PBordGamma n d).obj (0 : ℕ)).obj K :=
    { app := fun L => TypeCat.ofHom fun I =>
        ⟨(I, fun β => β.elim0), ⟨0, fun β => β.elim0⟩, fun β => β.elim0⟩
      naturality := fun L L' f => by
        ext I : 3
        exact Subtype.ext (Prod.ext rfl (funext fun β : Fin 0 => β.elim0)) }
  refine isWeakEquivalence_toUnit_of_retract s r ?_ (IntN.isWeakEquivalence_toUnit d K)
  ext L p
  exact Subtype.ext (Prod.ext rfl (funext fun β : Fin 0 => β.elim0))

/-- No map from the value at `⟨0⟩` of the `Γ`-object of embedded bordisms to the constant uple
simplicial space at the discrete space with two points is a Dwyer–Kan equivalence: the empty
tuples form a connected space, so one of the two points is not reached. -/
theorem PBordGamma.not_isDwyerKanEquivalence_zero_const_bool (n : ℕ) :
    ∀ (d : ℕ) (f : (PBordGamma n d).obj (0 : ℕ) ⟶
      NUpleSimplicialSpace.const d (discrete.obj Bool)), ¬ IsDwyerKanEquivalence f
  | 0, f, h => by
    have hs := (IsWeakEquivalence.bijective_mapπ₀ h).2
    obtain ⟨a, ha⟩ := hs (SSet.π₀.mk (X := discrete.obj Bool) true)
    obtain ⟨b, hb⟩ := hs (SSet.π₀.mk (X := discrete.obj Bool) false)
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
    have e := app_eq_of_isWeakEquivalence_toUnit
      (PBordGamma.isWeakEquivalence_toUnit_zero n 0 (op (zeroIndex 0)))
      (f.app (op (zeroIndex 0))) x y
    have ha' := congrArg (π₀DiscreteEquiv Bool) ha
    have hb' := congrArg (π₀DiscreteEquiv Bool) hb
    exact Bool.noConfusion (ha'.symm.trans ((congrArg _ (congrArg _ e)).trans hb'))
  | d + 1, f, h => by
    obtain ⟨x, hx⟩ := h.1 (true : Bool)
    obtain ⟨y, hy⟩ := h.1 (false : Bool)
    have e := app_eq_of_isWeakEquivalence_toUnit
      (PBordGamma.isWeakEquivalence_toUnit_zero n (d + 1) (op (zeroIndex (d + 1))))
      (f.app (op (zeroIndex (d + 1)))) x y
    exact Bool.noConfusion ((eq_of_isEquivalentObj_const_discrete hx).symm.trans
      (e.trans (eq_of_isEquivalentObj_const_discrete hy)))

end HigherBord
