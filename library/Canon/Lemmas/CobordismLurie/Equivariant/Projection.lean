import Canon.Lemmas.CobordismLow.Equivariant.OrbitLift
import Canon.Lemmas.HigherCat.EquivariantEquivalence
import Canon.Lemmas.HigherCat.EquivariantHomotopy

/-!
# The projection of a product with a contractible free simplicial set

Let a simplicial group `G` act freely on `P` and let all boundaries in a simplicial set `E` with
an action have fillers.  An equivariant map `P → E` gives an equivariant section of the
projection `E × P → P`, and the composite of the two is equivariantly homotopic to the identity
of `E × P`, as any two equivariant maps from `E × P` to `E` are.  So restriction of equivariant
maps along the projection is a weak homotopy equivalence, whatever the target.

## Main results

* `CobordismLurie.Equivariant.isWeakEquivalence_precomp_snd_of_fillers`: the projection from
  the product with such an `E`.
* `CobordismLurie.Equivariant.isWeakEquivalence_precomp_snd_universalSpace`: the projection from
  the product with the universal space.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

open homotopyFixedPoints (universalSpace)

namespace CobordismLurie.Equivariant

variable {G P E W Y : SSet.{u}} [GrpObj G] [ModObj G P] [ModObj G E] [ModObj G W] [ModObj G Y]

/-- The diagonal action on a product is free where the action on the second factor is free. -/
theorem tensor_free_of_right
    (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c),
      Function.Injective fun g : G.obj c => smulApp G P g p) :
    letI := tensorModObj G E P
    ∀ (c : SimplexCategoryᵒᵖ) (x : (E ⊗ P).obj c),
      Function.Injective fun g : G.obj c => smulApp G (E ⊗ P) g x :=
  fun c x _ _ h => hfree c x.2 (congrArg (fun z : (E ⊗ P).obj c => z.2) h)

/-- Pairing with an equivariant map `w` takes equivariant maps to `E` to equivariant maps to
the product of `E` and the target of `w`. -/
def pairWith (w : W ⟶ P) [IsModHom G w] :
    letI := tensorModObj G E P
    (equivariantHom G W E).toSSet ⟶ (equivariantHom G W (E ⊗ P)).toSSet :=
  letI := tensorModObj G E P
  { app := fun n => ↾fun a =>
      ⟨{ app := fun c b => ↾fun x => (a.1.app c b x, w.app c x)
         naturality := fun {c d} θ b => by
           ext x
           exact Prod.ext (congrArg (fun φ => φ x) (a.1.naturality θ b))
             (congrArg (fun φ => φ x) (w.naturality θ)) },
        fun c b g x => Prod.ext (a.2 c b g x) (CobordismLow.app_smulApp w g x)⟩
    naturality := fun n m θ => by
      ext a
      rfl }

/-- **Restriction along the projection to a free simplicial set of its product with one that has
all boundary fillers is a weak homotopy equivalence of equivariant maps.** -/
theorem isWeakEquivalence_precomp_snd_of_fillers
    (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c),
      Function.Injective fun g : G.obj c => smulApp G P g p)
    (hE : ∀ (n : ℕ) (f : (∂Δ[n] : SSet.{u}) ⟶ E), ∃ g : Δ[n] ⟶ E, ∂Δ[n].ι ≫ g = f) :
    letI := tensorModObj G E P
    haveI := isModHom_snd_tensorModObj G E P
    HigherCat.IsWeakEquivalence
      (equivariantHom.precomp (Y := Y) (CobordismLow.equivariantVertex (G := G) (snd E P))) := by
  let _ := tensorModObj G E P
  have := isModHom_snd_tensorModObj G E P
  have := isModHom_fst_tensorModObj G E P
  obtain ⟨u⟩ := nonempty_equivariantHom_of_free (Y := E) hfree hE
  have hP : IsModHom G (𝟙 P) := (isModHom_iff_smulApp G P P _).2 fun _ _ _ => rfl
  let v := CobordismLow.equivariantVertex (G := G) (snd E P)
  let s := (pairWith (E := E) (𝟙 P)).app (op ⦋0⦌) u
  let w := (equivariantHom.precomp (Y := E) v).app (op ⦋0⦌) u
  have hs : (equivariantHom.precomp s).app (op ⦋0⦌) v = equivariantHom.idVertex G P := by
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    rfl
  have hv : (equivariantHom.precomp v).app (op ⦋0⦌) s =
      (pairWith (E := E) (snd E P)).app (op ⦋0⦌) w := by
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext x
    rfl
  have hid : equivariantHom.idVertex G (E ⊗ P) = (pairWith (E := E) (snd E P)).app (op ⦋0⦌)
      (CobordismLow.equivariantVertex (fst E P)) := by
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext x
    rfl
  obtain ⟨e⟩ := nonempty_edge_of_free (tensor_free_of_right (E := E) hfree) hE w
    (CobordismLow.equivariantVertex (fst E P))
  refine isWeakEquivalence_of_homotopyInverse _ (equivariantHom.precomp s) ?_ ?_
  · rw [← equivariantHom.precomp_idVertex (G := G) (P := P) (Y := Y), ← hs]
    exact congrArg HomotopyClass.mk (equivariantHom.precomp_comp v s)
  · refine (congrArg HomotopyClass.mk (equivariantHom.precomp_comp (Y := Y) s v)).trans ?_
    rw [← equivariantHom.precomp_idVertex (G := G) (P := E ⊗ P) (Y := Y), hv, hid]
    exact equivariantHom.mk_precomp_eq (e.map (pairWith (E := E) (snd E P)))

/-- **The projection `EG × P → P` induces a weak homotopy equivalence of equivariant maps** out
of a free simplicial set `P`, for every target. -/
theorem isWeakEquivalence_precomp_snd_universalSpace
    (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c),
      Function.Injective fun g : G.obj c => smulApp G P g p) :
    letI := tensorModObj G (universalSpace G) P
    haveI := isModHom_snd_tensorModObj G (universalSpace G) P
    HigherCat.IsWeakEquivalence (equivariantHom.precomp (Y := Y)
      (CobordismLow.equivariantVertex (G := G) (snd (universalSpace G) P))) :=
  isWeakEquivalence_precomp_snd_of_fillers hfree (exists_universalSpace_boundary_filler G)

end CobordismLurie.Equivariant
