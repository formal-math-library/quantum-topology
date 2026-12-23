import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeQuasiIso
import Canon.Lemmas.DerivedGeometry.DGModule.Cells
import Canon.Lemmas.DerivedGeometry.DGModule.DerivedBaseChange
import Canon.Lemmas.DerivedGeometry.DGModule.SurjectiveBaseChange

/-!
# Base change of semifree replacements

For a commutative square of dg algebras whose two vertical maps are surjections with acyclic
kernel, semifree replacements of modules on the lower row along the vertical maps base change to
one another as soon as the modules on the lower row do.

## Main results

* `DerivedGeometry.DGModule.quasiIsomorphisms_baseChangeLift_of_square`.
-/

universe u

open CategoryTheory

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {A B R S : DGAlgCat.{u} k}
  {φ : A ⟶ B} {f : R ⟶ S} {α : A ⟶ R} {β : B ⟶ S}

namespace SemifreeModule

/-- Both ways round a commutative square give the same base change. -/
noncomputable def baseChangeSquareHom (P : SemifreeModule A) (sq : φ ≫ β = α ≫ f) :
    ((P.baseChange α).baseChange f).toDGModule ⟶ ((P.baseChange φ).baseChange β).toDGModule :=
  mapBasis (M := (P.baseChange α).baseChange f) (M' := (P.baseChange φ).baseChange β) id
    (fun _ => rfl) fun i => Eq.trans (b := ((P.baseChange α).baseChange f).differential i)
      (Finsupp.ext fun j => congrArg (fun g : A ⟶ S => g.toAlgHom (P.differential i j)) sq)
      Finsupp.mapDomain_id.symm

theorem quasiIsomorphisms_baseChangeSquareHom (P : SemifreeModule A) (sq : φ ≫ β = α ≫ f) :
    DGModule.quasiIsomorphisms S (baseChangeSquareHom P sq) := by
  have h : ∀ x, (baseChangeSquareHom P sq).toLinearMap x = x := fun x =>
    (mapBasis_apply _ _ _ x).trans Finsupp.mapDomain_id
  exact DGModule.quasiIsomorphisms_of_bijective
    ⟨fun x y e => ((h x).symm.trans e).trans (h y), fun y => ⟨y, h y⟩⟩
    fun n y hy => ⟨y, hy, h y⟩

end SemifreeModule

namespace DGModule

variable (sq : φ ≫ β = α ≫ f)
  (hαs : ∀ (n : ℤ) (b : R.carrier), b ∈ R.deg n → ∃ a ∈ A.deg n, α.toAlgHom a = b)
  (hαk : ∀ (m : ℤ) (a : A.carrier), a ∈ A.deg (m - 1) → α.toAlgHom a = 0 → A.d a = 0 →
    ∃ c ∈ A.deg m, α.toAlgHom c = 0 ∧ A.d c = a)
  (hβs : ∀ (n : ℤ) (b : S.carrier), b ∈ S.deg n → ∃ a ∈ B.deg n, β.toAlgHom a = b)
  (hβk : ∀ (m : ℤ) (a : B.carrier), a ∈ B.deg (m - 1) → β.toAlgHom a = 0 → B.d a = 0 →
    ∃ c ∈ B.deg m, β.toAlgHom c = 0 ∧ B.d c = a)

include sq hαs hαk hβs hβk

/-- A semilinear map of replacements that covers a map of modules extends to a quasi-isomorphism
out of the base change when that map does. -/
theorem quasiIsomorphisms_baseChangeLift_of_square
    {P : SemifreeModule A} {M : SemifreeModule R} {Q : DGModule B} {N : DGModule S}
    {p : P.toDGModule ⟶ M.toDGModule.restrictScalars α} (hp : quasiIsomorphisms A p)
    {q : Q ⟶ N.restrictScalars β} (hq : quasiIsomorphisms B q)
    {g : P.toDGModule ⟶ Q.restrictScalars φ} {h : M.toDGModule ⟶ N.restrictScalars f}
    (comm : ∀ i, q.toLinearMap (g.toLinearMap (P.gen i).val) =
      h.toLinearMap (p.toLinearMap (P.gen i).val))
    (hh : quasiIsomorphisms S (baseChangeLift f h)) :
    quasiIsomorphisms B (baseChangeLift φ g) := by
  let v := baseChangeLift β (baseChangeLift φ g ≫ q)
  refine (quasiIsomorphisms B).of_postcomp _ q hq ?_
  rw [← toBaseChangeHom_baseChangeLift β (baseChangeLift φ g ≫ q)]
  refine (quasiIsomorphisms B).comp_mem _ _
    (isAcyclicSurjection_toBaseChangeHom_of_kernel β hβs hβk _).quasiIsomorphisms
    (quasiIsomorphisms_restrictHom β ?_)
  refine (quasiIsomorphisms S).of_precomp (P.baseChangeSquareHom sq) v
    (P.quasiIsomorphisms_baseChangeSquareHom sq) ?_
  have e : P.baseChangeSquareHom sq ≫ v =
      SemifreeModule.baseChangeHom f (baseChangeLift α p) ≫ baseChangeLift f h := by
    refine ((P.baseChange α).baseChange f).hom_ext fun i => ?_
    refine (congrArg v.toLinearMap (SemifreeModule.mapBasis_gen
      (M := (P.baseChange α).baseChange f) (M' := (P.baseChange φ).baseChange β) _ _ _ i)).trans ?_
    refine (baseChangeLift_gen β (baseChangeLift φ g ≫ q) i).trans ?_
    refine (congrArg q.toLinearMap (baseChangeLift_gen φ g i)).trans ((comm i).trans ?_)
    refine Eq.trans ?_ (congrArg (baseChangeLift f h).toLinearMap
      (SemifreeModule.baseChangeHom_gen f (baseChangeLift α p) i)).symm
    refine Eq.trans ?_ (congrArg (fun e => e.toLinearMap ((baseChangeLift α p).toLinearMap
      ((P.baseChange α).gen i).val)) (toBaseChangeHom_baseChangeLift f h)).symm
    exact congrArg h.toLinearMap (baseChangeLift_gen α p i).symm
  rw [e]
  exact (quasiIsomorphisms S).comp_mem _ _ (SemifreeModule.quasiIsomorphisms_baseChangeHom _ f
    (quasiIsomorphisms_baseChangeLift_of_kernel α hαs hαk hp)) hh

end DGModule

end DerivedGeometry
