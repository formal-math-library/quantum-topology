import Canon.Lemmas.DerivedGeometry.DGModule.DerivedBaseChange

/-!
# Base change along the two sides of a commutative square

The base changes of a semifree module along the two sides of a commutative square of algebras are
identified, generator to generator, by a quasi-isomorphism.  So is a semifree module with its
base change along the identity.

## Main results

* `DerivedGeometry.DGModule.quasiIsomorphisms_baseChangeLift_swap`;
* `DerivedGeometry.DGModule.quasiIsomorphisms_baseChangeLift_of_swap`;
* `DerivedGeometry.DGModule.quasiIsomorphisms_of_baseChangeLift_id`.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.DGModule

variable {k : Type u} [CommRing k] {A B B' C : DGAlgCat.{u} k} {φ : A ⟶ B} {ψ : B ⟶ C}
  {φ' : A ⟶ B'} {ψ' : B' ⟶ C}

/-- Maps out of the base changes along the two sides of a square that agree on the generators are
quasi-isomorphisms together. -/
theorem quasiIsomorphisms_baseChangeLift_swap (e : φ ≫ ψ = φ' ≫ ψ') {M : SemifreeModule A}
    {P : DGModule C} {L : ((M.baseChange φ).baseChange ψ).toDGModule ⟶ P}
    {L' : ((M.baseChange φ').baseChange ψ').toDGModule ⟶ P}
    (h : ∀ i : M.basis, L.toLinearMap (((M.baseChange φ).baseChange ψ).gen i).val =
      L'.toLinearMap (((M.baseChange φ').baseChange ψ').gen i).val)
    (hL : quasiIsomorphisms C L) : quasiIsomorphisms C L' := by
  let N := (M.baseChange φ).baseChange ψ
  let N' := (M.baseChange φ').baseChange ψ'
  have hδ : ∀ i : M.basis, N.differential i = Finsupp.mapDomain id (N'.differential i) := by
    intro i
    refine Eq.trans ?_ Finsupp.mapDomain_id.symm
    refine Finsupp.ext fun j => ?_
    exact congrArg (fun θ : A ⟶ C => θ.toAlgHom ((M.differential i) j)) e
  let j : N'.toDGModule ⟶ N.toDGModule :=
    SemifreeModule.mapBasis (M := N') (M' := N) id (fun _ => rfl) hδ
  have hjid : ∀ x : M.basis →₀ C.carrier, j.toLinearMap x = x := fun x =>
    (SemifreeModule.mapBasis_apply (M := N') (M' := N) id (fun _ => rfl) hδ x).trans
      Finsupp.mapDomain_id
  have hj : quasiIsomorphisms C j := quasiIsomorphisms_of_bijective
    ⟨fun x y e => (hjid x).symm.trans (e.trans (hjid y)), fun y => ⟨y, hjid y⟩⟩
    fun n y hy => ⟨y, hy, hjid y⟩
  have hL' : j ≫ L = L' := N'.hom_ext fun i =>
    (congrArg L.toLinearMap (SemifreeModule.mapBasis_gen (M := N') (M' := N) id (fun _ => rfl)
      hδ i)).trans (h i)
  rw [← hL']
  exact (quasiIsomorphisms C).comp_mem _ _ hj hL

/-- Over a square of algebras, a semilinear map over a quasi-isomorphism `ρ'` extends to a
quasi-isomorphism of base changes if the map below it does, and base changes along the side below
the target map by quasi-isomorphisms. -/
theorem quasiIsomorphisms_baseChangeLift_of_swap (e : φ ≫ ψ = φ' ≫ ψ') {M : SemifreeModule A}
    (hψ' : quasiIsomorphisms B' (toBaseChangeHom ψ' (M.baseChange φ')))
    {N : DGModule B'} {P : DGModule B} {P' : DGModule C} (F : M.toDGModule ⟶ N.restrictScalars φ')
    (ρ : M.toDGModule ⟶ P.restrictScalars φ) {ρ' : N ⟶ P'.restrictScalars ψ'}
    (hρ' : quasiIsomorphisms B' ρ') (c : P ⟶ P'.restrictScalars ψ)
    (comm : ∀ x, ρ'.toLinearMap (F.toLinearMap x) = c.toLinearMap (ρ.toLinearMap x))
    (hc : quasiIsomorphisms C (baseChangeLift ψ (baseChangeLift φ ρ ≫ c))) :
    quasiIsomorphisms B' (baseChangeLift φ' F) := by
  let h := baseChangeLift φ' (F ≫ restrictHom φ' ρ')
  have hL : quasiIsomorphisms C (baseChangeLift ψ' h) :=
    quasiIsomorphisms_baseChangeLift_swap e (fun i => by
      refine (baseChangeLift_gen (M := M.baseChange φ) ψ _ i).trans ?_
      refine (congrArg c.toLinearMap (baseChangeLift_gen φ ρ i)).trans ?_
      refine Eq.trans (comm _).symm ?_
      exact ((baseChangeLift_gen (M := M.baseChange φ') ψ' h i).trans
        (baseChangeLift_gen φ' (F ≫ restrictHom φ' ρ') i)).symm) hc
  have hh : quasiIsomorphisms B' h := by
    rw [← toBaseChangeHom_baseChangeLift ψ' h]
    exact (quasiIsomorphisms B').comp_mem _ _ hψ' (quasiIsomorphisms_restrictHom ψ' hL)
  refine (quasiIsomorphisms B').of_postcomp _ ρ' hρ' ?_
  have e' : baseChangeLift φ' F ≫ ρ' = h := (M.baseChange φ').hom_ext fun i =>
    (congrArg ρ'.toLinearMap (baseChangeLift_gen φ' F i)).trans
      (baseChangeLift_gen φ' (F ≫ restrictHom φ' ρ') i).symm
  exact e' ▸ hh

/-- Over the identity the extension of a map is the map. -/
theorem quasiIsomorphisms_of_baseChangeLift_id {M : SemifreeModule A} {P : DGModule A}
    {g : M.toDGModule ⟶ P} {f : M.toDGModule ⟶ P.restrictScalars (𝟙 A)}
    (h : ∀ x, f.toLinearMap x = g.toLinearMap x)
    (hf : quasiIsomorphisms A
      (show (M.baseChange (𝟙 A)).toDGModule ⟶ P from baseChangeLift (𝟙 A) f)) : quasiIsomorphisms A g := by
  have hid : ∀ x : M.basis →₀ A.carrier, M.toBaseChange (𝟙 A) x = x := fun x => Finsupp.ext fun i =>
    rfl
  have hb : quasiIsomorphisms A (toBaseChangeHom (𝟙 A) M) := by
    refine quasiIsomorphisms_of_bijective ?_ fun n y hy => ⟨y, hy, hid y⟩
    exact ⟨fun x y e => (hid x).symm.trans (e.trans (hid y)), fun y => ⟨y, hid y⟩⟩
  have hf' : quasiIsomorphisms A f := by
    rw [← toBaseChangeHom_baseChangeLift (𝟙 A) f]
    exact (quasiIsomorphisms A).comp_mem _ _ hb (quasiIsomorphisms_restrictHom _ hf)
  intro n
  obtain ⟨h₁, h₂⟩ := hf' n
  refine ⟨fun y hy => ?_, fun x hx hx' => h₂ x hx ((h x).symm ▸ hx')⟩
  obtain ⟨x, hx, hxy⟩ := h₁ y hy
  exact ⟨x, hx, h x ▸ hxy⟩

end DerivedGeometry.DGModule
