import Canon.Bridge.Proofs.DerivedGeometry.ModuleTStructure
import Canon.Lemmas.DerivedGeometry.DGModule.CellPushoutQuasiIso
import Canon.Lemmas.DerivedGeometry.DGModule.ResolutionLift

/-!
# Cofibre sequences from short exact sequences

Semifree modules quasi-isomorphic to one dg module are isomorphic in the homotopy category of
modules.  Semifree modules quasi-isomorphic to the terms of a short exact sequence of dg modules
are, up to isomorphism, the corners of a null pushout square: lift the first map, replace it by an
inclusion of cells, and compare the quotient with the third term by the five lemma.

## Main results

* `DerivedGeometry.nonempty_hoObj_iso_of_quasiIso_resolutions`;
* `DerivedGeometry.exists_nullPushout_of_shortExact`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

attribute [local instance 2000] Preorder.smallCategory

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

omit [CharZero k] in
/-- Semifree modules quasi-isomorphic to one module are isomorphic in the homotopy category. -/
theorem nonempty_hoObj_iso_of_quasiIso_resolutions {M : DGModule R.1.obj}
    {L L' : SemifreeModule R.1.obj} {a : L.toDGModule ⟶ M} {a' : L'.toDGModule ⟶ M}
    (ha : DGModule.quasiIsomorphisms R.1.obj a) (ha' : DGModule.quasiIsomorphisms R.1.obj a') :
    Nonempty (hoObj (moduleObject R L) ≅ hoObj (moduleObject R L')) := by
  obtain ⟨T, l, l', hl, hl'⟩ := DGModule.exists_quasiIso_zigzag ha ha'
  obtain ⟨e⟩ := nonempty_hoObj_iso_of_quasiIso hl
  obtain ⟨e'⟩ := nonempty_hoObj_iso_of_quasiIso hl'
  exact ⟨e ≪≫ e'.symm⟩

/-- **A short exact sequence of dg modules gives a null pushout square**: its corners are
isomorphic to any semifree modules quasi-isomorphic to the three terms. -/
theorem exists_nullPushout_of_shortExact {A' B' C' : DGModule R.1.obj} {f : A' ⟶ B'}
    {g : B' ⟶ C'} (hf : Function.Injective f.toLinearMap) (hfg : f ≫ g = 0)
    (hg : ∀ n, ∀ z ∈ C'.deg n, ∃ y ∈ B'.deg n, g.toLinearMap y = z)
    (hex : ∀ n, ∀ y ∈ B'.deg n, g.toLinearMap y = 0 → ∃ x ∈ A'.deg n, f.toLinearMap x = y)
    {L N Q : SemifreeModule R.1.obj} {a : L.toDGModule ⟶ A'} {b : N.toDGModule ⟶ B'}
    {c : Q.toDGModule ⟶ C'} (ha : DGModule.quasiIsomorphisms R.1.obj a)
    (hb : DGModule.quasiIsomorphisms R.1.obj b) (hc : DGModule.quasiIsomorphisms R.1.obj c) :
    ∃ z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ moduleCategory R,
      IsZeroVertex _ (z.app _ (unitSquareVertex 0 1)) ∧
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ∧
      Nonempty (hoObj (z.app _ (unitSquareVertex 0 0)) ≅ hoObj (moduleObject R L)) ∧
      Nonempty (hoObj (z.app _ (unitSquareVertex 1 0)) ≅ hoObj (moduleObject R N)) ∧
      Nonempty (hoObj (z.app _ (unitSquareVertex 1 1)) ≅ hoObj (moduleObject R Q)) := by
  obtain ⟨T, π, hπ⟩ := DGModule.exists_semifree_resolution B'
  obtain ⟨l, hl⟩ := hπ.exists_lift (a ≫ f)
  obtain ⟨K, P, i, q, h, e, r, hq, hr, hr'⟩ := SemifreeModule.exists_cylinder_quotient l
  have hK : DGModule.quasiIsomorphisms R.1.obj (r ≫ π) :=
    (DGModule.quasiIsomorphisms R.1.obj).comp_mem _ _ hr' hπ.quasiIsomorphisms
  have hi : i ≫ r ≫ π = a ≫ f := by rw [← Category.assoc, hr, hl]
  obtain ⟨φ, hφ, -⟩ := hq.existsUnique_desc ((r ≫ π) ≫ g) (by
    rw [← Category.assoc, hi, Category.assoc, hfg, Limits.comp_zero])
  let Z : SemifreeModule R.1.obj :=
    SemifreeModule.sigma fun j : PEmpty.{u + 1} => (j.elim : SemifreeModule R.1.obj)
  have : IsEmpty Z.basis := ⟨fun x => (x : Σ _ : PEmpty.{u + 1}, _).1.elim⟩
  have : Subsingleton Z.toDGModule.carrier :=
    inferInstanceAs (Subsingleton (Z.basis →₀ R.1.obj.carrier))
  have hP : DGModule.quasiIsomorphisms R.1.obj φ :=
    DGModule.quasiIsomorphisms_of_shortExact
      (w := (0 : L.toDGModule ⟶ Z.toDGModule)) (t := (0 : Z.toDGModule ⟶ P.toDGModule)) (s := q)
      (by rw [Limits.comp_zero, hq.incl_comp_proj])
      (fun x y hxy => hq.incl_injective hxy) (fun x y _ => Subsingleton.elim x y)
      (fun n p hp => ⟨0, zero_mem _, Exists.elim (hq.exists_proj_eq hp) fun x hx =>
        ⟨x, hx.1, by rw [map_zero, zero_add, hx.2]⟩⟩)
      (fun n x hx ω hω => hq.exists_eq_incl_apply (by rw [← hω, DGModule.zero_apply]) hx)
      (fun n x _ => Subsingleton.elim 0 x ▸ zero_mem _)
      ha hK hf hfg hg hex hi hφ Limits.zero_comp
  obtain ⟨z, h₀₁, hpo, h₀₀, h₁₀, h₁₁⟩ := exists_nullPushout_quotient hq
  exact ⟨z, h₀₁, hpo, h₀₀ ▸ ⟨Iso.refl _⟩,
    h₁₀ ▸ nonempty_hoObj_iso_of_quasiIso_resolutions hK hb,
    h₁₁ ▸ nonempty_hoObj_iso_of_quasiIso_resolutions hP hc⟩

end DerivedGeometry
