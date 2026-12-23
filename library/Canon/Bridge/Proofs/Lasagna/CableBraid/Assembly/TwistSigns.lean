/-
The maps of the twists of two parallels are signs.
-/
import Canon.Bridge.Proofs.Lasagna.CableBraid.Values.ShellValues
import Canon.Lemmas.Lasagna.CableBraid.Parity
import Canon.Lemmas.Lasagna.CableBraid.Reduction.BraidMaps
import Canon.Lemmas.Lasagna.ShellLaw

/-!
# The signs of twists

Let two braids of a cable be shells of cobordisms of its record with one formal value, the second
being homotopic to the trivial one.  Then the first acts by one sign.  If it is the square of a
braid that is also a shell, that sign is `1`: the map of that braid comes from an integral map, and
some bidegree has odd rank.

## Main results

* `Lasagna.Theory.IsKhRTwo.classMap_eq_or_eq_neg_id`: a sign.
* `Lasagna.Theory.IsKhRTwo.classMap_eq_id_of_sq`: it is `1` for squares.
-/

noncomputable section

open scoped Manifold TensorProduct DirectSum
open Metric

namespace Lasagna.Theory

variable {R : Type} [CommRing R] [Module.Flat ℤ R] {A : Theory.{0} R 2} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
  {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- **A sign.**  A class of braids is a sign if one of its braids and a braid homotopic to the
trivial one are shells of cobordisms with one formal value. -/
theorem IsKhRTwo.classMap_eq_or_eq_neg_id (hA : A.IsKhRTwo) (X : DrawnRecord)
    (hX : IsVerticalMirror (cable T k) X.link)
    {γ γ' : Strand k → ℝ → ℂ} (h : IsBraidPath (1 : CablePerm k) γ)
    (h' : IsBraidPath (1 : CablePerm k) γ')
    (htriv : Path.Homotopic.Quotient.mk h'.toPath = Path.Homotopic.Quotient.refl _)
    {E E' : Diagram (fun _ : Unit => cable T k) (cable T k)} (hE : IsBraidDiagram T γ E)
    (hE' : IsBraidDiagram T γ' E') {S S' : Knot.LinkCobordism X.link X.link}
    (hS : E.IsShellOf S) (hS' : E'.IsShellOf S') {D₀ D₁ : Canon.LinkDiagram}
    {V₀ : D₀.Drawing X.link.toPeriodOne} {V₁ : D₁.Drawing X.link.toPeriodOne} {g : _}
    (hg : S.toSlab.IsFormalValue V₀ V₁ g) (hg' : S'.toSlab.IsFormalValue V₀ V₁ g) :
    ∃ s : R, (s = 1 ∨ s = -1) ∧
      ∀ d, A.classMap T (Path.Homotopic.Quotient.mk h.toPath) d = s • LinearMap.id := by
  obtain ⟨g', hg₁, hg₁'⟩ := Knot.LinkCobordism.exists_isFormalValue_changeDrawings hg hg'
    X.frame.toDrawing X.frame.toDrawing
  obtain ⟨s, hs, heq⟩ := hA.exists_sign_of_isFormalValue
    (fun Z => LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)) X X hX hX hS' hS
    hg₁' hg₁ fun p => by rw [hE.degree_eq h 2 p, hE'.degree_eq h' 2 p]
  refine ⟨s, hs, fun d => LinearMap.ext fun v =>
    DirectSum.of_injective (β := fun p => A.space (cable T k) p) d ?_⟩
  rw [← diagramValue_eq_classMap h rfl hE d v, diagramValue, heq d v]
  show s • A.diagramValue T E' d v = _
  rw [diagramValue_eq_classMap h' htriv hE' d v, classMap_refl]
  exact (map_smul (DirectSum.lof R _ (fun p => A.space (cable T k) p) d) s v).symm

/-- **The sign of a square is `1`.** -/
theorem IsKhRTwo.classMap_eq_id_of_sq (hA : A.IsKhRTwo) (X : DrawnRecord)
    (hX : IsVerticalMirror (cable T k) X.link) {σ : CablePerm k} {γ : Strand k → ℝ → ℂ}
    (h : IsBraidPath σ γ) {E : Diagram (fun _ : Unit => cable T k) (cable T k)}
    (hE : IsBraidDiagram T γ E) {S : Knot.LinkCobordism X.link X.link} (hS : E.IsShellOf S)
    {s : R} (hs : s = 1 ∨ s = -1) {F : ∀ d, A.space (cable T k) d →ₗ[R] A.space (cable T k) d}
    (hF : ∀ d, F d = s • LinearMap.id)
    (hsq : ∀ d, F d = (A.classMap T (Path.Homotopic.Quotient.mk h.toPath) d).comp
      (A.classMap T (Path.Homotopic.Quotient.mk h.toPath) d)) (d : ℤ × ℤ) :
    F d = LinearMap.id := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have := Module.subsingleton R (A.space (cable T k) d)
    exact LinearMap.ext fun v => Subsingleton.elim _ _
  rcases hs with rfl | rfl
  · rw [hF, one_smul]
  exfalso
  let so : StateOrders := fun Z => LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
  obtain ⟨e, he⟩ := hA.shellLaw so
  obtain ⟨m', J, hm, hJ⟩ := DrawnRecord.exists_movie S
  obtain ⟨t, ht, htE⟩ :=
    he _ _ _ _ X.shows' X.shows' _ _ hX hX S S m' J E hJ hm (.refl _) hS
  have hint : ∀ p (x : A.space (cable T k) p),
      ((e _ X.frame X.shows' _ hX p
        (A.classMap T (Path.Homotopic.Quotient.mk h.toPath) p x)) : R ⊗[ℤ] khTotal so X.diagram p.1) =
      t • ((m'.homologyMap khFunctor so p.1).hom.baseChange R
        (e _ X.frame X.shows' _ hX p x).val) := fun p x => by
    refine DirectSum.of_injective (β := fun h => R ⊗[ℤ] khTotal so X.diagram h) p.1 ?_
    have h1 := htE p x
    have h2 : A.diagramValue T E p x = DirectSum.of (fun q => A.space (cable T k) q) p
        (A.classMap T (Path.Homotopic.Quotient.mk h.toPath) p x) :=
      diagramValue_eq_classMap h rfl hE p x
    unfold diagramValue at h2
    generalize A.evaluate E (fun _ => p) (fun _ => x) = y at h1 h2
    revert y
    rw [hE.degree_eq h 2 p]
    intro y h1 h2
    obtain rfl := DirectSum.of_injective _ h2
    exact h1.trans (map_smul _ _ _).symm
  obtain ⟨p, x, hne⟩ := exists_ne_neg_of_intertwines so X.diagram X.frame
    (fun p => e _ X.frame X.shows' _ hX p)
    (fun p => A.classMap T (Path.Homotopic.Quotient.mk h.toPath) p)
    (fun r => (m'.homologyMap khFunctor so r).hom) ht hint
  exact hne ((LinearMap.congr_fun (hsq p).symm x).trans
    (by rw [hF]; exact neg_one_smul R x))

end Lasagna.Theory

end
