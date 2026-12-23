import Canon.AlgebraicTopology.SimplicialSet.HomotopyPullback
import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.CategoryTheory.PEmpty
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Defs

universe u v

open CategoryTheory Limits Simplicial HomotopicalAlgebra MonoidalCategory

open scoped SSet.modelCategoryQuillen

namespace CategoryTheory.Groupoid

/-- Non-instance: the inclusion of the point into `B(ℤ/2)` (one object, automorphism group
`ℤ/2`) is not a fibration: the generator does not lift, since the point has only its identity.
Catalogue: ht-def-isofibration-2. -/
theorem not_isFibration_point_singleObj :
    ¬ IsFibration ((Functor.const (Discrete PUnit.{1})).obj
      (SingleObj.star (Multiplicative (ZMod 2)))) := by
  intro h
  obtain ⟨x', ψ, hx, e⟩ := h ⟨PUnit.unit⟩ (SingleObj.star _)
    (show SingleObj.star _ ⟶ SingleObj.star _ from Multiplicative.ofAdd (1 : ZMod 2))
  have e' : Multiplicative.ofAdd (1 : ZMod 2) = 1 := e.trans rfl
  exact absurd e' (by decide)

/-- Degenerate case: every functor to the terminal groupoid is a fibration (every groupoid is
fibrant, as the nerve of a groupoid is a Kan complex).
Catalogue: ht-def-isofibration-2. -/
theorem isFibration_star (G : Type u) [Groupoid.{v} G] : IsFibration (Functor.star G) := by
  rintro y ⟨⟨⟩⟩ φ
  exact ⟨y, 𝟙 y, rfl, rfl⟩

/-- Degenerate case: the functor from the empty groupoid to `B(ℤ/2)` is a fibration (the lifting
condition is vacuous; surjectivity on objects is not required).
Catalogue: ht-def-isofibration-2. -/
theorem isFibration_empty :
    IsFibration (Functor.empty.{0} (SingleObj (Multiplicative (ZMod 2)))) := by
  rintro ⟨⟨⟩⟩

end CategoryTheory.Groupoid

namespace SSet

/-- The empty simplicial set. -/
private def emptySSet : SSet.{u} := (Functor.const _).obj PEmpty.{u + 1}

/-- The map from the empty simplicial set. -/
private def emptyTo (Y : SSet.{u}) : emptySSet ⟶ Y where
  app _ := TypeCat.ofHom PEmpty.elim
  naturality _ _ _ := by ext x; exact PEmpty.elim x

/-- `∅ → Y` is a Kan fibration (every horn has a simplex, so no horn maps to `∅`). -/
private theorem fibration_emptyTo (Y : SSet.{u}) : fibrations SSet.{u} (emptyTo Y) := by
  rw [SSet.modelCategoryQuillen.fibrations_eq]
  intro _ _ i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨j⟩⟩ := hi
  obtain ⟨k, hk⟩ := exists_ne j
  exact ⟨fun {t _} _ => PEmpty.elim (t.app _ (horn.face j k hk))⟩

/-- The realization of the empty simplicial set is empty. -/
private noncomputable def realizationEmpty : |emptySSet.{u}| ⟶ TopCat.of PEmpty.{u + 1} :=
  (sSetTopAdj.homEquiv _ _).symm (emptyTo _)

/-- An isomorphism of Delta-generated spaces is a weak homotopy equivalence. -/
private theorem weakHomotopyEquivalences_of_isIso {A B : DeltaGenerated.{u}} (f : A ⟶ B)
    [IsIso f] : DeltaGenerated.weakHomotopyEquivalences f := by
  set g := inv f
  have gf : ∀ a, g.hom.hom (f.hom.hom a) = a := fun a =>
    congrArg (fun k : A ⟶ A => k.hom.hom a) (IsIso.hom_inv_id f)
  have fg : ∀ b, f.hom.hom (g.hom.hom b) = b := fun b =>
    congrArg (fun k : B ⟶ B => k.hom.hom b) (IsIso.inv_hom_id f)
  refine ⟨⟨fun a b h => ?_, fun b => ?_⟩, fun n x => ⟨fun a b h => ?_, fun b => ?_⟩⟩
  · induction a with | mk a => induction b with | mk b =>
    obtain ⟨γ⟩ := (Quotient.exact h : Joined (f.hom.hom a) (f.hom.hom b)).map g.hom.hom.continuous
    rw [gf, gf] at γ
    exact ZerothHomotopy.sound γ
  · induction b with | mk b => exact ⟨ZerothHomotopy.mk (g.hom.hom b), by
      show ZerothHomotopy.mk (f.hom.hom (g.hom.hom b)) = _; rw [fg]⟩
  · induction a using Quotient.inductionOn with | h p => induction b using Quotient.inductionOn with
    | h q =>
    obtain ⟨H⟩ := Quotient.exact h
    have H' := H.compContinuousMap g.hom.hom
    have ep : g.hom.hom.comp (f.hom.hom.comp p.1) = p.1 := ContinuousMap.ext fun _ => gf _
    have eq : g.hom.hom.comp (f.hom.hom.comp q.1) = q.1 := ContinuousMap.ext fun _ => gf _
    exact Quotient.sound ⟨ep ▸ eq ▸ H'⟩
  · induction b using Quotient.inductionOn with | h γ =>
    refine ⟨Quotient.mk _ ⟨g.hom.hom.comp γ.1, fun t ht => ?_⟩, ?_⟩
    · show g.hom.hom (γ.1 t) = x
      rw [γ.2 t ht, gf]
    · exact congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun _ => fg _))

/-- A strict pullback square of a Kan fibration `q : Z → W` along any `f : Y → W` is a
homotopy pullback square (the comparison map is the identity). An extra hypothesis
(one leg a weak equivalence) is not needed.
Catalogue: ht-def-homotopy-pullback-square-2. -/
theorem isHomotopyPullback_pullback {Y Z W : SSet.{u}} (f : Y ⟶ W) (q : Z ⟶ W)
    (hq : fibrations SSet.{u} q) :
    IsHomotopyPullback (pullback.snd f q) (pullback.fst f q) q f := by
  refine ⟨?_, hq, pullback.condition, ?_⟩
  · rw [SSet.modelCategoryQuillen.fibrations_eq] at hq ⊢
    exact MorphismProperty.pullback_fst _ _ hq
  · rw [pullback.lift_fst_snd]
    exact weakHomotopyEquivalences_of_isIso (TopCat.toDeltaGenerated.map (SSet.toTop.map (𝟙 _)))

/-- Non-instance: `∅ → ∗ ← ∗ → ∗` (with `∗ = 𝟙_ SSet`) is a commutative square of Kan
fibrations that is not a homotopy pullback: the comparison `∅ → ∗ ×_∗ ∗` misses the point.
Catalogue: ht-def-homotopy-pullback-square-2. -/
theorem not_isHomotopyPullback_empty :
    fibrations SSet.{u} (emptyTo (𝟙_ SSet.{u})) ∧
      ¬ IsHomotopyPullback (emptyTo (𝟙_ SSet.{u})) (emptyTo (𝟙_ SSet.{u})) (𝟙 (𝟙_ SSet.{u}))
        (𝟙 (𝟙_ SSet.{u})) := by
  refine ⟨fibration_emptyTo _, fun ⟨_, _, h, hw⟩ => ?_⟩
  have hw' : DeltaGenerated.weakHomotopyEquivalences
      (TopCat.toDeltaGenerated.map (SSet.toTop.map (pullback.lift _ _ h))) := hw
  let pt : |pullback (𝟙 (𝟙_ SSet.{u})) (𝟙 (𝟙_ SSet.{u}))| :=
    SSet.toTop.map (pullback.lift (𝟙 _) (𝟙 _) rfl) (SSet.toTopTensorUnitIso.inv PUnit.unit)
  obtain ⟨a, -⟩ := hw'.1.2 (ZerothHomotopy.mk
    ((Topology.WithGeneratedByTopology.equiv (X := fun n : ℕ => Fin n → ℝ)).symm pt))
  obtain ⟨x, -⟩ := ZerothHomotopy.mk_surjective a
  exact PEmpty.elim
    (realizationEmpty (Topology.WithGeneratedByTopology.equiv (X := fun n : ℕ => Fin n → ℝ) x))

end SSet
