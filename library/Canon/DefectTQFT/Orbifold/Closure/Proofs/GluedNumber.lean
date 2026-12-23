/-
The number of a state sum from a glued system on the bordism.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.Assembly
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Closings.FilledClosing
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.RelativeIndependence

/-!
# State sums and glued systems

A glued system whose free faces are the triangles of the ends gives the value of a state sum
between the halved surfaces.  Closed by the filling of a list, it gives the number of the state sum
as the factor of the system times the number of a closed bordism with one graph.

## Main results

* `FieldTheoryResults.Orbifold.IsStateSum.eq_glued`: the value of the state sum.
* `FieldTheoryResults.Orbifold.exists_halfGraph`: graphs of fillings with halved vectors.
* `FieldTheoryResults.Orbifold.number_conj`: numbers in other coordinates.
* `FieldTheoryResults.Orbifold.IsStateSum.number_glued`: the number of the state sum.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR DefectTQFT DefectTQFT.TetraSystem Set
open Function TensorCat DefectTQFT.MappingCylinder
open scoped Manifold ContDiff

noncomputable section

universe v u w

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  {D : SpecialOrbifoldDatum k θ} {Z : RTTheory k θ r} {V : StateValues D Z}

/-- **The value of a state sum is that of a glued system** whose free faces are the triangles of
the ends in the reversed orders. -/
theorem IsStateSum.eq_glued (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (hV : IsStateSum D Z V)
    {Θ : ∀ (S : BordismB.ExtendedSurface) (τ : OrderedTriangulation S.surface),
      Z.obj (halfDualSurface D S τ) ≅ Z.obj (D.dualSurface S τ)} (hΘ : ReadsSystem Θ)
    {S S' : BordismB.ExtendedSurface} (W : ExtendedBordismB S S')
    (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface)
    {T : TetraSystem W.toBordismB.carrier ((𝓡∂ (2 + 1)).boundary W.toBordismB.carrier)}
    {g : Z.obj (halfDualSurface D S τ) ⟶ Z.obj (halfDualSurface D S' τ')}
    (h : IsGluedValue (S := halfDualSurface D S τ) (S' := halfDualSurface D S' τ')
      (V := W.toBordismB) D Z W.weight T g)
    (hends : freeFaces T = endFaces W.toBordismB (reversedEnd τ) (reversedEnd τ')) :
    V W τ τ' = (Θ S τ).inv ≫ g ≫ (Θ S' τ').hom := by
  obtain ⟨t, -⟩ := exists_bordismTriangulation W.toBordismB τ τ'
  obtain ⟨G, hG⟩ := Dual.exists_isDualGraph D t
  have hfree : IsWeightFree D Z := isWeightFree hθ hr Z D
  have e := stateSet_subsingleton hfree (smul_map_mem_stateSet hΘ W t G hG fun _ _ => PUnit.unit)
    (mem_stateSet_reversed_of_glued (hθ := hθ) hr hfree (hasWeightedPillow D hθ.1.2)
      (hasWeightedBall_zeroOne D hθ.1.2) (hasWeightedBall_oneFour D hθ.1.2)
      (hasWeightedBall_threeFour D hθ.1.2) W τ τ' t h hends)
  rw [← hV.eq_value W τ τ' t G hG, ← e]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

variable {I : Type w} {A : I → BordismB.ExtendedSurface}
  {N : ∀ a, ExtendedBordismB BordismB.ExtendedSurface.empty (A a)}
  {l : FreeMagma (Option I)}
  {W : ExtendedBordismB (listSurface A l) BordismB.ExtendedSurface.empty}
  {X : ExtendedBordismB BordismB.ExtendedSurface.empty BordismB.ExtendedSurface.empty}
  {j₁ : (listFilling N l).toBordismB.carrier → X.toBordismB.carrier}
  {j₂ : W.toBordismB.carrier → X.toBordismB.carrier}
  {ρ : OrderedTriangulation (listSurface A l).surface}

omit [IsAlgClosed k] in
/-- **A graph in a filling to the dual surface has a copy to the halved surface** with the same
figure and support. -/
theorem exists_halfGraph (G : CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (listSurface A l) ρ) (listFilling N l).toBordismB) :
    ∃ G' : CobordismGraph (S := DecoratedSurface.empty)
        (S' := halfDualSurface D (listSurface A l) ρ) (listFilling N l).toBordismB,
      G'.figure = G.figure ∧ G'.support = G.support :=
  let M : DecoratedCobordism DecoratedSurface.empty (D.dualSurface (listSurface A l) ρ) :=
    ⟨_, G, (listFilling N l).weight⟩
  have h := (sameRays_halfDualSurface D (listSurface A l) ρ).symm
  have hf := (halfDualSurface D (listSurface A l) ρ).finite_marks
  have hi := (halfDualSurface D (listSurface A l) ρ).injOn_pt
  ⟨(reframeOut M hf hi h).graph, figure_reframeOut M hf hi h, support_reframeOut M hf hi h⟩

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Composites into and out of a line give one number in all coordinates of its middle lines. -/
theorem number_conj {P E E' R R' : ModuleCat.{v} k} (u : 𝟙_ (ModuleCat.{v} k) ≅ P) (p : P ≅ E)
    (p' : P ≅ E') (φ : E' ≅ E) (ψ : R' ≅ R) {x : P ⟶ R} {y : P ⟶ R'} {d : E ⟶ R} {h : E' ⟶ R'}
    (hx : x = p.hom ≫ d) (hy : y = p'.hom ≫ h) (hd : d = φ.inv ≫ h ≫ ψ.hom) (z : R' ⟶ E')
    (c : k) :
    u.hom ≫ x ≫ (ψ.inv ≫ (c • z) ≫ φ.hom) ≫ p.inv ≫ u.inv =
      c • (u.hom ≫ y ≫ z ≫ p'.inv ≫ u.inv) := by
  subst hx hy hd
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Linear.smul_comp, Linear.comp_smul]
  congr 1
  -- endomorphisms of the line commute
  have hcomm : ∀ f g : 𝟙_ (ModuleCat.{v} k) ⟶ 𝟙_ (ModuleCat.{v} k), f ≫ g = g ≫ f := fun f g => by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    have hf := g.hom.map_smul (f.hom (1 : k)) (1 : k)
    have hg := f.hom.map_smul (g.hom (1 : k)) (1 : k)
    simp only [smul_eq_mul, mul_one] at hf hg
    exact hf.trans ((mul_comm _ _).trans hg.symm)
  let a := u.hom ≫ p.hom ≫ φ.inv ≫ p'.inv ≫ u.inv
  let b := u.hom ≫ p'.hom ≫ φ.hom ≫ p.inv ≫ u.inv
  let f := u.hom ≫ p'.hom ≫ h ≫ z ≫ p'.inv ≫ u.inv
  calc _ = (a ≫ f) ≫ b := by simp [a, b, f]
    _ = (f ≫ a) ≫ b := congrArg (· ≫ b) (hcomm a f)
    _ = _ := by simp [a, b, f]

/-- **The number of a state sum at the vector of a filling** is the factor of a glued system times
the number of the closed bordism with the union of the graphs in the filling and in the bordism. -/
theorem IsStateSum.number_glued (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (hfig : HasFigures D Z) (hV : IsStateSum D Z V)
    (hj : (listFilling N l).IsGluing W X j₁ j₂)
    {τ : OrderedTriangulation BordismB.ExtendedSurface.empty.surface}
    (hτ : DecoratedSurface.empty = D.dualSurface BordismB.ExtendedSurface.empty τ)
    {T : TetraSystem W.toBordismB.carrier ((𝓡∂ (2 + 1)).boundary W.toBordismB.carrier)}
    (G₀ : CobordismGraph (S := halfDualSurface D (listSurface A l) ρ)
      (S' := halfDualSurface D BordismB.ExtendedSurface.empty τ) W.toBordismB)
    (h : IsGluedValue (S := halfDualSurface D (listSurface A l) ρ)
      (S' := halfDualSurface D BordismB.ExtendedSurface.empty τ) (V := W.toBordismB) D Z W.weight T
      (systemFactor D T • Z.map (⟨W.toBordismB, G₀, W.weight⟩ :
        DecoratedCobordism (halfDualSurface D (listSurface A l) ρ)
          (halfDualSurface D BordismB.ExtendedSurface.empty τ))))
    (hends : freeFaces T = endFaces W.toBordismB (reversedEnd ρ) (reversedEnd τ))
    (G : CobordismGraph (S := DecoratedSurface.empty) (S' := D.dualSurface (listSurface A l) ρ)
      (listFilling N l).toBordismB)
    (G' : CobordismGraph (S := DecoratedSurface.empty)
      (S' := halfDualSurface D (listSurface A l) ρ) (listFilling N l).toBordismB)
    (hG : G.figure = G'.figure)
    (T' : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := DecoratedSurface.empty) X.toBordismB)
    (hs : T'.support = j₁ '' G'.support ∪ j₂ '' G₀.support)
    (h₁ : {z ∈ T'.figure.1 | z.1 ∉ range (j₁ ∘ (listFilling N l).toBordismB.outEnd)} =
        (G'.figure.map j₁).1 ∪ (G₀.figure.map j₂).1)
    (h₂ : T'.figure.2 = (G'.figure.map j₁).2 ∪ (G₀.figure.map j₂).2) :
    (eqToHom (congrArg Z.obj hτ.symm) ≫ Z.unit.inv).hom ((V W ρ τ).hom
        (fillingVector Z.map Z.unit ⟨_, G, (listFilling N l).weight⟩)) =
      systemFactor D T * closedValue Z.map Z.unit ⟨_, T', X.weight⟩ := by
  obtain ⟨Θ, hΘ⟩ := exists_halfSurfaceIso D Z
  have hread : ReadsSystem Θ := fun W τ τ' t G hG => by
    obtain ⟨n, G₁, hn, he, hg⟩ := hfig W τ τ' t G hG
    exact ⟨n, _, hn, hg, hΘ W.toBordismB τ τ' G G₁ W.weight he⟩
  have hτ' : DecoratedSurface.empty = halfDualSurface D BordismB.ExtendedSurface.empty τ :=
    by
    have h := marks_eq_empty_of_empty (halfDualSurface D BordismB.ExtendedSurface.empty τ).marks
    simp only [halfDualSurface, DecoratedSurface.empty] at h ⊢
    congr
    exact h.symm
  let Gd := copyMarks (fn := (D.dualSurface BordismB.ExtendedSurface.empty τ).finite_marks)
    (jn := (D.dualSurface BordismB.ExtendedSurface.empty τ).injOn_pt)
    (fn' := (D.dualSurface (listSurface A l) ρ).finite_marks)
    (jn' := (D.dualSurface (listSurface A l) ρ).injOn_pt) G
    (marks_eq_empty_of_empty _).symm rfl
  let Gh := copyMarks (fn := (halfDualSurface D BordismB.ExtendedSurface.empty τ).finite_marks)
    (jn := (halfDualSurface D BordismB.ExtendedSurface.empty τ).injOn_pt)
    (fn' := (halfDualSurface D (listSurface A l) ρ).finite_marks)
    (jn' := (halfDualSurface D (listSurface A l) ρ).injOn_pt) G'
    (marks_eq_empty_of_empty _).symm rfl
  have hΘf := hΘ (listFilling N l).toBordismB τ ρ Gd Gh (listFilling N l).weight hG
  have ed := (Category.comp_id _).symm.trans
    (map_copyMarks Z G (marks_eq_empty_of_empty _).symm rfl hτ rfl (listFilling N l).weight)
  have eh := (Category.comp_id _).symm.trans
    (map_copyMarks Z G' (marks_eq_empty_of_empty _).symm rfl hτ' rfl (listFilling N l).weight)
  rw [closedValue_eq_map Z hj G' G₀ hτ' T' hs h₁ h₂,
    hV.eq_glued hθ hr hread W ρ τ h hends]
  have key := number_conj Z.unit (eqToIso (congrArg Z.obj hτ)) (eqToIso (congrArg Z.obj hτ'))
    (Θ _ τ) (Θ _ ρ) ed eh hΘf (Z.map (⟨W.toBordismB, G₀, W.weight⟩ :
      DecoratedCobordism (halfDualSurface D (listSurface A l) ρ)
        (halfDualSurface D BordismB.ExtendedSurface.empty τ))) (systemFactor D T)
  exact congrArg (fun f => (ModuleCat.Hom.hom f) (1 : k)) key

end FieldTheoryResults.Orbifold

end
