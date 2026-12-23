/-
The 3-morphisms of a defect theory as a limit and a colimit.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.Presentations
import Canon.Lemmas.DefectTQFT.Gray.SphereTransition

/-!
# The 3-morphisms are a limit and a colimit

The spheres that represent a pair of parallel 2-morphisms and the cylinders between them form a
system of isomorphic vector spaces.  The space of 3-morphisms is its limit and its colimit, and
isomorphic to each member.

## Main results

* `DefectTQFT.threeMorphisms.existsUnique_lift`, `DefectTQFT.threeMorphisms.existsUnique_desc`: the
  universal properties.
* `DefectTQFT.threeMorphisms.bijective_apply`: the isomorphisms.
-/

noncomputable section

open CategoryTheory

namespace DefectTQFT.threeMorphisms

universe v u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {a b : A.data.D3} {f g : SurfaceWord A.data a b} {X X' : StepSequence G f g}
  {k : Type v} [Field k] {Z : DefectObj D ⥤ ModuleCat.{v} k} [Z.Braided]

/-- The space of 3-morphisms is isomorphic to the value of the theory on every representing
sphere. -/
theorem bijective_apply (r : SphereDiagram glyph X X') :
    Function.Bijective fun φ : threeMorphisms glyph Z X X' => φ.1 r := by
  refine ⟨fun φ ψ h => Subtype.ext (funext fun r' => ?_), fun v => ⟨extend r v, ?_⟩⟩
  · rw [← φ.2 r r' _ (r.isTransition_transition r'), ← ψ.2 r r' _ (r.isTransition_transition r')]
    exact congrArg (Z.map (r.transition r')) h
  · change Z.map (r.transition r) v = v
    rw [← r.isTransition_id.eq_transition, CategoryTheory.Functor.map_id]
    rfl

variable {V : Type*} [AddCommGroup V] [Module k V]

/-- **The space of 3-morphisms is the limit** of the values `Z(S)` of the theory on the representing
spheres `S` along the values of the cylinders between them: linear maps `F S : V → Z(S)` that the
cylinders carry to one another are the components of exactly one linear map to it. -/
theorem existsUnique_lift (F : ∀ r : SphereDiagram glyph X X', V →ₗ[k] Z.obj r.obj)
    (hF : ∀ r r' t, r.IsTransition r' t → ∀ v, Z.map t (F r v) = F r' v) :
    ∃! Φ : V →ₗ[k] threeMorphisms glyph Z X X', ∀ v r, (Φ v).1 r = F r v :=
  ⟨(LinearMap.pi F).codRestrict _ fun v r r' t ht => hF r r' t ht v, fun _ _ => rfl,
    fun _ h => LinearMap.ext fun v => Subtype.ext (funext fun r => h v r)⟩

/-- **The space of 3-morphisms is also the colimit** of these values: linear maps `F S : Z(S) → V`
that respect the cylinders come from exactly one linear map on it. -/
theorem existsUnique_desc (hglyph : glyph.IsLineOrFold)
    (F : ∀ r : SphereDiagram glyph X X', Z.obj r.obj →ₗ[k] V)
    (hF : ∀ r r' t, r.IsTransition r' t → ∀ v, F r' (Z.map t v) = F r v) :
    ∃! Φ : threeMorphisms glyph Z X X' →ₗ[k] V, ∀ φ r, Φ φ = F r (φ.1 r) := by
  obtain ⟨P⟩ := nonempty_presentation hglyph
  let r : SphereDiagram glyph X X' := ⟨P.sphere X X', P.sphereChart X X', hglyph⟩
  refine ⟨(F r).comp ((LinearMap.proj r).comp (threeMorphisms glyph Z X X').subtype),
    fun φ r' => ?_, fun Φ h => LinearMap.ext fun φ => h φ r⟩
  exact (hF r r' _ (r.isTransition_transition r') _).symm.trans
    (congrArg (F r') (φ.2 r r' _ (r.isTransition_transition r')))

end DefectTQFT.threeMorphisms

end
