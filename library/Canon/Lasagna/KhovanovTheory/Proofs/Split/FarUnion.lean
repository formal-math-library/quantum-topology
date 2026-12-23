/-
Cobordisms beside far records.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Split.Commutes
import Canon.Lasagna.KhovanovTheory.Proofs.Split.Induction
import Canon.Lasagna.KhovanovTheory.Proofs.Split.PlanarValue
import Canon.Lasagna.KhovanovTheory.Proofs.Split.ShownCylinder
import Canon.Lemmas.Knot.Beside.Union

/-!
# Cobordisms beside far records

The value of a cobordism and that of the cobordism beside a record far to the right commute with
the products, whatever unions read the records side by side.

## Main results

* `Lasagna.DrawnRecord.productCommutes_change`: two unions of the same records;
* `Lasagna.DrawnRecord.exists_productCommutes_far`.
-/

noncomputable section

open CategoryTheory BarNatan
open scoped Manifold TensorProduct

namespace Lasagna.DrawnRecord

variable (so : StateOrders) (k : Type) [CommRing k] [Module.Flat ℤ k] {X X' Y : DrawnRecord}
  {W W' : OrientedTangleDiagram []}

/-- Isotopic cobordisms have one value. -/
theorem value_eq_of_isotopicB {S T : Knot.LinkCobordism X.link X'.link} (h : S.IsotopicB T) :
    value so X X' S = value so X X' T :=
  ((isIntegralValue_value so T).of_isotopicB h).eq (isIntegralValue_value so S) |>.symm

/-- **Two unions of the same records** have one product. -/
theorem productCommutes_change (u : X.diagram.Union Y.diagram W)
    (v : X.diagram.Union Y.diagram W') (h : X.IsLeftOf Y) :
    ProductCommutes so k u v (fun _ => LinearMap.id) (fun _ => LinearMap.id)
      (value so (X.beside Y u h) (X.beside Y v h)
        (Knot.LinkCobordism.cylinder (X.beside Y u h).link)) := by
  have := productCommutes_of_shown so k u v h h (isShownBy_cylinder X)
    (isShownBy_cylinder_beside u v h)
    (fun a a' t t' ht => u.relabelEntry_state_of_not v fun hc => ht (funext fun c => (hc.2 c).symm))
    (fun a a' t z hz => u.relabelEntry_still v X.diagram.isRelabelling_id a a' t z hz)
  intro p q n hn x y
  refine (this p q n hn x y).trans ?_
  rw [value_cylinder]

/-- The value of a stack beside a record is the composite of the values beside it. -/
theorem value_beside_stack {X'' : DrawnRecord} {W'' : OrientedTangleDiagram []}
    {S : Knot.LinkCobordism X.link X'.link} {T : Knot.LinkCobordism X'.link X''.link}
    (u : X.diagram.Union Y.diagram W) (v : X'.diagram.Union Y.diagram W')
    (u' : X''.diagram.Union Y.diagram W'') (h : X.IsLeftOf Y) (hm : X'.IsLeftOf Y)
    (h' : X''.IsLeftOf Y) (hS : S.AvoidsLink Y.link) (hT : T.AvoidsLink Y.link) :
    value so (X.beside Y u h) (X''.beside Y u' h') ((S.stack T).beside Y.link (hS.stack hT)) =
      fun r => value so (X'.beside Y v hm) (X''.beside Y u' h') (T.beside Y.link hT) r ∘ₗ
        value so (X.beside Y u h) (X'.beside Y v hm) (S.beside Y.link hS) r :=
  funext fun r => (congrFun (value_eq_of_isotopicB so
    (Knot.LinkCobordism.beside_stack_isotopicB hS hT)) r).trans
      (value_stack so (X := X.beside Y u h) (Y := X'.beside Y v hm) (Z := X''.beside Y u' h')
        (S.beside Y.link hS) (T.beside Y.link hT) r)

/-- Beside records far to the right a cobordism commutes with the products. -/
private def CommutesFar (X X' : DrawnRecord) (S : Knot.LinkCobordism X.link X'.link) : Prop :=
  ∃ b, ∀ Y : DrawnRecord, Y.IsFarRight b → ∀ {W W' : OrientedTangleDiagram []}
    (u : X.diagram.Union Y.diagram W) (u' : X'.diagram.Union Y.diagram W') (h : X.IsLeftOf Y)
    (h' : X'.IsLeftOf Y) (hav : S.AvoidsLink Y.link),
    ProductCommutes so k u u' (value so X X' S) (fun _ => LinearMap.id)
      (value so (X.beside Y u h) (X'.beside Y u' h') (S.beside Y.link hav))

private theorem commutesFar_step {σ : MovieStep X.diagram X'.diagram}
    {E : Knot.LinkCobordism X.link X'.link} (hσ : σ.toKnot.IsShownBy X.frame X'.frame E) :
    CommutesFar so k X X' E := by
  obtain ⟨A, hA, hAE⟩ := hσ.exists_beside
  obtain ⟨b, hb⟩ := exists_isFarRight_notMem hA
  refine ⟨b, fun Y hY W W' u u' h h' hav => ?_⟩
  obtain ⟨Z, Z', τ, v, v', hτ, hne, heq⟩ := exists_union_step σ Y.diagram
  obtain ⟨hF, hG, hE, hshow⟩ := hAE v.toCodeUnion v'.toCodeUnion Y.frame (hb Y hY)
  rw [← hτ] at hshow
  have hmid : ProductCommutes so k v v' (value so X X' E) (fun _ => LinearMap.id)
      (value so (X.beside Y v h) (X'.beside Y v' h') (E.beside Y.link hav)) :=
    productCommutes_of_shown so k v v' h h' hσ hshow hne heq
  have hall := ((productCommutes_change so k v' u' h').comp hmid).comp
    (productCommutes_change so k u v h)
  intro p q n hn x y
  refine Eq.trans ?_ (hall p q n hn x y)
  refine congrArg (fun g : khTotal so W n →ₗ[ℤ] khTotal so W' n => g.baseChange k _) ?_
  have e₁ := value_stack so (Y := X.beside Y v h) (Z := X'.beside Y v' h')
    (Knot.LinkCobordism.cylinder (X.beside Y u h).link) (E.beside Y.link hav) n
  have e₂ := value_stack so (Y := X'.beside Y v' h') (Z := X'.beside Y u' h')
    ((Knot.LinkCobordism.cylinder (X.beside Y u h).link).stack (E.beside Y.link hav))
    (Knot.LinkCobordism.cylinder (X'.beside Y v' h').link) n
  refine Eq.trans ?_ (e₂.trans (congrArg (_ ∘ₗ ·) e₁))
  refine congrFun (value_eq_of_isotopicB so ?_) n
  exact (Knot.LinkCobordism.isotopic_cylinder_stack _).followedBy
    (Knot.LinkCobordism.isotopic_stack_cylinder _)

/-- **A cobordism beside a record far to the right commutes with the products.** -/
theorem exists_productCommutes_far (X X' : DrawnRecord)
    (S : Knot.LinkCobordism X.link X'.link) :
    ∃ b, ∀ Y : DrawnRecord, Y.IsFarRight b → ∀ {W W' : OrientedTangleDiagram []}
      (u : X.diagram.Union Y.diagram W) (u' : X'.diagram.Union Y.diagram W') (h : X.IsLeftOf Y)
      (h' : X'.IsLeftOf Y) (hav : S.AvoidsLink Y.link),
      ProductCommutes so k u u' (value so X X' S) (fun _ => LinearMap.id)
        (value so (X.beside Y u h) (X'.beside Y u' h') (S.beside Y.link hav)) := by
  refine cobordism_induction (P := CommutesFar so k)
    (fun X => commutesFar_step so k (isShownBy_cylinder X))
    (fun σ E hE => commutesFar_step so k hE) ?_ ?_ X X' S
  · rintro X₀ X₁ X₂ S T ⟨b₁, h₁⟩ ⟨b₂, h₂⟩
    obtain ⟨b₃, h₃⟩ := X₁.exists_isFarRight_isLeftOf
    obtain ⟨b₄, h₄⟩ := exists_isFarRight_avoidsLink S
    obtain ⟨b₅, h₅⟩ := exists_isFarRight_avoidsLink T
    refine ⟨max b₁ (max b₂ (max b₃ (max b₄ b₅))), fun Y hY W W' u u' h h' hav => ?_⟩
    obtain ⟨hY₁, hY₂, hY₃, hY₄, hY₅⟩ : Y.IsFarRight b₁ ∧ Y.IsFarRight b₂ ∧ Y.IsFarRight b₃ ∧
        Y.IsFarRight b₄ ∧ Y.IsFarRight b₅ := by
      refine ⟨hY.mono ?_, hY.mono ?_, hY.mono ?_, hY.mono ?_, hY.mono ?_⟩ <;> simp
    obtain ⟨V, ⟨v⟩⟩ := OrientedTangleDiagram.exists_union X₁.diagram Y.diagram
    have hS := h₁ Y hY₁ u v h (h₃ Y hY₃) (h₄ Y hY₄)
    have hT := h₂ Y hY₂ v u' (h₃ Y hY₃) h' (h₅ Y hY₅)
    have hst := value_beside_stack so u v u' h (h₃ Y hY₃) h' (h₄ Y hY₄) (h₅ Y hY₅)
    intro p q n hn x y
    rw [hst, value_stack]
    exact hT.comp hS p q n hn x y
  · rintro X₀ X₁ S S' hSS' ⟨b₁, h₁⟩
    obtain ⟨B, hB, hBS⟩ := hSS'.exists_beside
    obtain ⟨b₂, h₂⟩ := exists_isFarRight_disjoint hB
    obtain ⟨b₃, h₃⟩ := exists_isFarRight_avoidsLink S
    refine ⟨max b₁ (max b₂ b₃), fun Y hY W W' u u' h h' hav => ?_⟩
    have hY₁ : Y.IsFarRight b₁ := hY.mono (by simp)
    have hY₂ : Y.IsFarRight b₂ := hY.mono (by simp)
    have hav' := h₃ Y (hY.mono (by simp))
    rw [← value_eq_of_isotopicB so hSS', ← value_eq_of_isotopicB (X := X₀.beside Y u h)
      (X' := X₁.beside Y u' h') so (hBS Y.link hav' hav (h₂ Y hY₂))]
    exact h₁ Y hY₁ u u' h h' hav'

end Lasagna.DrawnRecord

end
