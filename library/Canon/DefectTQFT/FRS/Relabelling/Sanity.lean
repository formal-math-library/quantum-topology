/-
Tests of world sheets with other fields.
-/
import Canon.DefectTQFT.FRS.Relabelling
import Canon.DefectTQFT.FRS.Witnesses.DiscDouble
import Canon.Lemmas.DefectTQFT.FRS.FlatSheets
import Canon.Lemmas.DefectTQFT.FRS.RoundSheets

/-!
# Tests of world sheets with other fields

* Real examples: the sphere with zero fields becomes the sphere with the fields `φ`, the disc with
  zero fields the disc with the fields `ψ`; a double of the disc with one bulk and two boundary
  fields stays the round sphere with its four marks.
* What fails: when `φ ≠ 0` the sphere with zero fields is not fixed.
* The same fields give back the sheet and its double, a second change supersedes the first, and
  the points and objects do not move.
-/

noncomputable section

universe w v u

namespace DefectTQFT.FRS.RelabellingTest

open CategoryTheory MonoidalCategory MonObj RoundSheets FlatDisc RoundSphere BordismB

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A]

section

variable (X : WorldSheet k A) (F G : ∀ c, bulkFields k A (X.bulkLeft c) (X.bulkRight c))
  (F' G' : ∀ c, boundaryFields k (X.bdrySource c) (X.bdryTarget c) (X.bdryColour c))

/-- The own fields give back the sheet. -/
theorem withFields_self :
    X.withFields (fun c => ⟨X.bulkField c, X.bulkField_mem c⟩)
      (fun c => ⟨X.bdryField c, X.bdryField_mem c⟩) = X :=
  rfl

/-- A second change supersedes the first. -/
theorem withFields_withFields : (X.withFields F F').withFields G G' = X.withFields G G' :=
  rfl

/-- Each insertion gets the field assigned to it, at the point where it was. -/
theorem withFields_values :
    (∀ c, Arrow.mk ((X.withFields F F').bulkField c) = Arrow.mk (F c).1 ∧
      (X.withFields F F').bulkPt c = X.bulkPt c) ∧
    ∀ c, Arrow.mk ((X.withFields F F').bdryField c) = Arrow.mk (F' c).1 ∧
      (X.withFields F F').bdryPt c = X.bdryPt c :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

variable (D : Double X)

/-- The double of a sheet with other fields is the same decorated surface in the same place. -/
theorem withFields_double :
    (D.withFields F F').surface = D.surface ∧ (D.withFields F F').height = D.height ∧
      ∀ s, (D.withFields F F').incl s = D.incl s :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- The double with other fields is the one double of the sheet with these fields that has the
height, surface and embedding of `D`. -/
theorem eq_withFields_double (D' : Double (X.withFields F F')) (hh : D'.height = D.height)
    (hs : D'.surface = D.surface) (hi : HEq D'.incl D.incl) : D' = D.withFields F F' := by
  cases D'
  cases D
  cases hh
  cases hs
  cases hi
  rfl

/-- The own fields give back the double. -/
theorem withFields_double_self :
    D.withFields (fun c => ⟨X.bulkField c, X.bulkField_mem c⟩)
      (fun c => ⟨X.bdryField c, X.bdryField_mem c⟩) = D :=
  rfl

end

section

variable {l r : Bool → C} (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A)
  (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b))

/-- Real example: from zero fields at the poles to the fields `φ`. -/
theorem withFields_spherePair :
    (spherePair (k := k) (fun b => (0 : (l b ⊗ A) ⊗ r b ⟶ A))
      fun _ => zero_mem _).withFields (fun b => ⟨φ b, hφ b⟩) (fun b => b.elim) =
        spherePair φ hφ := by
  simp only [WorldSheet.withFields, spherePair]
  congr 1
  all_goals funext b
  exact b.elim

/-- What fails: a change to a non-zero field is seen. -/
theorem withFields_spherePair_ne (hne : φ true ≠ 0) :
    (spherePair (k := k) (fun b => (0 : (l b ⊗ A) ⊗ r b ⟶ A))
      fun _ => zero_mem _).withFields (fun b => ⟨φ b, hφ b⟩) (fun b => b.elim) ≠
        spherePair (fun b => (0 : (l b ⊗ A) ⊗ r b ⟶ A)) fun _ => zero_mem _ := by
  intro h
  rw [withFields_spherePair φ hφ] at h
  have h' : (spherePair φ hφ).bulkField ≍
      (spherePair (fun b => (0 : (l b ⊗ A) ⊗ r b ⟶ A)) fun _ => zero_mem _).bulkField :=
    congr_arg_heq WorldSheet.bulkField h
  exact hne (congrFun (eq_of_heq h') true)

/-- Real example, the source's `S(i, j, φ⁺, φ⁻)`: the double of the sphere with two bulk insertions,
its fields changed, stays two spheres, the copy with the marks `l b` and the copy with the marks
`r b`, four marks in all. -/
theorem withFields_sphereDouble (φ' : ∀ b, bulkFields k A (l b) (r b)) :
    let D := (sphereDouble φ hφ).withFields φ' (fun b => b.elim)
    D.surface = doubleSurface l r ∧ D.surface.marks.ncard = 4 ∧
      ∀ b, ((spherePair φ hφ).withFields φ' (fun b => b.elim)).bulkField b = (φ' b).1 := by
  refine ⟨rfl, ?_, fun b => rfl⟩
  show (DGGPR.MarkedPoint.inl '' Set.range (poleMark false l) ∪
    DGGPR.MarkedPoint.inr '' Set.range (poleMark false r)).ncard = 4
  have hpt : ∀ (c : Bool → C) (b b' : Bool), (poleMark false c b).pt = (poleMark false c b').pt →
      b = b' := fun c b b' h =>
    (polarCap_injective (inHemisphere_pole b) (inHemisphere_pole b') h).1
  have hinj : Function.Injective (Sum.elim (fun b => DGGPR.MarkedPoint.inl (S' := ClosedOrientedManifold.sphere 2) (poleMark false l b))
      fun b => DGGPR.MarkedPoint.inr (poleMark false r b)) := by
    rintro (b | b) (b' | b') h <;> have hp := congrArg DGGPR.MarkedPoint.pt h
    · exact congrArg Sum.inl (hpt l b b' (Sum.inl_injective hp))
    · exact absurd hp (by rintro ⟨⟩)
    · exact absurd hp (by rintro ⟨⟩)
    · exact congrArg Sum.inr (hpt r b b' (Sum.inr_injective hp))
  rw [← Set.range_comp, ← Set.range_comp]
  have := Set.Sum.elim_range (fun b => DGGPR.MarkedPoint.inl (S' := ClosedOrientedManifold.sphere 2) (poleMark false l b))
    (fun b => DGGPR.MarkedPoint.inr (S := ClosedOrientedManifold.sphere 2) (poleMark false r b))
  rw [Function.comp_def, Function.comp_def, ← this, ← Nat.card_coe_set_eq,
    Nat.card_range_of_injective hinj]
  simp

end

section

variable (ms : Bool → Mod C A) {c : Bool → C} (ψ : ∀ b, (ms b).X ⊗ c b ⟶ (ms (!b)).X)
  (hψ : ∀ b, ψ b ∈ boundaryFields k (ms b) (ms (!b)) (c b))

/-- Real example: from zero fields at the ends to the fields `ψ`. -/
theorem withFields_discPair :
    (discPair (k := k) ms (fun b => (0 : (ms b).X ⊗ c b ⟶ (ms (!b)).X))
      fun _ => zero_mem _).withFields (fun b => b.elim) (fun b => ⟨ψ b, hψ b⟩) =
        discPair ms ψ hψ := by
  simp only [WorldSheet.withFields, discPair]
  congr 1
  all_goals funext b
  exact b.elim

end

section

open DiscWitness

variable (U V : C) (φ φ₁ : bulkFields k A U V) (M N : Mod C A) (W W' : C)
  (ψ : boundaryFields k M N W) (ψ' : boundaryFields k N M W')
  (F : ∀ c, boundaryFields k ((disc U V φ M N W W' ψ ψ').bdrySource c)
    ((disc U V φ M N W W' ψ ψ').bdryTarget c) ((disc U V φ M N W W' ψ ψ').bdryColour c))

/-- Real example: the double of the disc, with the bulk field changed to `φ₁` and the boundary
fields to `F`, is the round sphere with the marks `U` above and `V` below the centre and `W`, `W'`
on the equator, four in all. -/
theorem withFields_discDouble :
    let D := (discDouble U V φ M N W W' ψ ψ').withFields (fun _ => φ₁) F
    D.surface = discSurface (discColour U V W W') ∧ D.surface.marks.ncard = 4 ∧
      ((disc U V φ M N W W' ψ ψ').withFields (fun _ => φ₁) F).bulkField () = φ₁.1 ∧
      discColour U V W W' (.inl true) = U ∧ discColour U V W W' (.inr true) = W := by
  refine ⟨rfl, ?_, rfl, rfl, rfl⟩
  show (Set.range (discMark (discColour U V W W'))).ncard = 4
  rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective fun a b h =>
    discMark_pt_injective _ (congrArg DGGPR.MarkedPoint.pt h)]
  simp

end

end DefectTQFT.FRS.RelabellingTest

end
