/-
The endomorphisms of the unit object of `C_A` for a simple datum.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.UnitObject

/-!
# The unit of `C_A` of a simple datum has only scalar endomorphisms

* `DefectTQFT.SpecialOrbifoldDatum.IsSimple.bijective_algebraMap_unitObject`: the endomorphisms
  of the unit object are the scalars.
* `DefectTQFT.SpecialOrbifoldDatum.IsSimple.bijective_algebraMap_of_iso`: so are those of an
  object isomorphic to it.
-/

universe w v u

noncomputable section

namespace DefectTQFT.SpecialOrbifoldDatum

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

/-- A central element that passes the crossing of the unit acts on `T` from the left as through
both sheets. -/
theorem actRightBy_eq_actLeftBy_of_unitTau {g : D.A ⟶ D.A} (hg : IsCentralEnd g) {i : Fin 2}
    (h : g ▷ D.T ≫ D.unitTau i = D.unitTau i ≫ D.T ◁ g) :
    actRightBy (D.actAt i) g = actLeftBy D.bimodule.actLeft g := by
  have hb : actRightBy (D.actAt i) g ▷ D.A ≫ D.actAt i =
      D.actAt i ≫ actRightBy (D.actAt i) g :=
    whiskerRight_actRightBy (D.actAt_mul i) hg.mul_left hg.mul_right
  have key : actLeftBy D.bimodule.actLeft g ≫ D.unitWeight i =
      D.unitWeight i ≫ actRightBy (D.actAt i) g := by
    have h' := congrArg (fun g => (λ_ D.T).inv ≫ η[D.A] ▷ D.T ≫ g) h
    simp only [unitTau_eq, Category.assoc] at h'
    rw [← coRight_actRightBy D i hg, ← coRight_natural hb,
      reassoc_of% D.bimodule.one_actLeft, Iso.inv_hom_id_assoc] at h'
    have h'' := congrArg (fun g => g ≫ D.actAt i) h'
    simp only [Category.assoc, coRight_act D.comul_mul (D.actAt_one i) (D.actAt_mul i),
      Category.comp_id] at h''
    rw [← h'']
    simp [actLeftBy]
  rw [actLeftBy_naturality (D.actLeft_unitWeight i) g] at key
  have hW : D.unitWeight i = (D.sheetWeight i).inv ≫ D.leftWeight.inv := by
    rw [← D.unitWeight_leftWeight i, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hW, Category.assoc, Category.assoc, cancel_epi, cancel_epi] at key
  exact key.symm

/-- The endomorphisms of the unit object of `C_A` of a simple datum are the scalars. -/
theorem IsSimple.bijective_algebraMap_unitObject (hD : D.IsSimple) :
    Function.Bijective (algebraMap k (End D.unitObject)) := by
  have hval : ∀ c : k, (algebraMap k (End D.unitObject) c : D.unitObject ⟶ D.unitObject).1 =
      c • 𝟙 D.A := fun c => by
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  constructor
  · intro a b hab
    have h : (a - b) • 𝟙 D.A = 0 := by
      rw [sub_smul, ← hval, ← hval, hab]
      exact sub_self _
    by_contra hne
    refine hD.1 ((Limits.IsZero.iff_id_eq_zero _).2 ?_)
    exact (smul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hne)
  · intro f
    obtain ⟨c, hc⟩ := hD.2 f.1 f.2.1.symm f.2.2.1.symm
      fun i => actRightBy_eq_actLeftBy_of_unitTau ⟨f.2.1.symm, f.2.2.1.symm⟩ (f.2.2.2 i)
    exact ⟨c, Subtype.ext ((hval c).trans hc.symm)⟩

/-- So are the endomorphisms of an object isomorphic to the unit object. -/
theorem IsSimple.bijective_algebraMap_of_iso (hD : D.IsSimple) {X : D.CrossingObject}
    (e : D.unitObject ≅ X) : Function.Bijective (algebraMap k (End X)) := by
  obtain ⟨hi, hs⟩ := hD.bijective_algebraMap_unitObject
  have hc : ∀ c : k, e.inv ≫ algebraMap k (End D.unitObject) c ≫ e.hom =
      algebraMap k (End X) c := fun c => by
    simp only [Algebra.algebraMap_eq_smul_one, End.one_def]
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]
  refine ⟨fun a b hab => hi ?_, fun f => ?_⟩
  · rw [← hc, ← hc] at hab
    exact (cancel_mono e.hom).1 ((cancel_epi e.inv).1 hab)
  · obtain ⟨c, h⟩ := hs (e.hom ≫ f ≫ e.inv)
    exact ⟨c, by rw [← hc, h]; simp⟩

end DefectTQFT.SpecialOrbifoldDatum

end
