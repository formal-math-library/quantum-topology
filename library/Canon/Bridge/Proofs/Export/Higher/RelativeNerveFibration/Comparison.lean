import Canon.Bridge.Proofs.Export.Higher.RelativeNerveFibration.Faces
import Canon.Export.Higher.RelativeNerve

/-!
# The relative nerve and the older one

A compatible family over all faces of a simplex is the same as its components at the initial
segments, so `Export.relativeNerve` is isomorphic to the older relative nerve over the nerve of
the index category, and inherits its fibration properties.

## Main results

* `Export.RelativeNerve.comparison`
* `Export.RelativeNerve.isCoCartesianFibration_proj`
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Export.RelativeNerve

open Canon.RelativeNerve (Simplex initialIncl initialRestrict initialSegment)

variable {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}} {n : SimplexCategory}

/-- The family over the faces of an older simplex. -/
def toFamily (s : Simplex F n.len) : Export.RelativeNerveSimplex F n where
  chain := s.base
  family _ θ := faceValue s θ
  compat _ _ ψ θ := map_faceValue_comp s ψ θ _

/-- The older simplex made of the components at the initial segments. -/
def ofFamily (t : Export.RelativeNerveSimplex F n) : Simplex F n.len where
  base := t.chain
  fibre j := t.family ⦋(j : ℕ)⦌ (initialSegment j)
  compat i j h := t.compat ⦋(j : ℕ)⦌ ⦋(i : ℕ)⦌ (initialIncl h) (initialSegment j)

/-- An older simplex is recovered from its family. -/
theorem ofFamily_toFamily (s : Simplex F n.len) : ofFamily (toFamily s) = s :=
  Simplex.ext rfl (heq_of_eq (funext fun j ↦ faceValue_initialSegment s j))

/-- A family is recovered from its components at the initial segments. -/
theorem toFamily_ofFamily (t : Export.RelativeNerveSimplex F n) : toFamily (ofFamily t) = t := by
  refine Export.RelativeNerveSimplex.ext rfl (heq_of_eq (funext fun k ↦ funext fun θ ↦ ?_))
  have h := t.compat ⦋(θ.toOrderHom (Fin.last k.len) : ℕ)⦌ k
    (initialRestrict θ (Fin.last k.len)) (initialSegment (θ.toOrderHom (Fin.last k.len)))
  refine h.symm.trans ?_
  have key : ∀ θ' : k ⟶ n, θ' = θ →
      ∀ hle : θ'.toOrderHom (Fin.last k.len) ≤ θ.toOrderHom (Fin.last k.len),
        (F.map (t.chain.map (homOfLE hle))).app (op k) (t.family k θ') = t.family k θ := by
    rintro _ rfl hle
    rw [Subsingleton.elim (homOfLE hle) (𝟙 _), CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
    rfl
  exact key (initialRestrict θ (Fin.last k.len) ≫
    initialSegment (θ.toOrderHom (Fin.last k.len)))
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)) le_rfl

variable (F) in
/-- An older simplex as one of the relative nerve, naturally. -/
noncomputable def familyHom : Canon.relativeNerve F ⟶ Export.relativeNerve F where
  app m := ↾fun s ↦ toFamily (n := m.unop) s
  naturality {m m'} u := ConcreteCategory.hom_ext _ _ fun s ↦ by
    show toFamily (n := m'.unop) (Simplex.pull u.unop s) =
      (Export.relativeNerve F).map u (toFamily (n := m.unop) s)
    exact Export.RelativeNerveSimplex.ext rfl (heq_of_eq (funext fun k ↦ funext fun θ ↦
      faceValue_pull (n := m.unop) s u.unop θ))

/-- The comparison of the relative nerves is bijective in each dimension. -/
theorem isIso_familyHom : IsIso (familyHom F) :=
  have : ∀ m, IsIso ((familyHom F).app m) := fun m ↦ by
    rw [isIso_iff_bijective]
    exact ⟨fun s t h ↦ by rw [← ofFamily_toFamily (n := m.unop) s,
      ← ofFamily_toFamily (n := m.unop) t]; exact congrArg ofFamily h,
      fun t ↦ ⟨ofFamily t, toFamily_ofFamily t⟩⟩
  NatIso.isIso_of_isIso_app _

variable (F) in
/-- The two relative nerves are isomorphic. -/
noncomputable def comparison : Canon.relativeNerve F ≅ Export.relativeNerve F :=
  @asIso _ _ _ _ (familyHom F) isIso_familyHom

/-- The isomorphism commutes with the projections. -/
theorem comparison_hom_proj :
    (comparison F).hom ≫ Export.relativeNerve.proj F = baseMap F :=
  rfl

/-- The projection of the relative nerve of a diagram of quasicategories is a coCartesian
fibration. -/
theorem isCoCartesianFibration_proj (hF : ∀ i, SSet.Quasicategory (F.obj i)) :
    InfinityCat.IsCoCartesianFibration (Export.relativeNerve.proj F) := by
  obtain ⟨hi, hlift⟩ := isCoCartesianFibration_baseMap hF
  set e := comparison F with he
  have hq : Export.relativeNerve.proj F = e.inv ≫ baseMap F := by
    rw [← comparison_hom_proj, ← he, Iso.inv_hom_id_assoc]
  refine ⟨⟨(MorphismProperty.arrow_mk_iso_iff SSet.innerFibrations
      (Arrow.isoMk e (Iso.refl _) (comparison_hom_proj.trans (Category.comp_id _).symm))).1 hi.mem⟩, fun x f hf ↦ ?_⟩
  obtain ⟨a, ha₁, ha₂, ha₃⟩ := hlift (e.inv.app _ x) f (hf.trans (by rw [hq]; rfl))
  refine ⟨e.hom.app _ a, ?_, ha₂, fun k σ₀ τ w hd ↦ ?_⟩
  · rw [← SSet.δ_naturality_apply, ha₁]
    exact congr($(NatTrans.congr_app e.inv_hom_id _) x)
  · obtain ⟨z, hz₀, hz₁⟩ := ha₃ k (σ₀ ≫ e.inv) τ (by rw [Category.assoc, ← hq]; exact w) (by
      show e.inv.app _ (σ₀.app _ _) = a
      rw [hd]
      exact congr($(NatTrans.congr_app e.hom_inv_id _) a))
    refine ⟨z ≫ e.hom, ?_, ?_⟩
    · rw [← Category.assoc, hz₀, Category.assoc, e.inv_hom_id, Category.comp_id]
    · rw [Category.assoc, he, comparison_hom_proj, hz₁]

end Export.RelativeNerve
