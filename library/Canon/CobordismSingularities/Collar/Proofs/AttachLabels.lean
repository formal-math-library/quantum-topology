import Canon.CobordismSingularities.Proofs.Assembly.Squares

/-!
# Attaching one subdiagram for each label

Subdiagrams indexed by labels, any two of which meet inside a further subdiagram `U`, are
attached to `U` independently: with the disjoint union of their parts in `U` they form a pushout
along a monomorphism, onto the union of all of them with `U`.

## Main definitions

* `CobordismSingularities.Collar.attached U V`: the union of `U` and all `V x`.
* `CobordismSingularities.Collar.partsTop U V`, `partsLeft U V`, `partsBottom U V`: the maps of
  the square.

## Main results

* `CobordismSingularities.Collar.isPushout_attached`: the square is a pushout.
* `CobordismSingularities.Collar.isCocartesianFor_attached`: so it is cocartesian for a target.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat CobordismLow.Local

noncomputable section

namespace CobordismSingularities.Collar

variable {N : ℕ} {F : Diagram N} {ι : Type} (U : Sub F) (V : ι → Sub F)

/-- The union of `U` and the subdiagrams of all labels. -/
def attached : Sub F :=
  Sub.union U (Sub.iUnion V)

/-- `U` is a part of the union. -/
theorem le_attached : U ≤ attached U V :=
  Sub.le_union_left _ _

/-- The subdiagram of a label is a part of the union. -/
theorem part_le_attached (x : ι) : V x ≤ attached U V :=
  fun _ _ z hz ↦ Sub.le_union_right U _ z ⟨x, hz⟩

/-- The parts in `U` of the labels, included in the subdiagrams of the labels. -/
def partsLeft : sigmaDiagram (fun x ↦ (Sub.inter U (V x)).toDiagram) ⟶
    sigmaDiagram (fun x ↦ (V x).toDiagram) :=
  sigmaMap fun x ↦ Sub.homOfLE (Sub.inter_le_right U (V x))

/-- The parts in `U` of the labels, included in `U`. -/
def partsTop : sigmaDiagram (fun x ↦ (Sub.inter U (V x)).toDiagram) ⟶ U.toDiagram :=
  sigmaDesc fun x ↦ Sub.homOfLE (Sub.inter_le_left U (V x))

/-- The subdiagrams of the labels, included in the union. -/
def partsBottom : sigmaDiagram (fun x ↦ (V x).toDiagram) ⟶ (attached U V).toDiagram :=
  sigmaDesc fun x ↦ Sub.homOfLE (part_le_attached U V x)

/-- The parts in `U` form a monomorphism into the subdiagrams of the labels. -/
instance mono_partsLeft : Mono (partsLeft U V) :=
  have : ∀ d, Mono ((partsLeft U V).app d) := fun d ↦
    have : ∀ l, Mono (((partsLeft U V).app d).app l) := fun l ↦ (mono_iff_injective _).2 <| by
      rintro ⟨x, z⟩ ⟨x', z'⟩ h
      obtain rfl : x = x' := congrArg Sigma.fst h
      exact congrArg (Sigma.mk x) (Subtype.ext
        (congrArg (fun t : Σ y, ((V y).toDiagram.obj d).obj l ↦ t.2.1) h))
    NatTrans.mono_of_mono_app _
  NatTrans.mono_of_mono_app _

variable {U V} (h : ∀ x y, x ≠ y → Sub.inter (V x) (V y) ≤ U)

include h in
/-- **Attaching one subdiagram for each label** is a pushout. -/
theorem isPushout_attached : IsPushout (partsTop U V) (partsLeft U V)
    (Sub.homOfLE (le_attached U V)) (partsBottom U V) := by
  let φ : sigmaDiagram (fun x ↦ (V x).toDiagram) ⟶ F := sigmaDesc fun x ↦ (V x).ι
  have sq := Sub.isPushout_attach φ (le_attached U V)
    (fun z ↦ part_le_attached U V z.1 z.2.1 z.2.2)
    (fun z hz ↦ hz.imp id fun ⟨x, hx⟩ ↦ ⟨⟨x, z, hx⟩, rfl⟩)
    fun {d l} ⟨x, y⟩ ⟨x', y'⟩ hy _ e ↦ by
      have e' : y.1 = y'.1 := e
      by_cases hx : x = x'
      · subst hx
        exact congrArg (Sigma.mk x) (Subtype.ext e')
      · exact (hy (h x x' hx y.1 ⟨y.2, e' ▸ y'.2⟩)).elim
  let k : sigmaDiagram (fun x ↦ (Sub.inter U (V x)).toDiagram) ⟶
      (Sub.preimage φ U).toDiagram := Sub.lift (partsLeft U V) _ fun z ↦ z.2.2.1
  have : IsIso k := Sub.isIso_lift _ _ _
    (fun {d l} ⟨x, y⟩ ⟨x', y'⟩ e ↦ by
      obtain rfl : x = x' := congrArg (fun t ↦ t.1) e
      have e' : y.1 = y'.1 := congrArg (fun t ↦ (t.2.1 : (F.obj d).obj l)) e
      exact congrArg (Sigma.mk x) (Subtype.ext e'))
    fun {d l} ⟨x, y⟩ hy ↦ ⟨⟨x, y.1, hy, y.2⟩, rfl⟩
  exact IsPushout.of_iso sq (asIso k).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by rw [Iso.symm_hom, asIso_inv, Iso.refl_hom, Category.comp_id, IsIso.eq_inv_comp]; rfl)
    (by rw [Iso.symm_hom, asIso_inv, Iso.refl_hom, Category.comp_id, IsIso.eq_inv_comp]; rfl)
    (by simp) (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl)

include h in
/-- Attaching one subdiagram for each label is cocartesian for every target. -/
theorem isCocartesianFor_attached {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N}
    (hC : IsTarget C) : IsCocartesianFor C (partsTop U V) (partsLeft U V)
      (Sub.homOfLE (le_attached U V)) (partsBottom U V) :=
  isCocartesianFor_of_isPushout hC (isPushout_attached h)

include h in
/-- When the union of `U` and the labels is local in a larger subdiagram, so is the square. -/
theorem isCocartesianFor_attached_of_le {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N}
    (hC : IsTarget C) {W : Sub F} (hW : attached U V ≤ W)
    (he : CobordismProgram.Retract.IsEquivFor C (Sub.homOfLE hW)) :
    IsCocartesianFor C (partsTop U V) (partsLeft U V) (Sub.homOfLE ((le_attached U V).trans hW))
      (partsBottom U V ≫ Sub.homOfLE hW) :=
  (isCocartesianFor_iff_isEquivFor_gap hC (isPushout_attached h) (Sub.homOfLE hW) rfl rfl).2 he

end CobordismSingularities.Collar
