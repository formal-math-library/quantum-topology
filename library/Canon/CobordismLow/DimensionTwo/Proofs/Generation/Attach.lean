import Canon.CobordismLow.Structured.Proofs.Local.Subdiagram
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Gluing

/-!
# Attaching a cell by components

Let a subdiagram be enlarged by families which stay out of it under the maps of parameters.  If a
map of diagrams into the larger one is, at each index, a weak equivalence from what it has outside
the smaller one onto the new families, then the larger subdiagram is up to levelwise weak
equivalences the cobase change of the part of the map over the smaller one.  More generally the new
part may meet the smaller subdiagram if the map is also a weak equivalence over the intersection.

## Main results

* `CobordismLow.Local.Sub.isWeakEquivalence_attachComparison_of_gluing`: the comparison is a weak
  equivalence by gluing.
* `CobordismLow.Local.Sub.isWeakEquivalence_attachComparison`: the comparison is a weak
  equivalence at each index.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat
open Canon (mapSpace)

namespace CobordismLow.Local

namespace Sub

variable {N : ℕ} {F P : Diagram N} (φ : P ⟶ F) {V W : Sub F} (hVW : V ≤ W)
  (hV : ∀ {d : Index N} {l l' : SimplexCategoryᵒᵖ} (f : l ⟶ l') (z : (F.obj d).obj l),
    W.Mem z → V.Mem ((F.obj d).map f z) → V.Mem z)

/-- The families at one index in the larger subdiagram and not in the smaller. -/
def newPart (d : Index N) : (F.obj d).Subcomplex where
  obj _ := {z | W.Mem z ∧ ¬ V.Mem z}
  map f z hz := ⟨W.mem_map f hz.1, fun h ↦ hz.2 (hV f z hz.1 h)⟩

/-- The map on new parts. -/
noncomputable abbrev newPartMap (d : Index N) :
    ((newPart hV d).preimage (φ.app d) : SSet.{0}) ⟶ (newPart hV d : SSet.{0}) :=
  CategoryTheory.Subfunctor.fromPreimage (newPart hV d) (φ.app d)

variable (hφ : ∀ {d : Index N} {l : SimplexCategoryᵒᵖ} (z : (P.obj d).obj l),
    W.Mem ((φ.app d).app l z))

/-- The cobase change of the part of a map over a subdiagram, compared with a larger one. -/
noncomputable def attachComparison :
    pushout (lift ((preimage φ V).ι ≫ φ) V fun z ↦ z.2) (preimage φ V).ι ⟶ W.toDiagram :=
  pushout.desc (homOfLE hVW) (lift φ W hφ) rfl

variable (Z : ∀ d : Index N, (F.obj d).Subcomplex)

/-- **Attaching by gluing.** When at each index the larger subdiagram is the union of the smaller
one and of a part over which the map is a weak equivalence, and is one over their intersection,
the comparison with the cobase change is a weak equivalence at each index. -/
theorem isWeakEquivalence_attachComparison_of_gluing (d : Index N)
    (hcov : Z d ⊔ V.set d = W.set d)
    (hcell : ∀ {l : SimplexCategoryᵒᵖ} (z : (P.obj d).obj l),
      (φ.app d).app l z ∈ (Z d).obj l ∨ V.Mem ((φ.app d).app l z))
    (hZ : Canon.IsWeakEquivalence (CategoryTheory.Subfunctor.fromPreimage (Z d) (φ.app d)))
    (hZV : Canon.IsWeakEquivalence
      (CategoryTheory.Subfunctor.fromPreimage (Z d ⊓ V.set d) (φ.app d))) :
    Canon.IsWeakEquivalence ((attachComparison φ hVW hφ).app d) := by
  let a := lift ((preimage φ V).ι ≫ φ) V fun z ↦ z.2
  let b := (preimage φ V).ι
  let P' := (Z d).preimage (φ.app d)
  let P₀ := (Z d ⊓ V.set d).preimage (φ.app d)
  have sqP : IsPushout (SSet.Subcomplex.homOfLE (show P₀ ≤ P' from fun l z hz ↦ hz.1))
      (SSet.Subcomplex.homOfLE (show P₀ ≤ (preimage φ V).set d from fun l z hz ↦ hz.2)) P'.ι
      (b.app d) := by
    have hinf : P' ⊓ (preimage φ V).set d = P₀ := rfl
    have hsup : P' ⊔ (preimage φ V).set d = ⊤ := top_le_iff.1 fun l z _ ↦ hcell z
    exact (SSet.Subcomplex.BicartSq.isPushout ⟨hsup, hinf⟩).of_iso (Iso.refl _) (Iso.refl _)
      (Iso.refl _) (SSet.Subcomplex.topIso _) rfl rfl rfl rfl
  have sqQ := sqP.paste_vert ((IsPushout.of_hasPushout a b).map ((evaluation _ _).obj d)).flip
  have sqW : IsPushout (SSet.Subcomplex.homOfLE (show Z d ⊓ V.set d ≤ Z d from inf_le_left))
      (SSet.Subcomplex.homOfLE (show Z d ⊓ V.set d ≤ V.set d from inf_le_right))
      (SSet.Subcomplex.homOfLE (show Z d ≤ W.set d from hcov ▸ le_sup_left))
      ((homOfLE hVW).app d) :=
    SSet.Subcomplex.BicartSq.isPushout ⟨hcov, rfl⟩
  refine Canon.IsWeakEquivalence.of_isPushout_map sqQ sqW
    (a := CategoryTheory.Subfunctor.fromPreimage (Z d ⊓ V.set d) (φ.app d))
    (b := CategoryTheory.Subfunctor.fromPreimage (Z d) (φ.app d)) (c := 𝟙 _) ?_ ?_ ?_ ?_ hZV hZ
    (.of_isIso (𝟙 _))
  · rfl
  · rfl
  · refine (Category.assoc _ _ _).trans ?_
    exact congrArg (fun t ↦ P'.ι ≫ t)
      (congrArg (fun t ↦ NatTrans.app t d) (pushout.inr_desc _ (lift φ W hφ) _))
  · exact (congrArg (fun t ↦ NatTrans.app t d) (pushout.inl_desc (homOfLE hVW) _ _)).trans
      (Category.id_comp _).symm

/-- **Attaching by components.** When the new parts correspond by weak equivalences, the
comparison with the cobase change is a weak equivalence at each index. -/
theorem isWeakEquivalence_attachComparison
    (hnew : ∀ d, Canon.IsWeakEquivalence (newPartMap φ hV d)) (d : Index N) :
    Canon.IsWeakEquivalence ((attachComparison φ hVW hφ).app d) := by
  refine isWeakEquivalence_attachComparison_of_gluing φ hVW hφ (fun d ↦ newPart hV d) d
    (le_antisymm (sup_le (fun l z hz ↦ hz.1) fun l z hz ↦ hVW _ hz)
      fun l z hz ↦ (em (V.Mem z)).symm.imp_left fun h ↦ ⟨hz, h⟩)
    (fun z ↦ (em _).symm.imp_left fun h ↦ ⟨hφ z, h⟩) (hnew d) ?_
  have : IsIso (CategoryTheory.Subfunctor.fromPreimage (newPart hV d ⊓ V.set d) (φ.app d)) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun l ↦ (isIso_iff_bijective _).2
      ⟨fun x ↦ absurd x.2.2 x.2.1.2, fun x ↦ absurd x.2.2 x.2.1.2⟩
  exact .of_isIso _

end Sub

end CobordismLow.Local
