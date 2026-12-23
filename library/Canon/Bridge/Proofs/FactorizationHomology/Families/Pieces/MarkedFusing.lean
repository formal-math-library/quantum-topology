/-
Coherent data on families of marked and unmarked planes fuse on their unions.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.Marked
import Canon.Bridge.Proofs.FactorizationHomology.Families.SymMon
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedFusionColimit

/-!
# Fusion of coherent data on families of marked and unmarked planes

A fusion of unions of marked and unmarked planes is, on their planes, an invertible morphism of
families of planes.  So the extension of coherent data on families of these planes to the families
of their unions turns it into a morphism with universal coordinates.

* `IsFusion.comp`, `IsFusion.of_comp`: fusions compose and cancel.
* `exists_inverse_pieces`: fusions of families of planes are invertible.
* `PiecesPseudo.toMarkedPseudo_isMarkedFusing`: the extension is fusing.
-/

open CategoryTheory InfinityCat InfinityCat.OperadicNerve Set

noncomputable section

namespace FactorizationHomology.Bridge

universe u w

open PrTensor PrTensor.PrOp.Fam MarkedPointSurface

/-- Fusions compose. -/
theorem IsFusion.comp {X Y Z : Families.{u}} {F : X ⟶ Y} {G : Y ⟶ Z} (hF : IsFusion F)
    (hG : IsFusion G) : IsFusion (F ≫ G) := by
  refine ⟨fun i => ?_, fun l z => ?_⟩
  · obtain ⟨j, hj⟩ := hF.exists_index i
    obtain ⟨l, hl⟩ := hG.exists_index j
    exact ⟨l, (Fam.Hom.index_comp F G i).trans (Option.bind_eq_some_iff.2 ⟨j, hj, hl⟩)⟩
  · obtain ⟨j, hj, y, rfl⟩ := hG.exists_eq l z
    obtain ⟨i, hi, x, rfl⟩ := hF.exists_eq j y
    refine ⟨i, (Fam.Hom.index_comp F G i).trans (Option.bind_eq_some_iff.2 ⟨j, hi, hj⟩), x, ?_⟩
    rw [slot_comp F G hi hj]
    exact MarkedPointSurface.forget.map_comp_apply _ _ x

/-- A morphism that becomes a fusion after a fusion is a fusion. -/
theorem IsFusion.of_comp {X Y Z : Families.{u}} {G : X ⟶ Y} {H : Y ⟶ Z}
    (h : IsFusion (G ≫ H)) (hH : IsFusion H) : IsFusion G := by
  refine ⟨fun i => ?_, fun j y => ?_⟩
  · obtain ⟨l, hl⟩ := h.exists_index i
    obtain ⟨j, hj, -⟩ := Option.bind_eq_some_iff.1 ((Fam.Hom.index_comp G H i).symm.trans hl)
    exact ⟨j, hj⟩
  · obtain ⟨l, hl⟩ := hH.exists_index j
    obtain ⟨i, hi, x, hx⟩ := h.exists_eq l (MarkedPointSurface.forget.map (slot H hl) y)
    obtain ⟨j', hj', hl'⟩ := Option.bind_eq_some_iff.1 ((Fam.Hom.index_comp G H i).symm.trans hi)
    rw [slot_comp G H hj' hl' hi] at hx
    replace hx := (MarkedPointSurface.forget.map_comp_apply _ _ x).symm.trans hx
    obtain rfl : j' = j := by
      by_contra hne
      exact disjoint_left.1 (disjoint_slot H hne hl' hl) ⟨_, hx⟩ ⟨y, rfl⟩
    exact ⟨i, hj', x, injective_slot H hl hx⟩

/-- The planes of a union make a fusion. -/
theorem isFusion_markedCutting_union
    (X : {X : coveringClass.{u}.Wide // ∀ i, (X.fam.2 i).IsDiskUnion}) :
    IsFusion (markedCutting.union X) := by
  refine ⟨fun i => ⟨_, markedCutting.index_union X i⟩, fun j q => ?_⟩
  obtain ⟨a, p, hp⟩ := (chosenMarkedCover _ (X.2 j)).cover.exists_eq q
  have h := Fam.Hom.index_of_eq_inr _ (markedCutting.union_place X j a)
  refine ⟨markedCutting.place X ⟨j, a⟩, h, ?_⟩
  rw [slot_eq _ h (markedCutting.union_place X j a)]
  have hr : ∀ {A B : MarkedPointSurface.{u}} (e : A = B) (f : B ⟶ X.1.fam.2 j),
      range (MarkedPointSurface.forget.map f) ⊆
        range (MarkedPointSurface.forget.map (eqToHom e ≫ f)) := by
    rintro A _ rfl f
    rw [eqToHom_refl, Category.id_comp]
  obtain ⟨z, hz⟩ := hr (congrArg markedPiece (markedCutting.flatColour_place X j a))
    (markedCutting.incl _ (X.2 j) a) ⟨p, hp⟩
  exact ⟨z, hz⟩

/-- A fusion of families of marked and unmarked planes is invertible. -/
theorem exists_inverse_pieces {m n : ℕ} {c : Fin m → Bool} {d : Fin n → Bool}
    (F : coveringClass.{w + 1}.pieces markedPiece c ⟶ coveringClass.{w + 1}.pieces markedPiece d)
    (hF : IsFusion F.1) :
    ∃ G : coveringClass.{w + 1}.pieces markedPiece d ⟶ coveringClass.{w + 1}.pieces markedPiece c,
      F ≫ G = 𝟙 _ ∧ G ≫ F = 𝟙 _ := by
  have hone : ∀ j : Fin n, ∃ (i : Fin m) (h : Fam.Hom.index F.1 i = some j),
      (∀ i', Fam.Hom.index F.1 i' = some j → i' = i) ∧
        ∃ g : markedPiece.{w + 1} (d j) ⟶ markedPiece (c i), g ≫ slot F.1 h = 𝟙 _ := by
    intro j
    obtain ⟨i, hi, -⟩ := hF.exists_eq j (ModelDisk.ofPlane 0)
    have hpre : IsPreconnected (univ : Set (markedPiece.{w + 1} (d j)).surface) := by
      have h := DiskCover.isPreconnected_range_comp
        (g := fun y : Surface.plane.{w + 1} false => (y : (markedPiece.{w + 1} (d j)).surface))
        continuous_id
      rwa [Set.range_id'] at h
    have huniv : ∀ y : (markedPiece.{w + 1} (d j)).surface,
        y ∈ range (Surface.Hom.toContinuousMap (slot F.1 hi).1) := fun y =>
      hpre.subset_isClopen ((hF.isCover j).isClopen_range ⟨i, hi⟩)
        ⟨_, mem_univ _, ⟨(ModelDisk.ofPlane 0 : (markedPiece.{w + 1} (c i)).surface), rfl⟩⟩
        (mem_univ y)
    refine ⟨i, hi, fun i' hi' => ?_, exists_markedFactor (slot F.1 hi) (𝟙 _) fun y _ => huniv y⟩
    by_contra hne
    exact disjoint_left.1 (disjoint_slot F.1 hne hi' hi) ⟨ModelDisk.ofPlane 0, rfl⟩ (huniv _)
  choose σ hσ hu g hg using hone
  have hgv : ∀ j y, MarkedPointSurface.forget.map (slot F.1 (hσ j))
      (MarkedPointSurface.forget.map (g j) y) = y := fun j y =>
    ((MarkedPointSurface.forget.map_comp_apply (g j) _ y).symm.trans
      (congrArg (fun φ => MarkedPointSurface.forget.map φ y) (hg j))).trans
        (MarkedPointSurface.forget.map_id_apply _ y)
  obtain ⟨G, hG, hGs⟩ := exists_hom_of_slots
    (X := (coveringClass.{w + 1}.pieces markedPiece d).fam)
    (Y := (coveringClass.{w + 1}.pieces markedPiece c).fam) (fun j => some (σ j))
    (fun j i h => g j ≫ eqToHom (congrArg (fun l => markedPiece.{w + 1} (c l))
      (Option.some_injective _ h)))
    (fun j i h => injective_markedForget_map _) fun j j' hne i h h' =>
      absurd (Option.some_injective _ ((hσ j).symm.trans ((congrArg (Fam.Hom.index F.1)
        ((Option.some_injective _ h).trans (Option.some_injective _ h').symm)).trans (hσ j')))) hne
  have hG' : ∀ j, Fam.Hom.index G j = some (σ j) := congrFun hG
  have hGslot : ∀ j, slot G (hG' j) = g j := fun j =>
    (hGs j (σ j) rfl _).trans ((congrArg (g j ≫ ·) (eqToHom_refl _ _)).trans (Category.comp_id _))
  have hGc : CoversMarks G := fun i q hq => by
    obtain ⟨j, hj⟩ := hF.exists_index i
    obtain rfl := hu j i hj
    refine ⟨j, slot G (hG' j), slot_spec G (hG' j), MarkedPointSurface.forget.map (slot F.1 hj) q,
      ?_⟩
    rw [hGslot]
    exact injective_slot F.1 hj (hgv j _)
  have hFG : ∀ i, Fam.Hom.index (F.1 ≫ G) i = some i := fun i => by
    obtain ⟨j, hj⟩ := hF.exists_index i
    rw [Fam.Hom.index_comp, hj, Option.bind_some, hG' j, hu j i hj]
  have hGF : ∀ j, Fam.Hom.index (G ≫ F.1) j = some j := fun j => by
    rw [Fam.Hom.index_comp, hG' j, Option.bind_some, hσ j]
  refine ⟨⟨G, hGc⟩, FamClass.wide_ext (hom_ext_slots (funext hFG) fun i i' h₁ h₂ => ?_),
    FamClass.wide_ext (hom_ext_slots (funext hGF) fun j j' h₁ h₂ => ?_)⟩
  · obtain rfl : i = i' := Option.some_injective _ ((hFG i).symm.trans h₁)
    obtain ⟨j, hj⟩ := hF.exists_index i
    obtain rfl : i = σ j := hu j i hj
    refine (slot_comp F.1 G hj (hG' j) h₁).trans (Eq.trans ?_ (slot_id h₂).symm)
    rw [hGslot j]
    refine Subtype.ext (Subtype.ext (ContinuousMap.ext fun x => ?_))
    exact injective_slot F.1 hj (hgv j _)
  · obtain rfl : j = j' := Option.some_injective _ ((hGF j).symm.trans h₁)
    refine (slot_comp G F.1 (hG' j) (hσ j) h₁).trans (Eq.trans ?_ (slot_id h₂).symm)
    rw [hGslot j]
    exact hg j

namespace PiecesPseudo

variable {k : Type w} [Field k] {A : Bool → Pr.{w, w, w+1} k}
  (V : PiecesPseudo k coveringClass.{w + 1} markedPiece.{w + 1} A)

/-- The value at an invertible morphism of families of planes has universal coordinates. -/
theorem isUniversalHom_val_of_inverse {m n : ℕ} {c : Fin m → Bool} {d : Fin n → Bool}
    {f : coveringClass.{w + 1}.pieces markedPiece c ⟶ coveringClass.{w + 1}.pieces markedPiece d}
    {g : coveringClass.{w + 1}.pieces markedPiece d ⟶ coveringClass.{w + 1}.pieces markedPiece c}
    (h : f ≫ g = 𝟙 _) (h' : g ≫ f = 𝟙 _) : IsUniversalHom ((V.val c d).obj ⟨f⟩) :=
  isUniversalHom_of_inverse ((V.val d c).obj ⟨g⟩)
    (cellOfIso (index_eq_of_cell (V.unit c)).symm (V.unit c).1.symm ≫ V.comp f g _ h)
    (cellOfIso (index_eq_of_cell (V.unit d)).symm (V.unit d).1.symm ≫ V.comp g f _ h')

/-- **The extension of coherent data on families of marked and unmarked planes to the families of
their unions is fusing.** -/
theorem toMarkedPseudo_isMarkedFusing : V.toMarkedPseudo.IsMarkedFusing := by
  intro X Y F hF
  have hlift : IsFusion (isSeparated_markedCutting.lift F).1 := by
    refine IsFusion.of_comp ?_ (isFusion_markedCutting_union Y)
    exact (congrArg (fun G : coveringClass.{w + 1}.pieces markedPiece (markedCutting.flatColour X) ⟶
      Y.1 => IsFusion G.1) (isSeparated_markedCutting.lift_comp_unionHom F)).mpr
        ((isFusion_markedCutting_union X).comp hF)
  obtain ⟨G, h, h'⟩ := exists_inverse_pieces _ hlift
  have hl : IsUniversalHom ((V.liftVal isSeparated_markedCutting X Y).obj ⟨F⟩) :=
    V.isUniversalHom_val_of_inverse h h'
  exact isUniversalHom_of_cancel (markedCutting.isUniversalHom_leg A X)
    (isUniversalHom_of_iso (isUniversalHom_comp hl (markedCutting.isUniversalHom_leg A Y) (𝟙 _))
      (V.extendCell isSeparated_markedCutting F)) (𝟙 _)

end PiecesPseudo

end FactorizationHomology.Bridge

end
