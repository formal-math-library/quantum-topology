/-
Coherent data on families of planes fuse on the unions of planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.FusionColimit
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.Planes
import Canon.Bridge.Proofs.FactorizationHomology.Families.SymMon

/-!
# Fusion of coherent data on families of planes

A morphism that cuts a union of planes into unions of planes is, on their planes, an invertible
morphism of families of planes.  So the extension of coherent data on families of planes to the
families of unions of planes turns it into a morphism with universal coordinates.

* `exists_inverse_planes`: covering morphisms of families of planes are invertible.
* `PlanesPseudo.isUniversalHom_val_of_inverse`: invertible morphisms have universal values.
* `PlanesPseudo.toDiskPseudo_isFusing`: the extension to unions of planes is fusing.
-/

open CategoryTheory InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam OperadicNerve Surface

universe w

/-- A morphism of families of planes whose members cover those of the target is invertible. -/
theorem exists_inverse_planes {m n : ℕ}
    (F : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n)
    (hidx : ∀ i, ∃ j, OperadicNerve.Fam.Hom.index F i = some j) (hc : IsCoverHom F) :
    ∃ G : Disk2Op.planes.{w + 1} n ⟶ Disk2Op.planes.{w + 1} m,
      F ≫ G = 𝟙 _ ∧ G ≫ F = 𝟙 _ := by
  have hone : ∀ j : Fin n, ∃ (i : Fin m) (h : OperadicNerve.Fam.Hom.index F i = some j),
      (∀ i', OperadicNerve.Fam.Hom.index F i' = some j → i' = i) ∧
        ∃ g : Surface.plane.{w + 1} false ⟶ Surface.plane.{w + 1} false, g ≫ slot F h = 𝟙 _ := by
    intro j
    obtain ⟨⟨i, hi⟩, x, -⟩ := (hc j).exists_eq (ModelDisk.ofPlane 0)
    have huniv : ∀ y : Surface.plane.{w + 1} false,
        y ∈ Set.range (Hom.toContinuousMap (slot F hi)) := fun y =>
      (DiskCover.isPreconnected_range_comp (g := id) continuous_id).subset_isClopen
        ((hc j).isClopen_range ⟨i, hi⟩) ⟨_, ⟨_, rfl⟩, ⟨x, rfl⟩⟩ ⟨y, rfl⟩
    refine ⟨i, hi, fun i' hi' => ?_,
      Surface.exists_comp_eq_of_range_subset (slot F hi) (𝟙 _) fun y _ => huniv y⟩
    by_contra hne
    exact Set.disjoint_left.1 (disjoint_slot F hne hi' hi) ⟨ModelDisk.ofPlane 0, rfl⟩ (huniv _)
  choose σ hσ hu g hg using hone
  obtain ⟨G, hG, hGs⟩ := exists_hom_of_slots (X := Disk2Op.planes.{w + 1} n)
    (Y := Disk2Op.planes.{w + 1} m) (fun j => some (σ j)) (fun j _ _ => g j)
    (fun j _ _ => Surface.Hom.injective (g j)) fun j j' hne i h h' => absurd (Option.some_injective _
      ((hσ j).symm.trans ((congrArg (OperadicNerve.Fam.Hom.index F)
        ((Option.some_injective _ h).trans (Option.some_injective _ h').symm)).trans (hσ j')))) hne
  have hG' : ∀ j, OperadicNerve.Fam.Hom.index G j = some (σ j) := congrFun hG
  have hGslot : ∀ j, slot G (hG' j) = g j := fun j => hGs j (σ j) rfl _
  have hFG : ∀ i, OperadicNerve.Fam.Hom.index (F ≫ G) i = some i := fun i => by
    obtain ⟨j, hj⟩ := hidx i
    rw [OperadicNerve.Fam.Hom.index_comp, hj, Option.bind_some, hG' j, hu j i hj]
  have hGF : ∀ j, OperadicNerve.Fam.Hom.index (G ≫ F) j = some j := fun j => by
    rw [OperadicNerve.Fam.Hom.index_comp, hG' j, Option.bind_some, hσ j]
  refine ⟨G, hom_ext_slots (funext hFG) fun i i' hF hI => ?_,
    hom_ext_slots (funext hGF) fun j j' hF hI => ?_⟩
  · obtain rfl : i = i' := Option.some_injective _ ((hFG i).symm.trans hF)
    obtain ⟨j, hj⟩ := hidx i
    obtain rfl : i = σ j := hu j i hj
    rw [slot_comp F G hj (hG' j) hF, hGslot j, slot_id]
    refine Subtype.ext (ContinuousMap.ext fun x => Surface.Hom.injective (slot F hj) ?_)
    exact congrArg (fun φ => Hom.toContinuousMap φ (Hom.toContinuousMap (slot F hj) x)) (hg j)
  · obtain rfl : j = j' := Option.some_injective _ ((hGF j).symm.trans hF)
    rw [slot_comp G F (hG' j) (hσ j) hF, hGslot j, slot_id]
    exact hg j

namespace PlanesPseudo

variable {k : Type w} [CommRing k] {A : Pr.{w, w, w + 1} k} (V : PlanesPseudo A)

/-- The value at an invertible morphism of families of planes has universal coordinates. -/
theorem isUniversalHom_val_of_inverse {m n : ℕ}
    {f : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n}
    {g : Disk2Op.planes.{w + 1} n ⟶ Disk2Op.planes.{w + 1} m} (h : f ≫ g = 𝟙 _)
    (h' : g ≫ f = 𝟙 _) : IsUniversalHom ((V.val m n).obj ⟨f⟩) :=
  isUniversalHom_of_inverse ((V.val n m).obj ⟨g⟩)
    (cellOfIso (index_eq_of_cell (V.unit m)).symm (V.unit m).1.symm ≫ V.comp f g _ h)
    (cellOfIso (index_eq_of_cell (V.unit n)).symm (V.unit n).1.symm ≫ V.comp g f _ h')

theorem slot_union_place (X : surfClass.{w}.In (Surface.IsDiskUnion false))
    (j : Fin X.1.fam.1) (b : Fin (diskCutting.memberCard X j))
    (h : OperadicNerve.Fam.Hom.index (diskCutting.union X) (diskCutting.place X ⟨j, b⟩) = some j) :
    slot (diskCutting.union X) h = (chosenCover _ (X.2 j)).emb b :=
  (slot_eq _ _ (diskCutting.union_place X j b)).trans
    ((congrArg (· ≫ _) (eqToHom_refl _ _)).trans (Category.id_comp _))

/-- **The extension of coherent data on families of planes to the families of unions of planes
is fusing.** -/
theorem toDiskPseudo_isFusing : V.toDiskPseudo.IsFusing := by
  intro D K u hu hc
  let X : surfClass.{w}.In (Surface.IsDiskUnion false) := ⟨⟨D.1⟩, D.2⟩
  let Y : surfClass.{w}.In (Surface.IsDiskUnion false) :=
    ⟨⟨(diskSingle K).1⟩, (diskSingle K).2⟩
  let f : X.1 ⟶ Y.1 := ⟨u, trivial⟩
  let φ : Disk2Op.planes.{w + 1} (diskCutting.flatCard X) ⟶
    Disk2Op.planes.{w + 1} (diskCutting.flatCard Y) := (isSeparated_diskCutting.lift f).1
  have hidx : ∀ i, ∃ l, OperadicNerve.Fam.Hom.index φ i = some l := fun i => by
    obtain ⟨l, hl, -⟩ := Option.map_eq_some_iff.1
      ((isSeparated_diskCutting.index_lift f i).trans (hu _))
    exact ⟨l, hl⟩
  have hrel : φ ≫ diskCutting.union Y = diskCutting.union X ≫ u :=
    congrArg Subtype.val (isSeparated_diskCutting.lift_comp_unionHom f)
  have hsq : ∀ (i : Fin X.1.fam.1) (a : Fin (diskCutting.memberCard X i))
      (b : Fin (diskCutting.memberCard Y (0 : Fin 1)))
      (h : OperadicNerve.Fam.Hom.index φ (diskCutting.place X ⟨i, a⟩) =
        some (diskCutting.place Y ⟨(0 : Fin 1), b⟩)),
      slot φ h ≫ (chosenCover _ (Y.2 (0 : Fin 1))).emb b =
        (chosenCover _ (X.2 i)).emb a ≫ slot u (hu i) := fun i a b h => by
    have hX := diskCutting.index_union_place X i a
    have hY := diskCutting.index_union_place Y (0 : Fin 1) b
    have h₁ : OperadicNerve.Fam.Hom.index (φ ≫ diskCutting.union Y)
        (diskCutting.place X ⟨i, a⟩) = some (0 : Fin 1) := by
      rw [OperadicNerve.Fam.Hom.index_comp, h, Option.bind_some, hY]
    have h₂ : OperadicNerve.Fam.Hom.index (diskCutting.union X ≫ u)
        (diskCutting.place X ⟨i, a⟩) = some (0 : Fin 1) :=
      (congrArg (fun F => OperadicNerve.Fam.Hom.index F _) hrel).symm.trans h₁
    exact (congrArg (slot φ h ≫ ·) (slot_union_place Y _ b hY).symm).trans
      (((slot_comp φ _ h hY h₁).symm.trans ((slot_congr hrel h₁ h₂).trans
        (slot_comp _ u hX (hu i) h₂))).trans (congrArg (· ≫ _) (slot_union_place X i a hX)))
  have hcov : IsCoverHom φ := by
    intro l
    refine ⟨fun i i' hne => disjoint_slot φ (fun e => hne (Subtype.ext e)) i.2 i'.2, fun y => ?_⟩
    obtain ⟨⟨q, b⟩, rfl⟩ := (diskCutting.place Y).surjective l
    obtain rfl : q = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain ⟨i, x, hx⟩ := hc.exists_eq (Hom.toContinuousMap ((chosenCover _ (Y.2 _)).emb b) y)
    obtain ⟨a, p, rfl⟩ := (chosenCover _ (X.2 i)).exists_eq x
    obtain ⟨l', hl'⟩ := hidx (diskCutting.place X ⟨i, a⟩)
    obtain ⟨⟨q', b'⟩, rfl⟩ := (diskCutting.place Y).surjective l'
    obtain rfl : q' = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have hp := (congrArg (fun ψ => Hom.toContinuousMap ψ p) (hsq i a b' hl')).trans hx
    obtain ⟨rfl, hy⟩ := (chosenCover _ (Y.2 (0 : Fin 1))).eq_of_eq hp
    exact ⟨⟨_, hl'⟩, p, hy⟩
  obtain ⟨ψ, h, h'⟩ := exists_inverse_planes φ hidx hcov
  have hlift : IsUniversalHom ((V.toPieces.liftVal isSeparated_diskCutting X Y).obj ⟨f⟩) :=
    V.isUniversalHom_val_of_inverse h h'
  have hX := diskCutting.isUniversalHom_leg (fun _ : Unit => A) X
  exact isUniversalHom_of_cancel hX (isUniversalHom_of_iso
    (isUniversalHom_comp hlift (diskCutting.isUniversalHom_leg (fun _ : Unit => A) Y) (𝟙 _))
    (V.toPieces.extendCell isSeparated_diskCutting f)) (𝟙 _)

end PlanesPseudo

end FactorizationHomology.Bridge

end
