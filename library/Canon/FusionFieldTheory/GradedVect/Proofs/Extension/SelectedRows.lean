/-
The squares over the sides at the constant pin.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectedClass
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectedFrames
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectedSelection
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SideRows

/-!
# The squares over the sides at the constant pin

An oriented theory which is a point on the bordisms without points has, over the two sides and the
minimum, squares with idle columns at the constant pin of the point; the outer rows are idle and
the middle rows agree. If in these the lower side is the minimum moved and the upper one a counit
moved by an invertible cell whose composite with the unit closes to the identity, the classes of
the sides in a part are pure and inverse.

## Main results

* `FusionFieldTheory.Extension.exists_selectedRows`: **the squares and their rows.**
* `FusionFieldTheory.Extension.exists_sides_of_frames`: **unit and counit.**
-/

open CategoryTheory Simplicial Opposite Limits HigherBord Canon.Bordism
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.Local (model)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.CircleValue (cellMap curves)
open FusionFieldTheory.TwoDim
open scoped Bicategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FusionFieldTheory.Extension

open SimplexCategory (const σ)

section Rows

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsSymmetricMonoidalComplete C)
  {v : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
  {G : fieldBord (structureClassType 2 (Signs 2)) ⟶ model C} {π : pointDiagram ⟶ model C}
  (h : levelInclusion ≫ G = Functor.whiskerLeft forgetLast orientedSlice ≫ strictHom v)
  (hG : orientedEmpty.ι ≫ G = toPoint orientedEmpty.toDiagram ≫ π)

include h hG in
/-- **The squares and their rows.** Over the two sides and the minimum there are squares with idle
columns at the constant pin of the point, the outer rows idle and the middle rows equal. -/
theorem exists_selectedRows {k' : ((pinned (diagramCells (model C)) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hk' : imageAt (pinnedι _) k' = (G.app _).app (op ⦋0⦌) minimumMember)
    (hkv : ∀ j : Fin 2, columnAt j k' = idleColumn (pinPoint (pointCell π 0 0)))
    {a : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    (ha : a.mark = pointCell π 0 0) :
    ∃ (zl zu zk : ((orientedMembers h 1).Pins 1 1) _⦋0⦌) (F g f₀ g₀ : a ⟶ a),
      (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zl = lowerMember ∧
      (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zu = upperMember ∧
      (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zk = minimumMember ∧
      (pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zk = k' ∧
      (∀ j : Fin 2,
        columnAt j ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zl) =
          idleColumn (pinPoint (pointCell π 0 0))) ∧
      (∀ j : Fin 2,
        columnAt j ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zu) =
          idleColumn (pinPoint (pointCell π 0 0))) ∧
      F.edge = levelMap (σ (0 : Fin 1)) (pinPoint (pointCell π 0 0)) ∧
      edgeSource (pinned (diagramCells (model C)) _⦋1⦌)
        ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zl) = F.edge ∧
      edgeTarget (pinned (diagramCells (model C)) _⦋1⦌)
        ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zl) = g.edge ∧
      edgeSource (pinned (diagramCells (model C)) _⦋1⦌)
        ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zu) = g.edge ∧
      edgeTarget (pinned (diagramCells (model C)) _⦋1⦌)
        ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zu) = F.edge ∧
      edgeSource (pinned (diagramCells (model C)) _⦋1⦌)
        ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zk) = f₀.edge ∧
      edgeTarget (pinned (diagramCells (model C)) _⦋1⦌)
        ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zk) = g₀.edge := by
  let p := pinPoint (pointCell π 0 0)
  have hp : imageAt (pinnedι _) p =
      (π.app (Local.Index.mk 1 (cellIndex 0 0))).app (op ⦋0⦌) HigherCat.pointVertex :=
    mapPoint_pinnedι_pinPoint _
  have square : ∀ μ, (∀ j : Fin 2, orientedEmpty.Mem
      (((fieldBord (structureClassType 2 (Signs 2))).map
        (cellMap 1 (const ⦋0⦌ ⦋1⦌ j) (𝟙 ⦋1⦌))).app (op ⦋0⦌) μ)) →
      ∃ z : ((orientedMembers h 1).Pins 1 1) _⦋0⦌,
        (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z = μ ∧
        ∀ j : Fin 2, columnAt j
          ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) =
            idleColumn p := fun μ hμ ↦ by
    obtain ⟨K, hK, hKv⟩ := exists_pinned_gridFamily (Y := diagramCells (model C)) (a := 1) (b := 1)
      (n := 0) ((G.app _).app (op ⦋0⦌) μ) (fun _ ↦ idleColumn p) fun j ↦ by
        refine Eq.trans ?_ (congrArg (fun t ↦ t.app (op ⦋0⦌) μ)
          (G.naturality (cellMap 1 (const ⦋0⦌ ⦋1⦌ j) (𝟙 ⦋1⦌))))
        exact ((congrArg (fun t ↦ t.app (op ⦋0⦌) (⟨_, hμ j⟩ :
          (orientedEmpty.toDiagram.obj (Local.Index.mk 1 (cellIndex 0 1))) _⦋0⦌))
            (orientedEmpty_column_value hG hp)).trans (SSet.const_app_vertex _ _)).symm
    obtain ⟨z, hz, hz'⟩ := (orientedMembers h 1).exists_pins hK
    exact ⟨z, hz', fun j ↦ hz ▸ hKv j⟩
  obtain ⟨zl, hzl, hlv⟩ := square lowerMember fun j ↦ column_lowerMember_mem j
  obtain ⟨zu, hzu, huv⟩ := square upperMember fun j ↦ column_upperMember_mem j
  obtain ⟨zk, hzk, hzk'⟩ := (orientedMembers h 1).exists_pins hk'
  have arr : ∀ (z : ((orientedMembers h 1).Pins 1 1) _⦋0⦌) (_ : ∀ j : Fin 2, columnAt j
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = idleColumn p)
      (i : Fin 2), ∃ R : a ⟶ a, rowAt (const ⦋0⦌ ⦋1⦌ i)
        ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = R.edge :=
    fun z hz i ↦ ⟨⟨_,
      (congrArg (markOf _) (startOf_rowAt_of_idleColumns h hz i).1).trans
        ((markOf_pinPoint _).trans ha.symm),
      (congrArg (markOf _) (startOf_rowAt_of_idleColumns h hz i).2).trans
        ((markOf_pinPoint _).trans ha.symm)⟩, rfl⟩
  obtain ⟨F, hF⟩ := arr zl hlv 0
  obtain ⟨g, hg⟩ := arr zl hlv 1
  have hkv' : ∀ j : Fin 2, columnAt j
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zk) = idleColumn p :=
    fun j ↦ hzk.symm ▸ hkv j
  obtain ⟨f₀, hf₀⟩ := arr zk hkv' 0
  obtain ⟨g₀, hg₀⟩ := arr zk hkv' 1
  have hFx : F.edge = levelMap (σ (0 : Fin 1)) p :=
    hF.symm.trans (rowAt_eq_idle_of_mem h hG hp hlv 0 (hzl.symm ▸ lowerRow_lowerMember_mem))
  exact ⟨zl, zu, zk, F, g, f₀, g₀, hzl, hzu, hzk', hzk, hlv, huv, hFx, hF, hg,
    (rowAt_eq_of_members h huv hlv (by rw [hzu, hzl, upperRow_lowerMember])).trans hg,
    (rowAt_eq_idle_of_mem h hG hp huv 1 (hzu.symm ▸ upperRow_upperMember_mem)).trans hFx.symm,
    hf₀, hg₀⟩

/-- **Unit and counit.** If the lower side is the square of a unit moved and the upper one that of
a moved counit, they are a unit and a counit up to isomorphisms of the ends, and their composite
is the comparison of the idle ends once the moved counit closes the unit to the identity. -/
theorem exists_sides_of_frames
    {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    {f₁ : a ⟶ b} {f₂ : b ⟶ a} (adjU : f₁ ⊣ f₂) {F g f₀ g₀ : a ⟶ a} {Kl : F ⟶ g} {Ku : g ⟶ F}
    {K₀ : f₀ ⟶ g₀} {β : g₀ ⟶ f₁ ≫ f₂} [IsIso β] {φ : f₀ ⟶ 𝟙 a} [IsIso φ]
    (hK₀ : K₀ ≫ β = φ ≫ adjU.unit) (i₀ : F ≅ f₀) (γ : g ≅ g₀) {θ : f₁ ≫ f₂ ⟶ f₁ ≫ f₂}
    [IsIso θ] {adj₂ : f₂ ⊣ f₁} (j : F ≅ 𝟙 a) (hlow : Kl ≫ γ.hom = i₀.hom ≫ K₀)
    (hup : γ.inv ≫ Ku ≫ j.hom = β ≫ θ ≫ adj₂.counit)
    (hone : adjU.unit ≫ θ ≫ adj₂.counit = 𝟙 _) :
    ∃ (qd : 𝟙 a ≅ F) (pd : f₁ ≫ f₂ ≅ g) (pb : f₁ ≫ f₂ ≅ g) (qb : 𝟙 a ≅ F),
      Kl = qd.inv ≫ adjU.unit ≫ pd.hom ∧ Ku = pb.inv ≫ adj₂.counit ≫ qb.hom ∧
        Kl ≫ Ku = qd.inv ≫ qb.hom := by
  have hl : Kl = (i₀.hom ≫ φ) ≫ adjU.unit ≫ inv β ≫ γ.inv := by
    rw [Category.assoc, ← reassoc_of% hK₀, IsIso.hom_inv_id_assoc, ← reassoc_of% hlow]
    simp
  have hu : Ku = (γ.hom ≫ β ≫ θ) ≫ adj₂.counit ≫ j.inv := by
    simp only [Category.assoc]
    rw [← reassoc_of% hup]
    simp
  refine ⟨(i₀ ≪≫ asIso φ).symm, (γ ≪≫ asIso β).symm, (γ ≪≫ asIso β ≪≫ asIso θ).symm,
    j.symm, hl, hu, ?_⟩
  rw [hl, hu]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, IsIso.inv_hom_id_assoc, reassoc_of% hone]
  exact (Category.assoc _ _ _).symm

end Rows

end FusionFieldTheory.Extension
