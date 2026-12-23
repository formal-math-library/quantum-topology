/-
Disk algebras with values in locally finitely presentable linear categories.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.ReadingProjections
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.Planes
import Canon.Bridge.Proofs.SkeinHomology.LFPSymMon
import Canon.FactorizationHomology.Coefficient
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.DisjointCover
import Canon.Lemmas.InfinityCat.OperadicNerveMemberEdge

/-!
# The algebra of a compactly generated braided category lands in `LFPOp k`

Let a map on oriented disks be the algebra of a balanced braided category `A` which is locally
finitely presentable, with compact unit and with compact tensor products of compact objects.
Every morphism of families of disks is, up to a path, built from the unit and the multiplication
of planes by composition, projections to members and cancellation of coCartesian morphisms.
Compactness is stable under these, so the algebra takes its values in `LFPOp k`.

## Main results

* `FactorizationHomology.Bridge.range_le_LFPOp_of_isDiskAlgebraOf`: the values.
* `FactorizationHomology.Bridge.exists_LFPOp_of_isDiskAlgebraOf`: the algebra in `LFPOp k`.
-/

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite PrTensor
  PrTensor.PrOp.Fam InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

variable {k : Type w} [CommRing k]
  {𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k}

/-- The families of unions of disks, as objects. -/
abbrev DiskFamObj : Type (w + 2) :=
  {X : OperadicNerve.Fam (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) //
    (fullPart IsDiskFamily.{w}).mem X}

/-- The one-member family of a member. -/
abbrev memberObj (Y : DiskFamObj.{w}) (j : Fin Y.1.1) : DiskFamObj.{w} :=
  ⟨OperadicNerve.Fam.singleObj _ _ (Y.1.2 j), fun _ => Y.2 j⟩

/-- A family of planes. -/
abbrev planesFamObj (n : ℕ) : DiskFamObj.{w} :=
  ⟨planes.{w + 1} n, isDiskFamily_planes n⟩

variable (𝔸) in
/-- The map on the families of unions of disks that a map on disks is. -/
abbrev diskMap : (familyPart IsDiskFamily.{w} : SSet.{w + 2}) ⟶ PrOp.{w} k :=
  𝔸

variable (𝔸) in
/-- The value of a family is locally finitely presentable. -/
def IsLFPValue (X : DiskFamObj.{w}) : Prop :=
  (diskMap 𝔸).app _ (partVertex (P := fullPart IsDiskFamily.{w}) X) ∈ (LFPOp.{w} k).obj (op ⦋0⦌)

variable (𝔸) in
/-- The value of a morphism of families is a compact morphism of locally finitely presentable
categories. -/
def IsLFPMap {X Y : DiskFamObj.{w}} (f : X.1 ⟶ Y.1) : Prop :=
  (diskMap 𝔸).app _ (partEdge (P := fullPart IsDiskFamily.{w}) f).edge ∈ (LFPOp.{w} k).obj (op ⦋1⦌)

/-- The edge of a morphism of families of disks. -/
abbrev diskEdge {X Y : DiskFamObj.{w}} (f : X.1 ⟶ Y.1) :
    (familyPart IsDiskFamily.{w} : SSet.{w + 2}) _⦋1⦌ :=
  (partEdge (P := fullPart IsDiskFamily.{w}) f).edge

variable {X Y Z : DiskFamObj.{w}}

theorem δ_one_app_diskEdge (f : X.1 ⟶ Y.1) :
    (PrOp.{w} k).δ 1 ((diskMap 𝔸).app _ (diskEdge f)) =
      (diskMap 𝔸).app _ (partVertex (P := fullPart IsDiskFamily.{w}) X) :=
  (SSet.δ_naturality_apply (diskMap 𝔸) _ _).symm.trans
    (congrArg _ (partEdge (P := fullPart IsDiskFamily.{w}) f).src_eq)

theorem δ_zero_app_diskEdge (f : X.1 ⟶ Y.1) :
    (PrOp.{w} k).δ 0 ((diskMap 𝔸).app _ (diskEdge f)) =
      (diskMap 𝔸).app _ (partVertex (P := fullPart IsDiskFamily.{w}) Y) :=
  (SSet.δ_naturality_apply (diskMap 𝔸) _ _).symm.trans
    (congrArg _ (partEdge (P := fullPart IsDiskFamily.{w}) f).tgt_eq)

theorem IsLFPMap.target {f : X.1 ⟶ Y.1} (h : IsLFPMap 𝔸 f) : IsLFPValue 𝔸 Y :=
  Set.mem_of_eq_of_mem (δ_zero_app_diskEdge (𝔸 := 𝔸) f).symm
    ((LFPOp.{w} k).map (SimplexCategory.δ 0).op h)

theorem isLFPMap_id (hX : IsLFPValue 𝔸 X) : IsLFPMap 𝔸 (𝟙 X.1) := by
  have e : diskEdge (X := X) (Y := X) (𝟙 X.1) =
      (familyPart IsDiskFamily.{w} : SSet.{w + 2}).σ 0
        (partVertex (P := fullPart IsDiskFamily.{w}) X) :=
    Subtype.ext (edge_id X.1)
  exact Set.mem_of_eq_of_mem
    ((congrArg _ e).trans (SSet.σ_naturality_apply (diskMap 𝔸) _ _))
    ((LFPOp.{w} k).map (SimplexCategory.σ 0).op hX)

theorem exists_triangle (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1) {h : X.1 ⟶ Z.1} (γ : Path h (f ≫ g)) :
    ∃ t : (PrOp.{w} k) _⦋2⦌, (PrOp.{w} k).δ 2 t = (diskMap 𝔸).app _ (diskEdge f) ∧
      (PrOp.{w} k).δ 0 t = (diskMap 𝔸).app _ (diskEdge g) ∧
        (PrOp.{w} k).δ 1 t = (diskMap 𝔸).app _ (diskEdge h) := by
  let T := partTriangle (P := fullPart IsDiskFamily.{w}) f g γ
  exact ⟨(diskMap 𝔸).app _ T.simplex,
    (SSet.δ_naturality_apply (diskMap 𝔸) _ _).symm.trans (congrArg _ T.d₂),
    (SSet.δ_naturality_apply (diskMap 𝔸) _ _).symm.trans (congrArg _ T.d₀),
    (SSet.δ_naturality_apply (diskMap 𝔸) _ _).symm.trans (congrArg _ T.d₁)⟩

theorem IsLFPMap.comp_of_path {f : X.1 ⟶ Y.1} {g : Y.1 ⟶ Z.1} {h : X.1 ⟶ Z.1}
    (γ : Path h (f ≫ g)) (hf : IsLFPMap 𝔸 f) (hg : IsLFPMap 𝔸 g) : IsLFPMap 𝔸 h := by
  obtain ⟨t, h₂, h₀, h₁⟩ := exists_triangle (𝔸 := 𝔸) f g γ
  exact Set.mem_of_eq_of_mem h₁.symm
    (mem_LFPOp_long_edge t (Set.mem_of_eq_of_mem h₂ hf) (Set.mem_of_eq_of_mem h₀ hg))

theorem IsLFPMap.comp {f : X.1 ⟶ Y.1} {g : Y.1 ⟶ Z.1} (hf : IsLFPMap 𝔸 f)
    (hg : IsLFPMap 𝔸 g) : IsLFPMap 𝔸 (f ≫ g) :=
  IsLFPMap.comp_of_path (Path.refl _) hf hg

theorem IsLFPMap.of_path {f h : X.1 ⟶ Y.1} (γ : Path h f) (hf : IsLFPMap 𝔸 f) :
    IsLFPMap 𝔸 h :=
  IsLFPMap.comp_of_path (γ.cast rfl (Category.comp_id f)) hf (isLFPMap_id hf.target)

section Disks

variable (hA : IsDiskAlgebra false false (PrOp.proj k) 𝔸)
include hA

theorem diskMap_comp_proj :
    diskMap 𝔸 ≫ PrOp.proj k = (familyPart IsDiskFamily.{w}).ι ≫ proj _ _ :=
  hA.2.1

/-- A morphism of families that is coCartesian among disks has a coCartesian value. -/
theorem isCoCartesianEdge_app_diskEdge {f : X.1 ⟶ Y.1}
    (hf : IsCoCartesianEdge (proj (Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false)) (OperadicNerve.edge f)) :
    IsCoCartesianEdge (PrOp.proj k) ((diskMap 𝔸).app _ (diskEdge f)) :=
  hA.2.2 _ (isCoCartesianEdge_fullSubcomplex_ι_comp _ _ _ hf)

theorem isLFPMap_of_isCoCartesianEdge {f : X.1 ⟶ Y.1}
    (hf : IsCoCartesianEdge (proj (Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false)) (OperadicNerve.edge f))
    (hX : IsLFPValue 𝔸 X) : IsLFPMap 𝔸 f :=
  mem_LFPOp_of_isCoCartesianEdge _ (isCoCartesianEdge_app_diskEdge hA hf)
    (Set.mem_of_eq_of_mem (δ_one_app_diskEdge f) hX)

theorem isLFPMap_of_comp {f : X.1 ⟶ Y.1} {g : Y.1 ⟶ Z.1}
    (hf : IsCoCartesianEdge (proj (Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false)) (OperadicNerve.edge f))
    (h : IsLFPMap 𝔸 (f ≫ g)) : IsLFPMap 𝔸 g := by
  obtain ⟨t, h₂, h₀, h₁⟩ := exists_triangle (𝔸 := 𝔸) f g (Path.refl (f ≫ g))
  refine Set.mem_of_eq_of_mem h₀.symm
    (mem_LFPOp_of_long_edge t ?_ (Set.mem_of_eq_of_mem h₁ h))
  rw [h₂]
  exact isCoCartesianEdge_app_diskEdge hA hf

omit hA in
theorem isCoCartesianEdge_memberHom (Y : DiskFamObj.{w}) (j : Fin Y.1.1) :
    IsCoCartesianEdge (proj (Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false))
        (OperadicNerve.edge (OperadicNerve.Fam.memberHom Y.1 j)) :=
  CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ (OperadicNerve.Fam.indexFunctor _ _)
    (OperadicNerve.Fam.isConstantOnEdges_indexFunctor _ _) _ (fun _ _ => rfl) _
    (OperadicNerve.Fam.isStrictlyCoCartesian_memberHom _ _)

theorem proj_app_diskEdge_memberHom (Y : DiskFamObj.{w}) (j : Fin Y.1.1) :
    (PrOp.proj k).app _ ((diskMap 𝔸).app _ (diskEdge (X := Y) (Y := memberObj Y j)
      (OperadicNerve.Fam.memberHom Y.1 j))) = (NFin.rho.{w + 2} Y.1.1 j).edge :=
  (congrArg (fun F : (familyPart IsDiskFamily.{w} : SSet.{w + 2}) ⟶ NFin.{w + 2} =>
    F.app _ (diskEdge (X := Y) (Y := memberObj Y j) (OperadicNerve.Fam.memberHom Y.1 j)))
      (diskMap_comp_proj hA)).trans (proj_app_memberHom Y.1 rfl j)

theorem proj_app_partVertex (Y : DiskFamObj.{w}) :
    (PrOp.proj k).app _ ((diskMap 𝔸).app _ (partVertex (P := fullPart IsDiskFamily.{w}) Y)) =
      NFin.pt Y.1.1 :=
  (congrArg (fun F : (familyPart IsDiskFamily.{w} : SSet.{w + 2}) ⟶ NFin.{w + 2} =>
    F.app _ (partVertex (P := fullPart IsDiskFamily.{w}) Y)) (diskMap_comp_proj hA)).trans
      (OperadicNerve.proj_app_vertex Y.1)

/-- The value of a family is locally finitely presentable with those of its members. -/
theorem isLFPValue_of_members (Y : DiskFamObj.{w}) (h : ∀ j, IsLFPValue 𝔸 (memberObj Y j)) :
    IsLFPValue 𝔸 Y :=
  vertex_mem_LFPOp_of_keeps _ (proj_app_partVertex hA Y) fun j =>
    ⟨_, δ_one_app_diskEdge (Y := memberObj Y j) (OperadicNerve.Fam.memberHom Y.1 j),
      isCoCartesianEdge_app_diskEdge hA (isCoCartesianEdge_memberHom Y j),
      proj_app_diskEdge_memberHom hA Y j,
      Set.mem_of_eq_of_mem (δ_zero_app_diskEdge (Y := memberObj Y j)
        (OperadicNerve.Fam.memberHom Y.1 j)) (h j)⟩

/-- The value of a morphism is compact with those of its composites to the members. -/
theorem isLFPMap_of_members {f : X.1 ⟶ Y.1} (hX : IsLFPValue 𝔸 X)
    (h : ∀ j, IsLFPMap 𝔸 (Y := memberObj Y j) (f ≫ OperadicNerve.Fam.memberHom Y.1 j)) :
    IsLFPMap 𝔸 f := by
  refine edge_mem_LFPOp_of_keeps _
    ((congrArg _ (δ_zero_app_diskEdge (𝔸 := 𝔸) f)).trans (proj_app_partVertex hA Y))
    (Set.mem_of_eq_of_mem (δ_one_app_diskEdge f) hX) fun j => ?_
  obtain ⟨t, h₂, h₀, h₁⟩ := exists_triangle (𝔸 := 𝔸) (Z := memberObj Y j) f
    (OperadicNerve.Fam.memberHom Y.1 j) (Path.refl _)
  refine ⟨t, h₂, ?_, ?_, Set.mem_of_eq_of_mem h₁ (h j)⟩
  · rw [h₀]
    exact isCoCartesianEdge_app_diskEdge hA (isCoCartesianEdge_memberHom Y j)
  · rw [h₀]
    exact proj_app_diskEdge_memberHom hA Y j

end Disks

section Algebra

variable {A : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
  (hA : IsDiskAlgebraOf 𝔸 A θ) (hA₀ : IsLocallyFinitelyPresentable.{w} A.carrier)
  (hone : IsFinitelyPresentable.{w} (𝟙_ A.carrier))
  (hten : ∀ a b : A.carrier, IsFinitelyPresentable.{w} a → IsFinitelyPresentable.{w} b →
    IsFinitelyPresentable.{w} (a ⊗ b))

include hA hA₀ hone in
/-- The unit of the algebra is compact. -/
theorem isLFPMap_unitMap :
    IsLFPMap 𝔸 (X := planesFamObj 0) (Y := planesFamObj 1) unitMap.toHom := by
  obtain ⟨-, -, _, hunit, -⟩ := hA.2
  refine Set.mem_of_eq_of_mem (x := 𝔸.app _ (embeddingEdge unitMap)) hunit ?_
  exact (PrOp.edge_mem_LFPOp_iff _).2
    ⟨fun i => i.elim0, fun _ => hA₀, (Hom.isCompact_ofObj_iff _).2 hone⟩

include hA hA₀ hten in
/-- The multiplication of the algebra is compact. -/
theorem isLFPMap_mulMap :
    IsLFPMap 𝔸 (X := planesFamObj 2) (Y := planesFamObj 1) mulMap.toHom := by
  obtain ⟨-, -, tensor, -, ⟨h, a, hmul, -⟩, -⟩ := hA.2
  have e : (Disk2Op.{w + 1} false false : SSet.{w + 2}).δ 0 mulLeftCell =
      Disk2Op.edge mulMap.toHom :=
    Subtype.ext (OperadicNerve.δ_zero_triangle _ _ _)
  refine Set.mem_of_eq_of_mem (x := 𝔸.app _ (Disk2Op.edge mulMap.toHom))
    ((congrArg (𝔸.app _) e.symm).trans ((SSet.δ_naturality_apply 𝔸 _ _).trans
      ((congrArg ((PrOp.{w} k).δ 0) hmul).trans (PrOp.δ_zero_triangle _ _ _)))) ?_
  refine (PrOp.edge_mem_LFPOp_iff _).2 ⟨fun i => ?_, fun _ => hA₀, fun x hx _ => ?_⟩
  · obtain h | h : i = (0 : Fin 2) ∨ i = (1 : Fin 2) := by fin_cases i <;> simp
    all_goals subst h; exact hA₀
  · exact hten _ _ (hx (0 : Fin 2)) (hx (1 : Fin 2))

end Algebra

end FactorizationHomology.Bridge

end
