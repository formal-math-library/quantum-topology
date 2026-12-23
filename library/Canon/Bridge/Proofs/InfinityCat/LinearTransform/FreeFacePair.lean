import Canon.Bridge.Proofs.InfinityCat.LinearTransform.FreeCounit
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.UnitColour
import Canon.Lemmas.InfinityCat.FreeModuleArrowsRestriction

/-!
# Face pairs over a unit

In the homotopy category a face pair can be moved along equivalences of its faces.  In a monoidal
infinity-category over itself every object is, up to equivalence, the product of an entry with a
unit object, hence it and the unit are the faces of an object over `[1]` (Lurie, *Higher algebra*,
Proposition 4.2.2.9 and Remark 4.1.1.20).

## Main results

* `InfinityCat.FacePair.exists_of_isos`: face pairs move along equivalences.
* `InfinityCat.leftModuleOfFunctor.exists_facePair_unit`: the face pair over a unit.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

/-- A coCartesian edge followed by an equivalence of the fibre is coCartesian, over the same
edge. -/
private theorem exists_coCartesian_comp {D : Type u} [Category.{0} D] {X : SSet.{u}}
    [Quasicategory X] {q : X ⟶ nerve D} (hq : InnerFibration q) {t : (nerve D) _⦋0⦌}
    {a : X _⦋0⦌} {b c : (fibre q t : SSet.{u}) _⦋0⦌} {e : Edge a b.1}
    (he : IsCoCartesianEdge q e.edge)
    (i : HomotopyCategory.mk (V := (truncation 2).obj (fibre q t : SSet.{u})) b ≅
      HomotopyCategory.mk c) :
    ∃ k : Edge a c.1, q.app _ k.edge = q.app _ e.edge ∧ IsCoCartesianEdge q k.edge := by
  have := quasicategory_fibre q t
  obtain ⟨s, hs⟩ := TwoCells.exists_homMk_eq i.hom
  let s' := s.map (fibre q t).ι
  have hinv : IsIso (HomotopyCategory.homMk s'.toTruncated) := by
    have : IsIso (HomotopyCategory.homMk s.toTruncated) := hs ▸ inferInstance
    exact Functor.map_isIso (mapHomotopyCategory ((truncation 2).map (fibre q t).ι))
      (HomotopyCategory.homMk s.toTruncated)
  obtain ⟨k, hk⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk s'.toTruncated)
  obtain ⟨T⟩ := (TwoCells.nonempty_compStruct_iff e s' k).2 hk.symm
  refine ⟨k, ?_, IsCoCartesianEdge.comp_of_homMk_eq hq hk.symm he
    (isCoCartesianEdge_of_isInvertibleEdge hq s'
      ((SSet.isInvertibleEdge_iff_isIso_homMk s').2 hinv))⟩
  let ε : Edge (q.app _ a) t := Edge.mk (q.app _ e.edge) (e.map q).src_eq
    ((e.map q).tgt_eq.trans ((vertex_mem_fibre_iff q _ _).1 b.2))
  let κ : Edge (q.app _ a) t := Edge.mk (q.app _ k.edge) (k.map q).src_eq
    ((k.map q).tgt_eq.trans ((vertex_mem_fibre_iff q _ _).1 c.2))
  have hid : q.app _ s'.edge = (Edge.id t).edge :=
    (congrArg (fun φ : (fibre q t : SSet.{u}) ⟶ _ => φ.app _ s.edge) (fibre_ι_comp q t)).trans
      (const_app_one _ _)
  let C : Edge.CompStruct ε (Edge.id t) κ :=
    Edge.CompStruct.mk (q.app _ T.simplex) (T.map q).d₂ ((T.map q).d₀.trans hid) (T.map q).d₁
  exact (congrArg Edge.edge (nerve.homEquiv.injective
    (((congrArg (nerve.homEquiv ε ≫ ·) (nerve.homEquiv_id t)).trans (Category.comp_id _)).symm.trans
      (nerve.homEquiv_comp C)))).symm

/-- **Face pairs move along equivalences of the faces.** -/
theorem FacePair.exists_of_isos {M : SSet.{u}} [Quasicategory M] {q : M ⟶ NDelta.{u} 1}
    (hq : InnerFibration q) {y : (fibre q (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌}
    {v₀ v₁ w₀ w₁ : (fibre q (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌}
    (E : FacePair q y v₀ v₁)
    (i₀ : HomotopyCategory.mk
      (V := (truncation 2).obj (fibre q (NDelta.pt fun _ => ⦋0⦌) : SSet.{u})) v₀ ≅
        HomotopyCategory.mk w₀)
    (i₁ : HomotopyCategory.mk
      (V := (truncation 2).obj (fibre q (NDelta.pt fun _ => ⦋0⦌) : SSet.{u})) v₁ ≅
        HomotopyCategory.mk w₁) :
    Nonempty (FacePair q y w₀ w₁) := by
  obtain ⟨k₀, h₀, c₀⟩ := exists_coCartesian_comp hq E.isCoCartesian_face₀ i₀
  obtain ⟨k₁, h₁, c₁⟩ := exists_coCartesian_comp hq E.isCoCartesian_face₁ i₁
  exact ⟨⟨k₀, k₁, h₀.trans E.app_face₀, h₁.trans E.app_face₁, c₀, c₁⟩⟩

namespace leftModuleOfFunctor

open Operators SymmetricMonoidalInfinityCategory

variable {𝒜 : SymmetricMonoidalInfinityCategory.{u}}

/-- **An object and a unit are the faces of an object over `[1]`.** -/
theorem exists_facePair_unit
    {v₀ v : (tensoredUnderlying (associativeMonoidal 𝒜.proj)
      (toAlgebra (associativeMonoidal 𝒜.proj) (𝟙 _)) : SSet.{u}) _⦋0⦌}
    (j : (markedColours (IsMonoidalFunctor.id (associativeMonoidal 𝒜.proj)).1).obj
      (HomotopyCategory.mk v₀) ≅ 𝟙_ _) :
    ∃ y, Nonempty (FacePair
      (toAlgebra (associativeMonoidal 𝒜.proj) (𝟙 _) ≫ associativeMonoidal 𝒜.proj) y v₀ v) := by
  let pA := associativeMonoidal 𝒜.proj
  have hi := IsMonoidalFunctor.id pA
  have hp := isDeltaMonoidal_associativeMonoidal (hq := 𝒜.isSymmetricMonoidal) 𝒜.proj
  have hpc := hp.isCoCartesianFibration
  have hM := hi.isLeftTensored_module hp hp
  have := hpc.1
  have hMi : InnerFibration (toAlgebra pA (𝟙 _) ≫ pA) := hM.isCoCartesianFibration.1
  have := quasicategory_nDelta_one.{u}
  have : Quasicategory (leftModuleOfFunctor pA (𝟙 (associativeMonoidalTotal 𝒜.proj))) :=
    quasicategory_of_innerFibration (toAlgebra pA (𝟙 _) ≫ pA)
  have : Quasicategory (tensoredUnderlying pA (toAlgebra pA (𝟙 _)) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (deltaUnderlying 1 pA : SSet.{u}) := quasicategory_fibre _ _
  let mA := markedColours hi.1
  let eA := entryColours (g := 𝟙 (associativeMonoidalTotal 𝒜.proj)) hi.1
  have : mA.IsEquivalence := isEquivalence_markedColours hi
  have : eA.IsEquivalence := isEquivalence_entryColours_id
  obtain ⟨T₀, D₀, H, K, hTe, ⟨hH, H₀, H₁⟩, hK, K₀, K₁⟩ := hM.exists_transports
  let T : (fibre (toAlgebra pA (𝟙 _) ≫ pA) (NDelta.pt.{u} fun _ : Fin 1 => ⦋1⦌) : SSet.{u}) ⟶
    (tensoredUnderlying pA (toAlgebra pA (𝟙 _)) : SSet.{u}) := T₀.hom
  obtain ⟨-, -, Ψ, -, W, W₀, W₁, hW⟩ := id hTe
  let Φ := CartesianMonoidalCategory.lift
    (fibreMap (toAlgebra pA (𝟙 _)) rfl (NDelta.pt.{u} fun _ : Fin 1 => ⦋1⦌)) T
  obtain ⟨a, ha⟩ := HomotopyCategory.mk_surjective (eA.objPreimage (mA.obj (HomotopyCategory.mk v)))
  let y := Ψ.app _ (a, v₀)
  let ξ : Edge (Φ.app _ y) (a, v₀) := MapEdge.component W W₀ W₁ (a, v₀)
  have hξ : IsInvertibleEdge ξ := isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hW _)
  have hξ₁ := (SSet.isInvertibleEdge_iff_isIso_homMk _).1
    ((isInvertibleEdge_iff_edge _).1 (hξ.map (CartesianMonoidalCategory.fst _ _)))
  have hξ₂ := (SSet.isInvertibleEdge_iff_isIso_homMk _).1
    ((isInvertibleEdge_iff_edge _).1 (hξ.map (CartesianMonoidalCategory.snd _ _)))
  let E := FacePair.ofTransports hH H₀ H₁ hK K₀ K₁ y
  let i₀ : HomotopyCategory.mk (V := (truncation 2).obj
      (tensoredUnderlying pA (toAlgebra pA (𝟙 _)) : SSet.{u})) (T.app _ y) ≅
        HomotopyCategory.mk v₀ :=
    @asIso _ _ _ _ _ hξ₂
  let θ : eA.obj (HomotopyCategory.mk (entry.app _ y)) ≅ mA.obj (HomotopyCategory.mk v) :=
    eA.mapIso (@asIso _ _ _ _ _ hξ₁) ≪≫ eqToIso (congrArg eA.obj ha) ≪≫ eA.objObjPreimageIso _
  let i₁ := mA.preimageIso (actionIso hi hpc E ≪≫ (θ ⊗ᵢ (mA.mapIso i₀ ≪≫ j)) ≪≫ ρ_ _)
  exact ⟨y, FacePair.exists_of_isos hMi E i₀ i₁⟩

end leftModuleOfFunctor

end InfinityCat
