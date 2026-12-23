import Canon.Bridge.Proofs.Export.Higher.Cofinal
import Canon.Bridge.Proofs.InfinityCat.Equivalence.SliceLifting
import Canon.Lemmas.InfinityCat.RightFibrationSpheres
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RightFibrationContractible
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SliceQuasicategory
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SpecialHorn

/-!
# Inner fibrations that are equivalences on spaces of maps

An inner fibration of quasicategories which is surjective on vertices and a weak equivalence on
all spaces of maps is a trivial fibration: the maps it induces on slices over vertices are right
fibrations relative to the slices of the base, with contractible fibres.

## Main results

* `SSet.fibration_of_isRightFibration`: a right fibration of Kan complexes is a Kan fibration.
* `SSet.rlp_of_isHomEquivalence`: the criterion.

See more: Lurie, *Higher topos theory*, Sections 2.1 and 3.1.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace SSet

/-- A right fibration of Kan complexes is a Kan fibration. -/
theorem fibration_of_isRightFibration {Q R : SSet.{u}} [KanComplex Q] [KanComplex R] {π : Q ⟶ R}
    (hπ : IsRightFibration_o π) : Fibration π := by
  have hpt : ∀ {K : SSet.{u}} [KanComplex K], IsRightFibration_o (toPt_o K) := fun {K} _ n i _ ↦
    ⟨fun {f g} _ ↦ by
      obtain ⟨σ, hσ⟩ := KanComplex.hornFilling f
      exact ⟨⟨⟨σ, hσ.symm, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩⟩
  have := hπ.innerFibration
  rw [fibration_iff]
  intro _ _ _ hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  obtain rfl | hi := eq_or_ne i 0
  swap
  · exact hπ n i (Fin.pos_iff_ne_zero.2 hi)
  obtain _ | n := n
  · refine ⟨fun {f g} sq ↦ ?_⟩
    have h : stdSimplex.δ 1 ≫ g = (horn.ι (0 : Fin 2) 1 (by decide) ≫ f) ≫ π := by
      rw [Category.assoc, sq.w, ← Category.assoc, horn.ι_ι]
    obtain ⟨E, hE, hEπ⟩ := exists_edge_lift hπ hpt _ g h
    refine ⟨⟨⟨E, horn.hom_ext' fun j hj ↦ ?_, hEπ⟩⟩⟩
    obtain rfl : j = 1 := by
      revert hj
      fin_cases j <;> simp
    rw [← Category.assoc, horn.ι_ι, hE]
  · refine ⟨fun {f g} sq ↦ ?_⟩
    let q : Q ⟶ (Δ[0] : SSet.{u}) := toPt_o Q
    have hq : InfinityCat.IsRightFibration q := (Export.isRightFibration_iff_o q).2 hpt
    obtain ⟨τ, hτ, hτπ⟩ := exists_lift_horn_zero_of_isEquivalenceEdge f g sq.w (hornFirstEdge n)
      rfl rfl (hq.invStruct_of_degenerate _ (t := q.app _ (Q.δ 1 (f.app _ (hornFirstEdge n))))
        (eq_of_stdSimplex_zero _ _))
    exact ⟨⟨⟨τ, hτ, hτπ⟩⟩⟩

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- A map into the source which lands over a vertex lands in the fibre over it. -/
theorem range_le_vertexFibre {A E B : SSet.{u}} {q : E ⟶ B} {σ : (Δ[0] : SSet.{u}) ⟶ B}
    {k : A ⟶ E} (h : k ≫ q = toPt_o A ≫ σ) : Subcomplex.range k ≤ vertexFibre q σ := by
  rintro m - ⟨z, rfl⟩
  exact ⟨(toPt_o A).app m z, (ConcreteCategory.congr_hom (NatTrans.congr_app h m) z).symm⟩

/-- The fibre of a map lies over its vertex. -/
theorem vertexFibre_ι_comp {E B : SSet.{u}} (q : E ⟶ B) (σ : (Δ[0] : SSet.{u}) ⟶ B) :
    (vertexFibre q σ).ι ≫ q = toPt_o _ ≫ σ := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  obtain ⟨w, hw⟩ := z.2
  exact hw.symm.trans (congrArg (σ.app m) (eq_of_stdSimplex_zero _ _))

/-- The map of spaces of maps on simplices. -/
theorem fibreMap_ι (f : X ⟶ S) (x : (Δ[0] : SSet.{u}) ⟶ X) (y : X _⦋0⦌) :
    fibreMap f x y ≫ (vertexFibre (overVertex.forget (f.app _ y)) (x ≫ f)).ι =
      (vertexFibre (overVertex.forget y) x).ι ≫ overVertex.mapTo f y :=
  Subcomplex.lift_ι _ _

/-- For an inner fibration the map of spaces of maps is a right fibration. -/
theorem isRightFibration_fibreMap [InnerFibration p] (x : (Δ[0] : SSet.{u}) ⟶ X) (y : X _⦋0⦌) :
    IsRightFibration_o (fibreMap p x y) := by
  intro n i hi
  refine ⟨fun {f g} sq ↦ ?_⟩
  obtain ⟨l, hl, hls, hlg⟩ := overVertex.exists_lift_horn_of_innerFibration hi
    (f ≫ (vertexFibre _ x).ι) (toPt_o _ ≫ x) (g ≫ (vertexFibre _ (x ≫ p)).ι)
    (by rw [Category.assoc, vertexFibre_ι_comp]; rfl)
    (by rw [Category.assoc, ← fibreMap_ι, reassoc_of% sq.w])
    (by rw [Category.assoc, vertexFibre_ι_comp]; rfl)
  refine ⟨⟨⟨Subcomplex.lift l (range_le_vertexFibre hls), ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (vertexFibre _ x).ι, Category.assoc, Subcomplex.lift_ι, hl]
  · rw [← cancel_mono (vertexFibre _ (x ≫ p)).ι, Category.assoc, fibreMap_ι,
      ← Category.assoc, Subcomplex.lift_ι, hlg]

/-- An inner fibration of quasicategories that is surjective on vertices and a weak equivalence
on all spaces of maps is a trivial fibration. -/
theorem rlp_of_isHomEquivalence [Quasicategory X] [Quasicategory S] [InnerFibration p]
    (hp : IsHomEquivalence p) (h₀ : Function.Surjective (p.app (op ⦋0⦌))) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp p := by
  have hslice : ∀ y : X _⦋0⦌, (MorphismProperty.monomorphisms SSet.{u}).rlp
      (pullback.lift (overVertex.forget y) (overVertex.mapTo p y)
        (overVertex.mapTo_forget p y).symm :
          overVertex y ⟶ pullback p (overVertex.forget (p.app _ y))) := by
    intro y
    refine IsRightFibration_o.rlp_of_isWeakEquivalence_vertexFibre (fun n i hi ↦ ?_) fun σ ↦ ?_
    · refine ⟨fun {f g} sq ↦ ?_⟩
      obtain ⟨l, hl, hls, hlg⟩ := overVertex.exists_lift_horn_of_innerFibration hi f
        (g ≫ pullback.fst _ _) (g ≫ pullback.snd _ _)
        (by rw [← reassoc_of% sq.w, pullback.lift_fst])
        (by rw [← reassoc_of% sq.w, pullback.lift_snd])
        (by rw [Category.assoc, ← pullback.condition, Category.assoc])
      exact ⟨⟨⟨l, hl, pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, hls])
        (by rw [Category.assoc, pullback.lift_snd, hlg])⟩⟩⟩
    let q : overVertex y ⟶ pullback p (overVertex.forget (p.app _ y)) :=
      pullback.lift (overVertex.forget y) (overVertex.mapTo p y)
        (overVertex.mapTo_forget p y).symm
    let x : (Δ[0] : SSet.{u}) ⟶ X := σ ≫ pullback.fst _ _
    let F := vertexFibre q σ
    have := kanComplex_vertexFibre (isRightFibration_overVertex_forget y) x
    have := kanComplex_vertexFibre (isRightFibration_overVertex_forget (p.app _ y)) (x ≫ p)
    have := fibration_of_isRightFibration (isRightFibration_fibreMap (p := p) x y)
    have hπ := (hp x y).rlp_of_fibration
    let e : (Δ[0] : SSet.{u}) ⟶ (vertexFibre (overVertex.forget (p.app _ y)) (x ≫ p) : SSet.{u}) :=
      Subcomplex.lift (σ ≫ pullback.snd _ _) (range_le_vertexFibre (by
        rw [Category.assoc, ← pullback.condition, ← Category.assoc,
          stdSimplex.isTerminalObj₀.hom_ext (toPt_o _) (𝟙 _), Category.id_comp]))
    have he : e ≫ (vertexFibre (overVertex.forget (p.app _ y)) (x ≫ p)).ι = σ ≫ pullback.snd _ _ :=
      Subcomplex.lift_ι _ _
    have hF : (MorphismProperty.monomorphisms SSet.{u}).rlp (toPt_o (F : SSet.{u})) := by
      intro A B i hi
      refine ⟨fun {f g} _ ↦ ?_⟩
      let f' : A ⟶ (vertexFibre (overVertex.forget y) x : SSet.{u}) :=
        Subcomplex.lift (f ≫ F.ι) (range_le_vertexFibre (by
          rw [← pullback.lift_fst (overVertex.forget y) (overVertex.mapTo p y)
            (overVertex.mapTo_forget p y).symm, Category.assoc, reassoc_of% vertexFibre_ι_comp q σ]
          rfl))
      have sq : CommSq f' i (fibreMap p x y) (toPt_o B ≫ e) := ⟨by
        rw [← cancel_mono (vertexFibre _ (x ≫ p)).ι, Category.assoc, fibreMap_ι,
          ← Category.assoc, Subcomplex.lift_ι]
        simp only [Category.assoc, he]
        rw [← pullback.lift_snd (overVertex.forget y) (overVertex.mapTo p y)
            (overVertex.mapTo_forget p y).symm, reassoc_of% vertexFibre_ι_comp q σ]
        rfl⟩
      have := hπ i hi
      refine ⟨⟨⟨Subcomplex.lift (sq.lift ≫ (vertexFibre _ x).ι) (range_le_vertexFibre ?_), ?_,
        stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩
      · apply pullback.hom_ext
        · rw [Category.assoc, Category.assoc, pullback.lift_fst, vertexFibre_ι_comp,
            ← Category.assoc]
          rfl
        · rw [Category.assoc, Category.assoc, pullback.lift_snd, ← fibreMap_ι,
            sq.fac_right_assoc, Category.assoc, he, Category.assoc]
      · rw [← cancel_mono F.ι, Category.assoc, Subcomplex.lift_ι, ← Category.assoc, sq.fac_left,
          Subcomplex.lift_ι]
    have hw := Canon.IsWeakEquivalence.of_rlp hF
    have e₀ : terminal.from (F : SSet.{u}) = toPt_o _ ≫ terminal.from _ :=
      terminal.hom_ext _ _
    rw [show terminal.from (vertexFibre (pullback.lift _ _ _) σ : SSet.{u}) = _ from e₀]
    have : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
      ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _,
        terminal.hom_ext _ _⟩
    exact hw.comp (.of_isIso _)
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {f g} sq ↦ ?_⟩
  obtain _ | n := n
  · obtain ⟨z, hz⟩ := h₀ (yonedaEquiv g)
    refine ⟨⟨⟨yonedaEquiv.symm z, boundary.hom_ext₀, ?_⟩⟩⟩
    rw [yonedaEquiv_symm_comp, hz, Equiv.symm_apply_apply]
  obtain ⟨τ, hτ, hτp⟩ := exists_lift_boundary_succ_of_slice (p := p) (n := n)
    (fun y f s g h₁ h₂ h₃ ↦ by
      have sq' : CommSq f ∂Δ[n].ι (pullback.lift (overVertex.forget y) (overVertex.mapTo p y)
          (overVertex.mapTo_forget p y).symm) (pullback.lift s g h₃.symm) := ⟨by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst, h₁]
        · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd, h₂]⟩
      have := hslice y _ (MorphismProperty.monomorphisms.infer_property ∂Δ[n].ι)
      exact ⟨sq'.lift, sq'.fac_left,
        by simpa only [Category.assoc, pullback.lift_fst] using
          congrArg (· ≫ pullback.fst _ _) sq'.fac_right,
        by simpa only [Category.assoc, pullback.lift_snd] using
          congrArg (· ≫ pullback.snd _ _) sq'.fac_right⟩)
    f g sq.w
  exact ⟨⟨⟨τ, hτ, hτp⟩⟩⟩

end SSet
