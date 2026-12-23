/-
Suspended types are homotopy invariant.
-/
import Canon.Lemmas.ComplementaryLemmas.SuspendedType.Suspension
import Canon.Models.FurtherNotions.RealizationWeakEquivalence

/-!
# Suspended types are homotopy invariant

A weak homotopy equivalence of pointed spaces gives a homotopy equivalence of the realised singular
sets, and as their base points are cofibred also one of the suspensions. The coskeleton preserves
homotopies of maps of simplicial sets, so the truncations preserve weak homotopy equivalences.

## Main results

* `ComplementaryLemmas.nonempty_homotopy_cosk_map`: coskeleta of homotopic maps are homotopic.
* `ComplementaryLemmas.isWeakHomotopyEquiv_postnikovTruncation_map`: truncations preserve weak homotopy
  equivalences.
* `ComplementaryLemmas.isWeakHomotopyEquiv_suspension_truncation_map`: so do suspended types.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite FurtherTheory

namespace ComplementaryLemmas

variable {X Y : SSet.{u}} {N : ℕ}

/-- Maps into an `N`-coskeletal target are equal if they agree after a map that is bijective up to
degree `N`. -/
theorem eq_of_isCoskeletal {A B : SSet.{u}} [SimplicialObject.IsCoskeletal X N]
    {i : A ⟶ B} (hi : ∀ k : ℕ, k ≤ N → Function.Bijective (i.app (op ⦋k⦌))) {σ τ : B ⟶ X}
    (h : i ≫ σ = i ≫ τ) : σ = τ := by
  let L := (SimplexCategory.Truncated.inclusion N).op
  have he : ∀ φ : B ⟶ X, Functor.homEquivOfIsRightKanExtension X (𝟙 (L ⋙ X)) B φ =
      Functor.whiskerLeft L φ := fun φ => by simp [Functor.homEquivOfIsRightKanExtension]
  refine (Functor.homEquivOfIsRightKanExtension X (𝟙 (L ⋙ X)) B).injective ?_
  rw [he, he]
  refine NatTrans.ext (funext ?_)
  rintro ⟨⟨d, hd⟩⟩
  induction d using SimplexCategory.rec with | _ k =>
  refine ConcreteCategory.hom_ext _ _ fun b => ?_
  obtain ⟨a, rfl⟩ := (hi k hd).2 b
  exact ConcreteCategory.congr_hom (congr_app h (op ⦋k⦌)) a

/-- The coskeleton preserves homotopies. -/
theorem nonempty_homotopy_cosk_map {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    Nonempty (SSet.Homotopy ((SimplicialObject.cosk N).map f : _ ⟶ _)
      ((SimplicialObject.cosk N).map g)) := by
  have hi : ∀ k ≤ N, Function.Bijective ((coskUnit N X ▷ Δ[1]).app (op ⦋k⦌)) := fun k hk =>
    (bijective_coskUnit N X hk).prodMap Function.bijective_id
  obtain ⟨K, hK⟩ := exists_extension_of_isCoskeletal (N := N) (coskUnit N X ▷ Δ[1]) hi
    (H.h ≫ coskUnit N Y)
  have h : ∀ (ι : ∀ {X : SSet.{u}}, X ⟶ X ⊗ Δ[1]) (e : X ⟶ Y),
      ι ≫ coskUnit N X ▷ Δ[1] = coskUnit N X ≫ ι → ι ≫ H.h = e →
        ι ≫ K = (SimplicialObject.cosk N).map e := fun ι e hι he =>
    eq_of_isCoskeletal (N := N) (fun k hk => bijective_coskUnit N X hk) (by
      rw [← reassoc_of% hι, hK, reassoc_of% he]
      exact (SimplicialObject.coskAdj N).unit.naturality e)
  exact ⟨{ h := K
           h₀ := h SSet.ι₀ f (SSet.ι₀_comp _).symm H.h₀
           h₁ := h SSet.ι₁ g (SSet.ι₁_comp _).symm H.h₁
           rel := by
            ext _ ⟨⟨_, hx⟩, _⟩
            simp at hx }⟩

/-- The coskeleton preserves weak equivalences of Kan complexes. -/
theorem isWeakEquivalence_cosk_map [SSet.KanComplex X] [SSet.KanComplex Y] {f : X ⟶ Y}
    (hf : HigherCat.IsWeakEquivalence f) :
    HigherCat.IsWeakEquivalence ((SimplicialObject.cosk N).map f : _ ⟶ _) := by
  have key : ∀ {X Y : SSet.{u}} {f g : X ⟶ Y},
      HigherCat.HomotopyClass.mk f = HigherCat.HomotopyClass.mk g →
        HigherCat.HomotopyClass.mk ((SimplicialObject.cosk N).map f : _ ⟶ _) =
          HigherCat.HomotopyClass.mk ((SimplicialObject.cosk N).map g) := fun h =>
    congrArg (Quot.lift (fun f => HigherCat.HomotopyClass.mk ((SimplicialObject.cosk N).map f))
      fun _ _ ⟨H⟩ => Quot.sound (nonempty_homotopy_cosk_map H)) h
  obtain ⟨g, h₁, h₂⟩ := hf.exists_homotopyInverse
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _ ((SimplicialObject.cosk N).map g) ?_ ?_
  · rw [← Functor.map_comp, key h₁, CategoryTheory.Functor.map_id]
  · rw [← Functor.map_comp, key h₂, CategoryTheory.Functor.map_id]

/-- A homotopy equivalence is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquiv_of_isHomotopyEquiv {S T : Type u} [TopologicalSpace S]
    [TopologicalSpace T] {f : C(S, T)} (hf : f.IsHomotopyEquiv) : f.IsWeakHomotopyEquiv := by
  obtain ⟨g, h₁, h₂⟩ := hf
  exact Export.isWeakHomotopyEquiv_of_homotopic f g h₁ h₂

/-- **The Postnikov truncations preserve weak homotopy equivalences.** -/
theorem isWeakHomotopyEquiv_postnikovTruncation_map (m : ℕ) {X Y : PointedTopCat.{u}} {f : X ⟶ Y}
    (hf : f.right.hom.IsWeakHomotopyEquiv) :
    ((postnikovTruncation m).map f).right.hom.IsWeakHomotopyEquiv :=
  isWeakHomotopyEquiv_of_isHomotopyEquiv (CobordismProgram.Realization.isHomotopyEquiv_toTop_map
    (isWeakEquivalence_cosk_map ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
      (FurtherNotions.isWeakEquivalence_toSSet_map hf))))

/-- The suspension of a pointed map that is a homotopy equivalence is a homotopy equivalence, when
the base points are cofibred. -/
theorem isHomotopyEquiv_suspension_map {X Y : PointedTopCat.{u}} {f : X ⟶ Y}
    (hX : Topology.Cofibred ({X.pt} : Set X.right)) (hY : Topology.Cofibred ({Y.pt} : Set Y.right))
    (hf : f.right.hom.IsHomotopyEquiv) :
    (PointedTopCat.suspension.map f).right.hom.IsHomotopyEquiv := by
  obtain ⟨g, h₁, h₂⟩ := hf
  obtain ⟨e, he⟩ := Checks.ClassifyingSpace.exists_basedHomotopyEquiv_of_map hX hY f.right.hom
    (PointedTopCat.hom_pt f) g h₁ h₂
  let g' : Y ⟶ X := Under.homMk (TopCat.ofHom e.invFun.1) (by
    ext
    exact e.invFun.2)
  have h₁ := e.left_inv
  have h₂ := e.right_inv
  rw [he] at h₁ h₂
  change PointedTopCat.homotopic (f ≫ g') (𝟙 X) at h₁
  change PointedTopCat.homotopic (g' ≫ f) (𝟙 Y) at h₂
  refine ⟨(PointedTopCat.suspension.map g').right.hom, ?_, ?_⟩
  · have h := PointedTopCat.homotopic_suspension_map h₁
    rw [Functor.map_comp, CategoryTheory.Functor.map_id] at h
    exact h.map (·.toHomotopy)
  · have h := PointedTopCat.homotopic_suspension_map h₂
    rw [Functor.map_comp, CategoryTheory.Functor.map_id] at h
    exact h.map (·.toHomotopy)

/-- **Suspended types are homotopy invariant.** A pointed map that is a weak homotopy equivalence
stays one after the realisation of the singular set, the suspension and a truncation. -/
theorem isWeakHomotopyEquiv_suspension_truncation_map (m : ℕ) {X Y : PointedTopCat.{u}} {f : X ⟶ Y}
    (hf : f.right.hom.IsWeakHomotopyEquiv) :
    ((singularRealization ⋙ PointedTopCat.suspension ⋙ postnikovTruncation m).map
      f).right.hom.IsWeakHomotopyEquiv :=
  isWeakHomotopyEquiv_postnikovTruncation_map m (isWeakHomotopyEquiv_of_isHomotopyEquiv
    (isHomotopyEquiv_suspension_map (cofibred_realizationPoint _) (cofibred_realizationPoint _)
      (CobordismProgram.Realization.isHomotopyEquiv_toTop_map
        ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
          (FurtherNotions.isWeakEquivalence_toSSet_map hf)))))

end ComplementaryLemmas

end
