import Canon.AlgebraicTopology.Quasicategory.CommMon.Grouplike
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.ProductCone
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesLimits
import Canon.Lemmas.InfinityCat.OrdinaryMonads.Nerve
import Canon.Lemmas.FurtherNotions.InfinityTests.FiniteCoproducts

/-!
# Products in a category are products in its nerve

A limit cone on a discrete diagram in a category is a product cone in the homotopy category of its
nerve, that is, it stays a limit in the homotopy categories of all functor quasicategories.  So a
commutative monoid or group in a category, given by its powers as a functor on finite based sets,
is a commutative monoid or group object of the nerve, and of every quasicategory to which the nerve
maps by a functor that preserves products.

See more: Lurie, *Higher algebra*, Section 2.4.2.

## Main definitions and results

* `ComplementaryLemmas.isProductCone_nerve`: products in a category are products in its nerve.
* `ComplementaryLemmas.segalNerve`: a functor on finite based sets, as a map from their nerve.
* `ComplementaryLemmas.isSegalCommMonoid_segalNerve_comp`: commutative monoids.
* `ComplementaryLemmas.isSegalCommGroup_segalNerve_comp`: commutative groups.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.DiscreteDiagram

noncomputable section

namespace ComplementaryLemmas

variable {D : Type (max u v)} [Category.{v} D]

/-- The objects of a product in a category have a limit cone in its nerve. -/
theorem exists_isFinalCone_nerve {S : Type (max u v)} {A : S → D} {c : Fan A} (hc : IsLimit c) :
    ∃ (k : sset S ⊗ Δ[1] ⟶ nerve D) (y : (nerve D) _⦋0⦌),
      ι₁ ≫ k = hom (fun s => nerveEquiv.symm (A s)) ∧ ι₀ ≫ k = SSet.const y ∧ IsFinalCone k y := by
  have : (sset S).op.HasDimensionLT 1 := inferInstanceAs ((sset S).HasDimensionLT 1)
  let p : sset S ⟶ nerve D := hom (fun s => nerveEquiv.symm (A s))
  let i := SSet.nerveOppositeIso D
  let q : (sset S).op ⟶ nerve Dᵒᵖ := opFunctor.map p ≫ i.inv
  have hq : q ≫ i.hom = opFunctor.map p := by simp [q]
  obtain ⟨c', hc', -⟩ := exists_isColimitCocone_of_isColimit_cofan.{v, u} q (a := op c.pt)
    (α := fun k => (c.proj (opObjEquiv k)).op) (Fan.IsLimit.op hc)
  obtain ⟨c'', -, -, hc''⟩ := mapsToColimit_of_isIso i.hom hc'
  exact FoundationalLemmas.SigmaInfinity.exists_isFinalCone_of_coconeSpace p (hq ▸ ⟨c'', hc''⟩)

/-- The projections of a product in a category form a product in the homotopy category of its
nerve. -/
theorem isHomotopyProduct_nerve {S : Type (max u v)} {A : S → D} {c : Fan A} (hc : IsLimit c) :
    DiscreteDiagram.IsHomotopyProduct fun s => nerve.edgeMk (c.proj s) := by
  intro w
  obtain ⟨w, rfl⟩ := nerveEquiv.symm.surjective w
  let Φ := nerveToHo (C := D)
  have h := (nonempty_isLimit_iff_bijective c).1 ⟨hc⟩ w
  refine ⟨fun v v' hv => ?_, fun m => ?_⟩
  · obtain ⟨f, rfl⟩ := Φ.map_surjective (X := w) (Y := c.pt) v
    obtain ⟨f', rfl⟩ := Φ.map_surjective (X := w) (Y := c.pt) v'
    refine congrArg Φ.map (h.1 (funext fun s => Φ.map_injective ?_))
    exact (Φ.map_comp _ _).trans ((congrFun hv s).trans (Φ.map_comp _ _).symm)
  · choose g hg using fun s => Φ.map_surjective (X := w) (Y := A s) (m s)
    obtain ⟨f, hf⟩ := h.2 g
    exact ⟨Φ.map f, funext fun s => (Φ.map_comp _ _).symm.trans
      ((congrArg Φ.map (congrFun hf s)).trans (hg s))⟩

/-- **Products in a category are products in its nerve.** -/
theorem isProductCone_nerve {ι : Type} {F : Discrete ι ⥤ D} {c : Cone F} (hc : IsLimit c) :
    IsProductCone ((nerveToHomotopyCategory D).mapCone c) := by
  let A : ULift.{max u v} ι → D := fun s => F.obj ⟨s.down⟩
  let c' : Fan A := Fan.mk c.pt fun s => c.π.app ⟨s.down⟩
  obtain ⟨hc'⟩ : Nonempty (IsLimit c') := (nonempty_isLimit_iff_bijective c').2 fun z =>
    (EquivLike.comp_bijective _ (Equiv.piCongrLeft' _ Equiv.ulift.symm)).2
      ((nonempty_isLimit_iff_bijective c).1 ⟨hc⟩ z)
  let e (i : ι) : SSet.Edge (X := nerve D) (nerveEquiv.symm c.pt) (nerveEquiv.symm (F.obj ⟨i⟩)) :=
    nerve.edgeMk (c.π.app ⟨i⟩)
  refine (isProductCone_iff_bijective _).2 ((isProductCone_iff_bijective (edgeFan e)).1 ?_)
  obtain ⟨h, h₀, h₁, hh⟩ := exists_cone fun s : ULift.{max u v} ι => e s.down
  obtain ⟨k, y, k₁, k₀, hk⟩ := exists_isFinalCone_nerve hc'
  exact (isProductCone_edgeFan_iff_isFinalCone h₀ h₁ hh).2
    (isFinalCone_of_isHomotopyProduct hh (isHomotopyProduct_nerve hc') k₁ k₀ hk)

/-- Product cones are limit cones in the homotopy category. -/
theorem nonempty_isLimit_of_isProductCone {C : SSet.{u}} [Quasicategory C] {ι : Type}
    {F : Discrete ι ⥤ hoFunctor.obj C} {c : Cone F} : IsProductCone c → Nonempty (IsLimit c) := by
  refine cone_induction (motive := fun c => IsProductCone c → Nonempty (IsLimit c))
    (fun e hc => (nonempty_isLimit_iff_bijective _).2 fun z => ?_) c
  obtain ⟨w, rfl⟩ := Truncated.HomotopyCategory.mk_surjective z
  exact (EquivLike.comp_bijective _ (Equiv.piCongrLeft' _ Equiv.ulift.symm)).1
    (isHomotopyProduct_of_map_constFunctor ((isProductCone_edgeFan_iff_forall e).1 hc _) w)

/-- A functor on finite based sets, as a map from their nerve. -/
def segalNerve {D : Type u} [Category.{v} D] (G : FinBasedSet.Skel ⥤ D) :
    nerve (AsSmall.{max u v} FinBasedSet.Skel) ⟶ nerve D where
  app _ := ↾fun x => ((AsSmall.down ⋙ G).mapComposableArrows _).obj x

section Segal

variable (G : FinBasedSet.Skel ⥤ D)

/-- The diagram of a functor on finite based sets in the homotopy category is the functor. -/
theorem segalDiagram_segalNerve :
    segalDiagram (segalNerve G) = G ⋙ nerveToHomotopyCategory D :=
  Arrow.functor_ext fun _ _ f => Truncated.HomotopyCategory.congr_arrowMk_homMk
    ((nerve.edgeMk (AsSmall.up.map f)).map (segalNerve G)).toTruncated
    (nerve.edgeMk (G.map f)).toTruncated
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The diagram of the image of a functor on finite based sets. -/
theorem segalDiagram_segalNerve_comp {Y : SSet.{max u v}} (F : nerve D ⟶ Y) :
    segalDiagram (segalNerve G ≫ F) =
      G ⋙ nerveToHomotopyCategory D ⋙ (hoFunctor.map F).toFunctor := by
  rw [← Functor.assoc, ← segalDiagram_segalNerve]
  simp only [segalDiagram, Functor.map_comp, Cat.Hom.comp_toFunctor, Functor.assoc]

variable {Y : SSet.{max u v}} {F : nerve D ⟶ Y} (hF : PreservesProductCones F)
  (hG : ∀ n : ℕ, Nonempty (IsLimit
    (G.mapCone (Fan.mk (show FinBasedSet.Skel from n) (FinBasedSet.rho n)))))

include hF hG

/-- **Commutative monoids in a category give commutative monoid objects** of a quasicategory to
which its nerve maps by a functor that preserves products. -/
theorem isSegalCommMonoid_segalNerve_comp : IsSegalCommMonoid (segalNerve G ≫ F) := fun n => by
  rw [segalDiagram_segalNerve_comp]
  have h := hF (Fin n) _ _ (isProductCone_nerve (hG n).some)
  exact (isProductCone_iff_bijective _).2 ((isProductCone_iff_bijective _).1 h)

/-- **Commutative groups in a category give commutative group objects** of a quasicategory to
which its nerve maps by a functor that preserves products. -/
theorem isSegalCommGroup_segalNerve_comp [Quasicategory Y] (hG₂ : Nonempty (IsLimit
    (BinaryFan.mk (G.map (FinBasedSet.rho 2 0)) (G.map (FinBasedSet.fold 2))))) :
    IsSegalCommGroup (segalNerve G ≫ F) := by
  refine ⟨isSegalCommMonoid_segalNerve_comp G hF hG, ?_⟩
  obtain ⟨l⟩ := nonempty_isLimit_of_isProductCone (hF _ _ _ (isProductCone_nerve hG₂.some))
  rw [IsGrouplike, segalDiagram_segalNerve_comp]
  exact ⟨isLimitMapConeBinaryFanEquiv (nerveToHomotopyCategory D ⋙ (hoFunctor.map F).toFunctor)
    _ _ l⟩

end Segal

end ComplementaryLemmas

end
