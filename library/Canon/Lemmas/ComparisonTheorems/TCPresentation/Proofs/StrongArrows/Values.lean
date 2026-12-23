/-
Chains whose values at the vertices lie in a part of a quasicategory.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.SegalRows
import Canon.Lemmas.Export.Higher.PullbackMapInvariance
import Canon.Lemmas.InfinityCat.CoCartesianMarkedFibrewise

/-!
# Diagrams with values in a part of a quasicategory

Let `d : A ⟶ B` be the inclusion of a part of a quasicategory that has all objects and, up to
homotopy, all equivalences between them.  Then the isomorphisms between diagrams in `B` whose values
at the vertices lie in `A` are, up to homotopy, all isomorphisms between diagrams.

## Main definitions and results

* `HigherCat.Bridge.valuesPart d J`: the isomorphisms of diagrams with values in a part.
* `HigherCat.Bridge.isWeakEquivalence_valuesPart_ι`: their inclusion is a weak equivalence.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory Limits HomotopicalAlgebra
  SSet.modelCategoryQuillen
open MonoidalClosed (curry uncurry)
open CartesianMonoidalCategory (fst snd lift)
open SSet (Subcomplex Quasicategory)
open InfinityCat (vertexPart)

namespace HigherCat.Bridge

/-- A vertex of a simplicial set as one of its vertex part. -/
def toVertexPart {J : SSet.{u}} (v : J _⦋0⦌) : (vertexPart J : SSet.{u}) _⦋0⦌ :=
  ⟨v, v, ((J.map_id_apply _ v).symm.trans (congrArg (fun φ : ⦋0⦌ ⟶ ⦋0⦌ => J.map φ.op v)
    (SimplexCategory.isTerminalZero.hom_ext _ _)))⟩

/-- The value at a vertex of a map into the maps from `K`. -/
theorem comp_evalAt {K T X : SSet.{u}} (h : T ⟶ (ihom K).obj X) (v : K _⦋0⦌) :
    h ≫ evalAt v X = lift (SSet.const v) (𝟙 T) ≫ uncurry h := by
  rw [evalAt, MonoidalClosed.uncurry_eq h, MonoidalClosed.uncurry_eq (𝟙 _),
    MonoidalCategory.whiskerLeft_id, Category.id_comp, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

/-- Maps into the maps out of the vertices are determined by their values. -/
theorem hom_ext_vertexPart {J T X : SSet.{u}} {f g : T ⟶ (ihom (vertexPart J : SSet.{u})).obj X}
    (h : ∀ v : J _⦋0⦌, f ≫ evalAt (toVertexPart v) X = g ≫ evalAt (toVertexPart v) X) :
    f = g := by
  refine MonoidalClosed.uncurry_injective (SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ ?_)
  rintro ⟨⟨_, v, rfl⟩, t⟩
  have e := h v
  rw [comp_evalAt, comp_evalAt] at e
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e Δ) t

/-- Simplices of the maps out of the vertices are determined by their values. -/
theorem ext_vertexPart {J X : SSet.{u}} {Δ : SimplexCategoryᵒᵖ}
    {x y : ((ihom (vertexPart J : SSet.{u})).obj X).obj Δ}
    (h : ∀ v : J _⦋0⦌, (evalAt (toVertexPart v) X).app Δ x = (evalAt (toVertexPart v) X).app Δ y) :
    x = y := by
  induction Δ using Opposite.rec with | _ Δ => ?_
  induction Δ using SimplexCategory.rec with | _ p => ?_
  refine SSet.yonedaEquiv.symm.injective (hom_ext_vertexPart fun v => ?_)
  refine SSet.yonedaEquiv.injective ?_
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact h v

variable {A B : SSet.{u}} {d : A ⟶ B} {J : SSet.{u}}

/-- The value at a vertex of a restriction to the vertices. -/
theorem evalAt_app_pre {X : SSet.{u}} (v : J _⦋0⦌) {Δ : SimplexCategoryᵒᵖ}
    (x : ((ihom J).obj X).obj Δ) :
    (evalAt (toVertexPart v) X).app Δ (((MonoidalClosed.pre (vertexPart J).ι).app X).app Δ x) =
      (evalAt v X).app Δ x := by
  have e : (MonoidalClosed.pre (vertexPart J).ι).app X ≫ evalAt (toVertexPart v) X =
      evalAt v X := by
    rw [comp_evalAt, ← Category.id_comp ((MonoidalClosed.pre (vertexPart J).ι).app X),
      MonoidalClosed.uncurry_pre_app, evalAt, ← Category.assoc]
    exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp; rfl) (by simp))
  exact congrArg (fun α : (ihom J).obj X ⟶ X => α.app Δ x) e

variable (d J) in
/-- The isomorphisms between diagrams of shape `J` whose values at the vertices come from `A`. -/
noncomputable def valuesPart : (SSet.core ((ihom J).obj B) : SSet.{u}).Subcomplex :=
  ⨅ v : J _⦋0⦌, (Subcomplex.range (SSet.coreMap d)).preimage (SSet.coreMap (evalAt v B))

/-- The values at the vertices come from `A` if each of them does. -/
theorem mem_valuesPart {Δ : SimplexCategoryᵒᵖ} {x : (SSet.core ((ihom J).obj B) : SSet.{u}).obj Δ} :
    x ∈ (valuesPart d J).obj Δ ↔ ∀ v : J _⦋0⦌, ∃ a : (SSet.core A : SSet.{u}).obj Δ,
      d.app Δ a.1 = (evalAt v B).app Δ x.1 := by
  simp only [valuesPart, Subfunctor.iInf_obj, Set.mem_iInter, Subcomplex.preimage_obj,
    Set.mem_preimage, Subfunctor.range_obj, Set.mem_range]
  exact forall_congr' fun v => exists_congr fun a => Subtype.ext_iff

/-- The values at the vertices come from `A` if the restriction to the vertices does. -/
theorem valuesPart_eq_preimage {r : B ⟶ A} (hr : d ≫ r = 𝟙 A) :
    valuesPart d J = (Subcomplex.range (SSet.coreMap
      ((ihom (vertexPart J : SSet.{u})).map d))).preimage
        (SSet.coreMap ((MonoidalClosed.pre (vertexPart J).ι).app B)) := by
  refine Subfunctor.ext (funext fun Δ => Set.ext fun x => mem_valuesPart.trans ⟨fun h => ?_, ?_⟩)
  · refine ⟨(SSet.coreMap ((ihom _).map r)).app Δ
      ((SSet.coreMap ((MonoidalClosed.pre (vertexPart J).ι).app B)).app Δ x),
        Subtype.ext (ext_vertexPart fun v => ?_)⟩
    obtain ⟨a, ha⟩ := h v
    refine (evalAt_app_map _ d _).trans ((congrArg (d.app Δ) (evalAt_app_map _ r _)).trans ?_)
    have e := (evalAt_app_pre v x.1).trans ha.symm
    refine (congrArg (fun z => d.app Δ (r.app Δ z)) e).trans (Eq.trans ?_ e.symm)
    exact congrArg (d.app Δ) (ConcreteCategory.congr_hom (NatTrans.congr_app hr Δ) a.1)
  · rintro ⟨y, hy⟩ v
    refine ⟨(SSet.coreMap (evalAt (toVertexPart v) A)).app Δ y, ?_⟩
    refine (evalAt_app_map _ d y.1).symm.trans (Eq.trans ?_ (evalAt_app_pre v x.1))
    exact congrArg ((evalAt (toVertexPart v) B).app Δ) (congrArg Subtype.val hy)

/-- If `A` has all objects of `B` and, up to homotopy, all equivalences between them, then the
isomorphisms of diagrams with values in `A` are, up to homotopy, all isomorphisms of diagrams. -/
theorem isWeakEquivalence_valuesPart_ι [Quasicategory A] [Quasicategory B] {r : B ⟶ A}
    (hr : d ≫ r = 𝟙 A) (hs : Function.Surjective (d.app (op ⦋0⦌)))
    (hd : IsHomotopyPullback (𝟙 _) (𝟙 _)
      (SSet.coreMap ((ihom (vertexPart J : SSet.{u})).map d))
      (SSet.coreMap ((ihom (vertexPart J : SSet.{u})).map d))) :
    IsWeakEquivalence (valuesPart d J).ι := by
  have := fun (K Q : SSet.{u}) [Quasicategory Q] =>
    SSet.kanComplex_core_of_quasicategory ((ihom K).obj Q)
  let q := SSet.coreMap ((ihom (vertexPart J : SSet.{u})).map d)
  let p := SSet.coreMap ((MonoidalClosed.pre (vertexPart J).ι).app B)
  have : Fibration p := fibration_coreMap_pre _
  have hr' : q ≫ SSet.coreMap ((ihom (vertexPart J : SSet.{u})).map r) = 𝟙 _ := by
    rw [← SSet.coreMap_comp, ← CategoryTheory.Functor.map_comp, hr, CategoryTheory.Functor.map_id,
      SSet.coreMap_id]
  have hm : Mono q := mono_of_mono_fac hr'
  have hq : IsWeakEquivalence q := isWeakEquivalence_of_diag hd fun c => by
    induction c using SSet.π₀.rec with | _ x => ?_
    refine ⟨SSet.π₀.mk ((SSet.coreMap ((ihom _).map r)).app _ x), (SSet.mapπ₀_mk _ _).trans
      (congrArg SSet.π₀.mk (Subtype.ext (ext_vertexPart fun v => ?_)))⟩
    obtain ⟨a, ha⟩ := hs ((evalAt (toVertexPart v) B).app _ x.1)
    refine (evalAt_app_map _ d _).trans ((congrArg (d.app _) (evalAt_app_map _ r _)).trans ?_)
    refine (congrArg (fun z => d.app _ (r.app _ z)) ha.symm).trans (Eq.trans ?_ ha)
    exact congrArg (d.app _) (ConcreteCategory.congr_hom (NatTrans.congr_app hr _) a)
  rw [valuesPart_eq_preimage hr]
  let S := (Subcomplex.range q).preimage p
  let b : (S : SSet.{u}) ⟶ (SSet.core ((ihom (vertexPart J : SSet.{u})).obj A) : SSet.{u}) :=
    (Subcomplex.range q).fromPreimage p ≫ inv (Subcomplex.toRange q)
  have hb : b ≫ q = S.ι ≫ p := by
    rw [← Subcomplex.toRange_ι q, Category.assoc, IsIso.inv_hom_id_assoc]
    rfl
  have sq : IsPullback S.ι b p q := by
    refine IsPullback.mk' hb.symm (fun _ f g h _ => (cancel_mono S.ι).1 h) fun T f g h => ?_
    have hf : Subcomplex.range f ≤ S := by
      rintro Δ _ ⟨t, rfl⟩
      exact ⟨g.app Δ t, congrArg (fun α => α.app Δ t) h.symm⟩
    refine ⟨Subcomplex.lift f hf, rfl, (cancel_mono q).1 ?_⟩
    rw [Category.assoc, hb, ← h]
    rfl
  exact Export.isWeakEquivalence_of_isPullback_cospan (isWeakEquivalence_id _) hq
    (isWeakEquivalence_id _) (f := p) (f' := p) (g := q) (g' := 𝟙 _) (by simp) (by simp) sq
    (IsPullback.of_horiz_isIso ⟨by simp⟩ : IsPullback (𝟙 _) p p (𝟙 _)) rfl hb.symm

end HigherCat.Bridge
