/-
Two lifts of one morphism through the caps of a pair of sites are linked.
-/
import Canon.DGGPR.Proofs.StateSpace.Minimal.Presentation
import Canon.DGGPR.StateSpace.Proofs.Linking.Common

/-!
# Lifts through the caps of a pair of sites are linked

Two lifts at one site are linked through two pairs and a lift at the other site; a lift at one
site is linked with a lift at the other, so this covers all lifts.

## Main results

* `FieldTheoryResults.DGGPR.SitePair.linked`.
-/

open BordismB CategoryTheory MonoidalCategory Set DGGPR DGGPR.Finger
open DGGPR.StateSpace (Linked)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {L : CobordismLaws C} {S : DecoratedSurface C} (P : SitePair S)

namespace SitePair

/-- The two orders of the fingers, there and back. -/
theorem comp_swapIso {R : Cob L} (A B : C) (z : R ⟶ ⟨P.double true B A⟩)
    (e : SurfaceIso (P.double true B A) (P.double false A B)) (he : ∀ x, e.toDiffeomorph x = x) :
    (z ≫ Cob.ofIso (L := L) (T := ⟨P.double false A B⟩) e) ≫
        Cob.ofIso (L := L) (T := ⟨P.double true B A⟩) (P.swapIso A B) = z := by
  rw [Category.assoc, Cob.ofIso_comp_ofIso,
    show e.trans (P.swapIso A B) = SurfaceIso.refl (P.double true B A) from
      SurfaceIso.ext_apply fun x => he x]
  exact Category.comp_id z

/-- The composites of a filling of the surface under both fingers are linked. -/
theorem linked_pair (p : ColourPair C) (w : 𝟙_ (Cob L) ⟶ ⟨P.double false p.1.obj p.2.obj⟩)
    {x y : Σ j, 𝟙_ (Cob L) ⟶ P.under j} (hx : x = ⟨firstMember p, w ≫ P.capSecond p⟩)
    (hy : y = ⟨secondMember p, w ≫ P.capFirst p⟩) : Linked P.capSecond P.capFirst x y :=
  .rel _ _ ⟨p, w, hx, hy⟩

/-- **Lifts at the first site are linked.** -/
theorem linked_false (A B : (isProjective C).FullSubcategory)
    (a : 𝟙_ (Cob L) ⟶ P.under (false, A)) (b : 𝟙_ (Cob L) ⟶ P.under (false, B))
    (h : a ≫ P.cap (false, A) = b ≫ P.cap (false, B)) :
    Linked P.capSecond P.capFirst ⟨(false, A), a⟩ ⟨(false, B), b⟩ := by
  obtain ⟨z, z', hz, hz', he⟩ := exists_common_lift (L := L) (P.site false A.obj)
    (P.site false B.obj) (P.site true A.obj) (P.upper false A.obj A.obj)
    (P.upper false B.obj A.obj) (P.upper true A.obj A.obj) (P.upper true A.obj B.obj)
    (fun x => congrFun (P.plane_site false B.obj A.obj) x) (P.disjoint_plane A.obj A.obj)
    (P.mem_component A.obj A.obj)
    ((P.colour_site true A.obj).trans (P.colour_site false A.obj).symm)
    (P.plane_upper false A.obj A.obj)
    ((P.colour_upper false A.obj A.obj).trans (P.colour_site true A.obj).symm)
    (P.plane_upper false B.obj A.obj)
    ((P.colour_upper false B.obj A.obj).trans (P.colour_site true A.obj).symm)
    (P.plane_upper true A.obj A.obj)
    ((P.colour_upper true A.obj A.obj).trans (P.colour_site false A.obj).symm)
    (P.plane_upper true A.obj B.obj)
    ((P.colour_upper true A.obj B.obj).trans (P.colour_site false B.obj).symm)
    (Set.ext fun _ => (P.mem_marks_double false _ _).trans
      (or_left_comm.trans (P.mem_marks_double true _ _).symm))
    (Set.ext fun _ => (P.mem_marks_double false _ _).trans
      (or_left_comm.trans (P.mem_marks_double true _ _).symm)) a b h
  refine .trans _ ⟨(true, A), z ≫ P.capFirst (A, A)⟩ _
    (P.linked_pair (A, A) z (congrArg (Sigma.mk (false, A)) hz.symm) rfl)
    (.symm _ _ (P.linked_pair (B, A) z' (congrArg (Sigma.mk (false, B)) hz'.symm) ?_))
  exact congrArg (Sigma.mk (true, A)) he

/-- **Lifts at the second site are linked.** -/
theorem linked_true (A B : (isProjective C).FullSubcategory)
    (a : 𝟙_ (Cob L) ⟶ P.under (true, A)) (b : 𝟙_ (Cob L) ⟶ P.under (true, B))
    (h : a ≫ P.cap (true, A) = b ≫ P.cap (true, B)) :
    ∃ c : 𝟙_ (Cob L) ⟶ P.under (false, A),
      Linked P.capSecond P.capFirst ⟨(false, A), c⟩ ⟨(true, A), a⟩ ∧
        Linked P.capSecond P.capFirst ⟨(false, A), c⟩ ⟨(true, B), b⟩ := by
  obtain ⟨z, z', hz, hz', he⟩ := exists_common_lift (L := L) (P.site true A.obj)
    (P.site true B.obj) (P.site false A.obj) (P.upper true A.obj A.obj)
    (P.upper true B.obj A.obj) (P.upper false A.obj A.obj) (P.upper false A.obj B.obj)
    (fun x => congrFun (P.plane_site true B.obj A.obj) x)
    (fun x y e => P.disjoint_plane A.obj A.obj y x e.symm)
    (connectedComponent_eq (P.mem_component A.obj A.obj) ▸ mem_connectedComponent)
    ((P.colour_site false A.obj).trans (P.colour_site true A.obj).symm)
    (P.plane_upper true A.obj A.obj)
    ((P.colour_upper true A.obj A.obj).trans (P.colour_site false A.obj).symm)
    (P.plane_upper true B.obj A.obj)
    ((P.colour_upper true B.obj A.obj).trans (P.colour_site false A.obj).symm)
    (P.plane_upper false A.obj A.obj)
    ((P.colour_upper false A.obj A.obj).trans (P.colour_site true A.obj).symm)
    (P.plane_upper false A.obj B.obj)
    ((P.colour_upper false A.obj B.obj).trans (P.colour_site true B.obj).symm)
    (Set.ext fun _ => (P.mem_marks_double true _ _).trans
      (or_left_comm.trans (P.mem_marks_double false _ _).symm))
    (Set.ext fun _ => (P.mem_marks_double true _ _).trans
      (or_left_comm.trans (P.mem_marks_double false _ _).symm)) a b h
  refine ⟨_, P.linked_pair (A, A) _ (congrArg (Sigma.mk (false, A)) (Category.assoc _ _ _).symm)
      (congrArg (Sigma.mk (true, A)) ?_),
    P.linked_pair (A, B) _ (congrArg (Sigma.mk (false, A)) (he.trans (Category.assoc _ _ _).symm))
      (congrArg (Sigma.mk (true, B)) ?_)⟩
  · refine hz.symm.trans (?_ : _ = _)
    exact (congrArg (· ≫ capHom _) (P.comp_swapIso A.obj A.obj z _ fun _ => rfl)).symm.trans
      (Category.assoc _ _ _)
  · refine hz'.symm.trans (?_ : _ = _)
    exact (congrArg (· ≫ capHom _) (P.comp_swapIso A.obj B.obj z' _ fun _ => rfl)).symm.trans
      (Category.assoc _ _ _)

/-- **Two lifts of one morphism through the caps of a pair of sites are linked.** -/
theorem linked (i j : Member C) (a : 𝟙_ (Cob L) ⟶ P.under i) (b : 𝟙_ (Cob L) ⟶ P.under j)
    (h : a ≫ P.cap i = b ≫ P.cap j) : Linked P.capSecond P.capFirst ⟨i, a⟩ ⟨j, b⟩ := by
  have hcap : ∀ x y : Σ k, 𝟙_ (Cob L) ⟶ P.under k, Linked P.capSecond P.capFirst x y →
      x.2 ≫ P.cap x.1 = y.2 ≫ P.cap y.1 := fun x y hxy => by
    induction hxy with
    | rel x y hxy =>
      obtain ⟨p, w, rfl, rfl⟩ := hxy
      exact (Category.assoc _ _ _).trans
        ((congrArg (w ≫ ·) (P.capSecond_comp_cap p)).trans (Category.assoc _ _ _).symm)
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  have mixed : ∀ (A B : (isProjective C).FullSubcategory) (a : 𝟙_ (Cob L) ⟶ P.under (false, A))
      (b : 𝟙_ (Cob L) ⟶ P.under (true, B)), a ≫ P.cap (false, A) = b ≫ P.cap (true, B) →
      Linked P.capSecond P.capFirst ⟨(false, A), a⟩ ⟨(true, B), b⟩ := fun A B a b h => by
    obtain ⟨c, hc, -⟩ := P.linked_true B B b b rfl
    exact .trans _ _ _ (P.linked_false A B a c (h.trans (hcap _ _ hc).symm)) hc
  obtain ⟨_ | _, A⟩ := i <;> obtain ⟨_ | _, B⟩ := j
  · exact P.linked_false A B a b h
  · exact mixed A B a b h
  · exact .symm _ _ (mixed B A b a h.symm)
  · obtain ⟨c, hc, hc'⟩ := P.linked_true A B a b h
    exact .trans _ _ _ (.symm _ _ hc) hc'

end SitePair

end FieldTheoryResults.DGGPR

end
