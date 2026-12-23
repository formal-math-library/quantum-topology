/-
Cocones on first-marked families compared at the fusions.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.AnchorIso
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedDescent
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedDirected

/-!
# Cocones on first-marked families are seen at the fusions

A first-marked family over a surface with one mark maps through the fusion onto the union of its
images, and the morphisms of families lift to the unions.  So two cocones on such families are
isomorphic as soon as they are isomorphic at the fusions, naturally in the unions.

* `Bridge.IsFirstMarkedFamily.isDiskUnion`: their members are unions of marked discs.
* `Bridge.exists_iso_of_fused`: the isomorphism.
-/

universe uE vE w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor

/-- The members of a first-marked family are unions of marked discs. -/
theorem IsFirstMarkedFamily.isDiskUnion {X : coveringClass.{w + 1}.Wide}
    (h : IsFirstMarkedFamily X) :
    coveringClass.{w + 1}.HasMembers MarkedPointSurface.IsDiskUnion X := fun i => by
  refine (h.2 i).symm ▸ ?_
  split
  · exact isDiskUnion_markedPlane
  · exact ⟨1, fun _ => MarkedPointSurface.plane, fun _ => 𝟙 _, fun _ => Or.inl rfl,
      fun a b h => absurd (Subsingleton.elim a b) h,
      eq_univ_of_forall fun x => mem_iUnion.2 ⟨0, x, rfl⟩⟩

variable {P : coveringClass.{w + 1}.Wide → Prop}
  {F : DiskFunctor.{w, w + 1} (C := coveringClass.{w + 1}.Wide) coveringClass.continuous_comp P}
  {hId : ∀ X Y : coveringClass.{w + 1}.Wide, Continuous fun f : X ⟶ Y => (𝟭 _).map f}
  {h₀ : ∀ X, IsFirstMarkedFamily X → P X} {M : CoveredSurface.{w + 1}} {E : Type uE}
  [Category.{vE} E]

/-- **Comparison at the fusions**: isomorphisms at the fusions which commute with the comparisons
of the lifted maps give an isomorphism of cocones on first-marked families. -/
theorem exists_iso_of_fused {q : M.marked.surface} (hq : M.marked.marks = {q})
    {H H' : (F.comap (hC := coveringClass.continuous_comp) (𝟭 _) hId h₀).SliceCocone
      (coveredSingle.obj M) E}
    (e : ∀ (K : {K : CoveredSurface.{w + 1} // IsOneMarkedDiscs K}) (f : K.1 ⟶ M),
      H.leg (markedFusionSystem.src K) (markedFusionSystem.fuse K ≫ coveredSingle.map f) ≅
        H'.leg (markedFusionSystem.src K) (markedFusionSystem.fuse K ≫ coveredSingle.map f))
    (he : ∀ {K K' : {K : CoveredSurface.{w + 1} // IsOneMarkedDiscs K}} (a : K.1 ⟶ K'.1)
      (f' : K'.1 ⟶ M) (f : K.1 ⟶ M) (w : a ≫ f' = f),
      (e K f).hom ≫ (H'.cell (markedFusionSystem.lift a) _ _
          (markedFusionSystem.lift_comp_map w)).hom =
        (H.cell (markedFusionSystem.lift a) _ _ (markedFusionSystem.lift_comp_map w)).hom ≫
          Functor.whiskerLeft _ (e K' f').hom) :
    Nonempty (H ≅ H') := by
  let U := markedUnionSystem M
  let union (X : {X : coveringClass.{w + 1}.Wide // IsFirstMarkedFamily X})
      (f : X.1 ⟶ coveredSingle.obj M) :=
    U.union ⟨X.1, X.2.isDiskUnion⟩ f
  let K X f : {K : CoveredSurface.{w + 1} // IsOneMarkedDiscs K} :=
    ⟨(union X f).1.1, isOneMarkedDiscs_of_hom (union X f).1.2 (union X f).2 hq⟩
  have hlift : ∀ (X : {X : coveringClass.{w + 1}.Wide // IsFirstMarkedFamily X})
      (f : X.1 ⟶ coveredSingle.obj M), ∃ l : X.1 ⟶ (markedFusionSystem.src (K X f)).1,
      l ≫ markedFusionSystem.fuse (K X f) = U.toUnion ⟨X.1, X.2.isDiskUnion⟩ f := fun X f => by
    let c : X.1 ⟶ coveredSingle.obj (K X f).1 := U.toUnion ⟨X.1, X.2.isDiskUnion⟩ f
    obtain ⟨l, hl, -⟩ :=
      (isFusion_fuse (K X f)).existsUnique_comp_eq c.1 X.2.connectedSpace
    exact ⟨⟨l, coversMarks_of_comp_of_exists_index (isFusion_fuse _).exists_index
      (hl.symm ▸ c.2)⟩, FamClass.wide_ext hl⟩
  choose l hl using hlift
  refine SliceCocone.exists_iso_of_anchors (fun X f => markedFusionSystem.src (K X f))
    (fun X f => markedFusionSystem.fuse (K X f) ≫ coveredSingle.map (union X f).2) l
    (fun X f => by rw [← Category.assoc, hl]; exact U.toUnion_comp _ _)
    (fun X f => e (K X f) (union X f).2) fun {X X'} a f' f w => ?_
  obtain ⟨p, hp, hp'⟩ := (U.representatives (P' := coveringClass.{w + 1}.HasMembers
      MarkedPointSurface.IsDiskUnion) fun Y hY _ => hY).exists_repHom
    (D := ⟨X.1, X.2.isDiskUnion⟩) (D' := ⟨X'.1, X'.2.isDiskUnion⟩) a f' f w
  obtain ⟨b, hb, hb'⟩ := U.exists_eq_map (i := union X f) (j := union X' f') p hp'
  let b' : (K X f).1 ⟶ (K X' f').1 := b
  refine ⟨markedFusionSystem.lift b', markedFusionSystem.lift_comp_map hb', ?_, he b' _ _ hb'⟩
  refine FamClass.wide_ext (injective_postcomp (isFusion_fuse (K X' f')).exists_index
    (fun i => (X.2.connectedSpace i).toNonempty) ?_)
  refine congrArg Subtype.val (a₁ := (l X f ≫ markedFusionSystem.lift b') ≫ _)
    (a₂ := (a ≫ l X' f') ≫ markedFusionSystem.fuse (K X' f')) ?_
  refine (Category.assoc _ _ _).trans ((congrArg (l X f ≫ ·)
    (markedFusionSystem.lift_comp b')).trans ?_)
  rw [← Category.assoc, hl, Category.assoc, hl]
  exact (congrArg (fun m => U.toUnion ⟨X.1, X.2.isDiskUnion⟩ f ≫ m) hb).trans hp

end FactorizationHomology.Bridge

end
