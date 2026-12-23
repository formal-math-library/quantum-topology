/-
Extended diagrams over contractible homotopy final indices of equivalences.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Gaps.Diagrams
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Fibred
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.InvertibleDiagram
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.UliftNerve

/-!
# Diagrams of equivalences on homotopy final contractible indices

A diagram that sends the arrows of a homotopy final subcategory with weakly contractible nerve to
equivalences has a colimit; a cocone under it is a colimit cocone when its legs there are
equivalences, and conversely the legs of a colimit cocone there are equivalences. So a diagram is
extended along `j` if over each object it has such a subcategory of objects with equivalences to
it.

## Main results

* `FactorizationHomology.Bridge.isColimitCylinder_cone_of_final`
* `FactorizationHomology.Bridge.IsExtendedAlong.isEquivalenceEdge_hom`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial Limits Canon

universe u

namespace FactorizationHomology.Bridge

variable {A B : Type} [SmallCategory A] [SmallCategory B] {X : SSet.{u}} [SSet.Quasicategory X]

/-- Equal simplices give equivalences together. -/
theorem isEquivalenceEdge_mk'_congr {Y : SSet.{u}} {x y : Y _⦋1⦌} (h : x = y)
    (hx : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' x)) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' y) := by
  subst h; exact hx

/-- A diagram inverts a functor when it sends all arrows in its image to equivalences. -/
def Inverts (f : SSet.uliftFunctor.{u, 0}.obj (nerve B) ⟶ X) (Φ : A ⥤ B) : Prop :=
  ∀ {a a' : A} (g : a ⟶ a'), SSet.IsEquivalenceEdge_o
    (SSet.Edge.mk' (f.app (op ⦋1⦌) ⟨ComposableArrows.mk₁ (Φ.map g)⟩))

omit [SSet.Quasicategory X] in
/-- The edges of a diagram that inverts a functor, restricted along it, are equivalences. -/
theorem Inverts.edge {f : SSet.uliftFunctor.{u, 0}.obj (nerve B) ⟶ X} {Φ : A ⥤ B}
    (hf : Inverts f Φ) (e : (SSet.uliftFunctor.{u, 0}.obj (nerve A)) _⦋1⦌) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
      ((SSet.uliftFunctor.{u, 0}.map (nerveMap Φ) ≫ f).app (op ⦋1⦌) e)) := by
  obtain ⟨e⟩ := e
  obtain ⟨a, a', g, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine isEquivalenceEdge_mk'_congr (congrArg (fun x ↦ f.app (op ⦋1⦌) ⟨x⟩) ?_) (hf g)
  refine ComposableArrows.ext₁ rfl rfl ?_
  show Φ.map g = 𝟙 _ ≫ Φ.map g ≫ 𝟙 _
  rw [Category.comp_id, Category.id_comp]

/-- The target of a homotopy final functor from a category with weakly contractible nerve has
one. -/
theorem isWeakEquivalence_terminalFrom_nerve_target (Φ : A ⥤ B)
    (hΦ : ∀ b, IsWeakEquivalence (terminal.from (nerve (StructuredArrow b Φ))))
    (hA : IsWeakEquivalence (terminal.from (nerve A))) :
    IsWeakEquivalence (terminal.from (nerve B)) :=
  (isWeakEquivalence_nerveMap_of_final Φ hΦ).comp_iff_right.1 (by rwa [terminal.comp_from])

/-- A diagram that inverts a homotopy final contractible subcategory has a colimit. -/
theorem exists_isColimitCylinder_of_final (Φ : A ⥤ B)
    (hΦ : ∀ b, IsWeakEquivalence (terminal.from (nerve (StructuredArrow b Φ))))
    (hA : IsWeakEquivalence (terminal.from (nerve A)))
    (f : SSet.uliftFunctor.{u, 0}.obj (nerve B) ⟶ X) (hf : Inverts f Φ) :
    ∃ (k : SSet.uliftFunctor.{u, 0}.obj (nerve B) ⊗ Δ[1] ⟶ X) (z : X _⦋0⦌),
      SSet.ι₀ ≫ k = f ∧ SSet.IsColimitCylinder k z := by
  obtain ⟨z, k', h₀, h₁, hk'⟩ := SSet.exists_cylinder_of_equivalences
    (isWeakEquivalence_terminalFrom_uliftNerve hA) _ hf.edge
  have hc := SSet.isColimitCylinder_of_equivalences
    (SSet.isColimitCylinder_const_of_isWeakEquivalence hA) h₁ fun a ↦ hk' _
  obtain ⟨k, hk₀, -, hk⟩ := SSet.exists_cylinder_extension_final Φ hΦ f h₀ h₁
  exact ⟨k, z, hk₀, by simpa using hk (𝟙 X) (by simpa using hc)⟩

omit [SSet.Quasicategory X] in
theorem leg_precomp (Φ : A ⥤ B) (k : SSet.uliftFunctor.{u, 0}.obj (nerve B) ⊗ Δ[1] ⟶ X) (a : A) :
    SSet.leg (SSet.uliftFunctor.{u, 0}.map (nerveMap Φ) ▷ Δ[1] ≫ k) ⟨ComposableArrows.mk₀ a⟩ =
      SSet.leg k ⟨ComposableArrows.mk₀ (Φ.obj a)⟩ := by
  refine congrArg (k.app (op ⦋1⦌)) (Prod.ext ?_ rfl)
  refine congrArg ULift.up ((NatTrans.naturality_apply (nerveMap Φ) (SimplexCategory.σ 0).op
    (ComposableArrows.mk₀ a : (nerve A).obj (op ⦋0⦌))).trans (congrArg _ ?_))
  exact ComposableArrows.ext₀ rfl

/-- A cocone whose legs on a homotopy final contractible subcategory are equivalences is a
colimit cocone. -/
theorem isColimitCylinder_of_final (Φ : A ⥤ B)
    (hΦ : ∀ b, IsWeakEquivalence (terminal.from (nerve (StructuredArrow b Φ))))
    (hA : IsWeakEquivalence (terminal.from (nerve A)))
    {k : SSet.uliftFunctor.{u, 0}.obj (nerve B) ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌}
    (hk : SSet.ι₁ ≫ k = SSet.const z)
    (hleg : ∀ a, SSet.IsEquivalenceEdge_o
      (SSet.Edge.mk' (SSet.leg k ⟨ComposableArrows.mk₀ (Φ.obj a)⟩))) :
    SSet.IsColimitCylinder k z := by
  refine (SSet.IsColimitCylinder.precomp_iff hk (SSet.uliftFunctor.{u, 0}.map (nerveMap Φ))
    fun H H' ↦ SSet.coconeSpace_o.isColimitCocone_reindex_final Φ hΦ H H').1
    (SSet.isColimitCylinder_of_equivalences
      (SSet.isColimitCylinder_const_of_isWeakEquivalence hA) ?_ fun a ↦ ?_)
  · rw [SSet.ι₁_comp_assoc, hk, SSet.comp_const]
  · obtain ⟨a⟩ := a
    obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective a
    exact isEquivalenceEdge_mk'_congr (leg_precomp Φ k a).symm (hleg a)

/-- The legs of a colimit cocone on a homotopy final contractible subcategory of equivalences are
equivalences. -/
theorem isEquivalenceEdge_leg_of_final (Φ : A ⥤ B)
    (hΦ : ∀ b, IsWeakEquivalence (terminal.from (nerve (StructuredArrow b Φ))))
    (hA : IsWeakEquivalence (terminal.from (nerve A)))
    {k : SSet.uliftFunctor.{u, 0}.obj (nerve B) ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌}
    (hk : SSet.IsColimitCylinder k z) (hf : Inverts (SSet.ι₀ ≫ k) Φ) (a : A) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (SSet.leg k ⟨ComposableArrows.mk₀ (Φ.obj a)⟩)) := by
  refine isEquivalenceEdge_mk'_congr (leg_precomp Φ k a)
    ((hk.precomp (SSet.uliftFunctor.{u, 0}.map (nerveMap Φ))
      fun H H' ↦ SSet.coconeSpace_o.isColimitCocone_reindex_final Φ hΦ H H').isEquivalenceEdge_leg
      (isWeakEquivalence_terminalFrom_uliftNerve hA)
      (SSet.isColimitCylinder_const_of_isWeakEquivalence hA) (fun e ↦ ?_) _)
  refine isEquivalenceEdge_mk'_congr ?_ (hf.edge e)
  exact (congrArg (fun q : _ ⟶ X ↦ q.app (op ⦋1⦌) e) (SSet.ι₀_comp_assoc _ _)).symm

section Cone

variable {K L : Type} [SmallCategory K] [SmallCategory L] (j : K ⥤ L)
  (F : SSet.uliftFunctor.{u, 0}.obj (nerve L) ⟶ X) (d : L)

omit [SSet.Quasicategory X] in
/-- The cocone that a diagram makes over an object ends at its value there. -/
theorem ι₁_cone : SSet.ι₁ ≫ nerveCylinder _ ≫
    SSet.uliftFunctor.{u, 0}.map (nerveMap (NerveSection.commaProj j d)) ≫ F =
      SSet.const (F.app (op ⦋0⦌) ⟨ComposableArrows.mk₀ d⟩) := by
  let t : NerveSection (nerveMap (pointBase L)) ((Functor.const (Discrete PUnit.{1})).obj X) :=
    NerveSection.ofMap F
  exact NerveSection.ι₁_atObject (j := j) (d := d) t

omit [SSet.Quasicategory X] in
/-- The legs of the cocone that a diagram makes over an object are its values at the arrows. -/
theorem leg_cone (x : CostructuredArrow j d) :
    SSet.leg (nerveCylinder _ ≫
      SSet.uliftFunctor.{u, 0}.map (nerveMap (NerveSection.commaProj j d)) ≫ F)
        ⟨ComposableArrows.mk₀ x⟩ = F.app (op ⦋1⦌) ⟨ComposableArrows.mk₁ x.hom⟩ := by
  refine congrArg (fun y ↦ F.app (op ⦋1⦌) ⟨y⟩) (ComposableArrows.ext₁ rfl rfl ?_)
  refine Eq.trans ?_ ((congrArg (_ ≫ ·) (Category.comp_id x.hom)).trans (Category.id_comp _)).symm
  exact (congrArg (x.hom ≫ ·) rfl).trans (Category.comp_id _)

end Cone

variable {K L : Type} [SmallCategory K] [SmallCategory L] {j : K ⥤ L}
  {F : SSet.uliftFunctor.{u, 0}.obj (nerve L) ⟶ X}

/-- A diagram is extended over an object if it sends the arrows to it from a homotopy final
contractible category of objects over it to equivalences. -/
theorem isColimitCylinder_cone_of_final (d : L) {A : Type} [SmallCategory A]
    (Φ : A ⥤ CostructuredArrow j d)
    (hΦ : ∀ x, IsWeakEquivalence (terminal.from (nerve (StructuredArrow x Φ))))
    (hA : IsWeakEquivalence (terminal.from (nerve A)))
    (hF : ∀ a, SSet.IsEquivalenceEdge_o
      (SSet.Edge.mk' (F.app (op ⦋1⦌) ⟨ComposableArrows.mk₁ (Φ.obj a).hom⟩))) :
    SSet.IsColimitCylinder
      (nerveCylinder _ ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap (NerveSection.commaProj j d)) ≫ F)
      (F.app (op ⦋0⦌) ⟨ComposableArrows.mk₀ d⟩) :=
  isColimitCylinder_of_final Φ hΦ hA (ι₁_cone j F d) fun a ↦
    isEquivalenceEdge_mk'_congr (leg_cone j F d _).symm (hF a)

/-- An extended diagram that inverts a homotopy final contractible category of objects over an
object sends their arrows to it to equivalences. -/
theorem IsExtendedAlong.isEquivalenceEdge_hom (hF : IsExtendedAlong j F) (d : L) {A : Type}
    [SmallCategory A] (Φ : A ⥤ CostructuredArrow j d)
    (hΦ : ∀ x, IsWeakEquivalence (terminal.from (nerve (StructuredArrow x Φ))))
    (hA : IsWeakEquivalence (terminal.from (nerve A)))
    (hinv : Inverts F (Φ ⋙ CostructuredArrow.proj j d ⋙ j)) (a : A) :
    SSet.IsEquivalenceEdge_o
      (SSet.Edge.mk' (F.app (op ⦋1⦌) ⟨ComposableArrows.mk₁ (Φ.obj a).hom⟩)) := by
  refine isEquivalenceEdge_mk'_congr (leg_cone j F d _)
    (isEquivalenceEdge_leg_of_final Φ hΦ hA (hF d) (fun {a a'} g ↦ ?_) a)
  refine isEquivalenceEdge_mk'_congr ?_ (hinv g)
  refine congrArg (fun y ↦ F.app (op ⦋1⦌) ⟨y⟩) (ComposableArrows.ext₁ rfl rfl ?_)
  show j.map (Φ.map g).left = 𝟙 _ ≫ (𝟙 _ ≫ j.map (Φ.map g).left) ≫ 𝟙 _
  rw [Category.id_comp, Category.id_comp, Category.comp_id]

end FactorizationHomology.Bridge
