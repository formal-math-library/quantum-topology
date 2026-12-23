import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.GlueShape
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.ShapeCover
import Canon.Lemmas.HigherCat.Suspension

/-!
# Families of composite algebras over a glued shape

A family of composite algebras of algebras of two copies of a shape glued along a part is a pair
of families of composite algebras of algebras of the shape with the same restriction to the part.

## Main definitions

* `Canon.SymmetricMonoidalQuasicategory.glueFst`, `Canon.SymmetricMonoidalQuasicategory.glueSnd`

## Main results

* `Canon.SymmetricMonoidalQuasicategory.glueFst_comp_eq`
* `Canon.SymmetricMonoidalQuasicategory.isPullback_glueFst_glueSnd`
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

universe u

namespace Canon

open MultiSimplex

namespace NerveSection

variable {I : Type} [SmallCategory I] {K : SSet.{0}} {p : K ⟶ nerve I} {A B C : I ⥤ SSet.{u}}
  {α₁ α₂ : A ⟶ B} {β : B ⟶ C}

/-- Sections of a jointly injective pair of maps are determined by their images. -/
theorem push_pair_injective
    (hinj : ∀ c m (a a' : (A.obj c).obj m), (α₁.app c).app m a = (α₁.app c).app m a' →
      (α₂.app c).app m a = (α₂.app c).app m a' → a = a')
    {s s' : NerveSection p A} (h₁ : s.push α₁ = s'.push α₁) (h₂ : s.push α₂ = s'.push α₂) :
    s = s' :=
  NerveSection.ext (funext fun _ ↦ funext fun x ↦ hinj _ _ _ _
    (congrArg (fun t : NerveSection p B ↦ t.app x) h₁)
    (congrArg (fun t : NerveSection p B ↦ t.app x) h₂))

/-- Sections of a levelwise fibre product are pairs of sections with the same image. -/
theorem exists_push_pair
    (hinj : ∀ c m (a a' : (A.obj c).obj m), (α₁.app c).app m a = (α₁.app c).app m a' →
      (α₂.app c).app m a = (α₂.app c).app m a' → a = a')
    (hex : ∀ c m (b₁ b₂ : (B.obj c).obj m), (β.app c).app m b₁ = (β.app c).app m b₂ →
      ∃ a, (α₁.app c).app m a = b₁ ∧ (α₂.app c).app m a = b₂)
    (s₁ s₂ : NerveSection p B) (h : s₁.push β = s₂.push β) :
    ∃ s : NerveSection p A, s.push α₁ = s₁ ∧ s.push α₂ = s₂ := by
  choose a ha₁ ha₂ using fun {m} (x : K.obj m) ↦ hex _ m (s₁.app x) (s₂.app x)
    (congrArg (fun t : NerveSection p C ↦ t.app x) h)
  have key : ∀ {α : A ⟶ B} {t : NerveSection p B}
      (_ : ∀ {m} (x : K.obj m), (α.app _).app m (a x) = t.app x) {m m'} (g : m ⟶ m') (x : K.obj m),
      (α.app _).app m' ((A.map (lastHom p g x)).app m' (a (K.map g x))) =
        (α.app _).app m' ((A.obj _).map g (a x)) := by
    intro α t ht m m' g x
    have e := ConcreteCategory.congr_hom
      (NatTrans.congr_app (α.naturality (lastHom p g x)) m') (a (K.map g x))
    refine e.trans ((congrArg _ (ht (K.map g x))).trans ((t.compat g x).trans ?_))
    exact (congrArg _ (ht x).symm).trans (NatTrans.naturality_apply (α.app _) g _).symm
  exact ⟨⟨fun x ↦ a x, fun {m m'} g x ↦ hinj _ _ _ _ (key ha₁ g x) (key ha₂ g x)⟩,
    NerveSection.ext (funext fun _ ↦ funext fun x ↦ ha₁ x),
    NerveSection.ext (funext fun _ ↦ funext fun x ↦ ha₂ x)⟩

end NerveSection

namespace SymmetricMonoidalQuasicategory

open NerveSection
open SegalGamma (gridsAt)

variable (S : SymmetricMonoidalQuasicategory.{u}) {ρ n : ℕ} {X X' : SSet.{0}} (r : X' ⟶ X)
  (p : X ⟶ nerve (MultiSimplex ρ)ᵒᵖ)
  (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn 1)) (hn : 1 ≤ n)

/-- Restriction to the common part does not depend on the copy. -/
theorem shapeMoritaMap_congr {q : X ⟶ nerve (MultiSimplex ρ)ᵒᵖ} {φ φ' : X' ⟶ X} (h : φ = φ') :
    HEq (S.shapeMoritaMap n hgood hn q φ) (S.shapeMoritaMap n hgood hn q φ') := by
  subst h
  rfl

variable (n) in
/-- The first of the two algebras of the shape given by an algebra of the glued shape. -/
noncomputable def glueFst : (S.shapeAlgebras (glueFold r ≫ p)).moritaGamma n ⟶
    (S.shapeAlgebras p).moritaGamma n :=
  S.shapeMoritaMap n hgood hn (glueFold r ≫ p) (glueInl r)

variable (n) in
/-- The second of the two algebras of the shape given by an algebra of the glued shape. -/
noncomputable def glueSnd : (S.shapeAlgebras (glueFold r ≫ p)).moritaGamma n ⟶
    (S.shapeAlgebras p).moritaGamma n :=
  S.shapeMoritaMap n hgood hn (glueFold r ≫ p) (glueInr r)

/-- The two algebras have the same restriction to the common part. -/
theorem glueFst_comp_eq : S.glueFst n r p hgood hn ≫ S.shapeMoritaMap n hgood hn p r =
    S.glueSnd n r p hgood hn ≫ S.shapeMoritaMap n hgood hn p r :=
  eq_of_heq (S.shapeMoritaMap_congr hgood hn (q := glueFold r ≫ p) (comp_glueInl_eq r))

variable {r p} {j : SegalGamma}

include hgood hn in
/-- A family of algebras of the glued shape is one of composite algebras when its two restrictions
are. -/
theorem isMoritaFamily_of_glue {v : MultiSimplex (n + 1)} {q : SimplexCategory}
    (s : NerveSection (moritaProjection v q)
      (((S.shapeAlgebras (glueFold r ≫ p)).gridDiagram n).obj j))
    (h₁ : IsMoritaFamily ((S.shapeAlgebras p).gridDiagram n)
      (s.push ((gridDiagramMap (S.shapeAlgebras (glueFold r ≫ p)) (S.shapeAlgebras p)
        (S.shapeRestrict (glueFold r ≫ p) (glueInl r)) n).app j)))
    (h₂ : IsMoritaFamily ((S.shapeAlgebras p).gridDiagram n)
      (s.push ((gridDiagramMap (S.shapeAlgebras (glueFold r ≫ p)) (S.shapeAlgebras p)
        (S.shapeRestrict (glueFold r ≫ p) (glueInr r)) n).app j))) :
    IsMoritaFamily ((S.shapeAlgebras (glueFold r ≫ p)).gridDiagram n) s := by
  have hcover : ∀ z : (glueShape r) _⦋0⦌,
      ∃ (o : Bool) (x : X _⦋0⦌), (bif o then glueInl r else glueInr r).app _ x = z := fun z ↦
    (exists_glueInl_or_glueInr r z).elim (fun ⟨x, hx⟩ ↦ ⟨true, x, hx⟩)
      fun ⟨x, hx⟩ ↦ ⟨false, x, hx⟩
  have halg : ∀ i a, (s.atVertex i a).PreservesCocartesian (inert n) := fun i a e h he ↦
    (S.isEquivalenceEdge_iff_of_cover hcover _).2
      (Bool.forall_bool.2 ⟨h₂.1 i a e h he, h₁.1 i a e h he⟩)
  refine ⟨halg, fun e ha hb ↦ (S.isEquivalenceEdge_iff_of_cover hcover _).2
      (Bool.forall_bool.2 ⟨h₂.2.1 e ha hb, h₁.2.1 e ha hb⟩),
    fun j' f v' g i a ↦ ?_⟩
  refine S.isCompositeAlgebra_of_cover hcover hgood hn (fun e h he ↦ ?_)
    (Bool.forall_bool.2 ⟨?_, ?_⟩)
  · refine (S.isEquivalenceEdge_iff_of_cover hcover _).2 (Bool.forall_bool.2 ⟨?_, ?_⟩)
    · have := (h₂.transport f g (𝟙 q)).1 i a e h he
      rw [NerveSection.transport_push] at this
      exact this
    · have := (h₁.transport f g (𝟙 q)).1 i a e h he
      rw [NerveSection.transport_push] at this
      exact this
  · have := h₂.2.2 f g i a
    rw [NerveSection.transport_push] at this
    exact this
  · have := h₁.2.2 f g i a
    rw [NerveSection.transport_push] at this
    exact this

/-- **Composite algebras over a glued shape are pairs of composite algebras with the same
restriction to the common part.** -/
theorem isPullback_glueFst_glueSnd (x : SegalGamma × (MultiSimplex (n + 1))ᵒᵖ) :
    IsPullback ((S.glueFst n r p hgood hn).app x) ((S.glueSnd n r p hgood hn).app x)
      ((S.shapeMoritaMap n hgood hn p r).app x) ((S.shapeMoritaMap n hgood hn p r).app x) := by
  refine HigherCat.isPullback_of_forall_app
    (NatTrans.congr_app (S.glueFst_comp_eq r p hgood hn) x) (fun m s t h₁ h₂ ↦ ?_)
    fun m s₁ s₂ h ↦ ?_
  · exact Subtype.ext (push_pair_injective
      (α₁ := (gridDiagramMap (S.shapeAlgebras (glueFold r ≫ p)) (S.shapeAlgebras p)
        (S.shapeRestrict (glueFold r ≫ p) (glueInl r)) n).app x.1)
      (α₂ := (gridDiagramMap (S.shapeAlgebras (glueFold r ≫ p)) (S.shapeAlgebras p)
        (S.shapeRestrict (glueFold r ≫ p) (glueInr r)) n).app x.1)
      (fun c k a a' ↦ S.shapeRestrict_glue_ext r p a a')
      (congrArg Subtype.val h₁) (congrArg Subtype.val h₂))
  · obtain ⟨s, hs₁, hs₂⟩ := exists_push_pair
      (α₁ := (gridDiagramMap (S.shapeAlgebras (glueFold r ≫ p)) (S.shapeAlgebras p)
        (S.shapeRestrict (glueFold r ≫ p) (glueInl r)) n).app x.1)
      (α₂ := (gridDiagramMap (S.shapeAlgebras (glueFold r ≫ p)) (S.shapeAlgebras p)
        (S.shapeRestrict (glueFold r ≫ p) (glueInr r)) n).app x.1)
      (β := (gridDiagramMap (S.shapeAlgebras p) (S.shapeAlgebras (r ≫ p))
        (S.shapeRestrict p r) n).app x.1)
      (fun c k a a' ↦ S.shapeRestrict_glue_ext r p a a')
      (fun c k b₁ b₂ ↦ S.exists_shapeRestrict_glue r p b₁ b₂) s₁.1 s₂.1
      (congrArg Subtype.val h)
    exact ⟨⟨s, S.isMoritaFamily_of_glue hgood hn s (hs₁.symm ▸ s₁.2) (hs₂.symm ▸ s₂.2)⟩,
      Subtype.ext hs₁, Subtype.ext hs₂⟩

end SymmetricMonoidalQuasicategory

end Canon
