import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.Algebras
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.FamilyCover

/-!
# Two copies of a shape glued along a part

For a monomorphism `r : X' ⟶ X` two copies of `X` glued along `X'`, as pairs of a simplex of `X`
and a side, the side being the first on `X'`, with the fold onto `X`, the two inclusions and the
exchange of the sides.  Algebras of such a shape are pairs of algebras of the shape `X` with the
same restriction to `X'`.

## Main definitions

* `Canon.glueShape`, `Canon.glueFold`, `Canon.glueInl`, `Canon.glueInr`, `Canon.glueSwap`

## Main results

* `Canon.SymmetricMonoidalQuasicategory.shapeRestrict_glue_ext`,
  `Canon.SymmetricMonoidalQuasicategory.exists_shapeRestrict_glue`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

variable {X X' : SSet.{0}} (r : X' ⟶ X)

open Classical in
/-- Two copies of `X` glued along the image of `r`: the simplices of `X` with a side, which is
the first on that image. -/
noncomputable def glueShape : SSet.{0} where
  obj m := {z : X.obj m × Bool // z.1 ∈ Set.range (r.app m) → z.2 = false}
  map {m m'} g := ↾fun z ↦
    ⟨(X.map g z.1.1, if X.map g z.1.1 ∈ Set.range (r.app m') then false else z.1.2),
      fun h ↦ if_pos h⟩
  map_id m := ConcreteCategory.hom_ext _ _ fun ⟨⟨x, b⟩, hz⟩ ↦ Subtype.ext (Prod.ext
    (X.map_id_apply _ x) (by
      show ite _ false b = b
      rw [X.map_id_apply]
      split_ifs with h
      · exact (hz h).symm
      · rfl))
  map_comp {m m' m''} g g' := ConcreteCategory.hom_ext _ _ fun ⟨⟨x, b⟩, hz⟩ ↦
    Subtype.ext (Prod.ext (X.map_comp_apply g g' x) (by
      show ite _ false b = ite (X.map g' (X.map g x) ∈ _) false
        (ite (X.map g x ∈ _) false b)
      rw [X.map_comp_apply]
      split_ifs with h h' <;> first | rfl | skip
      obtain ⟨a, ha⟩ := h'
      exact absurd ⟨X'.map g' a, by rw [NatTrans.naturality_apply r g' a, ha]⟩ h))

/-- The fold of the two copies. -/
noncomputable def glueFold : glueShape r ⟶ X where
  app _ := ↾fun z ↦ z.1.1
  naturality _ _ _ := rfl

open Classical in
/-- The first copy. -/
noncomputable def glueInl : X ⟶ glueShape r where
  app _ := ↾fun x ↦ (⟨(x, false), fun _ ↦ rfl⟩ : (glueShape r).obj _)
  naturality {m m'} g := ConcreteCategory.hom_ext _ _ fun x ↦ by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rfl
    · show false = ite (X.map g x ∈ Set.range (r.app m')) false false
      rw [ite_self]

open Classical in
/-- The exchange of the two copies. -/
noncomputable def glueSwap : glueShape r ⟶ glueShape r where
  app m := ↾fun z ↦
    ⟨(z.1.1, if z.1.1 ∈ Set.range (r.app m) then false else !z.1.2), fun h ↦ if_pos h⟩
  naturality {m m'} g := ConcreteCategory.hom_ext _ _ fun ⟨⟨x, b⟩, hz⟩ ↦
    Subtype.ext (Prod.ext rfl (by
      show ite (X.map g x ∈ Set.range (r.app m')) false
          (!ite (X.map g x ∈ Set.range (r.app m')) false b) =
        ite (X.map g x ∈ Set.range (r.app m')) false (ite (x ∈ Set.range (r.app m)) false (!b))
      split_ifs with h h' <;> first | rfl | skip
      obtain ⟨a, rfl⟩ := h'
      exact absurd ⟨X'.map g a, NatTrans.naturality_apply r g a⟩ h))

/-- The second copy. -/
noncomputable def glueInr : X ⟶ glueShape r :=
  glueInl r ≫ glueSwap r

instance : Mono (glueInl r) :=
  mono_of_mono_fac (show glueInl r ≫ glueFold r = 𝟙 X from rfl)

instance : Mono (glueInr r) :=
  mono_of_mono_fac (show glueInr r ≫ glueFold r = 𝟙 X from rfl)

open Classical in
/-- Exchanging twice changes nothing. -/
theorem glueSwap_glueSwap : glueSwap r ≫ glueSwap r = 𝟙 _ :=
  NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x, b⟩, hz⟩ ↦
    Subtype.ext (Prod.ext rfl (by
      show ite (x ∈ Set.range (r.app m)) false
        (!ite (x ∈ Set.range (r.app m)) false (!b)) = b
      split_ifs with h
      · exact (hz h).symm
      · exact Bool.not_not b)))

open Classical in
/-- The two copies agree on the common part. -/
theorem comp_glueInl_eq : r ≫ glueInl r = r ≫ glueInr r :=
  NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun a ↦ by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rfl
    · exact ((if_pos (c := r.app m a ∈ Set.range (r.app m)) ⟨a, rfl⟩) :
        ite (r.app m a ∈ Set.range (r.app m)) false (!false) = false).symm)

/-- Every simplex lies in one of the two copies. -/
theorem exists_glueInl_or_glueInr {m : SimplexCategoryᵒᵖ} (z : (glueShape r).obj m) :
    (∃ x, (glueInl r).app m x = z) ∨ ∃ x, (glueInr r).app m x = z := by
  obtain ⟨⟨x, b⟩, hz⟩ := z
  cases b
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨x, Subtype.ext (Prod.ext rfl (if_neg fun h ↦ Bool.noConfusion (hz h)))⟩

/-- The two copies meet in the common part. -/
theorem exists_eq_of_glueInl_eq_glueInr {m : SimplexCategoryᵒᵖ} {x x' : X.obj m}
    (h : (glueInl r).app m x = (glueInr r).app m x') : ∃ a, r.app m a = x ∧ x' = x := by
  obtain rfl : x = x' := congrArg (fun z : (glueShape r).obj m ↦ z.1.1) h
  by_contra hn
  have hb := congrArg (fun z : (glueShape r).obj m ↦ z.1.2) h
  refine Bool.false_ne_true (hb.trans (if_neg fun ⟨a, ha⟩ ↦ hn ⟨a, ha, rfl⟩))

namespace SymmetricMonoidalQuasicategory

open NerveSection

variable (S : SymmetricMonoidalQuasicategory.{u}) {ρ : ℕ} (p : X ⟶ nerve (MultiSimplex ρ)ᵒᵖ)
  {a : SegalGamma} {m : SimplexCategoryᵒᵖ}

/-- Algebras of the glued shape are determined by their restrictions to the two copies. -/
theorem shapeRestrict_glue_ext
    (t t' : ((S.shapeAlgebras (glueFold r ≫ p)).diagram.obj a).obj m)
    (h₁ : ((S.shapeRestrict (glueFold r ≫ p) (glueInl r)).app a).app m t =
      ((S.shapeRestrict (glueFold r ≫ p) (glueInl r)).app a).app m t')
    (h₂ : ((S.shapeRestrict (glueFold r ≫ p) (glueInr r)).app a).app m t =
      ((S.shapeRestrict (glueFold r ≫ p) (glueInr r)).app a).app m t') : t = t' := by
  refine Subtype.ext (restrictBase_ext (fun o : Bool ↦ bif o then glueInl r else glueInr r)
    (fun {k} z ↦ ?_) fun o ↦ ?_)
  · obtain ⟨x, hx⟩ | ⟨x, hx⟩ := exists_glueInl_or_glueInr r z
    · exact ⟨true, x, hx⟩
    · exact ⟨false, x, hx⟩
  · cases o
    · exact congrArg Subtype.val h₂
    · exact congrArg Subtype.val h₁

/-- Algebras of the shape with equal restrictions to the common part glue. -/
theorem exists_shapeRestrict_glue (t₁ t₂ : ((S.shapeAlgebras p).diagram.obj a).obj m)
    (h : ((S.shapeRestrict p r).app a).app m t₁ = ((S.shapeRestrict p r).app a).app m t₂) :
    ∃ t : ((S.shapeAlgebras (glueFold r ≫ p)).diagram.obj a).obj m,
      ((S.shapeRestrict (glueFold r ≫ p) (glueInl r)).app a).app m t = t₁ ∧
        ((S.shapeRestrict (glueFold r ≫ p) (glueInr r)).app a).app m t = t₂ := by
  obtain ⟨t, ht₁, ht₂⟩ := exists_restrictBase_pair (q := glueFold r ≫ p) (glueInl r) (glueInr r)
    (exists_glueInl_or_glueInr r) t₁.1 t₂.1 fun {k} x x' e b ↦ by
      obtain ⟨y, rfl, rfl⟩ := exists_eq_of_glueInl_eq_glueInr r e
      exact heq_of_eq (congrArg (fun u : NerveSection _ _ ↦
        u.app ((y, b) : (_ ⊗ SSet.stdSimplex.obj m.unop : SSet).obj k)) (congrArg Subtype.val h))
  refine ⟨⟨t, mem_sectionPart_iff.2 fun b z hz ↦ ?_⟩, Subtype.ext ht₁, Subtype.ext ht₂⟩
  obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := exists_glueInl_or_glueInr r z
  · exact (congrArg (fun u ↦ InvertsOn (inertEdges p) (NerveSection.atParam (p := p) u b))
      ht₁).mpr (mem_sectionPart_iff.1 t₁.2 b) x hz
  · exact (congrArg (fun u ↦ InvertsOn (inertEdges p) (NerveSection.atParam (p := p) u b))
      ht₂).mpr (mem_sectionPart_iff.1 t₂.2 b) x hz

end SymmetricMonoidalQuasicategory

end Canon
