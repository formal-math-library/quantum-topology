import Canon.Bridge.Proofs.FactorizationHomology.BoxesIn.Unions
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.FactorizationHomology.LocallyConstant
import Canon.HomologyTheories.Proofs.Currying.Invertible
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Existence

/-!
# The diagram of values of a map out of families of open subsets

A map over pointed finite sets out of the families of open subsets of `ℝⁿ` gives a diagram on
the open subsets in the underlying ∞-category.  The map has codescent as a factorization algebra
does exactly when this diagram has Weiss codescent, and it inverts an inclusion as soon as the
diagram does.

## Main definitions and results

* `FactorizationHomology.BoxesIn.opensDiagram`
* `FactorizationHomology.BoxesIn.hasWeissCodescent_opensDiagram_iff`
* `FactorizationHomology.BoxesIn.isInvertibleEdge_of_opensDiagram`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite TopologicalSpace Set InfinityCat
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace FactorizationHomology.BoxesIn

variable {n : ℕ}

/-- The opens of `ℝⁿ` in a universe are those of `ℝⁿ`. -/
def liftOpens (n : ℕ) : Opens (Fin n → ℝ) ≃o Opens (ULift.{u} (Fin n → ℝ)) :=
  (Homeomorph.ulift (X := Fin n → ℝ)).symm.opensCongr

/-- An open of `ℝⁿ` as a family with one member. -/
def singleOpen (n : ℕ) : Opens (Fin n → ℝ) ⥤ OpenFam (ULift.{u} (Fin n → ℝ)) :=
  (liftOpens.{u} n).monotone.functor ⋙ OpenFam.single

/-- The nerve of the opens in the nerve of families of opens. -/
def opensToFamilies (n : ℕ) : SSet.uliftFunctor.{u, 0}.obj (nerve (Opens (Fin n → ℝ))) ⟶
    nerve (OpenFam (ULift.{u} (Fin n → ℝ))) where
  app _ := ↾fun x => (x.down ⋙ singleOpen.{u} n : ComposableArrows _ _)

variable {C : SymmetricMonoidalInfinityCategory.{u}}
  {A : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ C.total}

/-- A family with one member lies over the pointed set with one point. -/
theorem opensToFamilies_proj (n : ℕ) :
    opensToFamilies.{u} n ≫ OpenFam.proj _ = SSet.const (NFin.pt.{u} 1) := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨x⟩ => ?_
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  rfl

variable (A) in
/-- The values of a map over pointed finite sets at the opens. -/
def opensDiagram (hA : A ≫ C.proj = OpenFam.proj _) :
    SSet.uliftFunctor.{u, 0}.obj (nerve (Opens (Fin n → ℝ))) ⟶ underlying C.proj :=
  SSet.Subcomplex.lift (opensToFamilies n ≫ A) (by
    rintro m _ ⟨x, rfl⟩
    show C.proj.app m (A.app m ((opensToFamilies n).app m x)) ∈
      (SSet.Subcomplex.ofSimplex (NFin.pt.{u} 1)).obj m
    have e : (opensToFamilies.{u} n ≫ A) ≫ C.proj = SSet.const (NFin.pt.{u} 1) := by
      rw [Category.assoc, hA, opensToFamilies_proj]
    rw [show C.proj.app m (A.app m ((opensToFamilies n).app m x)) =
      (SSet.const (NFin.pt.{u} 1) :
        SSet.uliftFunctor.{u, 0}.obj (nerve (Opens (Fin n → ℝ))) ⟶ NFin.{u}).app m x from
      ConcreteCategory.congr_hom (NatTrans.congr_app e m) x]
    exact (SSet.Subcomplex.ofSimplex (NFin.pt.{u} 1)).map _ (SSet.Subcomplex.mem_ofSimplex_obj _))

/-- The underlying map of the diagram of values. -/
theorem opensDiagram_ι (hA : A ≫ C.proj = OpenFam.proj _) :
    opensDiagram A hA ≫ (underlying C.proj).ι = opensToFamilies n ≫ A :=
  rfl

/-- The underlying ∞-category is a quasicategory. -/
instance quasicategory_underlying : SSet.Quasicategory (underlying C.proj : SSet.{u}) :=
  @quasicategory_fibre _ _ C.proj C.isSymmetricMonoidal.isCoCartesianFibration.1 _

/-- **Local constancy in the diagram.** A map inverts an inclusion that its diagram inverts. -/
theorem isInvertibleEdge_of_opensDiagram (hA : A ≫ C.proj = OpenFam.proj _)
    {U V : Opens (Fin n → ℝ)} (h : U ≤ V)
    (he : SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
      ((opensDiagram A hA).app (op ⦋1⦌) ⟨ComposableArrows.mk₁ (homOfLE h)⟩))) :
    IsInvertibleEdge (SSet.Edge.mk' (A.app (op ⦋1⦌) (ComposableArrows.mk₁ (OpenFam.single.map
      (homOfLE ((liftOpens.{u} n).monotone h)))))) := by
  refine isInvertibleEdge_of_edge_eq ?_
    (((isInvertibleEdge_iff_isEquivalenceEdge _).2 he).map (underlying C.proj).ι)
  exact congrArg (A.app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl (Subtype.ext (by simp; rfl)))

section Sieve

variable (S : Set (Opens (Fin n → ℝ)))

/-- The opens in members of a family. -/
abbrev InMembers : Type := { W : Opens (Fin n → ℝ) // ∃ W' ∈ S, W ≤ W' }

/-- The opens in members as the sieve of the lifted family. -/
def toSieve : InMembers S ⥤ OpenFam.Sieve (liftOpens.{u} n '' S) where
  obj W := ⟨liftOpens n W.1, W.2.elim fun W' h =>
    ⟨_, ⟨W', h.1, rfl⟩, (liftOpens n).monotone h.2⟩⟩
  map f := ⟨(liftOpens n).monotone (leOfHom f)⟩

/-- The sieve of the lifted family as the opens in members. -/
def ofSieve : OpenFam.Sieve (liftOpens.{u} n '' S) ⥤ InMembers S where
  obj W := ⟨(liftOpens n).symm W.open', W.exists_le.elim fun _ ⟨⟨W₀, hW₀, e⟩, h⟩ =>
    ⟨W₀, hW₀, (OrderIso.symm_apply_le _).2 (e ▸ h)⟩⟩
  map f := homOfLE ((liftOpens n).symm.monotone f.down :)

/-- The nerves of the two sieves. -/
def sieveMap : SSet.uliftFunctor.{u, 0}.obj (nerve (InMembers S)) ⟶
    nerve (OpenFam.Sieve (liftOpens.{u} n '' S)) where
  app _ := ↾fun x => (x.down ⋙ toSieve S : ComposableArrows _ _)

instance : IsIso (sieveMap.{u} S) := by
  have thin : ∀ W W' : OpenFam.Sieve (liftOpens.{u} n '' S), Subsingleton (W ⟶ W') :=
    fun _ _ => ⟨fun f g => match f, g with | ⟨_⟩, ⟨_⟩ => rfl⟩
  have : ∀ m, IsIso ((sieveMap.{u} S).app m) := fun m => (isIso_iff_bijective _).2 <| by
    refine Function.bijective_iff_has_inverse.2
      ⟨fun y => ⟨(y ⋙ ofSieve S : ComposableArrows _ _)⟩, fun ⟨x⟩ => ?_, fun y => ?_⟩
    · exact ULift.ext _ _ (Canon.functor_ext_thin fun i =>
        Subtype.ext ((liftOpens n).symm_apply_apply _))
    · refine CategoryTheory.Functor.hext (fun i => ?_) fun i j f => ?_
      · show (⟨_, _⟩ : OpenFam.Sieve _) = _
        congr 1
      · have e : ∀ k, (toSieve S).obj ((ofSieve S).obj (y.obj k)) = y.obj k := fun k => by
          show (⟨_, _⟩ : OpenFam.Sieve _) = _
          congr 1
        exact Subsingleton.helim (congr (congrArg Quiver.Hom (e i)) (e j)) _ _
  exact NatIso.isIso_of_isIso_app _

variable {S} {U : Opens (Fin n → ℝ)}

/-- The cone of the diagram on opens in members is the homotopy of the inclusion of the sieve. -/
theorem coneCylinder_opensDiagram (hA : A ≫ C.proj = OpenFam.proj _) (hS : ∀ W ∈ S, W ≤ U)
    (hS' : ∀ W ∈ liftOpens.{u} n '' S, W ≤ liftOpens n U) :
    Canon.coneCylinder (opensDiagram A hA) (Subtype.mono_coe fun W => ∃ W' ∈ S, W ≤ W').functor
        (d := U) (fun W => W.2.elim fun W' h => h.2.trans (hS W' h.1)) ≫ (underlying C.proj).ι =
      sieveMap S ▷ Δ[1] ≫ nerveHomotopy (OpenFam.toTop hS') ≫ A := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨⟨x⟩, t⟩ => congrArg (A.app m) ?_
  refine CategoryTheory.Functor.hext (fun i => ?_) fun i j f => ?_
  · show (singleOpen n).obj ((Canon.coneFunctor _ _).obj
      ((SSet.stdSimplex.objEquiv t).toOrderHom i, x.obj i)) =
        (transformationFunctor (OpenFam.toTop hS')).obj
          ((SSet.stdSimplex.objEquiv t).toOrderHom i, (toSieve S).obj (x.obj i))
    generalize (SSet.stdSimplex.objEquiv t).toOrderHom i = b
    fin_cases b <;> rfl
  · have key : ∀ (a b : Fin 2) (h : a ≤ b) (p q : InMembers S) (g : p ⟶ q),
        HEq ((singleOpen.{u} n).map ((Canon.coneFunctor
            (Subtype.mono_coe fun W => ∃ W' ∈ S, W ≤ W').functor (d := U)
            (fun W => W.2.elim fun W' h => h.2.trans (hS W' h.1))).map
              ((homOfLE h, g) : (a, p) ⟶ (b, q))))
          ((transformationFunctor (OpenFam.toTop hS')).map
            (X := (a, (toSieve S).obj p)) (Y := (b, (toSieve S).obj q))
            (Prod.mkHom (homOfLE h) ((toSieve S).map g))) := by
      intro a b h p q g
      fin_cases a <;> fin_cases b
      · exact heq_of_eq (Subtype.ext (funext fun _ => rfl))
      · exact heq_of_eq (Subtype.ext (funext fun _ => rfl))
      · exact absurd h (by decide)
      · exact heq_of_eq (Subtype.ext (funext fun _ => rfl))
    exact key _ _ ((SSet.stdSimplex.objEquiv t).toOrderHom.monotone (leOfHom f)) _ _ (x.map f)

end Sieve

/-- **Codescent in the diagram.** A map over pointed finite sets has codescent as a factorization
algebra does exactly when the diagram of its values has Weiss codescent. -/
theorem hasWeissCodescent_opensDiagram_iff (hA : A ≫ C.proj = OpenFam.proj _) :
    HasWeissCodescent (opensDiagram A hA) ↔
      ∀ (U : Opens (ULift.{u} (Fin n → ℝ))) (S : Set (Opens (ULift.{u} (Fin n → ℝ))))
        (hS : ∀ W ∈ S, W ≤ U),
        (∀ t : Finset (ULift.{u} (Fin n → ℝ)), (t : Set (ULift.{u} (Fin n → ℝ))) ⊆ U →
          ∃ W ∈ S, (t : Set (ULift.{u} (Fin n → ℝ))) ⊆ W) →
        ∃ (h : nerve (OpenFam.Sieve S) ⊗ Δ[1] ⟶ (underlying C.proj : SSet.{u}))
          (c : (underlying C.proj : SSet.{u}) _⦋0⦌),
          h ≫ (underlying C.proj).ι = nerveHomotopy (OpenFam.toTop hS) ≫ A ∧
            c.1 = A.app (Opposite.op ⦋0⦌) (ComposableArrows.mk₀ (OpenFam.single.obj U)) ∧
            IsColimitCocone h c := by
  classical
  constructor
  · intro hG U' S' hS' hfin'
    obtain ⟨U, rfl⟩ := (liftOpens.{u} n).surjective U'
    obtain ⟨S, rfl⟩ : ∃ S, liftOpens.{u} n '' S = S' :=
      ⟨_, Set.image_preimage_eq S' (liftOpens.{u} n).surjective⟩
    have hS : ∀ W ∈ S, W ≤ U := fun W hW =>
      (liftOpens n).le_iff_le.1 (hS' _ ⟨W, hW, rfl⟩)
    have hfin : ∀ F : Set (Fin n → ℝ), F.Finite → F ⊆ U → ∃ W ∈ S, F ⊆ W := fun F hF hFU => by
      obtain ⟨_, ⟨W, hW, rfl⟩, hsub⟩ := hfin' (hF.toFinset.image ULift.up) (by
        simp only [Finset.coe_image, Set.Finite.coe_toFinset]
        rintro _ ⟨x, hx, rfl⟩
        exact hFU hx)
      exact ⟨W, hW, fun x hx => hsub (by simp [hx])⟩
    have key := hG U S hS hfin
    refine ⟨inv (sieveMap S) ▷ Δ[1] ≫ Canon.coneCylinder (opensDiagram A hA)
      (Subtype.mono_coe fun W => ∃ W' ∈ S, W ≤ W').functor
        (d := U) (fun W => W.2.elim fun W' h => h.2.trans (hS W' h.1)),
      Canon.valueAt (opensDiagram A hA) U, ?_, ?_, ?_⟩
    · rw [Category.assoc, coneCylinder_opensDiagram hA hS hS', ← comp_whiskerRight_assoc,
        IsIso.inv_hom_id, id_whiskerRight, Category.id_comp]
    · exact congrArg (A.app _) (ComposableArrows.ext₀ rfl)
    · exact isColimitCocone_iff_isColimitCylinder.2
        (Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso (inv (sieveMap S)) key)
  · intro hW U S hS hfin
    have hS' : ∀ W ∈ liftOpens.{u} n '' S, W ≤ liftOpens n U := by
      rintro _ ⟨W, hW', rfl⟩
      exact (liftOpens n).monotone (hS W hW')
    obtain ⟨h, c, hh, hc, hcol⟩ := hW (liftOpens n U) _ hS' fun t ht => by
      obtain ⟨W, hWS, hsub⟩ := hfin (ULift.down '' (t : Set (ULift.{u} (Fin n → ℝ))))
        (t.finite_toSet.image _) (by rintro _ ⟨x, hx, rfl⟩; exact ht hx)
      exact ⟨_, ⟨W, hWS, rfl⟩, fun x hx => hsub ⟨x, hx, rfl⟩⟩
    obtain rfl : c = Canon.valueAt (opensDiagram A hA) U :=
      Subtype.ext (hc.trans (congrArg (A.app _) (ComposableArrows.ext₀ rfl)))
    have e : sieveMap S ▷ Δ[1] ≫ h = Canon.coneCylinder (opensDiagram A hA)
        (Subtype.mono_coe fun W => ∃ W' ∈ S, W ≤ W').functor
          (d := U) (fun W => W.2.elim fun W' h => h.2.trans (hS W' h.1)) := by
      rw [← cancel_mono (underlying C.proj).ι, coneCylinder_opensDiagram hA hS hS',
        Category.assoc, hh]
    rw [← e]
    exact Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso _
      (isColimitCocone_iff_isColimitCylinder.1 hcol)

end FactorizationHomology.BoxesIn

end
