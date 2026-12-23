/-
Diagrams of families given member by member.
-/
import Canon.Bridge.Proofs.InfinityCat.TopChains
import Canon.Lemmas.InfinityCat.OperadicNerveMemberTransformation
import Canon.Lemmas.InfinityCat.OperadicNerveSingle

/-!
# Diagrams of families given member by member

Diagrams in a topological category with injective maps, one for each index below `n`, give a
diagram of families with `n` members over the identity of the index set.  Its chains lie in the
fibre of the operadic nerve over `⟨n⟩`, and their members are the chains of the single diagrams.

## Main definitions and results

* `InfinityCat.OperadicNerve.memberwiseFunctor`
* `InfinityCat.OperadicNerve.memberwiseNerve`,
  `InfinityCat.OperadicNerve.memberSimplex_memberwiseNerve`
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite

noncomputable section

namespace InfinityCat.OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  (hinj : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Function.Injective (U.map f))
  {J : Type (u + 1)} [Preorder J] {n : ℕ} (Φ : Fin n → J ⥤ C)

/-- The morphism of families with given components over the identity of the index set. -/
abbrev memberwiseMap {a b : J} (f : a ⟶ b) :
    Fam.ofFn U hC (fun i => (Φ i).obj a) ⟶ Fam.ofFn U hC (fun i => (Φ i).obj b) :=
  Fam.Hom.ofIndexed id (fun i => (Φ i).map f) (fun _ => hinj _)
    fun _ _ h _ _ => Fam.sigma_mk_ne_of_fst h.ne _ _

/-- The diagram of families with given diagrams of members. -/
def memberwiseFunctor : J ⥤ Fam U hC where
  obj a := Fam.ofFn U hC fun i => (Φ i).obj a
  map f := memberwiseMap hinj Φ f
  map_id a := Fam.Hom.ofIndexed_congr id (fun i => (Φ i).map_id a) _ _ (fun _ => hinj _)
    fun _ _ h _ _ => Fam.sigma_mk_ne_of_fst h.ne _ _
  map_comp {a b c} f g := by
    refine Subtype.ext (funext fun (i : Fin n) => ?_)
    change (Sum.inr ⟨i, (Φ i).map (f ≫ g)⟩ : Fam.Component (Fam.ofFn U hC fun l => (Φ l).obj a)
      (Fam.ofFn U hC fun l => (Φ l).obj c) i) = Sum.inr ⟨i, (Φ i).map f ≫ (Φ i).map g⟩
    rw [(Φ i).map_comp]

/-- A member of a morphism of a diagram of families. -/
theorem memberIncl_memberwiseMap_memberHom {a b : J} (f : a ⟶ b) (i : Fin n) :
    Fam.memberIncl (Fam.ofFn U hC fun i => (Φ i).obj a) i ≫ memberwiseMap hinj Φ f ≫
        Fam.memberHom (Fam.ofFn U hC fun i => (Φ i).obj b) i =
      (Fam.single (U := U) (hC := hC) hinj).map ((Φ i).map f) := by
  refine Subtype.ext (funext fun k => ?_)
  obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rw [Fam.comp_apply, Fam.memberIncl_apply]
  refine (Fam.compComponent_inr_of_eq_inr _ (m := (0 : Fin 1))
    (g := (Φ i).map f ≫ 𝟙 ((Φ i).obj b)) ?_).trans ?_
  · rw [Fam.comp_apply]
    exact Fam.compComponent_inr_of_eq_inr _
      (Fam.memberHom_apply_self (Fam.ofFn U hC fun l => (Φ l).obj b) i)
  · rw [Category.comp_id, Category.id_comp]
    rfl

/-- The chains of a diagram of families, in the operadic nerve. -/
def memberwiseNerve : nerve J ⟶ OperadicNerve U hC :=
  { app := fun _ ↦ ↾fun c ↦ c ⋙ memberwiseFunctor hinj Φ
    naturality := fun _ _ _ ↦ rfl } ≫ CoherentNerve.ofNerve (Fam U hC)

/-- The chains of a diagram of families lie over the identity of the index set. -/
theorem memberwiseNerve_comp_proj :
    memberwiseNerve (U := U) (hC := hC) hinj Φ ≫ proj U hC = SSet.const (NFin.pt n) := by
  ext d x
  refine (proj_ofNerve U hC d _).trans ?_
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq rfl

theorem memberwiseNerve_app_mk₀ (a : J) :
    (memberwiseNerve (U := U) (hC := hC) hinj Φ).app (op ⦋0⦌) (ComposableArrows.mk₀ a) =
      vertex (Fam.ofFn U hC fun i => (Φ i).obj a) :=
  CoherentNerve.vertex_ext rfl

/-- The members of the chains of a diagram of families are the chains of the diagrams of
members. -/
theorem memberSimplex_memberwiseNerve (i : Fin n) {d : SimplexCategoryᵒᵖ} (c : (nerve J).obj d)
    (h : IsOver n ((memberwiseNerve (U := U) (hC := hC) hinj Φ).app d c)) :
    memberSimplex h i =
      (CoherentNerve.ofNerve (Fam U hC)).app d (c ⋙ Φ i ⋙ Fam.single (U := U) (hC := hC) hinj) := by
  refine CoherentNerve.enrichedFunctor_ext_of_sigma fun a b e v => ?_
  let k : c.obj a.as.down ⟶ c.obj b.as.down := c.map (homOfLE
    (show a.as.down ≤ b.as.down from
      (SimplicialThickening.Path.le ((v : ComposableArrows _ _).obj 0) : a.as ≤ b.as)))
  have hv : CoherentNerve.sComp (CoherentNerve.constSimplex
      (Fam.memberIncl (Fam.ofFn U hC fun l => (Φ l).obj (c.obj a.as.down)) i) e)
        (CoherentNerve.sComp (CoherentNerve.constSimplex (memberwiseMap hinj Φ k) e)
          (CoherentNerve.constSimplex
            (Fam.memberHom (Fam.ofFn U hC fun l => (Φ l).obj (c.obj b.as.down)) i) e)) =
      CoherentNerve.constSimplex
        ((Fam.single (U := U) (hC := hC) hinj).map ((Φ i).map k)) e := by
    rw [CoherentNerve.sComp_constSimplex, CoherentNerve.sComp_constSimplex,
      memberIncl_memberwiseMap_memberHom]
    rfl
  exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq hv)))

end InfinityCat.OperadicNerve
