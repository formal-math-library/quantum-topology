/-
Maps that commute with the products along unions.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Split.Product
import Canon.Lasagna.KhovanovTheory.Proofs.Split.StepSign
import Canon.Lemmas.BarNatan.Union.StepCoefficient

/-!
# Steps beside still records and the product

The maps of a shown step and of that step beside a still record, each with its sign, commute
exactly with the products along the two unions.

## Main definitions and results

* `Lasagna.ProductCommutes`, with composites;
* `Lasagna.DrawnRecord.productCommutes_of_shown`.
-/

noncomputable section

open CategoryTheory BarNatan
open scoped Manifold TensorProduct

namespace Lasagna

open OrientedTangleDiagram (Union)

variable (so : StateOrders) (k : Type) [CommRing k] [Module.Flat ℤ k]
  {X Y Z X' Y' Z' X'' Y'' Z'' : OrientedTangleDiagram []}

/-- Three families of maps carry the products along one union to those along another. -/
def ProductCommutes (u : Union X Y Z) (u' : Union X' Y' Z')
    (f : ∀ r, khTotal so X r →ₗ[ℤ] khTotal so X' r) (g : ∀ r, khTotal so Y r →ₗ[ℤ] khTotal so Y' r)
    (w : ∀ r, khTotal so Z r →ₗ[ℤ] khTotal so Z' r) : Prop :=
  ∀ (p q n : ℤ) (h : p + q = n) (x : k ⊗[ℤ] khTotal so X p) (y : k ⊗[ℤ] khTotal so Y q),
    (w n).baseChange k (khProduct so k u p q n h x y) =
      khProduct so k u' p q n h ((f p).baseChange k x) ((g q).baseChange k y)

variable {so k}

/-- Composites of maps that commute with the products commute with them. -/
theorem ProductCommutes.comp {u : Union X Y Z} {u' : Union X' Y' Z'} {u'' : Union X'' Y'' Z''}
    {f : ∀ r, khTotal so X r →ₗ[ℤ] khTotal so X' r}
    {f' : ∀ r, khTotal so X' r →ₗ[ℤ] khTotal so X'' r}
    {g : ∀ r, khTotal so Y r →ₗ[ℤ] khTotal so Y' r}
    {g' : ∀ r, khTotal so Y' r →ₗ[ℤ] khTotal so Y'' r}
    {w : ∀ r, khTotal so Z r →ₗ[ℤ] khTotal so Z' r}
    {w' : ∀ r, khTotal so Z' r →ₗ[ℤ] khTotal so Z'' r}
    (h' : ProductCommutes so k u' u'' f' g' w') (h : ProductCommutes so k u u' f g w) :
    ProductCommutes so k u u'' (fun r => f' r ∘ₗ f r) (fun r => g' r ∘ₗ g r)
      (fun r => w' r ∘ₗ w r) := fun p q n hn x y => by
  simp only [LinearMap.baseChange_comp, LinearMap.comp_apply]
  rw [h p q n hn x y, h' p q n hn]

namespace DrawnRecord

variable (so k) {X X' Y : DrawnRecord} {W W' : OrientedTangleDiagram []}
  (u : X.diagram.Union Y.diagram W) (u' : X'.diagram.Union Y.diagram W') (h : X.IsLeftOf Y)
  (h' : X'.IsLeftOf Y)

/-- **A shown step and the same step beside a still record commute with the products.** -/
theorem productCommutes_of_shown {σ : MovieStep X.diagram X'.diagram} {τ : MovieStep W W'}
    {E : Knot.LinkCobordism X.link X'.link}
    {E' : Knot.LinkCobordism (X.beside Y u h).link (X'.beside Y u' h').link}
    (hσ : σ.toKnot.IsShownBy X.frame X'.frame E)
    (hτ : τ.toKnot.IsShownBy (X.beside Y u h).frame (X'.beside Y u' h').frame E')
    (hne : ∀ (a : X.diagram.State) (a' : X'.diagram.State) (t t' : Y.diagram.State), t ≠ t' →
      τ.entry (u.state a t) (u'.state a' t') = 0)
    (heq : ∀ (a : X.diagram.State) (a' : X'.diagram.State) (t : Y.diagram.State)
        (z : Cobordism (X.diagram.smoothing a) (X'.diagram.smoothing a') →₀ ℤ),
        (CategoryTheory.Quotient.functor (localRel 0)).map
            (X := Cob3.freeOf (X.diagram.smoothing a))
            (Y := Cob3.freeOf (X'.diagram.smoothing a')) z = σ.entry a a' →
        τ.entry (u.state a t) (u'.state a' t) =
          ((-1 : ℤ) ^ ((X.diagram.numNegative + X'.diagram.numNegative) * cubeHeight t) *
              u.stateSign a t * u'.stateSign a' t) •
            (CategoryTheory.Quotient.functor (localRel 0)).map
              (X := Cob3.freeOf (W.smoothing (u.state a t)))
              (Y := Cob3.freeOf (W'.smoothing (u'.state a' t)))
              (z.mapDomain fun C => (C.disjointUnion (Y.diagram.cubeCob t t)).transport
                (u.smoothingIso a t) (u'.smoothingIso a' t))) :
    ProductCommutes so k u u' (value so X X' E) (fun _ => LinearMap.id)
      (value so (X.beside Y u h) (X'.beside Y u' h') E') := by
  set c : ℤ := (-1) ^ ((X.diagram.numNegative + X'.diagram.numNegative) * Y.diagram.numNegative) *
    u.orientedSign * u'.orientedSign
  have hnY : cubeHeight (Y.diagram.toCode.1.orientedState Y.diagram.toCode.2) =
      Y.diagram.numNegative := Y.diagram.cubeHeight_orientedState
  have hc : c * c = 1 := by
    have e1 : ((-1 : ℤ) ^ ((X.diagram.numNegative + X'.diagram.numNegative) *
        Y.diagram.numNegative)) * (-1) ^ ((X.diagram.numNegative + X'.diagram.numNegative) *
          Y.diagram.numNegative) = 1 := by rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
    linear_combination (u.orientedSign * u.orientedSign * (u'.orientedSign * u'.orientedSign)) * e1 +
      (u'.orientedSign * u'.orientedSign) * u.orientedSign_mul_self + u'.orientedSign_mul_self
  obtain ⟨ε, hE, hE'⟩ := exists_sign_value_beside so u u' h h' hσ hτ hc (fun z hz => by
    exact (heq _ _ _ z hz).trans (congrArg (· • _) (congrArg
      (fun m => (-1 : ℤ) ^ ((X.diagram.numNegative + X'.diagram.numNegative) * m) *
        u.orientedSign * u'.orientedSign) hnY)))
  intro p q n hn x y
  have hm : ∀ {A B : OrientedTangleDiagram []} (ν : MovieStep A B) r,
      (((Movie.nil A).snoc ν).homologyMap khFunctor so r).hom =
        entriesMap so (MovieStep.isChainMap_entry ν : IsChainMap A B ν.entry) r := fun ν r => by
    simp only [Movie.homologyMap, Movie.snoc]
    rw [show Movie.map so (Movie.nil _ |>.snoc ν) = ν.map (so _) (so _) from Category.id_comp _]
    rfl
  have hsmul : ∀ {A B : OrientedTangleDiagram []} (m : ℤ) (r : ℤ)
      (g : khTotal so A r →ₗ[ℤ] khTotal so B r) (t : k ⊗[ℤ] khTotal so A r),
      (m • g).baseChange k t = (m : k) • g.baseChange k t := fun m r g t => by
    refine (LinearMap.congr_fun (map_zsmul (AddMonoidHom.mk'
      (fun g : khTotal so _ r →ₗ[ℤ] khTotal so _ r => g.baseChange k)
      LinearMap.baseChange_add) m g) t).trans ?_
    exact (Int.cast_smul_eq_zsmul k m _).symm
  rw [hE', hE, hsmul, hsmul, hm, hm, LinearMap.baseChange_id, LinearMap.id_apply]
  erw [khProduct_natural_still so k u u' _ _ (fun s t s' t' ht S T S' T' =>
    Union.khovanovCoeff_step_ne hne s t s' t' ht S T S' T')
    (fun s t s' S T S' T' => Union.khovanovCoeff_step_eq heq s t s' S T S' T') p q n hn x y]
  rw [map_smul, LinearMap.smul_apply, smul_smul, ← Int.cast_mul, mul_assoc, hc, mul_one]

end DrawnRecord

end Lasagna

end
