import Canon.Lemmas.CobordismLow.Equivariant.FibreLift
import Canon.Lemmas.InfinityCat.RightAnodyne

/-!
# Lifts to a Kan fibration along weak homotopy equivalences

Over a Kan complex `B`, restriction of the lifts to a Kan fibration along a weak homotopy
equivalence of sources is a weak homotopy equivalence.  A monomorphism into a contractible
simplicial set with a point reduces this to monomorphisms.

## Main results

* `CobordismLow.isWeakEquivalence_of_rlp`: a map that lifts against all monomorphisms is a weak
  homotopy equivalence.
* `CobordismLow.isWeakEquivalence_liftSpace_precomp`: the restriction of lifts along a weak
  homotopy equivalence is a weak homotopy equivalence.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  HomotopicalAlgebra Opposite HigherCat

open scoped SSet.modelCategoryQuillen

namespace CobordismLow

variable {K K' E B X Y : SSet.{u}}

/-- A map that lifts against all monomorphisms is a weak homotopy equivalence. -/
theorem isWeakEquivalence_of_rlp {p : X ⟶ Y}
    (hp : ∀ {A A' : SSet.{u}} (i : A ⟶ A') [Mono i], HasLiftingProperty i p) :
    HigherCat.IsWeakEquivalence p := by
  obtain ⟨g, hg, ⟨H⟩⟩ :=
    InfinityCat.exists_section_of_hasLiftingProperty_boundary p fun n => hp _
  exact isWeakEquivalence_of_homotopyInverse p g (HomotopyClass.mk_eq_of_homotopy H)
    (congrArg HomotopyClass.mk hg)

/-- The codiscrete cone on `K'`: a simplex assigns to each of its vertices a simplex of `K'` of the
same dimension or the cone point. -/
def coneHull (K' : SSet.{u}) : SSet.{u} where
  obj n := Fin (n.unop.len + 1) → Option (K'.obj n)
  map θ := ↾fun g i => (g (θ.unop.toOrderHom i)).map (K'.map θ)
  map_id n := by
    ext g i
    cases h : g i <;> simp [h]
  map_comp θ τ := by
    ext g i
    cases h : g (θ.unop.toOrderHom (τ.unop.toOrderHom i)) <;> simp [h]

/-- The cone point. -/
def coneHull.point (K' : SSet.{u}) : (coneHull K') _⦋0⦌ := fun _ => none

/-- The inclusion of `K'` in its cone hull. -/
def coneHull.incl (K' : SSet.{u}) : K' ⟶ coneHull K' where
  app n := ↾fun x _ => some x

/-- The inclusion in the cone hull is a monomorphism. -/
theorem coneHull.mono_incl (K' : SSet.{u}) : Mono (coneHull.incl K') := by
  refine (NatTrans.mono_iff_mono_app _).2 fun n => (mono_iff_injective _).2 fun x y h => ?_
  exact Option.some_injective _ (congrFun h 0)

/-- The contraction of the cone hull to the cone point. -/
def coneHull.contraction (K' : SSet.{u}) : coneHull K' ⊗ Δ[1] ⟶ coneHull K' where
  app n := ↾fun x i => if SSet.stdSimplex.asOrderHom x.2 i = 0 then x.1 i else none
  naturality n m θ := by
    ext ⟨g, t⟩
    funext i
    change (if SSet.stdSimplex.asOrderHom t (θ.unop.toOrderHom i) = 0 then
        (g (θ.unop.toOrderHom i)).map (K'.map θ) else none) =
      (if SSet.stdSimplex.asOrderHom t (θ.unop.toOrderHom i) = 0 then
        g (θ.unop.toOrderHom i) else none).map (K'.map θ)
    split_ifs <;> rfl

/-- The projection of the product with the cone hull is a weak homotopy equivalence. -/
theorem coneHull.isWeakEquivalence_fst (K K' : SSet.{u}) :
    HigherCat.IsWeakEquivalence (fst K (coneHull K')) := by
  refine isWeakEquivalence_of_homotopyInverse _
    (lift (𝟙 K) (SSet.const (coneHull.point K'))) (Eq.symm ?_) (by simp)
  refine HomotopyClass.mk_eq_of_homotopy
    (InfinityCat.homotopyMk (lift (fst _ _ ≫ fst _ _) (snd K _ ▷ Δ[1] ≫ coneHull.contraction K'))
      ?_ ?_)
  · refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
    refine Prod.ext rfl (funext fun i => ?_)
    exact (if_pos (rfl : (0 : Fin 2) = 0) : (if (0 : Fin 2) = 0 then x.2 i else none) = x.2 i)
  · refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
    refine Prod.ext rfl (funext fun i => ?_)
    exact (if_neg (by decide : ¬ (1 : Fin 2) = 0) : (if (1 : Fin 2) = 0 then x.2 i else none)
        = none)

/-- Along a monomorphism that is a weak homotopy equivalence, the restriction of lifts is a weak
homotopy equivalence. -/
theorem isWeakEquivalence_liftSpace_precomp_of_mono (v : K' ⟶ K) [Mono v]
    (hv : HigherCat.IsWeakEquivalence v) (q : E ⟶ B) [Fibration q] [SSet.KanComplex B]
    {f : K ⟶ B} {f' : K' ⟶ B} (h : v ≫ f = f') :
    HigherCat.IsWeakEquivalence (liftSpace.precomp v q h) :=
  isWeakEquivalence_of_rlp fun i _ => hasLiftingProperty_liftSpace_precomp v q hv h i

/-- **Over a Kan complex, the restriction of lifts to a Kan fibration along a weak homotopy
equivalence is a weak homotopy equivalence.** -/
theorem isWeakEquivalence_liftSpace_precomp (v : K' ⟶ K) (hv : HigherCat.IsWeakEquivalence v)
    (q : E ⟶ B) [Fibration q] [SSet.KanComplex B] {f : K ⟶ B} {f' : K' ⟶ B} (h : v ≫ f = f') :
    HigherCat.IsWeakEquivalence (liftSpace.precomp v q h) := by
  let i : K' ⟶ K ⊗ coneHull K' := lift v (coneHull.incl K')
  let s : K ⟶ K ⊗ coneHull K' := lift (𝟙 K) (SSet.const (coneHull.point K'))
  have hfst := coneHull.isWeakEquivalence_fst K K'
  have : Mono (coneHull.incl K') := coneHull.mono_incl K'
  have : Mono i := mono_of_mono_fac (show i ≫ snd _ _ = coneHull.incl K' from lift_snd _ _)
  have : Mono s := mono_of_mono_fac (show s ≫ fst _ _ = 𝟙 K from lift_fst _ _)
  have hs : HigherCat.IsWeakEquivalence s :=
    hfst.of_comp_right (by rw [lift_fst]; exact isWeakEquivalence_id K)
  have hi : HigherCat.IsWeakEquivalence i := hfst.of_comp_right (by rw [lift_fst]; exact hv)
  have e₁ : liftSpace.precomp (fst K (coneHull K')) q (rfl : _ ≫ f = _) ≫
      liftSpace.precomp s q (show s ≫ fst _ _ ≫ f = f by rw [lift_fst_assoc, Category.id_comp]) =
        𝟙 _ := by
    ext n a
    rfl
  have hp : HigherCat.IsWeakEquivalence
      (liftSpace.precomp (fst K (coneHull K')) q (rfl : _ ≫ f = _)) :=
    (isWeakEquivalence_liftSpace_precomp_of_mono s hs q _).of_comp_right (by
      rw [e₁]
      exact isWeakEquivalence_id _)
  have e₂ : liftSpace.precomp (fst K (coneHull K')) q (rfl : _ ≫ f = _) ≫
      liftSpace.precomp i q (show i ≫ fst _ _ ≫ f = f' by rw [lift_fst_assoc, h]) =
        liftSpace.precomp v q h := by
    ext n a
    rfl
  rw [← e₂]
  exact hp.comp (isWeakEquivalence_liftSpace_precomp_of_mono i hi q _)

end CobordismLow
