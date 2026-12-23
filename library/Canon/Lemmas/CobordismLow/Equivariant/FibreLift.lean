import Canon.Lemmas.HigherCat.EquivariantHomotopy
import Canon.Lemmas.HigherCat.MonoWeakEquivalence

/-!
# The space of lifts of a map to a Kan fibration

For maps `q : E ⟶ B` and `f : K ⟶ B` of simplicial sets, `CobordismLow.liftSpace q f` is the
simplicial set of lifts of `f` to `E`, the fibre over `f` of the composition with `q` on function
complexes.

## Main results

* `CobordismLow.hasLiftingProperty_liftSpace_precomp`: along a monomorphism that is a weak
  homotopy equivalence, over a Kan complex, it lifts against every monomorphism.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  HomotopicalAlgebra Opposite Limits HigherCat

open scoped SSet.modelCategoryQuillen

namespace CobordismLow

variable {K K' E B : SSet.{u}}

/-- The simplicial set of lifts of `f : K ⟶ B` along `q : E ⟶ B`, as a subcomplex of the internal
hom from `K` to `E`: a simplex of maps belongs to it when each of its maps lies over `f`. -/
def liftSpace (q : E ⟶ B) (f : K ⟶ B) : ((ihom K).obj E).Subcomplex where
  obj n := {a | ∀ (c : SimplexCategoryᵒᵖ) (b : n ⟶ c) (p : K.obj c),
    q.app c (a.app c b p) = f.app c p}
  map θ _ ha c b p := ha c (θ ≫ b) p

/-- The vertex of the internal hom from `K` to `B` that a map `f : K ⟶ B` is. -/
def homVertex (f : K ⟶ B) : ((ihom K).obj B) _⦋0⦌ :=
  Functor.HomObj.ofNatTrans f

/-- A map into the function complex whose image under composition with `q` is constant at `f`
lands in the space of lifts. -/
theorem range_le_liftSpace {q : E ⟶ B} {f : K ⟶ B} {A : SSet.{u}} {l : A ⟶ (ihom K).obj E}
    (hl : l ≫ (ihom K).map q = SSet.const (homVertex f)) :
    SSet.Subcomplex.range l ≤ liftSpace q f := by
  rintro n _ ⟨x, rfl⟩ c b p
  exact congrArg (fun g : A ⟶ (ihom K).obj B => (g.app n x).app c b p) hl

/-- Composition with `q` is constant at `f` on the space of lifts. -/
theorem liftSpace_ι_map (q : E ⟶ B) (f : K ⟶ B) :
    (liftSpace q f).ι ≫ (ihom K).map q = SSet.const (homVertex f) := by
  ext n a
  refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
  ext p
  exact a.2 c b p

/-- Precomposition of maps is the restriction of the internal homs. -/
theorem ihomPrecomp_eq_pre (v : K' ⟶ K) (Y : SSet.{u}) :
    ihomPrecomp v Y = (MonoidalClosed.pre v).app Y := by
  apply uncurry_injective
  rw [uncurry_pre]
  ext n x
  rfl

/-- The restriction of lifts along a map into the source. -/
def liftSpace.precomp (v : K' ⟶ K) (q : E ⟶ B) {f : K ⟶ B} {f' : K' ⟶ B} (h : v ≫ f = f') :
    (liftSpace q f).toSSet ⟶ (liftSpace q f').toSSet :=
  SSet.Subcomplex.lift ((liftSpace q f).ι ≫ ihomPrecomp v E) (by
    subst h
    rintro n _ ⟨a, rfl⟩ c b p
    exact a.2 c b (v.app c p))

/-- Restriction of lifts is restriction on function complexes. -/
theorem liftSpace.precomp_ι (v : K' ⟶ K) (q : E ⟶ B) {f : K ⟶ B} {f' : K' ⟶ B}
    (h : v ≫ f = f') :
    liftSpace.precomp v q h ≫ (liftSpace q f').ι =
      (liftSpace q f).ι ≫ (MonoidalClosed.pre v).app E := by
  rw [← ihomPrecomp_eq_pre]
  exact SSet.Subcomplex.lift_ι _ _

/-- Restriction sends the vertex of a map to the vertex of its restriction. -/
theorem const_homVertex_pre (v : K' ⟶ K) (f : K ⟶ B) {A : SSet.{u}} :
    (SSet.const (homVertex f) : A ⟶ _) ≫ (MonoidalClosed.pre v).app B =
      SSet.const (homVertex (v ≫ f)) := by
  rw [← ihomPrecomp_eq_pre, SSet.const_comp]
  rfl

section Leibniz

variable (v : K' ⟶ K) (q : E ⟶ B)

/-- The comparison map from the maps `K ⟶ E` to the pairs of a map `K' ⟶ E` and a map `K ⟶ B`
that agree on `K'`. -/
noncomputable def leibnizMap :
    (ihom K).obj E ⟶ pullback ((ihom K').map q) ((MonoidalClosed.pre v).app B) :=
  pullback.lift ((MonoidalClosed.pre v).app E) ((ihom K).map q)
    ((MonoidalClosed.pre v).naturality q).symm

/-- The comparison map of a monomorphism and a Kan fibration is a Kan fibration. -/
theorem fibration_leibnizMap [Mono v] [Fibration q] : Fibration (leibnizMap v q) :=
  SSet.fibration_pullbackObjObjπ (Functor.PullbackObjObj.ofHasPullback
      MonoidalClosed.internalHom v q)

/-- The first component of the comparison map is the restriction. -/
@[reassoc]
theorem leibnizMap_fst :
    leibnizMap v q ≫ pullback.fst _ _ = (MonoidalClosed.pre v).app E :=
  pullback.lift_fst _ _ _

/-- The second component of the comparison map is the composition with `q`. -/
@[reassoc]
theorem leibnizMap_snd : leibnizMap v q ≫ pullback.snd _ _ = (ihom K).map q :=
  pullback.lift_snd _ _ _

/-- A map that lifts against the comparison map of the restriction along `v` and composition
with `q` lifts against the restriction of lifts along `v`. -/
theorem hasLiftingProperty_liftSpace_precomp_of_leibnizMap {f : K ⟶ B} {f' : K' ⟶ B}
    (h : v ≫ f = f') {A A' : SSet.{u}} (i : A ⟶ A')
    [HasLiftingProperty i (leibnizMap v q)] :
    HasLiftingProperty i (liftSpace.precomp v q h) := by
  subst h
  refine ⟨fun {a b} sq => ?_⟩
  have hb : (b ≫ (liftSpace q (v ≫ f)).ι) ≫ (ihom K').map q =
      (SSet.const (homVertex f) : A' ⟶ (ihom K).obj B) ≫
        (MonoidalClosed.pre v).app B := by
    rw [Category.assoc, liftSpace_ι_map, SSet.comp_const, const_homVertex_pre]
  have hsq : CommSq (a ≫ (liftSpace q f).ι) i (leibnizMap v q) (pullback.lift _ _ hb) := ⟨by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, leibnizMap_fst]
      rw [← liftSpace.precomp_ι v q rfl, reassoc_of% sq.w]
    · simp only [Category.assoc, pullback.lift_snd, leibnizMap_snd]
      rw [liftSpace_ι_map, SSet.comp_const, SSet.comp_const]⟩
  have hl₁ : hsq.lift ≫ (MonoidalClosed.pre v).app E = b ≫ (liftSpace q (v ≫ f)).ι := by
    rw [← leibnizMap_fst v q, hsq.fac_right_assoc, pullback.lift_fst]
  have hl₂ : hsq.lift ≫ (ihom K).map q = SSet.const (homVertex f) := by
    rw [← leibnizMap_snd v q, hsq.fac_right_assoc, pullback.lift_snd]
  refine CommSq.HasLift.mk'
    { l := SSet.Subcomplex.lift hsq.lift (range_le_liftSpace hl₂)
      fac_left := ?_
      fac_right := ?_ }
  · rw [← cancel_mono (liftSpace q f).ι, Category.assoc, SSet.Subcomplex.lift_ι, hsq.fac_left]
  · rw [← cancel_mono (liftSpace q (v ≫ f)).ι, Category.assoc, liftSpace.precomp_ι,
      SSet.Subcomplex.lift_ι_assoc, hl₁]

/-- The comparison map of a monomorphism that is a weak homotopy equivalence and a Kan fibration
over a Kan complex is a weak homotopy equivalence. -/
theorem isWeakEquivalence_leibnizMap (hv : HigherCat.IsWeakEquivalence v)
    [Fibration q] [SSet.KanComplex B] [SSet.KanComplex E] :
    HigherCat.IsWeakEquivalence (leibnizMap v q) := by
  obtain ⟨g, hg, hg'⟩ := (hv.pre_app B).exists_homotopyInverse
  have h₁ := isWeakEquivalence_of_isPullback_of_homotopyInverse g hg hg'
    (IsPullback.of_hasPullback ((ihom K').map q) ((MonoidalClosed.pre v).app B))
  refine h₁.of_comp_right ?_
  rw [leibnizMap_fst]
  exact hv.pre_app E

/-- **Along a monomorphism that is a weak homotopy equivalence, the restriction of lifts to a
Kan fibration over a Kan complex lifts against every monomorphism.** -/
theorem hasLiftingProperty_liftSpace_precomp [Mono v] (hv : HigherCat.IsWeakEquivalence v)
    [Fibration q] [SSet.KanComplex B] {f : K ⟶ B} {f' : K' ⟶ B}
    (h : v ≫ f = f') {A A' : SSet.{u}} (i : A ⟶ A') [Mono i] :
    HasLiftingProperty i (liftSpace.precomp v q h) := by
  have : SSet.KanComplex E := isFibrant_of_fibration q
  have := fibration_leibnizMap v q
  have : SSet.KanComplex (pullback ((ihom K').map q) ((MonoidalClosed.pre v).app B)) := by
    have := fibration_of_isPullback
      (IsPullback.of_hasPullback ((ihom K').map q) ((MonoidalClosed.pre v).app B))
    exact isFibrant_of_fibration (pullback.snd ((ihom K').map q) ((MonoidalClosed.pre v).app B))
  have := hasLiftingProperty_of_fibration_of_isWeakEquivalence
    (isWeakEquivalence_leibnizMap v q hv) i
  exact hasLiftingProperty_liftSpace_precomp_of_leibnizMap v q h i

end Leibniz

end CobordismLow
