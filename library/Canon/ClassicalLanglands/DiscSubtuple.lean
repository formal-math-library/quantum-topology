import Canon.ClassicalLanglands.DiscAroundTuple
import Canon.Lemmas.ClassicalLanglands.GraphsIdeal
import Canon.Lemmas.ClassicalLanglands.PuncturedDiscBaseChange

/-!
# Discs of subtuples

For a map of test schemes `a : S' ⟶ S`, a tuple `x'` of distinct `S'`-points each of which is the
pullback of one of the `S`-points `x` has its neighbourhoods mapped to those of `x`, so functions
on the disc of `x` restrict to that of `x'`.  The ideal of one point in the disc is the ideal of
the functions that vanish on its graph.
-/

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Scheme (IdealSheafData)

namespace ClassicalLanglands

variable {B : Scheme.{u}} {X S S' : Over B} {ι : Type v} [Fintype ι] {κ : Type w} [Fintype κ]

/-- A subtuple of the pulled back tuple: distinct points, each the pullback of one of `x`. -/
def IsSubtuple (a : S' ⟶ S) (x : ι → (S ⟶ X)) (x' : κ → (S' ⟶ X)) : Prop :=
  Function.Injective x' ∧ ∀ j, ∃ i, a ≫ x i = x' j

variable [IsSeparated X.hom] {a : S' ⟶ S} {x : ι → (S ⟶ X)} {x' : κ → (S' ⟶ X)}

/-- The ideal of the graphs of a tuple pulls back into that of a subtuple. -/
theorem IsSubtuple.comap_graphsIdeal_le (h : IsSubtuple a x x') :
    (graphsIdeal x).comap (testMap a) ≤ graphsIdeal x' := by
  classical
  choose s hs using h.2
  have hinj : Function.Injective s := fun j j' e => h.1 (by rw [← hs j, e, hs j'])
  rw [comap_graphsIdeal]
  simp only [graphsIdeal]
  rw [← Finset.prod_mul_prod_compl (Finset.univ.map ⟨s, hinj⟩), Finset.prod_map]
  refine le_of_le_of_eq (fun U => ?_) (Finset.prod_congr rfl fun j _ => ?_ :
    ∏ j, (pullback.lift (a ≫ x (s j)).left (𝟙 S'.left) (by simp) :
      S'.left ⟶ pullback X.hom S'.hom).ker = _)
  · simp only [IdealSheafData.ideal_mul, Pi.mul_apply]
    exact Ideal.mul_le_left
  · simp only [hs]

/-- The powers of the ideals pull back into each other. -/
theorem IsSubtuple.graphsIdeal_pow_le (h : IsSubtuple a x x') (n : ℕ) :
    graphsIdeal x ^ n ≤ (graphsIdeal x' ^ n).map (testMap a) := by
  rw [IdealSheafData.le_map_iff_comap_le, IdealSheafData.comap_pow]
  exact pow_le_pow_left' h.comap_graphsIdeal_le n

/-- The map of infinitesimal neighbourhoods of a subtuple. -/
def IsSubtuple.neighbourhoodMap (h : IsSubtuple a x x') :
    graphsNeighbourhood x' ⟶ graphsNeighbourhood x where
  app n := IdealSheafData.subschemeMap _ _ (testMap a) (h.graphsIdeal_pow_le (n + 1))
  naturality n m f := by
    apply (cancel_mono (graphsIdeal x ^ (m + 1)).subschemeι).mp
    change (IdealSheafData.inclusion _ ≫ IdealSheafData.subschemeMap _ _ _ _) ≫ _ =
      (IdealSheafData.subschemeMap _ _ _ _ ≫ IdealSheafData.inclusion _) ≫ _
    simp

/-- Functions on the disc of a tuple restrict to the disc of a subtuple. -/
def IsSubtuple.discMap (h : IsSubtuple a x x') : discRing x ⟶ discRing x' :=
  limMap (Functor.whiskerRight (NatTrans.op h.neighbourhoodMap) Scheme.Γ)

/-- The map of neighbourhoods lies over the change of test scheme. -/
@[reassoc]
theorem IsSubtuple.neighbourhoodMap_ι (h : IsSubtuple a x x') (n : ℕ) :
    h.neighbourhoodMap.app n ≫ (graphsIdeal x ^ (n + 1)).subschemeι =
      (graphsIdeal x' ^ (n + 1)).subschemeι ≫ testMap a :=
  IdealSheafData.subschemeMap_subschemeι _ _ _ (h.graphsIdeal_pow_le (n + 1))

/-- Restriction along the identity. -/
theorem IsSubtuple.discMap_id {a : S ⟶ S} {y : ι → (S ⟶ X)} (h : IsSubtuple a y y)
    (ha : a = 𝟙 S) : h.discMap = 𝟙 (discRing y) := by
  subst ha
  have e : h.neighbourhoodMap = 𝟙 _ := by
    ext n
    apply (cancel_mono (graphsIdeal y ^ (n + 1)).subschemeι).mp
    refine (h.neighbourhoodMap_ι n).trans ?_
    rw [show testMap (X := X) (𝟙 S) = 𝟙 _ by apply pullback.hom_ext <;> simp [testMap]]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  refine limit.hom_ext fun n => (limMap_π _ _).trans ?_
  rw [e]
  exact (congrArg (_ ≫ ·) (Scheme.Γ.map_id _)).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- Restrictions compose. -/
theorem IsSubtuple.discMap_comp {S'' : Over B} {b : S'' ⟶ S'} {c : S'' ⟶ S} {μ : Type*}
    [Fintype μ] {x'' : μ → (S'' ⟶ X)} (hc : IsSubtuple c x x'') (h : IsSubtuple a x x')
    (h' : IsSubtuple b x' x'') (he : c = b ≫ a) : hc.discMap = h.discMap ≫ h'.discMap := by
  subst he
  have e : hc.neighbourhoodMap = h'.neighbourhoodMap ≫ h.neighbourhoodMap := by
    ext n
    apply (cancel_mono (graphsIdeal x ^ (n + 1)).subschemeι).mp
    refine (hc.neighbourhoodMap_ι n).trans (Eq.symm ?_)
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (h.neighbourhoodMap_ι n)).trans
      ((h'.neighbourhoodMap_ι_assoc n _).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((pullback.lift_fst_assoc _ _ _ _).trans
          (by simp [testMap, pullback.map]; exact (pullback.lift_fst _ _ _).symm)))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((pullback.lift_snd_assoc _ _ _ _).trans
          (by simp [testMap, pullback.map]; exact (pullback.lift_snd _ _ _).symm)))
  refine limit.hom_ext fun n => (limMap_π _ _).trans (Eq.symm ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (limMap_π _ _)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (limMap_π _ _)).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  rw [e]
  exact (Scheme.Γ.map_comp (NatTrans.app (NatTrans.op h.neighbourhoodMap) n)
    (NatTrans.app (NatTrans.op h'.neighbourhoodMap) n)).symm

/-- The maps of the neighbourhoods to the base. -/
abbrev neighbourhoodToBase (x : ι → (S ⟶ X)) (n : ℕ) : (graphsNeighbourhood x).obj n ⟶ B :=
  (graphsIdeal x ^ (n + 1)).subschemeι ≫ pullback.snd X.hom S.hom ≫ S.hom

omit [IsSeparated X.hom] in
/-- The maps of the neighbourhoods to the base are compatible. -/
theorem map_neighbourhoodToBase (x : ι → (S ⟶ X)) {m n : ℕ} (h : m ⟶ n) :
    (graphsNeighbourhood x).map h ≫ neighbourhoodToBase x n = neighbourhoodToBase x m :=
  IdealSheafData.inclusion_subschemeι_assoc _ _

/-- The functions on the base as functions on the disc. -/
def discBaseMap (x : ι → (S ⟶ X)) : Γ(B, ⊤) ⟶ discRing x :=
  limit.lift ((graphsNeighbourhood x).op ⋙ Scheme.Γ)
    { pt := Γ(B, ⊤)
      π :=
        { app := fun n => (neighbourhoodToBase x n.unop).appTop
          naturality := fun n m f => by
            refine (Category.id_comp _).trans ?_
            refine (congrArg Scheme.Hom.appTop (map_neighbourhoodToBase x f.unop).symm).trans ?_
            exact Scheme.Hom.comp_appTop ((graphsNeighbourhood x).map f.unop)
              (neighbourhoodToBase x n.unop) } }

omit [IsSeparated X.hom] in
/-- The functions on the base in a neighbourhood. -/
theorem discBaseMap_π (x : ι → (S ⟶ X)) (n : ℕᵒᵖ) :
    discBaseMap x ≫ limit.π ((graphsNeighbourhood x).op ⋙ Scheme.Γ) n =
      (neighbourhoodToBase x n.unop).appTop :=
  limit.lift_π _ n

/-- Restriction of discs respects the functions on the base. -/
theorem IsSubtuple.discBaseMap_discMap (h : IsSubtuple a x x') :
    discBaseMap x ≫ h.discMap = discBaseMap x' := by
  refine limit.hom_ext fun n => ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (limMap_π _ _)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (discBaseMap_π x n)).trans ?_)
  refine Eq.trans ?_ (discBaseMap_π x' n).symm
  refine (Scheme.Hom.comp_appTop (h.neighbourhoodMap.app n.unop)
    (neighbourhoodToBase x n.unop)).symm.trans (congrArg Scheme.Hom.appTop ?_)
  refine (Category.assoc _ _ _).symm.trans <| (h.neighbourhoodMap_ι_assoc n.unop _).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
  rw [testMap, pullback.map, pullback.lift_snd_assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (Over.w a)

/-- Restriction to opens along a composite of maps. -/
theorem appLE_eq_comp {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {φ : X ⟶ Z} (e : φ = f ≫ g)
    {U : Z.Opens} {V : Y.Opens} {W : X.Opens} (e₁ : V ≤ g ⁻¹ᵁ U) (e₂ : W ≤ f ⁻¹ᵁ V)
    (e₃ : W ≤ φ ⁻¹ᵁ U) : φ.appLE U W e₃ = g.appLE U V e₁ ≫ f.appLE V W e₂ := by
  subst e
  rw [Scheme.Hom.appLE_comp_appLE]

/-- Restriction to opens of spectra commutes with maps of rings. -/
theorem ΓSpecIso_inv_appLE {R R' : CommRingCat.{u}} (φ : R ⟶ R') {U : (Spec R).Opens}
    {V : (Spec R').Opens} (e : V ≤ Spec.map φ ⁻¹ᵁ U) :
    ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) ≫
        (Spec.map φ).appLE U V e =
      φ ≫ (Scheme.ΓSpecIso R').inv ≫ (Spec R').presheaf.map (homOfLE (le_top : V ≤ ⊤)).op := by
  rw [Category.assoc, Scheme.Hom.map_appLE, Scheme.ΓSpecIso_inv_naturality_assoc]
  rfl

section Punctured

variable {B : Scheme.{u}} {X S : Over B} {ι : Type v} [Fintype ι] [IsProper X.hom]
  [IsAffine S.left]

/-- The ideal of the graph of one point in a neighbourhood of the graphs. -/
abbrev pointNbhdIdeal (x : ι → (S ⟶ X)) (i : ι) (n : ℕ) :
    Ideal Γ((graphsNeighbourhood x).obj n, ⊤) :=
  IdealSheafData.ideal (X := (graphsNeighbourhood x).obj n)
    ((pullback.lift (x i).left (𝟙 S.left) (by simp) : S.left ⟶ pullback X.hom S.hom).ker.comap
      (graphsIdeal x ^ (n + 1)).subschemeι)
    ⟨⊤, isAffineOpen_top ((graphsNeighbourhood x).obj n)⟩

/-- The functions on the disc of a tuple that vanish on the graph of its point at `i`. -/
def pointDiscIdeal (x : ι → (S ⟶ X)) (i : ι) :
    Ideal (discRing x) :=
  (pointNbhdIdeal x i 0).comap (discRestrict x 0)

/-- The complement in the disc of the graphs of the points with labels in `P`. -/
def puncturedAt (x : ι → (S ⟶ X)) (P : Set ι) :
    (Spec (discRing x)).Opens :=
  ⟨(⋃ i ∈ P, PrimeSpectrum.zeroLocus (pointDiscIdeal x i : Set (discRing x)))ᶜ,
    ((Set.toFinite P).isClosed_biUnion fun _ _ =>
      PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩

/-- The functions on the disc of a tuple away from the graphs of some of its points. -/
def puncturedAtFunctions (x : ι → (S ⟶ X)) (P : Set ι) :
    CommRingCat.{u} :=
  Γ(Spec (discRing x), puncturedAt x P)

/-- The restriction of functions on the disc to its part away from some of the graphs. -/
def toPuncturedAt (x : ι → (S ⟶ X)) (P : Set ι) :
    discRing x ⟶ puncturedAtFunctions x P :=
  (Scheme.ΓSpecIso _).inv ≫
    (Spec (discRing x)).presheaf.map (homOfLE (le_top : puncturedAt x P ≤ ⊤)).op

end Punctured

end ClassicalLanglands
