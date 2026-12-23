import Canon.Bordism.Higher.EmptyBordism
import Canon.Bordism.Higher.Gamma.Sanity
import Canon.HigherCat.LoopGamma
import Canon.Lemmas.HigherCat.LoopingCell

/-!
# Tests for the empty bordism
-/

namespace HigherBord

namespace EmptyBordismSanity

open CategoryTheory Opposite Simplicial MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace
  PBordGammaSanity

variable {n d m m' : ℕ}

/-! ### Its intervals and entries -/

/-- The intervals of the tuple of empty bordisms begin at `0` in every direction. -/
theorem intervals_empty_a (n d m : ℕ) (i : Fin d) (j : Fin 1) (s : ExtSimplex 0) :
    (PBordGamma.intervals (PBordGamma.empty n d m) i).a j s = 0 :=
  rfl

/-- The intervals of the tuple of empty bordisms end at `1` in every direction. -/
theorem intervals_empty_b (n d m : ℕ) (i : Fin d) (j : Fin 1) (s : ExtSimplex 0) :
    (PBordGamma.intervals (PBordGamma.empty n d m) i).b j s = 1 :=
  rfl

/-- Every entry of the tuple of empty bordisms is the empty manifold. -/
theorem total_empty (n d m : ℕ) (β : Fin m) :
    PBordGamma.total (PBordGamma.empty n d m) β = ∅ :=
  rfl

/-- The tuple of empty bordisms is the only object all of whose entries are empty and all of
whose intervals run from `0` to `1`. -/
theorem eq_empty_iff (p : Obj ((PBordGamma n d).obj m)) :
    p = PBordGamma.empty n d m ↔
      (∀ i j s, (PBordGamma.intervals p i).a j s = 0 ∧ (PBordGamma.intervals p i).b j s = 1) ∧
        ∀ β, PBordGamma.total p β = ∅ := by
  constructor
  · rintro rfl
    exact ⟨fun _ _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  · rintro ⟨hI, hM⟩
    exact PBordGamma.ext
      (funext fun i => IntSimplex.ext (funext fun j => funext fun s => (hI i j s).1)
        (funext fun j => funext fun s => (hI i j s).2))
      (funext hM)

/-- In the value at `⟨1⟩`, which is the space of bordisms, the tuple of empty bordisms is the
empty bordism: the object of the space of bordisms with the empty manifold and the intervals
from `0` to `1`. -/
theorem exists_iso_one_empty (n d : ℕ) :
    ∃ φ : (PBordGamma n d).obj (1 : ℕ) ≅ PBord n d,
      (∀ (K : (Fin d → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
        (p : (((PBordGamma n d).obj (1 : ℕ)).obj K).obj L),
        PBord.intervals ((φ.hom.app K).app L p) = PBordGamma.intervals p ∧
          PBord.total ((φ.hom.app K).app L p) = PBordGamma.total p 0) ∧
      PBord.total (objMap φ.hom (PBordGamma.empty n d 1)) = ∅ ∧
      ∀ (i : Fin d) (j : Fin 1) (s : ExtSimplex 0),
        (PBord.intervals (objMap φ.hom (PBordGamma.empty n d 1)) i).a j s = 0 ∧
          (PBord.intervals (objMap φ.hom (PBordGamma.empty n d 1)) i).b j s = 1 := by
  obtain ⟨φ, hφ⟩ := exists_iso_one n d
  refine ⟨φ, hφ, (hφ _ _ (PBordGamma.empty n d 1)).2, fun i j s => ?_⟩
  have h := congrFun (hφ _ _ (PBordGamma.empty n d 1)).1 i
  exact ⟨congrFun (congrFun (congrArg IntSimplex.a h) j) s,
    congrFun (congrFun (congrArg IntSimplex.b h) j) s⟩

/-! ### The maps of `Γ` -/

/-- Every map of pointed sets sends the tuple of empty bordisms to the tuple of empty bordisms:
a union of empty manifolds is empty. -/
theorem map_empty (n d : ℕ) {m m' : ℕ} (f : @Quiver.Hom SegalGamma _ m m') :
    objMap ((PBordGamma n d).map f) (PBordGamma.empty n d m) = PBordGamma.empty n d m' := by
  refine PBordGamma.ext rfl ?_
  funext j
  change (⋃ β : Fin m, ⋃ (_ : f.hom.toFun β.succ = j.succ), (∅ : Set (TotalInf d 0))) = ∅
  simp

/-- The images of the empty tuple, the object of the value at `⟨0⟩`, in the other values of the
`Γ`-object are the tuples of empty bordisms. -/
theorem gammaBase_empty (n d m : ℕ) :
    gammaBase (PBordGamma n d) (PBordGamma.empty n d 0) m = PBordGamma.empty n d m :=
  map_empty n d _

/-- The value at `⟨0⟩` is weakly contractible, so that the empty tuple is its only object up to
paths: every object of the value at `⟨0⟩` lies in the path component of the empty tuple. The
choice of this object as the base of the loopings is therefore the only one. -/
theorem π₀_mk_eq_empty_zero (n d : ℕ) (p : Obj ((PBordGamma n d).obj (0 : ℕ))) :
    SSet.π₀.mk p = SSet.π₀.mk (PBordGamma.empty n d 0) := by
  refine (isWeakEquivalence_toUnit_zero n d (op (zeroIndex d))).bijective_mapπ₀.injective ?_
  have hsub : ∀ a b : SSet.π₀ (𝟙_ SSet.{0}), a = b := fun a b => by
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
    have h := SemiCartesianMonoidalCategory.toUnit_unique (SSet.yonedaEquiv.symm a)
      (SSet.yonedaEquiv.symm b)
    rw [SSet.yonedaEquiv.symm.injective h]
  exact hsub _ _

/-- The space of objects of the value at `⟨0⟩` is weakly contractible onto the empty tuple: the
map from the point that picks the empty tuple is a weak homotopy equivalence. It is the map
from the point to the value at `⟨0⟩` that, followed by the maps of the `Γ`-object, picks out
the distinguished objects of the other values. -/
theorem isWeakEquivalence_const_empty_zero (n d : ℕ) :
    IsWeakEquivalence (SSet.const (PBordGamma.empty n d 0) :
      (Δ[0] : SSet.{0}) ⟶ ((PBordGamma n d).obj (0 : ℕ)).obj (op (zeroIndex d))) :=
  isWeakEquivalence_of_isWeakEquivalence_toUnit _
    (isWeakEquivalence_toUnit_zero n d (op (zeroIndex d)))

/-- The empty bordism is a unit for the disjoint union: every bordism `p` all of whose intervals
run from `0` to `1` forms a pair with the empty bordism, whose entries are `p` and the empty
bordism and whose union is `p`. -/
theorem exists_pair_empty (p : Obj ((PBordGamma n d).obj (1 : ℕ)))
    (hp : ∀ i j s, (PBordGamma.intervals p i).a j s = 0 ∧ (PBordGamma.intervals p i).b j s = 1) :
    ∃ q : Obj ((PBordGamma n d).obj (2 : ℕ)),
      objMap ((PBordGamma n d).map (SegalGamma.segalMorphism 2 0)) q = p ∧
        objMap ((PBordGamma n d).map (SegalGamma.segalMorphism 2 1)) q =
          PBordGamma.empty n d 1 ∧
        objMap ((PBordGamma n d).map fold) q = p := by
  replace hp : PBordGamma.intervals p = PBordGamma.intervals (PBordGamma.empty n d 1) :=
    funext fun i => IntSimplex.ext (funext fun j => funext fun s => (hp i j s).1)
      (funext fun j => funext fun s => (hp i j s).2)
  obtain ⟨⟨r, h⟩, -⟩ := p.2
  obtain ⟨σ, hI, hM⟩ := h 0
  have hex : ∀ β : Fin 2, ∃ τ : PBordSimplex r n d (fun i => ((zeroIndex d) i).len) 0,
      τ.I = p.1.1 ∧ Total.toInf '' τ.M = (![p.1.2 0, ∅] : Fin 2 → Set (TotalInf d 0)) β := by
    intro β
    fin_cases β
    · exact ⟨σ, hI, hM⟩
    · exact ⟨PBordSimplex.empty r n p.1.1, rfl, Set.image_empty _⟩
  have hdisj : Pairwise (Function.onFun Disjoint
      (![p.1.2 0, ∅] : Fin 2 → Set (TotalInf d 0))) := by
    intro β β' hne
    fin_cases β <;> fin_cases β'
    · exact absurd rfl hne
    · exact Set.disjoint_empty _
    · exact Set.empty_disjoint _
    · exact absurd rfl hne
  let q : Obj ((PBordGamma n d).obj (2 : ℕ)) := ⟨(p.1.1, ![p.1.2 0, ∅]), ⟨r, hex⟩, hdisj⟩
  refine ⟨q, PBordGamma.ext rfl ?_, PBordGamma.ext hp ?_, PBordGamma.ext rfl ?_⟩
  · funext β
    rw [Subsingleton.elim β 0]
    exact map_segalMorphism q 0
  · funext β
    rw [Subsingleton.elim β 0]
    exact map_segalMorphism q 1
  · funext β
    rw [Subsingleton.elim β 0]
    exact (map_fold q).2.trans (Set.union_empty _)

/-! ### Other objects -/

/-- The point is an object of the space of `0`-dimensional bordisms that is not the empty
bordism. -/
theorem exists_ne_empty :
    ∃ p : Obj ((PBordGamma 0 0).obj (1 : ℕ)),
      PBordGamma.total p 0 = {x | x.1 = 0} ∧ p ≠ PBordGamma.empty 0 0 1 := by
  obtain ⟨p, hp⟩ := (exists_point_iff 0 (op (zeroIndex 0))).2 rfl
  refine ⟨p, hp, fun h => ?_⟩
  have hmem : ((0, 0, ExtSimplex.vertex 0) : TotalInf 0 0) ∈ PBordGamma.total p 0 :=
    hp ▸ (rfl : ((0, 0, ExtSimplex.vertex 0) : TotalInf 0 0).1 = 0)
  rw [h] at hmem
  exact hmem

/-- With no direction to cut along, the tuple of empty bordisms is the only object all of whose
entries are empty. -/
theorem eq_empty_of_total_eq_empty (p : Obj ((PBordGamma n 0).obj m))
    (h : ∀ β, PBordGamma.total p β = ∅) : p = PBordGamma.empty n 0 m :=
  PBordGamma.ext (funext fun i => i.elim0) (funext h)

/-- With one direction to cut along, the tuple of empty manifolds with the interval from `0` to
`2` is another object: the intervals are part of the empty bordism. -/
theorem exists_total_eq_empty_ne_empty (n m : ℕ) :
    ∃ p : Obj ((PBordGamma n 1).obj m),
      (∀ β, PBordGamma.total p β = ∅) ∧ p ≠ PBordGamma.empty n 1 m := by
  refine ⟨⟨(fun _ => IntSimplex.const 0 0 0 2 two_pos, fun _ => ∅),
    ⟨0, fun _ => ⟨PBordSimplex.empty 0 n fun _ => IntSimplex.const 0 0 0 2 two_pos, rfl,
      Set.image_empty _⟩⟩, fun _ _ _ => Set.disjoint_empty _⟩, fun _ => rfl, fun h => ?_⟩
  have h2 := congrArg (fun q : Obj ((PBordGamma n 1).obj m) =>
    (PBordGamma.intervals q 0).b 0 (ExtSimplex.vertex 0)) h
  exact absurd h2 (by
    change ¬ ((2 : ℝ) = 1)
    norm_num)

end EmptyBordismSanity

end HigherBord
